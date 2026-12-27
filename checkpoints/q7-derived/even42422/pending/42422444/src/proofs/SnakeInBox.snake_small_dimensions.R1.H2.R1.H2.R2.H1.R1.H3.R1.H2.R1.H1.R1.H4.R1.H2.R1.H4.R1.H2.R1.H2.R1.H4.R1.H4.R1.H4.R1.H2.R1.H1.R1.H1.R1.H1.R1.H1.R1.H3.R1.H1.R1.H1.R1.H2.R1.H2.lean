import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s15449 : Store4 := (node (node (node (node (node (node (lf 17314627594) (lf 141304022384690) (lf 17314627594) (lf 17314627594)) (lf 3825639449) (lf 68727060930605) (lf 3506557)) (node (node (lf 7674638256168252833928) (lf 9396092940) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 2105521) (lf 13946306041455445885018) (lf 6862945485923151052828)) (node (node (lf 33537051025429) (lf 747682207518474266) (lf 33537051025429) (lf 33537051025429)) (lf 16174948553) (lf 3457297) (lf 9372080988917983051816)) (node (node (lf 1342130966965370890) (lf 130855977467986) (lf 1342130966965370890) (lf 1342130966965370890)) (lf 12765696389844770185298) (lf 3424585) (lf 9372081032898448162936))) (node (node (node (lf 1006739467) (lf 1319020) (lf 1006739467) (lf 1006739467)) (lf 4228341787) (lf 131957436039342) (lf 9371648630159615164432)) (node (node (lf 1252047977422454807) (lf 1107967979624251412) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 13826064583) (lf 2089087) (lf 9150422815860589019164)) (node (node (lf 86441664369572614550798358) (lf 91264028917798) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 48933972254741) (lf 3375389) (lf 7822257255745224917044)) (node (node (lf 91277957943850287122137102) (lf 16778215540) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 16980353181) (lf 3408225) (lf 10805673996))) (node (node (node (lf 9887797121271134789642) (lf 137449758998636) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 12685107381) (lf 1675407238955171892) (lf 9372026932528314974224)) (node (node (lf 31337759301653) (lf 851988) (lf 31337759301653) (lf 31337759301653)) (lf 118760746303624) (lf 1056881) (lf 7600842271570151194654)) (node (node (lf 1319057) (lf 1107976775718043686) (lf 1319057) (lf 1319057)) (lf 65427317907527) (lf 3260715) (lf 9371873833230728282170)) (node (lf 16174686381) (lf 106390194915959185433296928) (lf 3211631) (lf 115459526115348))) (node (node (node (lf 96216999387275) (lf 891787500795248648) (lf 96216999387275) (lf 96216999387275)) (lf 17114325175) (lf 2039929) (lf 9372080980121890029592)) (node (node (lf 10404368998033204142090) (lf 1107967979624628246) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 122609439662223) (lf 3416479) (lf 8043699237328807100446)) (node (node (lf 10920724719606218145800) (lf 15972810820) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 5973401625) (lf 3375425) (lf 9372062994310682837068)) (node (lf 65424633159703) (lf 23757406274) (lf 3342711) (lf 1125988427595989014)))) (node (node (node (node (lf 22541666230281) (lf 10805379140) (lf 22541666230281) (lf 22541666230281)) (lf 8120639513) (lf 69826572574827) (lf 3506559)) (node (node (lf 115459056910483) (lf 84671925010446) (lf 115459056910483) (lf 115459056910483)) (lf 581699) (lf 1144052860663316666) (lf 9371720694350722990108)) (node (node (lf 990895282853224602) (lf 108861986488346) (lf 990895282853224602) (lf 990895282853224602)) (lf 1522263958689046594) (lf 3277077) (lf 9372080991117006307372)) (node (node (lf 7315234829) (lf 884840) (lf 7315234829) (lf 7315234829)) (lf 1126021967399051474) (lf 3162451) (lf 141296371138568))) (node (node (node (lf 122891) (lf 17248927854) (lf 122891) (lf 122891)) (lf 67623924949019) (lf 62129856946281) (lf 8043492064049366286352)) (node (node (lf 118207768879251) (lf 11140382740) (lf 118207768879251) (lf 118207768879251)) (lf 57729259987013) (lf 115457138711704186634616894) (lf 9371864809538799108124)) (node (node (lf 8191075032088930599054) (lf 91266444984358) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 64327135043605) (lf 3359007) (lf 9371864822732938641460)) (node (lf 131404458746023) (lf 6376087583) (lf 3514795) (lf 141296640360460))) (node (node (node (lf 112710479093899) (lf 7305541231908302716936) (lf 112710479093899) (lf 112710479093899)) (lf 4228341815) (lf 1684415537923154006) (lf 7526974227183351070744)) (node (node (lf 84628054252200188107194376) (lf 16778215444) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 44535388872717) (lf 2105585) (lf 6863008537417445982238)) (node (node (lf 12081004712) (lf 14093533234) (lf 12081004712) (lf 12081004712)) (lf 103367511432038939215151126) (lf 3391789) (lf 9298140900131284402234)) (node (lf 168228903354419) (lf 1826977) (lf 3457393) (lf 141303216979988))) (node (node (node (lf 927837190414786698) (lf 74774576201736) (lf 927837190414786698) (lf 927837190414786698)) (lf 1056831) (lf 113643749955258445145505848) (lf 6641539521041959993372)) (node (node (lf 120407194837147) (lf 10067214358) (lf 120407194837147) (lf 120407194837147)) (lf 1071978771065200782) (lf 3547567) (lf 8855419026968287068190)) (node (node (lf 11342766217) (lf 115455969345604) (lf 11342766217) (lf 11342766217)) (lf 8120901657) (lf 3506497) (lf 9298239990318203011150)) (node (lf 105015642742935) (lf 66527500509225) (lf 3473785) (lf 10335821850)))) (node (node (node (node (lf 92919001391241) (lf 108862456528966) (lf 92919001391241) (lf 92919001391241)) (lf 16711622839) (lf 69826438094895) (lf 837756396606275614)) (node (node (lf 46732801187861) (lf 108861181181966) (lf 46732801187861) (lf 46732801187861)) (lf 1459212463588810818) (lf 68727732084845) (lf 6862999529118679597084)) (node (node (lf 34636696870935) (lf 10335649818) (lf 34636696870935) (lf 34636696870935)) (lf 119861130461395) (lf 3408153) (lf 7896044228741662457902)) (node (node (lf 103365905588364) (lf 15972810860) (lf 103365905588364) (lf 103365905588364)) (lf 8389369947) (lf 3359063) (lf 17248092168))) (node (node (node (lf 10403045515) (lf 17248993398) (lf 10403045515) (lf 10403045515)) (lf 1126004373065261210) (lf 1153054011731607728) (lf 7527055287578597376016)) (node (node (lf 118208171532435) (lf 409620) (lf 118208171532435) (lf 118208171532435)) (lf 57729259970569) (lf 140204578824383) (lf 9371927859933582409756)) (node (node (lf 1318945) (lf 891803993469665318) (lf 1318945) (lf 1318945)) (lf 14497259730) (lf 3309863) (lf 8043618185729653817398)) (node (lf 1071961176731410574) (lf 14967070927) (lf 3228003) (lf 141296774479886))) (node (node (node (lf 918828892453707914) (lf 891787497707831304) (lf 918828892453707914) (lf 918828892453707914)) (lf 4228309023) (lf 140204444672215) (lf 7527046284777389129752)) (node (node (lf 32437673631771) (lf 693636812966674454) (lf 32437673631771) (lf 32437673631771)) (lf 14765654221) (lf 3219847) (lf 7600896314765679738910)) (node (node (lf 161631833489447) (lf 950322) (lf 161631833489447) (lf 161631833489447)) (lf 135804116164807) (lf 3195187) (lf 9371864833728054919240)) (node (lf 64324987412501) (lf 1810593) (lf 3178869) (lf 88520753217558))) (node (node (node (lf 9346855575561) (lf 76973598736396) (lf 9346855575561) (lf 9346855575561)) (lf 2105535) (lf 1153058410315055288) (lf 7526983236581629083676)) (node (node (lf 120409073868947) (lf 137449020801046) (lf 120409073868947) (lf 120409073868947)) (lf 5436465169) (lf 3326217) (lf 9372026940224896368670)) (node (node (lf 3959808011) (lf 13288439878) (lf 3959808011) (lf 3959808011)) (lf 16711885013) (lf 3260741) (lf 9372081013107238862932)) (node (lf 1107989974287311014) (lf 7449976939) (lf 3219847) (lf 11141390374)))) (node (node (node (node (lf 109961364504713) (lf 17248698450) (lf 109961364504713) (lf 109961364504713)) (lf 16711622809) (lf 140203907735727) (lf 6420169578360718196752)) (node (node (lf 30238650343447) (lf 9530408974) (lf 30238650343447) (lf 30238650343447)) (lf 1468216364308684866) (lf 114852675792889672121417788) (lf 7600896313666168111132)) (node (node (lf 52231030431771) (lf 137449289236506) (lf 52231030431771) (lf 52231030431771)) (lf 1744981) (lf 3522841) (lf 9371783754641110941742)) (node (node (lf 7449468967) (lf 15972860014) (lf 7449468967) (lf 7449468967)) (lf 14832853205) (lf 3391835) (lf 141296371826696))) (node (node (node (lf 42333143965709) (lf 115459526393938) (lf 42333143965709) (lf 42333143965709)) (lf 8389107771) (lf 66528305913909) (lf 7896044212248988041232)) (node (node (lf 963870386017198226) (lf 7248314388) (lf 963870386017198226) (lf 963870386017198226)) (lf 119310502125705) (lf 2105473) (lf 8043537107742221467678)) (node (node (lf 270353) (lf 130853024677926) (lf 270353) (lf 270353)) (lf 48934106587207) (lf 3522857) (lf 9371864826031473524794)) (node (lf 7583703057) (lf 778333) (lf 3178857) (lf 141297310679060))) (node (node (node (lf 43432789811215) (lf 9127215112) (lf 43432789811215) (lf 43432789811215)) (lf 12819325111) (lf 139654621749430) (lf 7379517368183718068248)) (node (node (lf 50029859659787) (lf 91269531746326) (lf 50029859659787) (lf 50029859659787)) (lf 52232104501263) (lf 3293443) (lf 9150422816960100646942)) (node (node (lf 12215189671) (lf 13288128580) (lf 12215189671) (lf 12215189671)) (lf 8191327264458147414166) (lf 3326259) (lf 9150666036628746534988)) (node (lf 1499191) (lf 2105553) (lf 3211639) (lf 1071945232067444758))) (node (node (node (lf 82209907429036952849055752) (lf 108861046964236) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1515697) (lf 69827377979451) (lf 8855148809891132719132)) (node (node (lf 8043618172539944263826) (lf 747682203894595610) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 7583965201) (lf 3211535) (lf 8855355982071061905448)) (node (node (lf 1342104577880981514) (lf 108858899759174) (lf 1342104577880981514) (lf 1342104577880981514)) (lf 67626206978075) (lf 3211591) (lf 9372081016405773746266)) (node (lf 1107989974220062870) (lf 1007723) (lf 3391869) (lf 1125991177113255974))))) (node (node (node (node (node (lf 1204363) (lf 1318980) (lf 1204363) (lf 1204363)) (lf 8120639541) (lf 62129722466349) (lf 3539325)) (node (node (lf 10403111059) (lf 9396125708) (lf 10403111059) (lf 10403111059)) (lf 2105505) (lf 13946306040904549089338) (lf 6862963500321660567580)) (node (node (lf 85837127663781805736280076) (lf 9076545766473557393434) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 14027399313) (lf 3490065) (lf 7527055302971760164908)) (node (node (lf 1417261) (lf 14093811794) (lf 1417261) (lf 1417261)) (lf 12765696389844770185242) (lf 3490121) (lf 88520216551438))) (node (node (node (lf 1812045835) (lf 1056876) (lf 1812045835) (lf 1812045835)) (lf 67624193450011) (lf 1144046262788145326) (lf 6346391609265000529936)) (node (node (lf 1252047979033116695) (lf 891797393312530452) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 14362935495) (lf 69827243729007) (lf 9297996768450533867548)) (node (node (lf 86441664369572614550798350) (lf 891803990382493734) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 64327672045637) (lf 3391773) (lf 8043618184630142189620)) (node (node (lf 97318524477583) (lf 137455463252086) (lf 97318524477583) (lf 97318524477583)) (lf 6376087639) (lf 3440993) (lf 17248124940))) (node (node (node (lf 95117487743115) (lf 1126030759531855982) (lf 95117487743115) (lf 95117487743115)) (lf 16980091061) (lf 2023543) (lf 9372080975723843518480)) (node (node (lf 48929945346069) (lf 884756) (lf 48929945346069) (lf 48929945346069)) (lf 972891882211819656) (lf 2105599) (lf 8043564129339985739806)) (node (node (lf 12148121769) (lf 557106) (lf 12148121769) (lf 12148121769)) (lf 52232641372183) (lf 3309867) (lf 8043744288718243676218)) (node (lf 16174686377) (lf 1827037) (lf 3244399) (lf 141301337702420))) (node (node (node (lf 113811198713999) (lf 9127690248) (lf 113811198713999) (lf 113811198713999)) (lf 516157) (lf 66528440393833) (lf 6198817663272125448220)) (node (node (lf 10404369013426501148682) (lf 108861718052886) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 131405532684431) (lf 3449251) (lf 9371864810638310735902)) (node (node (lf 10920940896786848227336) (lf 950340) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 8120901717) (lf 3408193) (lf 9372081008709192351820)) (node (lf 101717107859607) (lf 66528037642313) (lf 3408249) (lf 141297579343898)))) (node (node (node (node (lf 40133852274697) (lf 17247928388) (lf 40133852274697) (lf 40133852274697)) (lf 12416639157) (lf 69826572574799) (lf 3539327)) (node (node (lf 29139004497941) (lf 91268994875406) (lf 29139004497941) (lf 29139004497941)) (lf 680003) (lf 138555311210682) (lf 6862972507520915324956)) (node (node (lf 8117414157133615939724) (lf 891797395863027738) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1522266157712302146) (lf 3293461) (lf 7600878309163263246382)) (node (node (lf 11068532865974057410572) (lf 950376) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 999920078253867162) (lf 3277139) (lf 88519813398536))) (node (node (node (lf 221195) (lf 1319028) (lf 221195) (lf 221195)) (lf 8254873627) (lf 111225898279995991998988336) (lf 6420241635954756255760)) (node (node (lf 100615985504407) (lf 91266713174036) (lf 100615985504407) (lf 100615985504407)) (lf 40136939708425) (lf 115457138711704186097745982) (lf 8855419025868775440412)) (node (node (lf 8191210140627843104918) (lf 1107976775717650470) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 120960776315090) (lf 3490079) (lf 8855392017465150701620)) (node (lf 131403384938639) (lf 8523604055) (lf 3539297) (lf 141296773791758))) (node (node (node (lf 95118293082253) (lf 7748263089678137262088) (lf 95118293082253) (lf 95118293082253)) (lf 4228341807) (lf 1684415537923153974) (lf 8043483061248158040088)) (node (node (lf 972878685320454294) (lf 115455969345556) (lf 972878685320454294) (lf 972878685320454294)) (lf 59929625468997) (lf 3162371) (lf 8043600158137004769310)) (node (node (lf 30239724216359) (lf 852018) (lf 30239724216359) (lf 30239724216359)) (lf 119311441748167) (lf 3457325) (lf 9371927876426256826426)) (node (lf 168229171789875) (lf 1810649) (lf 3482023) (lf 17247928340))) (node (node (node (lf 927837191354318991) (lf 78074720927756) (lf 927837191354318991) (lf 927837191354318991)) (lf 96718788214909369626001440) (lf 113643749955257345633878072) (lf 6715326497336932417564)) (node (node (lf 102814874558611) (lf 130851950936086) (lf 102814874558611) (lf 102814874558611)) (lf 8781650092566125265038) (lf 3383707) (lf 9150566932148176764958)) (node (node (lf 12416524425) (lf 7785513028) (lf 12416524425) (lf 12416524425)) (lf 14564384981) (lf 3522881) (lf 9372081009808703979598)) (node (lf 135802505322663) (lf 1621361844068098120) (lf 3506553) (lf 945844442769276954)))) (node (node (node (node (lf 110512261177481) (lf 141300532576326) (lf 110512261177481) (lf 110512261177481)) (lf 16711622837) (lf 13503584177088541573166) (lf 1080962874132160564)) (node (node (lf 1243039680132481045) (lf 115458251046926) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 1459212463857246274) (lf 68727732084797) (lf 9371756723147742019612)) (node (node (lf 52228882915351) (lf 130852219371546) (lf 52228882915351) (lf 52228882915351)) (lf 117661972979858) (lf 3424537) (lf 8043618181331607306286)) (node (node (lf 1433647) (lf 950380) (lf 1433647) (lf 1433647)) (lf 6241869853) (lf 3424599) (lf 945844441561317384))) (node (node (node (lf 84671925944459) (lf 16778215457) (lf 84671925944459) (lf 84671925944459)) (lf 4094124085) (lf 140753663295664) (lf 8855220860888101011472)) (node (node (lf 118209782210711) (lf 6979731476) (lf 118209782210711) (lf 118209782210711)) (lf 99135164195684672269221896) (lf 9445881521099733975230) (lf 9372026939125384740892)) (node (node (lf 270367) (lf 115459861659686) (lf 270367) (lf 270367)) (lf 14765695186) (lf 3326247) (lf 9372062982216054931510)) (node (lf 7583703085) (lf 14967038159) (lf 3260771) (lf 141296774512654))) (node (node (node (lf 918828892453732493) (lf 74774038609928) (lf 918828892453732493) (lf 918828892453732493)) (lf 8523341879) (lf 140204444672183) (lf 7600842268271616311320)) (node (node (lf 50029859676187) (lf 8781343815899115896854) (lf 50029859676187) (lf 50029859676187)) (lf 120960239378572) (lf 3227907) (lf 7896044219945569435678)) (node (node (lf 161631833538599) (lf 16509747250) (lf 161631833538599) (lf 161631833538599)) (lf 118211661586583) (lf 3227955) (lf 9298239987019668127816)) (node (lf 11363716799950966136882) (lf 1777873) (lf 3277173) (lf 141297311350806))) (node (node (node (lf 44533509398537) (lf 91268860657676) (lf 44533509398537) (lf 44533509398537)) (lf 1548473) (lf 140754200232120) (lf 7600770212876601507868)) (node (node (lf 120409073868939) (lf 82471157596182) (lf 120409073868939) (lf 120409073868939)) (lf 7583965261) (lf 3178765) (lf 9372080983420424912926)) (node (node (lf 7181131823) (lf 13288505414) (lf 7181131823) (lf 7181131823)) (lf 16711885001) (lf 3293509) (lf 9372026971011221946454)) (node (lf 1107989974287310998) (lf 8255283307) (lf 3277179) (lf 17248337958)))) (node (node (node (node (lf 109962438246537) (lf 1319016) (lf 109962438246537) (lf 109962438246537)) (lf 1531963) (lf 140203773255855) (lf 6862891436130552741904)) (node (node (lf 47830836387863) (lf 135249460641806) (lf 47830836387863) (lf 47830836387863)) (lf 1468220762355195970) (lf 114852675792886373586534460) (lf 7896044218846057807900)) (node (node (lf 34636696838159) (lf 1107970178648178714) (lf 34636696838159) (lf 34636696838159)) (lf 64327135158341) (lf 3244315) (lf 9298239972726016966702)) (node (node (lf 4228243471) (lf 135255903092846) (lf 4228243471) (lf 4228243471)) (lf 16980353243) (lf 3490139) (lf 141296371859464))) (node (node (node (lf 42334217707533) (lf 17247862888) (lf 42334217707533) (lf 42334217707533)) (lf 8389107765) (lf 68727329169461) (lf 8043618164838932889616)) (node (node (lf 963870386419859607) (lf 13288128532) (lf 963870386419859607) (lf 963870386419859607)) (lf 118761216090310) (lf 1056895) (lf 6862963501421172195358)) (node (node (lf 1319071) (lf 11141021734) (lf 1319071) (lf 1319071)) (lf 65426915254343) (lf 3162411) (lf 8043708259921224646714)) (node (lf 11879702701) (lf 778329) (lf 3211625) (lf 17247535124))) (node (node (node (lf 43433863553039) (lf 9127362568) (lf 43433863553039) (lf 43433863553039)) (lf 12819325087) (lf 136356019486902) (lf 8043618169236979400728)) (node (node (lf 50031738740763) (lf 8781397859094644441110) (lf 50031738740763) (lf 50031738740763)) (lf 61028197523471) (lf 3318163) (lf 9297996769550045495326)) (node (node (lf 12215238823) (lf 14093533252) (lf 12215238823) (lf 12215238823)) (lf 9076798002144061571222) (lf 3391797) (lf 9298239989218691383372)) (node (lf 30239992635415) (lf 1712289) (lf 3252619) (lf 88520753315862))) (node (node (node (lf 79724190736521) (lf 891789699013197836) (lf 79724190736521) (lf 79724190736521)) (lf 1515681) (lf 68727732002907) (lf 9150296715071022415900)) (node (node (lf 8043618172539944263818) (lf 747682205102555162) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 14027448521) (lf 3375377) (lf 9298077839840896450600)) (node (node (lf 1342130966965370924) (lf 108859436662854) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 52232909905947) (lf 3260743) (lf 9298276037806919712880)) (node (lf 3825655861) (lf 68727060930667) (lf 3416479) (lf 1318962))))) (node (node (node (node (node (lf 1196170) (lf 2105412) (lf 1196170) (lf 1196170)) (lf 3825541145) (lf 68726792233005) (lf 3359103)) (node (node (lf 14161207443) (lf 9529622542) (lf 14161207443) (lf 14161207443)) (lf 9445588753034933305504) (lf 139654890217690) (lf 7527046286976412385308)) (node (node (lf 85837127663781805736230924) (lf 10335174682) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1728595) (lf 3522833) (lf 9371864818334892130348)) (node (node (lf 3288702989) (lf 135254024044626) (lf 3288702989) (lf 3288702989)) (lf 121510733439131) (lf 3539273) (lf 17247830049))) (node (node (node (lf 106507) (lf 2105452) (lf 106507) (lf 106507)) (lf 3959840795) (lf 139654017433774) (lf 6862900443329807499280)) (node (node (lf 87421443301523) (lf 10334978068) (lf 87421443301523) (lf 87421443301523)) (lf 14362984647) (lf 69827243663423) (lf 9371783744745506291740)) (node (node (lf 86441664369572614550765582) (lf 11140481062) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 51132995510293) (lf 3440925) (lf 7822320306140008218676)) (node (node (lf 131403519221927) (lf 115456506429522) (lf 131403519221927) (lf 131403519221927)) (lf 6376087631) (lf 3473761) (lf 141296640262156))) (node (node (node (lf 112709673787531) (lf 137449758998644) (lf 112709673787531) (lf 112709673787531)) (lf 12684992669) (lf 66528440148023) (lf 5829873772398985314328)) (node (node (lf 84628054252200188107210772) (lf 15972810772) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 118761216090248) (lf 2105597) (lf 8855220868584682405918)) (node (node (lf 1417385) (lf 13288128562) (lf 1417385) (lf 1417385)) (lf 65427317907479) (lf 3326251) (lf 8855419042361449857082)) (node (lf 32439284441139) (lf 1827033) (lf 3285391) (lf 17247830036))) (node (node (node (lf 783713206245908618) (lf 135249057988616) (lf 783713206245908618) (lf 783713206245908618)) (lf 516153) (lf 66528306077753) (lf 6346391615862070296604)) (node (node (lf 87421711769747) (lf 115458787917846) (lf 87421711769747) (lf 87421711769747)) (lf 1071978771065200838) (lf 3482023) (lf 8043708244528061857822)) (node (node (lf 11879653543) (lf 16509747268) (lf 11879653543) (lf 11879653543)) (lf 5973385241) (lf 3440961) (lf 9298140911126400680014)) (node (lf 135802102669479) (lf 66528037642281) (lf 3424633) (lf 10335035418)))) (node (node (node (node (lf 1188989885655154697) (lf 13288874054) (lf 1188989885655154697) (lf 1188989885655154697)) (lf 12416639145) (lf 69826572574767) (lf 711654507528044572)) (node (node (lf 46731190542357) (lf 9529868302) (lf 46731190542357) (lf 46731190542357)) (lf 11953868503918762827842) (lf 139654822838458) (lf 7527055294175667142684)) (node (node (lf 990895282853224588) (lf 115459056353306) (lf 990895282853224588) (lf 990895282853224588)) (lf 1522266157846519874) (lf 3326229) (lf 9371765740242601426990)) (node (node (lf 11879686285) (lf 16509747304) (lf 11879686285) (lf 11879686285)) (lf 1126021967399051418) (lf 3293523) (lf 891801246032773128))) (node (node (node (lf 9597722763) (lf 2105460) (lf 9597722763) (lf 9597722763)) (lf 104466222637210) (lf 111225898279995991730552880) (lf 7600833256674315042832)) (node (node (lf 118209782161559) (lf 1107976775717404692) (lf 118209782161559) (lf 118209782161559)) (lf 57729259986953) (lf 115457138711701987074490430) (lf 9150566931048665137180)) (node (node (lf 8191210140627843104910) (lf 108862791794726) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 120960776315090) (lf 3162407) (lf 9372026952319524274228)) (node (lf 855780697969049742) (lf 6376054815) (lf 3162467) (lf 10805690382))) (node (node (node (lf 918820095555379338) (lf 630578721601978376) (lf 918820095555379338) (lf 918820095555379338)) (lf 4228341791) (lf 1684412239320891446) (lf 6862900447727854010392)) (node (node (lf 972878685320454280) (lf 7785512980) (lf 972878685320454280) (lf 972878685320454280)) (lf 51132458639373) (lf 3187075) (lf 9150404802561591132190)) (node (node (lf 1324087980348211239) (lf 884786) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 135804250415303) (lf 3506479) (lf 9372026955618059157562)) (node (lf 168229171806259) (lf 1810641) (lf 3506545) (lf 141303753916436))) (node (node (node (lf 927837191354310794) (lf 891789696731086860) (lf 927837191354310794) (lf 927837191354310794)) (lf 1564857) (lf 140754200477912) (lf 6862900449926877265948)) (node (node (lf 120407060603027) (lf 10067279894) (lf 120407060603027) (lf 120407060603027)) (lf 5436465229) (lf 3178761) (lf 9298140884738121613342)) (node (node (lf 828759099802173576) (lf 115462009143366) (lf 828759099802173576) (lf 828759099802173576)) (lf 16711885015) (lf 3547567) (lf 9298239993616737894484)) (node (lf 135801968320663) (lf 1621357445551554600) (lf 3539321) (lf 1157560354500165658)))) (node (node (node (node (lf 110512261243017) (lf 1126008769299300422) (lf 110512261243017) (lf 110512261243017)) (lf 12416524441) (lf 13503521126143666798638) (lf 7526956208386795044880)) (node (node (lf 1243039680132513813) (lf 9530310670) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 1630279) (lf 68727732019261) (lf 6863008536317934354460)) (node (node (lf 34636696870927) (lf 10335715354) (lf 34636696870927) (lf 34636696870927)) (lf 119860996235410) (lf 3473689) (lf 8855274920576303972398)) (node (node (lf 3288719375) (lf 16509747308) (lf 3288719375) (lf 3288719375)) (lf 8389369933) (lf 3539287) (lf 1157540562082611208))) (node (node (node (lf 1155085) (lf 16778535034) (lf 1155085) (lf 1155085)) (lf 4094124077) (lf 68727597867093) (lf 7822230214356251344912)) (node (node (lf 819742003801809042) (lf 7785037844) (lf 819742003801809042) (lf 819742003801809042)) (lf 99135754527527676485877768) (lf 9445881521099197104318) (lf 9372080982320913285148)) (node (node (lf 270365) (lf 11140923430) (lf 270365) (lf 270365)) (lf 14765719765) (lf 3424553) (lf 9372080996614564446262)) (node (lf 3288670225) (lf 14967038111) (lf 3309923) (lf 141296774578190))) (node (node (node (lf 1171471) (lf 84671522357256) (lf 1171471) (lf 1171471)) (lf 4228243487) (lf 136905775308983) (lf 6862999526919656341528)) (node (node (lf 50029725442059) (lf 693636813771980822) (lf 50029725442059) (lf 50029725442059)) (lf 120960239378572) (lf 3260675) (lf 8043618172535514284062)) (node (node (lf 100617059377319) (lf 16778215474) (lf 100617059377319) (lf 100617059377319)) (lf 135804116164759) (lf 3277107) (lf 9372081006510169096264)) (node (lf 11363716799950966136852) (lf 2105561) (lf 3309941) (lf 88520753250326))) (node (node (node (lf 82209907429036952849072140) (lf 9395650572) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1548449) (lf 2056315) (lf 7895918118056491204636)) (node (node (lf 6862900449933387776138) (lf 9076870023447705403414) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 7583965257) (lf 3244301) (lf 7379517376979811090472)) (node (node (lf 7181033483) (lf 135253218738246) (lf 7181033483) (lf 7181033483)) (lf 16711884953) (lf 3342661) (lf 9372081014206750490710)) (node (lf 1107986675685179542) (lf 893035) (lf 3309947) (lf 141298385125414)))) (node (node (node (node (lf 109962438312073) (lf 2105448) (lf 109962438312073) (lf 109962438312073)) (lf 67624059232283) (lf 139654084813006) (lf 7600761199080276983824)) (node (node (lf 47832447000599) (lf 137448483930126) (lf 47832447000599) (lf 47832447000599)) (lf 1468220762757849154) (lf 1153060609606779068) (lf 8043618171436002656284)) (node (node (lf 52228882882575) (lf 84670180851738) (lf 52228882882575) (lf 52228882882575)) (lf 46734814781461) (lf 3277083) (lf 9372026949020989390894)) (node (node (lf 7449468943) (lf 137454926381166) (lf 7449468943) (lf 7449468943)) (lf 16980353237) (lf 3318163) (lf 141296371925000))) (node (node (node (lf 42334217805837) (lf 17247928424) (lf 42334217805837) (lf 42334217805837)) (lf 8389107757) (lf 1675407239156768852) (lf 7600977371862391160848)) (node (node (lf 1253401) (lf 108858899480596) (lf 1253401) (lf 1253401)) (lf 972891882211819656) (lf 1056893) (lf 7527046288075924013086)) (node (node (lf 1319069) (lf 135251071254566) (lf 1319069) (lf 1319069)) (lf 65426781003847) (lf 3195179) (lf 8855364999165921312826)) (node (lf 11879702697) (lf 778321) (lf 3309929) (lf 141300532297748))) (node (node (node (lf 43433863667727) (lf 108860778528776) (lf 43433863667727) (lf 43433863667727)) (lf 12819292335) (lf 1144050661371592886) (lf 9371864807339775852568)) (node (node (lf 50031738707979) (lf 10066739222) (lf 50031738707979) (lf 50031738707979)) (lf 12322920488879407095878) (lf 3326211) (lf 9371783745845017919518)) (node (node (lf 1384489) (lf 852036) (lf 1384489) (lf 1384489)) (lf 9076798002144061472918) (lf 3424565) (lf 9372026965513663807564)) (node (lf 65424633258023) (lf 9445732885817342951584) (lf 3277175) (lf 141297311449110))) (node (node (node (lf 7674638256168252850316) (lf 891789699818504204) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 2105529) (lf 68727731871803) (lf 9297870667660967264284)) (node (node (lf 8043618171440365453450) (lf 7305658335394219212826) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 16174948559) (lf 3408145) (lf 9371864816135868874792)) (node (node (lf 1342130966160048138) (lf 14093713490) (lf 1342130966160048138) (lf 1342130966160048138)) (lf 67626341195803) (lf 3293511) (lf 9372063014101892137072)) (node (lf 3825655833) (lf 68726792478797) (lf 3441021) (lf 2105394))))) (node (node (node (node (node (lf 1122313) (lf 115459526115396) (lf 1122313) (lf 1122313)) (lf 8120639529) (lf 1957999) (lf 3383707)) (node (node (lf 14161240211) (lf 82472901722126) (lf 14161240211) (lf 14161240211)) (lf 565315) (lf 139654890217658) (lf 9297933718055750565916)) (node (node (lf 121506572230797) (lf 10335322138) (lf 121506572230797) (lf 121506572230797)) (lf 50033618231379) (lf 3178773) (lf 9372026947921477763116)) (node (node (lf 4094009357) (lf 137453047332946) (lf 4094009357) (lf 4094009357)) (lf 138003407855771) (lf 3359055) (lf 17247862817))) (node (node (node (lf 1812062219) (lf 15973228654) (lf 1812062219) (lf 1812062219)) (lf 8254873651) (lf 1974385) (lf 7526983229984559317008)) (node (node (lf 100615582834835) (lf 891803990382395412) (lf 100615582834835) (lf 100615582834835)) (lf 1646665) (lf 115457138711704186634747998) (lf 8043699236229295472668)) (node (node (lf 87421577519247) (lf 11140628518) (lf 87421577519247) (lf 87421577519247)) (lf 64327672045589) (lf 3490077) (lf 8855355988668131672116)) (node (lf 105015105872015) (lf 8523604059) (lf 3490145) (lf 141296640294924))) (node (node (node (lf 95118293049483) (lf 630578715964833800) (lf 95118293049483) (lf 95118293049483)) (lf 16980091037) (lf 69826975031351) (lf 6862891440528599253016)) (node (node (lf 84628054252200188107210760) (lf 950292) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 59928820162629) (lf 2105593) (lf 8043591150937750011934)) (node (node (lf 1482921) (lf 108858899480626) (lf 1482921) (lf 1482921)) (lf 65426780905495) (lf 3375405) (lf 9150566947541339553850)) (node (lf 1378133375436881971) (lf 2105567) (lf 3408241) (lf 17247862804))) (node (node (node (lf 927828394321764490) (lf 74774039298056) (lf 927828394321764490) (lf 927828394321764490)) (lf 516145) (lf 113643749955258445950812216) (lf 6420178592157042720796)) (node (node (lf 102815008792731) (lf 10067181590) (lf 102815008792731) (lf 102815008792731)) (lf 999913480378695822) (lf 3514795) (lf 8043744273325080887326)) (node (node (lf 12416524455) (lf 16778215492) (lf 12416524455) (lf 12416524455)) (lf 8120901705) (lf 3473729) (lf 9371927887421373104206)) (node (lf 135802102669463) (lf 62129453998121) (lf 3449251) (lf 10805788698)))) (node (node (node (node (lf 1188989886728962057) (lf 17248600134) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 12416639129) (lf 62129856700463) (lf 837755297094647836)) (node (node (lf 46732801155093) (lf 9530015758) (lf 46732801155093) (lf 46732801155093)) (lf 1459208065542299714) (lf 2072701) (lf 7600842270470639566876)) (node (node (lf 17044242358287) (lf 10335617050) (lf 17044242358287) (lf 17044242358287)) (lf 120410953375891) (lf 3211543) (lf 7600896323561772761134)) (node (node (lf 12684992653) (lf 16778215528) (lf 12684992653) (lf 12684992653)) (lf 6241869901) (lf 3342675) (lf 10805641224))) (node (node (node (lf 10403029131) (lf 16510099574) (lf 10403029131) (lf 10403029131)) (lf 137451705696443) (lf 111225898279994892218925104) (lf 9371720687753653223440)) (node (node (lf 100615985488019) (lf 108856349179924) (lf 100615985488019) (lf 100615985488019)) (lf 57730333745221) (lf 140204578889967) (lf 9298140883638609985564)) (node (node (lf 8191210140627843072142) (lf 891803992932794406) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 120960776315090) (lf 3211559) (lf 9372080995515052818484)) (node (lf 1071961176731410598) (lf 8523603999) (lf 3195235) (lf 17248141326))) (node (node (node (lf 918828891648401546) (lf 630578722407284744) (lf 918828891648401546) (lf 918828891648401546)) (lf 8523341883) (lf 1684415537855774774) (lf 8043492068447412797464)) (node (node (lf 1269787) (lf 84672461881366) (lf 1269787) (lf 1269787)) (lf 59928551661581) (lf 3195139) (lf 7379535385880762466334)) (node (node (lf 161631296618535) (lf 15972810802) (lf 161631296618535) (lf 161631296618535)) (lf 122609976631495) (lf 3162419) (lf 9372080998813587701818)) (node (lf 1482805) (lf 2105565) (lf 3539313) (lf 10805755926))) (node (node (node (lf 1187857) (lf 9395404812) (lf 1187857) (lf 1187857)) (lf 1564833) (lf 140754200477880) (lf 7379409283991684235292)) (node (node (lf 102814874558603) (lf 135249997512726) (lf 102814874558603) (lf 102814874558603)) (lf 7583965263) (lf 3211529) (lf 9371927861033094037534)) (node (node (lf 3959808045) (lf 13288407110) (lf 3959808045) (lf 3959808045)) (lf 14564368585) (lf 3178821) (lf 9372026969911710318676)) (node (lf 855785096552431766) (lf 1621361843598065704) (lf 3187075) (lf 1157562553523453978)))) (node (node (node (node (lf 92369178460297) (lf 14094180434) (lf 92369178460297) (lf 92369178460297)) (lf 16711622825) (lf 140203907735759) (lf 5829873768000938803216)) (node (node (lf 1237015) (lf 9530343438) (lf 1237015) (lf 1237015)) (lf 12027664488512367419458) (lf 114852675792889672658288700) (lf 7379535384781250838556)) (node (node (lf 52228882915343) (lf 135250265948186) (lf 52228882915343) (lf 52228882915343)) (lf 119861130453138) (lf 3490073) (lf 9297996778346138517550)) (node (node (lf 3154436111) (lf 16778215532) (lf 3154436111) (lf 3154436111)) (lf 8389369885) (lf 3359067) (lf 88519813693448))) (node (node (node (lf 24740957921293) (lf 17249026170) (lf 24740957921293) (lf 24740957921293)) (lf 4094124061) (lf 68727597867061) (lf 7379517363785671557136)) (node (node (lf 963857191877664914) (lf 557076) (lf 963857191877664914) (lf 963857191877664914)) (lf 99135754527527676485861384) (lf 9445881518900173848766) (lf 6862945487022662680606)) (node (node (lf 270361) (lf 11140956198) (lf 270361) (lf 270361)) (lf 1761367) (lf 3457321) (lf 8043699252721969889338)) (node (lf 7583703081) (lf 14966972575) (lf 3342691) (lf 1157562552718147598))) (node (node (node (lf 25840603766799) (lf 91268592222216) (lf 25840603766799) (lf 25840603766799)) (lf 8523341855) (lf 139654621749462) (lf 7822230218754297856024)) (node (node (lf 50031738724379) (lf 9076491721079005593622) (lf 50031738724379) (lf 50031738724379)) (lf 1695823) (lf 3285391) (lf 8855274911780210950174)) (node (node (lf 11678318759) (lf 135247849947186) (lf 11678318759) (lf 11678318759)) (lf 135804116066455) (lf 3309875) (lf 9371927886321861476428)) (node (lf 12617973941) (lf 1777825) (lf 3342709) (lf 141297311383574))) (node (node (node (lf 82209907429036952849072136) (lf 9395798028) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 2105533) (lf 69827377979483) (lf 8043492070646436053020)) (node (node (lf 8043492070650799079562) (lf 1107967979625021462) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 5436416017) (lf 3326221) (lf 8043618178033072422952)) (node (node (lf 7181131787) (lf 137452242026566) (lf 7181131787) (lf 7181131787)) (lf 1794139) (lf 3162439) (lf 9372026973210245202010)) (node (lf 9076653869361651826838) (lf 909419) (lf 3375485) (lf 141298385190950)))) (node (node (node (node (lf 1138699) (lf 884769) (lf 1138699) (lf 1138699)) (lf 67624193450035) (lf 139654084812974) (lf 8043483056850111528976)) (node (node (lf 47832447049751) (lf 10066509844) (lf 47832447049751) (lf 47832447049751)) (lf 118211393167559) (lf 140754468700348) (lf 8855274910680699322396)) (node (node (lf 86441664234464075638292494) (lf 1107970178648211482) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 64327135158293) (lf 3293467) (lf 9371765743541136310324)) (node (node (lf 61026049777679) (lf 16509747316) (lf 61026049777679) (lf 61026049777679)) (lf 14832803997) (lf 3375457) (lf 141296639574028))) (node (node (node (lf 9887797121270329483274) (lf 137449758998632) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 8389107741) (lf 1675405039931916340) (lf 9371864802941729341456)) (node (node (lf 13745439023113) (lf 14093533204) (lf 13745439023113) (lf 13745439023113)) (lf 114362699792520) (lf 1056889) (lf 8043555122140730982430)) (node (node (lf 1319065) (lf 137450094542886) (lf 1319065) (lf 1319065)) (lf 47834326425623) (lf 3244331) (lf 9298086856935755857978)) (node (lf 11879702673) (lf 1056857) (lf 3342697) (lf 1318932))) (node (node (node (lf 9961593105864873598986) (lf 891787500258377736) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 12819292319) (lf 139654554370230) (lf 9372026936926361485336)) (node (node (lf 10404224882845128286218) (lf 10066886678) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 100949364644900102929432590) (lf 3350935) (lf 7600977379558972555294)) (node (node (lf 57727112241161) (lf 884804) (lf 57727112241161) (lf 57727112241161)) (lf 5973401685) (lf 3350935) (lf 9298276018015710412876)) (node (lf 65424633258007) (lf 876611) (lf 3309943) (lf 1157560354231730198))) (node (node (node (lf 7674638256168252850312) (lf 115458116829196) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1450145) (lf 69827243499579) (lf 9371657643955939688476)) (node (node (lf 15944730714125) (lf 91269800181786) (lf 15944730714125) (lf 15944730714125)) (lf 14027448465) (lf 3440913) (lf 9298239969427482083368)) (node (node (lf 1342130966965354506) (lf 14093746258) (lf 1342130966965354506) (lf 1342130966965354506)) (lf 67626072694811) (lf 3342663) (lf 9372081028500401651824)) (node (lf 3825639465) (lf 68727060930637) (lf 3473789) (lf 17247928370))))))
set_option maxRecDepth 524288 in
private def p15449 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x21404181d7065e0424396876f0d2610dc3e5408184fa09dc0eb84c909861cb426284c309921dfc263877d086e02021d6c09d0ee5039e3b780e70e59046e26284c309921dfc1e783c704ee09c4016802f139208c41c687b70e9a11f43bb40ad8992130c140827100aa06b40cb871c8153132426183d913f2108a053c5130bce13fa052c4e5015a132426184c70efa029427480a9014e020c37886b30ee61c7c22e84450a4a1fb2056c4e5012e00d426484c3050609dc1388005005a00bc08d80ef0d661bc427e85470e3e02b43b983ad0a22131426184c90efe08fc1cb8135097209dc13881030a42149c27584e70a5218040908497049a11d4118874c8a8f131426184c90efe08fc1cb813509720f3c1e382510a8e040c290852709d6139c29486010242125c1d48475071a1dda2a3c4c30992149613b82710a230344116874c89fb130c26484c50efe131c3be827d04ee10dc0eb872c89d30f3c141827709ca020c084411b879e0a0c13b811a89cb0a0c13e83d50195138e2d485168773132426181ab083d041611f810481031ffc3fb827d04e21f740f78080847b074c2cf421f8a26179c2d141d589ca14020e9c6070a5107162a8818b8be21762093c9db0391047e01780ee81d3132426284c301d21dfc201870881d3132426183ff080a1c1a073c43713ad02060ed871e80df13a42824051936a0f82025c4c709861d84264875d00961bf41f2881c8097020401a84c3098e1d84262876309921d7425c804b0ea20bd41f18051028a1c12028c1b3080208f40c5842f0b8e1522025c081006a130c262876309921d740258007002618fc09c81b905f201e427e84e10a92014439481430e0a100411e818a80a3130c02580150cba004c31f84c70ec213143b1843701cd012e26184c70ec213143b1827d04ee012c21b81d70e51012e0408035098e130c3b084c50ec60f641ea8283050209f4037863f00fe00b402586a900a20e5c11f81430e52080c074808b140503a609a852480970f64140828300fe01540408035098613143b184c90eba12e41ea83cf04fa09dc02587050366100411e87870f36062c2a3854b09d6139429485ff019a1f1c084849b0cba02fc06783b90fae047c09386e280df02041e7828304ee01bc074814300a6013c08dc02f021103a626183d5050609f43948a0301cf131c2618761040613143b1823b09921d740dc8139010212e41e7828304fa09dc13883690236022c3548109005e0754270855b0bf2074c073826b0aca138c2f28467088603ac0028739010607140f9871e81cf130c26287630972144437180e701d21ce43ab821f0722125a288c4c3049a03ac39c41d5898e130c3b08203098a1d8c11d84c90eba06e409c84b90ac609ac07580050e72039412686e28237131c261876106d2080c2628763047613243ae82f9037204e4040803509720f1c141827103aa156c27084fd0a22158c03a80c504d6015404b811b025e1b8a040c28104ee064426184c70ec213243ae883b07c61d441f286fd010218fc2628763079e0a0c13b870508021e9c01b8a0881030f64141828100260202504c10d0d5120ee13b8281098613243ae84c50ec620ec20081910e0916b62d683e0940f148c2fd8510940b13942e44a03819a1972399c08700091a4e047808d0d251c7e41684c3098e1ccc262873504fa09dc21b81d70e3d2806041800493ff271c2bb47cd8bf617e22b9c59d0ae5162e27485188adf1f3423187c48a5b0f842b785ef0b5913561e7828304ee0432186c30d0002162c2e284d489db14b42f784ec93fb14bc0a949fb898a130c242838713911a1e0ed84d08d07021c0188004846b1a0c11c82350d0d1a0e341823d0d4527e61e382e681df09c41e3812c81d703bc075800493ef00bc02749f5827a04220ddc1bb032103ee1b7832e81f303ec00180f888671324180843293e713242194415885210524f8c4e90b5527be0aa81ee8c0b138c2f245a789ce169c1e04447878a0b9a0fdc1fb088e09ac25685610abb181c302450f8be2143a28dc5db0a35149608281d50a4a179c2ae45418b8a15024f6c4af08bd12b625d84ac93d71304216826b0b92172c2b345c78bf6171a2c8c6070b21161e30385868b5f16bc1f0457d8b3a15f22a2c029032e060226fc4df0a8927a626c85428a67137c29949e78a660a7426f857e89f317c427c44d189a2054a26bc55509ae279626a800093c70a4c266c56f099a132e265800086170a2c18549e1938e1622283c5ef0a0d27760ee833d13b916362ce858c8b670f8418585b313bf17142c5452f87c214bc2f885ae93bb0a2c18681cd13b716342ce8556833f067c0a949c9898a130c4e4848693b307744e7c3e1139e0732268c52f09a215440e649d7811e1f2a4eac1dd0399274e2d983e089e717bc27949d183a20f840e589cf8b6627362e28554939726bc0bf49c984ee09c411644d389a600024e3c5ef0add271626384c306a2115a4e1c22503992706016807b00d126fe0a989b7936e14ba26dc3e10b6a136626d84d9000126f60168004937700ac0c049b9853a15e62bc89b789a2133e2678000936b16bc4d9c5f10af126b61f089ad030114fe2ed853e8b6316c41f049b189a214bc0a949af87c226b629f85db0b6126ae2f8852e935300ac0cc83f70301269e144880e87cf0bd40db83e70859) (q (ReplayFast.packedGroup 6 0x44321807f008e1d541f180a91079011e26284c3098e1e04022801301521c041f2883c8023131426184c70f02011414183d5079e09dc0238011021a1ad419a80a90ee220f43e587a901220f9401b872f0e02050c3844011800e011417c81b90272004414a84c50986131c3c0803500f21414280856d0b9616ac2c2851500921d541f18367056901260038011098a130c2638781008a12e414183d5079e0f1c13883350ee20d8c02480a90f6a20f440583e5064a1c041e080150cc2039410484e1018d02a626284c3098e1e041ea83cf066a1dc413e827701f501263e587bb08460c6c4e287c2808f00440248047015103ee21c80ef83ae1cba054c7cb098a130c263878107aa0f3c13e82770846075c39784390ee227141974047898a130c01a80a90eaa0a0c13e83d5019a19841e780fb008d02a626184c5050609f41ea80cd0cc2131c3c08045001602a43ce83270f11012626184c5050609f41ea80cd0cc20f3c13b810d0092011e35a808d09d100461ec83d500220b0c02384c3098a0f641408283002201fc32184c70f0201143aa83e30f621e6403887a480931e7c3c480710f55011e26284c3008e1ad41ec82810506004403f80490c8502a61b482f9037204e41f1800b00f20adc282856d0b09012626184c5050609f41ea80cd0cc20f641e782bd066a1d543b8800b011a1e22023c4c50986012405486f3008e0012054c283078e09c4097811b0259012626284c301521d541ec82810506004403f8643098a130c14183d5079e0f1c13e8277019a0424330811b010e03b4005832f06b21de43ca8771060e1dd2023c4c3098a0f641408283002201fc3218045078e011c02482e70e121d8c3b5840301dd02a600883d507b203ec26184c505020a0c03f8643079e0f1c13e827704e203343c487ab0f7a0424330800905b6046c38087c9025e1ee405486f3013227bc39a40fb898a130c14183d5079e09f413b80cd021219840178005010e03ec0eb8771011e1cba008c4c50986131c3c0804507b20f5400883e305761d52008c011023a011426284c309720f641e387b110260b6c175842d05de0d72175c011023a001c26284c3098e1e042e485cf0b9615b429c82eb0cc200543808163840e058a175c5150bd21e1440984c50986131c3c084b907aa0f1c104836908d2031c2218347012e117208ec045098a130c0db81b90e02004c3214011800e131426184c70f02011425c875505ea0d9c08e8661107a1ec440987c5064e0adc2c185a90b9a0b6c21683e703721c04008864285b7131426183d9078e101c16d82eb0ed50c9e26284c307aa0f3c19484e8823b131426184c70f0212e4104875506ce001c08e8097026e031c02282f50a3215b42c282b50b560f641e387b1064e0f0416c835d85ce1daa193c045098a130c3aa82f5000e131c3c08367012e04dc10480c70a3215b42c282b70972145c2d485eb08d60f541e7832309d1047626284c30eaa001c14183c704e204bc37984e50cc220f43d887d3023a04cc26284c3098e1e041b3804507c60bd425c83d5079e0f1c104809b0eea0d7422184690bca17ac2f385a90b46145c1e080c9064e13a619a877089cf16a4281407583720be403a44e1825e0474379445d86ba1dd2072c4c3098a198414183d5079e09dc08d81090d6a02343b8832d010a0d4c00280e5016d0eb60178732820b0d4c05b404b820a012a090c1210d621a9406d867e8243048436e80d30e9503a6074822b044a2002074c7ef044e1f8a052c04b01d20292090c0d701a21bba052c4c3050209dc3d38191014a188401e862e814b00e401d8688808b132426183cf050609dc02280a5021a1aca082c0e90f4d029602283d9079e029416a804a81df01643d940a5808a0a0413b80a501de1e9a052c0450992130c1408277007a0292077c19101d1039e074804a814b0644383408b80622802022c4c5098613243bf84c70efa00d4052865f026e0da410483ad0e5a022c077808b0986132402286f1014a197c09b83cf050609dc08480cf005e03ac07380050e9a17dc076824d09d61ddc29483a90241039e26284c309921dfc263877d075a1cb421b823b097200bc07580050e9a03b43bb839108fa125a045c4c5098613243bf84c70efa0eb43968437008a1bc4052865f04120da401a84b904fa09c404b80990e3e07cc22184670bc61384291808b0d66117401780e70009022e09b83970116041222ec3cf050609dc08444238ade1f2a1d6c27d04ee075a08fc5cb0a6d046e04180af805e0012040c5e70a250116072827d04e2020402281f3015e0012022c0e5000a130c2648271078e0a0c040804503da04ac052865f01cf021c07340818986131c22c808081cf131426184c90efe131c3be83d5079e09f413b81d7065e039a040c71f01ca020400240ef8d660e5c0458105140e0312058c56504d5020626184c709921df41ea83c7050609c404084450ee602c41ad808702550396141802d023d020626184c9014a197c1ea83c70102020c04387df06b60eb2040c3c7050609c4040812a815b0f3c141827701ca0422040c4c3099202b2022c4c3099202040228005015b0294211865e808b13242618283050209c4016802f023606b4077871d0de2015c32080450086012c07480ad0fe9108e26284c309921dfc263877d07aa0f3c141827d04ee) (ReplayFast.packedGroup 6 0x130c1e783c7061e0adc1c580f1090d0fa6302849c82f7274c4e681c881f72094414881d085205ec40e882d100a132426384c507b20f541e7877b01f6118c15d8831138a2064195831b0ed905ee40280ef07b20f3c168882d103a10a41f48287098a130c2028491106e121c10d85b10a7e05ec0c981990ba50fa614384c9098e17743ac86f9086a0fa4296828c8bbb132426384c50eb61bec1f2875e8bb70a2426d45c18da61b2404e864c85070a0c2e045d9844e273a2e9c1570fe517461f888288a23077c28845cb805a06422ddc169003914ee25a85ac89470a3c4e3853a889316ec0e5440b84ee09c4117412d88c61122075c57b0521011629682908023128c23a83cf078e0114075840b002220c44e2838881d71324262812c808b03ac20680448b930a2c4e745c78af60fba2e2c82910321fcc145819913f9170e0cc81528b831c3c26484c30e32102c38a440988120f822ddc9db061516e62d784b907dd16de4db8150894b05a40ab449b903a203c154880488cb00940be442f83720be411f8397026a18042e68499093610ac2178465094a09aa2dac387010e0c5211ec1930a4105be0c9816f047916ae12e81f28ab308942ac45a98fa61f4414245a583260764181423d847a056a2d1c3370b430c64189459f870e021c18b439b83be0732070c9e509c203820fcc48d090e0e6c0fc459d88c60fba2cdc31b088116660ae85248b2f07740e44593838210c22c2c33d0271160e17e82a088430b8c1508433084100fe0c4803e8b030c242bdc2a7066e0a8a136c3370539090e19b844e83f3090c23641f583f209b40fa456f844a27522b6c2a9051d15ae11289d08ad3057c0a84567899a0a3a2b2c42907d9158e07b813d020e0f7227bc4f70ae9158625084888abf07840a9455b8a1e028a2acc1dd06051416282826a8aab065c0a9405180a204e22a5c4a1090d15260cb817c8a8f0aa409c454183b205740ac453982d2052229bc463087d142e28583e08a6b13642ab81c8841b08340f9452b83a20722294c1a502cb05940ab4527896a153a292c1cf0291148e155813883870bf40e189f28a4307640ad451f866e0b5c152451d8356055a093c31f03a2049c1844519854e0b5c1504411863a104228bc15d0326055a289c4630a2316bc0c5844c8a1b0c6c184450b8b1a0c22255c4cf136604e2208c30913c20a4a129c43b039507ee502849e826f094c0fd40ed882203b2024c137009101fe25e807e85270a1c1494469897e11a2081c135020512a625d84a8894f12ec25544678976129a146c28705190a461438290851f0a1c147429b897e119a14bc289052d04e6144829a80f304e403c442f898210ba064c1370191031609b80c4818f04dc0634497897a125a24dc4bd0935126625e84988857130421545098b52166a282c5a90a5500062af80008a07157c2ac45018abe143227bc55f09ed13c62af84f089fb167428f44fb8b3a142a27ac5e70b2513be2f3858089d717ec2cc44e98c0e165a272c5c50ba513862e2851c89bb171428444d58bb613d225cc5f10b7512de2f884ee896b17bc2e844b38bde16e21f0c5b507c10f062d583c0893f16941e0449d8b460f02239c5a1078111c62cf83c084d715a4135446f8ace09aa000c4dd00010c26145830880ef04e403b429d85120a72092c133024902460a0809080eb04e403a407d828201f2085c13d021504be09d812e825704ec0954431899210c2065c13f019511b6262849e88d7131c239445d898612da216c4c708e1108e263846e881f131c2364129827604a21f3c4c309690d9e26184b286c7131424e435d8bce14d21acc48f09150c9e13583c113e215aa192c56104d50c1e135856d0ad50c0e0e6818105eb15042aa40f385c60a92027c02d00f6013a077c3f110490046077801101e5011602284c9098a0bd2079c4c5098603ca17ac73d08f21da214cc5790531043626384c308b2115c0ec833702190bbe231844c85d7113416dc57b05a717142ee42c18b8a17ca15fc9af0a890af61448298856f0f3c1e3838d010e0e22086c28902190ad62ed85c281cf20c441284a301cd03ee26484c7098a03ea10fc2d7068e087a141c0eb0992130c39e840d0e8108f60ec89ce843f0a244dc412d8e2a11e438d412383b6273a08ec5f10b8104364f38152821316dc1f040fb8ef61bfc1f48752802311fc23e801081e703bc3b384790ec903be26284c30e761d0423b873e81db102c31980590d8903ae208840f00890396318863d00ba189a066c05900b61b0a056c4c50986121c079848481530afc1e982c0814b13042164091860601f203fc23f0931012e1e0823d0249012610483690782087c0624011809200440168055098a130c0228283079e09dc03f800700f60014321804b027206e417c80770d6a13ec08480eb015a03b430380cf0e9e1bcc3bc8529049a0ea4091407f84fa09dc26184c507aa0f3c19a8771098e1e0407d84c3098a0a0c13e83d5019a19841e783350ee209dc3ce87cb011a02fc35a87dd02360422024c3cf07b20b4c024404b898a130c1ea83cf04fa09dc19a877100960244077404b898a130c1ea83cf066a1dc4263878104fa09dc07d87ca80931314261828104ee1d8c0c88709009600f426a86b4808f0f641e7828104ee064416a80a48023131426184c70f02011414183d90502))) (q (q (ReplayFast.packedGroup 6 0x1034069861b05f20bc434f84170d3111fe1da836904120f4413a847506c60a0425e837d06f20504098813d07b609fc2d385eb13e60a6c249832708d2034c30d81b90d3d11a60a0813b0c4a06e436b426987a209d423a836305020ed41e4826f07ce101c1b3844308d209a223cc13b027a1b6406986a0850304ec09e828088d3050409e840d01a6095430d868b05f2106434f440d828204ec31282f905e21b5c20b86d0876b04ec09e813f0c8e034c326426984ce0994134837d06f204ec098813d07b609fc1b485a70bd617344f9829b092210ac36b80d30d3d087623a83c904de04941f3840706ce110c1e8827506c6050409d813107b609fc09f89f308d2087436a863b0e92196c3a38745097a08fc104836903720be41da806f0b160c1c08a8111044701d407f80c4843b050409d8131043a088c14180d10dd61bb4314840d0dd111a60a08131027a04fc34e86af0d5a187c32586ab043a088c206c4bd04120da40dc82f9060e0ed62f685cf0536124421543af81a20e5c3764283827604f409f864f01a2192a13bc4bf04120da41f48468824b0f4413a847506c6050409d813d07b609fc0908283076a18ec0928277037211da13bc13d0d3a0f4413a847506c61d241cb823f02761b541d78257097604c41ed827f04ee0c1c30584ad0886103423bc9f30e891036098813f0cb6050431d83d704f60be41938369085a1d1a13bc13f0cb60f5c10482010e8e084c39141b187b609fc4f9412587a209d423a8363027604f40908283076a1a743a4823f0daa0ebc12b81410c7612ec1ed827f080e10c43a2840d03720be413b813f0cb6050431d813b0daa04c413f826f035e06c402a81250e62055437b8009040a11be03b81d508dd049604c81fd0a0a0492141c13b027a11fc23c8282876b04ec09e847705030a0436d430985420a941538337061104ce014854881c304d409980e080a30a241548050816702cc1da812a8427084c23545e9804e00022f3c02b00010bee15182fb054913764f284dd139a025406b81ca8bcb0c6c29b45e3863a0c2a2eec3f10b5910562d882b5082916ce14585b28bb3171400f804d87b60f441688141027a01322e9c33f03b6049a033c1410276019a2e8c0290f59101604380ad0809041609d813f010a04122e2c0250f4116f604080b08b07135c0e6457d828204fc37a8659001218da17fc2b105521e32031c2ff00c5158e14384d88a831fc40f087ce8a5b06e417c80a4814f08241b480c7014e01da28fc05704aa04921b7c28712b1063e1b7836b054506360c6818f050913e618d83098612278414841a7805a069c032825f02b50c061808583086110ce219858313e507a60f4815a89e30cfc18444c980fa005c04885ba898f14e4105810c80fb083c0ac4063837e018c03e4301860210c2262c1ab02b5130e1ab80b88937116422f836d08d51196278857487df0aac147400f817e003a1efc46307be0fba226c2a9052110d61948290881700a40004405845e03d21efc57d0b790f761ef84ce87b30ed409443d587f217621e7c4af08ad070e20f84250386055a1e3c0bd03b202e21dcc1db0b6d06ce20081b286b702141aa8312842f085c23540ab8156032a101c203086e0a6a0d9c1b3085501a60358069076a02cc12f803102550c3e1fa846481470dd4235405f89f2143c02f851f014507960f28158802300442b1430380220f72142c01105090ade2668290850700cc376428181a61a8a13ec02109b109de38b871908ee1c4a138c441061616342ea410d82d20562085c28709b503ee0e8817a81e316bc25c856481df076419b812681d3157425340e78d4e1b840688736815b021c1c380f6809f199435f80d70d75011e25c818b07de150422640338e9203443574011898613140238487106e00cc418804f0022132420e82e30f5e131c22c81d9104a0fcc20f819300521ff41138302809f00cc41884c90986004420f8193083a0b5c1ec83c705ce203c1dc810d0fe500ce00884c30992107402782e30f5e00a42628047090e20dc41283f3083e064c3fe82270065013e26184c5008e121c41b882507e61324008841f032610741ec83c7134e0b9c1dc87f3021214cc0a981dd0ff9011e26484c30022107c0c9841d05ae131410d840b090a0ddc02387af05c60ee440787f3021a27ec418881913ba1ff2023c82507ea130c10d84c90022107c0c980290067060429f8805050e16c2008c3d9098a130c1e3801105d2011c2428487139200c40788004802303ec1ea804f07b20b140b4828104e206bc00984c5098609dc0088069006208b424380e880230f541ec804f01f60aec15282c502d200440198005015a011e07d8047028a0c3c07340479052013c07d83d507b20b140b482bb098e130c22c89c503b203bc2e24033898e130c1ea83c704fa09c4043808306b607bc22c401187aa0f6402780fb05760a9414182c502d20a0413881af0026131426183cf04ee042c0198047000a0adc24282311052004441b428381f60f5402783d9058a004c0a2830f079e09dc02989f713e903a607482831051039e41480e7106d013e07d8145104a174441480fb02ba0f641e783c705a2051c402882d103a0a1c2148405059e16b43d184b307da0ac424d87910542013c17444058992131c262875b0eb210dc393430f87b20f3c16842b7898a) (ReplayFast.packedGroup 6 0x19bc14f80a7102a15e414b4049828204ec1ed827f0092189403581b100660ed404f847906d204c409d813d009219b41c9804b00de04841d385a70b9a180430480d502821894308807304ea0f4436b84d9014a01d4203848d094e119c1b1826308c6125c14040a5881214b203ac13b028201243128033076a04f4336809f08f20da40258393026201bc09083a70dae169c039827507a201d4246836280eb04ec09e8121050212242178429108501be01983b5013e11e41b4804b027604f4024866d01aa0e4c3088073026209d41ed83d104fe03242d3860100de10c436b846d050201fc1fd84da80df0f6c13f89f30276012403a86d1080e012c01983b5013e11e41b4813d0cda0e4c09880c90782162c03784710b0e08240a0862507ae0f6c23482f701a21b3c00382c3052a0b7203ac407009600cc1da809f08f20da409d813d009219b41c9813101920f042d385cd041203540a086250c2209ec13f807508361b5c23480a507ca1adc068800702da13640ad855703b207343fd40d18b1601bc13440c98066027c23c813b027a0124039827507a20e9436880750dae029c1b18841107e0a0420083e5009e051435b40a784ea0f44236848a80ef11741e483db05ca0d4440b407587b609fc20b8430809704ec02483db04fe1304025406b85f2012e4f986d6809309d41e8846d009204f401980d303621a7c0258073091221044218429107d01260a0813d0066034c30d81b10d3e0be409d804b024212ec02483a9076a01cc1eb827b026209d41e88407094e1824246836305020e442d3836908d611e2025c13d0066034c1ed827f009627cc34f404b809204f401980d3076a01cc1eb827b027604fc025806b00ea11e41a480cd0d2a02ec04c87e1095e10b203ac407028204f4069861b0d16015c17c81b90982183c06c83a9076a04c41b480750b4e11c42a685cd03a60684052851f07ca02642db406b8066034c1e4826f00d5012e024803301a60f24137804b00d71174221806b08f201d401983b506d208240a0813d01a6186c17c81b9098201241d4813104ea0f4413b832707ca1a042368281046a08ec0a1869080d709bc09e80d3076a09ec09d827504fe04fc1a480cd0d2a02ec04c87d50fb210a42d4404b828204f4069861b05f213041d483b50262101c20d869900b201d403584790692033434a869b01320d84025406b86d201aa03ac13d04ea0f441c8846d0d4501ae0a0813d0c360be40dc84c107ae04c41ed85a708e20f042e6858700de029416f807707c60a5400382c30d2d01260a0813d0066034c30d860f01b20ed4039813b04ce095c08a811104aa0944090868b0d2a0d9c1a4869f08f20be4053800909b21a042988155029a0de43fc84af06f900ce03583db04fe11dc09f806b0cb6027c3a380c9027a1a740a0863b02761b54098827507a200cc0dc8369041208fc0248119022e044c13584e709c6088a024c23f072e0be40dc836904120c9c1e08115022201bc03a80ff0091032603583db04fe130423b403388da00ca035c073028204ec098813d0506039c06882370c5201ac1dd83bf06c20da437386eb01920334090811f024a0874183412587ae04ec10282170d71047e1eb827b0c1612a4221842c819b0f5c13d84510859032609d813d0492093c3658349024101ae09d80e701a205043148237050601cc098813d04421ae400481b5040a08ac090806b0dd2130417c80cd04921b2c1a486eb07ca032403c84ff06ba058a064c205036a002407f80c90a2a047c0b140cd840a06d4004826b024a139c126406b828204ec314813107b609fc218841706ce1b9403586c305e20334125878308dd08ae1418205028204ec0688629036a002411b813107b609fc25d824f024a0c1c13580ff0c16139c03c83bd05f2129c37484070861088609d80e701a20504314828300e604c409e827507a208ac110826503fa082436586eb03621ba417c834902420e5422184550dce0eac25486090b4e11b41d7439587ae09ec216434987ae09ec229842c844308841a4437d84f609bc0f8437984fe09bc0d7436787b609fc20c84308693039c0688141027618a41a4821d837208721a4c0e701a204ec1eb8349042e1baa1a4c0e701a204ec098822b046e06c437483070c0609d41e8846d01ce08dc0688073027604f41d786ed00fe125c21b84010d8e050c02742f780160bdc134c0c9049b03fc03c422b8276130410ec1b10dd1039e09e827507a2039c23686ae824b00240da85bd0191039e09d813d0cee09341418239013e1ab410484bd027a050430f813107b609fc4f986ab03720c1c301813d07b601cc09d83d1024a12641ca82d101cd049609e827f07b627cc355813b07fe039c1ed83d105a1027e1eb827b08d501ce1e4826f08ea04941b3821d08a61144039822b027604fc05d83d104ea11d41b186d50e921d0c398809f0faa12443ed407388ea0f24137836708860f9c1e8827506c604ec098813f06f20dfc1be8269076a0a0425e807301a610342e086d306c2127427a834880e712f409d813f01760504098813d0cda186c34a869b013207f4128836106921f542ca8591092a162c192847100e6031a134c13b027a11f210ec12507a209d423a8363027604f410e826908fb036c06b847d0cf909a623a83c904de0d9c22183e7028204f423c826908fe)) (q (ReplayFast.packedGroup 6 0x1634106407987e2011618e8287008a0a9c088406d800603cc0d584c505c601e40364123844a048a110c22504d106f61fa816f935e0894128816f1375050e23084a108ad0466143825e811302244a181430112084404482230512252c4a8811904ed050e0448943011206f445880e10512252c4a882a90652050a0dec089128606f445982a9044222d2111c0891299084646e80851291083e46e80831209081e108846a81c303844a441bd8446252a070c08712090226044895f037a02240708289116e256c04383f50ad6241a0dec08912c50386044895f037a022414480e1116e0fd411289d112c506f619f808907ea258c06a831f116d01be0e8831f13a601bc12c89d081c3237c0418906819f2604043891281130a2404480cf05520384461832903a20a442ba85730a060f840e58177014d03860448992819f2624044c3f5060e02241fa8289019e0bdc06e82a9008903764738083121d011618e8044819f0b74044c289041e0374015822513ca273414f80dd044a0a24107802b13ca27341cd85e70b7e15d42bf8097019e02241fa81bd13160aa42b6829102720b2c163840306320c8419b834307da0fac18884bf040e0ddc14d80e107d1037610782f9012e0fd414482d506520374187c97d010e243a16ac915010e0b52107c3f50512083c17c82ea860f00ac2ed42f987ea0cfc17c831d01a90be61fa833f00a2230217bc2f7010e021446742f7921a020c472425180560942178c911010e25fa0dec28903790bae45f808711490b964d2808511e50b7e4d2808712390b764528083113d0b564c188c711da088c4c542c582ba0ee214fc1d1039501ae175806a808313dc020426d85ae09b214bc31b09e1008e0118000850b0fd401285da8477009c11d4283863a0c6c46641c1838227ca140c31d063621c213bc31b089909ae2ab81ca835b07440d64269832e1a1a133c3f502fd09961f884da84c7009c26d425f8052136a12cc4e504360ddc1ac844084af0fd42b542558ab61542128c22502fd09360ac85a502ad092e1fa85ae849307b40ac423f83a2024a11dc00109ba163c18542218636088211cc2ab057908d619489a484570c6c18e88c6823315cc08c4229899a01ca111c31d0552088614889ff043b0cfc09c421787ea083e2f38108841b1604148420586d60cd2101c3f90b59080615481eb850e01120eac5e703a70fdc08441c5838a0bba0dec02b044a272a069c2ab01a506e60f581a902b506d612c82848367056c10681568363118c288418f8696063c18941ad844a072a0d0c1c9013a024a0b6c3c3078a0cd20b1c3cd07a60cd20a6c4af0909050e2f381378aea0a42099c4d70395032e10780ca824b149c2204121938e01ca08fc4af08b1044608882a2823b0a1c1f080d50ae603aa08cc3f507c1045e1fa8896822b0a444ff813882270e641814111866e0352078c33307960cc2073c1db02f50376154804481b708a41bf844881b30fc420a40d58516142a069c2870acd034625d8136819b0fc407840c980561562008c02f002102ce0b484c881570a1c269403f804a00fa053c2890001029601083dc8147083c055409f83120c3a03fc39700fd01e612f80b280ef0a241b740758432028a039c2b1052101be18f85b280d70d1c09c404f837a09740aa81ac808f118c023404b8b6214fc099404986a20c5a019c11d0825001e09d813d01f2001c3f3400983260192003c3d704f6050409d8131027a09d41e8813f00e600cc02480db01ae191430b81b10cf2130417c804b0012101c0038121091a093c1b184a70cfa15741c8847106d211ac33d40078012101c025813d0066012406d81410276035c30b81b10cf20be4260813104ea0f4403a80070a5a173403585a6800f00cc02480db01ae01d4004804b027a050409d8617036219e417c84c101ba01cc1eb827b026209d41e88007088612bc1b188410cfa0e44200849d009e1814235867b07ca080c33181430cd1001e09e813b07ae09ec13a83d1085a19ec1f1866f000e01bc035c39100d501be03a8407027a050409d861705f206e4260860d026209d41e8849f03aa281403c842b09a6135403581b307fe0102003c3d707b6001c1624009827a00cc02480db0276035c0d8867900e609d41ed83d108da19f4004848910820ffc1688670801304f4019804901b604ec06b806f0cd20f4413a846d0cfa08e41c8804b0282185c0d8867905f206e4260813f0c8a01cc09883db00ea11cc24f87cd03aa12641ff84010ce2013c16a8035028601e4004866280df012409d803301b6035c09e83d104ea11b433e82390722012c0a08617036219e417c81b9098204fc32283c9026209bc100806f08ba110c03a849d064e181412482030cd60d2433d4075827a04ec09f864506c20da433a80cd0cf501be019804901b604ec09f813d01ae191410083d104ea11b433e82390722012c0a08617036219e417c81b9098218340398131024212241278841108a09ac19383fb087614241b0850b0701012e019804901b604f409d80d7079209bc1d183a706f60e9433a81210ce601dc09e80330092035c06d813b04ea0f44025823900d711b433e404b809200cc06d80d7027604f41d38121074a19cc20d86670496101c09f8645074619d4066867b0412050430b81b10cf20be40dc860d01ba01cc09889eb07c6) (ReplayFast.packedGroup 6 0xe8423641b5841606d2104c28b09b1068e1fa818082cb068c0b241e9835207a20afc56902be13b414f412b859e04aa071c02701c507fe11981ff064905c61b9840e82670ec418140e183b60384099817081a30eac06841d585160c320e3c289053102ce13c80b282e706641fb89fc808b065c014804481c3136c0708173008905d60ef8174837b0fd449b41a783ba15520bbc28703a905c60ed85af09b6273c4d5817102a505d612a839a82070fd40814023850e008a09bc0a7026d018e1fb83f91339006e031801a826705dc0ba84d080bf089402f839a80ff0fdc03f412b804a278a091c38b000d0486012886a823f009c44940e3821e038a081c3f9132d03ae18d820c81cf0fe411382be81bb0fdc47540bb83b202ea06dc5d70b35035e14381210bb9003e158815f00e6119400740c789ae0e6a03fc5af03c226ac2e1404583b626fa020c0890082011445d40418112011403f804101062422020c08900820114471407f811201fc022894480ff0114044807f12e102a62a784b50a6d01fe0448045050e095c4b94045808a22c403f80450082083a03fc02b015201fa04ac35701e501fe03f809481530c740544095808a010446e407f810a2524022c04100fe0b7406380d703a2088c2ea831d00de140c295843f008a11840ec807f008203742ea807f00821794474808301b6247a022c045018e088c2ea831d01ae074421f846100de140c29581d900fe025404180db01ce246a022c0c70446175418e80d703a210fc2cd806f0a0614ac222804507fa1042073c1d10bca245a06dc35708b5025606b80c70446175403785030a56076403f804101ba07442cd8491063a10fc23080950bca23ac478811f11dd035e03f804111da020c48a40c780fe010417b409583a20ca414383f10bba274428389c7096a025404980eb052601cc21f8441046e0e5c10482cf018e281c081407f81ce230c07380410056089406b80db00de088c28085030baa01fa06bc1d101ad036e02080e705c9035e143813280ff0c744c9898903a2166c21f80db012602540e5820906d2035c03f85e30bfa162404089c700e6031a073c287042d02f610d81cc80df0c7412c4041817a230c02080bd00de0baa020c3f50082039c143812281cf02f445840e183b6160a067c3f512e102f6020806f050e02f406781db01c2136401582f081c3155c29589c305bd033e4a680bd808201bc14383f5017a076c067808701c2136401580fb122903862ab852b122a155c2a18531044a09440e381830b320542067c0fb130502f603782e10056038202fc28709ad010602082f911510106073808701120a1c020805f126224bc491825711f9017e0378089025625144b883f5034d010602f80e7010e010414388ff124a24dc12b893a8083021c02088971222253403681a700f70fdc4c84041810e025c14380bd120a252c4a8802b111a0ca4114885902d2056403d804110e902f61fa8087050e02f40b78914817b0fd40378287065207440d3830f111201b406785dd0a0e271c049829100e602f415385bb10a9069e143816e80bf039c0438089050e017c0d388a7114622bc0de88bc834f017c07380870112069c143802913ca13844bd890b128e0ca4087822503a21374071405f8052017c17c82e111550be6037828705d6230c0de88b080bf039c02f81a7126d0ad61fb810a80bf00a417089930652021c14389891222009c08784cf0452017c0b4886281cf01bc0738932834f0fd408c40e7834e01bc17c802b01c200a44bf83f5130600ac14382eb12fa224c0e88329055e260421485dd13a216c425a821b044e05c415a8441130e039c20942f980de25fc170c3f502150abe29481ab0841069e037808912d905561948072817f02fc049412b92da021c484407b80f6069c09581550036005c15c80ca825701ec00189c100ca0b84095429f8562003a02fc15902ae076402f429b86a20a92075c2af06420a42054c287015101e6297855480df01e4075829f00de0a6c18482e313220fdc037804511850a7e037889681d701e4075829b80de0a0a0d0c3f702dd01e6037808912e101be1fa806f034201e2138c02510e906860448045128901060c482cf01fe010414940f1850e0b3c01089e281d70a1c14d40e7891e152a054c00104b101e603788b080d3089c0e6401381e60b8c0d584c50a3a01a400982a080bf064c02f406f850e022414f831b01d60744138837705f201bc05480790446155c2ea81c90b3610fc2f281d903b61244230893d023e24fa03cc92d07ea039a037c1d1050e0224037822300f2155c2ea81cb0b36086c113848f09162672037c3f500de2744113897681530a7c0758305063607440d0827106ee0be407885290152088c21985570baa07242cd81d907fe05640a3872a81530a1c0448307028e05a442e80a905621c92183c0890a3a056444881d9005214d217cc1d1011225bc11185570baa072c2cd82270436123c245898e84e30c6c0e881a1050e178c13889df07fa274a0d0c411052615d4280850303410b562c685de859708944d440eb87ea0a7c18d82d50596231414385dd01aa271c07542d5853e0c6c165830905c60964143840b11090b2e04488ba858f0d3415c82a2853f0a1c0448973118e0c7403c830913320b8c44c829b881609662c785750419088e18e81118ae6)))) (q (q (q (ReplayFast.packedGroup 6 0x257c0328961027610a44b181d107e2032448381650602068401582250c26051c12640c98082050c03289610082250c04188df0276021c4ad828b116e257c1f88963063e03ec07681db124d01960a1804101e60cdc0328083010e250c45b88df12b60abc49381db024e258a032c04100ca01b61fa895e80cb050c0208907027e0894036892705c601944b280950536237c4ad81db0b9101962b781dd019215440c9818b00c9050e020808912b10506020888e81db0a2c1f885dd01aa12cc19b82a3054a0a9c16b80ed0ac904fe020894280d31484034413d808222da09dc04112b904ce23185c705dd04161138491020904c61438228813b0d8404e412f85c60a82095c2870255049601588fe82470bf42124113895e126a082c125039503fe2b9858d01d503de020800481eb0dd410c842c81d312ec12780e903fd03be154843480eb021403a40ed8a2e0362072c53b0a6d034624789df139a12bc0a6848706ee086c129830a80f70aa403d8546818b022400240bd87ea218a05dc1a9038609840ad406b88c60d1c0ef806a81730f4c22340b786a2006204ec1fd013a031201cc241007102a60e880a90b2d02d616783ee815b118c2dc405781ee015c07e409b805e02661fa888280f70cdc2d0829080eb0d4c00c406780ce23bc1a9897480cf0d441aa88e28033006418b4065884a0a94250824280bb12bc20f405b87620ba202bc25b025d014e179842a809b014c02682830469014e4b4896b063e22e2026c8b90506232a021c3a505da083201fc043002d00f60128872806710a401985ae80770aa414640038006085a01cc003036900de001818c8033000c15283b105f60c4c0c7811280230fcc24889d309ca0b0421e81430901002e1b8807508d6079c05c400980060e64196835105f604cc152400787ea01ea001c3db07a20b4440180070012000c1678820801300d42e240038032000c005803b001200dc008809b01321f9c143813b027a00c4056881700ca1fea008c039002100de09e813f006e192201dc7ad00120a1c269853f099613cc4108189046600fc02b8010806f050409f8651006e185201cc141027604f401c8671006e189a01cc141027604f401e803b0c2d00660038009027a1efc41080ff059e06243424011828204ec09e86bd0cca00e43114007828204f400480530f41000e12a827504de08bc00383c9027604f41e88003035e03d402e820f0f421fec0048835009a1eb41fc82270016001c2ec8377079204c41ed84d90a86155c2fa817f030201a41cd81cb090606140c38193033a03440088019105e0d441734051866e0142005c00b0f9d00660a0813b0e221b4c02b86388023050409d813d0022039400c8703006e1a3200cc05700b61b7a005c7fb0032002c082880c80bb00c40cf401987b60f5c00581050576006403385d9010a017200cc141027e006202ec13b027e02dc19b8059851212aa005c05d10720f5c13d827507a20cbc0eb87c103a2016402e8083027604fc05a81d9001501760fb882b00ba1efa032c1d509b20ddc2ab80bd000d017609d813f016a03bc05b40598fd604f413a826f027e08b411286550e420234348400b900e0f5c13d814104ea0f4409f883906561f040eb852b03a20ca42ab86350cae15cc14882a7001600643c9404d850e200a008c141027600440268059007a188c02e862a80b3050409d813d0c32017430b404d827604f401d805900721992008c0110072048a008c141027a18b401e861c8007000c03240098ff60024112804d0fcd00260048011032605140ab4011830617640bc85430ac6200a004c00901761fc2004c009000609ec09d827504fe09bc09f80b5016e07c41aa801081771f3c13d826f03de002400f80ed0ff6076c11b82c5101a0f5c0a083db027e005c3c782c30afa088c40482ad0f15019e111880280cb06bc0cf8254801308c40a0813b001208c4076880d0fe201943e780670a7a26ac0a981db0ff5019e0c1815e80cb060c0a0813b00ca019c0c982d7017614f40afc5d902bd02ee09d813f136626ac14e8153066e02ea118c0ed046e060c2e887ad0fe2065c4f4815f84662082091c13b027a1a3c02b867281db09d402681af02820f44137813f045a048c08280ed08da05142438017095e200c417878f0fe21f3c3df854102be206a076c0ed104d06be1e4827507a209bc0d7404d84ea09fc118827504fe013212ac3c904ea0f44137822f0712001a118c19f005e0642091c3c904ea0f441378122833f04ec09e827504de1012076c27504fe067c2e580ec835f08c41c6800681db03b43d6419f81da09fc1378407035e050409d80650f5903b61e483db080e015417480ed04ea09fc1528351009b0134008c19100060f241e8802f0021013613a827f009a0642076c3db080e067c2c980ec833f04ec09f810503ee02d40ec819d00aa17440c183f702fa14f44d5819f0fe107de1e4827507a209bc041812281db09bc1e4840708ba06741ed805505d209fc0d7827b027604fc0fb80ed0ca61b0438580990f9d03b613d826f03ee050409d80ed105e1504386401187160042091c22d024508de144880c84670fd40be422385fe1e5c155881080230f5c1e4813b04ea0f6c1378007002208b208ac2a90229084e1b68212842f0dac1ce8302841f00bc1c6420d871e11cc27583828417) (ReplayFast.packedGroup 6 0x155c0c98068803b007400c810700ea24f44b2898d00ca23bc4a9803f10ca00a405581310a360c642da831500220ddc071401d80320074013c927127a010405b401d80ea016c1a88965131a254c4cd8995007e267c1f8842910ca058415880d7011a12e421c83ea803304f400c801d124e249449f893b044e0fe40d18109138e140c1cd88d906a60a8c153815a803b00740138943129625544a888dd07f2118c03b817306a60a8c014816102ea064c29f82a70972271c0be83eb051e100c4a6402780ea009a023c145134203ec464402791e2239c476822700520fe40e2401d803a01f44aa401d880e077c00e8337068a0a8c1538027005202cc0c081b5018e20cc4d085bf0bc2118c09983eb089606dc074401d803a009e059898e803b077c0598181134217841774019888601d400c8927126a07d4492893b126e23640ef801d0b3e0cdc1fa819e8033019403a8443007e006419b8027008e07dc4744047828e01b408280110b6a0c640c083f50aea26240398862804f250c4a58951129a21640d082b1008d007649a893b08c6110c0088027021e007442b8131065222a200ec0930d9a03d40b8842302d600720f9c3f1011907160e2807682db051444e4141828202da0adc4351151055e03a88de827b001c0a340b3844e00a4063407d87f2051a01fc0b302d21294048815904ba07cc263807d007d02ce0b480b3094a16ac0ac410786a2041a03bc15b02ae07640ae8076805f16d4017820480b70a9417d82e900b605b41884107827a0194189400b810a002a02bc1d1033500be01780870786041c1c28056827f076c09f4209937a21fa103c9bd1101080e015801083ff001c096409581e6019c4728095130907be0f7895683fb0fd446141a7815e21da056c029015a069a091c4af02460172024c53f0595002e1aa835b00160f3a004c04906a20b1c004831283ef00a40f741f187ea0422025c3f50312012a0c5c3f7031507be1fa812c82a30fdc080c02b025902a608085a3015102360a8808c83cf077c0af41d791ae23440ce88d483ab0c7403941d3847a06520e5c227032907160c98194837f03342ab41b583be066a0a8c1d90299053e4d589b3095e05440a781d9032627b413684248363033413541af938e05d2056c0cd0a6101de03b80ac81cb01dc07240c180ee03020d1c0770405023603b808c834301dc125419f80ee06c20cec0770a25031e03b80c6806701dc019419b80ee14d20cac0771359063e03b827c808b01dc022418d80ee074a0b7c07702dd01fe03b807e809701dc02540e780ee039a0c5c07704c503ee03b80fa830f01dc2f3418580ee17a20c0c077081505fe03b84ce82f701dc4f2410980ee04220bcc07713a505d603b85ac82e701dc2d8416580ee0f820b0c0770b5d000603b800082bf01dc4e740ff80ee2762066c07709b100ee0ee813e8023033448380770076057c00889150636274c2d683e113be271c07f8909052e233c124816910aa01cc48740ff81fe00420afc0770022245c48a85ad138e042426f89d309ca0c6c020803b121e01cc29b8855039e129429c80050326060c00f817c828f01dc12f40e180ee038208ac3df0b0900ee47f80110fca1fa44838041114a0c744828147121224540e885d3119e243c07781150aea0cdc19c850100760f1c11f414780ee00440208005003e0004037403b80ee0c6c154817b039215442ab854f136615cc2c684b5057a00ec185859b08f6010a066c3f51221004603b890d02be051c0668909018a019400f83170626245448883770632004448c813d04ca244a0afc905122e0334484890702be233c48782a900d624520afc077120e051c0668909121a0214002801f121e0c4c1548319056d053603b817a828f241c48780cd12120cdc15485470aee271c48a8435114904fe03b8172819b2434066890f121a0cdc1a98351119e245c48281df027d051603b83d482870ca4054413f922a0404452413d895e0f3c1b88128827707740ed88ee826b254c07689a2825b01dc26d407980ee0fd403c412988ae081c22f4077850e0a2c144895912b601dc066c065003100b6016809080ef01dc14380cc80ef0a1c45b807706a6237c1a8896512c60cdc4a1828703be04044ae412784361582082c10f044a05d2080c1c50a55036616780d881db089c13440df831612e4231812d07d61284213841c81b3128c04f40ad815a15ec28940cd8516256a064c50d05aa0bba048c0650009018603280b6802f007400b8061037e0242061c205073e03f2060c02509b502fe14381d2816312bc4f6821308b1028618f80a0811b05640ad815d03260232050c28b0475024e1ec8129076e0a9203ec21500f900ce1f88032811b036428c80cc8113091c1054065819203b40438041120e01940a08127027600a4076813f027a0c140208089021e08940d682210aa2155c2a785530a1e12e427d84fd096a14fc07180df06ee04d41c981010286068c13381950336024c18c808d06220cdc050409383a2041405f8441012612f420080c301820c9405884e906ba13bc1c08161077a0acc1f6412781da021409341438082257a093c04111bd03b60768065028200a41458041041201b41f040e3844a038a076c04112b50326020896280cb04fc09e80410192241c032896112c603b449382cb05ea06b2076c1430082)) (q (ReplayFast.packedGroup 6 0x1a200bc00b015a038400b80450116045a00bc0170036012a005c00b00a2080c00c83f500da033c026806100f5002e070801b0096040c003803b00160112025c5db0095014607080170206033c01d80450116017200bc0c110f2176c00b8014808f004446080510b3d0096112807e8037080c341805a802f018c43780171101003e007801580fa011a007c015001e000c00d8883108e213c42583f50652047200dc015017a0302007c00f11062124423884f109a0fd41948200801f009400785db014e0fd42ba885310ce03bc434400f90a22184007885e802b0054001808711060fd40b285731102006c0394087800600940858083800200c61fa8033009a096200ac0650106220c1fa81650ae6021c018801510fd021e436887d02aa21ea041c065004a042c00083f50afe15d404182ab0a460a4419b831906260132041c979117a05544bd401b850221fa00ac2ab002a006c437407f805606c203ec02510ed01de1fa89888097000c067887912e2012c08080e100ee004203dc989050a220203cc207112901de00188910116238a03ac11b002101be4ca80ad112d013e027811280d300cc01d83f503ba0cf44c480c91325019e2578123084a02e417383b30251017602d806700ba01b401981170132029c2ba802704ee0c6c078898880bb12bc0b081091356053c281815d00ba054c0ec80b10936052413c8273032101760ae81930296017409181c903821492033c05b03fd018e012887e80b700a409040238046016a030c2a9026d017e0ee80a880b715d42bf807a80930744050404780da04b201fc2ad12b900be017859e80770fd44ca4031855605844d981390b4607aa00ec02b037e06b200dc0250215005e1548015863a07aa009c2ad00b100160328015002e24940098011000a00c444680af10ea012c4a640178026004400a84a5128601940c980af129a21d400e801a802b004c0088015002e010404180e111bd005e0098011015e00140188017007600fc442886b063a04ac44b403f8302163c2ba806f01d6231a01dc013002200140188015034e223c025895e802f004c0088005006202bc00a8003112621fc0cb818f0a86027c4bf40158026004403280af000a00c401f8015111622a4493803f030201ba00ac0af094a05a400b801b02b20a9c15c81d90196028c00a803b0456044414885570ae207340e489df0436073c185853906ee06ec12280f8807725744b1806d116e259418f803a807f000c4ad893310fe006c25282a7032603644bf403b83a2039200dc01b0541005612481ed002a130a00dc4a502d2006a009c101002601b4013831b04b206140038117025e03cc153833709f1009e1fa89928027000c0198003002624cc4a4895b008225fc0b9853f00060894128854503120824449401380062524013801300670fd44bf40138006004c08f803e804f000c4c083f7000626044a48027000605bc4a44027926601240b9401d854e0362001c07500c2000a00cc2030259000e023800280130fd44a640038032000c10181ef001203cc19b812f054e0b8c4a5895101be05fa001c019004e000c00e8009060a0a5404a81dd028a23c200ec0e10007009c00188d9003a24f2013c009003204bc1538003004e00ec01885b500660c6410d80e1008a07ac07f88e08077009c00480f3066e038402281790076273446b88f7035a2282022c3f511d100ee0ee80ff044a075a013c009025e0a9c46c8027006216d40198319043624f41cd85570ae60a444934027801224f409280f3066e04bc15382e3004e24a402f8900804f24ec00880df044a15441cd40198032237400c894f00121a0c01380190332254c2af89ab002200ac0bf40278032000c490817711f1006600180090032009c46d88f50d06234c11280dd01fd009e00c88ef0076009a019c0870b3e0e1c06185b4804f006400188d88033000c00c80e112710066001801901c224f40048031004e021c2cf8387066e077c1fb818d02be05e4281821b05a603f404480328033000c09f80191282240c49580bf0a0606b4456401980fe0062013c07f003b077c00e4019824a006415a88fa80330fdc013400380120abc022894f00120abc022899b008a002415788eb00b60024157801900120abc003859f069e0cdc2da838702c605e400189cd05a600ca01fc225007d016e0088225005600241578007007d011e3418008808b05440048683002100fe0e9815e802f12940b48017000900ce0ef839b024e113a013c22503cd003e194812a8013002400781411135003e004800f00ea221a007c009111a077c0b68009111a077c44c8117112a06740af8337044a003a00ec145127d00660ef8063008d003e2cf8010801300240198019060a007403a88f10052065c0078211016d0076019801d0032268c014819712a6003e1fc81ca801300cc00e8019004e04d41a880451296010400483131162216418c800e80670074019803f020e01d4477403f803a0a5401980670b3e004403a818b11d500ce04b801d003200cc0838953132a065c09d89b1034100ce00c801d000e0424299855503b2076c4a9894f1296065c4a6835108be12840194027928603b44b3401d803201d400e815711ba23b44738143113d007600c81e100f203844a640198032009c00e80610032268c4b289530052089c1fc8563032a) (ReplayFast.packedGroup 4 0x5640ec81e3006e004c0a4401980ce069400c8167009d00660dc81e5095e044c01b8149007207e2006c2ad00d5000603680210002033c001808280030084000800505560034008810308ea15fc2c78575047204e405a828f05220cdc411881f06be167c02180330bc607f2006c00500e200840048185014a03342bf8575096e155c0368019019e0aac0698239016a01640068291059a0b2416c8823103e0d940128225093a023c0e68081013900660018030800b002c0024013839e066a002c1bd017a00140678169004e03140ac801f03b2002402b81fc801f118c154802b030e004c0e380d30aea16fc0f8833b06820bb403983eb0b3a0c8c0db81fb00a5002e00c800f005a002c019810303fa001c036811707ea00a44c9806f030205ec0e880d101b5002e0848019005a002c0708181020201d4443400f8032002c0178035020607f41fa800f132600740084035800605e40ba8173021227344e3853f00ca00d444288bb116e039c2a288c9044a011a01ac003006a00fc0c08899112203bc03c403f92c6223c0d680e70022003c4b3402f803200b600489430232223200dc08513790066016800a801f046c017400b801609c4004800f000a176c4a24017807e216a005c00f000a002c2218065002e00641fa806d03fa033c4c9807700be))) (q (q (ReplayFast.packedGroup 3 0x244de803c801f00040d7400d80020422004c0291115001e00f8001021500160008160800704b4000c0770206001c0018001022e06ac0e184af0076128400282af019e13140ec82ad001200cc19e858505b6113a004c103000e000c00081170356070c25780bb03660abc067801b0116021404c8011004601b2001c00b037900060008009013600440018026801303dc0364003801a033c0048003006601240fe400d80aa00040038103052a0fd40148883003200ec00681a903d212c4212821f0089003601d83f5001226241fa8993103e208c0038407000a0ab400680450026057408a8033075a257c00780108027) (ReplayFast.packedGroup 2 0x258445b896312be0c7c0e8801903e60026001896d001e25bc004885d117607544ac4009801600244a28013821a076425281930122007c006801b09be073c00981830a71006619f80188007000c00f8733040500760058008800300040b7401b8002053200cc00101a9004e000817c8013249c0008041025a)) (q (ReplayFast.packedGroup 1 0x1c0484001803a250c00180010022046c00a40038016237c0068003055e06044474003800600144d9895b0012087400980168017237c001895b12ba) (ReplayFast.packedGroup 0 0x2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15449 : (runProg 6 (evenMask 217) (s15449,get4 s15449 0) p15449).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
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
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 53] [63] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h37 h50 h51 h57 h66 h67 h74 h82 h85 h89 h101 h114 h115 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u116 := (R u114 (R u113 (R u82 Z2552 82) 113) 114)
  have u122 := (R u114 (R u113 (R u82 Z2557 82) 113) 114)
  have u98 := (R u114 (R u113 (R u82 Z2558 82) 113) 114)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s15449 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R Z6532 u89 89),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,(R u32 Z1425 32),Z2749,Z3878⟩,⟨⟨Z405,(R (R (R Z7010 u37 37) u101 101) u116 116),Z405,Z405⟩,(R u96 Z1656 96),(R Z3126 u57 57),Z5077⟩,⟨⟨Z677,(R Z7417 u116 116),Z677,Z677⟩,(R u112 Z2073 112),Z3395,Z5417⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),(R (R Z7799 u37 37) u101 101),(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,(R Z2316 u37 37),Z3654,Z5872⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z6610 u37 37) u101 101) u118 118),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u21 Z1480 21),(R (R Z2836 u115 115) u117 117),Z4767⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R Z7186 u74 74),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,(R (R (R Z1814 u67 67) u97 97) u115 115),Z3211,Z5145⟩,⟨⟨Z747,(R (R Z7578 u89 89) u98 98),Z747,Z747⟩,Z2151,Z3451,Z5601⟩,⟨⟨Z1173,(R (R (R Z7816 u37 37) u101 101) u122 122),Z1173,Z1173⟩,(R u112 Z2390 112),Z3759,(R (R Z6070 u37 37) u101 101)⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z6686 u118 118),(R Z272 u2 2),(R Z272 u2 2)⟩,(R u96 Z1546 96),(R (R Z2971 u50 50) u57 57),Z4900⟩,⟨⟨Z568,(R (R (R (R Z7266 u37 37) u74 74) u101 101) u116 116),Z568,Z568⟩,(R (R Z1868 u98 98) u116 116),(R u48 (R u32 Z3284 32) 48),Z5227⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z7630 u122 122),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z2206,Z3522,Z5731⟩,⟨(R u96 Z1242 96),(R u48 Z2471 48),Z3820,(R Z6206 u74 74)⟩⟩,⟨⟨⟨Z329,(R Z6853 u122 122),Z329,Z329⟩,(R u96 Z1605 96),Z3052,Z5056⟩,⟨⟨(R Z640 u9 9),(R Z7360 u98 98),(R Z640 u9 9),(R Z640 u9 9)⟩,Z2021,Z3331,Z5280⟩,⟨⟨(R Z1010 u18 18),(R (R (R Z7744 u37 37) u98 98) u101 101),(R Z1010 u18 18),(R Z1010 u18 18)⟩,(R u48 Z2249 48),Z3614,Z5815⟩,⟨Z1380,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z3857,Z6290⟩⟩⟩,⟨⟨⟨⟨Z158,(R (R Z6546 u98 98) u116 116),Z158,Z158⟩,(R u32 Z1432 32),Z2789,Z3885⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R (R Z7074 u37 37) u101 101),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,(R u49 (R u1 Z1675 1) 49),(R Z3155 u117 117),Z5101⟩,⟨⟨(R Z720 u74 74),(R (R Z7453 u37 37) u101 101),(R Z720 u74 74),(R Z720 u74 74)⟩,(R (R Z2107 u9 9) u57 57),Z3417,Z5508⟩,⟨⟨(R u21 Z1105 21),(R (R (R (R Z7803 u37 37) u101 101) u116 116) u118 118),(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R Z2342 u101 101),Z3697,(R Z5964 u74 74)⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),(R (R Z6616 u37 37) u101 101),(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,Z1485,Z2841,Z4779⟩,⟨⟨Z542,(R (R (R Z7219 u37 37) u74 74) u101 101),Z542,Z542⟩,Z1821,Z3234,Z5164⟩,⟨⟨Z772,(R (R Z7591 u98 98) u116 116),Z772,Z772⟩,Z2156,Z3460,Z5624⟩,⟨Z1192,(R u48 Z2405 48),Z3763,(R Z6092 u122 122)⟩⟩,⟨⟨⟨Z282,Z6722,Z282,Z282⟩,(R u32 Z1573 32),(R (R Z3020 u51 51) u57 57),Z4912⟩,⟨⟨Z591,(R (R (R Z7271 u37 37) u74 74) u101 101),Z591,Z591⟩,Z1937,(R u112 (R u96 Z3310 96) 112),Z5247⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),(R (R (R Z7705 u37 37) u89 89) u101 101),(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,Z2212,Z3528,Z5745⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R u112 Z2476 112),Z3829,(R Z6220 u74 74)⟩⟩,⟨⟨⟨(R Z349 u67 67),(R (R Z6875 u118 118) u122 122),(R Z349 u67 67),(R Z349 u67 67)⟩,(R u32 Z1631 32),Z3077,Z5060⟩,⟨⟨Z648,(R (R (R Z7372 u37 37) u101 101) u118 118),Z648,Z648⟩,(R Z2027 u101 101),Z3339,Z5303⟩,⟨⟨(R u82 Z1018 82),(R (R Z7749 u98 98) u118 118),(R u82 Z1018 82),(R u82 Z1018 82)⟩,(R u48 Z2261 48),Z3618,Z5833⟩,⟨Z1403,Z2648,Z3862,(R (R Z6319 u37 37) u101 101)⟩⟩⟩,⟨⟨⟨⟨Z184,(R Z6578 u116 116),Z184,Z184⟩,(R u96 Z1446 96),Z2807,Z4211⟩,⟨⟨Z478,(R (R Z7137 u37 37) u101 101),Z478,Z478⟩,(R (R Z1736 u2 2) u50 50),Z3163,Z5116⟩,⟨⟨Z736,(R (R (R Z7463 u37 37) u101 101) u118 118),Z736,Z736⟩,(R (R Z2130 u97 97) u121 121),Z3433,Z5536⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R (R (R Z7808 u37 37) u101 101) u118 118),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,(R u48 Z2351 48),Z3716,(R (R Z6000 u37 37) u101 101)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z6624 u37 37) u101 101),(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1516 u85 85),(R Z2890 u118 118),Z4817⟩,⟨⟨Z551,(R (R (R (R Z7240 u37 37) u74 74) u89 89) u101 101),Z551,Z551⟩,Z1834,Z3252,Z5186⟩,⟨⟨Z777,(R Z7602 u122 122),Z777,Z777⟩,(R (R (R Z2186 u74 74) u98 98) u122 122),Z3505,Z5658⟩,⟨(R Z1198 u85 85),(R u112 Z2429 112),Z3769,(R Z6148 u116 116)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z6755 u74 74),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u32 Z1578 32),Z3031,Z4957⟩,⟨⟨Z621,(R Z7301 u116 116),Z621,Z621⟩,(R (R (R Z1971 u98 98) u101 101) u118 118),Z3320,Z5260⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R (R Z7709 u37 37) u89 89) u101 101) u122 122),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,Z2229,Z3555,Z5760⟩,⟨Z1317,(R u112 Z2480 112),Z3842,(R Z6270 u116 116)⟩⟩,⟨⟨⟨Z354,(R (R Z6914 u74 74) u122 122),Z354,Z354⟩,(R u96 Z1647 96),(R Z3101 u122 122),Z5064⟩,⟨⟨Z663,(R (R Z7376 u37 37) u101 101),Z663,Z663⟩,(R u48 Z2039 48),Z3359,Z5309⟩,⟨⟨(R u21 Z1056 21),(R (R (R Z7771 u37 37) u101 101) u118 118),(R u21 Z1056 21),(R u21 Z1056 21)⟩,(R u112 Z2280 112),Z3637,Z5852⟩,⟨(R Z1408 u89 89),(R u49 Z2682 49),Z3868,(R (R Z6418 u37 37) u101 101)⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R Z6604 u37 37) u101 101),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u96 Z1458 96),Z2822,Z4754⟩,⟨⟨Z518,(R (R (R Z7149 u37 37) u101 101) u122 122),Z518,Z518⟩,(R (R Z1788 u3 3) u51 51),Z3182,Z5140⟩,⟨⟨Z740,(R (R Z7467 u37 37) u101 101),Z740,Z740⟩,Z2136,Z3439,Z5541⟩,⟨⟨(R u21 Z1161 21),(R (R (R Z7812 u37 37) u101 101) u122 122),(R u21 Z1161 21),(R u21 Z1161 21)⟩,(R u112 Z2375 112),Z3735,(R Z6008 u116 116)⟩⟩,⟨⟨⟨Z262,(R Z6642 u122 122),Z262,Z262⟩,(R u32 Z1523 32),Z2962,Z4853⟩,⟨⟨(R Z562 u67 67),(R (R (R Z7252 u74 74) u98 98) u118 118),(R Z562 u67 67),(R Z562 u67 67)⟩,Z1853,Z3264,Z5203⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7608 u37 37) u101 101),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2191,Z3515,Z5724⟩,⟨(R u32 Z1221 32),(R u48 Z2456 48),Z3793,(R Z6172 u74 74)⟩⟩,⟨⟨⟨Z309,(R (R (R Z6831 u37 37) u89 89) u101 101),Z309,Z309⟩,(R u96 Z1599 96),(R (R Z3047 u115 115) u121 121),Z4992⟩,⟨⟨Z633,(R (R Z7324 u37 37) u101 101),Z633,Z633⟩,Z1995,Z3325,Z5265⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z7733 u37 37) u98 98) u101 101),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,Z2237,Z3561,Z5811⟩,⟨Z1360,(R u112 Z2484 112),Z3852,Z6278⟩⟩,⟨⟨⟨Z379,(R (R Z7001 u37 37) u101 101),Z379,Z379⟩,(R u96 Z1652 96),Z3109,Z5069⟩,⟨⟨Z667,(R Z7412 u89 89),Z667,Z667⟩,(R u48 Z2050 48),Z3384,Z5386⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),(R (R Z7782 u116 116) u118 118),(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,Z2305,Z3644,Z5868⟩,⟨(R Z1412 u89 89),(R u49 (R u21 Z2699 21) 49),Z3874,Z6446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z6538 u37 37) u98 98) u101 101),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u32 Z1426 32),Z2750,Z3879⟩,⟨⟨(R u65 Z443 65),(R (R (R Z7011 u37 37) u101 101) u118 118),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u96 Z1657 96),(R Z3131 u57 57),Z5091⟩,⟨⟨Z695,Z7421,Z695,Z695⟩,(R u112 Z2074 112),Z3397,Z5422⟩,⟨⟨Z1095,(R (R (R Z7800 u37 37) u101 101) u122 122),Z1095,Z1095⟩,(R Z2319 u37 37),Z3658,Z5883⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R (R Z6611 u37 37) u101 101) u118 118),(R u1 Z199 1),(R u1 Z199 1)⟩,Z1482,(R Z2838 u115 115),Z4769⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z7193 u74 74),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,(R (R (R Z1815 u67 67) u97 97) u115 115),Z3222,Z5146⟩,⟨⟨Z748,(R Z7579 u89 89),Z748,Z748⟩,Z2153,Z3452,Z5603⟩,⟨⟨Z1180,(R (R Z7817 u37 37) u101 101),Z1180,Z1180⟩,(R u48 Z2402 48),Z3760,(R (R Z6072 u37 37) u101 101)⟩⟩,⟨⟨⟨Z276,Z6698,Z276,Z276⟩,(R u96 Z1558 96),Z2999,Z4903⟩,⟨⟨Z569,(R (R (R (R Z7267 u37 37) u74 74) u101 101) u118 118),Z569,Z569⟩,(R Z1869 u116 116),(R u112 (R u96 Z3300 96) 112),Z5230⟩,⟨⟨(R u82 Z920 82),(R (R (R (R Z7689 u37 37) u89 89) u98 98) u101 101),(R u82 Z920 82),(R u82 Z920 82)⟩,Z2207,Z3524,Z5738⟩,⟨(R u96 Z1245 96),(R u112 Z2472 112),Z3821,(R Z6208 u74 74)⟩⟩,⟨⟨⟨Z336,(R (R (R Z6858 u37 37) u101 101) u118 118),Z336,Z336⟩,(R u32 Z1627 32),Z3054,Z5057⟩,⟨⟨(R Z644 u9 9),(R (R Z7362 u37 37) u101 101),(R Z644 u9 9),(R Z644 u9 9)⟩,Z2022,Z3333,Z5284⟩,⟨⟨(R Z1015 u18 18),(R (R (R (R Z7745 u37 37) u98 98) u101 101) u122 122),(R Z1015 u18 18),(R Z1015 u18 18)⟩,(R u48 Z2254 48),Z3615,Z5816⟩,⟨Z1394,Z2645,Z3859,(R Z6308 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z159,(R (R Z6560 u98 98) u122 122),Z159,Z159⟩,(R u96 Z1440 96),Z2795,Z3886⟩,⟨⟨Z471,(R (R Z7099 u37 37) u101 101),Z471,Z471⟩,(R u49 (R u1 Z1679 1) 49),(R (R Z3156 u117 117) u121 121),Z5104⟩,⟨⟨Z721,(R Z7456 u118 118),Z721,Z721⟩,(R (R Z2108 u9 9) u57 57),Z3418,Z5524⟩,⟨⟨(R Z1121 u18 18),(R (R (R (R Z7805 u37 37) u101 101) u116 116) u122 122),(R Z1121 u18 18),(R Z1121 u18 18)⟩,(R Z2343 u101 101),Z3703,(R Z5990 u98 98)⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),(R (R (R Z6618 u37 37) u101 101) u122 122),(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,(R u21 Z1486 21),Z2864,Z4799⟩,⟨⟨Z544,(R (R Z7222 u74 74) u118 118),Z544,Z544⟩,Z1822,Z3235,Z5183⟩,⟨⟨Z773,(R Z7595 u98 98),Z773,Z773⟩,(R (R Z2183 u98 98) u122 122),Z3465,Z5634⟩,⟨Z1193,(R u48 Z2407 48),Z3764,(R Z6104 u74 74)⟩⟩,⟨⟨⟨Z287,Z6724,Z287,Z287⟩,(R u32 Z1574 32),(R (R Z3021 u51 51) u57 57),Z4916⟩,⟨⟨(R Z614 u74 74),(R (R Z7273 u74 74) u118 118),(R Z614 u74 74),(R Z614 u74 74)⟩,Z1941,Z3317,Z5253⟩,⟨⟨Z941,(R (R (R (R Z7706 u37 37) u89 89) u101 101) u116 116),Z941,Z941⟩,Z2217,Z3531,Z5746⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R u112 Z2477 112),Z3830,(R (R Z6224 u74 74) u122 122)⟩⟩,⟨⟨⟨(R Z351 u67 67),(R (R Z6893 u37 37) u101 101),(R Z351 u67 67),(R Z351 u67 67)⟩,(R u32 Z1642 32),Z3078,Z5061⟩,⟨⟨Z650,(R (R Z7373 u37 37) u101 101),Z650,Z650⟩,Z2028,Z3341,Z5304⟩,⟨⟨(R u82 Z1029 82),(R (R (R Z7760 u98 98) u118 118) u122 122),(R u82 Z1029 82),(R u82 Z1029 82)⟩,(R u112 Z2269 112),Z3619,Z5837⟩,⟨Z1404,(R (R Z2649 u50 50) u51 51),Z3863,Z6322⟩⟩⟩,⟨⟨⟨⟨Z186,(R Z6580 u116 116),Z186,Z186⟩,(R u96 Z1452 96),(R Z2809 u51 51),Z4455⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R (R Z7145 u37 37) u101 101),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,(R (R Z1737 u2 2) u50 50),Z3165,Z5126⟩,⟨⟨Z737,(R (R Z7464 u37 37) u101 101),Z737,Z737⟩,(R (R Z2133 u97 97) u121 121),Z3434,Z5537⟩,⟨⟨Z1148,(R (R (R (R Z7809 u37 37) u101 101) u118 118) u122 122),Z1148,Z1148⟩,(R u48 Z2352 48),Z3719,Z6002⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),(R (R Z6625 u37 37) u101 101),(R (R Z244 u85 85) u101 101),(R (R Z244 u85 85) u101 101)⟩,(R u32 Z1520 32),(R (R Z2892 u116 116) u118 118),Z4822⟩,⟨⟨Z557,(R (R (R Z7242 u74 74) u89 89) u116 116),Z557,Z557⟩,Z1840,Z3260,Z5189⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z7605 u37 37) u101 101),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R (R (R Z2187 u74 74) u98 98) u122 122),Z3506,Z5706⟩,⟨(R u32 Z1216 32),(R u112 Z2432 112),Z3771,(R Z6152 u118 118)⟩⟩,⟨⟨⟨(R Z299 u66 66),(R (R Z6759 u74 74) u118 118),(R Z299 u66 66),(R Z299 u66 66)⟩,(R u32 Z1579 32),Z3032,Z4971⟩,⟨⟨Z622,Z7303,Z622,Z622⟩,(R (R Z1972 u98 98) u101 101),Z3321,Z5262⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z7710 u37 37) u89 89) u101 101),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,Z2230,Z3557,Z5784⟩,⟨(R Z1329 u18 18),(R u112 Z2481 112),Z3847,(R Z6272 u116 116)⟩⟩,⟨⟨⟨Z372,(R (R Z6963 u37 37) u101 101),Z372,Z372⟩,(R u96 Z1648 96),(R (R Z3104 u116 116) u122 122),Z5065⟩,⟨⟨Z664,(R (R Z7389 u118 118) u122 122),Z664,Z664⟩,(R u48 Z2044 48),Z3372,Z5312⟩,⟨⟨(R u21 Z1057 21),(R (R (R Z7773 u37 37) u101 101) u122 122),(R u21 Z1057 21),(R u21 Z1057 21)⟩,(R u112 Z2285 112),Z3639,Z5859⟩,⟨(R Z1409 u89 89),(R u49 Z2686 49),Z3870,(R (R Z6420 u37 37) u101 101)⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R (R Z6606 u37 37) u101 101) u116 116),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1466,Z2833,Z4757⟩,⟨⟨Z519,(R (R Z7150 u37 37) u101 101),Z519,Z519⟩,(R (R Z1789 u3 3) u51 51),Z3184,Z5142⟩,⟨⟨Z741,(R Z7477 u116 116),Z741,Z741⟩,Z2144,Z3445,Z5582⟩,⟨⟨(R u21 Z1162 21),(R (R Z7813 u37 37) u101 101),(R u21 Z1162 21),(R u21 Z1162 21)⟩,(R u112 Z2377 112),Z3739,(R Z6012 u118 118)⟩⟩,⟨⟨⟨Z263,(R (R Z6656 u116 116) u118 118),Z263,Z263⟩,(R u32 Z1532 32),Z2965,Z4854⟩,⟨⟨(R Z563 u67 67),(R (R (R Z7257 u37 37) u74 74) u101 101),(R Z563 u67 67),(R Z563 u67 67)⟩,(R (R Z1865 u98 98) u116 116),(R u48 (R u32 Z3274 32) 48),Z5211⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R (R Z7609 u37 37) u101 101) u122 122),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z2197,Z3517,Z5727⟩,⟨(R u96 Z1229 96),(R u48 Z2457 48),Z3794,(R (R Z6196 u74 74) u98 98)⟩⟩,⟨⟨⟨Z310,(R (R (R Z6840 u37 37) u98 98) u101 101),Z310,Z310⟩,(R u96 Z1601 96),(R (R Z3049 u115 115) u121 121),Z5007⟩,⟨⟨Z634,Z7328,Z634,Z634⟩,Z1996,Z3326,Z5266⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z7741 u37 37) u98 98) u101 101),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,Z2238,Z3564,Z5812⟩,⟨Z1374,(R u112 Z2485 112),Z3854,(R Z6282 u122 122)⟩⟩,⟨⟨⟨Z380,(R Z7003 u116 116),Z380,Z380⟩,(R u96 Z1653 96),Z3113,Z5070⟩,⟨⟨Z668,(R Z7413 u98 98),Z668,Z668⟩,(R u112 Z2061 112),Z3392,Z5388⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),(R (R Z7788 u118 118) u122 122),(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,Z2308,Z3647,Z5869⟩,⟨(R u32 Z1414 32),Z2736,Z3875,(R (R (R Z6502 u37 37) u89 89) u101 101)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R Z6540 u37 37) u98 98) u101 101),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,(R u32 Z1430 32),Z2754,Z3880⟩,⟨⟨(R u65 Z447 65),(R (R (R Z7045 u37 37) u74 74) u101 101),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u96 Z1658 96),(R (R Z3152 u117 117) u121 121),Z5093⟩,⟨⟨Z697,(R (R (R Z7436 u37 37) u89 89) u101 101),Z697,Z697⟩,Z2083,Z3399,Z5480⟩,⟨⟨(R u21 Z1098 21),(R (R Z7801 u37 37) u101 101),(R u21 Z1098 21),(R u21 Z1098 21)⟩,Z2328,Z3660,(R Z5930 u116 116)⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),(R (R (R Z6612 u37 37) u101 101) u118 118),(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,(R u21 Z1483 21),(R (R Z2839 u115 115) u117 117),Z4773⟩,⟨⟨Z539,(R (R (R Z7194 u37 37) u74 74) u101 101),Z539,Z539⟩,(R (R (R Z1817 u67 67) u97 97) u115 115),Z3226,Z5147⟩,⟨⟨Z749,(R (R (R Z7580 u37 37) u89 89) u101 101),Z749,Z749⟩,Z2154,Z3454,Z5610⟩,⟨⟨Z1181,(R (R Z7824 u118 118) u122 122),Z1181,Z1181⟩,(R u48 Z2403 48),Z3761,(R Z6080 u116 116)⟩⟩,⟨⟨⟨Z277,(R Z6706 u122 122),Z277,Z277⟩,(R u96 Z1559 96),Z3009,Z4904⟩,⟨⟨Z588,(R (R (R Z7268 u37 37) u74 74) u101 101),Z588,Z588⟩,(R (R Z1870 u98 98) u116 116),(R u112 (R u96 Z3306 96) 112),Z5231⟩,⟨⟨(R u114 (R u82 Z922 82) 114),(R (R (R Z7697 u37 37) u89 89) u101 101),(R u114 (R u82 Z922 82) 114),(R u114 (R u82 Z922 82) 114)⟩,Z2208,Z3525,Z5743⟩,⟨Z1255,(R u112 Z2473 112),Z3823,(R (R Z6212 u74 74) u116 116)⟩⟩,⟨⟨⟨(R Z347 u67 67),(R (R Z6861 u37 37) u101 101),(R Z347 u67 67),(R Z347 u67 67)⟩,(R u32 Z1628 32),Z3067,Z5058⟩,⟨⟨Z645,(R (R Z7370 u37 37) u101 101),Z645,Z645⟩,(R Z2024 u101 101),Z3335,Z5287⟩,⟨⟨(R u82 Z1016 82),(R (R (R Z7746 u37 37) u98 98) u101 101),(R u82 Z1016 82),(R u82 Z1016 82)⟩,(R u48 Z2255 48),Z3616,Z5830⟩,⟨Z1395,Z2646,Z3860,(R (R Z6317 u37 37) u101 101)⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),(R (R Z6570 u37 37) u101 101),(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,(R u96 Z1444 96),Z2796,Z4123⟩,⟨⟨Z472,(R (R (R Z7120 u37 37) u89 89) u101 101),Z472,Z472⟩,(R Z1734 u2 2),(R (R Z3157 u117 117) u121 121),Z5106⟩,⟨⟨(R Z723 u74 74),(R (R Z7461 u37 37) u101 101),(R Z723 u74 74),(R Z723 u74 74)⟩,(R (R Z2109 u9 9) u57 57),Z3420,Z5531⟩,⟨⟨(R u82 Z1133 82),(R (R (R Z7806 u37 37) u101 101) u116 116),(R u82 Z1133 82),(R u82 Z1133 82)⟩,(R Z2345 u101 101),Z3704,Z5994⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z6620 u37 37) u101 101) u122 122),(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1513 u85 85) u89 89),Z2865,Z4805⟩,⟨⟨Z548,(R Z7225 u74 74),Z548,Z548⟩,Z1828,Z3236,Z5184⟩,⟨⟨Z774,(R (R Z7597 u37 37) u101 101),Z774,Z774⟩,(R (R Z2184 u74 74) u98 98),Z3498,Z5649⟩,⟨(R Z1195 u85 85),(R u48 Z2408 48),Z3765,(R (R Z6138 u37 37) u101 101)⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z6725 u116 116),(R Z295 u66 66),(R Z295 u66 66)⟩,(R u32 Z1575 32),(R (R Z3023 u51 51) u57 57),Z4926⟩,⟨⟨(R Z617 u74 74),(R (R (R Z7284 u74 74) u118 118) u122 122),(R Z617 u74 74),(R Z617 u74 74)⟩,Z1942,Z3318,Z5255⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R (R (R (R Z7707 u37 37) u89 89) u101 101) u118 118),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,Z2223,Z3542,Z5749⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R u112 Z2478 112),Z3831,(R Z6228 u74 74)⟩⟩,⟨⟨⟨(R Z352 u67 67),(R Z6908 u74 74),(R Z352 u67 67),(R Z352 u67 67)⟩,(R u96 Z1644 96),(R (R Z3099 u116 116) u122 122),Z5062⟩,⟨⟨Z651,(R (R (R Z7374 u37 37) u101 101) u122 122),Z651,Z651⟩,(R u48 Z2032 48),Z3351,Z5305⟩,⟨⟨(R Z1040 u116 116),(R (R Z7769 u37 37) u101 101),(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u112 Z2274 112),Z3620,Z5848⟩,⟨Z1406,(R (R Z2651 u50 50) u51 51),Z3864,Z6344⟩⟩⟩,⟨⟨⟨⟨Z187,Z6598,Z187,Z187⟩,(R u96 Z1456 96),(R Z2810 u51 51),Z4742⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R (R (R Z7146 u37 37) u101 101) u116 116),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,Z1765,Z3167,Z5127⟩,⟨⟨Z738,(R (R (R Z7465 u37 37) u101 101) u122 122),Z738,Z738⟩,(R (R Z2134 u97 97) u121 121),Z3436,Z5538⟩,⟨⟨(R u21 Z1151 21),(R (R (R Z7810 u37 37) u101 101) u118 118),(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R u48 Z2362 48),Z3724,Z6004⟩⟩,⟨⟨⟨Z247,(R (R Z6626 u37 37) u101 101),Z247,Z247⟩,(R u32 Z1521 32),Z2958,Z4831⟩,⟨⟨(R Z559 u67 67),(R (R (R Z7245 u74 74) u89 89) u122 122),(R Z559 u67 67),(R Z559 u67 67)⟩,Z1843,Z3261,Z5192⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R (R Z7606 u37 37) u101 101) u116 116),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R (R (R Z2188 u74 74) u98 98) u122 122),Z3510,Z5707⟩,⟨(R u32 Z1218 32),(R u112 Z2434 112),Z3773,(R Z6160 u122 122)⟩⟩,⟨⟨⟨Z300,(R (R Z6785 u37 37) u101 101),Z300,Z300⟩,(R u32 Z1580 32),Z3035,Z4980⟩,⟨⟨Z627,(R Z7304 u122 122),Z627,Z627⟩,(R (R Z1974 u101 101) u118 118),Z3323,Z5263⟩,⟨⟨Z967,(R (R (R Z7711 u37 37) u89 89) u101 101),Z967,Z967⟩,Z2231,Z3559,Z5788⟩,⟨(R Z1333 u18 18),(R u112 Z2482 112),Z3848,(R Z6274 u118 118)⟩⟩,⟨⟨⟨Z377,(R (R (R Z6984 u37 37) u89 89) u101 101),Z377,Z377⟩,(R u96 Z1650 96),Z3105,Z5067⟩,⟨⟨Z665,Z7393,Z665,Z665⟩,(R u48 Z2047 48),Z3375,Z5353⟩,⟨⟨(R u21 Z1058 21),(R (R Z7774 u37 37) u101 101),(R u21 Z1058 21),(R u21 Z1058 21)⟩,(R u112 Z2287 112),Z3641,Z5862⟩,⟨(R Z1410 u89 89),(R u49 (R u21 Z2688 21) 49),Z3871,(R Z6432 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R (R Z6608 u37 37) u101 101) u116 116),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1476,(R (R Z2834 u115 115) u117 117),Z4760⟩,⟨⟨Z522,(R (R Z7151 u37 37) u101 101),Z522,Z522⟩,(R (R Z1791 u3 3) u51 51),(R Z3208 u118 118),Z5143⟩,⟨⟨Z742,(R (R Z7480 u118 118) u122 122),Z742,Z742⟩,Z2145,Z3446,Z5583⟩,⟨⟨(R u21 Z1164 21),(R (R Z7814 u37 37) u101 101),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u112 Z2386 112),Z3756,(R Z6020 u122 122)⟩⟩,⟨⟨⟨Z267,(R (R Z6664 u116 116) u122 122),Z267,Z267⟩,(R u32 Z1534 32),(R (R Z2967 u50 50) u57 57),Z4868⟩,⟨⟨Z565,(R (R Z7260 u74 74) u118 118),Z565,Z565⟩,(R Z1866 u98 98),(R u48 (R u32 Z3280 32) 48),Z5213⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z7610 u37 37) u101 101),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z2203,Z3519,Z5728⟩,⟨(R u96 Z1232 96),(R u48 Z2458 48),Z3799,(R Z6200 u74 74)⟩⟩,⟨⟨⟨Z320,(R (R Z6848 u37 37) u101 101),Z320,Z320⟩,(R u96 Z1603 96),(R Z3050 u115 115),Z5028⟩,⟨⟨Z638,(R (R (R Z7345 u37 37) u89 89) u101 101),Z638,Z638⟩,(R Z1998 u37 37),Z3327,Z5267⟩,⟨⟨Z989,(R (R (R (R Z7742 u37 37) u98 98) u101 101) u116 116),Z989,Z989⟩,Z2240,Z3566,Z5813⟩,⟨Z1375,(R u112 Z2487 112),Z3855,(R Z6284 u122 122)⟩⟩,⟨⟨⟨Z403,(R Z7006 u122 122),Z403,Z403⟩,(R u96 Z1654 96),Z3115,Z5071⟩,⟨⟨Z669,Z7414,Z669,Z669⟩,(R u112 Z2064 112),Z3393,Z5389⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),(R (R (R Z7797 u37 37) u101 101) u116 116),(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,Z2311,Z3649,Z5870⟩,⟨(R u32 Z1419 32),Z2742,Z3876,(R (R (R Z6504 u37 37) u89 89) u101 101)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,(R Z6542 u98 98),Z141,Z141⟩,(R u32 Z1431 32),Z2787,Z3881⟩,⟨⟨(R u65 Z450 65),(R (R Z7060 u37 37) u101 101),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u49 (R u1 Z1669 1) 49),(R (R Z3153 u117 117) u121 121),Z5100⟩,⟨⟨Z706,(R (R (R Z7445 u37 37) u98 98) u101 101),Z706,Z706⟩,Z2084,Z3412,Z5505⟩,⟨⟨(R u21 Z1103 21),(R (R Z7802 u37 37) u101 101),(R u21 Z1103 21),(R u21 Z1103 21)⟩,Z2340,Z3680,(R Z5934 u118 118)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z6614 u37 37) u101 101),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u21 Z1484 21),Z2840,Z4775⟩,⟨⟨Z541,(R Z7218 u74 74),Z541,Z541⟩,Z1818,Z3232,Z5160⟩,⟨⟨Z761,(R (R (R Z7589 u37 37) u98 98) u101 101),Z761,Z761⟩,Z2155,Z3456,Z5621⟩,⟨Z1191,(R u48 Z2404 48),Z3762,(R Z6084 u118 118)⟩⟩,⟨⟨⟨Z281,(R Z6714 u74 74),Z281,Z281⟩,(R u96 Z1561 96),Z3018,Z4910⟩,⟨⟨Z590,(R (R (R (R Z7269 u37 37) u74 74) u101 101) u122 122),Z590,Z590⟩,Z1936,(R u112 (R u96 Z3309 96) 112),Z5242⟩,⟨⟨(R u114 (R u82 Z924 82) 114),(R (R Z7700 u89 89) u118 118),(R u114 (R u82 Z924 82) 114),(R u114 (R u82 Z924 82) 114)⟩,Z2209,Z3527,Z5744⟩,⟨(R (R Z1275 u9 9) u17 17),(R u112 Z2475 112),Z3827,(R (R Z6216 u74 74) u118 118)⟩⟩,⟨⟨⟨(R Z348 u67 67),(R (R Z6869 u116 116) u118 118),(R Z348 u67 67),(R Z348 u67 67)⟩,(R u32 Z1629 32),Z3075,Z5059⟩,⟨⟨Z647,(R (R (R Z7371 u37 37) u101 101) u116 116),Z647,Z647⟩,(R Z2025 u101 101),Z3337,Z5298⟩,⟨⟨(R u82 Z1017 82),(R (R (R Z7747 u37 37) u98 98) u101 101),(R u82 Z1017 82),(R u82 Z1017 82)⟩,(R u48 Z2259 48),Z3617,Z5831⟩,⟨Z1396,Z2647,Z3861,(R (R Z6318 u37 37) u101 101)⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R (R Z6572 u37 37) u101 101),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,(R u96 Z1445 96),Z2797,Z4147⟩,⟨⟨Z475,(R (R (R Z7129 u37 37) u98 98) u101 101),Z475,Z475⟩,(R (R Z1735 u2 2) u50 50),Z3158,Z5107⟩,⟨⟨Z735,(R (R (R Z7462 u37 37) u101 101) u116 116),Z735,Z735⟩,Z2122,Z3424,Z5534⟩,⟨⟨(R u82 Z1138 82),(R (R (R Z7807 u37 37) u101 101) u116 116),(R u82 Z1138 82),(R u82 Z1138 82)⟩,(R u48 Z2350 48),Z3706,(R (R Z5998 u37 37) u101 101)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z6622 u37 37) u101 101),(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1514 u85 85) u89 89),Z2866,Z4812⟩,⟨⟨Z550,(R (R Z7239 u74 74) u89 89),Z550,Z550⟩,Z1832,Z3248,Z5185⟩,⟨⟨Z775,(R Z7600 u118 118),Z775,Z775⟩,(R (R Z2185 u74 74) u122 122),Z3500,Z5652⟩,⟨(R Z1196 u85 85),(R u48 Z2411 48),Z3767,(R (R Z6140 u37 37) u101 101)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z6728 u122 122),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u32 Z1576 32),(R (R Z3025 u51 51) u57 57),Z4932⟩,⟨⟨Z618,(R (R Z7299 u37 37) u101 101),Z618,Z618⟩,Z1943,Z3319,Z5258⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z7708 u37 37) u89 89) u101 101),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,Z2226,Z3553,Z5752⟩,⟨Z1307,(R u112 Z2479 112),Z3832,(R (R Z6262 u37 37) u101 101)⟩⟩,⟨⟨⟨Z353,(R (R (R Z6909 u37 37) u74 74) u101 101),Z353,Z353⟩,(R u96 Z1646 96),(R (R Z3100 u116 116) u122 122),Z5063⟩,⟨⟨Z652,(R (R Z7375 u37 37) u101 101),Z652,Z652⟩,(R u48 Z2038 48),Z3352,Z5306⟩,⟨⟨(R u21 Z1044 21),(R (R (R Z7770 u37 37) u101 101) u116 116),(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u112 Z2279 112),Z3632,Z5849⟩,⟨(R Z1407 u89 89),(R (R Z2652 u50 50) u51 51),Z3866,Z6348⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),(R (R Z6602 u37 37) u101 101),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u96 Z1457 96),Z2821,Z4751⟩,⟨⟨Z512,(R (R (R Z7147 u37 37) u101 101) u118 118),Z512,Z512⟩,(R Z1787 u3 3),Z3181,Z5138⟩,⟨⟨Z739,(R (R Z7466 u37 37) u101 101),Z739,Z739⟩,(R (R Z2135 u97 97) u121 121),Z3437,Z5540⟩,⟨⟨(R u21 Z1160 21),(R (R (R Z7811 u37 37) u101 101) u118 118),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u48 Z2364 48),Z3733,(R Z6006 u116 116)⟩⟩,⟨⟨⟨Z261,(R (R Z6628 u37 37) u101 101),Z261,Z261⟩,(R u32 Z1522 32),Z2959,Z4839⟩,⟨⟨(R Z560 u67 67),(R (R (R (R Z7249 u37 37) u74 74) u98 98) u101 101),(R Z560 u67 67),(R Z560 u67 67)⟩,Z1844,Z3262,Z5197⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R (R Z7607 u37 37) u101 101) u118 118),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z2189,Z3512,Z5720⟩,⟨(R u32 Z1219 32),(R u112 Z2436 112),Z3774,Z6168⟩⟩,⟨⟨⟨Z308,(R (R Z6810 u37 37) u101 101),Z308,Z308⟩,(R u32 Z1582 32),(R (R Z3046 u115 115) u121 121),Z4984⟩,⟨⟨Z628,Z7305,Z628,Z628⟩,Z1977,Z3324,Z5264⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R Z7725 u89 89) u118 118),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,Z2235,Z3560,Z5810⟩,⟨(R (R (R Z1356 u74 74) u89 89) u122 122),(R u112 Z2483 112),Z3849,(R Z6276 u118 118)⟩⟩,⟨⟨⟨Z378,(R (R (R Z6993 u37 37) u98 98) u101 101),Z378,Z378⟩,(R u96 Z1651 96),Z3108,Z5068⟩,⟨⟨Z666,(R Z7395 u122 122),Z666,Z666⟩,(R u48 Z2048 48),Z3380,Z5368⟩,⟨⟨(R u21 Z1062 21),(R (R Z7775 u37 37) u101 101),(R u21 Z1062 21),(R u21 Z1062 21)⟩,Z2295,Z3642,Z5865⟩,⟨Z1411,(R u49 (R u21 Z2694 21) 49),Z3873,(R Z6440 u122 122)⟩⟩⟩,⟨⟨⟨⟨Z194,(R (R (R Z6609 u37 37) u101 101) u118 118),Z194,Z194⟩,Z1479,(R (R Z2835 u115 115) u117 117),Z4763⟩,⟨⟨Z531,(R (R (R Z7180 u37 37) u74 74) u101 101),Z531,Z531⟩,Z1796,(R (R Z3210 u118 118) u122 122),Z5144⟩,⟨⟨Z746,(R Z7481 u118 118),Z746,Z746⟩,Z2146,Z3447,Z5597⟩,⟨⟨Z1167,(R (R (R Z7815 u37 37) u101 101) u122 122),Z1167,Z1167⟩,(R u112 Z2387 112),Z3758,(R Z6036 u74 74)⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z6670 u116 116),(R Z270 u2 2),(R Z270 u2 2)⟩,(R u32 Z1535 32),(R (R Z2970 u50 50) u57 57),Z4875⟩,⟨⟨Z567,(R (R (R Z7265 u37 37) u74 74) u101 101),Z567,Z567⟩,(R (R Z1867 u98 98) u116 116),(R u48 (R u32 Z3283 32) 48),Z5217⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z7611 u37 37) u101 101),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z2204,Z3521,Z5730⟩,⟨(R u96 Z1235 96),(R u48 Z2466 48),Z3800,(R (R (R Z6202 u37 37) u74 74) u101 101)⟩⟩,⟨⟨⟨(R Z326 u3 3),(R Z6851 u118 118),(R Z326 u3 3),(R Z326 u3 3)⟩,(R u96 Z1604 96),(R (R Z3051 u115 115) u121 121),Z5053⟩,⟨⟨(R Z639 u9 9),(R (R (R Z7354 u37 37) u98 98) u101 101),(R Z639 u9 9),(R Z639 u9 9)⟩,Z2002,Z3328,Z5277⟩,⟨⟨Z999,(R (R (R (R Z7743 u37 37) u98 98) u101 101) u118 118),Z999,Z999⟩,(R u48 Z2243 48),Z3613,Z5814⟩,⟨Z1376,(R u49 Z2500 49),Z3856,Z6288⟩⟩,⟨⟨⟨Z404,(R (R Z7009 u37 37) u101 101),Z404,Z404⟩,(R u96 Z1655 96),Z3121,Z5072⟩,⟨⟨Z676,(R (R Z7415 u37 37) u101 101),Z676,Z676⟩,(R u112 Z2065 112),Z3394,Z5413⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),(R (R (R Z7798 u37 37) u101 101) u118 118),(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,Z2314,Z3651,Z5871⟩,⟨(R u32 Z1424 32),Z2748,Z3877,(R (R Z6524 u89 89) u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15449 ok15449)
