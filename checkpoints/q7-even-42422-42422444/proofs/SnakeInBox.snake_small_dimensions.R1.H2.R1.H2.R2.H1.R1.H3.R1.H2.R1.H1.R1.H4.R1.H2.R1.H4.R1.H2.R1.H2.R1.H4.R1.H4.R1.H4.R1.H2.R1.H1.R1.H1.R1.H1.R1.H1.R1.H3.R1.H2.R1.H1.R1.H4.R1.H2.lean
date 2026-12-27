import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s33101 : Store4 := (node (node (node (node (node (node (lf 2113602) (lf 3244397) (lf 2113602) (lf 2113602)) (node (lf 100617462112403) (lf 7896161310237346398232) (lf 100617462112403) (lf 100617462112403)) (node (lf 118211795902611) (lf 9371909862027747311674) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104933028053) (lf 7748524298456525225992) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1215997190170869775) (lf 711652308504789016) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 1548349) (lf 9298275991627431346204) (lf 1548349) (lf 1548349)) (node (lf 9076770979996205891734) (lf 891801246032773128) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139105067163867) (lf 8560090969007209201678) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 963870386017198226) (lf 810743594935025710) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 11953868503918762827842) (lf 9372080988917983051816) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 8523604055) (lf 141303753916436) (lf 8523604055) (lf 8523604055)) (node (lf 3293449) (lf 1098960780235407382) (lf 3293449) (lf 3293449))) (node (node (lf 15503646889) (lf 1135043453861691459) (lf 15503646889) (lf 15503646889)) (node (lf 8560262142083443753096) (lf 9150485876150976970798) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1621361843598065704) (lf 1107993271278157892) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3440961) (lf 7748524331441874059332) (lf 3440961) (lf 3440961)))) (node (node (node (lf 84122371432581) (lf 3162487) (lf 84122371432581) (lf 84122371432581)) (node (lf 134153036538034) (lf 6641584557038233780252) (lf 134153036538034) (lf 134153036538034)) (node (lf 64327135158293) (lf 9371909869724328706120) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528440148023) (lf 891789696731086860) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 9346855575561) (lf 819740898585133084) (lf 9346855575561) (lf 9346855575561)) (node (lf 16980091061) (lf 8043591150937750011934) (lf 16980091061) (lf 16980091061)) (node (lf 16711885015) (lf 88520081571852) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672658288700) (lf 9224263827654508593166) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3959676957) (lf 1080962874132160564) (lf 3959676957) (lf 3959676957)) (node (lf 1026932878649892996) (lf 8043591158634331406380) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 761945) (lf 1157559254720086038) (lf 761945) (lf 761945)) (node (lf 3293461) (lf 9224263832052555104278) (lf 3293461) (lf 3293461))) (node (node (lf 3959808045) (lf 6346391609265000529936) (lf 3959808045) (lf 3959808045)) (node (lf 12249124504285802504260) (lf 9371765743541136310324) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 9150666052579047833768) (lf 1044950573076250706) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3490121) (lf 1126007667170312260) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1155211) (lf 3342715) (lf 1155211) (lf 1155211)) (node (lf 9076653869361651925142) (lf 8855220867485170778140) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269653364932) (lf 9298140911126400680014) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9372063017957968363702) (lf 9224254819355742208012) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 7674638256168252833928) (lf 837756396606275614) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819292335) (lf 8855401012569777553438) (lf 12819292335) (lf 12819292335)) (node (lf 14967070931) (lf 801729253887852558) (lf 14967070931) (lf 14967070931)) (node (lf 1153061709118619870) (lf 115454224138260) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 1302559) (lf 1080966172667043898) (lf 1302559) (lf 1302559)) (node (lf 126457663258823) (lf 8855337969871575646252) (lf 126457663258823) (lf 126457663258823)) (node (lf 1777873) (lf 141303619682340) (lf 1777873) (lf 1777873)) (node (lf 3522845) (lf 107759387836452) (lf 3522845) (lf 3522845))) (node (node (lf 12617883788) (lf 9371765723749927010320) (lf 12617883788) (lf 12617883788)) (node (lf 14966972615) (lf 8855274924974350483510) (lf 14966972615) (lf 14966972615)) (node (lf 201219084517422) (lf 135250735710316) (lf 201219084517422) (lf 201219084517422)) (node (lf 3391829) (lf 9224480031222948347974) (lf 3391829) (lf 3391829)))) (node (node (node (lf 112711552868493) (lf 756683906732064784) (lf 112711552868493) (lf 112711552868493)) (node (lf 16711622825) (lf 7896044218846057807900) (lf 16711622825) (lf 16711622825)) (node (lf 119311441748167) (lf 9298276037806919712880) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854497302812229816) (lf 891790796242714638) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 47832447049751) (lf 1080956277062393896) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548473) (lf 7379517376979811090472) (lf 1548473) (lf 1548473)) (node (lf 14832853205) (lf 97867339808788) (lf 14832853205) (lf 14832853205)) (node (lf 3195139) (lf 945864778902454292) (lf 3195139) (lf 3195139))) (node (node (lf 1318945) (lf 1117005965339246659) (lf 1318945) (lf 1318945)) (node (lf 128106595147973) (lf 9150666019036560490540) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547845) (lf 1125997774183022642) (lf 16443547845) (lf 16443547845)) (node (lf 3244331) (lf 7305793456577180106802) (lf 3244331) (lf 3244331))) (node (node (lf 11879702701) (lf 8855193843688383250456) (lf 11879702701) (lf 11879702701)) (node (lf 14027448525) (lf 9372080996614564446262) (lf 14027448525) (lf 14027448525)) (node (lf 16443662515) (lf 74774038609928) (lf 16443662515) (lf 16443662515)) (lf 3440993)))) (node (node (node (node (lf 9799024772) (lf 3211631) (lf 9799024772) (lf 9799024772)) (node (lf 1089971177462849682) (lf 6641539521041959993372) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 133605361377491) (lf 9371927876426256826426) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664461493) (lf 9076689871766028861448) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 96217938927759) (lf 819738699561877528) (lf 96217938927759) (lf 96217938927759)) (node (lf 8389107771) (lf 8043537107742221467678) (lf 8389107771) (lf 8389107771)) (node (lf 5973401685) (lf 1157552656710696968) (lf 5973401685) (lf 5973401685)) (node (lf 9372081034555501134010) (lf 7305793436785970806798) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 13745439023113) (lf 927837185984978990) (lf 13745439023113) (lf 13745439023113)) (node (lf 117111747322053) (lf 7600842279266732589100) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523603999) (lf 141297310793750) (lf 8523603999) (lf 8523603999)) (node (lf 3326221) (lf 801723204292198422) (lf 3326221) (lf 3326221))) (node (node (lf 15436464296) (lf 6420151563962208682000) (lf 15436464296) (lf 15436464296)) (node (lf 15772377293) (lf 9298086850338686091310) (lf 15772377293) (lf 15772377293)) (node (lf 136905372803301) (lf 945864778902454305) (lf 136905372803301) (lf 136905372803301)) (node (lf 3547567) (lf 9076689904751377694788) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110511187370117) (lf 3277175) (lf 110511187370117) (lf 110511187370117)) (node (lf 11437260579666835947542) (lf 9371702679952213475356) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 102762974726248130400518164) (lf 9372081006510169096264) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1684415537855774774) (lf 882782497342259212) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 44531361882121) (lf 927827290380328988) (lf 44531361882121) (lf 44531361882121)) (node (lf 4228341815) (lf 9371765731446508404766) (lf 4228341815) (lf 4228341815)) (node (lf 14564368537) (lf 882782501436162060) (lf 14564368537) (lf 14564368537)) (node (lf 139105067245757) (lf 9076743918260092289038) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 155037179789340) (lf 837769590745808950) (lf 155037179789340) (lf 155037179789340)) (node (lf 47834058006599) (lf 9371756731943835041836) (lf 47834058006599) (lf 47834058006599)) (node (lf 1056857) (lf 97867339808804) (lf 1056857) (lf 1056857)) (node (lf 3408153) (lf 1044917584170647574) (lf 3408153) (lf 3408153))) (node (node (lf 19998916654) (lf 6420241635954756255760) (lf 19998916654) (lf 19998916654)) (node (lf 14027432133) (lf 8855274923874838855732) (lf 14027432133) (lf 14027432133)) (node (lf 68727060930605) (lf 1157559258746617938) (lf 68727060930605) (lf 68727060930605)) (node (lf 3539277) (lf 8560235114981610897478) (lf 3539277) (lf 3539277)))) (node (node (node (lf 42333143965709) (lf 3441021) (lf 42333143965709) (lf 42333143965709)) (node (lf 8120639541) (lf 7822230220953321111580) (lf 8120639541) (lf 8120639541)) (node (lf 48934106587159) (lf 9150548947436481200212) (lf 48934106587159) (lf 48934106587159)) (node (lf 9372058511608756486326) (lf 9002902897670079692812) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 115460667523219) (lf 954849988058832926) (lf 115460667523219) (lf 115460667523219)) (node (lf 17114325167) (lf 9371927861033094037534) (lf 17114325167) (lf 17114325167)) (node (lf 1126021967399051474) (lf 945844441963970574) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 1153061708849987774) (lf 882803388063301652) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 4228112399) (lf 927851479636181059) (lf 4228112399) (lf 4228112399)) (node (lf 57729259987013) (lf 9150503889449974857772) (lf 57729259987013) (lf 57729259987013)) (node (lf 1712289) (lf 882803394304573490) (lf 1712289) (lf 1712289)) (node (lf 3490079) (lf 945864778902454308) (lf 3490079) (lf 3490079))) (node (node (lf 12819226767) (lf 9372026932528314974224) (lf 12819226767) (lf 12819226767)) (node (lf 1712209) (lf 9371846809433940754486) (lf 1712209) (lf 1712209)) (node (lf 7584194665) (lf 1157560360539963508) (lf 7584194665) (lf 7584194665)) (node (lf 3359063) (lf 9224416987425234813010) (lf 3359063) (lf 3359063)))) (node (node (node (lf 112711552966797) (lf 837748700024881168) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228341811) (lf 9297996768450533867548) (lf 4228341811) (lf 4228341811)) (node (lf 122609976631495) (lf 141296371245064) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827377979483) (lf 7231799294908138962958) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1252047979033116695) (lf 810742495423397932) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1515697) (lf 8043618178033072422952) (lf 1515697) (lf 1515697)) (node (lf 14832804045) (lf 107760797122580) (lf 14832804045) (lf 14832804045)) (node (lf 3285391) (lf 1107994367903711252) (lf 3285391) (lf 3285391))) (node (node (lf 270353) (lf 1144030862041055299) (lf 270353) (lf 270353)) (node (lf 128107668906183) (lf 9372080991117006307372) (lf 128107668906183) (lf 128107668906183)) (node (lf 1908967) (lf 891820487016497220) (lf 1908967) (lf 1908967)) (node (lf 3391789) (lf 9002893911361545863218) (lf 3391789) (lf 3391789))) (node (node (lf 11879686313) (lf 7379481339386699038744) (lf 11879686313) (lf 11879686313)) (node (lf 14027432137) (lf 9298059835337991585850) (lf 14027432137) (lf 14027432137)) (node (lf 16846315731) (lf 882780298319003656) (lf 16846315731) (lf 16846315731)) (lf 3539297)))) (node (node (node (node (lf 1122313) (lf 3342703) (lf 1122313) (lf 1122313)) (node (lf 29140480991253) (lf 7600770212876601507868) (lf 29140480991253) (lf 29140480991253)) (node (lf 1089990970954121427) (lf 9372062984415078187066) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 9298276040563618513076) (lf 9076743914961557405704) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 113810124955787) (lf 1080947480969371672) (lf 113810124955787) (lf 113810124955787)) (node (lf 8389107757) (lf 7527046288075924013086) (lf 8389107757) (lf 8389107757)) (node (lf 5973385289) (lf 1157559253780561928) (lf 5973385289) (lf 5973385289)) (node (lf 9372076526007534436538) (lf 9002893891570336563214) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 84628054252200188107210772) (lf 1080959575597277230) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 117111478853765) (lf 9371729710346070769708) (lf 117111478853765) (lf 117111478853765)) (node (lf 14967070879) (lf 1157533965952270358) (lf 14967070879) (lf 14967070879)) (node (lf 3293455) (lf 882787997585014806) (lf 3293455) (lf 3293455))) (node (node (lf 57727112224777) (lf 6420169578360718196752) (lf 57727112224777) (lf 57727112224777)) (node (lf 128657491869900) (lf 9371909855430677545006) (lf 128657491869900) (lf 128657491869900)) (node (lf 136905372803273) (lf 1044943976006484038) (lf 136905372803273) (lf 136905372803273)) (node (lf 3162439) (lf 9002956971651933814852) (lf 3162439) (lf 3162439)))) (node (node (node (lf 110512261177481) (lf 3449251) (lf 110512261177481) (lf 110512261177481)) (node (lf 16577405111) (lf 7822194192156302082076) (lf 16577405111) (lf 16577405111)) (node (lf 134705007206611) (lf 9150666036628746534988) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905775440055) (lf 801717706734059532) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 82209907429036952849055752) (lf 1080949679992627228) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4228309039) (lf 9297996769550045495326) (lf 4228309039) (lf 4228309039)) (node (lf 1794139) (lf 1157552656979132428) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345000124) (lf 801723200399654932) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6241361941) (lf 1135007169977540662) (lf 6241361941) (lf 6241361941)) (node (lf 1468220762355195970) (lf 7600896322462261133356) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1827033) (lf 141300532297764) (lf 1827033) (lf 1827033)) (node (lf 3522841) (lf 945853783786012708) (lf 3522841) (lf 3522841))) (node (node (lf 7315234829) (lf 7822194185559232315408) (lf 7315234829) (lf 7315234829)) (node (lf 14832738445) (lf 9371864822732938641460) (lf 14832738445) (lf 14832738445)) (node (lf 1639378441600868396) (lf 141302814310504) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3539279) (lf 9224317901636362715206) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1207006484530069517) (lf 3359103) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 12416639157) (lf 9297969746852769595420) (lf 12416639157) (lf 12416639157)) (node (lf 47834326425623) (lf 9372081013107238862932) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955258445950943288) (lf 945832894810177548) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 46732801187861) (lf 1116979577060089886) (lf 46732801187861) (lf 46732801187861)) (node (lf 499761) (lf 6641602578033813061672) (lf 499761) (lf 499761)) (node (lf 8389369947) (lf 141296774512654) (lf 8389369947) (lf 8389369947)) (node (lf 1056889) (lf 97863783038996) (lf 1056889) (lf 1056889))) (node (node (lf 86441664369572614550765582) (lf 981896874993221699) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 99135754527527676485877828) (lf 9371873825534146887724) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925349) (lf 1157540564901183538) (lf 1925349) (lf 1925349)) (node (lf 3227941) (lf 1107994367903711268) (lf 3227941) (lf 3227941))) (node (node (lf 3288719377) (lf 6641530511643681980440) (lf 3288719377) (lf 3288719377)) (node (lf 5436465169) (lf 7896161326730020814902) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279994892218925104) (lf 7748263089678137262088) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3539287) (lf 9224471030620763357266) (lf 3539287) (lf 3539287)))) (node (node (node (lf 7527046286980976582794) (lf 954842291477438480) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8254873651) (lf 8043699236229295472668) (lf 8254873651) (lf 8254873651)) (node (lf 118211661586583) (lf 88519813005320) (lf 118211661586583) (lf 118211661586583)) (node (lf 1702429936701104186) (lf 891790796242845710) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 100615985504407) (lf 927836086473351212) (lf 100615985504407) (lf 100615985504407)) (node (lf 2105521) (lf 9371864816135868874792) (lf 2105521) (lf 2105521)) (node (lf 14832738461) (lf 115459526115348) (lf 14832738461) (lf 14832738461)) (node (lf 3350935) (lf 127550597431316) (lf 3350935) (lf 3350935))) (node (node (lf 1319057) (lf 1144031961552699459) (lf 1319057) (lf 1319057)) (node (lf 114912455598217) (lf 7600896323561772761134) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 945863682545041476) (lf 1908841) (lf 1908841)) (node (lf 3277107) (lf 9002902918560800620594) (lf 3277107) (lf 3277107))) (node (node (lf 16174686377) (lf 9150395792063801491480) (lf 16174686377) (lf 16174686377)) (node (lf 14027399313) (lf 9298077849736501100602) (lf 14027399313) (lf 14027399313)) (node (lf 68727597867093) (lf 7748434226463977652232) (lf 68727597867093) (lf 68727597867093)) (lf 3309923)))) (node (node (node (node (lf 40134926082057) (lf 3506545) (lf 40134926082057) (lf 40134926082057)) (node (lf 103366442524850) (lf 8855148809891132719132) (lf 103366442524850) (lf 103366442524850)) (node (lf 1089990970954113170) (lf 8855365006862502707272) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 9298276040562678857908) (lf 7748272099076415275020) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 927837190414786698) (lf 711654507528044572) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12685107357) (lf 6862972508620426952734) (lf 12685107357) (lf 12685107357)) (node (lf 5973286937) (lf 1157503178955145228) (lf 5973286937) (lf 5973286937)) (node (lf 68727329366109) (lf 8560181040999756775438) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 972865490711134344) (lf 837768491234181172) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 125907840311429) (lf 7527082324569524437036) (lf 125907840311429) (lf 125907840311429)) (node (lf 17114587343) (lf 1157552657650221078) (lf 17114587343) (lf 17114587343)) (node (lf 3490065) (lf 7748524306153106620438) (lf 3490065) (lf 3490065))) (node (node (lf 15637815465) (lf 7822122127965194256400) (lf 15637815465) (lf 15637815465)) (node (lf 128657491869834) (lf 9298239972726016966702) (lf 128657491869834) (lf 128657491869834)) (node (lf 9150666052579048063176) (lf 1098987171535028294) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3375433) (lf 9076843027138708570180) (lf 3375433) (lf 3375433)))) (node (node (node (lf 900812294115631236) (lf 3187075) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 135801968418967) (lf 9371720694350722990108) (lf 135801968418967) (lf 135801968418967)) (node (lf 9003002018649834406084) (lf 9372081008709192351820) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204310323415) (lf 8560172032700990390284) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 6493974569610265067656) (lf 774706001822973982) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12819325111) (lf 8043699237328807100446) (lf 12819325111) (lf 12819325111)) (node (lf 12765696389844770185298) (lf 1157562552583929868) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 8523833463) (lf 82470620020756) (lf 8523833463) (lf 8523833463))) (node (node (lf 120957017759884) (lf 927843783054745658) (lf 120957017759884) (lf 120957017759884)) (node (lf 127008023060679) (lf 8855274919476792344620) (lf 127008023060679) (lf 127008023060679)) (node (lf 1810649) (lf 141302814277668) (lf 1810649) (lf 1810649)) (node (lf 3391773) (lf 1107983372787269668) (lf 3391773) (lf 3391773))) (node (node (lf 103365905588364) (lf 7600842263873569800208) (lf 103365905588364) (lf 103365905588364)) (node (lf 5302181903) (lf 9150666023434607001652) (lf 5302181903) (lf 5302181903)) (node (lf 8523751471) (lf 1126027460996972648) (lf 8523751471) (lf 8523751471)) (node (lf 3227987) (lf 1098987168515063878) (lf 3227987) (lf 3227987)))) (node (node (node (lf 95117487743109) (lf 3539327) (lf 95117487743109) (lf 95117487743109)) (node (lf 12416622761) (lf 9371765730346996776988) (lf 12416622761) (lf 12416622761)) (node (lf 103367511432038939215151174) (lf 9372081014206750490710) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775554793) (lf 1098955282677858316) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1237015) (lf 783718698635870248) (lf 1237015) (lf 1237015)) (node (lf 1564857) (lf 7895990182247599030312) (lf 1564857) (lf 1564857)) (node (lf 6241820701) (lf 88520752545812) (lf 6241820701) (lf 6241820701)) (node (lf 2105593) (lf 107759387836436) (lf 2105593) (lf 2105593))) (node (node (lf 999887088878010510) (lf 1144026463994478659) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 99135754527527676485877768) (lf 9371909854331165917228) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990891) (lf 141299190431794) (lf 1990891) (lf 1990891)) (node (lf 3457321) (lf 1098993765584617508) (lf 3457321) (lf 3457321))) (node (node (lf 7583703085) (lf 8043492068447412797464) (lf 7583703085) (lf 7583703085)) (node (lf 7583965257) (lf 9298140897932261146678) (lf 7583965257) (lf 7583965257)) (node (lf 1153054011328954544) (lf 74769206771720) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3490139))) (node (node (node (lf 25840603766799) (lf 1116971880478695440) (lf 25840603766799) (lf 25840603766799)) (node (lf 1126004373065261234) (lf 9150566931048665137180) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 135804116066455) (lf 88519813136392) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204713140459) (lf 1098956382188896270) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 118208171532435) (lf 1080958476085649452) (lf 118208171532435) (lf 118208171532435)) (node (lf 581699) (lf 9150666016837537234984) (lf 581699) (lf 581699)) (node (lf 6376087631) (lf 10805411860) (lf 6376087631) (lf 6376087631)) (node (lf 3514795) (lf 882787994900398102) (lf 3514795) (lf 3514795))) (node (node (lf 160532187643941) (lf 1144034160575987779) (lf 160532187643941) (lf 160532187643941)) (node (lf 128107668906121) (lf 9297996778346138517550) (lf 128107668906121) (lf 128107668906121)) (node (lf 66527500509225) (lf 107762944933956) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522871) (lf 9224317890641246437426) (lf 3522871) (lf 3522871))) (node (node (lf 168228903354419) (lf 8043618169236979400728) (lf 168228903354419) (lf 168228903354419)) (node (lf 1522266157712302146) (lf 9371873833230728282170) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 1675405039931916340) (lf 8560172030501967134728) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3228009))))) (node (node (node (node (node (lf 1138821) (lf 3309933) (lf 1138821) (lf 1138821)) (node (lf 102816485367955) (lf 9372026936926361485336) (lf 102816485367955) (lf 102816485367955)) (node (lf 133605361361107) (lf 8855419042361449857082) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104933028021) (lf 8560181037701221892104) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1216014783430656015) (lf 774702703288090648) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 4094124085) (lf 9372062967922403770396) (lf 4094124085) (lf 4094124085)) (node (lf 9076798002144061472918) (lf 1157533965012746248) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139105067032763) (lf 801718806245687310) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 963870386419859607) (lf 837765192699297838) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1459208065542299714) (lf 6641611587432091074604) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 6376054815) (lf 137449758998548) (lf 6376054815) (lf 6376054815)) (node (lf 3326217) (lf 7231925400095752077334) (lf 3326217) (lf 3326217))) (node (node (lf 15503646895) (lf 1144050653250650179) (lf 15503646895) (lf 15503646895)) (node (lf 14698537165) (lf 9371846805035894243374) (lf 14698537165) (lf 14698537165)) (node (lf 136905372803303) (lf 1157560357318737988) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473729) (lf 8560181070686570725444) (lf 3473729) (lf 3473729)))) (node (node (node (lf 92918464454789) (lf 3211639) (lf 92918464454789) (lf 92918464454789)) (node (lf 134153036562613) (lf 6862945485923151052828) (lf 134153036562613) (lf 134153036562613)) (node (lf 64327135043605) (lf 9298239987019668127816) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826975031351) (lf 76973061865484) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 26939175854093) (lf 837755297094647836) (lf 26939175854093) (lf 26939175854093)) (node (lf 12684992669) (lf 8855247890182446678046) (lf 12684992669) (lf 12684992669)) (node (lf 14564384921) (lf 141296639705100) (lf 14564384921) (lf 14564384921)) (node (lf 114852675792889672121417788) (lf 8560235084195285319694) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6107160605) (lf 1116991671687995444) (lf 6107160605) (lf 6107160605)) (node (lf 1026937276696404100) (lf 8855247897879028072492) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 761937) (lf 1157560354231730198) (lf 761937) (lf 761937)) (node (lf 3326229) (lf 8560235088593331830806) (lf 3326229) (lf 3326229))) (node (node (lf 163831125229612) (lf 7526983229984559317008) (lf 163831125229612) (lf 163831125229612)) (node (lf 12249052440094493409292) (lf 7379535397975390371892) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 9150666052578913616040) (lf 1157552661676752978) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3539273) (lf 9076897070334237114436) (lf 3539273) (lf 3539273)))) (node (node (node (lf 1171595) (lf 3375485) (lf 1171595) (lf 1171595)) (node (lf 3825655833) (lf 9371729701549977747484) (lf 3825655833) (lf 3825655833)) (node (lf 1098999269854716100) (lf 9371927887421373104206) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 9372063017957968232630) (lf 7748524300655548481548) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 12013723795) (lf 900806791725080606) (lf 12013723795) (lf 12013723795)) (node (lf 12819292319) (lf 8855419026968287068190) (lf 12819292319) (lf 12819292319)) (node (lf 138003676356819) (lf 882794047180668942) (lf 138003676356819) (lf 138003676356819)) (node (lf 1153061709118619838) (lf 127550328438804) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 2080563215) (lf 1116994970222878778) (lf 2080563215) (lf 2080563215)) (node (lf 126458200129735) (lf 7600977387255553949740) (lf 126458200129735) (lf 126458200129735)) (node (lf 2105561) (lf 141303753916452) (lf 2105561) (lf 2105561)) (node (lf 3359007) (lf 1098986069003108388) (lf 3359007) (lf 3359007))) (node (node (lf 103365905588364) (lf 8043618164838932889616) (lf 103365905588364) (lf 103365905588364)) (node (lf 13893165199) (lf 9297996782744185028662) (lf 13893165199) (lf 13893165199)) (node (lf 201218144714798) (lf 141303753916524) (lf 201218144714798) (lf 201218144714798)) (node (lf 3424597) (lf 1044950569519480914) (lf 3424597) (lf 3424597)))) (node (node (node (lf 95118293049477) (lf 774698305241579536) (lf 95118293049477) (lf 95118293049477)) (node (lf 16711622809) (lf 8043618171436002656284) (lf 16711622809) (lf 16711622809)) (node (lf 135804250415315) (lf 9372063014101892137072) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854497302006923448) (lf 945833992576466958) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1252030385236410391) (lf 1116985074618228776) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1548465) (lf 8855256902879259574312) (lf 1548465) (lf 1548465)) (node (lf 14832853197) (lf 141299189956628) (lf 14832853197) (lf 14832853197)) (node (lf 3219847) (lf 1044943972181000212) (lf 3219847) (lf 3219847))) (node (node (lf 270367) (lf 1135020364117164099) (lf 270367) (lf 270367)) (node (lf 110514274869385) (lf 9298239971626505338924) (lf 110514274869385) (lf 110514274869385)) (node (lf 134155989721284) (lf 1157562555134066738) (lf 134155989721284) (lf 134155989721284)) (node (lf 3260715) (lf 7748515314347014651954) (lf 3260715) (lf 3260715))) (node (node (lf 11879702697) (lf 6641602569237720039448) (lf 11879702697) (lf 11879702697)) (node (lf 14027448521) (lf 7600959380553625829434) (lf 14027448521) (lf 14027448521)) (node (lf 16846348531) (lf 1098953083653881864) (lf 16846348531) (lf 16846348531)) (lf 3473761)))) (node (node (node (node (lf 9463472261) (lf 3244399) (lf 9463472261) (lf 9463472261)) (node (lf 1089973376486105234) (lf 6715326497336932417564) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 120410953375891) (lf 9150666026733141884986) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104664330421) (lf 8560235080896750436360) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 113810124972175) (lf 837753098071392280) (lf 113810124972175) (lf 113810124972175)) (node (lf 4094074909) (lf 6420241643651337650206) (lf 4094074909) (lf 4094074909)) (node (lf 5973401673) (lf 88519813726216) (lf 5973401673) (lf 5973401673)) (node (lf 9372081034555501002938) (lf 7748515294555805351950) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 31337759301641) (lf 954858784151855150) (lf 31337759301641) (lf 31337759301641)) (node (lf 125907840344261) (lf 8043564137036567134252) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967070935) (lf 801729254424723478) (lf 14967070935) (lf 14967070935)) (node (lf 3162383) (lf 7305793441184017317910) (lf 3162383) (lf 3162383))) (node (node (lf 15436529832) (lf 7822104113566684741648) (lf 15436529832) (lf 15436529832)) (node (lf 14698520715) (lf 9371873826633658515502) (lf 14698520715) (lf 14698520715)) (node (lf 136904835899593) (lf 945864784204152902) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178821) (lf 9224263857341322543172) (lf 3178821) (lf 3178821)))) (node (node (node (lf 110512261111941) (lf 3375481) (lf 110512261111941) (lf 110512261111941)) (node (lf 93696104730989123407855638) (lf 6420241642551826022428) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311307530437) (lf 9298086866831360507980) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905775538391) (lf 891789696731217932) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 82209907356971112272592904) (lf 954848888547205148) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 4228341807) (lf 8043618172535514284062) (lf 4228341807) (lf 4228341807)) (node (lf 16711885001) (lf 891801246301208588) (lf 16711885001) (lf 16711885001)) (node (lf 139105067049149) (lf 9224317870850037137422) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 155037179789342) (lf 927841584031490102) (lf 155037179789342) (lf 155037179789342)) (node (lf 12027664488512367419458) (lf 9371765739143089799212) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 729121) (lf 141299189956644) (lf 729121) (lf 729121)) (node (lf 3424537) (lf 1098960780235997206) (lf 3424537) (lf 3424537))) (node (node (lf 1417261) (lf 6641602564839673528336) (lf 1417261) (lf 1417261)) (node (lf 14027432077) (lf 9371783757939645825076) (lf 14027432077) (lf 14027432077)) (node (lf 62129722466349) (lf 1157560358258262098) (lf 62129722466349) (lf 62129722466349)) (node (lf 3359055) (lf 945864780647383110) (lf 3359055) (lf 3359055)))) (node (node (node (lf 42334217707533) (lf 3473789) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825541145) (lf 8043591149838238384156) (lf 3825541145) (lf 3825541145)) (node (lf 65427317907539) (lf 9150666041026793046100) (lf 65427317907539) (lf 65427317907539)) (node (lf 2039929) (lf 9076689873965052117004) (lf 2039929) (lf 2039929))) (node (node (lf 29139004497941) (lf 963857187447791646) (lf 29139004497941) (lf 29139004497941)) (node (lf 17114325151) (lf 9298239963929923944478) (lf 17114325151) (lf 17114325151)) (node (lf 1810525) (lf 1157540562485264398) (lf 1810525) (lf 1810525)) (node (lf 2105473) (lf 891810587452260372) (lf 2105473) (lf 2105473))) (node (node (lf 6375596047) (lf 1080973869248479299) (lf 6375596047) (lf 6375596047)) (node (lf 40136939708425) (lf 9371864818334892130348) (lf 40136939708425) (lf 40136939708425)) (node (lf 9445732885817342951584) (lf 1157532868319674418) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3522847) (lf 1044943972181000228) (lf 3522847) (lf 3522847))) (node (node (lf 104465417232526) (lf 9372080975723843518480) (lf 104465417232526) (lf 104465417232526)) (node (lf 5436465229) (lf 9371864823832450269238) (lf 5436465229) (lf 5436465229)) (node (lf 7584194641) (lf 1157562559563251828) (lf 7584194641) (lf 7584194641)) (node (lf 3408215) (lf 1098993765584830546) (lf 3408215) (lf 3408215)))) (node (node (node (lf 6346382602072256233604) (lf 900799095143686160) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 516155) (lf 9371783744745506291740) (lf 516155) (lf 516155)) (node (lf 135804653068499) (lf 10805583892) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827377979451) (lf 7748308128972945932302) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 87421443301523) (lf 837764093187670060) (lf 87421443301523) (lf 87421443301523)) (node (lf 1515681) (lf 8855274917277769089064) (lf 1515681) (lf 1515681)) (node (lf 16980353237) (lf 141300398063636) (lf 16980353237) (lf 16980353237)) (node (lf 3293443) (lf 1126008766681628692) (lf 3293443) (lf 3293443))) (node (node (lf 1319071) (lf 981902372551442499) (lf 1319071) (lf 1319071)) (node (lf 119310502125705) (lf 7822230230848925761582) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781959) (lf 1157533969039278148) (lf 16577781959) (lf 16577781959)) (node (lf 3162419) (lf 9224254840246463135794) (lf 3162419) (lf 3162419))) (node (node (lf 11879686289) (lf 6862999526919656341528) (lf 11879686289) (lf 11879686289)) (node (lf 16174948557) (lf 9371846811632964010042) (lf 16174948557) (lf 16174948557)) (node (lf 16846315699) (lf 891787497707962376) (lf 16846315699) (lf 16846315699)) (lf 3195235)))) (node (node (node (node (lf 22541666230281) (lf 3408241) (lf 22541666230281) (lf 22541666230281)) (node (lf 64324987412517) (lf 7822131141761518780444) (lf 64324987412517) (lf 64324987412517)) (node (lf 981902380739747986) (lf 9372080998813587701818) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 9298276040563618382004) (lf 9224317867551502254088) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 113811198828687) (lf 1116976278525206552) (lf 113811198828687) (lf 113811198828687)) (node (lf 8389107741) (lf 8043555122140730982430) (lf 8389107741) (lf 8389107741)) (node (lf 8120901717) (lf 1157560353292206088) (lf 8120901717) (lf 8120901717)) (node (lf 2072701) (lf 9076680867865308987406) (lf 2072701) (lf 2072701))) (node (node (lf 84628054252200188107210760) (lf 1116988373153112110) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 125907571875973) (lf 6715425585324827770924) (lf 125907571875973) (lf 125907571875973)) (node (lf 14967038159) (lf 945844442500841494) (lf 14967038159) (lf 14967038159)) (node (lf 3408145) (lf 9002893895968383074326) (lf 3408145) (lf 3408145))) (node (node (lf 10920940896786848227336) (lf 6641530507245635469328) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 119860593524874) (lf 8855419035764380090414) (lf 119860593524874) (lf 119860593524874)) (node (lf 136905372803241) (lf 1157552660871446598) (lf 136905372803241) (lf 136905372803241)) (node (lf 3211591) (lf 9076743947946906239044) (lf 3211591) (lf 3211591)))) (node (node (node (lf 110512261243017) (lf 3473785) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819292339) (lf 8043555121041219354652) (lf 12819292339) (lf 12819292339)) (node (lf 134704470319301) (lf 9372026965513663807564) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775308983) (lf 9224173754562449391628) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 79724190736521) (lf 1116978477548462108) (lf 79724190736521) (lf 79724190736521)) (node (lf 4228309023) (lf 9371783745845017919518) (lf 4228309023) (lf 4228309023)) (node (lf 8255152219) (lf 141296640294924) (lf 8255152219) (lf 8255152219)) (node (lf 1153060609606779068) (lf 882787994900283412) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 6241361933) (lf 1144014369366499382) (lf 6241361933) (lf 6241361933)) (node (lf 1468220762757849154) (lf 7822257251347178405932) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1827025) (lf 115459526115364) (lf 1827025) (lf 1827025)) (node (lf 3244315) (lf 1044932977064558628) (lf 3244315) (lf 3244315))) (node (node (lf 59927477723173) (lf 9371720687753653223440) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912724033677) (lf 9150539922645040398388) (lf 114912724033677) (lf 114912724033677)) (node (lf 1639371844329504812) (lf 1099005863232700520) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3244369) (lf 1044943972449714246) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1207006484530167821) (lf 3383707) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 12416639145) (lf 9371756723147742019612) (lf 12416639145) (lf 12416639145)) (node (lf 65426781003799) (lf 9150666042126304673878) (lf 65426781003799) (lf 65426781003799)) (node (lf 113643749955258445950812216) (lf 9076743917160580661260) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1243022086335823893) (lf 1134993975838007326) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 466993) (lf 6862963506918730334248) (lf 466993) (lf 466993)) (node (lf 6241869853) (lf 1157559254183215118) (lf 6241869853) (lf 6241869853)) (node (lf 1056881) (lf 891820483057057812) (lf 1056881) (lf 1056881))) (node (node (lf 105014031999119) (lf 1080976068271767619) (lf 105014031999119) (lf 105014031999119)) (node (lf 99135164195684672269221896) (lf 9150539918246993887276) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990885) (lf 1044932980890206258) (lf 1990885) (lf 1990885)) (node (lf 3260709) (lf 1126008766681628708) (lf 3260709) (lf 3260709))) (node (node (lf 7583703087) (lf 6862891440528599253016) (lf 7583703087) (lf 7583703087)) (node (lf 5436448841) (lf 9371900852629469298742) (lf 5436448841) (lf 5436448841)) (node (lf 140753663492304) (lf 6567680476157833232392) (lf 140753663492304) (lf 140753663492304)) (node (lf 3359067) (lf 9224480037820018114642) (lf 3359067) (lf 3359067)))) (node (node (node (lf 7527046286980775231620) (lf 963849490866397200) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1007675) (lf 9371864809538799108124) (lf 1007675) (lf 1007675)) (node (lf 135804116164759) (lf 74775447896072) (lf 135804116164759) (lf 135804116164759)) (node (lf 1702428837122097210) (lf 945833992576598030) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 118208171548823) (lf 954857684640227372) (lf 118208171548823) (lf 118208171548823)) (node (lf 2105505) (lf 8855401018067335692328) (lf 2105505) (lf 2105505)) (node (lf 16980353181) (lf 141301337702420) (lf 16980353181) (lf 16980353181)) (node (lf 3416479) (lf 1099005860212703252) (lf 3416479) (lf 3416479))) (node (node (lf 29140078370853) (lf 1080983764853276739) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107668906181) (lf 8043618181331607306286) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642313) (lf 1157540566109143108) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309875) (lf 9224263847445717893170) (lf 3309875) (lf 3309875))) (node (node (lf 16174686353) (lf 9297969744653746339864) (lf 16174686353) (lf 16174686353)) (node (lf 16174948497) (lf 8043708259921224646714) (lf 16174948497) (lf 16174948497)) (node (lf 68727597867061) (lf 9002812823478508863496) (lf 68727597867061) (lf 68727597867061)) (lf 3342691)))) (node (node (node (node (lf 1188972293469110281) (lf 3277173) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 1098981675520925874) (lf 9150296715071022415900) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1744981) (lf 9371873840927309676616) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 639588120148426764) (lf 2023543) (lf 2023543))) (node (node (lf 927837191354318991) (lf 774704902311346204) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16980091067) (lf 8855220868584682405918) (lf 16980091067) (lf 16980091067)) (node (lf 8120901657) (lf 141296639574028) (lf 8120901657) (lf 8120901657)) (node (lf 68727329366077) (lf 891790798793261070) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 972878685320454294) (lf 918833285130903604) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 125908377182341) (lf 7600869300864496861228) (lf 125908377182341) (lf 125908377182341)) (node (lf 14966972575) (lf 88520753250326) (lf 14966972575) (lf 14966972575)) (node (lf 3522833) (lf 891795196839772182) (lf 3522833) (lf 3522833))) (node (node (lf 12416524425) (lf 8043483056850111528976) (lf 12416524425) (lf 12416524425)) (node (lf 1679437) (lf 9372026949020989390894) (lf 1679437) (lf 1679437)) (node (lf 9150666052579048063144) (lf 1157559257941311558) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3408201) (lf 9224416979728653418564) (lf 3408201) (lf 3408201)))) (node (node (node (lf 900812294652502148) (lf 3219847) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12819292311) (lf 6862972507520915324956) (lf 12819292311) (lf 12819292311)) (node (lf 990910679573217476) (lf 8855401038958056620110) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 140204310323383) (lf 882782500026875916) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7674566190327676371080) (lf 783713201077731358) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12819325103) (lf 7896161313535881281566) (lf 12819325103) (lf 12819325103)) (node (lf 14832853203) (lf 88520215658510) (lf 14832853203) (lf 14832853203)) (node (lf 8523833439) (lf 97859890610196) (lf 8523833439) (lf 8523833439))) (node (node (lf 120958896832669) (lf 954865381221621818) (lf 120958896832669) (lf 120958896832669)) (node (lf 127008023109831) (lf 9150422824656682041388) (lf 127008023109831) (lf 127008023109831)) (node (lf 1810641) (lf 10805411876) (lf 1810641) (lf 1810641)) (node (lf 3440925) (lf 891820483057057828) (lf 3440925) (lf 3440925))) (node (node (lf 12617908397) (lf 8855220860888101011472) (lf 12617908397) (lf 12617908397)) (node (lf 12322848423588720590862) (lf 9372026952319524274228) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 7583948847) (lf 1157562558757945448) (lf 7583948847) (lf 7583948847)) (node (lf 3277139) (lf 1107994367904022598) (lf 3277139) (lf 3277139)))) (node (node (node (lf 112709673787525) (lf 684626312694005776) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416622745) (lf 7379535384781250838556) (lf 12416622745) (lf 12416622745)) (node (lf 103366625961301253300994070) (lf 9298239996915272777818) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905775456473) (lf 78067741655054) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 30238650343447) (lf 837761894164414504) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564849) (lf 8855220874082240544808) (lf 1564849) (lf 1564849)) (node (lf 8389369933) (lf 141297310679060) (lf 8389369933) (lf 8389369933)) (node (lf 2105585) (lf 1098986069003108372) (lf 2105585) (lf 2105585))) (node (node (lf 999903581619609750) (lf 963883575726948419) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 99135754527527676485861384) (lf 8855419034664868462636) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 133056612319460) (lf 1098976176418750514) (lf 133056612319460) (lf 133056612319460)) (node (lf 3506473) (lf 1126015363751493668) (lf 3506473) (lf 3506473))) (node (node (lf 3288670225) (lf 8855148807692109463576) (lf 3288670225) (lf 3288670225)) (node (lf 5436416017) (lf 9150666024534118629430) (lf 5436416017) (lf 5436416017)) (node (lf 16577896691) (lf 801715503818244104) (lf 16577896691) (lf 16577896691)) (lf 3318163))) (node (node (node (lf 43432789811215) (lf 1134986279256612880) (lf 43432789811215) (lf 43432789811215)) (node (lf 137451705696443) (lf 9298140883638609985564) (lf 137451705696443) (lf 137451705696443)) (node (lf 9076798002144061571270) (lf 801729253485199368) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204713140443) (lf 7231925395697705566222) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 118209782210711) (lf 1116987273641484332) (lf 118209782210711) (lf 118209782210711)) (node (lf 680003) (lf 9298239969427482083368) (lf 680003) (lf 680003)) (node (lf 8523604059) (lf 17247862804) (lf 8523604059) (lf 8523604059)) (node (lf 3547567) (lf 891795194289356822) (lf 3547567) (lf 3547567))) (node (node (lf 160532187676709) (lf 1117024657037197379) (lf 160532187676709) (lf 160532187676709)) (node (lf 8560262142083443769540) (lf 9371783754641110941742) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1621361844068098120) (lf 141300398391364) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3350935) (lf 9003056040948131495986) (lf 3350935) (lf 3350935))) (node (node (lf 168229171789875) (lf 8855274908481676066840) (lf 168229171789875) (lf 168229171789875)) (node (lf 1522266157846519874) (lf 8043735281518988918842) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 1675407238955171892) (lf 882780301003620360) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3309929))))) (node (node (node (node (node (lf 1204357) (lf 3342701) (lf 1204357) (lf 1204357)) (node (lf 102816619585683) (lf 9372080980121890029592) (lf 102816619585683) (lf 102816619585683)) (node (lf 120410819158163) (lf 9150566947541339553850) (lf 120410819158163) (lf 120410819158163)) (node (lf 136905641074869) (lf 891787500258377736) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1216014783430770703) (lf 783709902542848024) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 4094124077) (lf 9372080982320913285148) (lf 4094124077) (lf 4094124077)) (node (lf 9076798001593970114710) (lf 945844441561317384) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204578660539) (lf 9002812826777043746830) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 963870386419851410) (lf 900815587818102830) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1459212463588810818) (lf 6862972516317008347180) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 8523604047) (lf 141304022384660) (lf 8523604047) (lf 8523604047)) (node (lf 3244301) (lf 7305712376390724501526) (lf 3244301) (lf 3244301))) (node (node (lf 12215238824) (lf 1144052852273938499) (lf 12215238824) (lf 12215238824)) (node (lf 15772278989) (lf 7896134300734210031662) (lf 15772278989) (lf 15772278989)) (node (lf 136904835915977) (lf 1126007669787672644) (lf 136904835915977) (lf 136904835915977)) (node (lf 3506497) (lf 891820485607211076) (lf 3506497) (lf 3506497)))) (node (node (node (lf 110510650499205) (lf 3228023) (lf 110510650499205) (lf 110510650499205)) (node (lf 1499191) (lf 8043537106642709839900) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 9372026963314640552008) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1684415537923154006) (lf 7305586270103599759372) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 26939175854089) (lf 900805692213452828) (lf 26939175854089) (lf 26939175854089)) (node (lf 16980091053) (lf 9297969747952281223198) (lf 16980091053) (lf 16980091053)) (node (lf 14564368585) (lf 801729253753634828) (lf 14564368585) (lf 14564368585)) (node (lf 114852675792886373586534460) (lf 945833994321805326) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6107389981) (lf 1135006070465912884) (lf 6107389981) (lf 6107389981)) (node (lf 1026937276964839556) (lf 9150395803058917769260) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1056861) (lf 1125988427595989014) (lf 1056861) (lf 1056861)) (node (lf 3211543) (lf 945838392368316438) (lf 3211543) (lf 3211543))) (node (node (lf 19998818348) (lf 8043492064049366286352) (lf 19998818348) (lf 19998818348)) (node (lf 12249124504285802504204) (lf 7822257255745224917044) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 2056427) (lf 141301337915474) (lf 2056427) (lf 2056427)) (node (lf 3391821) (lf 9224471022924181962820) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1155085) (lf 3391869) (lf 1155085) (lf 1155085)) (node (lf 8120639543) (lf 6862999529118679597084) (lf 8120639543) (lf 8120639543)) (node (lf 1761367) (lf 9372026966613175435342) (lf 1761367) (lf 1761367)) (node (lf 9150697582724241866934) (lf 8560181039900245147660) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161207443) (lf 918821190502998046) (lf 14161207443) (lf 14161207443)) (node (lf 17114325175) (lf 9150566932148176764958) (lf 17114325175) (lf 17114325175)) (node (lf 16846151899) (lf 891801246435426318) (lf 16846151899) (lf 16846151899)) (node (lf 9445881521099733975230) (lf 7248052244) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 4228112407) (lf 1135009369000796218) (lf 4228112407) (lf 4228112407)) (node (lf 126458200178887) (lf 8043699245025388494892) (lf 126458200178887) (lf 126458200178887)) (node (lf 1777825) (lf 137449758998564) (lf 1777825) (lf 1777825)) (node (lf 3408159) (lf 1107993268392067108) (lf 3408159) (lf 3408159))) (node (node (lf 1433647) (lf 7600977371862391160848) (lf 1433647) (lf 1433647)) (node (lf 14966972559) (lf 8855337975369133785142) (lf 14966972559) (lf 14966972559)) (node (lf 201219084238894) (lf 137449758998636) (lf 201219084238894) (lf 201219084238894)) (node (lf 3473749) (lf 9003056058540317540434) (lf 3473749) (lf 3473749)))) (node (node (node (lf 112710479093893) (lf 783705504496336912) (lf 112710479093893) (lf 112710479093893)) (node (lf 1531963) (lf 8855274910680699322396) (lf 1531963) (lf 1531963)) (node (lf 135804250415303) (lf 9372081028500401651824) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854496202495295672) (lf 78072573493262) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1252047977422454807) (lf 1144006672785104936) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1548449) (lf 9150404808059149271080) (lf 1548449) (lf 1548449)) (node (lf 16980353243) (lf 107756703195156) (lf 16980353243) (lf 16980353243)) (node (lf 3227907) (lf 108858899480596) (lf 3227907) (lf 3227907))) (node (node (lf 270365) (lf 1144027563506122819) (lf 270365) (lf 270365)) (node (lf 128107132035271) (lf 9372026947921477763116) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577798375) (lf 891820483057057825) (lf 16577798375) (lf 16577798375)) (node (lf 3309867) (lf 8560172053591711318066) (lf 3309867) (lf 3309867))) (node (node (lf 11879702673) (lf 6862963498122637312024) (lf 11879702673) (lf 11879702673)) (node (lf 16174948559) (lf 8043681238323460374586) (lf 16174948559) (lf 16174948559)) (node (lf 16577880275) (lf 675614718144200712) (lf 16577880275) (lf 16577880275)) (lf 3490145)))) (node (node (node (node (lf 13221568645) (lf 3285391) (lf 13221568645) (lf 13221568645)) (node (lf 1089973376620322962) (lf 7379409283991684235292) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 133605092909203) (lf 9298239979323086733370) (lf 133605092909203) (lf 133605092909203)) (node (lf 134705544077493) (lf 945830695786921992) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 113811198713999) (lf 927825091357073432) (lf 113811198713999) (lf 113811198713999)) (node (lf 8389107765) (lf 6641602572536254922782) (lf 8389107765) (lf 8389107765)) (node (lf 8120901719) (lf 141296371859464) (lf 8120901719) (lf 8120901719)) (node (lf 9372081034554964132026) (lf 8560172033800502018062) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 48929945346057) (lf 963865983540813870) (lf 48929945346057) (lf 48929945346057)) (node (lf 112713432342661) (lf 8855220876281263800364) (lf 112713432342661) (lf 112713432342661)) (node (lf 14967070927) (lf 882794047717539862) (lf 14967070927) (lf 14967070927)) (node (lf 3211535) (lf 7748515298953851863062) (lf 3211535) (lf 3211535))) (node (node (lf 15436529838) (lf 5829873768000938803216) (lf 15436529838) (lf 15436529838)) (node (lf 15772377295) (lf 8855401021365870575662) (lf 15772377295) (lf 15772377295)) (node (lf 136904835899561) (lf 945864782056669254) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293509) (lf 8560235113882099269700) (lf 3293509) (lf 3293509)))) (node (node (node (lf 92919001391241) (lf 3408249) (lf 92919001391241) (lf 92919001391241)) (node (lf 11437512784544570728470) (lf 6641602571436743295004) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 134704738771155) (lf 8855419052257054507084) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204444672215) (lf 945832893064970252) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 82209907429036952849072140) (lf 963856087936163868) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4228341791) (lf 8855274911780210950174) (lf 4228341791) (lf 4228341791)) (node (lf 14564270233) (lf 945844441829752844) (lf 14564270233) (lf 14564270233)) (node (lf 1153060609606975708) (lf 1098956382189486094) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1286173) (lf 954863182198366262) (lf 1286173) (lf 1286173)) (node (lf 12027664488512367419458) (lf 7379535393577343860780) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 106390194915959185433296928) (lf 107762944606244) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3473689) (lf 882803388063301668) (lf 3473689) (lf 3473689))) (node (node (lf 3020201997) (lf 6862963493724590800912) (lf 3020201997) (lf 3020201997)) (node (lf 14832738501) (lf 7822320306140008218676) (lf 14832738501) (lf 14832738501)) (node (lf 68726792233005) (lf 1157562557281550418) (lf 68726792233005) (lf 68726792233005)) (node (lf 3440975) (lf 9002956972751445442630) (lf 3440975) (lf 3440975)))) (node (node (node (lf 42334217805837) (lf 3506557) (lf 42334217805837) (lf 42334217805837)) (node (lf 8120639529) (lf 8855247889082935050268) (lf 8120639529) (lf 8120639529)) (node (lf 52232641470487) (lf 9298239993616737894484) (lf 52232641470487) (lf 52232641470487)) (node (lf 66528440393833) (lf 9224263826554996965388) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 46731190542357) (lf 981871586225709086) (lf 46731190542357) (lf 46731190542357)) (node (lf 516153) (lf 9372026940224896368670) (lf 516153) (lf 516153)) (node (lf 6241869909) (lf 1157552657113350158) (lf 6241869909) (lf 6241869909)) (node (lf 1056895) (lf 945853783786012692) (lf 1056895) (lf 1056895))) (node (node (lf 6375858207) (lf 1117002666804314179) (lf 6375858207) (lf 6375858207)) (node (lf 57729259986953) (lf 8855364991469339918380) (lf 57729259986953) (lf 57729259986953)) (node (lf 2900034) (lf 891810593559330866) (lf 2900034) (lf 2900034)) (node (lf 3178789) (lf 108858899480612) (lf 3178789) (lf 3178789))) (node (node (lf 3288719405) (lf 5829873772398985314328) (lf 3288719405) (lf 3288719405)) (node (lf 5436465225) (lf 7896134305132256542774) (lf 5436465225) (lf 5436465225)) (node (lf 62129722695761) (lf 1126035157578367094) (lf 62129722695761) (lf 62129722695761)) (node (lf 3424599) (lf 1108000964973789266) (lf 3424599) (lf 3424599)))) (node (node (node (lf 7526974222789667537028) (lf 918813493921603600) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 483379) (lf 8043681221830785957916) (lf 483379) (lf 483379)) (node (lf 122609976631447) (lf 17247862817) (lf 122609976631447) (lf 122609976631447)) (node (lf 68727731871803) (lf 801718802353258510) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 100615582834835) (lf 900814488306475052) (lf 100615582834835) (lf 100615582834835)) (node (lf 2105529) (lf 9371783751342576058408) (lf 2105529) (lf 2105529)) (node (lf 14832803997) (lf 108862456250388) (lf 14832803997) (lf 14832803997)) (node (lf 3318163) (lf 1044950569250865172) (lf 3318163) (lf 3318163))) (node (node (lf 1319069) (lf 1080981565829988419) (lf 1319069) (lf 1319069)) (node (lf 128106595147913) (lf 7896026214343152943150) (lf 128106595147913) (lf 128106595147913)) (node (lf 2023655) (lf 945863679390810145) (lf 2023655) (lf 2023655)) (node (lf 3195187) (lf 7748524321546269409330) (lf 3195187) (lf 3195187))) (node (node (lf 16174686381) (lf 7822230218754297856024) (lf 16174686381) (lf 16174686381)) (node (lf 14027432081) (lf 8043699252721969889338) (lf 14027432081) (lf 14027432081)) (node (lf 16309182643) (lf 945830694041714696) (lf 16309182643) (lf 16309182643)) (lf 3228003)))) (node (node (node (node (lf 40133852274697) (lf 3441009) (lf 40133852274697) (lf 40133852274697)) (node (lf 64324987412501) (lf 7895918118056491204636) (lf 64324987412501) (lf 64324987412501)) (node (lf 1089988771796639890) (lf 8855355999663247949896) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 9150688575524852891828) (lf 639588115316588556) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 783713206245908618) (lf 1134990677303123992) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12685107381) (lf 8855211861385427648542) (lf 12685107381) (lf 12685107381)) (node (lf 5973385241) (lf 1125988426656464904) (lf 5973385241) (lf 5973385241)) (node (lf 68727732084845) (lf 9224254820455253835790) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 84628054252200188107194376) (lf 1135002771931029550) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 125908377247941) (lf 6862999537914772619308) (lf 125908377247941) (lf 125908377247941)) (node (lf 17114587351) (lf 1157540563022135318) (lf 17114587351) (lf 17114587351)) (node (lf 3440913) (lf 9076680872263355498518) (lf 3440913) (lf 3440913))) (node (node (lf 89464347826477860678565896) (lf 6862891436130552741904) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128656686547082) (lf 9371927869829187059758) (lf 128656686547082) (lf 128656686547082)) (node (lf 132506789159081) (lf 108862456561734) (lf 132506789159081) (lf 132506789159081)) (node (lf 3227975) (lf 9224317900536851087428) (lf 3227975) (lf 3227975)))) (node (node (node (lf 756688309946753156) (lf 3506553) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 12282388631) (lf 8855211860285916020764) (lf 12282388631) (lf 12282388631)) (node (lf 134704738771141) (lf 9298276018015710412876) (lf 134704738771141) (lf 134704738771141)) (node (lf 140204310421719) (lf 7305793435686459179020) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 97316511015053) (lf 1134992876326379548) (lf 97316511015053) (lf 97316511015053)) (node (lf 4228243487) (lf 8043681222930297585694) (lf 4228243487) (lf 4228243487)) (node (lf 8255168603) (lf 1098966829160628236) (lf 8255168603) (lf 8255168603)) (node (lf 1153060609204125884) (lf 891795194289242132) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 85837127663781805736230924) (lf 900822184887869498) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 118211393167559) (lf 7896044227642150830124) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105567) (lf 141301337702436) (lf 2105567) (lf 2105567)) (node (lf 3277083) (lf 97863783039012) (lf 3277083) (lf 3277083))) (node (node (lf 59926403915789) (lf 7379481334988652527632) (lf 59926403915789) (lf 59926403915789)) (node (lf 990906280989720716) (lf 9298113875234985246772) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1639378441399271468) (lf 1157559260223012968) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3162451) (lf 9003056051943247773766) (lf 3162451) (lf 3162451)))) (node (node (node (lf 112711552835723) (lf 3441023) (lf 112711552835723) (lf 112711552835723)) (node (lf 12416639129) (lf 6863008536317934354460) (lf 12416639129) (lf 12416639129)) (node (lf 65427317907479) (lf 9372026971011221946454) (lf 65427317907479) (lf 65427317907479)) (node (lf 113643749955258445145505848) (lf 9224317869750525509644) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1243039680132481045) (lf 1144001175226966046) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 96718788214909369626001440) (lf 6862972514117985091624) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241820749) (lf 1157560353694859278) (lf 6241820749) (lf 6241820749)) (node (lf 2105599) (lf 945863679390810132) (lf 2105599) (lf 2105599))) (node (node (lf 122606218043535) (lf 1117004865827602499) (lf 122606218043535) (lf 122606218043535)) (node (lf 99135754491495030974873608) (lf 9298113870836938735660) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1925351) (lf 1157552659529269298) (lf 1925351) (lf 1925351)) (node (lf 3309861) (lf 1044950569250865188) (lf 3309861) (lf 3309861))) (node (node (lf 3288703017) (lf 8043483061248158040088) (lf 3288703017) (lf 3288703017)) (node (lf 7583965261) (lf 8855401025763917086774) (lf 7583965261) (lf 7583965261)) (node (lf 140753663492272) (lf 7231763262812585050120) (lf 140753663492272) (lf 140753663492272)) (node (lf 3391835) (lf 1099005860212736104) (lf 3391835) (lf 3391835)))) (node (node (node (lf 7527046286980976582788) (lf 981863889644314640) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 104466222637234) (lf 8043735265026314502172) (lf 104466222637234) (lf 104466222637234)) (node (lf 135804653068487) (lf 141296371138568) (lf 135804653068487) (lf 135804653068487)) (node (lf 1702429936633724986) (lf 1044913185855143950) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 118209782161559) (lf 963864884029186092) (lf 118209782161559) (lf 118209782161559)) (node (lf 9445588753034933305504) (lf 9150548923247225389096) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1826911) (lf 127554154201108) (lf 1826911) (lf 1826911)) (node (lf 3449251) (lf 134148204101652) (lf 3449251) (lf 3449251))) (node (node (lf 1315079681447624741) (lf 1117012562409111619) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 119310502109321) (lf 8855274920576303972398) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642281) (lf 1044942876494856260) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326259) (lf 8560235103986494619698) (lf 3326259) (lf 3326259))) (node (node (lf 1466419) (lf 9371765728147973521432) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 8855364999165921312826) (lf 1728595) (lf 1728595)) (node (lf 66528305913909) (lf 7305793433487435923464) (lf 66528305913909) (lf 66528305913909)) (lf 3178857)))) (node (node (node (node (lf 1188989886728896521) (lf 3309941) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 1098981675520925874) (lf 9297870667660967264284) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 64327135158341) (lf 8855401035659521736776) (lf 64327135158341) (lf 64327135158341)) (node (lf 69827109511255) (lf 76968230027276) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 927837191354310794) (lf 783712101566103580) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12685058221) (lf 6862999530218191224862) (lf 12685058221) (lf 12685058221)) (node (lf 14564384981) (lf 725162012774154252) (lf 14564384981) (lf 14564384981)) (node (lf 114852675792889672658419804) (lf 9002902898769591320590) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 7969822190145161576584) (lf 927840484519862324) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1026937276964864197) (lf 7822230229749414133804) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 17114587295) (lf 141297311383574) (lf 17114587295) (lf 17114587295)) (node (lf 3178773) (lf 9002902903167637831702) (lf 3178773) (lf 3178773))) (node (node (lf 15637749897) (lf 9371648630159615164432) (lf 15637749897) (lf 15637749897)) (node (lf 44535388872717) (lf 9372062977818008420398) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855486620552901755048) (lf 1157560357452955718) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3424585) (lf 1098986069003436100) (lf 3424585) (lf 3424585)))) (node (node (node (lf 900812294652559497) (lf 3244411) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16577454263) (lf 7527055294175667142684) (lf 16577454263) (lf 16577454263)) (node (lf 1098999269854716114) (lf 9150548944137946316878) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204310192311) (lf 9002893890470824935436) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7674638256168252850316) (lf 810734798842003486) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819325087) (lf 8043735266125826129950) (lf 12819325087) (lf 12819325087)) (node (lf 138003542139091) (lf 141296773791758) (lf 138003542139091) (lf 138003542139091)) (node (lf 8523800671) (lf 107756703219732) (lf 8523800671) (lf 8523800671))) (node (node (lf 990895282853224588) (lf 963872580610580538) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1035945575865450695) (lf 9297996777246626889772) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 2105565) (lf 17247862820) (lf 2105565) (lf 2105565)) (node (lf 3473693) (lf 945863679390810148) (lf 3473693) (lf 3473693))) (node (node (lf 11812577420) (lf 9371729694952907980816) (lf 11812577420) (lf 11812577420)) (node (lf 14027448519) (lf 9372080995515052818484) (lf 14027448519) (lf 14027448519)) (node (lf 8523472943) (lf 134151224066156) (lf 8523472943) (lf 8523472943)) (node (lf 3293523) (lf 1126008766681940038) (lf 3293523) (lf 3293523)))) (node (node (node (lf 95118293082253) (lf 702640711203520528) (lf 95118293082253) (lf 95118293082253)) (node (lf 16711622837) (lf 7527109337371195686940) (lf 16711622837) (lf 16711622837)) (node (lf 103367511432038939215151126) (lf 9372026973210245202010) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905641238745) (lf 801718802353127438) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 47830836387863) (lf 900812289283219496) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564833) (lf 9150368779262130241576) (lf 1564833) (lf 1564833)) (node (lf 6241755165) (lf 10804822036) (lf 6241755165) (lf 6241755165)) (node (lf 3162371) (lf 1107993268392067092) (lf 3162371) (lf 3162371))) (node (node (lf 999903581619609742) (lf 981897974504865859) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 114912455614661) (lf 9298140892434703007788) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443580645) (lf 1157559256599134258) (lf 16443580645) (lf 16443580645)) (node (lf 3162411) (lf 1099005860212703268) (lf 3162411) (lf 3162411))) (node (node (lf 7583703081) (lf 6420223625954293252120) (lf 7583703081) (lf 7583703081)) (node (lf 7583965201) (lf 9372026953419035902006) (lf 7583965201) (lf 7583965201)) (node (lf 16846332147) (lf 882780298318872584) (lf 16846332147) (lf 16846332147)) (lf 3375457))) (node (node (node (lf 43433863553039) (lf 1143993478645571600) (lf 43433863553039) (lf 43433863553039)) (node (lf 137451571470514) (lf 9371927859933582409756) (lf 137451571470514) (lf 137451571470514)) (node (lf 8191327264458147414166) (lf 882794046778015752) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139105067229403) (lf 7305712371992677990414) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 819742003801809042) (lf 1135001672419401772) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1613893) (lf 9372026945722454507560) (lf 1613893) (lf 1613893)) (node (lf 6376087583) (lf 134151224066068) (lf 6376087583) (lf 6376087583)) (node (lf 3383707) (lf 945838390623109142) (lf 3383707) (lf 3383707))) (node (node (lf 12282355881) (lf 1135039055815114819) (lf 12282355881) (lf 12282355881)) (node (lf 7969930299079227113608) (lf 7600959373956556062766) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1621361844068098088) (lf 1098986072023400516) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3375425) (lf 1098976173398786098) (lf 3375425) (lf 3375425))) (node (node (lf 168229171806259) (lf 9371864807339775852568) (lf 168229171806259) (lf 168229171806259)) (node (lf 120410953392339) (lf 8855392020763685584954) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664576213) (lf 9002893888271801679880) (lf 139104664576213) (lf 139104664576213)) (lf 3342697))))) (node (node (node (node (node (lf 1204363) (lf 3162479) (lf 1204363) (lf 1204363)) (node (lf 1089973376620331187) (lf 6346391615862070296604) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 133604958691475) (lf 9298140900131284402234) (lf 133604958691475) (lf 133604958691475)) (node (lf 139104664461525) (lf 9002902895471056437256) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 87420906365067) (lf 810731500307120152) (lf 87420906365067) (lf 87420906365067)) (node (lf 4094124061) (lf 6641584558137745408030) (lf 4094124061) (lf 4094124061)) (node (lf 1777753) (lf 1044923633363648520) (lf 1777753) (lf 1777753)) (node (lf 9372081034555501134042) (lf 9076599803072016171022) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1253401) (lf 918829986596020270) (lf 1253401) (lf 1253401)) (node (lf 1459212463857246274) (lf 7527055302971760164908) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 6375989279) (lf 88520752660502) (lf 6375989279) (lf 6375989279)) (node (lf 3293453) (lf 8560090973405255712790) (lf 3293453) (lf 3293453))) (node (node (lf 126456052433064) (lf 6346364587667236257808) (lf 126456052433064) (lf 126456052433064)) (node (lf 13893214347) (lf 8855364992568851546158) (lf 13893214347) (lf 13893214347)) (node (lf 128108608430249) (lf 1157562556342026308) (lf 128108608430249) (lf 128108608430249)) (node (lf 3522881) (lf 9002902928456405270596) (lf 3522881) (lf 3522881)))) (node (node (node (lf 92919001325701) (lf 3252619) (lf 92919001325701) (lf 92919001325701)) (node (lf 65424633258007) (lf 8855193845887406506012) (lf 65424633258007) (lf 65424633258007)) (node (lf 102762089264516544363790356) (lf 9372062992111659581512) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1684412239320891446) (lf 7748308127873434304524) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 44531361898505) (lf 918820090991370268) (lf 44531361898505) (lf 44531361898505)) (node (lf 16980091037) (lf 8043600158137004769310) (lf 16980091037) (lf 16980091037)) (node (lf 16711885013) (lf 882794047046451212) (lf 16711885013) (lf 16711885013)) (node (lf 139105067245789) (lf 9002956941965119864846) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6107389983) (lf 1144013269854871604) (lf 6107389983) (lf 6107389983)) (node (lf 1630279) (lf 9297969755648862617644) (lf 1630279) (lf 1630279)) (node (lf 729169) (lf 1157562553255018518) (lf 729169) (lf 729169)) (node (lf 3277079) (lf 9002956946363166375958) (lf 3277079) (lf 3277079))) (node (node (lf 19998916652) (lf 6420223621556246741008) (lf 19998916652) (lf 19998916652)) (node (lf 100344827939109294114897932) (lf 8043618184630142189620) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930637) (lf 1098993768604794962) (lf 68727060930637) (lf 68727060930637)) (node (lf 3457357) (lf 9224480030123436720196) (lf 3457357) (lf 3457357)))) (node (node (node (lf 24740957921293) (lf 3416479) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825639449) (lf 7379508363183486566428) (lf 3825639449) (lf 3825639449)) (node (lf 65426915254355) (lf 9372081009808703979598) (lf 65426915254355) (lf 65426915254355)) (node (lf 9372063017957162926262) (lf 891789699281633292) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 14161436819) (lf 927828389891956766) (lf 14161436819) (lf 14161436819)) (node (lf 12819226783) (lf 9298140884738121613342) (lf 12819226783) (lf 12819226783)) (node (lf 16846119123) (lf 1157533965415399438) (lf 16846119123) (lf 16846119123)) (node (lf 1153061709118423230) (lf 134148203511828) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 6375596055) (lf 1144016568389754938) (lf 6375596055) (lf 6375596055)) (node (lf 1646665) (lf 8855355984270085161004) (lf 1646665) (lf 1646665)) (node (lf 2105553) (lf 141304022384676) (lf 2105553) (lf 2105553)) (node (lf 3440927) (lf 1126007667169984548) (lf 3440927) (lf 3440927))) (node (node (lf 385039) (lf 9371864802941729341456) (lf 385039) (lf 385039)) (node (lf 999913480378695822) (lf 9150485880549023481910) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1974385) (lf 141304022384748) (lf 1974385) (lf 1974385)) (node (lf 3539285) (lf 9076843034835289964626) (lf 3539285) (lf 3539285)))) (node (node (node (lf 112711552835717) (lf 810727102260609040) (lf 112711552835717) (lf 112711552835717)) (node (lf 499771) (lf 9150422815860589019164) (lf 499771) (lf 499771)) (node (lf 119311441649815) (lf 9372081032898448162936) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056315) (lf 1098956382188765198) (lf 2056315) (lf 2056315))) (node (node (lf 1252047979033067543) (lf 783720897659125804) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 2105533) (lf 9371765736944066543656) (lf 2105533) (lf 2105533)) (node (lf 14832853149) (lf 107762944606228) (lf 14832853149) (lf 14832853149)) (node (lf 3252619) (lf 1098987168514752532) (lf 3252619) (lf 3252619))) (node (node (lf 270361) (lf 1080980466318344259) (lf 270361) (lf 270361)) (node (lf 114912455614601) (lf 9298276000423524368428) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 891820489163980868) (lf 15638257863) (lf 15638257863)) (node (lf 3326251) (lf 882803390747803698) (lf 3326251) (lf 3326251))) (node (node (lf 16174686383) (lf 7822194189957278826520) (lf 16174686383) (lf 16174686383)) (node (lf 14027448465) (lf 8855337977568157040698) (lf 14027448465) (lf 14027448465)) (node (lf 16577880243) (lf 801715503818375176) (lf 16577880243) (lf 16577880243)) (lf 3514795)))) (node (node (node (node (lf 13221601413) (lf 3309935) (lf 13221601413) (lf 13221601413)) (node (lf 1482805) (lf 7526983236581629083676) (lf 1482805) (lf 1482805)) (node (lf 133605361344659) (lf 9372026955618059157562) (lf 133605361344659) (lf 133605361344659)) (node (lf 9298276040563618513108) (lf 9002956938666584981512) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 96217938911371) (lf 981868287690825752) (lf 96217938911371) (lf 96217938911371)) (node (lf 4094009373) (lf 6862963501421172195358) (lf 4094009373) (lf 4094009373)) (node (lf 5973401625) (lf 1098966828892192776) (lf 5973401625) (lf 5973401625)) (node (lf 9298289549712696230074) (lf 882783599538503694) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 84628054144109948558278664) (lf 981880382318731310) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 125908377215173) (lf 9297942734051098345516) (lf 125908377215173) (lf 125908377215173)) (node (lf 17114587355) (lf 891801246972297238) (lf 17114587355) (lf 17114587355)) (node (lf 3244303) (lf 8560172038198548529174) (lf 3244303) (lf 3244303))) (node (node (lf 1384489) (lf 6346382602065745772560) (lf 1384489) (lf 1384489)) (node (lf 14698537099) (lf 9150548926545760272430) (lf 14698537099) (lf 14698537099)) (node (lf 128108474212521) (lf 1157540566243360838) (lf 128108474212521) (lf 128108474212521)) (node (lf 3342661) (lf 945863681135755332) (lf 3342661) (lf 3342661)))) (node (node (node (lf 110511187435657) (lf 3424633) (lf 110511187435657) (lf 110511187435657)) (node (lf 12416639155) (lf 6862963500321660567580) (lf 12416639155) (lf 12416639155)) (node (lf 121510330785989) (lf 9298140910026889052236) (lf 121510330785989) (lf 121510330785989)) (node (lf 140204444672183) (lf 7748434228663000907788) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 82209907429036952849072136) (lf 981870486714081308) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8523341883) (lf 9150422816960100646942) (lf 8523341883) (lf 8523341883)) (node (lf 16711884953) (lf 1157540562351046668) (lf 16711884953) (lf 16711884953)) (node (lf 1153060609606975676) (lf 82465788182548) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1946329101) (lf 1080963973643788342) (lf 1946329101) (lf 1946329101)) (node (lf 1468216364308684866) (lf 7527109346167288709164) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1827037) (lf 108862456250404) (lf 1827037) (lf 1827037)) (node (lf 3490073) (lf 891810587452260388) (lf 3490073) (lf 3490073))) (node (node (lf 7315234853) (lf 7600833256674315042832) (lf 7315234853) (lf 7315234853)) (node (lf 13758931085) (lf 8043681235024925491252) (lf 13758931085) (lf 13758931085)) (node (lf 1639378441600868428) (lf 127554154233960) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3457359) (lf 9076743949046417866822) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1206988891270283277) (lf 3539325) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 8120639513) (lf 9150395794262824747036) (lf 8120639513) (lf 8120639513)) (node (lf 65426781003847) (lf 9372026969911710318676) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955258445950943320) (lf 8560235083095773691916) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 46732801155093) (lf 1080950779504255006) (lf 46732801155093) (lf 46732801155093)) (node (lf 516145) (lf 9372080983420424912926) (lf 516145) (lf 516145)) (node (lf 6241869901) (lf 88520216379406) (lf 6241869901) (lf 6241869901)) (node (lf 1056893) (lf 1044932977064558612) (lf 1056893) (lf 1056893))) (node (node (lf 52231030431767) (lf 1144024264971190339) (lf 52231030431767) (lf 52231030431767)) (node (lf 57729259970569) (lf 9298086849239174463532) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892581) (lf 945853789087875122) (lf 1892581) (lf 1892581)) (node (lf 3195173) (lf 1098987168514752548) (lf 3195173) (lf 3195173))) (node (node (lf 3288719401) (lf 6346382606463792283672) (lf 3288719401) (lf 3288719401)) (node (lf 7583965263) (lf 9371873831031705026614) (lf 7583965263) (lf 7583965263)) (node (lf 62129722695729) (lf 1157562559697469558) (lf 62129722695729) (lf 62129722695729)) (node (lf 3473751) (lf 1126015363751706706) (lf 3473751) (lf 3473751)))) (node (node (node (lf 7527046280383705464964) (lf 927820693310562320) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8254873651) (lf 9371846795140289593372) (lf 8254873651) (lf 8254873651)) (node (lf 135804116164807) (lf 1157502079175065608) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827243499579) (lf 882783596853886990) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 118207768879251) (lf 918828887084392492) (lf 118207768879251) (lf 118207768879251)) (node (lf 1450145) (lf 9371846801737359360040) (lf 1450145) (lf 1450145)) (node (lf 16980353229) (lf 141300532297748) (lf 16980353229) (lf 16980353229)) (node (lf 3326211) (lf 115455969345556) (lf 3326211) (lf 3326211))) (node (node (lf 1319065) (lf 1135024762163740739) (lf 1319065) (lf 1319065)) (node (lf 128107132035269) (lf 9150404811357684154414) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892551) (lf 945863684692525124) (lf 1892551) (lf 1892551)) (node (lf 3227955) (lf 891810590002561074) (lf 3227955) (lf 3227955))) (node (node (lf 11879653521) (lf 8855247886883911794712) (lf 11879653521) (lf 11879653521)) (node (lf 16174948553) (lf 8855355991966666555450) (lf 16174948553) (lf 16174948553)) (node (lf 2007157) (lf 1098953083654012936) (lf 2007157) (lf 2007157)) (lf 3260771)))) (node (node (node (node (lf 40134926016521) (lf 3482023) (lf 40134926016521) (lf 40134926016521)) (node (lf 64324987297813) (lf 8043492070646436053020) (lf 64324987297813) (lf 64324987297813)) (node (lf 1089990970819895442) (lf 9371864833728054919240) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 9298262528114529304756) (lf 7305550241306580729868) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 927828394321764490) (lf 1143997876692082712) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12685107373) (lf 9371720695450234617886) (lf 12685107373) (lf 12685107373)) (node (lf 8120901705) (lf 725157614727577612) (lf 8120901705) (lf 8120901705)) (node (lf 68727732019293) (lf 7748524301755060109326) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 828750302635278472) (lf 1144009971319988270) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 117111747289221) (lf 7379508371979579588652) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967038111) (lf 1044923634303172630) (lf 14967038111) (lf 14967038111)) (node (lf 3457297) (lf 9224254824853300346902) (lf 3457297) (lf 3457297))) (node (node (lf 11879653513) (lf 7600761199080276983824) (lf 11879653513) (lf 11879653513)) (node (lf 128657491853450) (lf 9150666020136072118318) (lf 128657491853450) (lf 128657491853450)) (node (lf 136904835670185) (lf 141300532609094) (lf 136904835670185) (lf 136904835670185)) (node (lf 3293511) (lf 1044942872938086468) (lf 3293511) (lf 3293511)))) (node (node (node (lf 900803498022609028) (lf 3539321) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 16577388723) (lf 9297933718055750565916) (lf 16577388723) (lf 16577388723)) (node (lf 134705007206597) (lf 9372062994310682837068) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204310421687) (lf 7748515293456293724172) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 114908697059469) (lf 1144000075715338268) (lf 114908697059469) (lf 114908697059469)) (node (lf 8523341855) (lf 7600977379558972555294) (lf 8523341855) (lf 8523341855)) (node (lf 8255135827) (lf 1157559254048997388) (lf 8255135827) (lf 8255135827)) (node (lf 2089087) (lf 945838390622994452) (lf 2089087) (lf 2089087))) (node (node (lf 103364831715468) (lf 918836583665786938) (lf 103364831715468) (lf 103364831715468)) (node (lf 127007486189767) (lf 8043618180232095678508) (lf 127007486189767) (lf 127007486189767)) (node (lf 1826977) (lf 127554154201124) (lf 1826977) (lf 1826977)) (node (lf 3293467) (lf 1098976173398310948) (lf 3293467) (lf 3293467))) (node (node (lf 90673421238059478307602444) (lf 7527055287578597376016) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1695823) (lf 9371900851529957670964) (lf 1695823) (lf 1695823)) (node (lf 8523751503) (lf 1157560359734657128) (lf 8523751503) (lf 8523751503)) (node (lf 3195219) (lf 9224416980828165046342) (lf 3195219) (lf 3195219)))) (node (node (node (lf 86321394720901) (lf 3506559) (lf 86321394720901) (lf 86321394720901)) (node (lf 16711622839) (lf 8043600157037493141532) (lf 16711622839) (lf 16711622839)) (node (lf 65426780905495) (lf 9372062999808240975958) (lf 65426780905495) (lf 65426780905495)) (node (lf 113643749955257345633878072) (lf 9003056020057410568204) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1243039680132513813) (lf 774711499381112872) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 1564861) (lf 7379481348182792060968) (lf 1564861) (lf 1564861)) (node (lf 8389369941) (lf 1157562552718147598) (lf 8389369941) (lf 8389369941)) (node (lf 2105597) (lf 1044942872669356052) (lf 2105597) (lf 2105597))) (node (node (lf 855771900802154638) (lf 1135019264605519939) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 99135754527523827993837576) (lf 9150548925446248644652) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1990887) (lf 97867340283954) (lf 1990887) (lf 1990887)) (node (lf 3326245) (lf 115455969345572) (lf 3326245) (lf 3326245))) (node (node (lf 3288702993) (lf 6862900447727854010392) (lf 3288702993) (lf 3288702993)) (node (lf 5436448785) (lf 9371909859828724056118) (lf 5436448785) (lf 5436448785)) (node (lf 140753663295664) (lf 639585921125171208) (lf 140753663295664) (lf 140753663295664)) (lf 3440987))) (node (node (node (lf 1171471) (lf 1080943082922860560) (lf 1171471) (lf 1171471)) (node (lf 1126004373065261234) (lf 8855419025868775440412) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 122609976533143) (lf 725162012505718792) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204713140467) (lf 78072573624334) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 100615985488019) (lf 981879282807103532) (lf 100615985488019) (lf 100615985488019)) (node (lf 565315) (lf 9371909852132142661672) (lf 565315) (lf 565315)) (node (lf 6376087639) (lf 141302814277652) (lf 6376087639) (lf 6376087639)) (node (lf 3482023) (lf 801723200399769622) (lf 3482023) (lf 3482023))) (node (node (lf 160531650773029) (lf 1135026961187029059) (lf 160531650773029) (lf 160531650773029)) (node (lf 128106595131529) (lf 9150422825756193669166) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129453998121) (lf 1157552660737228868) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359031) (lf 945853785531105330) (lf 3359031) (lf 3359031))) (node (node (lf 32439284441139) (lf 7379535382582227583000) (lf 32439284441139) (lf 32439284441139)) (node (lf 1522263958689046594) (lf 9298086856935755857978) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 68727329169461) (lf 7748515291257270468616) (lf 68727329169461) (lf 68727329169461)) (lf 3211625)))) (node (node (node (node (lf 1188989886728962057) (lf 3342709) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 134152768102578) (lf 9371657643955939688476) (lf 134152768102578) (lf 134152768102578)) (node (lf 46734814781461) (lf 9150548940839411433544) (lf 46734814781461) (lf 46734814781461)) (node (lf 69827109511223) (lf 882782497342128140) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1187857) (lf 810733699330375708) (lf 1187857) (lf 1187857)) (node (lf 12685058205) (lf 7822230222052832739358) (lf 12685058205) (lf 12685058205)) (node (lf 14564384969) (lf 1157507577001721868) (lf 14564384969) (lf 14564384969)) (node (lf 114852675792889672658419772) (lf 9076689875064563744782) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 972878685320454280) (lf 954862082686738484) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 954875284611965060) (lf 7896017206044386557996) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 778329) (lf 1098966829831716886) (lf 778329) (lf 778329)) (node (lf 3277077) (lf 9076689879462610255894) (lf 3277077) (lf 3277077))) (node (node (lf 1044936280432255112) (lf 6198817656675055681552) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 59928551661581) (lf 9372080992216517935150) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150634525732254580904) (lf 1157562556476244038) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3457353) (lf 1107993268392394820) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9597722763) (lf 3277179) (lf 9597722763) (lf 9597722763)) (node (lf 16577388695) (lf 7600842270470639566876) (lf 16577388695) (lf 16577388695)) (node (lf 1098997070630109380) (lf 9371909873022863589454) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9372063017957968363734) (lf 9076680866765797359628) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 7674638256168252850312) (lf 819741998096760862) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 17114325179) (lf 8043744273325080887326) (lf 17114325179) (lf 17114325179)) (node (lf 16846135515) (lf 725162012908371982) (lf 16846135515) (lf 16846135515)) (node (lf 115457138711704186634616894) (lf 108856349065236) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 990895282853224588) (lf 981886979388497978) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 117661570236615) (lf 9371783753541599313964) (lf 117661570236615) (lf 117661570236615)) (node (lf 1810593) (lf 134151224066084) (lf 1810593) (lf 1810593)) (node (lf 3490077) (lf 1044942872669356068) (lf 3490077) (lf 3490077))) (node (node (lf 103365905588364) (lf 7822230214356251344912) (lf 103365905588364) (lf 103365905588364)) (node (lf 14027448463) (lf 8043618185729653817398) (lf 14027448463) (lf 14027448463)) (node (lf 201219084517454) (lf 141303619682412) (lf 201219084517454) (lf 201219084517454)) (node (lf 3342675) (lf 9076897071433748742214) (lf 3342675) (lf 3342675)))) (node (node (node (lf 112710479126669) (lf 711647910458277904) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416524441) (lf 7822257242551085383708) (lf 12416524441) (lf 12416524441)) (node (lf 103367511432038389123694614) (lf 9372081016405773746266) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9445854497302812360920) (lf 882783596853755918) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 47832447000599) (lf 918826688061136936) (lf 47832447000599) (lf 47832447000599)) (node (lf 2105535) (lf 7822230227550390878248) (lf 2105535) (lf 2105535)) (node (lf 8389369885) (lf 17247272980) (lf 8389369885) (lf 8389369885)) (node (lf 3187075) (lf 1126007667169984532) (lf 3187075) (lf 3187075))) (node (node (lf 8191210140627843072142) (lf 1080977167783411779) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 119310502125765) (lf 9371927868729675431980) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638241477) (lf 1157560356110778418) (lf 15638241477) (lf 15638241477)) (node (lf 3195179) (lf 134148204101668) (lf 3195179) (lf 3195179))) (node (node (lf 7583703057) (lf 6641584554839210524696) (lf 7583703057) (lf 7583703057)) (node (lf 101553901283135817486237712) (lf 9372062982216054931510) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16443662547) (lf 945830694041583624) (lf 16443662547) (lf 16443662547)) (lf 3408225))) (node (node (node (lf 43433863667727) (lf 702645109250031640) (lf 43433863667727) (lf 43433863667727)) (node (lf 137451705688242) (lf 9372026939125384740892) (lf 137451705688242) (lf 137451705688242)) (node (lf 9076798002144061571222) (lf 1157532865501102088) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139105067229371) (lf 7748434229762512535566) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 963857191877664914) (lf 1144008871808360492) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 46734412161093) (lf 9372062974519473537064) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376054863) (lf 141303619682324) (lf 6376054863) (lf 6376054863)) (node (lf 3211529) (lf 1044917583901655062) (lf 3211529) (lf 3211529))) (node (node (lf 15503581353) (lf 1144046255204073539) (lf 15503581353) (lf 15503581353)) (node (lf 8560262142083443769480) (lf 8855337970971087274030) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1621357445551554600) (lf 1157559257807093828) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3408193) (lf 1125997771565662258) (lf 3408193) (lf 3408193))) (node (node (lf 102816619602099) (lf 9371873814539030609944) (lf 102816619602099) (lf 102816619602099)) (node (lf 133605092925651) (lf 8855401027962940342330) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104933028069) (lf 9224254817156718952456) (lf 139104933028069) (lf 139104933028069)) (lf 3178861))))))
set_option maxRecDepth 524288 in
private def p33101 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32cc2d481b91655053e36a86db17ba0f7436c8bdf0936059c29e82f305ce011405887150e2e1bd437b872b0f061f8c089814f21e304ec52c414f81b21b5c36a8be10d9614d417982df09be0a4c29682d5029e056c5544bcf8daa1b645ef86db17ba1b5c5f085470a8614f45e785a90b4e2cac5e5910321fa43d41da8041008a018403489c114b205a40ef84df052643c438986f30e7204d4879843b091a126c5eb89f50802419487b51038daa1b645ef854305e60bb412790ff21cd43f636a86d917be2f4c24986d717c217c436d8bdd179e169c5e585a916561b2c17882e70cae20bc37a8715220643944e081df21f9440e36a86d917be2f4c24986d717c217c43658657105e1bd438a86db17ba2f3c2d38bcb0b522cac17882e721f243f60e190f1808a01844e0816921e12f3e36a86d917be1b6c5ee86d717c21b2c6468db106da0ddc87c8bcf102a1bd441790ff21fa2f4c2f884930cad43f636a86d917be323487f8db106da0ddc6bd8d97068e24cc20d90fd091a0cc41829101a0121e4287fc24d049e2b9c01989f4a1fb32346d8836d06ee1b5436d8bdd21f22f3c40a86f5105e1b645ef86cb0a8614f432b90fb8bde110a5e7c6d50db62f7436585470a7a14d42e883d5079e0f745e58bcf13820ed405983c6a1f307740ef8ae70062270287bc54305e60bb408f50f58daa1b6c5ee86d717c20c245e585a7191a0ddc6d850f38daa1b645ef86db17ba1b5c5f086cb0a8e150c29e82f305ce110c09d85ef14b2195c877812f105e16a42d386f516562f2c38a83b500c227040ef90f187ba02c2146c28d0d49424e8498a58a1df0a4c26f86570d4a43b641690eb908e2112874d0e51382004c873c11f13e943962a382f305e2018406050e38eaa43863ed878ca1bf088c5d050cf9aba433c6a050dd80ee072a86dc6fb0e614366680864d19ed435e5e78507155143566e5826f1ab941468288302a1a332cc0d68d3c996f32dc36a90d321a22962869c53d05e60b9c09f50d1825e33fa867c21119fd43362a99002a06309bc81846e98dd20fea3dccfe90f71432e2a38543001e002c1c050c988e20d12863c21702f5431636a85190a95430e15e815ca18343041448285146d4306517829114d142fe368848d09ee14b285ec2d50caa42643c050b187d242c284bd097026942ee29a83c6a1730b7c29a815ca11f14b48478428a16f14b435f88510fb942d60b6813aa15f05b427390aea16707840df50b186120df2857c50d0a9542b6252843ca1570f8c28690a50a960e0c25283248bb31b6c1f785d8a15314d429b82f4a14f1b6c2ec50a589c2138c19250a399be337417a50a18efe0b527eec54d1fba069284fc5c90b8542760cf86478ad20632321c6430aae191a84dc5e30c7d40b637d87e88e4b40b439250998dea20ba84bc52d0e72211c3ef509582da13c4849c069027942462968427211f1f7c846c8470f811f9637c87e50a5921464298850a11720ec39250898956198a399c8270e65421e2af8322a10b165c3324ca19946328417a508383d20a740dc4d459a8a351c17a50818b2e183a83fc5e30ab5045e0b7811682af05ac0ab507d89de1ad239ac73520f720343b150798bd6156a08ec16f095a047283bc16f023941d615d827a889b05ac15e815688931134224852ca0e7031c7605071908e204a837c82710791f2642987c88f57214c3d5506d8b6241ae3ae87ff90721ffa834c6df0ffe16ba393c80d0e4d419e29e8535018e1322832c5470a7a0024006906380160ed2830c2f105ce417e00781c28f2f1f6c3cb502b807e40aa82dc6db0db2416a378c6f10ecd415e17d90568e1b20ec3864c93868e0d241a68d8319260034190505d801a0022814c34706920d346c18c93001a40a41914bdb8db61b642bb857917b5416617d9058a0b715dc2bc8c52a0b3113c82bc33307f641563c9883b0f6d414e18390518f161b7c36ec6dd0001413e3b081770dce1d423abc6f10ead41367ef81a2a097003c1d78324a0930bc41738041001e0ebc0dd807287f30bec1fc504782f61d343ae5045a0121ed281bc5a5206d3fd60008ff502f540de2ab90368e3b20e438e5043825e04a2820c2fb0be617c40fd902f07f140fe3ed87bc8f7720343dd47ef8fde0bec2a6503d84da403a81dc3f90dd31eec3749020a073169481bc6d70daa40d617382df206709d4344503185f60fec0fe902f8f7a1f6c3b9502d90761db2807c54d201e07f2815c00f001140a62028008a04f033c67f50258a9e1b6c36c85470a86159c1be85a2a04704bc06b50218fde153280fc76b0e9b20e43a6501da02a406e807854ca0331b6480bc6d705da0b9c10c8610a02b084c0fd5013842a40462a681fb201f1fbc806c80d0ee11b9641386e4a0173f7c0d35001807e02625cec62317393ffe36d86d720023ffa804c8390f15401e36c86d508de18fa802c03f01660262801c0c70419400636d86d70b5616b45cc4fff961e169c5864ffd8a9a1fc4375c6ed0dd600027fdc0c300113fe60bc8ff780023fd63a688390db9014e09780529fe7002c01f80088dc71e4c37186e18dc200027f8c54d06663fbe3f58fed90761e4a7f5c54d1fba06a27f4c8270ec13f9e3738fe58fda15327f1c63f047211f27f0c5ab0b5a316a7efc54d1fbb1d847edc8270fd93f662b686409faf151c2a1833506f5) (ReplayFast.packedGroup 6 0x1d542f98178996f0bc436a86d718721b6c61982e703862d2c60bc5a921a12e8600886d50a8e150c17982f105da305c0608ba0982f1b6436a8c37049a063c00887610ae21b5c61c86db18661b2c2a182f305da0b9c007811f204a27f42cd849b002615744e3822300b2015c5d88b4b14e617cc2d490ee95e3050c666476190961b5436c8c370dae30e436d8c3305e20bb45a585a91b6215cc2ba8c1715e2067c018802b138e296453990d3008201ba373c6e70ec2069a3b4c6d90dae150c29e86110c26177c21d41b783b216a414881b70ba241c43b44c7f827631fa641c0c7001131fe2a382f305e201d4039803f017d2f7e179853d05ce04ea5eec54705e60bc401880c097af123432b4ba1938e004c5d04bd38db21b5461b86d718720bb417385ef0be62f2e1118bb097931ce442387289743047c4fe4b2b85da0b9c573c5ef04452aa600581c294b304b40d585a9008e01d465945a38b46153c2d04a53990631fc1a48c888f3f195c1ad88330c33205c3cf46138c32154c30949f5819e033452949c1801600223e0c00d033d053e36a86db17ba1b645ef86d717c2053c59585a914b22b9c6df42d185da0b9c111414f8daa296436c8bdf0dae2f8417682e721ae1b5436c8bdf05a227d41278a590db62f740a78bc90ae6125c1ec86d717c21b2c2a3853d1b7e195c2d3883317961bdc3cf89c106b61f0417e83b493831b5416889f5029e2f24008801521ca2702168c6d50db62f7436b8be114b22e846df85a717962aa416885430a7a0bcc1768443087a046c83080c50012015465b4ba194b21b5436c8bdf0dae2f84573c2ed05ce435a554ca590daa1b6c5ee86d917be1b5c5f082ed05ce2cac2d490d71b7d296636a86db17ba1b645ef814f179215cc1ec86d717c21b2c29e82f305ce17bc4258b2b03b216a414885d110261bcc42286a509be43c2425c2f105ce06ea3e0c0450daa1b6c5ee86d917be053c5e48573092e0f64365824f0cae20bc37a87c102ce1c5452c805d1382077c05847c1808a1b5436d8bdd0db22f7c0a78bc90ae6125c36b8be10d9643bc55485a7138201845e546df8a860bcc1768ffb02350b4636a86db17ba1b645ef814f179215cc36b8be117a617c416887c1001e418465b8b2b0dbe16a46d847c18646421c2b08db485a31b5c36a8be10db22f7c5e985f10db62f740a78bc90ae6151c29e82ed05ce0b445e583b5008a1f0436f8dbf0b522cac030806913822964849824921bd1f0629e85470daa1b5c5f086db17ba053c5e482d117960ed402280410db22f7c2b9854305e60bb41738db10b522cac030806700d2270452c9093049e09244fa8ba10012046c06182188dbf1b6c36c86d70aba183c2ab859885a3169c17f8d7a829f1b5436c8bdf0db62f7436b8be10a8e150c0a780110dbe2f2c2d382d117a617c46df83a7070235ec2ae860f0bbe369420f8cfa874f1b6436b82ed05ce158430c860f0bc20862168c547029e00442a18bd706fe15c43e082fd0daa1b6c5ee86df17960f5436b8be10b4e136c36c8bdf0d960bb41738ae7008a0e9c3d287a70de61bdc409884b0ba20b4435285ef21af17cc86f4bd78f820bf436a86db17ba1b5c5f086df1796169c63683d509b6053c00886cb05e20b7c2b7818d15ce01141d390e70f4a1bcc38987df0a5a2f5c4e081df21ba02b25ebc6d50a8e0bcc17880bf011a022486b4ae78daa1b7c5e5814f0022151c17982f1018243cc4e047c1829e00442a1854706fa1b5436d8bdd0dae2f8436f8bcb0b4e14f417982ed19f6047c21d89f502123474062878b88e2040236fc14f00221b6c36c85470a8614f43c586df06120e04812859b0aba110a36fc6d50db62f743c58ae7029e004436b8be10a860bcc17686df0b5243a459546df8dae1b545f086d917be2f4c2f886db17ba1e2c5738575073636c46df855d0dbd1e2e0a780110daa151c2a1853d05e60bb417387c10f1615c41c0830917a633ec08f89f5019a43c23c5c7c121ee36fc1cd8db10b1e43e436fc3470daa24cc36c86d70a8614d430c860f041e176c2ef85e11b8636946ac81f90ed61b7c3c583031af60d846cb847b089e2f5a87cc7c11b62163c2c390f71b7e053c00886d50a8614f417982ed061242c467d811f087627d42ef81090ab634741c290c8a1ef1b5436c8bdf0dae2f842a1853d0bde17c45e9830908851f060a780110daa1b6c5ee86d717c2151c2a1853d0b52440c59590e513821f041da8381008a01a42b88a5921262f4c87390fb1551439e0a780110daa1b645ef854305e60bb424d90e695531b5c36a8be109be1b6c5ee83dd03be05a436c8bdf0d960bcc55450938dae1b545f084df0db62f741ee81df02d21b645ef86cb05e617c42498aa98cae20bc37a87150fc202b4296814b00ee42e455447c18daa1b6c5ee86d717c216a45959103029e004436c8bdf0d96150c29e82f305da0b9c17e830917a617c424984d721ee15c432b882d0de61f04214811f13ea033484950f7829e00445e7c2f105da067a0a7c6d50db22f7c36d8bdd05e20bb45e785710aea2b9c0a7819e874b1bcc3d283a4a1e71b5436d8bdd0dae2f842d38cb3009243da0a7c6d50db62f7436c8bdf179e15d45738031138200cc4fa90ff21f2053c87990f51656011c87bd0d314b143d617882e7038543ce36b86d517c21b6c5ee82f105ce)) (q (ReplayFast.packedGroup 6 0x2eec2f980f9159a03ac501824f0936011436582ed05be036406d814f00b2090430d8653105a1bcc39c902517be29fa812c16709be032c83840598db61b540758a0301f22b3406e8c5501b21cac5dd80590a8614f429a82f305ce27d423f80c7001200fc88780cb028632f2395c6d50db601640758a030ec227d453980c3018e0804886872b029d2f4e86c8cfe93eb1b6436a856d046e179c320477782ce4392395c6d50db21b6c63185430a6a348c23f90248dfb1b6436b84330bbe183a116c2d502261e04114c8310e55016636a86db01d6280c17882ed05ce002c007822d13ea067c2ae876904321b5436c86db18c603ac501800f045a17bc127849b0d960bc400582ed13ea067c2b88657105e1bd43c0882b0dfa1ddc2ae876901f22b340fa8059029e036c1598228845b1b5c36a86db18ca1b6463185430a7a0bb4173910a81f3444436a86db01f21e2c004800f01d6280c36b8c650db2318c2a1853d05da0b9c116910a8f1714d417982df0186056a116c22d01f217842f786d50db21b6c63180eb1406093c24d86d70d96150c29e853505e60bc417682df000a002c00789f5033e15c42ae86570c1e2e84417843b0dea1e0402c878b02b5016636a86d90db6318c0758a03049e059c36b8c650d9607fc0be8c0f17360a2415582d503a207344e4805916c927d6007800b01d61b6c36c85470a862f4c865837d0ace15742cd422d81f2178488880eb0db21b5c2a1853d05e20bb430986110aba158421d80c70012002c4fa40f9a22203ac36d86d50dae319436c8c6305e20bb417382df01f208b412080f70012002c0078219177617cc86787690aba27d6865819f17a51bb621d8612845b0b7c29a82f301f208fc0ad40f98daa1b6c0758a030db203e42b686410bb6179436b86d50db6319436c8c630a8614f417682e7043a10f437640f9829e444436a86d90db6318c0758a03049e126c0b380450dae319429e82f305da0b9c07c80090016003c4fa82190c422eec62a85f3045a036409d8bc994fe137c065907117920442889c78105a908b62a1853505e60bc417682df02be120c2b7818b031a067c04983410b1e1da46908c91021233fa07cc6d50db21b6c631853505e60b7c116862118aa03e40ad511185e600fc85c422d8a6a0bcc16f822d02b527d66af86db0daa0bb417382191a8634041088bba845b036436a86d90db6318c0758a03049e126c36b8c650d9614f417982e705be27d409d85ef14fe194c26f8293105620b437e86f30eee211411686a10552199c13c8c0e93eb1b5c36a86db18ca1b6463185430a7a0bcc17682e70186031410e843d02762eec62789f50be633fa887c13b14fd443636d86d50a6a0bcc17682e705be0864100814f02b6036c566510b8886088c376cc4f0dda2eea884c55f0b31441e063821ca083059c08a80b10ef31cac418871481d743fc88380d90db61b5436b8c650db2318c36580eb17be03bc07680c3018a2b3453f8c55029e190c2468621048a0acc6d58d5f024604848208653106e08b437d8778a20f440c539510590a61dda881c54305e60bb4005811ea1ff0bcc1768543023543f636d86d50a7a0bcc173838b0086317409e90b914fe048c56650fb849e194c08a90f9906a43de3f3872ea1e7074c2e850f180860022813c577204d43be07a9076a1d308fc3205071852604d2146c5f3051930ce124865694a730cc5298d6b069a35da577c6db0daa2bbc2b9907095df1b6c36a8aef1849439e39588310fc11bde37b87168e87214c3a150e5822a2f2409a50e38c521db4411c83b1045437e36c86d70daa176c31f86410c221114112820f07ee437681781f8a1af34746ac82ed05be09046e18227029d434e4258bb09867294c1a78c3298d3365c6d2844f1b852ec636d86d70daa2ec46348c64a127156430750718af22bf25e5cb010ae62f2a577c57515dd409e00b8c88a04b188462a4c7f8db21b5c36a8c670c423162634c5ab16d12ec636d86d5176130ce1a58d9297a71b6c36c85a30daa318c5018afd184a15e45e5c01919112ec62d385ad16c92e8636d86d90a8e150c1be89c78ad21662376c5f3204d015e36a86db18661b5c61c80570b521bb202bc0571ab234f436a87611762084467d476185da0b9c10c40579a7a015c3b086d512b21b6436b89c717a636fc2ae85e10c22183c107841b1742063c5e58d7b186f0ddc1904bcb860e438c0bc4ba18ec2271c65b8bd31b7e157436c85e10dae183c02b86db0a8614f42d18377169710ec0638a73808200224fec6db0db215a40ce859a938f32dc02b853d05e60b9c4258c7e8f1b042467d40578ec21b5436b8c390db630cc36c853d05e60bc417380570f1a070c5a585a91966323409f8a73008e271c01180250b451e3602b87610ae21b6436a8c370dae30e436d8c330d96150c17982ed008a002c5e98c8d18d2047c2d489fd1696126c12780590cae271c41b81df07ba02c40dbc6fb0e35015e3b085710db21b5461b86d718721b6c61986cb0a860bcc17682e7002232dc08f89fd0936093c0db89c700b2015c5a58a730b5233ec87780cb0bde2f2a0dbc6d90daa30dc17982ed0022150c65b811f13fa093c24d800f008a1d845d0857112b21b5c61c86db1866077c1ee8015036e1bb64258b4a836f1b2c2d481b70ba235ec40a83030dea1e3441786ed0cae) (ReplayFast.packedGroup 6 0x15a50fc00d06c60c824e4c5470a7a0ed237ec5610df903be36b86d518fe03bc62c499d82ce093c24d811121f2195a422c84d0e7f1f9c39f48138db61b642b3859a8de70d8c01d469d80b21b5c36a85430a6a0bcc17682df08fe435c08d82410b4e053c63f8c59140a03be06f8d2281470b9c16f80ef014609ea0ecc3170769028e2ee80a30ade16942a3853d0ab615841da40a38cce17bc87a805900ae0f5429e82e705e604f436c86d70daa1b2c5d889c919662a0c5428a390146136c34e81d9133a211437988130ba215d42b98a2917ba29ba4dec5610ab51dfe3bf8a7d14d6049c50f477f8efe2acc0918c0881df03bc4de874b14fd26f636b86d50bba2b22077ca43137a1b5c36a85e101de2b262d2868881df0b9c17881b90a7a0bcc09e86d50a6a132483380091592015c0778bb1139228e2564c5470a7a0ed418c86fc94ff0b9c17881b900b21b5c36a8ac894870b9c02c86d70daa0bc452181b914fe2b266098c17167d29fe17382f1037214f4179813d00b21b5c36a8a7f18be305c5af4a7f85ce0bc40dc86d70daa0bb416f8125150a28e43368cb9035a3512521c6d70daa1774345474b84e609b46b146fb8df61d2a4dec0430a7a0b9c179813d0a8e0bc416f80bd21ea1ca41c381cb137a14f417382f3027a016436b86d514862a142d48a3894870bcc2a382f1017a016436b86d5148616a44e58b9f188e011c03e8c989487016436a8b510b762c424dec2f105be072c2a382f3017a1b546598cd1038e26f4521804716211ca602b8bb10e512726659812f19f526ce1b180389093016436c86d5182215d4576477f824a0484564472b8daa1cac521473984e6069a395c6d5172a04945bd47298daa0bc41738cb3037e1c4e051899d009a26ca051c049009628e202cc6db0daa14f417982e700b2028c09f8a7e8df30d8c01b46f5976232ca1cec0f103090a362a1853d062210ea078c2ed05be15b412040a38146036436d86d50a6a0bcc16f815b159a03c40918c5c848b07fc13c40f18daa1b6c16f853501460364179815b159a0b9c0a38121181e0914627828d14060334078866704f50a3605180d921fd091636a86db05be14d405180d905e6056c5668121181e150c17682450236280a122c6d50db60b7c29a80a301b20bcc0ad8acd0dae319436c8c630d96150c29e849b049e037406d8c55029e0ff423f84c90c36199c07c85f3177607fc3b040f98526137c35090ed0ca503c636b86d50db6319414984df02ca016436c8c630d96151c17982f10be2124c35088451092213437986f50df21ca43ef87c30e7e14b42149071073a32dc1c18c4507a20f344e48c2501822f74017801115fa280c126811481df0b9c17881b900ae2ec486840a585ce0b7c2d2827a8147016436d86d505e20bb417382df03862d9405180a5035e3282052c0a30daa1b6c02c82e705e2070c05240a38daa1b6c05186f3108a1b5c632829309be1b6463186cb051a1a945958bba814b06c45b240a38daa1b6c0b280590db2318c2a382f305e21ca441680a317760294501849b049e044c00880c11392004c57e86cb05e20bb41738223033e17bc2b88656814b150c17982ed0236016436a86d90db6318c2a382f305e202944e480c10e7200b40178bc8814b1b5436c86db18c6029462a80a3177603e4077824d048a2bf2077c6d50db6028c5dd80a518aa1dfc0b286d70daa1b6c63282930d9620b436c8c63091a03e416a87df0a860bcc17682e7023e03bc39582230bde195a077c2ed0daa1b6436d8c63091a1b2c17380f100121b7c077821d0bde194a078c6d50db21b6c631848d0dae319426f816500b21b2c0788acd0a06409429640f18db61b5429a82f301e2053c15482b1181e2e6c04790c2848b0bcc1768543023e004436a86d90db6318c24687df0e261b5c63284df02ca1b2c0198c2507b614b4057850300ee42e456640a58daa1b6c3bf86d718ca0a4c0b286d918c61b2c07980f5159a053c12282b305aa1b5436d80a31776016436c8c630a860bcc176811f014a03e44e4802d0e722f262d1874599ee04bc65840f980b21b6c36a81db03ae2bf48418b64814b1b6c36a802f006627240ed8afc81471dfc3a287290dae1b5436d8c650526059402c86d918c61b2c2a382f305e209240758a0301f2147c246849718aa309487f80f301ea2b340a782b305aa054403b80bd1392029436d86d50a860bb416781db01462bf40a88033159a03cc83b40a58daa1b6c36c8c6301f2125c612848d18aa147c39480eb140609243bf87450dae3194149816500b21b2c64f80f301ea2b340a782b305aa05440ed80a515fa00cc63740f98daa1b6c36c8c630e5203ac50182490dae31942f9882d0e260594365854305e60bb43298657023e046c008872b01de002407c87391392433c5e480b0a19f0164812c3d721fa32da5e4c0590db61b5417882e703ae06e45b24739805a00bc57740f9825e03e2077c6d50db21b6c0778c6281f31b5436c86db18c6092436b8c650be61b2c41686530cae1ca40758a030a860bcc176811f02361cac07c80ef81de03b462a8621029d1cae014802715dd03e6004805921fa015c4258bb119f503ae12481650936032c08840598dae1b5436d8c650db2318c02280eb1406059c24d824f0e562eec02c8bdf1791016636b86d50db6319436c8c630e56))) (q (q (ReplayFast.packedGroup 6 0x18c06c899d0a7a0b9c53f8c5080c706542a3854301e2018c1be8311074d018e07881950dae1b5436c8c670bde0bcc1768543023e2814127802b0ae21b2c24d8657105e20c43c087e102ce05cc02c82e701460d844098769043217844fa860f051a09a40778be103fe05f46098b9f03a60aac16a8287050a2a140318b6884d3016436b86d50d960cd41fe8c4718be0f3c27c852d09a6133c5428065187103c60ca86d70daa1b6463385ef05e60bb42a1811f140a093c01585710d96126c32b882f10621f840b3817300b214f417380f106c209a419a8c47079e173c2f0860f08760ff462f84f90a5a04ec2698a848b9f05cc3b0876884d300ac0788567032a0d8405186d50dae0bcc1768543023e28140b986d90a7a09a42f08b4b0c1d03c60ca86d70daa1b6463385ef05e60bb42a1811f140a093c01585710d96126c32b882f106220540b980590db6151c29a837d0dfa11f407885e10c1e0c2461c83d5089203bc5f085690b3605f45cf90d321e5112636c86d50aca18fa078c5430a6a11f436c86d501e209a612485db0c7d092636b86d505da0b7c53541958db200ac0b986db138d00ae179853d05ce04ec36a86d70db2319c02c82f30a8e150c17882ed04d200ac08f8381159100ae13486d50dae09245de8a8502ca1b6463380590a8e150c29e8011032a093c24d84490ae615d46148b0106f600ac01880a3139601140ef83dd208202c4066871718a2205c21d872d0226173c0049111159e037406d8c5917c23f5c0be8c470b762e7a2e7c2ed05ce031c10c44498dae1b5436c8c67032a126c127801104d22a140b285ef0d960bcc29a82df19ee112432b80cd106a31443f3872f022603642e7800b0ca20024202815b18be048c56746518dae1b54888803f15e22b3a2e7c6d70daa11563a28a84832b004413486d70daa2a140b285ef0db2319c02c86cb05e6151c2a182ed140a046c0ca837b005e00cc05189cb160201140ef83dd0aea093405884490e3211c43f38c59106a2f5a0cac2f305da150c36a86d7140a046c0088269150a17bc36c8c6700b21b2c61483d90ae6125c22480c508aa2c040ee824d0cae20bc4198831102e20543ac85d1032a212c5b48bb1036a30e4658804120c9115636a86d7140a009c00480410e89112636b86d50a8614f421d8a7d18a109a636a86d7150a05942f786d918ce016436582fd04d230a41ec8573092e33dc22480110ce20d6c169824d049e1e745808a05106200b438a89cb025e02c2224c0590dae1b5436c8c670ae60bcc2a182f105da047c6448a050032067c580426985fa1b5436b8a850bde1b6463380590d960bcc2a3854305da09a408f837f140a028c127849b008a0ebc61c83d509ba2f3c58085750cae20b442387a5074509a636b86d50db2319c134824d049e2c040198a0484d30d8c00886fd0bde1b5c36a86d918ce016436585430a6a173c502849b089215d458080311396077c1ee86510ca6186c23d8c5908aa30e41848c51019a33cc1348cee88ab059426e804901621c6c38b8789102e1fa4396852d08aa044a328c05907ba077c36b86d50db2319c24d8165105e20d441887e70e2a1cbc05881150092033461c830918a1112636b86d50db2319c2e78a0509360d8c00886fd02ca17bc02c86cb0a8614d467b8da30cae0334417883518a220c43f383090fc21cbc61c811307aa137406c844908fa31622e7c36300221bf40b281730bde1b5c36a86d918ce0164365802f0066272c58081df07ba15d46d18d9304d236dc32885db105e183c41883090e2a30e402480b084d31b5c36a85430a6a186c227847b18b1092636b86d5150a05cc2f786d918ce016436582f30a860bb410782490ed20bf41348a05023e004433885cf185119c61ec8573092e1e7a2e7c1730ed20bcc1768543023e003436b86d90c261b545428309005e30e44e58049109601d437a426982e61b6436b820f0c22176c2ee85e10ed21bf4309828b0daa319c1248165130a0164365849b019633dc6718d050ae630a41848c390d3a33ec06c85cf0222153439787ed0fce209c3c2883d05aa09a433841738dae1b540b9884b16d129ae1208a6a82e71b5436b8a830c1a2ef42ae856105e614f41738acd027605ca566c6d70daa1b6463385470a860bc4176819f07022c045778b2a82e72bf42ae8acd0356010403586d70daa2a14541860d177a1b64633805916ca30a42b98d3919ee05cc0658b01005a2812541c55d15fa2b345414b658aba2bf456686d70daa1b64633805900622a0c580860d0aea2ef4595c1731a712bf62b08aed8dae1b54179853d05ce43d44e4813f16d230e437a804d15092b3636b86d50db2319c02c82f105da432c881800b159330a4502819f17952a0e54182e705da1b5c36c86130432031c2ae85610daa319c02c85470a86212c0048b6915920dec61485731a7206bc6d84ac98082028a541c55d0ac21b5c36a86d918ce01642a385430a7a10ec6288a7d0ae615d46148b0106f60e040198031002228144e581df00b20f7436b86d50db2319c127849305e614f417380a3008a410453fc0cd02762a1253eccf71aee107c6d14a6f8bbe4062078c6d90dae1b542a1853508fa03c45f0864301dd29ae0778be09487176c2ae85650ab528e62c3855a908b06bc69c46a589be41c442286a4945311c407f46f58dea) (ReplayFast.packedGroup 6 0x172267c49f0a260f8c2a5445589220bfc1a94449891e037408842d182d2012426e813484d3059414780470269092603482a32165065610982171d9503be127849b0a5a439c08840ad80820e4a02ec4a3023500ae07786d70daa02b402e803f17be2a140158008815b02b400582d081df02b457640eb8bc61a22015c0ad00561b5c36a85430a7a0bb4173844318a203ac06880cd177a281436f821c81d71b5c36a802b0a8602b429e844318a21b6463382ed05ce33fc67585f5083a2ef48838cf2815b01740758043015903ae01586d70daa1b6463382f30a8e150c29e82f105da0b9c006800f027e0304111811f150a272c5de8a05019633fc63a85f5002a31441888c28815b00240ca80ad00561b5c36a86d918ce0bcc2a182ed05ce03ac67f8377023e28140778c510bea2ef410e820101861e2c5f08cdb01b62b3a0cac0ad0dae1b54179854305da03ac1bb811f140a03bc62880cd17be2a12077c02b0a8614f421e8407018e10040628449049103ae056855f00561b5c36a86db0db20bcc2a1853d05da0c8c2cc843d0aca031c20080c50492046c50240ad80ba01dc36b86d50db2319c02c82f30a8e150c29e82e7015a03ac628849304d215cc2ba8c2916020dfc0188033002206544e58a0502d20f74057824f0e2e205c3968a7f022903ae13480eb015a017403b802b0dae1b5436c8c6700b2151c2a1853d0ae615d46148b0106fe0c2418880310022065461c800913960f540b480af0e361e243f4843d0802101462c8c5f099e42fa075c0ad00ba01dc36b86d50db2319c02c82f30a8e150c29e82e7007e04f4542816501de15cc2ba8c2916020dfc0188011032a00cc4e58a0507ba093c24d80af0e2e205c39680eb022903be36b86d50a7a017401f82e705e604f422a40ad80b21b5c36a86d918ce02b4614857304d102b61b186d70daa1b64633805905e20bb40cf8b010aea09a202ec6d70daa1b64633805905e20bb402e80ad01de0c9c66685730aea30a45808363033d0c9e36d86d90ace05ce1b0910881e315ac0b940ef805602b40778cd2815b017405680f106da0d84168c02b0dae1b5417985430a7a0bb41738223023e03bc2218bbd140a0b4467f40f1815a017401586d70daa1b6463380590a8614f417882ed05ce088c1348bbd0aea2c040cf8363006603c42218a0505a3033c62840ad8dae1b5436c8c6700b230a42b980ad05a209a60158db51a721b5c36a82ed05ce09a2168c0590dae1b5461483d90db2319c24b805d064e15cc1ac87a10fce20d401586db0d960bb417385670b32157c11180ef18662ef2056c6d70daa30a4179854705e2004405f89cb014202b20b9c5e5200d02b636a86d705e60bb42a1811f140a00ac36c8c6700b200541688c9102e631d202ec6d70daa0bcc2a3854305e20bb402e80bf139602b408f8a0501d6326c63a80a119790e9e1d7804100d902b636b86d517be2a142a382f105e6017405f89cb209202b2168c49b07ba077c0b48573002a02c41ad871b03271e243d140ad8daa1b5c17982ed0a86047c502802b0a8e14f41be84431852314400a80cd18e9017636b86d50db2319c02c82f30a7a0b9c008805d0ae615d46148b01032a00cc0188a051396093c24d83dd0326410409d802b0dae1b5417682e70159064e02280590daa1b5c36c8c6700ba15cc6148575160200cc502857101d603c601586d70daa1b6463382ed05ce2f4c67f822319be27d45de821319c503ae01586d70daa0bcc29e82ed05ce04fc056c223150a032c5de405d81e206540758377074e1b5436b805d139605a400880ad0fce1c6405880450dae1b542a3853d05e20b9c1da81c31872012c5b440ad8daa1b5c07880eb032a004436c8c670eb60674580824d0325017607880eb06ee004401586d70daa1b6463382f30a8e0bc405e8031005e01145808a05049a126c05685cf18a219445b4805d150a148c14582d11779194636a86d7187200ac02c85ab1b7e35ec0b98cfa8b9f00ac293c5430a7a110a056c6d70daa1b64633849b008a00ac2a1853d00c2017c5b48a85051e02b4291c0cd09b21dda1d3c01100561b5c36a86d918ce016417985470a8614f417885270a460f741ea89cb187202f4018802f00c2017c0228b01140a2da4542824d051e1ddc06680ac851b0ebc05e426999ee088c10b8bbc832b016436b86d503ba077c5808031139503c607880eb999a364c36b86d50a8e14d41dc80ea82e700ac36b86d50a8614f417e8423015903c636c86db033a168a077c02b0dae1b5436c8c670a8614f417682e70446110c5de85f518a103ae1e38c46815b110c62840a38fce1c62031c1df07ba02b2015c02b02e627f4015857102e617bc36b86d50db2319c36582f30a8e150c29e82ed05ce047c502819500c603644ce80eb0ed20df405180ef000a08642f082350c1e0404238843a81df1b5436b8a0505e6150c29e82e702762a140668c51087603142388009222203fa075c6d70daa1b6463382f305da150c08f8a050936093c2f7802b0ae21b2c32b88350fce1cbc0b3806301b2044c0ca882d108e1e942a3853d05e20b9c17e80ef061230e4078813f01822a144e580eb002601245de8b0121061bd2078c05907aa1b5c36a82f30a7a0b9c022813b150a13741d140ef8dae1b5436585ef005615c417982ed0a86047c50286d918ce)) (q (ReplayFast.packedGroup 6 0x6043f58a051083363c2298d108fd727143f585b91081281622784571a29210636d8a04830b04f400485570a9e1b6436b85430a7a0bc417682e7041221040c24aeb8daa155c2aa86d70ade15a434384b11b2641646d14ae18ad215bc4dc86d50aae155436b86890d0e12c413286db0db22bac0e2818302fe2b843dccd931b460be422781a90f720fea572c6d50aae155436b86870ade2b6c09e80090ad226e42a1853508f6153c36d82f105ce36dc6ce8dab15ca0e0c6498dc30b92308c60e8c1508a216b46918b41046a040488181be95cb1b542ab85550dae1a242b78d9d05f209945728aea95df08d40824aeb827a0024179853505e20bb416f809d0132056c11a818500464272572c1c51fd52a0e36a85570aaa1b5c34384b119aa331c17c84c71506332a571c6d50aae155436b903502752b8653589c50c46187c62985b718792b6e36a85570aaa1b5c56cc4c70d0d2b563d29058959f36ac2288d22940b2bcc82d8c1c938b1b6436a805915de28142bb8c269093187c57a905b183d210684e800d0876183c11147eb8db61b6456c47bd8aea15dc5c04793972e2b6c2bc8b7e86571b6436a805918ae15d457b413b85ce0b7c13d88410ade15b409d87eb04e60cac35c884903022b3a195c56f0ada09cc3c985570db61b6419581a90eca1f6c3de89c5041a060c0c08b7716ea15d456a49c585f2030c0638d231b5612dc22883fa865715b42b785710db61b6436b832b030221242dc8c0d18162bac334857918062f9c83389b886571e4c1958ae08fd704ec2b6856f10821d2c3f58a7d0f251fae2b6813b0e9615bc42082e705be09ec3c982f906562b840c088490d72403c6af47939b3a1ae402c85c91b2d0cae3d28571027a153c36d86d70a8e150c29e853506561ae42dc8c0d0cd2300c264902907ea2f9c1bd8dc305fa1a544dd432b85f21b6436a8059182217242b9854d0fd620ec6e187930c420caa09dc56d0ade210417382df04f6373c572813b15c6271436d86d90a8614d4605861f0c3a2f045ff8235090504ee2b78d9f0ada373c36d86d90a8614d409d8af1030608d40c084831a4e115c56ccb8f15b215d45c64af18ade367c2b68dcf027a155c2aa820d20ce030c1cc8d27076e2b0209dc56f1b3e15b46e785570f4a04ec10682351a4e2b0622b8a8a82771e946cf8dcf0db61b5417985430a7a14d417390670f16030c06384831a4e04ec6d684570efe41642dc812715812b962b78d9f05f215b46e782e705be09ec3a58d6315c62b94576c5b91fd52b9636d86d91816187c8074ae3938a0162570c6db029e16e45e04ac98f4a1b6c36a8bf50b722fe2420c2e705be09ec36a85430a6a15a42b7856d1b7636dc6c986b904e621045648acf046a120c68c845718012b3e36a86d91822155c2a18535029e083431080c309063002564cd9305f209cc6aa8ac9159b0894807484184e604f42aa83b70f4a0e640d484b10ecf1d9c33a877b10812b2636a86d91b6e1ae46088d93029e1884545c2f91fe12a1636d86d516e22dec2db8b749507113c374402180420302535c6db0db229ac5ed8bc50aea2f1a53fc7bd07f529f60d482f91fbd29ae36d86d915c62b942b98ae094b32dd43358b98948335541378b70940b1b6436a8aef15fd272e35c85c48eb31b6436a8758938f30fc2dc8c3a8eb31d644e3861f0c3a2db24e3c6d50db21d640a786211721202641d8808938b17246e349bb9b9236ac37e8d828fe71fcc2a649b9827a151c2a1837b20ba0dfa416c6d7029e2efc3348bc2902b19bc336802a8f471c4c621866b18811cae1398fea8e271b5c36a8bf317f219a45fb413d8aae155436d86d70daa0bcc2a3853d0a6a0bc417382df00061c4c03b81cb0e561a2434390c300820e3c1c580bd027a06fc4dd472b8e2601dc2a38535102a1cac2b783c68e5714f417382f3008204f403b82f10a8e02f416f827b0396000c36d86d7138a0e2c0e387a30e5626dc4dc8a3f16e220b40238cb8938b14f417382f3027a01dc1788547017a0b7c85c81cb0db61b5c4ddc729038e26dc4dd8b87171226e452c8a3e937716dc4dd807b153526de58685b7161126765978a2f009226b23d1c72b0db61e8c2db8b9290670bdc7ef482f96162a2c0938b04905b06843358b888e27010c38985570aaa1b5c36a82f30a8e14f417882e705be01041c3838f017a326409e8687037e334466b827b0e5206c413988130e6319a459e47138086155c2aa86db0dae1b5417985470a7a0bc417382df0396010405e8c99027a205466881b10e2620b4343838b0e521cc45a3482d8daa0b9c16f8cd704f609cc5828b3f0b7a2cc2389c6db0daa1c4c7ff85bd0b722d3240ac2e700820bc40df4813966e19ac5ae47a38f461e962de85bb00b11e8e36d872b0b6e2dd40928a408f3f26dc4e2807f13451e066178c2d0b522d123b4c54d1fde0cba398c5b7168616a4615470f96fa306c2dc8c188dcb050c2fec08500021b94387435982ca03341258114832704541ac81930e6117462fe86070ab5077636981dd0aee17423b0c1eb01791d6e28786c88eb32dbc5ce8b8e8e5f0fcc0f980be8e370a9c359471987d2138c2a5471782de03cc0af46f587e202f236fc60b09d61ac234ec6d704ba180c330413f82da04fa338c5e70ca3031c20c45cf85261a8a291c00d0abe30da07ac0f504aa) (ReplayFast.packedGroup 6 0x206e20f881a95b302847f2870500a12b561098acf83f22aee80f817a950b17ac0618235041926f61368a00936705dc0d28853831e211e0e28188907717744de48398dc2208c3134831852e06fa413d03f07ed206e1fb9045060d205e0fc87258e4a039a406c2fb1fe920062f580c304191fde17d8ffc8feb18a41fd86b709621a420c9c49903251fc60b2909681f31b3c07c40ef82ce03ba352c1650d491f9e17d90de8fb71b4487d4359892a0d6222ac3d308a91bce00686f28f4300344d9444982ce11222e7c6cf0b9d1e2636c9084860f0bdc18346578da2195a32ac6d10ca9193e368864e826b059409a46bf8d9a1afa055c16901550c0617b8300860b0bdc182430385ee0c0a329c6d10ca51a7e367869e865b0be4196433185f20cc2058c169016104560b38114821f059c087411182ce0442089c16702251a8636786a08d471b3c35147418f121d023bdc7e70f411d263f3874880031dec00047758ef61dd2391c77b0e451c263bd87088e071dec38147378fb61cda390c7db0e411c1e3ed87068e031f6c38047af902e1eba3d3c8170f4d1f3641887cc8f8720c43e1479d90621e723eac8470fa91f4e42987d28fd3203440d471f901a1c7a1efc82707bd1f8e41388008e0b209c38247e190761fda37fc83b0dfd1f7e41c87f48a9b1fc42a6452d8fd214b23eec7e30a591ece3f0852c8f0b1f7c29647838fba14b21efc7b307bd0b563c282d48ddf1e0c16a40018dde00023dcc6cf09f619a426887b887ef0bec1fb43fb85f60fea057c169015d0cce17c833282a3058c0a841dd87b2077238bc5170e2d1d6e36a875a8dbf1b5c36f4a838db2422238dc6d70e351d860b887608deb05c437a43a7801e0e9a02ec16f00b929fe14b90b280c705a40314a6b894a42c2520c6d720f903060b880c0817705c405d40b982e202e205fc171017d02f60b880bc827305b409c413782da04da0afc16b02bd056e0b5815a8baf1b6c2eb45d58db617522e9c6db0ba5047e0b7811e823305bc08c411b82de046a35ac6d70d69199636c86648d931b5436446638db2198a330c6d90cc1197e36c865e82b305ac0ac415d82d60572363c6d50d8d1b1636a86c48d871b5436146c18daa1b02359c6d70d651ac636b86b08d5f1b5c35746ad8dae1ab2397c1710e5d03d60b780f4940b0a8c84a4a0183fa1dc40d349fd8d261a3a3c3c2d50a5a40b43c3477d8efa0b524e4c2d50f121e1a4e3c1fd138b06a43b8d07b0ee126e601f80b300dd202e2a68fdb101521264fe8ba08f4703b436c86d50c8208943d1420381da1b6436a85430a6a080a420c0c5048120fe1bd800d06fd1e8e2a687f1201e1f6c40a8a7e86571ae419540eb8dae1b5407547138e2620543d148298d2a36d23d1c6d70daa1e8a3acc6b900b11c4610a8d0482eb084c0ba45a18fb61c421cec60d08850bce22b83328407179c7f1864082ff03b436d86d90a8e150c2d0859b0abe41941be413b85f20bec6c740ed8ade0b9c16f80ed206e09dc29a8547027601dc1e3820302fe1d2c09ecac9150903b610180ed027601dc09e85550a8e14d417882ed018e15a42b783c70012067c006800b13920e52101c13b00ee151c29a82f105ce0b7c2b4856f078e072c179903704ee20a41ce8759040627145208dba873b0bcc17882df027601dc0e5839d01d90bce17980ed018e1d6417882df027601dc0e5856f0a6a151c1e3856d0ad21b544148203138a36dc6dd86b9171520a60e3813a8f7b071c0d4439d818a0e723acc56f0ad226e2179cadb01d90a3636b86d515b1061640688288307203441f40ed8ade04ec03b813d0aaa0bcc2a385430a6a0bc416f85690ada0f1c23d81cb03061ef40c281c710820ee41ca8d9d0eb20604101837b051a03b2420c13b0ada060c0e385690f7a0bc416f8077039614d42a383c70db62e1c2e48c68830704ec29a854700ee0f1c2a1856d08f60bc416f81cb03061e9442040ed8a8e150c1bf89b9109203b401a49c58772364a424c5470a860c341bd42038db2080a41ecd9f107a373a3decd931b6e113c6d1420384061ef456e857315ad210636d86d5170a2e342db8b90907b113c6d6432f85f20cba416c2f905ee35aa0a7c82d102a053a3f6c4b71811053e36b814f105a19ac5ec47eb8db61b5c02c8c5b0cd6300a3ecc6950b9225f23cac2f90666170c3c587948f7312e435f87d90fce215a3c9c6950a9a19cc83787ec8e1f1b6c36a870e8f17209c40541d98a8e14f40ec4675868e063c2d1432b8cea3f9c41e4021a2060bcc2a382f10041080e36d86d90f2506160c288411b3906165028ace83071b6c36a89c7170904ee2b686d50aae155436b813b0d0e12c434482650a9e1b642a1853d0a6a15a42b78ae315062b6c23d8183000a0814101878b0186184421e81850f720cac6c78d111b3633bc22987ea865715bc2a1853508f615a4258854f0a8e281419583b707060c941bd89c51092172482c8da4938b1b6436a805918ae15cc610432b827a1b6404e817f065621242db8bcd0c3e30f2424c6db0db2314c30f8bd48f73364c6d18ad50f711fae210864d189106162a1853d087a0bcc176811b0a6a11ec6ce8dab1a02348c6e4842108a22aec5e880db1401060e2b785430a6a2b6c23d85690db226e45728ae1076e2bac0c2818302fe27145358623109106162b78185046a)))) (q (q (q (ReplayFast.packedGroup 6 0x56c146855301da1b6c36c86d50a8e150c29e82f1027a072c021809707320e541da80b300b6002420580c70c7e0d141be85270636023c0d78c990522350a293c72917cd0a4636a86b900b200ac2d4884b167d05fe0d7900a804f154414680ed05e20b9c16f80c5004e432413d85270d4a32cc3a5817f039604f20bfc5510aa603b436c86d70daa151c2a1853d05da0b9c0218395001241941da910300ca016c1be804504324004148855d02fe110c0be86410c1a1ca418d85a9005616dc5fb472997c616dc5f542918a8e150c1be86db0dae1b2c2b18a530bde2f9c5f4829117451a962a8828d004e32cc04745278aa20a3416f802705ce09ec2a982ed03b315840148c93011e088c5e8408f85ce0bc40dd82df04f61b6c36a874b16622cfc2db8b38805301041d78394804f03142a3802708e200a40048043217500a6013847105ce0b7c2a8828d08e632cc13b80c50db61b5c36585430a7a0bb40018029011e0ff41cb81d920ca29ac0338065008a440c22182190e9617bc2ae8a5317ce2fa45d18b2d0523296c4fb85a90522032c352408f80520b9c16f8551051a09dc2a986db0db21b5c17882ed082e12c41c1874b011e157410d81bb0a4e2ccc58a8b3916762cbc59e85f50b4e36fa293c82d0dae324c64c91030c1a149c1958dc28c1b1b6c02c8bfd13f62ea40678b828a4f16ac2d48bf08637365c6bd834b1919023e36c86d705da0b9c10c86130ac500a617382df0aa20a3413b86db0a8e0bc42af800f06261f04830800d0182324c3a58b2d167226b48138ad2804f03142a98419082a0e3c004831b018a154c20c838f01da00242a385430a6a0b7c293855d004e0f0c1a1815d070200a407f40278aa6031420a860d0aba17bc20c838f0706154414682e705be09ec5e8874b001220fc2a390bb05ce0bc40dd853d216a00242a886db0a6a009c047808d020a01c40be8c9315a628bc59c8b2d0aee1d12013c2e705e206ec07686d905da06240cf8bdf004600440138c930e522c545178b3513ca2cec59681650196122c30e87da8a4f03142a98527082932ce2a8828d05ce0b7c13d8235219932c62ae8222995f00d42c780368e1f294c3874cad837601aa651c41b0609189e6b190210f761fcc3ba86e1104603b40fc8ca31a4e0d0c22284790c4e373a651c20f0db21b5c64f8dcb0c26184420d85db07ee114c6e74c9f8e22358a41cc2271071326e17682df01e211c41204c9985e20bb417382df1b8e06bc6a24c93a1a206bc0d88ca2992311141fd4c898642003c8684c7f81da0d02570c0ed15c11f0617882ed0f8131d610b8178907f151c2a1883e96ff2dfc0fd4c6f85ce0b7c13d4c6781da062a632c2fb1fc903ae17382df04ea03aa631c64d0c490a362f4828c98bf050c0424c5d9a4e1b9466b40258012009404b47678ece06a262dc9f51aa1316620e882681ef03dc0ad4c57a09e069a52cc6db0dae296262ad0eb0f091f9e307841b0fcd309617d8c2498a309b46ae4c4f9b561ae46d64b839a0a1ae46804b7fa05e0fe24dbc6db0daa26da5a8cd9f1b0e0d246dd49b7969a26dc5884b4d8f4a1b6c36a8b4d0b722d42387c6db0daa1c3c3d28b7f0b6e2e0a624d101065d2f7e17882ed033e002c0598bdf00d9311e12b866285a705a43ee87b30dee08a405782d3022900ee00180bd017607bc01d4c4589da310e14c813e811f30e4049808f0729310615181be987f15442aa8369068612842cc4c3d83ce175a61dc1cb03c6062a61cc2c702b900ce019825f023d30de252849d067930ce2e48bb10b6530be04e8097185b07940604c2b8a6611fa566c1c503422b32614c2510481309e68c8d1705e930962298b4098471a8487590a0984308940c54c1f838a307611289c6959b2b340c64c1b8a36057260cc2e305d2087260bc22703f930560ad809c982720047b14c0f995e32b417a4c0187d6429a5ffc3eb17f307b42eb4bf58d3613443c3444f889e0cc25f9c3e506812f861f6876097bb06c40284bdb8a9e0d025ecc6f110212dc62b3834080eb0ddc5b8407180ea000c0384bd78d221a1c14d86b497ab0a8435a4bd384ae19825e8c0c704152f3e1128ad48dcf1b9c3a84bcd87360c7a5e5c77103f52f1e5e381a6979309b48094bc784ca1a425e2c56108660c925e1c6190fb92f065cd8416977b12941bd44c3897a130c2a54bbb8d1e1ad416b86c897631ffc36e4ba18ac20c825cfc433173b10545cdc00506492e662f48418972f40241814b9587ca175a2bfc5c90afd2e460f081ba971f10841fb4b8d8bba15742ad4b099fd22c225c5c5a10ec92e261a38300970f00341b18322970b093c3c34b8186ba0d02346c56706c20d02345c68d0ab21a2a5bec1c703492dde0e38fdc96e300348434b6d8ace2db23a4c74905a92dbe3d787dc96db0d841a14b698abe003c8438321093a13a42a54b6584c212843304b4b8abe156a5a3c21303f12d0e0d7817a94830a845204827904e15325a0c10901ce1c9c8104b2b8dd61dcc0fc4b0d842a07e2585c4f3054e04fa584c265034d2c160508050960306bc57b4aff883a108475e4afd9e86107c7634af7832205da57ac18f02ed2bce22283b706892bc6429817695d740fc3aa4acf84222b3a572c421042a43741fb4add831a062c0e2818f15b92b8e1a38ae1876e0d0256ed04f03492b6e2ee86a70d1d) (ReplayFast.packedGroup 6 0x157433a89f51ab919d62a9817f05f603b436a86d90c7e11143d1855f13ea31646a54527888e21140ec444782fe0764012867521a6149c0bf802503b219d402c85c900561a5437690d30aa603b436a86d9088e18fc222855f0aba35fc395c81b19fd1bb66d1855d1b5119d601281d902fe1bb4223872b0cce154429e85350e62368c2e485b3073619d2398c0250dda157c2ae8d731b5234d417b86dd0e9a431c679472b804a20143ba87e30db203b436a85530c8208940bf81d918b61b6c36b8fe505ee07f46b9866b0abe25f42e48da28ddb111c0bf81d90dda1ca433485b50fc63192394c55301da1b5436c863f088a135a376c551073614f40bf8667004a14d433ac4c90cce1b5c17882e705be0e5c020827b037e204c40a8730888f05fc0ec80250cce111c8698c4f05f61ae436b85430a7a0bc417386751b921a54376855f1b0610e420e81bb16a91bb66db85c9176216c233ac6d90dae150c29e85611a863fd410786ec888f1b6c36c84470d7200ac34a85270abe15746bf8d4105ee1b743a6900902ee19d4181452780b2172436c86d70a4e368c2b082fb1aee34e436e874d201205ec18386cb841e106c30944479b560bec223452780b200ac2e48828888f1b7461987ff1b6e16d42ae86951b9105fe0ec85530aa21b5c36a817f0d0e111c29a82f105ce0b7c021804102ba09ec66b81cb197206fc0e381b1105d111e2a986d50dae15440bf8687004a36b40ec83970736326422382fb0abe149a223c6d50dae154c2a8817f0d0e00940ec8397073632646d682fb088e1574293cc331b75111e6c38dad05f6372c20e905282ff149c22384b103b200942a985510db61b5c36a853d0a6a0bc417384c90d1205fc3658fe91fca0bdc6b9855f037634d46d181af0dd3172447c46cb84ca076401281a70c1b06bc69a417f84ca05fc17d80ed20423f943dd8fe907f606a40d38453038a06bc6848235031905fe17d817f1a85149e01285530aa21b5c36a853d0a6a0b9c16f90330991111e25880250aa603b436c86d50c7e11142238dad09af0bec37444478aa227d407541d98aa603b436c86d503b2347487480250a4e371c0ec8d1d0daa1b5c2a985510d0e1a241328da51b8612c417d80ed0a6a0b7c81087bb07f611146348345088e0f0c311815d201e3564225c0c315dd111e015805909620bec63680ed0d963f9481087330f760fec1fc8445088e112c26b83450706015c1ea8785025243ac2e74527804a0e760138da483b300946d282fb0aa6154436b86d505ce0b7c0138dc70d0e1a24258827513ea370c034c4530dd1009e17d86d50a7a14d417382df0cce12dc13984c904f6302457687ea804b154436a853505ce0b7c1468027004a01a468e8dc702b609ec139839d01e20f0c6e181d90d72050c559439d80d2365c148c2f91ff901a61ce85270aa20a3417382df04f60a44394860d00d216e43a287950ac21caa3caca7d1b351d1617386d70a7a1a544a28793024642d4534472b905a3faa034c551051a0e7414882df05ce09ec2938141004a1b54178802b0b4e16a402b8b3f070606fc034877e8c1b0b7c173827b0daa0bc430685b90376326459f47298522154414682df05ce09ec01282f101e20f0c0e581d9038e06a44818fde8523154414682df05ce149c01280270dae1b54178872901e20f0c0e581d9038e06ec1488b11161e19ac0a18d268e531544146874b04e61caa352c74d02f50e7629380250aa20a3417382df04f60e741c186a504e61544146874b0e521cae4fa8551051a009c6938d9f004a0edc5608dce8e53154414682df05ce09ec02c8025076e009c36d82f101e20f0c0e581d9038e29644888c5c8d4b1b6c36b82f105ce30345f785ad03762ce21cec551051a0b7c173827b00b20adc36d853d0d4a0e74063874b216a300c0918a648d4b154414682df05ce09ec01286db05e203c41e181cb03b2071c5ba812717250e762a984170832154414682df05ce09ec012802707ea151c2a1853d0a6a0f1c24180430c360e5c18a86a50e960e745e846a580b21b6c36b8c0d0f72300a293c0270daa14d417882e705be056c2938059005616a40dd8a968a4f154414682df05ce09ec013853502b600941db86db0dae0bc429386a515962ab43a5866b1b3e349c39481a103762a52394c79508ae1c3e4fa8dce8d4b0b7c173827b0a6a056c2dc860d04e62304395460d9b3e0be464c8fdc8a4f154414682df05ce09ec013853502b600941db86db05e203c41e181cb03b2071c54c8a9b04e6371c2dc85c9010a36ec2d083271b0e0bdc2a6431b8b4202120ecccd119ae335435c80590056172434a8ccd0aba334a09ecb8b0109023e8048306804b154414682e705be09ec2a8828d0aa60bb417381d9011e009c29a82df0aa2056c146855301da0bc4173874b018e2f4409e83410a4e00940e5831a804b010c01245278aa203b42a3854305e20b7c1c0858f0312072c0218097072a002402d80c0827b1544146874b018e009c09e431b837626dc148c273193104f62a3854305da0b9c09e8cb106f504f609e884b052201044e042918aa2151c29e82f105be0ed4148413d8a6a0b7c0ad85510a8e14f417882e7027a0ed40df8291872a010c0e58c93136d04f62a882f105da0b9c16f8041072a002402d8223012e15740e5870e811f009c29a82df0aa2)) (q (ReplayFast.packedGroup 6 0x8d401080231a3a27fc3c68c8c814b080c13986110a4e03c40d4875f0eba208c3a680a51a3a080c07889f51b861ae40768627044a18a42228457068a365a313c0ed01e208240c5820f031e05e469e40a5804a03b42ad8235014a0832308c52701e2080c17382df1ab209dc1378ac901e2080c6ac826f05ce0b7c13b80ed0db21b540d48fe90c2219046e186b9128e3f92308c20304de3072293c0f1040603b42938d5904de18440e281c719a20f0c6cb818d044a1c3a308c3b70c2118363068b788c2303c4101826f01da1b6436a81a9138e1d7c11288090c82272c6e1460d96f619a45b9452781e2080c293802b0d7227d46e1452781e20094076855b05ce0bc40dd838d04061834293838d070a009417c82fb05ee365c6d28d7b08320cd4644452799260edc17882ed13ea370c29381c7088e33441e18ff31016067a306c2030daa183480586d5102a19ac5af460d91fe19a447b432b8bf60fe481f881c83472bac1fc40f1804a03b42ad820301e220540d1866900b216a402b83850daa0bc417381bb11fe2d3482641a38656080c07888150346080c0788815004a03b436d86d90dae1b5417382df0c8227d4112827716f230344a2817d0b92166c8078d548347080c01586b90dae0bc417381bb011e068c47e8fde8657080c01580f1102a1b6c36b85b918de3032078c0f113ea080c01280ed0ab60cac35c86d90dae0bc41738d430376023c3138b4d0c1a1a543358dc9034618443ae820f0d49183636b860d169d0cae36a82f105ce016401580570b520caa078c20301e20b9c16f82770e961b2e34a86d7128a1e4a078c2e705be09dc101802501da1b6436b86d501e218fc3658611041e1bf46af826f0e22404237ec6b900b200ac02b85a9004a03b436a82f105ce156c195c38903762d7a078c2e705be09dc01286d90dae03c4365860f0c22106c10782030e8a1bf4137871106551bf62a185351abe352c3ac86fd0e6235523a2c203004a03b436d86d905ee0cac2a6826f21c2357c3ac86b91aaa434c5c485988e630c9c23d47118daa0bec17b89470d7226ea195c20306561fcc6af877503f51b2e17382df04ee080c36a8dc921aa1ae44a3832a81e3111410180ed0db21b5432082250d9643546ae90311b5203c46cd870f85f2403a365c6d9004a405a313c385071a1cc2101c2f105da0b9c16f8d450c4e367c17c8dc70406372c3f98757035e1d12101c6271b3e0be4387854d21c2080c37e8b51136e361a101c2e705e206ec64c8d470c4e367c17c870f1b76153481f87f30eea1d5c01286d90dae150c29a86cb1ac6080c2f0847b107a18444dc8b57041e15d40bc46cb9b5a1b6436a85430a6a1c443f386cb08f6373c5ab861f16b126de01286d90dae177c651860e8e2336b43f3883c8e1f1b6436d80ed004a166c0c786271b3e0be43f987571a8e32640bb4627804a03b436d86d90dae0bc417682e705be189c6dd859b0b320c9c0c783471b0e0bdc3f9854d0eae4384182841b0e1e372c309820f02f23512387c3271b0e108c68246279b8e189c2ac85c9136e1c444dc8dcb0c9a1c3a4dcc0250db61b6436b82f105ce18446a38c990376083c47c8ff48e2326dc6e386270b9201642ac80250db61b6436b8d630e22373c326861d0c3e372c308820f16560bec4b6892f193636b24dbcdc70b921b6c36c897b136d1c466b186270ab203b436c86d501e219046d6822505f61f9c3f98dcb0eea327c0fc46279372358c31380f11b5a0bec3f387f31b961dd43888d630e9607ea4fbc3c30731189e4dc8d631b8e172402c8dcf13ee189c30e861f13f636b417d87f30a9a1dd481f86ca93f7009453746cb8db21b5c1fb86cb03f1189e4fb89b91b8e172401280ed0db61b6417882df12f61b842ad87e10bbe15ec6d6834718fe189c1e18225039606324fbcdcf05ce0b7c4dc82771b8e172436d86d91b9619343a58c0a9373371c2e4802501da156c2f085e70bda372c6e78dad0c9a0bec4dbcfe50dc21e2c3f0857b068e31fc57083c3213e071c66b49ad85ee3ff2425c399068a12c464846ed8db61b6437648498a120adc85b4845842a2caa41fc44515c920be5388ab902422fb2416ca071526049454748298b4e28d240dc0630dee1cf202bd0d300ad1cc636d86d70e622d145ae85a716b51cc60d586db0dae3f8439847598b921d623f3c02501da1b6436b85db0fcd204e13981a890170094424902b19251f6e01286db01da1b642cc8347065d1f060d78adc8f4719342e4897a8f2b301c0908a7a8f0309bc4e34745a18e3412376c6ed18611cc636d86d70f011cae11a80fc8e53002c4dc46ed8db21b5c61a85a9169119d684c87b28c1b1b6c36b802b0b6e2d8a293c80b1395111e076884683b3031c06290d6834340340fc417f8aee05da047c6751b850096012808f088e18340ec408f888e05fc0ec855105f6023c2e485271fca1f8c3c5906f0b5e0e6c6498041072e0e541db84b10b860684339452782fe076404785c900b21ae422385270ceb06bc6a145278b9201643348728811f05fc22381d90aa603b436c86d50a4e157c2ae808f0b521a542d680591afe1ae46e4863f088a1caa047c17f00561ae429e85270aba150c012855f08720bec22381d90db61b5c33a8dc91b06107462686dd0b56023a33ac17f05f6154c07686d50db218fc22287a30a4e) (ReplayFast.packedGroup 6 0x2a56273813e8ef30db41a041c18286396a0dec1bd05c60702242c24f0936044c3bc80ae8903121429884809527127c23d4a7d80f20ad40a84a7187ae13543d94a6f849e194a52cc51d02bd294e06385ed14b20834226c44d057a05742368a5294b317b406382c30dfa0574529c51108312946252849d068528e616285150c7a1b2204dc09b06891b7e15086de946b010c1e18394944317645f990a693ff15b483f49fb8942197a11dc23b031927d622883f693771c8c3c749b987d630f24dbc3e50ba50c6e18d880e90970b2c28e815c908f1394359483d858a1b1a40ec1e5011a02f23a5c2c90e95205634586910bba1ad2405c5190fdb0b1436247eb86820d14075c50b01d51f9e2e485b28fb7145c61c47a598aa1a823cbc4f1027d1e36050801c8f1313a402b47598c82192425086648e0714643634299853201aa00fc01f06061c0c3c7474b8a321b223a2c56f03191cc6084801e806712b4019472b8b2e067a394c50d0a26106238cc4c717311c4e0ce81888d0b1a1417840eb893e03aa388c29921691c3e1d6835f00ad1bf616180fb0a2e057a376c3f90e461efa36dc54f03111b660b5816f0e551b5636a830684ff15ac13f46d787360c1a36ad04507f11b2e22890568d4b17b420a466387ca189e0f390a68c2315bc1a0457d87de174a2a5c51702b1151e24e85438a26015a29ec4c7072d14d62f5820a807f00fc059800b0e5201b4151c2a3216914ae02185a5072d149e3198bd2899f128433144c3893a0ff423f44578a4214a4295866b055e308a227c0c508e6179420a444784c21e22193c0cb091e0442178c51505e1026e04d82f58a2e03ec161815a85e30b1431e86c485db0a9435942e783e6030216fc58f14710a3608d811f0a4610fc22180c508e61794270841884ff11e41a2427d895e1992110c9df15be0334510421f86e6167a101c4c70bd205d61cb8007082d053e27184e9082d04ee039806d03d602fa078c70d2116021457980e8804300845b440ed8042130a075c0210e31029601084ce811f00848554059804242ba02bc0210a95015601082f4805709f416b827e804b0884170821e80431b6436d80ed004a008402a85dd014a0bec07880571a8206bc36e802b0e9a04ec6da402b804200ac36b86d505ce0b7c02c82750d15016605282fb005600842d280eb01e2153481f80550bba015c2e480591aba372425883fb18a2188c807405781e2008402a85dd0056169414686db0db21b5c2a1853d05e20bb417381bb0436023c02b864d0b922d845dc8c61192616b42fb86ed18960ebc21c4057814a0bec01580f10dba1d3401280ed0db61b6402b8d2b1aaa06bc09dcaf50b35015e05282fb029e40f407880a505f61b743a686d90db603b4012859b031e015c2cc8347011e153481f86e11fda089409d844f1a61053e05282fb01e21b743a68d39029e015c112818f18cd023e176802b004201542ee82e704360bc40dd80a505f6169407580f10dba1d3401280ed0db61b646af808f1a8605d4109818f1646166c2e48db6829f029417d802b207a355209dc0a50042169407682f105be06340e580430786212a078c13b014a00ac6ac802100aa17746df82fb2042403407881fa827700ac1368d58814b00842d2828d029e363c29a8543005603ac23d80550bba36a46d2813b0dc220243f08dab014a368c32680ed0db61b6422b857d0af6314c0c78329108e427a0a7c0210b4a0a3402a85dd1b52369401580eb02761b8440487e11b5602946d1864d08ae15ec1a38c7f15c20f0c84f81c7199504ee01085a5051a00ac0758dab00aa17746d480a51b46193436d86d908ae25ea052c0210b4a0a3405282f702760c9c6b940a58db21b6c07680250b36063c01085a5051a369402a85dd1b5200ac6a887f30eae34d402bc1af02e901560159039004100ae01085a5004a03b483c402787360edc1ca4021840600841fa802680430084101802b00aa177c2f280a500ae1ae46e140a58d72372202bc02b004201542f282030bda111c137869505ce0b7c01080550bda09dc01585e504061b5c17881bb167a1ae404740558056080c01086db0dae0bc417382df1b4a313c2ed85e71b5209dc6a8869504de25143658c0d0a9a12c42dc85b708ae1e5c3898b791b46072c1e187db1b1d00ae0108203005601542ed85e51b521a546d240558056016410180210daa0bc417382df00aa36942d486951b52178413b8d5104de06ec59f40558056008410186d90daa0bb417382df0bbe17b413b80551ab236fc1378c11043617cc5d5405585ce0b7c01085ed04ee177c015805904061b5417880570b521a5486a8dc9167e053c0df8055014a002222bc5c91b49111e35c8d5e881f1e54563439d976a27cc0668a5083b3048c534414f8042080c17682e705be177c2f6840f018a3574690824104f2089c0a740f1842a33ea052d0610a8e14f403383b4804303c410180ed0db21b5429e853505ce0b7c0108c6f014a3564137839d088e0764062863f02b6102c85a877e888f080c36a853d0a6a369426487ec873b03c4101802118de02946ac826f004a03b42ad86d90daa1ae46e18641044a07f43b78fe903521b6c36b8ac90b720e3460686690fd5029610180c707390086078820301da1b542938611014a07140e387a5088e27d46688dc300861ae40c680090132))) (q (q (ReplayFast.packedGroup 6 0x32c38a8aa121322b9c32b428582d605b417282ef008a011c0e1882c8507092c0ed801305aa0a1405182ac84d319d4125817102d604844d281db00260a1c0b0854905de1b34157828505aa04bc05180b107ba09a2115c16b03ae04840b889a50cea103c0b0816d05ca14fc141822b059a090c1278247154e2b14550860d15860f74135877f0c5e186c3198abf0a021afc42b87e50dde1a7e30186b48c5f05ac0b6812104d61dfc0b889a507ba0a1c2a281610d3a2f4c3778ac70d1617bc6e686a1109a1af43f2426b8a6e0b7431786c8845709ac0eb812102e205ac4d2854905de08ac0ef826888531a84563422b83ae04840b5822b154219d40b889a502c20a0c143911304520b540518301156a161c561873f13921f1c42788cd05ca14fc34f86b50bde182c55e84d9085108ae0b081d702420a0c1439113045219d4065822b022910a606682d120a210a234fc1d70242103c0b5816d05ca0bbc3778ac70b9e16a40dd882c8b0f15241778595214d0c0600a83db022a0ab609780b0850705ac36986d115861834562422b82d6075c090854905de08ac36982698bae2b0a115c1d702d60484466867502e22694000878f0f7e005455a801101960a1c207854502c205b42a4853f1392444c16a87c704521cfc08882d1105e08ac55e8301061236141c0858f0b0e16942ad8b8d0bd210e2115c2d102e205ac2a4853f09b209a409a804515b20ed465d82fd00862b042138ced08a20fea0ebc67505d605c40b5816102da0b9429f82ef142e266c15681d714f61ad411586030c02292c53a8283048e033c24a8c6b050a28943068a7703be444c1148115002200543958a6c850b004c0ed8ab3022908ae29f82e502da075c53d86b502d6285c15686750a920bbc53c824f093608ac8538a770d3e1df41428b7b14651df60b681711336077c24d824f0da217bc29b816105ba272441b8a668d3f05b40eb8a7b0a7e0b9434cc6b30d6a177432ac5a50d2108ae0b68a790da214fc17286b50bde05ac50b82ad02e2266c0b0854905de15c432b85d7106e29dc0ef89c9050a06ec51941d782d605b450b82ad02e2266c33a8549051208ac53c824f09361df434c857103ae1a4c345849b049e1b3c29b816105ba272441b86548d331a4c127849b0efa1a2c367816d02e2266c29b81610a920bbc16e90a714ee077c4e482d5106e028c87b86990cab276432a4699909e1a4c345840f0d321a7c3268dc11553178c2d2868e8d3305b41778549214e29dc427883702e2266c1ee849b049e1b3c457816b142e103c0b086990d4214b42f885f30296051c3f9806302221c8c8114699893614dc16e869914cf29bc4ecc61b0d911df60b6816b081e14dc2a482ef05ba37143be86c50efe299c2b890a713b1299e0b5816d142e142436781711336058452b8a7703be0f744e48787106e1a6432b4a578a920bbc2eb477d8d9e05b40b8899b02c2152430d877d0ae2195441b89c903af075c0ef8a3317f229da3bec40f1b8a05b42a482ef14ad19c62f380c7041a18f4338422b8d2605b433a840f0a920bbc115868b1b8a1df452bd0a71b7227662e48a768efb103c6e2816d02e2266c0b5877d14ee169c2d4882f1466275c64a8015002629b42cb8a2493af05c42a4853f02de275c2cb837720c600d24ebc17105ca0bbc0b78aa9006d1df60b68171133605bc3068591144a00f40098c94845714dc16e86c905121b3c0b5816d142e0ab40b8899b0cea05842a482ef0c3618bc52b80db0486175c53b81df04da1df4882822a88bb1ecc3e6845c93ab05ac0b68aaf0246299a0ecc16b02da07624e9c16b02da05bc4e9812313ad103e333853705ba1b1c207474980c604bc08846ef8242137c563467582d605b40b789d902422752335c6d1049e126c33a86548c1b15241778593214d103e29f82e50cce1acc0b5816d0efe103c5c18a63180e0a4c5558509056e05c44e186cd0a920bbc2eb8c030b72077c1ee860d02de27e40b889c302d62aac0b082ef05ba072c03b866b177e05f45748013049602bc37b86ee8cd7036c121874902a1103e0b5816d0cde19ac2074b8382d605b433481d983b22ac25bdc2e505de06ea5bcc3af001e00a41cb808f06412dd600385a5098e14f420884e916d3294402b4aff859215b43644adb89c62b6a0e0c1c11d5d2bf657f8afc8547139c1514b638186146c0ad82d705b20b0c15e8223040d2d8617d82f71bed2d7e0d6817696bb0bec17b8f8c84b7096c254811e96b7071c2e14b59891613fc29641eb83d603025abc435086e015a55cc1af15712d461a183e306892d3e82381a6969b046425184a9082104f609e81a896930e5c1f08398968b003418f47178e2e128c07982d902352cfe3f0874e967b408438f900d01ae04940fd4b3b86c60d0a59cc3af07252cd62d28bd68a8f0f842f4814f0bd22e642a38416966706b4811817b16631c7c3a94b2d85ee414a588c2a509d613bc82f8324961f15945a54af59fca1e2c84f4af385f640ea2cec56706c2157c2ce4aef800a01b2576c1b502ed2b860b6816f13c603345164adf85de0b740e54ad382e205b417282ef19592b2e0b8816b012d2b260b8816b15830f0c04b4ab9957607ea514c16b02de03145144ab38452444a54dc5450a6e15b42b7848295330aac16a4a9784aa062a40ec3e71039096612c82510315) (ReplayFast.packedGroup 6 0x1de2207c2cb14b109f62b7834284c7098c13e43a58942149a173c3f305cd0d6606386a485db13bc17643018bda400a167c5ed17a10b36279871a855b0f9c05e428b854a0a2627586b2850f15bc2ad4269846a0a1c12c8268850f08d40618269041a0a5411142858a7615041f1828386420c7c135c561087909a6061820884cf1084579424b8ada08fc0c6422d8936093c116424387ae01241d287848457408c38e86dc83ef048452541db80820e5a0ecc56d0ab5075e2f2846f0831058624d8b84829b1ae431441478aba19642cc41318aba19642cd41118d721a544c240b1849e126c85e40a382d605b405180b1024e049452b8a1902de273429b82dd0262155408881470d9218e4521863b0206285450580df1a36172468b4147826215540b680a30162049c0b5812514ae286420782e50a7e20546e285c90ad236e2088c1310aae1554088816d014602c4093817102d604944c68a5714320f740ef86d302de2734207854505d60b9429f86b5028e2874347877f09a20a246e282af0b9205346dc849b0aca198450d4131822205b405180b1024e05c40b58125131a295c50c83dd03be1b4c0b789cd081e151417582e50a7e04c435a8a1d09a20a240a3877f0d160abc6e285a70b6e17245078a111b7205342478499093628545068a1b0cc2162c31583850ab505360b5816f02da27342a281610f061e1c4288243049e1afc5058a1b0c362f4a0a3c53f05ca1ad429b82dd0d922aa43634131822205b405180b1024e05c40b58125131a295c50c83dd03be1b4c0b789cd081e05842f78131143a134414486a1109a1f9424a848f0936284c50a8a1b0c0a0a0c504877f048e115a098c11102da028c058812702e205ac092898d14ae28641ee81df0da605bc4e6816105ca14fc35985dd0262180c30586091436284c2ad824f0936133433c87e50efe0abc13382d4826314fc17286b3022205b405180b1024e05ac0928a57143204c40b6816b141214fc17286b30bba05c44c683dd02de273429b816105ba1b2433c861b0ab617442ff8a13143613340678cf90b9219aa088c0a30162049c0b6816b024a05bc4e6853705ca14fc16e84f709f628543bf86c90d8e18f431a8639141616942ad868f0d6a181c3048a131412081c06781f719c102c60b580b111823ff2058c2e50a7e044434c80b08263169440a40b182e205b40518123132a295c53283dd03be05ac088877f0d9a02c427e89d3081e05840ec868b09a237142d485a70b9228bc52e8db902622754127849b0f0e1f9434d88350cad04c60b8816d132a275c64a80150026296c2cb8a22822305b405181230a920bbc08885d714c90446051812302da053451d80b102e2265427e89d30a6e0b9429f82dd0d921b1c098861b13aa126c0a384d114d21ad433c85ef022229bc31c863b1056298452a874301c229f20a6c0b10146048c29b816d05ba1b24363861b026227540a384d114d219e457f8110828f028c4e9849b049e05c40b68123132a0f740ef86d3016213f40b082e50a7e0bbc3c387e5106a194c2f786b503764302098c53705ba1b240b8816d024626541ee81df0da613f44e982eb02d60584172853f05de05bc135828314aa040c53080db0486346c24785c9184e196435a8d1f17ea0762088c16d05ca14fc26884cd14d2297c2e886b4816305c40b680a3024626544e9816b059e0adc0a48145056a0acc3bf8a3b14aa295c1358a6513aa0f74242801302fa288a051c1d70a920bbc0ed816f03ae27e40588c050936093c115816d14c605c44e1816b1556058417282ef03be0f7408880a3051e06ec59b411182de27e40b889c302d62aac0a48145056a0acc2428b73177e004c0be8ae88147051c1ee81df0f0e0b540988133014643dc03181430221051e0ef814d0296051c16a80a321ee1d22058c22b03ae05bc4fc816d14c605c44e1816b1556103c2a282eb02c20b9429f82870162092c121824715d22efc5d3860d04d6300c3bf83dd0a1209a435a8661088e1e5430d8be509be1264424426982de27e40b68a6302d62aac0b085ef0c0a180c5fd879509b212543d2422b83ae152417786d303b7175c60140b183ae0a2c14381db02de27e40b68a6302e2270c0b58aab081e1514175816105ca14fc17782d52142028c87b826921d62f941428ae900260d645fd822b0d6a19943ca859109be173c60183dd0b5202c459b82a9808a070a142c1d705160a1c0ed81711386103c306828507ba300a145c16b155605b415b82b30efe09ac5df428782da075c531816b15560b9429f828b05262e9c34f8794850b05bc4fc816d14c605c44e1816b155615140b082d5214243dc875826917ca111c1158bfb09b212540668787028e0442134d0f701461264180422b8bde18043ca84df0d41076e0b889c303b6077c574860d1805075e207817102d605840b6867503ae048414389a50456147c2948521092a123c24c849b157a2afc55a8ac504d20a0c3bf8285055227240ed81df1512161c56142a98a8a05ac125824715122a843028446850b1514175816b10b2213c35f861b0cc217bc3008428850714dc16e862d0d9109a60b5816d05520abc553826b0efd08ae0b581d7024205c44d282870cea0bac0b0816d05ca08ac544801303b6092c134877f14ae2b0c36983dd05060aa4553826b158a15d414290410162)) (q (ReplayFast.packedGroup 6 0x29567ba80c31e45292e79880c31df9290e7ac85611e7928ee75b80c31d9928ce7bb80c31e4928be0d68ff4944b3e3c2b08fca9447146c0ad4a1d8e9a274a50dca1b1c72158472b4a1b8aba157c71e4a1994323e442af8fc4943315742b08f8c942f3be42b08f0082ff06d40bf4a15842e3df2506c1ad218d282e10b8b32941306d486349fd8e3a1daa156c1ef05591e4e25b82710f2527e60f690a68efb08543be49f581863c324ecc3b913af071c0a1813c93ab071c37249d3842205e24e6c4b113fa17ea4ddc2f90dd526967ce855d1f2d266e1368f6a905709b41088ab88f6f0fac2e9479184222d0a3b4c18d04a60622371c6e31db6157c77946e38aba158476b467584da069a335c18b183e0622305c10701a9180e0c4818d04a6067a1fbc2f90ed10d3e41585b2869b089c871403f842e108401f434b835e2b3a183c001167a1efc1fc4305800a32ba117c1911ff100fe06a8b3118e9007e00f89a4804f0e6c182401f8186031c0038551004e1fdc1488ee11e3200fc0148399072a3e041a6839b1c0204241178fad0aba3ea41a78191003d08be10b842301aa26ec183403f804e031c3fb829101860014003854f078a00fc2ae85611f523e047d582f7035e0d2c70080b315ba08bc119815b012a05f44cd8034807f0a443fb80c7077e009c77080c31e32154c2a88fad16c6085c3018f810abe0ebc7d485d31f56076c1fb85c9035e00fc8638e010eaa1d44084834b0e423fa446780d30242069a301c0c71f5a0bdc30181af1f55180e06385638a9a3b821a6c00706990fde0ed83c5077e031c002800707ed15367fb90c688a304244f043f789920fdc29c869901660dfc18f43f7818e001400383830992139c036434d81660cb4288809686973fdc580432d800e0cb20bfc17f0b650d2611b8644865f027c0374305868e0c7a039c005000e085c0394027818e009c7a480c7000e15441a58f55060a158479e8349065e0e541cd8602865f0be41db8768860b031c1a58f550aa615441828f3d00520edc5b1832f1ead0d2e063855d0abe0c1479e432f85f2001c3708af51fda07141978095069a02cc6f6430585fa158c83980c71eb2108c17c80070aa20c141ca839b20a50c1606390731eb2108c00283b7060a0d1c1a58ded0166067401c40278a9a009c1fb403f870612fc01f43f78ac23cec75f841f07ed0cc60a08096865b02cc80282c7012d009e2a685610aba0bec0618551004e3cfc3718ef908a2001c1988333069a0edc6f48399200a02cc04b8511058f0b1c0ad402781861544013841f1d5e3b0c228834906620cb43c8839b172d009e0618007004e182c3358efe8a9b154433a8f4f1d7e15344e689d31e75153675f8421000e157c2a68f3a8c17001c2a8860a8ceb030c2a887b7139a19d477c8f011d5e274e1d789d303b519d62a8856308a200a41d783b70cea076a4e6c2fd0ac51ede06180070aa2157c57e89cd1df23d0c75e845113ea1edc7f68333076e0e644e9c4b104cd27362af8afd000e009c2af8afd0186001c780854d1d5d0cc62288330934b031c4d28ffc87ef001c1fb49c383c6072a4d2c2f905f63a5a4cdc117023612b401c406b80d601bc27890b4932b0154854854508f92166020863500ae0ef41ca485184f60832427c399072a142c27184c8909b0f0431a4849853a06ea41bc16d02e201aa417c6950ce520b60bd85b510571f8c3a84827818e00921fdc26d20150cb602081db072a12c41db83fb20aa0cb23e3c26d035e2b741128a008f4b09b455c47958572015231ac3ab0c691e3e15c878e8f0f154c2a7878683ef1e540fb8a09024a2a820fbc12703ed1e565228ba702462a723c7c2bb0e891e1634187848f0f118452884148f0b0a6c358477d84da07ea2a1c3991692150a221c52f0a62110a3bcc53b0a82110a0cdc19b03151d2628881588e872e940908a488e5704644f6471b83ca02fa36bc6d71cce0844742471588c21c3e1b4827c834305e40d087528ddf0b2436346d989ca1ab235ec0c70d791b563ab87750da91b5e10982171cb919ae1db866a8dab05e40c78c2103f11af611b82088c7719441b68429033a0ef40c4818b187a0e942d1454d85ee1534870863a84c30984332463b8aa218ec13346a5818e0822350c46106851a7e1b48467068518ee258863a8d33138427483968ceb12c482b466b86920c1662483048a8f131c27d85470731195e27080568ca71114302465186da0d0a220c479068510fe2208539087d17e62fc8445044a192c322463b8dae0e5a314c0410aa6154431483968c6b0ec402b462f8992028a013c451004d18ae07583988c530ec459a460d986e10e21fbc55107ed009e2a880268c170e541cc839b09621b521fbcaf3165a12c41cd839680e7035c863812d035601ca013c3f70f6e1ed47f69009060e009c199424382d2090a0b0c16702c1181617d88268c070bdc828422d82ce08b2058c16701610a36254828c8327059c0c945ff82ce19aa2e7c04116f116461e68b588b0f05a4538453d86ba1c3a077c6d101dd0a161f08284864f15845884247848e0c9a10fc55f043d14a62b08b9e85e70be417941478aca051a098c5650261149e2f686508a43010c560451f80822ce2261c50b098513ee2d2853c89bf030c36c449583620692101c5a5040512160218ac888af15bc1a244298ace) (q (ReplayFast.packedGroup 6 0x11ea110c9f102d605bc07f84450442135a20ecce7042234b2110c1f505ca0b7413a421d93e2151429f843d044233b467e81f505ca0bac10e817102de33741098a37083a339c37c8c710b3e00144c98cf5032205e44e8cc550ea9264e1b090868b3f05bc0b886f918e233f4109816b01fa03fc2b78225074a06840c7819119ea0d842cf44d7814612c426b422193e2088410a82111a7d08860fa82e505d6087429f8545087a05c40b682ef02de28dc20f84211afa366437c8c8f147e27444c98013002a08845238361033d28fe0b8816d025e0e9c65a4a3782d605b45248a9f024604845bf49f183ea151417582e50a7e362c4d6862f19e235bc4d78da7087a087410a89f0942305c40b680a1025e264a4f8c1f502da0b9416e816f04ea09b44f58ba5019a29124d7c56f107526a6317883b8b4a20ea317c5370c5d265e52780cd13e120a64148a36932305c40b58997135e264402689a100fe26a24c8c17102d605b44c8807f131926be0b5816d009601ec0248a06932f265c0248a10932f05c40b689af009a265a4c4c019002e2622508c16b02da28fc03c8a1098df15142a4828718dd2bbe0b8816d000e2bba637c56906fd20ce419873898db09ec0514c6b896209940514c6984ea028a02ec25f00b9167e2af859e98cf144c23f4c338bda031c15e8c3298cb12a40814c618d5e1ad425e84eb18a131760c581e30319316e357884708621aca62cc4a309521052629c1ef018130a624e84eb00ad308e080815a83ff07fc6144ba188762e8421e484186b2104c20885e510811e5e0f281ca80bf017c3cb429f87e6308a09fc29f027d10c62188c2097970954629479584a21e5233ac26d179619d262ac2fb0dd51bb621086ed20452cc659881a4841717841054c53894643ba5b4cb69078d31462f680c7082d302e34c8c0a989f0f9461e4c4d8bce08dc2b68648989720244e54c499cf2050c7804c37a14a132261ac0c302b530ce161820c9447025451180988d4b17b43524c318bce0832613c4f3027d308e0f980bc9843177c20b4c1f8582079c02a4c1d8956197a608c5df08661052606c5570aaa0e5c20b841909d2302e24e85429813138424e850b00ad300e6018322980b03ac1d680a50731300e19280eb082d1e261918321093a1e225fec3af06412fee35b85c0828f15940a3479385f61e4a5d1c3e317452b9e573871895830104560462b808618aa32ec5670cb9151e2d28546839315b40e44be98aba2fa2555c56715551af62f286bc8df3003437c45298bbe14a234fc5670d3d19462b38650944307c45104bf787de2fe231dc5690c752fd62b485a5171906762b4819d03151fae02187ea94f3010c53c4bf388a63efa5f8c56520fd072611e81c903192fbe28a86ee97db167c5f5c1f10bad2fa62ed86590c1d07662ed81d897cf07bc05f4be58a2a1b023adc2db0eb52f8e35c876694ef29dc7684a1d84222872570cae1163928761368a1c97bf0b2c3644bd78a9605641e0834481e3050c0784bd18212039a395c0d9002204243954bbf828604aa5dcc25f20ed19ae0ce866a956715ac559462f85ba14fc17282790c5d09fe2b5827e976b1a4c344434f869e05da267c257099d2ec611f823701912eae0098dd09753084c5954ba787860d12393c1430e4e40824dec1af137919761b4865d0b312ad655a863e828f19640a3859f03e22e52393c72701d106168108185029904ee276813a974714ec29983e9173f13241c94b998b2e2a0a5cbc5a520fd18ae24283c30c5628d25c9c6590c7d2e2624281ca970b169483c4b83881a156a559c6450c7e2acc1a24b79857e1b2259fc6170c1e097612e84ce9587050c18d4ab98b4a2b0a220c7f30de22ae213fc44104962cfc13f851b18712dd6267861496e716942f4855a96c711e423780c896b33ad40628ee0968708547a74b3f84fe1104049824a94e33abc0618eba94ab29c40638a54967b0b243814b39838a1d12220c23f08f211040c580330205065e0a1826d032d2cde1db8197838e04f201cc0050baa15f40f9819700712cc683585b2965b050c136813c962306bc0d24ae395c615fa06ac10901a92bfe0d78ad495e72b247414a1d83f619ac3b5818f14392ba659f857e95cf153c1a28b510aa60f045ba4ad995923a9a566c225159d282e7728a0b1c8d090e26e8242959315442a780070fd52a862a8854f000e33f45508e66958f050c562c1c706352b0e56084c5097e216218dc31b213d2b061cc884d072d20e6326845310711fae51a83c3090a1faa53cc48514f12afe2298604957b3f7c2a78ab984da19d456681a8954f15442a78007154d2ad63228ab3858a1c0a557c3830c2203ac22b4aab86d22aa62328342954f1a645b44aa1946a0f0c3f5c7eb073129e651a83c30c2218ac22b49f594f2031c4fa4a899d92030c7594a7d9d92031c76a4a7b9da2031c7774a4b949603140638ef694f33c0c0628f6294db3c240628a32947728ec0638a6c94ef030c75c4a7588420fe2538cf07018a3dd2537c2bd02b507b60f685d494db28ec0628eb094cf3cf40628ef894cb1e9c3ee4a639d66031476a4a619db2157c77849a5934a15842af8fd48ee306bc13686750ee240523e2c6190f890fee17c83fa85330a640354a5f9d5e03147604a5d9dde031475c4a5b84aa045a52ccf410ac23d7a52bc21503f5) (ReplayFast.packedGroup 6 0xbcc0a18cc300861214199852b09f6359c1db84b10d9635ba179c9ad02e205b403882f3194d0fee0c78b5e85e70bcc0b8816b02da0fec507804713450fee0b8816b02da0134025898c845709ec115433380862b2a15bc0fd02d605bc4d38881090a050c661420b856e03f40b8816d05ca0b740b789ad0416329c0388041035626440d38c7d0eca339c08486eb04f6222a179c17102d605b45488a0700922682105c9ad056e082c07e816b05ca0b741798cc3066609ec0a188c0866726b415b8fe51fd2069c0d88d7885e703f42428d67008614dc0b8816b05ba025c04a83b7038a1b1c0d4875f1fda0bcc1998d81088a31321fbc1ad0dce2d7a15bc9ad04e6361213cc1430d722352115c0a30a6e14fc264420b841608ac0b8816d135a329c03881ab083a19d2115c17102da35246b08ca500e206ac419420b85ca0b7413b80a30962082c6a48d6105ee09cc4f8420b84da028c258822b1b0a082c0d587390eca339c39b9042845709b405184b105ee011417282ef037e08ac3998cf884570e7c0d88b2e841703f40b5816f1af206c45008a8f01b627920dcc1cb0372135c6608cc5199e06c41fd41b981fa329464b8cab04da276207ec0010d620e6c0dc8aef193a1d1c0dc80050d620e6c00080fd1a3e14dc172853f05ba2f144c5800101fa347c13c856103720014358839b0642001c1fb41b9930e000448f8c9d05ca0bbc6838997041606e40d6898e84170004358839b0e8603f468f82b7123e1f1c66c841b1052344c17d8c9d0a5612c4399822b04ca083c105498f82e205b44c7816b140e00045148cbe932f247c15b88290a6e0b9429f82dd1317132463649878002247c4cc8cd88f8f000407e8d1f0ac23274358839b02e20b94177816f064a0c740018cd907ee1f1c024804d0372261c06689b087ef0d1c358839b000216945c28395076e0cdc1fb8d0e9053000407e8d1f193a1ac41cd84330406336409787c78002341c64e86b102da0b942a4853f05de06e42eb81ad1a361acc4144743856e09e6000891f193a1ac41cd80fd1a3e0bac17282dd1a161f1c219820319b209e46838219025e08443a147c79316000407e8d1f056e344c17d90210f7626a44cb841b07f212c43e349978aaa000407e8d1f0ac21ac41cd8325063a0034637498b800203f468f85e10bbe177431747478e8e3432358c0010d62346c48f8c9d03620b9417781bf0b4a0b744c5838918d9262e4778ffc8d6300043588cbf038e000448f8c9d1a36262c3b28494931700044dd8d0f0dd6000407e8d1f05f60bdc6898d0d0bbe1efe2b082868d6300040b8816b008602540e286b1123e1efc64e491f800205c40b689ad074e34323dfc6eb0eca125468d422b800208ac66c40fd8bde0bac07e82e504450ade00082b68e8f0e7c68d439d84f60b3a07ec00101fa0ade4d68d0c81fb000415b80fd19390ade0008a3119b20e7465f86b1056e106c1154743800205b405182cf148a131c68582711a491ac600082f9090a343a1cec00119b227741ce4685941a06b4373439d856e106c0008cd902e205b40b7839d18ee1be468782f9045626f21cec00119b205c40b683a71422327215bc00119b226fc68982b70d0a17bc0b682cf0d4a0d6462883a50d620e742fa80d10bee2a021cec16d02de0e742f889968d630b9429f86830d611a1615b800119b205bc68582150e861a143df80cd0e8e27aa3dfc16d148a1d1e000826d1a151d0e0b6816f113e03344434685800228aa15bc0011462247c15b8d0b0f7e05ac54f816d0e850ade0008cd9146205bc4f6816b153e247c509898b137e344c2f782cf0d4a0d646288685074a2edc5d98509056e093c24d81510e8e08a408980130dba1d3463a8d06946300044ee8cd8945709948098d0a9427000466c817102da0e9c64e812f000205bc0b88cd91316028463b86f91a1e26fc689816b02da284c524807b042a2a2c685844506b126fe0008cd90bde15140b6853f07ea108421e89bf13ba29224dfc00102da05c41d38999825e32724c5c17102da05bc4df89990196262a4eec2171a0d26f61d38c9c8f7f0994808447d8bc600042a285370a7e11f41fe86390f7d269e0b8816d05f20bdc1d38d66932305c40b6800b00d9137e676812f1955000626f80008f3f2b5c4d3801513b900063e384df0001135e0b8816b02da26443cf84d7160e011c51e44d780f201f455b4001800205c40b689bd074e135a4dec00109ae000465289bd1a9e0bec0b8816f146e0a446a684850df2330463d80a11fca1c14027812f19c128a656f8079145526f600089bd145232924e7ca2d139e033c5184a378362355a514c001145235342638d6104e60be425889f199c21cce82187331fc926f607e800109af26b46a440fd82e205b41d3400189ae000451480c502d605bc07e82251b2a26f46974993842633f23e3c2e505ba31a23dfc4331669135e00080c502d605bc07e8225043b087426b459f862e105a26bc1f903fa099405184c709ae08441388d0289af0bac17282ef05ba09c46a24221972e18ba10ec9bb0ee500061488001135a08740fa862f0ade20ec6bc87c71a5906062ee85a5050d00060fa822113e226b4002821d05f615140b8816b0a9205bc6b385611352135c0818225030215a401a837f00020c8c81087bf083640341fc8c6b03f9135e2a285370ada)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12ac592849f163e0a9c51689990a620a6c58a828105c60b5c03b8063009202a458c812502422c84546815b01b203bc27f83831635018e25689e300262b444cc81350e7a1bdc0318b23017f16542ec402f854e0a941508a2d02ca0a6c58a828105c60b5c01789e3137a14c424384ab093e26645928b1f0da2093c4df8011018202fc02281350e761cfc3a0822908922a34044808b16062c6c15586cb09fe0b54591852d039e0f2c5688b190b2a30024dfc24f0da21ddc0908045131e2a34060808902b600c458180d915a20aac0e7822c937b0a8415289a7054e0a6c02b8b15136328b44d4c121024a2a342888b20805f0b84256802e934f0a9c15282a1145a0a6c58a89a389ca26860928b20933f1b1c594402f805e047a4ccc4a5095a03424cbc67b0d8d2656152829b05422c5415381211459264e2db89918bae2c8a330c6010cc1263e0908125151a2c84288815c931b048458a40d181a2278c0668b1c81a3034406589e69317154484944558b0e1e7422a49878a3a056a48fc4e907d2015a07ec3ed01f9216631685150d9102be1ee80ae90a321347a681b11c5521360d781ad1c8d20de06e8aac80ab0a5415d80548ff317242bf85b30fc61fe2419d04b090a147a414c19115d22c023e3c4d7169211c41e183c108261a6420e434d869a305a3dfc4ab07c6015a3cac36500ad1e2620a850b082d1d1e0d68fdc8e873b140d88e1c88472bf479e8f5908463b02399c4bf072d04a63b2873702511be637c821114291be676882131de907ce0f985d68dcf09cc1368e328d97074c54c40af83be02ba358c56f08ae2d4428680568caf001c1a285570829019e25480668c6b144428b85268c5f13cc15390b48bcf179c6f38def042a37622f3c5e71be6085c6ed45e7842608446f145cf8bca031c11b820c8b3f0f841b783208003177c21980008043157c19083b30041152624e847a8a8f16943f54001800210522a2c4bf00ad00060008c028a8700043c4453f800230a229ec001183d14de0008c0a89bf00042a144d780023032242c001181111f6000879488a30004602441d80022da21cec001155d0d260008aa6866f000455c433380022b9a187c00115810bce000854685df000431a42eb80022132172c00110b10b760008b56845700042e740eb800203aa110c0010a790086000802081db000407640a580020292047c001011d087600090c480af000402b4055800201520b8c0010a9e0d142868b51082a1e1c32b416f875205bc001839482df0d741d48bdb064105b60008043067e30241cc416b847230c207ec06103d5028e07f806784aa047a01ac54f066e0c82000c06702da05c41d382911ffa00d42a280010a6e028c24180fd02d605b40b784df10fe226406e88ac8437003487841b98b4a1c642638007073103e62f484108147028c16e8035090a0004175824105de072c3a240a38a6e00042a28035014611fc0b7806702e21be417782dd0ade2db45c48602814705bc03381710df20b9417782dd037203e42aa827b014612141c681cb0d1a180a07cc5ed00ce0bac17280f90f7e088a07cc0f9037317b4033816f02e21be401a800105ca14fc17784c718a2149c2198a9b0b4a06e41438603061e1ad4308874b0d0d06e62b38b4a806b00d40dc821b018e14dc2a484c70b4a1c64628846f043a0e4429583c6843b019c18a847d1709086e3fb81b9006a179c03380fd05d605c40b582ef02de169410d8b0f1b42087437c8485190a33240a180a11a66067c0c8899e843b00d40dc85a513fe000417782eb05ba0b944ca80670bce169458785450a9e1584332834883730b9416e81b90455086e03382eb02e205b417282ef05ba0e9c60741b9806a031c2f382e505ba08dc42840f985ca0b741ce403580ce06e42af854505d6158433285530a9e186c29b82dd01f2199c31786c71fb218fc112846f006a0bcc10e8220806b00d403340f980ce03e401ac00d02de019c0b886f905d60b942b0821b02da00dc01a834706162dec187818f00e20ccc6948d571ab633846528217036a2b82199c0670abe158419984510eaa10744dd8d9088a3019c2b089d3132605e220ec74f0eaa1f844dd857f1b290cce1778549214e0bac0b682e505ba34ec69b8d3f214632842e48215025e293207cc2ef0a92019c2af90a705ca14fc2b086b505d6086c07e82dd02de067c07c82f3066634ec69b8c792146172410a810913dd0cce1778549214e03f40b78213066610746d78c8719ea04244f989ef110e16a47fa441d842605ac0b68191191617244908aa3149a048480e433381fa05ac0b789df0342036c54342f385d60bbc0cf8549214e03f40b78c7b1a52354c6ab8ce10322172422840f985de1524033855f214e0b9429f85610d6a1514175866501fa05b40b78d3f1b7a36cc64785c9032227845138afb15f2042c08680f8844336646978d4d1b2232041098191034106fe002859e8373019c2b682210bca156c0b8816d05ca0bbc16e827501460e9c1c4838d037e0ccc0dc82b788de115a154c005080a0c92033c9ad00cd082e02083b480cf14fc2a4820b076a3ff402080fd056e019c41b800b19ce042463e40678416019c569420b841626b417981ab0552329c020899109f6339c6968c7d1ade31543aa90c715ee35f45fa8d7485530bcc17282ef05510bce4d6820b01fa) (ReplayFast.packedGroup 6 0x11dc1e0833e85ab169416e8309098a0e5a169c1f913fa0352168c5e5082e105425d846300ad0ace12b86310b0a2a0a157c08d0e350aae2b7818a817307bc05c428d8f9a2152135c1b51059098e7a482131f59091623881718aa605c420c423584d610ea10ec34516a20872114c4c7082d077e20a84bb0149074e293853718a1073e11a8744836f0b2c4c34175852a0ae412241618b4a1cca0a8c2b30a0e054209ac541094209f41e3411b85ae0b8c0e54115a166078416b81ca821f287c1b18bda817b079405e40f386c21a345b6869f0a260ef4077c2dd00ae0eb418e40bf8ac2177c5e040b1885e02c41928bc1000615641cb40b1885e15442a98174815f0c7c18e80050aa6105a055c4110826154c5cd408787220e4c2a880030649018e0f880be805f0dcc843402d854a0a8415382e105ae28b40b2802f079215040588b1d09b2045403189ab07e60fc41f383ed16462c5c58d8b190da60bfc04380d10236047c0b08011005a1f7456886190aee0d6a043c2a5054200bc03189ab07e22c5c0588b1d07da2c6417f83f316461b4c1f382d705362c541538a2d022a136429983c90a76059405587b30f8604942138121131e2c841fa8a8d010e1324340839481570a94150802f00c626ac1f38b1b0a660b5c077406385ae0a9c15082a505362c54516898f05ae0a0417082a705420a9414d8b15005e02c405580630a6628b403b80af163603be28284f9021e2ca2057c3e107ca2c64591804910360b42038c3290775018e5168115163a13642a08071023e278c03186d318e62c8c00a83ef162d018e2a083c90fe2012458c83e9131e2c5c03b806305a501c65168b1d09b20f240b2801100e22c8c36987dd0dee03bc0574071813e2c7451683ef07d62c5c5a28b1900e20bfc0248e1e8157027c16b82e1162a28b408a8b1d09b215041e4816501a2046c08f801101e62c8c1f783e507d62c5c5a28b1b163201c417f8161009232a4055852c81e703441708541023e004408d80d905ae2c5408a8b1d09b20f240b286d3026a012458c83e907c22c5c58d81610f061f743e48619131a2a340798b1f06520d4c20f845a82c313fc2838b1f01e62a3209ac6d3163a13641e48165015614b4090898f151a03cc58f84ff077e2c6a08acb1d0922124c2448b17164a2c7c1f183ef10b22c6c09a8b22816300bc2a082a505420b840588b2307de0fac58b8115092e126459289e30c0219841468262822b0a9c15282a1145a00bc0588b2307d62c6426e83f3135601241f78b170a820f2414d8b1505c20b5c03180ab0f52045417e83a2822b0b5c15082a505362c541538a2d005e0f240588b2307e626ac1f58b1900921374170854107de2c5c03180ab07ca2c6c29d81650ef210ec3008b250da214b42c884f9163e0ff459040ab836e02ac077c077131d02c6152829b05422c541538a2d134200bc2a0853b054e0a941508a2d01622c9408a86a90cf62ca40b08b1909ba03bc58f83fd087905861f085b71635045615282a1005e04541f08b1b0a660b5c36381358b6e2ca208ac2a5054202c401785330a760a9c5168b1909ba04541fe84c8822b0a941508b25005e14cc16b8b1f133e03be24686d3005e0f2429d82a7054a0a84516816505362c5415782d50ae616dc58b83e3163502c6369802f0a76180435682e1005e1504330861b0c0219941e4853b054e0a941508a2d02ca0a6c58a86670cf61a0433e8bf116522c3c2c582af08722c5c1fa83fd163e122c28086bf10aa215c3e687e508b213741948b1907c22c6a017c2a1054a0a9c51682e3005e132c26c84d3163a2c840778b2901622c9425380570a1a264c58d40b1854a0a6c15080ef16520a9c516802f09a62c8426c8b1d090a1494265828105c60b5c4ca8a8d0a22015c25284a913c6264458b8b1f0c3a2c5415785730162077c0e989ab160602240e540ef854a0a841538a2d005e134c59082d70a1e265a017c2a5054200bc59480ef05ae1b1c15382a5054228b414d8b150cf62682087c997164100be15282a1039e2c8c077802f162e269c02b810f094e2c942b982aa821f03bc4d38057054a0a840178b17039e2c8c1ec8135054e28b414d8b1505020b8c16b810f164a15cc08a410f890e059425084af163e278c06885010f661fc4114804502422a340ad80d9021e004400a80c11355045615282a101de0a9c516829b162a04544d18056822b0a9415082ab05362c54157802f162e125c0e78b2307b203bc09a82a7145a059414082e305ae14e416a8b1f0946278c06881150a0a142458d8a8d05ea2c4c30f80b103be074c4d58b03011a263a08ac24f02ca1ecc0b087f10452077c02281151356004406042d58a0218743f28857106a1afc32786670bde1ab2155c2a5054200bc58b81cf16460f6407784eb0a7e015c58f84a90a0218742ff89e2839f0b8c2eb413585420a9417182d70da61b343688b2316522c9409a81cf0556160c32d86c50cee19e42ad42ab85c6429a0e7c589214d04d616b80570d561b1a077c2a1054a0a6c58a82a71361018e0088015023e278a017c2a7054a0a84516829b162a269c01789a900ad00be15082a5005e26ac4d382a7145a0a6c58a828105c60b5c24384ab095a266459289e3049e263c03b80630eee045402280490e5a2c6437b80af1646429c1b983b480c70a8415284ad13c6)) (q (ReplayFast.packedGroup 6 0x12c425b83971dbe03a4103868f0c122902076c9ad14fa2a2422982fb1d92154c2a88225040a061476f86e12042208c3dd87f481d309944d68a7d05f60a447698b391fd5039e0028007053101b62ae89ad052201b2035c1fb0aba26b4148834b0b1a01ac036cf850ee23e1a035c0e700d60cd4429406b935a0d2c0fd858d01ce0db42a9855105be03a41b480d902321574413806b1bfa3b6c108810903f2221c80d406b8a9e154c4d6834b03f6039c2a882df01d216345a3876b0e9a0db456a81ab00da0d1406c81f5000a001c155867705820abc12082e100d603b450687711c7503b653081b51c3d01b62a78345135a0d2c0fd858d01ce0db42a9858b0aa20b7c074836906ca157400280070c8a18fc162821d0a3219dc0e282af0e0603b4208841b103613b4275806d0d1e099408589c5168d042e76d8a1b04222cca074c2250555039e0fd834b0b1a15744d6854f06861114237858f0c76039c11387711f3d039e0fd834b0b1a26b42ae854f06861114237858f0c76084c200840b104e0fd45a3876d211619045308ddd19d2339407380e915aa0684085810d003205140ea81b321422ebc5d6908d099a109a320cb470eda422c2ae89ad17a21dba31dcdfd1f463b6c08482270422205a2c7c1fb0aba18ea2c6c9ad0aba3d0c75e821505223cec41380d90aa615442a7863b0e2a37a408c8109110e16341a28343076e0b7c33b81c50dca2b24737458d821211142378f45044e1c94586434b83f615744d6858d1e860d2c10a8ebc869726b42c681fb06960a4479d82271e8a2aac2ae863b1bd2163c0fa8f431d7a1084012843f0e5516362c782fb0696089c11281fb135a0a442a9854f0dc626947c28f9f04260aac3238aab0b1a28bc32087f11c760cdc37746e38696089436ac54f0f8105e60bc87511fd22c422c7c34b044e08940fd855d135a0a442a9854f1f023e4479e8f9304260aac323858d0b1e071432086110daa1adc1db88110b890d2e0fd855d135a1c7c1a58f8f15fe3e421a5c71f03f626b4148855d0dc61be457f834b1db51be60fa89a50df237ec76c842105a51b8e37189a51f0a3b6441f86508dc70bec0d78acf17521b8a3b7cdfd0ee237ea38fc1fb0aba26b479e871f1bd23d0c75e8423042a0b4a38fc9ad0aba3d0c1488f3b0ca211145728ebc83f726b40fd876f04da3d9206ad0210e3e03523b7c0c716ba26b40618f0f05223e0c4298ac9076e2754746474181e21b820fdc9ad0e823e3476b80c71eca247c1488f8303f62b243b789871d1926263b789879fd21ef23a0c9ad05223e0c5648e8d10a60edc3a08f0f05f627523a0c9ad018a3e340618f651dae247c3a081fa923f084479f4875838a1b9242ccf8d1d162b0c7c748579ed2031c7c8485593ea295c53148538a9e0d042a8854f000e0d141cc80eb072916665f685988f3f1e7c4c489b5002627a241cc4bb00ad03de16180f68123024460d46b18652122c1a944e189c229443584285850a2e023e3c0c50f8d20d617d883885ab010416a4135895604d2068c0d1139d01c627f807082db0f0c0b641478aba051a0d1c421034503ce2af80f285fb176c17e40bf886602fa114c5e90451167e2af859e83ff0ae40ff481f801e2ff232ec55d0cb917fe14d85fe848b0314122481b894a247a3c2c4e50f0905ae061816a8e2715a4389451d8a3a2f7a3f8c6450a2a19023f2c3f100622f9a3b9c8f1117201ec03f8863017a239a01dd0f1001200dc020803a8a230014003809d012e14443b98c2c8f670fc405d4511800e144461742ff85fe13545e1835084a7067c12987448d571aac0d681af1c3510e63d9843909091f5624f83f100ad115624884548f97119402b4439893a0ff421c83a906411ece1fe90ac832b1d6c7b881951e5d1ea63ad8f708ef31f543e54777835e38b23a1c743035a06bc711477387da0c823adc75b0422084c773475b96863afa3a0cc550ee51cfe1a283c100ad1cf628a8b788e773b0477681911bbd1cce271850b00ad1cb63ad90a68e47143425f83bd00ad0cf62b5846f06791af610981b51576405202ac6bd046e15b402a46f78b4a131c1c846cb921e21d41f680bc8d5738540d88e768d3f001400383970aa20c92341c46f078215ac3df83428d031ef40e38c4b0ebd19f636e85c920d119ee2f2841882531ce413981288347068c863467984be045a33bc56f03110b1e04b82c70131000600380030ac20002330c1c716fa2f6484f465b9e023bdc10a8eae8c9f13241c8463185f20bdc79d461f89de1aca2ffc683108d07ce1f981f28bf7408c2fd8723103d17662d283908043003c01045918752015a2c2cc1d0cbe10ac19142d58b4a00a45fe904b07c60b5202ac055060105be1de816e84b3214c57a405598ba063412c805485e7010c179458388d214fe21780568657108410b832a85470eb41d483c1044215ac554805680df01b4151806e8a5b15442ac86148a4b153c2ab86148a230f8c1f880968a0f0efc1ca45058686319c1a041bf8ac210cc2ef831d037e0c8a27cd04b075e010426ec55107290abe1f382ae89b31dbc0fd44d3868a2e0441944998a2230e2246c04313ed11f60018323063e153c1c38340866f010419b4295852a11f2224c783087b1f2422d443b8d82143c28a8412883f0bec37043cb8a26150a1adc04105e50bf62b28b9285af) (ReplayFast.packedGroup 6 0x1d54107873100362bdc5af8347013e06ac72c834301ce111410382251681035617d806b018600fc2af82170842055c06a8f2882af06440ab41f783ee2cea14cc3af063d07de222829880d701b401f855f0aa2001403581f705be06bc564816f10a60f041a48e811ba620a42e48191068e2f341a742df80d601b457942af855e0b7c5a985f716cd0b7e2fa85f316a90abe5938b250be22c720fbc06b00da2bcc2a7803f16762d8c2b08025088a01ac036855f035e2b247408e851cba1b5c74382990c9a39fc7fa84610cbe248a035c06d00d607dc01f855f01da3b3a133cb111716317a0fbca7b14ee0bec0a18853076e071c2fe406b855e01b401f85610aa2009410b81f705be3dfc0b7885307820d241db81c700d60bec1fa842104ce28bc0648b6b096238c413f874b0c5101ae03b854f1eee29b40628bd700d50b7e15781af218e0ade3a88fe916f90abe036803f0ac2157c7bd80ed1ef907de01f8561004a01b410b81f7096e108453a832b0dda1ed434a8e310e3a1d3403941f78cce00ac03b806d0a9e07dc7bb8a6d018a050c1398bd7153907de333802b00da00fc2b0855f0a9e1a540fb8a5501db214c1db80ec83ef01dc06c814317ae2a9416686d903ed0a662108217171e0a643da818f0e3a182c379429998ea2bac5c74073875e01ca12fc35f1551096617d806d007e15842af89ad04b2097c10b8a3b14f60844776425f85f63f1451282111e4d096617d803f0abe248445e814314aa172451942458dca3ae210ec25f152d084e0c687690c060b6c12042118b9208160a188ce83f7153c36e8b2b0fbe08940c6818b038a063c5718af483f300fc2b082910eb506862a98551139a0fe20c2c57d136e0d02074c5c91f5101ae03586e480db068407481a1035e01b401f856105223b9c550803f0ac2157c1488ef31dce061433041a1852206847728ac910a639941db81c71ffa0bec5968a5c81d306bc07441b3807e157c1488fa915923a8a083c03f0ac20a4456c8fac81d32b3436a406d835e2f3c36a406b828622f2034c7c908b100fe08380e9135a1fdc0d9806b007e01b44fa80c7143228940c28ac6807f00fc0fc81a100d107e60d987f7020e03a44d68a591486031450b8143158a0614035c7f7135a0a4403580691f0a20ac79d41b38fee041c07489ad03f201b44fa806b018e00fc0e38571036507e6034810701d207563be826d131106ce0c28858834709cc09e41a18a9e28720c2c3b710a5051621080d6821b3e3c0628f10820f2b244d682911e7626b41488077020e01b4035801f05f601a471a812f00ee007c4d682911c6a030c2a78007035a1fcc38486f115ba013c0d28233013e07145114107935a0a4403482110f4a3e12074c9ad05223a2473789ad0a9e2b243fb8e8b018e01b450e806880db26b4074806d13e903a607489ad0a9e0bec7b381af1fca1bac7f4875515e22c42076c1af0cc103a64d68f2c81af0bec2a786dd0c0a1f7c2228343068a0d1c1db82590afd01b64d68f2d052226b47b0885315920edc73d81c702860214386875f16223d9a035c9ad0522043201fc1fb0aba01a44d6803f00d608940368ef914ce3d0c06182fb108a3cb2036c03f0fee01b2040c421042e06bc86381a30eaa1d443908fe901ae04940d3406d83f615744d689f500da03a404080c50ee23e3a040c9ad13ea1dc4788406b807e07ec2ae8069135a154c2a8854f0316063c16f806b010227d44e9806d0ea64034074826d10a903a650c82451e25020601f85530aa207ec2a7818b05be01ac0c78069135a055c0c2406b83f615744d682911e76299c13e8afd0ca500fe0fd855d135a0a442a7806b007e3cec79680c71e7a108c17d8abf1e8a08dc4298ac9031a0edc43a8e6e807f07ec2ae8069135a153c04081c5031a06243898225031e00fc1fa8157176237f46128fa2807f153c04081c50312063c0fd8713031a01ac2ae8069135a215c0748c750eaa085c06c803f0286042c37540e98a9e02040e281fb0aba01ac0c680e900ee041c1e180ec810301ac03489ad0a9e02040c5818f030a055c0a280c70f823d9a0c2c54f0f8226920abc9d118e905163e08f8e807f37547488e7b0212031c01f8e8a810307ec03580810aba01a44d681451d2239ec06382371d163a4c2108abe828b07ec03580810aba03a456480ec820f07ec2ae806b01d2214c076c55d00d226b41488f871ec2007c10b80c7037a10fc7c0885108422c72040c06901b226b4148854f00ee050c07683b7028a1b8436e870d21161d34040809f02ae062c112874101c6041c08483051be9055e2ae89ad0522154c2a8854f031e0b7c63a83411f0d05162ae8069135a0a442a985510a9e0bec42b82170216062c16f8341021b3d840638f80821703a445e82c302ad03b60a1807700d203642ae89ad0a9e1b9404282fb0e16215c3a6821718ea063c0c581890582055c45e80e984020092034c9ad05223b4c0348edd01d23b2453e8a89018e0bec4298ac9076e397c5d888750e8903a64d680691dba0a4476980e91daa0adc1db827f1d6609b456489d71cbd03a64d682911da601a476e827f1d6601ac76c82fb0dc220242e489ad05223b4c4298ac9076e2d6c72f4069935a01a41488ed30a9e110413682fb14c6089c56489c7038e397a034c0ed135a3b2453e82fb1512154c2a8800700d2))) (q (q (ReplayFast.packedGroup 6 0x1c1c0288b05013e3aac04a813b835a04ea04ac7510fc616cc3a68043034a07143f385b91f9215a40c68099012a0b0c38188ff0db905167fb81ad034a071409dcb0102ee3f240c78569031104b6083811993763ec2085c2f70ade39543f981ad0eae1bc44d94107878618443468fcf068e0d8c7e488291c2503c63b2875d0e0e43843a680510606005c0bb40ed893a3192073c52f0d66131432a40e58036154c2a880e501c6077c20b40e58036154c39440e38d32129402b40d78c6a29ba06ac1af18ad034e178880b0689032609c84e70861020600783b3063d01ce15d811b04e901b6251873280c301845f0406b89fe0ca42458448809f071c3de80f10ebd00fe00d8005000e0ebc825881f007e02b450f803514a20d741e183c10276015a01fc01b045615541c684d28073006c003904b103e00a434c84a5004f0f1402b401f885a118c208401d84e61a0200dc03f0abe158400d8039004e00747ae8eff018a030c7aa8f330842085400f401d809e00e400d801d1496009c4d6806b018601b450b406b809e00e400d803f003a292c013856100da3cda00ec54f007e157c0278185004e006c2b08073003a01ac7ac401d803a172400d8039007e009c2b081f5004a153c2af804f030a26b4062865b142e24845e4407385f6013c013801d003600fc2b086e1101201cc10a85c91592214c73c83b716b501ce17d804f03f60072027c0270072007400d803f0ac20a447a78efb018a030c7a48f2f0f260bec21087ef0eb63d4c80987bb0fd209940d04027807200fc00d8a5f14e2158476382911d7e157c0138ec28073007400d803f0abe00e402780811d862b2442983b700e62b1c7364081809e00e406c801b007e153c03980c901a602046f3836316760d04289840b080202bc1f083ad00ad0206027803f0abe153c0c28039007e157c00d8f33003a172406c80110a9e00fc02780c901a6046408480390036154c44880d5010206dc50186e12116038c0728225088a188c3248f3881ab013c01c801b02862b2473640d386be1a82040c0d90022042408c89da80e71fdc063803f0abe006c7aa804f003a2b244298e73076e2b1a036c1450039013e148801b00723cbc06387f71e9100e6148804f007e006c01c8f490ac23d3c2af8f4b0fde20d43dd87e91ea23afc17d85530a9e085421088450bf22e3a01cc04f007e0a4400d8ebf03f21584413855f1e96036400e854f0b9200e46f5810900da08945958887043a045a036c18b18ba19e42ea89ee80730a4400d803f0abe013c7a5801d0b9207e42b088270aa6153c01c892116561b841128227101206340cd8f51038a2fec3ac404f8a9e0364564801b007e157c0c2804f10a60edc036806b17ae00742e48abd0382233a036c0d9003a006c01f85611cf23124562406b803a17240fa803f0ac20854012892103f5013e01f801b0abe3b0c01f801b0abe15847ae8ac903aa39d2013c2fb003a00fc00281fb0b921b7406b85f50bee1f7c20d857b004e19f200ec01b1d8a006c1488f4d003a2b2473b401f85f60c1a00ec01b135a296400e81d51e69007600d80c70fee3d5a00dc03f0ac20a4400d801f018e00747728fb91f560bec210804f18aa1b743aa871d00e5007600f80c70186007400d803f0ac20a440358f1d1f5a0bec36a8225046e2fcc393406b835e007c063801d00360a440358ee105f62dda035c217035e007c06380c3003a01dc00d803f0ac20a440408f190daa050c0858ff4803f006c0368291003d013e00d8291109a153200ec01b00da0a4400e801f9d96006c01f829100da3dbc0d785611ee2085c00f880d1ed9007e00d803f052201b47b781af0ac23dc486387511fd2009410b80070e723dcc7fa88e9037a0ebc27d401d803600fc2b082910a9e031c00f884d037a007417d8fad1dc2085c56e820111d10076148801b007e007c42680c70ac200742b18fac803b3f9400d801f1fd2007400d8291109a153c71081a50dba07143a683fb031100767f487050522006c01f801f109a030c2b0854f000e007474e8e49034a04bc56e81c5009e08cc04f8a22803b085c04084211666391a00dc01b035e007403580c7018601b401f855f1592214c1db80d314aa198473540d390a60edc00e801b00d6031c06a80d30365035603580c7003600740d78853076e035456485530aa2039c73190c70b921d3c3a888091fd21f8c2df81a70e7216c435b8265176a3aaa073c0ed0035035601f85610abe3f14330810681a7071c133401d85f6006c0d7854f0dd61d543b289b2803701ac061806d007e26b400280070036298453d82fb01a60d1c18583631bc20644375841f0eaa1bfc57b801d03560cbc3a140d385f6153c1a083b7159239940e382448037006c03580c3007e15842a780d301aa3cac0fb8de481ab153c01f85610036034c17d8ac910a60edc06a81f713aa3ab206ac9d51bad034e00d806b018e030c01f854f1e4a38341b18b3b06820edc0698ac913aa3a92069c54f0682144c01f806b0186031c792855f1f8600141428ac9069206147528bd7063e09640a188cf05460974461857311a1006e03580c7018600fc2b0855f01aa3f0c7e58f250322085c0848c750e9e1d5437f87210036034c04f812d025e0e9c72840d580d6030c01f85610abe154c2a782fb01aa3f5479581910212107c375822f0dfe) (ReplayFast.packedGroup 6 0x2d1424f837100ad05fe17c82fb0b4a0bdc7c0804100520ebc0b080a5063e0c840bdc49d0469008617c82fb0b4a0bdc7c08fab02f6010401483af0a26058405283210042006c4e08fa9160238020bdc2f905f6007c7d6823b1f55051600f82f705f60be422286b70a2a05ec0a28fab1f0215247d68faf08f62a4c2508f490452157c7d4864d18c6253441288210fc61d34122831f07360ebc0bf8e42848b0bdc17c82fb1f02003c11dce4314123b82114c2f905f60bdc7c08f4920960c74721839b036a3b8450483290ea90816002801b064505160bd8515040a001400d80c50802120c24f8323028a2dca106c12f11310816263822906b60bcc42581ff83fe0be40de885111ee049c09188eb188a226a0ffc2f9037a214445c417b8bc618f431c8b97003605ec1078209003e0be40f6847306b60bcc0db81bd10a222e43ad8f05028639f20f6c2fb05f2098c7b6417b8c722e5c00d863d003e0bec17c817b1e9211cc1ad82f31df606dc0de88511ce2050c45c417b972e006c2d285e305ee0bec17c817b1f563e040d780ef169609947d4820d0b92009449081ed11d105ee17c84c706b606f442888e902f600943a88b090ce1076601686b481df06bc5a740c984da250200fc5a5003e177417b82f901de006c2b081d9098e08a41ad8607037a032434782451da638d4428839e83b303bc2ae85610a9e169400f85ef05ee0bec17c8a2514323e043f58a39109617240ec83370a82128c23385d311223c3449780db119d076617d85ef05ee03bc50c8a250ac20be47c085c90a9e16943f58e8b003e212c521855d1c6e08140da81d908f23c340a188cf03da22e20ecc54f0a2a1b2423f82c9047503be2d2801f0a2a177417d82f90ab618e40ec81ff05aa03bc721826b08f503be0ff85a50bba156c00f851502de0ce410280ee83ff0bdc17d82f903023e020ecc5a50bba156c00f82f705f2131c1a581450a6e100402080c903023e147698e35025e06c40de889a828b131c31c85a50d6e0bdc17c84450452314400380c507320cec7c48f611e1609b41a6401f8bba0bdc17c8145069207642d284c706b601040ed86870d22006c06380c508020e641d8862f16e6137c19d84a10946007c7698f891ec23c2c30a822703fe222449680cd114107660ec8348874304e40de839f825e226a1b6c1b120da069a1a4c1450bba0bdc17c85a5098e1a1c585834b06921bdc101852b0ba20cec7c28e351da63a2409781c70362226c08a889c869305142d284c70696177434386a70d22099417b82f907360ed45a48007008608a430382871f0a38d476983491d110d2e00080bf08a206fa0ecc56105a9051617b82fb05f205147c0856103b20b5600782d483b30be417d814505ee3e0441d85dd1c8609ac0ec834b1dc107662ee814505f20bec17b8f811076390c13585a50ac208cc0ec847a86970be417d85a505ee3e047d5839b060e0eb428584df0d22010c1328e9706931ef40d8876506531c1c029426b85ee0be417d8f810ac23eac24f84a1093a0c74307852507361a4c107826b1e9105160a282058a82169419485d308ce0bdc17d834907860cec41d8f8f1e1a3e3474585c90a9608121a4c49f0c210d1616380c1185a0b6c60a4145828a14bc2998513135e169419b810a8657172444841458bba0514195832f8b4a1a440b785448657177417b82fb1f1e169419b83290d221a2471b8f8d097e1a4c35485c9184e015c1958a351d1606c48368b7c86570bec17b85c907d604b4458414585ee0bec0a2839b066e0c1c71b82f705f63e3c2d283291f1a17240d885b310061c1c0298ed48653159c5c64307875a16420a2c5dd0b4a05141c88687077a1a9c02b41458b4a28d419b826505ee0bec25884bf00ae05bc71b8e8b028a1ef2182c14311750c0e0e382a285bf0bdc35c825d04f23c4a16bc2f71f4e3e9478b8e950c9a050c46841a38286068a151c27310261cd45df429185ee0be41e98350850b1ae47b5427985ee3e9413c8e9084eb00ac481426794ca0e8212ec5710c9a197c4c142598212216a023c259008e01244774259914e012c44d424588de1cf2119c50b0a260e42117c93710d20124451422b8086141a10ec2f718a208a4015813b1181081e0588056827f25a406780cd124e04fc45b42018d7204bc45b41fb912a19a444b41f985ee0bec1cb848d1d16071c36541f7946a138c24641f58a760f0c021847108ee0ce41f48547173d077e1e182d707520cfc2338056838315bc20a84e1083101462b38b5100a20d0a0d9c6370fd906862ca8a20833701140d68273133905de5588a690246301a0abc4c1107105163b2873720863b5209dc273133504b60978ed4823322e446985ad1189042e02b83b50a160e42083cf311eea37c45808f7681e306c40d78e28812b13a41da405186d2015a022cfb1035a0114028818f16be0adc04a8eaa80a301140288095820e042c7ca40518ade06240e2818b0582072c7e781e500a2384c3d08f9505ee1d1a028c1ad00a21d943ae874d0ffe2c040bb8fc9031e025407885b31f2a171c2ce8118812b01443ae874d16023f243af870d073e3e5404a8eab0142071c04183b707721a347d84095873e3e54028812d0ec901460d68051073e05147ca82f91f62041c5be8eaa80a306b40d281c500a21d5409d4051835a06940e28045037a)) (q (ReplayFast.packedGroup 6 0x2b42aa84b1058e0c0c74941a185ee3e7c17c8f89031e38fc0d8856f0c220d1c0d0836507e23e642e487f910ee23e402481e9188222c20ccc2f705f23e24085c3bd07d21842018c01f05f60bdc17c809b1f123e4c23484611f3e3e9c17d82f71f26055c17c8f890062042c71f82ef015a0edc1e181a31d25042e17b818f092a1d743a68aed1e8900c60e281c71d2615bc01887448137007c17b82fb05f2042c7c58fa11f2a11842348be50332055c2b781e3038a071c3a28e950063010c1e1809b072600c430841e385ee007c0c78fa105f23e2c17d8f9508c2055c0f18e41092a1d743a68aed1e8d078e17c801f05ee3e2c17d8f9508d2118406c804105de0e4c1e18e950a96078c182419985ee0be47c5818f077a184417c82f71f160d1c1b283671f3637fc2bf87fb0e021cc476f410b81b2042c0f881790332120c29985d68333042c2a08bea82f307c40318b9516e21752085c0d9003e0bdc17d8be503320bcc7c786b912fe17247c6834d14f2042c23f8541093e128432e8178821714bc29985310a16144c187810a869b0bdc17d8f8f12fe17247c68f3d0ade30fc23f87c10a2605f44b283298b76245a179c199003e2f9406c8469065215541a6838d09760bca1a6c5590aaa11a406c801f069a14ec1de82f385e60b1e02182c70faa0d021a6c46908c2036402b834d00860f0c1638393068200c60f7803105de03021a6c01f05ee0d34063813b00561ae44a3434d81b2152c20b84ed0d7223544bc8123116d0ca60cc8461003e2f942b787eb06520ef40ab830f055a078c00f8be501b2152c35c88d510fa245c03c86ab069306f447f433985ee0e5c0e984ef027600ac4a38945066f19a449f43298ade1fac00f82f385e6078e17b81e302fa072c3c783010276251c494822705090bce16486b905ab25fc2dd896485931ae448b429980362e0a0ccc01f17ca03640c782f705f212047c286b912fe17247c181990c620be417b8f85035e315c47f826504de21241678f6082db05b446442458d2a028443d4233842e20b2106c143041907560ea897b129a15dc47141d583aa23742b988e083ab15e42ba894a82db23442f888d2828b050c463885f00fa22ea029c8f911f615d446b401f8042007c2d28053028a17a4234846f098e2cd439e8bba828b014c01085a5003e05140b781d50452174c11d816d048a0a6419b805709ea142c28985150a2e08cc59a855702fe11dc282417f8da20bec17c83630f660c240bf826b12ce21dc4b9895f119e124c0b484cd07a201ec3ee87af07750a660108053028a05b412285a502de08ec00f81d50452127c24e84a3040a0b2416a800f05310b562e982fb017605fc135894b112221dc00a8e110c9a383a0bfc2fb1f8a3a8c7278e0b014205fa164c00d007509ae11a81df8b9219347e5416d8b4a05bc021848d07861fac51a862b02da142c014854f03be2e1c1a24245803e00842d28053028a07540b782290ba625ec12280570a2614544b082638b6e260a122c021028a16940b7801f00a6075411485d312f6127c24e84a308ce081423e889305f6091479182fb00123bb400681091c1509162e48f2500123bbc00681091c1908ee23a87ca846b3f342e48fc68453159c1b0855f0b3107560b784a100ae144c23a868d13f50516029802105f6169400f82f71f2205141148f930ad611e45cb87eb0c1a3c342a58e8b0286075446888c70c5a23542db85bd119e22ec0f385890ba908a617d802105ee3e3c2d2801f0c3608a411a87eb146a159c7c689fb0b921edc4bd42358452186c17d82f7028a014c2d280211d1608d4786854b0286234425083371856042a11ac2290c36051417d802105ee014c23b8467066e015c71b86110042007c17b82fb0faa0d9c1b28df713f6028443c422985f60bdc0a2801f1f22014c2d280210c9a3e342b387eb0c1a3a2c0ea8f0d08ee119c3ca834083ab03640a1854b119217d42f888bd17aa234a0a2c2fb003e0bdc7c8802100a6144c1de83c3066a015c25084651f2605140bcc1790b4630f433b417985ee0bec79e8e8b1f223e3c0c781c71daa085c0bc417f90e217d42f8886717aa21ea0a2c2fb05ee3e3c4db87a31f19014e01082fb003e0bdc02985530bd217ac0a2817b9ec60bdc17d85a503ee3a2c7c881d51da9051625f853b0b4a0eb40b0839100060cd41e5411985f6046446288991172013472840538042169425f80530d0e1a3c39e856b057e28e40fb8c3b0e89014e0108539066e16940fb84bf05f60bdc27984ef09d605841c88203076e0cd423e8f8f1d1638dc0d881c716fa1d7c3868083037a011a010c145004217a402984bd0b4a1a1c27784eb0405014e01085e9028a007c59a84c70043007c17b82fb05f23eac7c08fad0042003c7218ee11e9206d450487511fd205ec1d0402185f20bec7a482f905f63eac01087511fd205fc72181b500a605ee2d281450a5e14e425f847b0bc62f1a029c2f905f63eac0bf8e43036a169400f8fad028a014c59a85eb1eda07b435e82650d1600b440a405382f6006c029417b85f20bec17b8f81003e10e419280eb0645014e17c82fb0a163eac010874f02fe390c0da87550e0e1bfc2d282f71f02157c7d4817b045238040c88235093e0c7c1cd80531dc108d617b82f905f63e0402b830704560c7c74b83470f1908a628580090716) (ReplayFast.packedGroup 6 0xe0c18380a50696074c25084a3040a1ab420b85530a8600340128c5302a30be40de8851055e23b44318883002a381a073c031008a017428980db01e6039c24f80a502ae02c2079c49d0a7d039e01880db00ba144c02280fb003e0be4102831f015e0c745a282d1001e12ec2b0855f18a627ec09c86d9037a214447e88f310c623ec2f880471c91036e02e8031008a03ec29d83e307ce0f841f280db01030c74040855f02720be40de885110c60b9447c40db806201741f083e307ca0f9c1df853b0002011407d801f05f210cc1fe85370d5a154440f8321037a214400688fd11de218c47c85a71c8e38140508e9a800301742898031008a03ec00f82f90082010c000838f070e0ab405880a50d5a02bc0de8851093a23f4477886300ae04e402383e502f2391a02ec031008a01742a080e70aa200a407d80da81cf0114018805d0a8203ec41980db97d609a202ec0450062007c0cd83a90e660c1c235851500ba158421985df037e0d2c628802b01b6039c17082a1173214b206dd081167d0176022803103360c1c23685170a2a13d41d48733075a03ec00f82f90d5a097402e830501e601dc193896511aa225c1e782b7077605f43d889330df6036c0a8432785f216e42db830f1212231c4468f2102fa036c49540f3803e00c402280fb03360ea439983070a2a097428b83af05f203cc4b285b9061e24247de8ea1022a16a43b940f38062011407d82f9056e045442880f2861f19a42db895c860b26142db896284bb007c018819b075a1ab402283070a2a0ea439983af073603ec17c8beb12be25cc4be897f0cd23ef472681b10b7a2cc20cdc031033609741c98003064201140188063015a03ec13442e585f2011c72385c91c890ade2db832884d30be40de885104210976018819b008a03ec17c83fd02ae412c18e81bd10a208be1f7821191e203cc47c419b8062011407d801f05f215442b0855f00520e441ca86d904c206f442883fd02ae000c47788f311fa23ec18f85f107de3ee40bcc5a711f103ee07d846908c20c1c1de83350b06055c05740fb88d2118418380b90aaa2e042348461060e160c0ab8086817305bc0ab8390808b00c407d803f003e0bec17c80b91caa01147ad40b984e602e206ac22f03621dda05cc2fb031e007c05c8fcf01aa3d6a079c01f0b6e16ec47f8bef11cd02e60c782fb02f2035412e818f01aa066c05c84b101f603cc01882f705f6069c3b18183105e290c10884c3090a15ac5c0421181f603cc01882fb170e06f477e8ded00ba3b04084888283370bec07d818f078606f40bc80d51c5a39cc0d881c711d6239c15d89c282f339441fb8f5681730bec07d80f30062066c1c98391021e010c2aa834102f21a345eb80b9068e08447928e511c1a3a940a180a110bd08460c781f70362069c3af86ff0fc215fc17d8ea30f1a382a0fbc2fb1c4e38641088e4e83370bec07d8031031e007c1d683a904762fac5f281f5033607dc11780d504bb06c4716422f9ca206b47ab41f791f223fc2db88f083eb250449c85b7128d066e0f4883081f70be417d8fab031e3d2406a82f905f6007c1398fb081e703cc0218031003e07d4233847908ee0f0c01f856f14f20c1c346810f17020e4c2a8855900ae314c24284e509ce148459f80fb04d206f401582fb05f207dc0cd87c11ca107de17d8f5b1c5a09cc11741f581e6010c06c8031003e0bec17c8fb11f563d240fa800f20563fec5ac882b1ed907d617c82fb1e923eac0c782f905f6390c57687511fd206d439c40f381e60be417d8f4901e60be417d81f51c863a5c7d5818f15da06d415b41f58062003c1d7804101e6007c539801b103e1f940cc806f0a260e4a0ccc81f001e0ebc0208c3707260f8c1e340f3803e00c4233847908ee0c1c0bc80f317ca05ce0b9809b05f605e40cc86b903ed026e17d81791d5208d401f8e53013607d4708409b8136254a0fbc2fb1f9217244a9803f1caa07dc04dc00d06c6043c5a282ad174213b404d887683ef0bec72a8eab1c2607d605c80a110ed06667e686b91f9d05ce17d817912b225fc0cc8ea51f8605cc2b08a1f1c1a00fc05c8e51014221f201fc03f001e29ca0b9c2fb1f9a09747e540f388f2159c0b980f316c906662d585a711fe26140f482a50d5e0c9c3594031803e0bdc17d803105ca0c0c182830f1e1a11e45f28f930d7207d474581c7122e05f42b7819883eb00c417282fb06060c3c17b8f0d08f23e4c35c801f17ca11dc233830500860f0c0fb81f50682155442741f78786010c17d82f717d6015c4bf81f70b9215547c683410b2e0d344ac83930b4e13944c2434d85ee0bec277881b1316261434a8f90861f00c417283050606007c17b846108d211bc2388be51e2a05e435c897f0b923c3c2b3830f07860d0421483650086055c1c982ef06890c3e2b382f71cd2071c48b817d0f823be2182c2f705f63e3c2388f108607007c17b82fb1f2a11c478b42e585ee0be400f8f8b1f0a063c13981a381aa3cea018c1a30062007c17c82f71f0a0b94179c1af1e750b9617c82f71f16078c0c78c571e75078e17b82f905f63e04132826f0b9e3d820d1c03105ee0bec00f846f1f2a3e3c0c7827301aa3cf20d0c7811ec506663e08f3c81370124458403181b2007c17b82fb05f2026c7c48fa71f26118423480310a760ef40cc81a105ca)))) (q (q (q (ReplayFast.packedGroup 6 0x1b417b817f0b8e08440858045003e11a423082ef00ae1ccc53f84e91272314409d418781d601b40c385bd11e22ffc4af418780da03341cd8b308217042c0bfc0eb0d9a1adc066806d008a007c17b82fb05f235947c58f810d721aec7c4846b08c60bbc71a817702fe0f241f083e904220bb40c386950d2e064c7c383fd17d228147c185c91296259c4588491025e423a0c9c669061e25ca0c3c30512f905fe17b82f9003e3e2c399805709de13c4769812f115e19a445a417787d62ffc399805711ee13bc33488fc82a30fa41bd40fd83aa168c7c140eb81d6007c28a82f100021bbc5f28639030d03c600082aa81d701b447f80eb17fe25fa075c01f008a0bdc17c80f11f1601b447f82ed130a03ac4bc866d019a1a547c385c7034e1d7c41180fd026317247c140fd808a0bdc17c82fb1f02177c0008445026215747c486250c96166c2d1860f0aaa0fa4274820b0a6d03ae00f806d11fe0bb44c280cd008a0bdc17c80f11f161a5c34a82fb1f020004472838301d60ff44b2894f12d20f3c2bb849106a21f1421240f1873a03c400f806d11fe0bb44c286cf00022394066804505ee0bec17c848d12f20184268887d02d20f7407e8335070e253c29b80170aee25a41aa84910f36186484687dd084a13f434a88d51bfe1c5c01e40fd891a0e6402081150ced03c603688ff070a0e244b282b712f209240f088b7024a251c14b81ba819b01b4022801f05ee0bec17c8fa11f0a3e3c234846f08c22f947cf82ef0d7223fc1768bff130a25fc0668385071225944bc82b70cda29fc4a340cd85ee007c0228fa105f60be47c28f8f08de3e7c35c8be500da23fc5ff897f00022394234846105de033400880f1129e0cd43158965022a0ada078c2f705f215dc0ee83d910321dec1aa40cd80da0bec17b804505f23e1400f8f8f08de2f947d08f9f0d7223fc00088e508d211841778e3b1bf603f443e80a1002e3a3c315894e813f1a54469406d85f60bdc02280cd035e3cf4036804505ee0334234809e819b0bec17b806d008a3e3c234846105de38ec0d68f40813f118417780f080db011417b82f905e63e12022c2f9075e0ea4022806d06c221441d4804501d6127c183809f08da11ac1848c5100da0d8400f82f9019a3f047b98f2104da05da066c17f0752011424f8307013e11b4235830901d6314428b851500da0d8400f839b05f200ac0a881930b6a033434a8a051ee209b4475419385f23c6c7dd8f6f04e605de1138a00819b03342da41518752011424f8307013e0c240758c510a2e14541d680a500da0d841bb830b075e0e6c17c8c21027214440a885c717ee16cc3b98e9a82a3007c015821105da09cc0bb80cd84e60cdc3bf409f8752011424f83070a2e0eb4052806d06c20ddc1d7801f07360bec17c8fab1c023ec472180d50e721d943838bdd160a027c74b8043012d01b61cd801f05f60be403683af019a3ec406a815102ff2014378873882a30be417d8fab0fce3ea2066c04501d60eb4052849f060e145c1d7806d06fe0c24185830d0002007c17c846b019a16140a8840d0436174c0de885100a61dcc74c41518d5a105c2e9882701b70be40de8851055e014c7da40cd8bbe2cfc30f82e105422dd2036c0fb008a127c0368475060d01b6022849f003e0bec1d783070a2a01b47278fc91f863f1c0d886b9069101b603682fb0ba6011424f83070a2e145427a8335075a03ac1d7830906162e1c000801f01b6033406a805303d614840bf896104c625ea06dc2fb05da035402940cd893e0c1c28a833505f60c24185801f167e184c2f0820f0056035417d86751ef209cc0fa406d808a127c0008c47055501161d7804509d2127402b8517090a07fc0228315062e0f2c308405d85361aca022c05d0736000400f83af075a036c07d81510336055c03684a103260c8c09c8561008a03320c9c0db00ba066c0ab84a1040a142c168806d08120ebc1d6815101f60e6c000801f063204e406682ed167e0112066c2f910a20be447888d711e623b447d888311360f341268579003203340c9419b840a105c2ac85530732000c191415181f60814843800302a2055c26f8559082d054603a855f040a000400f84a10946087c2d1855703e6175c17182e918b6183c111815081b7017406d868d030b0be417d8f491f560ebc72181b51dc20eb41d040db875a0ebc02e839b00020bdc17d82f901b60c1c39984f5037a06146c68d891e923ea442888f111ae23dc47988ed032213341e6849117860d4a0c2c47d09be039e2aa834081b7000417d82f9094218447d5819b1e91017600082fb05f2144c02e83070942036c7a4833b045206140ea8f5481b7144c18384a101b6128c1d683af0736000400f82fb01ce066c19d823b08ce1bcc0c28be503aa3f247058fc71e461ae47768109112d066e17d82f91c863ea40da81d50b8e27e41a788ed0af223ea073c4a10002007c17d82f9043e168c19d856517fe3ec47218faf17ca06d435c88fe81b7000417d82f91f560cec114818503aa3f0a02ec3ad0a26015c23084a3094208141cd8001003e0be41d78387070a0e0c1a581d309ae105c10f85530a860034012804510a2235c476888311d200642f3404585f206ac4fc81d51f6e3ecc7718fb51e961a541194001803e00c402280fb00ba144c00080db01e6039c1d783ad070a) (ReplayFast.packedGroup 6 0x16e4442411785f60be47008ee11c860bdc09c812f115a22dc4528501022e116c3e7861902da0d4208bc0d90212056c43f82d9022d03b61838045070601441d783ad00da03b40c34085875a0ebc1028435010903b617d82f91c023b8408480d91c8604e409788ad113221fc070811704aa2282017c051075e0be417d804507060eb4183806d1c8600bc07681931e323b8409c812f115a226406e80e1028621fc4508e9704aa086c08b419387c203640c385d3032612b407f419385f60be406c81871f52390c7708139025e22944588573116612bc07f418785f20bec721848705ee15c41b98ee1027204bc45688af114a13dc22d87cf0c320d5c1a8801102db0f641ed88b105ce2172076c84b036e024c125851c805f01441d782f905f601141c183ad060e01b47218d8d1f560e6c017841b094a129c25484351dc23eb404282cb186a3db410a8139109606dc07b812f0bf6024c04580d911422294459889d10fe217434d82b103a20054116408580a20e0c02282f905f63eb477084a91c8604e4097887f115a22bc44c80dd024e3c6445180c301da3db410a889f18320a52017c01b000a0be417d806d1f56121c1db802f06463ea41a38375095a38040428ee0815325b406e88ce810b0be417d8e43025e04e404288ab115a22bc43f84cd09ee042425c877908b5021617c82fb1c8636346c48139025e22ac45688af10fe133406784f702123c6422d80c30f923db43c182710b9a02a41ef84d880db021421583750f7e12b41b9841301f2104406285e50bbe1ab4036413f825e3932036c13905f21b0409f806d1f8239340d38eea80db0be40c3806d0d7238240848ee8827f0be409f89831dd23b9c3268ee280db0bec17c8f1f16b21ae409f4051870601141e0819300a20884042830680a30e141c1838703261f1c022806d0cce0f0417b816d033614e40d680510e1e3c3a0d6c56b0bca1a0c55a40518a72014433386c1035a0bdc6fc8f990d7209f4256889702123b5a0d6c36b04f9066e1c28383070e064c036866707820f84022805709d210442f286c10671061e0fd888e82db064c1e0838307c201142b8819b02da015c1c084e90822155c1a1416d870a0e0c1c381930f8e01b41e083e1008a061c0b681ad094a09f20d6c2f70ae2199c20885570bca177c1a186c11e2a307478986b9035905b629c866707860f042b78135083a10442f285df02b21b04356816d0d7209e40d6c64d130505b617b8fa3028605b20d5c0a104b104fe09f8896830f0e141c183870326011403683e10736061a0d3c12f028d061e17b83c30a4e39ec3e38e690a7215c41e089b71d1e17240c3896d038a15bc13e87450ed210742568841112209bc3c782c3106d066e0c9806d0cce0f041c2838707060f84022819b038a15bc13e87450ed2206c1b5884100ae0b1419c419b870a0e0c1c381930f8e011403683c307820e6c13e881b06d610442f285df0cce1b040ac82f7030e0b7c7cf419380da0f0c1e082fb05ee0e0c022839b04fa088474581c703262d740c38f8e83270bec17b83c1008a09f41108387070a0f0c74581c700da199c1c183e10ca201445b083b109de38dc05d80a103f2219443d86ef0cd221f2034c0690f31061e33383b70ae2427c2e489b7100e25cc48887ff0dde16bc334897e82ff21dc435857310f105ee17d8ea31f86393c70582451f89044617d8ea71d4a0444754406d87820114036822104f905ae4c189130b7225ea085c2fb03be25cc09188ce81d70bec7e78fc91fa61e8c7e8408588560814209406d87860f0417b8385070e0e0c022806d010a1f1c075856f0e2a04d45288f9b082217942ef815905ad03ae2f48333050d021603683c305f60bdc7ca8e8b01d6071c29c810b0d6e0bdc1e182fb1d160e0c1db85c5101e20442d086f1010a317c786871105ee0bec0d4826d024e3d8c487816b0e95042e1c283830e221a2c153881481d7042c022806d0ade0bdc17d8f9507863a2c1e0884b01d6050c7868343095a040c07f82c5003605de5cb86c882170114036856f021612ac1a1410b808a0e0c2b782f705f63e5484d810b1f2603ac0918147915a22dc30e88b2821725e44b582f705f625d484d861d1f2503ae17b83c305f63a2c03683b7008a09f40e3836916ba0c6c7c740cd82462272036c2f705d60bec0228383070e0e141e083e100ae13c4274806d1c6e0f0c7458f9509de132c06680eb01b2103c17b82fb028623344658899119213dc09784890972109c3e187d681d70bdc17d83c1070a3c34075827f1f2503ae17b82fb1e1a186c36482bf058a200456d817a819b0bdc17d86870bd617740bd406d87860f0417b87c701f23c5c74a8e411dbe0564106404585ee0bec00f804501d605fc085818706760f041c18387070a0f0c29b806d06063e5474a80d908de11840e98fa700ae0a142778227053210c47d28159028605b45e988be80db0114066817f05f60bdc085818706760f041c1838507860cd4075806d0d72064c7c98465047605dc17584ef033619a434a89731f2217240a38f8c833723f44be89770b7219bc48a8a7f1289064e17b846f08c211c474980571e2a13bc14c84311f46056434a814311a5061e08582fb05ee05fc07586b700da011400f81870b8e08440cd8f950d723e4c23282ed0e66064c182419b81d6061c2db85b91212)) (q (ReplayFast.packedGroup 6 0x12a41ac8f6104e200ac460418785ee0bec17c814b00f6050c22d894912c21f3c30c83510ae215cc313895e830b052417b803705f2002c7c280451d12030c29c811f03723e2c6b48d6505f621ac437885f079a050c035869710f605fe08d86b282670114005803705ee052417c8e89018601a46fa811f03723e2c6b48d65038a0bec71a80a110d621bc42f83cd028601ac25981330d96217408d8a9482a301a401b82f905ee05246fa804500160bec1e483eb07da0eac0618e35014221ac437885f02fe122c1a884ff028610f43cc4149808a002c22b4131838a271a093c15700ae13a401740cf8f3a1eb2034c0110016011408f81b9006e0bdc17c80cf067e3e2c09383c90a660fac3778f850262256c4a4848b00d104c617b82fb05f204c40a8848b0d6213fc3cc87ab0f920522093c00b008a047c0dc803705ee0be46b28d691f163e144dc818502ae149c093806d0056172c49c893f127a24d435884b50966122c5e1418585ee0bec17c8531090e1bbc0348131079a0d4c3cc87ab0f92054427f814980e2116c0a4807702861ae461c88d482a325c42db896c82930bec17c84ff08b104c64a785b7129501a617b82fb05f225944ad894912be1aec35c85cb00d20d4a067c00b008a00dc17b82f908ae3e14022800b023e0fa422b803705ee0be40a4815706f204c40674149808a002c08f8457038a06e401b82f705f2149c017806d1ec212944e38151044a0672067c9b907d2002c022811f037200dc17b82f9019e049c26081570932206c377836b119e25fc7c58e8902861ae4785844f1f11049e0dc82f70a4e049609d812380562502067c3e9024600bc0678bbc8247138c26083b51fe60314196411f806e002c02282f705f60be422b8f80822f06f447341098b923f2207cc5b700f6235207bc2fb1e463a8c7058e4f03563bb2076c42b02ad00de022800b08ae00da067c48d019315545d340c390e6256c03d88ca81173aac35c8ea8810b3a942e48ea280eb0be445a88ab113e21fc06780519dca3bac34a8ee6806f01140058185075a0ebc09c803703720144293802b037a0172036c26d04e63dca02ec8f7113604944754051808a002c0c283ad075e04e401b81b907520e2c260815708560d640158051018a08141ba83450e9206f444d88eb024222e2028c00b008a06140dc83a902ae10ac1ac83ad075e04e401b8c110db2014401582f9037a009447580d104e63baa028c2f9095e06f401282af0f5223a201bc2f9075e2142017c4130822001c2ac8398801700bc1d7800b078a146c28c853109ea14bc02883850706011417d82f9027200dc7218e971dc204bc44c88b7115a22bc0a18149024e228c02e8667010a0a6c35a806d0c36051c311869d0c02228444f88ab188e095c0678075023e21fa036c2fb05f2032202ec12f113222bc09388a3116e0bec17c8fb10d72017404a4037808a0e0c0178387006e104c18b8008806f00bc1d7800b078a146c28c853109ea14bc02883850706011417d82f9006e3a5c17d82f91dc2390c00d8139025e226445b88ad115e050c0a481271e32228c061806d0cce021414d867f0d6a156c04580c988be0a3435f408b915a22dc00d8005028e188c30088a105660c8a042c12f115a22dc34380950bc617740a3862317a62282036c12f113222bc093802b114500de00d802f075e002c1e2851b0a3214bc02883850706011417c80c5027200dc0458407166a156c356806d1dca3bac7738e61010a027a036c0930ada01b204ac12f05f6226445b88af116a05243dc409385f23a8474d8e171d3a04bc34a88b4811704e417c80f9082217940368ea11c2e3a7c1008e6080db0be40368e4b1dd2083478f406d85f201b404282f9028638941008f20810b050c75a406d85f2235444c86b9027e3baa01bc4330bbe1042017c00b078a01441c183b7008a0bdc17d82f91f023a242938f61005e03140cb8f0a805f106420985df0885002e17b82f900a200bc022838305f63e042938f61070a0f840058df5006e006c0628ed31e1602147c4806d044e03e420d84e905a6015c10a842d1f0d021617c82f71bea3b4c78581091f0a0bec7c085e50ab62d342b28f83136e0caa036c2f705f23e2c6fa8ed31e1604247c482270d821ae444b8a5b126500de02882f7005e0be47c282fb1f020e0c1f080450e3219ec20c84131f163e242ef84e91f0e1ab402b8695094e25bc4c086210c3a24c40d9898480170f8402883c7008a0f841c1802f00a20bdc17c82fb1f02002c7c285271ec20e1c004803700da3e0c4db85c912e6233c091812711622504278871080db09b42b4866a806f0bdc17c82fb1f0203147c2809301ee056c16d85d7006e17243238f82801700140058095082500de17b82f905f63e0487880c514de0322017c051070e0e0c022839b05f60be41d783ad060e01b47d58e43005e3ea40428f4901163804006837501da00dc00484a9040903b602883e1078d0216028804507060ebc1d6830700da0bec17c802f1f52390c7d5839b010a38047a4808b836a06442e4834e810b0c1c1c3800d06ea0024022838300a20ebc1d6830700da0212017c04507c20e0c02883af075a0c1c036838706e600bc006807509520f1c01b8085001100de0458036805f01141c18051075e0eb4183806d06e615c40178487022e03b20b6c891112e) (ReplayFast.packedGroup 6 0x175c40f8b950baa0f241f98851037a15c42c988fb10c623bc47a88f111da125c03e84ff0776033c1484031838a0154018809f0086025c0c481f10bae2e541f98098812f0bdc17c82fb1f0200847c58043001615542b4856d04560e5c8538f890e5a0b6c17182730d7209ec4a3407f831215542b489b7072900c602a81c50cee00c4031827c80ab071403f85b90b7a257c02a83c3014e19dc2b78031012e02745b9808985ee049202ac07f0b720bdc17d82f91f0200847c586b91f12078c02a812280ff002c17b82fb05f202242ac807f1f02027c01085e50bda010c09d802b072a251c1e286c080ff15640e2800b05ee28d403f80a707821d142f485ed036604ec0514089838a0bdc044809f00fe15bc33b8745078200c40538097013a2dcc09d802b107a251a053c2f705f6071c745409f85ee0be40e38e888113002c17b82fb05f2010c0538089146a0e541cb8f81078a00843608f8b12fe09cc04f89468113029c0e282f705f60be42aa85a501623e047c28189031a00c404482c50d8502262d2800b011225644bf89650b56169c1c688ff130a0a2c20840b180160f0c00a8be505a9029e0e2800b014e15542d280b1002a00040c440b1838a0bdc17c8f851f16078c0c4818f0345029e021800b05ee0bec17c8a35072a0e5c7c0850d00423e2c13981c90d8e0154051c02b128d027e005895905ee0be42ff8f850b4e261204ec01b02e1025e2f680c7038101fe0e286770062115a034ca35078600542aa90c9058d019e252849f06b10186050886280bf002c02285610a5202fc825849f014a055c1f78268800b001400d83208043002c010805b89f6001c38c4045897602c201bca1f0a9e2cea017c02308560d7c10287870639008e011816f0172055c1e08206804703ec2aa85510ab22e74215842f00460d7439f40238aaa0d0a00ac0c914690046051810480170114005811f002a00bc29383590716004404c83ed02ae129c022800b023e00bc29384c106b2206c008833f006e00541c58099018e018402f90f103de0fb402d802301810186005811f008a00540178527071613040088099006e0bdc17c835910360cfc06385ed029e06e41f5815718b23b4c04e80091866016c0ad8c231c6a04e411c812f1f121b140a3405f85ee0be407e4011808a00dc00582f705f2019c008802f008a002c08f8a530a4e13041ac881b018e17b417d82f900d2256c46389490a06058c15a8079091621bc1f6806102ae23c462c84a7039a22344b080dd0da2093c22d87d113920a04147805f115101a6008802f008a002c08f8a530a4e13041ac881b018e17b40a781b9006e0bdc17c809700fe0fb40ab842d067e3e2c7c38f850d5a027a008c02f008a002c08f8a530a4e13041ac881b018e17b400a81b9006e0bdc17d82f91212243445d89050a06122c1e6806500f621941f6815718b2129c442891301ba093c22d87d10f9e436c30c811306a200442b9872f1221019617b82f91d123a5419e86c105923a4a017c0150016011408f81b9006e0bdc032802f027600ac034409780fe01f442f40898b7a16ec4bf406985ee0be44608903127201fc033c4571d1100be03280150016011408f81b9006e0bdc015813b109600ba032c043002a002c04e80150016011408f81b9006e01940aa815300560bdc09d8903127216f4363894680cb0bdc0db802b027600be48189470b7a24e200ac00b008a047c0dc803705ee0be403481491f16029c021801507da30b4044805b19063d8413880c3026224f446080e1001203147854015814e010c034803705f20bdc0a48df50016011408f81b91f16019401780670a4e0d642588a6b012e09cc49a80151115025e0e2826510261d9439b83310255019e17b82f91ec23e2c1388131044a00ac49e888b01be3c2c0628100805f0194053804300ee00dc0058045023e06e417b82f902923e2c6b48d6500d207140338f61018609c449c893d09fe0f441dd87ab012e050440987650e6e04ac25884b3005e1e0c535848b1269019e2f680c706b2096c0338208818706e40154065806e002c022811f03720bdc17c81491f16030c0158037023e0524022800b05ee0be40dc8f8b018601942f680c70a4e3164260815705de0fac7c285ff14fe21dc43d85a910c5030e139886880cb002c0538043008a025c08f81b900ca036406b802a80cb029c00580370292010c022887310b6123c43784ff023e06e417b82fb05f23c2c22d80c502021f44004817521b6219c123885d09e2019462140a7806e002c022811f05ee0be40a480691d12049c05383e914d60df401784ad0932030c42f81431e16031407f40c3808a002c0348127006e0bdc0a482f91d12047c0538a6b005e126406181b91f160d647b0827107d20df4256815102620bdc17c822501be040c78540a780d2049c01b82f905ee05246fa800b008a047c0dc8f8b1ad2359417d80a70a621304293806d005624e449f893d126a21a41e884b3002e005403588db111603645dc40a780d2049c61c80a705de04ca053c0a7001630e40348127006e0bdc0a482f91d1237d4257818502a200544a4807b11850546440807b1119049e1f6871a814f30e401b82f702920be4744806902a21c6c022800b023e00dc17b814905f23a2461c8151024e121c0348df503723e2c0618185014e061c46180151102))) (q (q (ReplayFast.packedGroup 6 0x3b426084b1086610bc010800b05f200f4007808f00da009201ec3c90d5a002400582fb05f204e40de885111ce23bc44d88f111ea23f461c84db02ca1b3c02888b9012604fc03d886307e223b4151806a804f00e4217800b05f2009c1c9851f0722001c02181390ab202440de805c804f00e4215842f004e017c01e85270a2603cc1f38a530e220e9c0ff4067857e1b1a02fc05f007210bc2158027004210cc012c00905f200940ca891912020aec08d827680bf00e4217842b004e008417c826500da00f6219842f00120be416783010a4e094407a83a50002144c07980a507ca0f9c0ea85a3007a088c701811b0f3d00e601082f705f23e2c139803905f20bdc7c280211f16002400581a90ebe1d943b188090e6e40340c1805f09620ff43b3882f0d6e3e1c76990431c6a01045f18f8905fa3e0c84f83b7072a1554324822503fa31347b0405f80120be417b81a90ebe202401c8f8500423e2c005805f00ea019c03c83b7072602b40038043012311340ff40798012002c2e185c50b4e19a44a840678012245417c82f71f0a019c2e38031052e2e4203ac29b0511019e00481a90ebe202400582f705f2170c1b683b7015a38d202fc00903521d7c40482f705f23e147c5800b120624fc02c89410b82313c33480ad06da38d202cc00b126e16ac2d388eb0516251201cc2f905ee00847c58009001615641ff85e50bda100c7c4827300563d8401c8391127a271c59e8623128d015630e80dd07a6117201cc00905f200ac0368902806715842198529014a0c72018c00b007200c42d485ad12a500c600589570b5625f2016c907122a169c48840098062015402f800f005a0024019802105f23d347dc8fbd1dca391c139868480ab00b4004803300aa00c400582f9178a019c217842b1e9a3ee4772821700ea023c01289210b762474013805880eb00c401980670836002c5e2802d00120be47a68a0b1f71019e019800900aa00c40058074805b00cc00480550062002c016806700eb011418f83250aa2154c00d8415014a00a41344067806600c4005802d178a0024010805505f210bc356806700f20654047807480cf00c4019800b005a2f140128067011f010404780ed00de0fc41f384dd0641023e215842f0a4e137c28f80a500ff15441904067801200cc0108031001600b45e2842f0d5a015417c807f00cd021618f832507c60392016c00900660084018805f005a10bc356800f00aa0be403ac1bd00cf214401c402d8062003402f802d001e0024019802100aa071400582f9008a1ab403c8195059e1a941ac800105e22f2c1d2871100ea05b403385a303aa032c771406780661a941ac83a5000231440048021001600c402286ad00aa019c0ab836f01b5017e01980090062002c2b0843300be0c72016c20f0062003c019800900aa0be4012807f10a200e40168c6080ff0a7411182e9038501e6005891b1242169c2d581d9124901660e38e9a804f0efc0134039801623f40bc88ee8067002417d82f9038a3eac01985550b4a3ec40c4818f1e9206bc1398c568067002417c82fb1f56015401881c50016071c74b804304560e5c1ca850d1e9206bc01181bd11f216e42e48fa911fe157c2b4807f0c8d008e01c902a8013071433b800104fa002c00a87e500620d7c01181c5007e115c5b6803705f6094c16d81e90066006c1898009012201640e3808480b3015447c80790d5500ce0e287450ade000422b83c100fe00c45b6800b006e094c0f482e304fa00cc5a8835f00ae00543f28023007e0d1c1128769031e016421b818102e6002c17d824b0bb6313407b863f0432192c30b8581059a1ff43ab8775020e07f4373804d808e21b442e804d10c50166000827d0066071402a87450ade115c1e0807f02da00c45b6800b006e094c0f482e305b62d441af8057099600543f28023007e09840b586d10936023c00181610d5e025413b80970c36092c559815f0ab20e5c02c8119013222dc09089468133059c02a800b05f616e4284895312da21dc05483d708b9025e0058031000209f41af8023002a2db40b94095806200045b6800b006e071412982e30ade2d4413e835f08ae0f0402b808f0006058435782610e8a01fc16d8033002a1f94011803f0ed20252047c031000209f41af8b6d04c207143a2856f08ae0f0403f800b006e094c16d803316a2015c00a87e5004600fc3b4832509d6023c04ac1cf046e025a047c0010ade2d44018827d06be115c1e0805700160c9427684eb002a023c0e2874500fe2db401b825303d20b6c01987e5004600fc02a80990c36092c0af80f7012a07dc2e4804710ed026602a81c50062000413e835f16da09840b5800b006e094c16d856f16a2115c1e08057002a1f94011803f0426026c0a3815d00aa002c17d8011000e042c0b0817b1f91025e02a81c502d60bec120815f01ee2e1413580eb00f2044204ac2fb1ca23a9404a8eee80ff0b140bb870280f3015443b8079119d01f600180e707290176428805c80ab071402a8001012e01fc0e28055000200c4005807c80ff071402a8001001601fa02ac1c50016015404c807f800601fa04cc1c500aa00c4005807d012f06242b4857c80fb1b6c1904063864a157c2be405580c609f4018800b03e201545ca81f100c60e5400185d50abe0c8202ac0310016018c0f882f90aa2) (ReplayFast.packedGroup 6 0x747c9402584fa15bc17b82fb1f2a00843a2818b167a192432185db026a111a010c00905ee0bec11282370341004600f8457077a004400f866705f6005c004800b004200dc5b6803f017626dc13e835f0e4606f4012826501aa06a447988ef11f223d447b88630eca1b4c1ee848909ee05a439b8026804b0044010800b0b4a007c01f801704fa0d7c391839700060c942a983c1076e002419786b70b8a2044378800905f603540d2402187820edc008801f05f60bdc00b80091d160084012814102ba04f415e82c304da304a012c2f705f63a2c6b88d6d0cce00240058025029600ac13281a90ebe1d9438688090e6e020c2e183dd005a242c4868489004e241a016c44b00e5009e17b82fb09aa009c3ee87830f4e1f4c1d184b9208500ae17b82fb1d1600940a580d91ae2002400582f9005624ec49e8937035212243af845b0e1a1f342c3808280570bdc17d826d08963d8a012c2f705f63a2c004813d04ca09b45428f6280430bdc17d8e8b1ae235b4004800b02b23c340a18c5f118a232c464870d0b421354244875f101e06942e185c507aa16ac28082668023002c00f85a500220e541de83c101c609f2008c01f00220e3c22b40118082001c005801f0cce005c2ec83bd07820084265853909d613b40128c3900160bdc17d8c4f022a00b408c8f8f1d4a00dc0a180111e490096004800b05f6241c48a890d121e227427b84b905261f4c42186a30b5a00b45fc88e6804315bc20e40178016008400b802b004a007c02d402b802a0f0c02183fd0725009600b802509d605fc00b86df001600840178039059e1a9414d82b904f500960058021005e009401c8009004a008417d800b002e245401583bd078200cc486890709b61b3c2938a5309760e3c1c68157117606b40718487094e12a40b185030d822414489888500aa245a01cc00905ee04ec13a4033801211c41fe833b0a96243c20e88bb09da0332015c009004a245400b800b004200bc17b8909007211bc234847107fa152c3608033015a243c48b8911005619a414f81451d2900e622b80208067002c004890705ee169c7d082b704e6019c4814025804a313c019803103c2046c0dd403380420ef41db800b005e0bdc7d082f7001600840178e8f05f6005c004856f003a09cc09e8a511f3e050c0ab810d03ad009600b800b004200bc17b856f08ae432400083fd055602b411282c1022a072c0f380311f423c447478273009d005e0058021005e080c00b84b1098212ec03480250aaa0e348648033007200f422b861100021184155805705820fbc0e581e1006100f6010800b005e080c00b84bb098201a4012803909620e342aa90c9006605640048907121222ec48a85ad0b4e239c4888bf907e60fbc432807b00c900e600482f70bfe211c08d82a112060b3c09d40258016005c25d8021098201a42588203005e002401283950082195c2388033007200b4423811b054a241c47385ab122100b6004800b0062045401640398042002c00b84bb098200941ca865708c2015c1f786108067002417b8fa11e220a8c74740258016005c0108203005e0bdc1de815708c20d6409d802480573c5c35c8f14804f0bdc17d84d5212100960058203002e130401084bb077a055c23081ad0d8201a4017846106b2121c004800b05f600ac49d8903126e24f44a384d51872140436688c10e2a04d413e81630cc6250c25680890c3a222c1ea80dd08b9005e0058203004200bc00482f705f2314409d802b1276240c49b8025146a0e441cb81db07822cf4003881d1872251c2098869043a1b342848001066a236c49a801708a90096005802105ee00bc1018c51027600ac49b8009120624ec17c8559007a10441e18b3d189e000419a87db128e022446d893511821b3428483d5092215dc0b182fe80430094010800900160bdc17c802700663e2c7c2881304e61d8c0c180390aa2156401e84b10ce620bc3498f870c2e083c0778f3a807b105c00383928073002440987650e6e09cc00582f705f20e441ca84b1008238d48218ed28067009401384f9004e0094005808709820114010800905f206f442888e711e21bbc47f8033072a000c18f80630b6e23e2019c00b0aa215645ce831d093e08bc02b4027804a008400582f900720114019838f010a009c0078eeb027206f4428813f113500ce05580a5015d009e010800b004a00e401e8027009210ec02280330d5a002417c84c102ae0e3c1e38487010a003c09c81bd10a2239c477889b11fa23fc627808d0d9e1aec018824310c501262f2878905a100f600d82a90d3d00e601383b7004a008400482f705f23e2c7c288130ebe1d7438688090e9a00e47858c5f1d120f144e58f8905a2031c7698f610f223cea01cc02105ee0be47c5800910261d7c40483b7004a113c4e58f88804f0edc012802105ee0be41df80271f163a24139801d166e3e240a1844f1e15009e1f383e307ca14ec0058080804b008400582f9007210bc21986ad004e03b4012838f07ca0f9c01e8139037a214401888ef1136218c0248e46807b003c03740258072009c076800b004a010c01e800f016e01ba01ec039004e03b4012807707920ff42028021085e10cc3568139007a002c17c81bd10a223b4477889b11e223d447e848b00e2136c0b284ff0d9e2dba01ec31121e1009601383fd0072)) (q (ReplayFast.packedGroup 5 0xbe425882f71f02003c004800d0a161434262850f00523ec42aa855904e629cc5f18faf17621922006c00d078e00a42a885a503310036007800d186e1544011400d8b4a008a000c00b001a005400080110a420bd415540118016003400a804307860e4c2588a350aaa0d0400f801707e20044009810f03d630b4012401385ee0bec7ca8f8f1c6e06c4096812880230034021800b07860e4c51a8555068200541f8849f09621544000801f05f60bdc00b8009007e02cc05a8f951f1e0e042eb859b102609cc3b18be303063e4c41786591f210036009800d002200745b680190ade1d1462e819f05b230ea00cc0110555004e00880f0801b0074005800d021e00dc01a800100561e82008c01d007e002c00e801900220bec00b80131c263aac01080091caa02ec050886502fa002c00e80190022005c009801b00430d741de816f00fa01fa00dc2fb1c263aac72a80a11f9e002405d8865187a167408488768033003450f810f06c600dc00d83bd01ea00ea009c021003a004400b856f004e00fc06980bb002605f40178c3d0b3a0064267802c80330bec00c887710fa1ae411a402f82fa15bc06982fb04fa115c5b6835f0cc6311c016801910e621e443b887d10c215d430e8fc6805b0bec0168e0b11ca25fc2ba898280330bec01780a11d46022c00c8e72805f0bec7298e4f1c5a1ae400cc19111c9004e00e856f004e00fc05d80210022034c17d801700121da4009891710ca09f45b6890d011600b40508a831ca6187448940138042007400882fb002e0024000803f05e22f2c46c8917110a00b4009801910ca1ecc482402d8d723842015c01d007e00740138017017a1d840124027877a2e02012c00905f6035447340218ad608f401080250f2e19da012c0010fca0d0a010c56b003a097c01f8231046e08fc11e861b00220bec00b800900160084012800102fa0d0c01b845716a2241c4868865023a0f04381816907ae22140af8057122e123c45d84cb0a020374366845c804b002c17d867711be218408d81cb04ee078446d88d7009609bc71740218ad6007412f803f046208dc11f823d044a0bec00b818f0cee1e8408d81cb20ee14f40f0859d00420094319866508ae2d441e082dd0e76086406a813701a10096013818f00160bec029889312aa009443c4027831e002c17d864b0aea014c43b8953112200960258baa8043002417d87811ee9007617b801705f600447ca801d0002009401082aa804b000422282f705f63e54745800917ca3e4c35c89170556089437e82c1029a072c41281e703ca1e2c4bf887d01f2272a00ec2f7002e0bec0088f951d16115c1db83c1004a) (q (ReplayFast.packedGroup 4 0xc462781e7072a0e4c2d285d709ce003a001c01700020be417d80051c86001c0218e971f56000c0d880611c010046005804c8007005c17b82f905f600047c0800b0a46000c0038009000a390c7d581b110c6011c58580310c4e0fbc29d85410505001e0048005002e0bdc17c82fb00023e04005881d03ca00440018007008602f414f86f50a7614cc1908fab10a215442b080310722193c3c281d917aa14d40f64011802e0bec17c80010016002400281e51c860bdc7c08fab036200442918fa90baa1ba2008c017000a002c004881d072a16941c98c2d0a76003e29984c8801b00140de4009802e000417c82fb1f56005c00082f905f6001472180091e9206d408b4005802e0bdc17c82fb00023e04004800d1f56001400780290aa2207c1b783ef0021003e0028001002e0be417d82f71f0200347d5800f00120f942cf801181d22442002c001002e0be417d82f71f020034007800b0022169401483e3000a29ca008c001002e0be417d82f71f02003402080111746207a008c00105f60be400b8fb105ee3e040068fab0a7615442b0855f00523eb43568fa90cc61f62006c01705ee0be417d80011f020024005800d0a3e076c1db8fab0aa216948258fb1102609cc3af88090b8601e42e3805900ea00c448a829720e9003600b800105f6) (ReplayFast.packedGroup 1 0x7fe800d002e000417c82fb000a390c00380111616000c00b800105f20bec0028e43000e0044004800b1f56)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33101 : (runProg 6 (evenMask 217) (s33101,get4 s33101 0) p33101).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 44] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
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
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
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
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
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
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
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
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h2 h3 h9 h13 h21 h50 h51 h55 h57 h67 h74 h77 h82 h83 h85 h101 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u21 (R u13 (R u1 Z211 1) 13) 21)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s33101 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17),Z3813,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17)⟩,⟨Z1283,Z5036,Z1283,Z1283⟩,⟨Z2113,Z5742,Z2113,Z2113⟩,⟨Z2984,Z6849,Z2984,Z2984⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4055,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1519,Z5190,Z1519,Z1519⟩,⟨Z2239,Z5994,Z2239,Z2239⟩,⟨Z3139,Z7122,Z3139,Z3139⟩⟩,⟨⟨(R Z562 u67 67),Z4371,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R Z1734 u2 2),Z5417,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u48 Z2407 48),(R Z6228 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3357,(R Z7317 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u83 Z971 83),Z4723,(R u83 Z971 83),(R u83 Z971 83)⟩,⟨Z1870,Z5548,Z1870,Z1870⟩,⟨(R (R Z2652 u50 50) u51 51),Z6562,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3616,Z7734,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z178,Z3850,Z178,Z178⟩,⟨(R (R Z1358 u74 74) u82 82),Z5075,(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,⟨Z2146,Z5778,Z2146,Z2146⟩,⟨Z3009,(R Z6908 u74 74),Z3009,Z3009⟩⟩,⟨⟨Z354,Z4143,Z354,Z354⟩,⟨(R u96 Z1558 96),Z5242,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2274 112),(R Z6046 u82 82),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3181,Z7144,Z3181,Z3181⟩⟩,⟨⟨(R u13 Z621 13),Z4455,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R Z1761 u97 97),Z5438,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u48 Z2461 48),Z6284,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3418,Z7369,Z3418,Z3418⟩⟩,⟨⟨(R u21 Z1044 21),Z4769,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1945 u37 37),Z5597,(R Z1945 u37 37),(R Z1945 u37 37)⟩,⟨Z2679,Z6630,Z2679,Z2679⟩,⟨Z3658,(R Z7762 u118 118),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3872,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1409,Z5111,Z1409,Z1409⟩,⟨(R Z2187 u74 74),Z5830,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3047,Z7000,Z3047,Z3047⟩⟩,⟨⟨Z405,Z4211,Z405,Z405⟩,⟨(R u96 Z1603 96),Z5299,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u101 Z2332 101),Z6126,(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨(R Z3258 u119 119),(R (R Z7208 u74 74) u82 82),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z724,Z4539,Z724,Z724⟩,⟨(R (R Z1814 u67 67) u97 97),Z5469,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u112 Z2481 112),(R Z6392 u82 82),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3458,(R (R Z7526 u82 82) u118 118),Z3458,Z3458⟩⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z4848,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R u101 Z2014 101),Z5659,(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),(R Z6682 u118 118),(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩,⟨Z3708,Z7796,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z289,Z3987,Z289,Z289⟩,⟨(R u96 Z1457 96),Z5142,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2217,Z5869,Z2217,Z2217⟩,⟨Z3101,(R Z7044 u74 74),Z3101,Z3101⟩⟩,⟨⟨Z531,Z4299,Z531,Z531⟩,⟨(R u96 Z1648 96),Z5353,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2375 112),(R Z6190 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3319,(R Z7258 u74 74),Z3319,Z3319⟩⟩,⟨⟨Z777,Z4639,Z777,Z777⟩,⟨Z1847,Z5503,Z1847,Z1847⟩,⟨(R u113 Z2556 113),Z6530,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3521,Z7688,Z3521,Z3521⟩⟩,⟨⟨(R u96 Z1229 96),Z4948,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2058 112),Z5707,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2928 113),(R (R Z6759 u74 74) u118 118),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z3820,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R Z1304 u81 81),Z5060,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2121,Z5746,Z2121,Z2121⟩,⟨Z2990,Z6854,Z2990,Z2990⟩⟩,⟨⟨Z334,Z4075,Z334,Z334⟩,⟨(R u32 Z1523 32),Z5203,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2243 48),Z6008,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3153,Z7128,Z3153,Z3153⟩⟩,⟨⟨Z567,Z4391,Z567,Z567⟩,⟨Z1749,Z5423,Z1749,Z1749⟩,⟨(R u48 Z2411 48),(R Z6240 u82 82),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3380,(R Z7348 u118 118),Z3380,Z3380⟩⟩,⟨⟨(R u83 (R (R Z985 u67 67) u81 81) 83),Z4737,(R u83 (R (R Z985 u67 67) u81 81) 83),(R u83 (R (R Z985 u67 67) u81 81) 83)⟩,⟨(R u101 Z1905 101),Z5564,(R u101 Z1905 101),(R u101 Z1905 101)⟩,⟨Z2665,Z6573,Z2665,Z2665⟩,⟨Z3620,Z7739,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z182,Z3855,Z182,Z182⟩,⟨(R Z1381 u19 19),Z5087,(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨Z2162,Z5788,Z2162,Z2162⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6949 u82 82),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z366,Z4159,Z366,Z366⟩,⟨(R u32 Z1573 32),Z5257,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2281 112),Z6063,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3191,Z7156,Z3191,Z3191⟩⟩,⟨⟨(R u13 (R (R Z643 u5 5) u9 9) 13),Z4471,(R u13 (R (R Z643 u5 5) u9 9) 13),(R u13 (R (R Z643 u5 5) u9 9) 13)⟩,⟨Z1770,Z5442,Z1770,Z1770⟩,⟨(R u48 Z2466 48),(R Z6358 u82 82),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3433,(R Z7383 u118 118),Z3433,Z3433⟩⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4799,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R u101 Z1951 101),Z5604,(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨Z2749,Z6644,Z2749,Z2749⟩,⟨Z3679,Z7776,Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z262,Z3876,Z262,Z262⟩,⟨(R u32 Z1426 32),Z5120,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2193,Z5840,Z2193,Z2193⟩,⟨Z3051,Z7006,Z3051,Z3051⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z4227,(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨(R u96 Z1607 96),Z5306,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z2344 u77 77),Z6142,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨(R Z3262 u119 119),(R Z7238 u74 74),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R u13 Z738 13),Z4559,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨Z1821,Z5478,Z1821,Z1821⟩,⟨(R u112 Z2485 112),Z6494,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3465,(R Z7532 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u83 Z1191 83),Z4900,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z2030,Z5671,Z2030,Z2030⟩,⟨(R u55 Z2841 55),Z6704,(R u55 Z2841 55),(R u55 Z2841 55)⟩,⟨Z3716,Z7822,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z293,Z4007,Z293,Z293⟩,⟨(R u13 Z1478 13),Z5146,(R u13 Z1478 13),(R u13 Z1478 13)⟩,⟨Z2226,Z5874,Z2226,Z2226⟩,⟨Z3108,Z7058,Z3108,Z3108⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4319,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1652 96),Z5368,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2385 112),(R Z6195 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3324,(R Z7263 u74 74),Z3324,Z3324⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4671,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1852,Z5508,Z1852,Z1852⟩,⟨(R u113 (R u83 Z2605 83) 113),Z6535,(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩,⟨Z3528,Z7694,Z3528,Z3528⟩⟩,⟨⟨(R u96 Z1238 96),Z4969,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2067 112),Z5715,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2936 113),(R Z6796 u82 82),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨Z141,Z3825,Z141,Z141⟩,⟨Z1315,Z5065,Z1315,Z1315⟩,⟨(R Z2130 u97 97),Z5751,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2994,Z6867,Z2994,Z2994⟩⟩,⟨⟨Z341,Z4107,Z341,Z341⟩,⟨(R u32 Z1534 32),Z5213,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2253 48),Z6020,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3157,Z7134,Z3157,Z3157⟩⟩,⟨⟨Z588,Z4407,Z588,Z588⟩,⟨Z1753,Z5430,Z1753,Z1753⟩,⟨(R u112 Z2431 112),Z6260,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3388,(R Z7357 u118 118),Z3388,Z3388⟩⟩,⟨⟨Z1005,Z4754,Z1005,Z1005⟩,⟨(R u101 (R Z1918 u97 97) 101),Z5576,(R u101 (R Z1918 u97 97) 101),(R u101 (R Z1918 u97 97) 101)⟩,⟨Z2671,Z6578,Z2671,Z2671⟩,⟨Z3642,Z7751,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z186,Z3861,Z186,Z186⟩,⟨(R u83 Z1395 83),Z5095,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2168,Z5811,Z2168,Z2168⟩,⟨Z3034,(R Z6987 u118 118),Z3034,Z3034⟩⟩,⟨⟨Z379,Z4175,Z379,Z379⟩,⟨(R u32 Z1577 32),Z5266,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2295,Z6080,Z2295,Z2295⟩,⟨Z3207,(R Z7177 u74 74),Z3207,Z3207⟩⟩,⟨⟨(R u13 Z678 13),Z4507,(R u13 Z678 13),(R u13 Z678 13)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5456,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2473 112),(R Z6368 u82 82),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3439,(R Z7515 u82 82),Z3439,Z3439⟩⟩,⟨⟨(R u21 Z1105 21),Z4806,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1959 101),Z5624,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6656 u118 118),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3688,Z7781,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3880,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1440 96),Z5125,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2204,Z5852,Z2204,Z2204⟩,⟨Z3074,(R Z7017 u118 118),Z3074,Z3074⟩⟩,⟨⟨Z478,Z4243,Z478,Z478⟩,⟨(R u32 Z1633 32),Z5314,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2351 48),(R Z6152 u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7243 u74 74) u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z749,Z4603,Z749,Z749⟩,⟨Z1839,Z5487,Z1839,Z1839⟩,⟨(R u113 Z2507 113),Z6508,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3491,(R Z7537 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u32 Z1209 32),Z4908,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2039 48),Z5687,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2866,Z6724,Z2866,Z2866⟩,⟨Z3724,Z7831,Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z297,Z4023,Z297,Z297⟩,⟨(R u13 Z1485 13),Z5160,(R u13 Z1485 13),(R u13 Z1485 13)⟩,⟨Z2230,(R Z5962 u74 74),Z2230,Z2230⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7086 u82 82),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z544,Z4339,Z544,Z544⟩,⟨(R u96 Z1656 96),Z5389,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2389 112),(R Z6206 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3328,(R (R Z7278 u74 74) u118 118),Z3328,Z3328⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4691,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1857,Z5534,Z1857,Z1857⟩,⟨Z2628,Z6543,Z2628,Z2628⟩,⟨Z3559,Z7702,Z3559,Z3559⟩⟩,⟨⟨(R u96 Z1245 96),Z4988,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2074 112),Z5723,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2958,Z6832,Z2958,Z2958⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨Z161,Z3831,Z161,Z161⟩,⟨(R (R Z1354 u74 74) u82 82),Z5069,(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨(R Z2135 u97 97),Z5764,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z2998,Z6894,Z2998,Z2998⟩⟩,⟨⟨(R Z349 u67 67),Z4123,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1548 96),Z5224,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2260 48),Z6032,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3175,Z7139,Z3175,Z3175⟩⟩,⟨⟨(R Z613 u74 74),Z4427,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨Z1757,Z5434,Z1757,Z1757⟩,⟨(R u112 Z2435 112),Z6272,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3397,Z7363,Z3397,Z3397⟩⟩,⟨⟨(R u83 Z1022 83),Z4761,(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨(R u101 (R Z1923 u97 97) 101),Z5582,(R u101 (R Z1923 u97 97) 101),(R u101 (R Z1923 u97 97) 101)⟩,⟨Z2675,Z6590,Z2675,Z2675⟩,⟨Z3652,Z7757,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3866,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1402,Z5101,Z1402,Z1402⟩,⟨Z2183,Z5816,Z2183,Z2183⟩,⟨Z3042,Z6995,Z3042,Z3042⟩⟩,⟨⟨Z400,Z4195,Z400,Z400⟩,⟨(R u96 Z1599 96),Z5280,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2316 u37 37),Z6100,(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨(R u55 Z3222 55),(R (R Z7183 u74 74) u118 118),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z4523,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨Z1799,Z5460,Z1799,Z1799⟩,⟨(R u112 Z2477 112),(R Z6380 u82 82),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3452,(R Z7520 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4818,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u55 Z1996 55),Z5647,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u55 Z2796 55),Z6670,(R u55 Z2796 55),(R u55 Z2796 55)⟩,⟨Z3701,(R Z7788 u118 118),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z285,Z3886,Z285,Z285⟩,⟨(R u96 Z1450 96),Z5137,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2210,Z5862,Z2210,Z2210⟩,⟨Z3080,(R Z7028 u118 118),Z3080,Z3080⟩⟩,⟨⟨Z512,Z4259,Z512,Z512⟩,⟨(R u96 Z1644 96),Z5334,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2361 48),(R Z6170 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7252 u74 74) u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z772 u77 77),Z4619,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1843,Z5498,Z1843,Z1843⟩,⟨(R u113 Z2515 113),(R Z6516 u118 118),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3512,(R Z7549 u82 82),Z3512,Z3512⟩⟩,⟨⟨(R u32 Z1216 32),Z4932,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2047 48),Z5700,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2892 u118 118),(R (R Z6750 u74 74) u82 82),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3739⟩⟩,⟨⟨⟨Z308,Z4039,Z308,Z308⟩,⟨(R Z1515 u77 77),Z5184,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨Z2235,(R Z5974 u82 82),Z2235,Z2235⟩,⟨Z3133,(R Z7092 u82 82),Z3133,Z3133⟩⟩,⟨⟨Z551,Z4355,Z551,Z551⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5412,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2403 48),(R (R Z6214 u74 74) u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3337,(R Z7310 u82 82),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4707,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1864,Z5540,Z1864,Z1864⟩,⟨Z2648,(R Z6550 u118 118),Z2648,Z2648⟩,⟨Z3579,Z7717,Z3579,Z3579⟩⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5007,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5731,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6842,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3816,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1286,Z5053,Z1286,Z1286⟩,⟨Z2115,Z5743,Z2115,Z2115⟩,⟨Z2985,Z6850,Z2985,Z2985⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4063,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1520 32),Z5191,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2240,Z5996,Z2240,Z2240⟩,⟨Z3141,(R Z7123 u118 118),Z3141,Z3141⟩⟩,⟨⟨(R Z563 u67 67),Z4379,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R (R Z1735 u2 2) u50 50),Z5418,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u48 Z2408 48),(R Z6230 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3359,Z7343,Z3359,Z3359⟩⟩,⟨⟨(R u83 Z980 83),Z4727,(R u83 Z980 83),(R u83 Z980 83)⟩,⟨(R u101 Z1899 101),Z5550,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2659,Z6564,Z2659,Z2659⟩,⟨Z3617,Z7735,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z179,Z3852,Z179,Z179⟩,⟨(R (R Z1359 u74 74) u82 82),Z5077,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2156,Z5784,Z2156,Z2156⟩,⟨Z3018,(R (R Z6912 u74 74) u118 118),Z3018,Z3018⟩⟩,⟨⟨Z356,Z4147,Z356,Z356⟩,⟨(R u96 Z1559 96),Z5243,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2275 112),(R Z6048 u82 82),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3182,Z7152,Z3182,Z3182⟩⟩,⟨⟨(R u13 Z622 13),Z4459,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R Z1762 u97 97),Z5439,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u48 Z2462 48),Z6288,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3420,Z7377,Z3420,Z3420⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4775,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R Z1946 u37 37),Z5598,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨Z2680,Z6632,Z2680,Z2680⟩,⟨Z3660,Z7766,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3873,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u32 Z1419 32),Z5114,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2188 u74 74),Z5831,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3048,Z7002,Z3048,Z3048⟩⟩,⟨⟨(R u65 Z446 65),Z4215,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 Z1604 96),Z5303,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2333,Z6130,Z2333,Z2333⟩,⟨(R Z3259 u119 119),(R (R Z7209 u74 74) u82 82),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R u13 Z735 13),Z4543,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨(R (R Z1815 u67 67) u97 97),Z5473,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u112 Z2482 112),(R Z6396 u82 82),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3460,(R Z7528 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z4854,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨(R u101 Z2016 101),Z5661,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),(R Z6684 u118 118),(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩,⟨Z3710,(R Z7818 u118 118),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z290,Z3991,Z290,Z290⟩,⟨(R u96 Z1458 96),Z5143,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2218,Z5870,Z2218,Z2218⟩,⟨Z3103,(R Z7046 u74 74),Z3103,Z3103⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4303,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1649 96),Z5359,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2376 112),(R Z6192 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3320,(R Z7259 u74 74),Z3320,Z3320⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4643,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1848,Z5504,Z1848,Z1848⟩,⟨(R (R Z2574 u82 82) u118 118),Z6532,(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,⟨Z3522,Z7690,Z3522,Z3522⟩⟩,⟨⟨(R u96 Z1232 96),Z4953,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2061 112),Z5709,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2930 113),(R Z6761 u74 74),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3821,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1305 u81 81),Z5061,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z2122,Z5747,Z2122,Z2122⟩,⟨Z2991,Z6863,Z2991,Z2991⟩⟩,⟨⟨Z335,Z4079,Z335,Z335⟩,⟨(R u32 Z1531 32),Z5208,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2247 48),(R Z6010 u118 118),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3154,Z7130,Z3154,Z3154⟩⟩,⟨⟨Z573,Z4395,Z573,Z573⟩,⟨Z1750,Z5426,Z1750,Z1750⟩,⟨(R u112 Z2428 112),Z6250,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3382,Z7353,Z3382,Z3382⟩⟩,⟨⟨(R u83 (R (R Z986 u67 67) u81 81) 83),Z4744,(R u83 (R (R Z986 u67 67) u81 81) 83),(R u83 (R (R Z986 u67 67) u81 81) 83)⟩,⟨(R u101 Z1906 101),Z5565,(R u101 Z1906 101),(R u101 Z1906 101)⟩,⟨Z2668,Z6574,Z2668,Z2668⟩,⟨Z3632,Z7740,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z183,Z3858,Z183,Z183⟩,⟨Z1383,Z5088,Z1383,Z1383⟩,⟨Z2164,Z5794,Z2164,Z2164⟩,⟨Z3028,(R Z6950 u82 82),Z3028,Z3028⟩⟩,⟨⟨Z375,Z4163,Z375,Z375⟩,⟨(R u32 Z1574 32),Z5263,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2285 112),Z6066,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3194,Z7157,Z3194,Z3194⟩⟩,⟨⟨(R u13 (R (R Z644 u5 5) u9 9) 13),Z4483,(R u13 (R (R Z644 u5 5) u9 9) 13),(R u13 (R (R Z644 u5 5) u9 9) 13)⟩,⟨(R Z1786 u51 51),Z5453,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u48 Z2467 48),(R Z6360 u82 82),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3434,(R Z7389 u118 118),Z3434,Z3434⟩⟩,⟨⟨Z1095,Z4800,Z1095,Z1095⟩,⟨(R u101 Z1954 101),Z5607,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨Z2750,Z6648,Z2750,Z2750⟩,⟨Z3680,(R Z7777 u118 118),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z263,Z3877,Z263,Z263⟩,⟨(R u32 Z1430 32),Z5122,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2201,Z5847,Z2201,Z2201⟩,⟨Z3052,Z7007,Z3052,Z3052⟩⟩,⟨⟨Z471,Z4231,Z471,Z471⟩,⟨(R u96 Z1608 96),Z5308,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2348,Z6144,Z2348,Z2348⟩,⟨Z3264,(R Z7239 u74 74),Z3264,Z3264⟩⟩,⟨⟨(R u13 Z739 13),Z4575,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨Z1822,Z5480,Z1822,Z1822⟩,⟨(R u112 Z2487 112),Z6496,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3467,(R Z7533 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z4903,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u48 Z2032 48),Z5679,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u55 Z2843 55),Z6708,(R u55 Z2843 55),(R u55 Z2843 55)⟩,⟨Z3718,(R Z7824 u118 118),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z294,Z4011,Z294,Z294⟩,⟨(R u21 (R u13 Z1480 13) 21),Z5147,(R u21 (R u13 Z1480 13) 21),(R u21 (R u13 Z1480 13) 21)⟩,⟨Z2227,(R Z5887 u74 74),Z2227,Z2227⟩,⟨Z3109,Z7061,Z3109,Z3109⟩⟩,⟨⟨Z539,Z4327,Z539,Z539⟩,⟨(R u96 Z1653 96),Z5369,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2386 112),(R Z6196 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3325,(R Z7264 u74 74),Z3325,Z3325⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4675,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1853,Z5514,Z1853,Z1853⟩,⟨(R u113 Z2615 113),Z6536,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3553,Z7696,Z3553,Z3553⟩⟩,⟨⟨(R u96 Z1241 96),Z4980,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2070 112),Z5716,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2937 113),(R Z6797 u82 82),(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨Z158,Z3827,Z158,Z158⟩,⟨Z1316,Z5066,Z1316,Z1316⟩,⟨(R Z2131 u97 97),Z5752,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2995,Z6868,Z2995,Z2995⟩⟩,⟨⟨Z346,Z4111,Z346,Z346⟩,⟨(R u32 Z1535 32),Z5217,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2254 48),Z6024,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3158,Z7135,Z3158,Z3158⟩⟩,⟨⟨Z590,Z4411,Z590,Z590⟩,⟨Z1754,Z5431,Z1754,Z1754⟩,⟨(R u112 Z2432 112),Z6266,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3393,Z7359,Z3393,Z3393⟩⟩,⟨⟨(R Z1014 u19 19),Z4755,(R Z1014 u19 19),(R Z1014 u19 19)⟩,⟨(R u101 (R Z1919 u97 97) 101),Z5577,(R u101 (R Z1919 u97 97) 101),(R u101 (R Z1919 u97 97) 101)⟩,⟨Z2672,Z6580,Z2672,Z2672⟩,⟨Z3644,Z7752,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z187,Z3862,Z187,Z187⟩,⟨(R u83 Z1397 83),Z5097,(R u83 Z1397 83),(R u83 Z1397 83)⟩,⟨Z2170,Z5813,Z2170,Z2170⟩,⟨Z3035,Z6991,Z3035,Z3035⟩⟩,⟨⟨Z380,Z4179,Z380,Z380⟩,⟨(R u32 Z1578 32),Z5267,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u13 Z2305 13),(R Z6084 u118 118),(R u13 Z2305 13),(R u13 Z2305 13)⟩,⟨(R Z3208 u118 118),(R Z7178 u74 74),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u13 Z680 13),Z4511,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5457,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2474 112),(R Z6374 u82 82),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3445,(R Z7516 u82 82),Z3445,Z3445⟩⟩,⟨⟨Z1113,Z4812,Z1113,Z1113⟩,⟨Z1963,Z5635,Z1963,Z1963⟩,⟨(R (R Z2757 u50 50) u53 53),Z6662,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3691,(R Z7782 u118 118),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3881,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1444 96),Z5126,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2205,Z5857,Z2205,Z2205⟩,⟨Z3075,Z7020,Z3075,Z3075⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4247,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1636 32),Z5316,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2352 48),Z6160,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7248 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z767,Z4607,Z767,Z767⟩,⟨Z1840,Z5491,Z1840,Z1840⟩,⟨(R u113 Z2508 113),Z6510,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3493,(R Z7538 u82 82),Z3493,Z3493⟩⟩,⟨⟨(R u32 Z1210 32),Z4910,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2041 48),Z5692,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2887 u118 118) u119 119),Z6737,(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩,⟨Z3733,Z7832,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z298,Z4027,Z298,Z298⟩,⟨(R u21 (R u13 Z1486 13) 21),Z5164,(R u21 (R u13 Z1486 13) 21),(R u21 (R u13 Z1486 13) 21)⟩,⟨Z2231,(R Z5963 u74 74),Z2231,Z2231⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7088 u82 82),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z545,Z4343,Z545,Z545⟩,⟨(R u96 Z1657 96),Z5404,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2390 112),(R Z6208 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3331,(R Z7280 u74 74),Z3331,Z3331⟩⟩,⟨⟨Z894,Z4695,Z894,Z894⟩,⟨Z1858,Z5537,Z1858,Z1858⟩,⟨Z2645,Z6544,Z2645,Z2645⟩,⟨Z3560,Z7704,Z3560,Z3560⟩⟩,⟨⟨(R u96 Z1247 96),Z4989,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2076 112),Z5727,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2959,Z6836,Z2959,Z2959⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3847,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R Z1355 u82 82),Z5070,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2136,Z5767,Z2136,Z2136⟩,⟨Z2999,(R Z6896 u118 118),Z2999,Z2999⟩⟩,⟨⟨(R Z351 u67 67),Z4131,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1549 96),Z5231,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2261 48),(R Z6036 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3176,(R Z7140 u118 118),Z3176,Z3176⟩⟩,⟨⟨(R Z614 u74 74),Z4435,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1758,Z5435,Z1758,Z1758⟩,⟨(R u112 Z2436 112),(R Z6274 u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3399,(R Z7365 u118 118),Z3399,Z3399⟩⟩,⟨⟨(R u83 Z1023 83),Z4763,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z1924,Z5583,Z1924,Z1924⟩,⟨Z2676,Z6592,Z2676,Z2676⟩,⟨Z3653,Z7758,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3868,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u83 Z1403 83),Z5104,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨(R Z2184 u74 74),Z5824,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3043,(R Z6996 u118 118),Z3043,Z3043⟩⟩,⟨⟨Z401,Z4199,Z401,Z401⟩,⟨(R u96 Z1600 96),Z5292,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u101 Z2326 101),(R Z6102 u74 74),(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨(R u55 Z3225 55),(R (R Z7204 u74 74) u82 82),(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4527,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨Z1808,Z5461,Z1808,Z1808⟩,⟨(R u112 Z2478 112),(R (R Z6382 u82 82) u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3454,(R Z7522 u82 82),Z3454,Z3454⟩⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z4822,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R Z1999 u37 37),Z5649,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨(R u55 Z2797 55),Z6672,(R u55 Z2797 55),(R u55 Z2797 55)⟩,⟨Z3703,(R Z7789 u118 118),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z286,Z3975,Z286,Z286⟩,⟨(R u96 Z1451 96),Z5138,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2211,Z5864,Z2211,Z2211⟩,⟨Z3086,(R (R Z7039 u74 74) u82 82),Z3086,Z3086⟩⟩,⟨⟨Z518,Z4271,Z518,Z518⟩,⟨(R u96 Z1645 96),Z5336,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2362 48),(R Z6172 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7254 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z773 u77 77),Z4627,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1844,Z5499,Z1844,Z1844⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6522,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3514,(R Z7551 u82 82),Z3514,Z3514⟩⟩,⟨⟨(R u32 Z1218 32),Z4933,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2048 48),Z5702,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2921 113),(R Z6753 u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3756⟩⟩,⟨⟨⟨Z309,Z4043,Z309,Z309⟩,⟨(R (R Z1516 u77 77) u85 85),Z5185,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2236,Z5986,Z2236,Z2236⟩,⟨Z3134,Z7118,Z3134,Z3134⟩⟩,⟨⟨Z557,Z4359,Z557,Z557⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5413,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2404 48),(R (R Z6216 u74 74) u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3339,(R Z7311 u82 82),Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4711,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1865,Z5541,Z1865,Z1865⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6552 u118 118),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3613,Z7720,Z3613,Z3613⟩⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5008,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5733,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6843 u118 118),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3817,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1292,Z5056,Z1292,Z1292⟩,⟨Z2116,Z5744,Z2116,Z2116⟩,⟨Z2988,(R Z6851 u118 118),Z2988,Z2988⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4067,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1521 32),Z5192,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2241,Z6002,Z2241,Z2241⟩,⟨Z3147,Z7125,Z3147,Z3147⟩⟩,⟨⟨(R Z564 u67 67),Z4383,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R (R Z1736 u2 2) u50 50),Z5420,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u48 Z2409 48),(R Z6232 u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3375,Z7344,Z3375,Z3375⟩⟩,⟨⟨(R u83 (R (R Z983 u67 67) u81 81) 83),Z4731,(R u83 (R (R Z983 u67 67) u81 81) 83),(R u83 (R (R Z983 u67 67) u81 81) 83)⟩,⟨(R u101 Z1900 101),Z5560,(R u101 Z1900 101),(R u101 Z1900 101)⟩,⟨Z2662,Z6566,Z2662,Z2662⟩,⟨Z3618,(R Z7736 u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z180,Z3853,Z180,Z180⟩,⟨Z1360,Z5083,Z1360,Z1360⟩,⟨Z2157,Z5785,Z2157,Z2157⟩,⟨(R (R Z3020 u51 51) u57 57),Z6923,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z359,Z4151,Z359,Z359⟩,⟨(R u96 Z1560 96),Z5245,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2279 112),Z6058,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3184,(R Z7153 u118 118),Z3184,Z3184⟩⟩,⟨⟨(R u13 Z628 13),Z4463,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R Z1763 u97 97),Z5440,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u48 Z2463 48),Z6290,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3424,(R Z7378 u118 118),Z3424,Z3424⟩⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4779,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1948 u37 37),Z5601,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨(R u113 (R u101 Z2724 101) 113),(R Z6636 u118 118),(R u113 (R u101 Z2724 101) 113),(R u113 (R u101 Z2724 101) 113)⟩,⟨Z3672,Z7767,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z247,Z3874,Z247,Z247⟩,⟨(R u32 Z1420 32),Z5116,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2189,Z5834,Z2189,Z2189⟩,⟨Z3049,Z7003,Z3049,Z3049⟩⟩,⟨⟨(R u65 Z447 65),Z4219,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1605 96),Z5304,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u101 Z2335 101),Z6134,(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨Z3260,(R (R (R Z7210 u74 74) u82 82) u118 118),Z3260,Z3260⟩⟩,⟨⟨(R u13 Z736 13),Z4547,(R u13 Z736 13),(R u13 Z736 13)⟩,⟨(R (R Z1817 u67 67) u97 97),Z5476,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u112 Z2483 112),(R Z6398 u82 82),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3462,(R Z7529 u82 82),Z3462,Z3462⟩⟩,⟨⟨Z1148,Z4868,Z1148,Z1148⟩,⟨(R u101 Z2018 101),Z5668,(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),(R Z6686 u118 118),(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩,⟨Z3712,Z7820,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z291,Z3995,Z291,Z291⟩,⟨Z1466,Z5144,Z1466,Z1466⟩,⟨Z2223,Z5871,Z2223,Z2223⟩,⟨Z3104,(R (R Z7048 u74 74) u118 118),Z3104,Z3104⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4311,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1650 96),Z5360,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2377 112),(R Z6193 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3321,(R (R Z7260 u74 74) u118 118),Z3321,Z3321⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4647,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1850,Z5505,Z1850,Z1850⟩,⟨(R u113 Z2603 113),Z6533,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3524,Z7691,Z3524,Z3524⟩⟩,⟨⟨(R u96 Z1235 96),Z4955,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2064 112),Z5712,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2933 113),(R Z6774 u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3823,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1306 u81 81),Z5063,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2125,Z5748,Z2125,Z2125⟩,⟨Z2992,(R Z6864 u118 118),Z2992,Z2992⟩⟩,⟨⟨Z336,Z4091,Z336,Z336⟩,⟨(R u32 Z1532 32),Z5209,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2248 48),(R Z6012 u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3155,Z7131,Z3155,Z3155⟩⟩,⟨⟨Z574,Z4399,Z574,Z574⟩,⟨Z1751,Z5427,Z1751,Z1751⟩,⟨(R u112 Z2429 112),Z6254,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3384,Z7355,Z3384,Z3384⟩⟩,⟨⟨(R u83 (R (R Z988 u67 67) u81 81) 83),Z4751,(R u83 (R (R Z988 u67 67) u81 81) 83),(R u83 (R (R Z988 u67 67) u81 81) 83)⟩,⟨(R u101 Z1911 101),Z5573,(R u101 Z1911 101),(R u101 Z1911 101)⟩,⟨Z2669,Z6575,Z2669,Z2669⟩,⟨Z3639,Z7748,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z184,Z3859,Z184,Z184⟩,⟨(R Z1385 u19 19),Z5089,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨Z2165,Z5807,Z2165,Z2165⟩,⟨Z3031,(R Z6952 u82 82),Z3031,Z3031⟩⟩,⟨⟨Z377,Z4167,Z377,Z377⟩,⟨(R u32 Z1575 32),Z5264,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2286 112),Z6074,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3205 u118 118),(R Z7164 u118 118),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z671,Z4487,Z671,Z671⟩,⟨(R Z1787 u3 3),Z5454,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u48 Z2471 48),(R Z6362 u82 82),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3436,(R Z7512 u82 82),Z3436,Z3436⟩⟩,⟨⟨(R u21 Z1101 21),Z4802,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z1955 101),Z5610,(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨Z2754,Z6652,Z2754,Z2754⟩,⟨Z3683,Z7779,Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z267,Z3878,Z267,Z267⟩,⟨(R u32 Z1431 32),Z5123,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2202,Z5848,Z2202,Z2202⟩,⟨Z3054,Z7008,Z3054,Z3054⟩⟩,⟨⟨Z472,Z4235,Z472,Z472⟩,⟨(R u32 Z1628 32),Z5309,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2349 48),Z6148,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7241 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u13 Z740 13),Z4579,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨Z1828,Z5484,Z1828,Z1828⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z6498,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3488,(R (R Z7534 u82 82) u118 118),Z3488,Z3488⟩⟩,⟨⟨(R u32 Z1203 32),Z4904,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2035 48),Z5681,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2852,Z6710,Z2852,Z2852⟩,⟨Z3719,(R Z7825 u118 118),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z295,Z4015,Z295,Z295⟩,⟨(R u21 (R u13 Z1483 13) 21),Z5152,(R u21 (R u13 Z1483 13) 21),(R u21 (R u13 Z1483 13) 21)⟩,⟨Z2228,(R Z5934 u118 118),Z2228,Z2228⟩,⟨Z3115,(R Z7084 u82 82),Z3115,Z3115⟩⟩,⟨⟨Z541,Z4331,Z541,Z541⟩,⟨(R u96 Z1654 96),Z5372,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2387 112),(R Z6198 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3326,(R Z7272 u74 74),Z3326,Z3326⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4679,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1854,Z5526,Z1854,Z1854⟩,⟨(R u113 (R u83 Z2616 83) 113),Z6541,(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩,⟨Z3555,Z7698,Z3555,Z3555⟩⟩,⟨⟨(R u96 Z1242 96),Z4984,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2071 112),Z5720,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2939 113),(R Z6799 u82 82),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨Z159,Z3828,Z159,Z159⟩,⟨Z1317,Z5067,Z1317,Z1317⟩,⟨(R Z2133 u97 97),Z5757,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2996,(R Z6887 u82 82),Z2996,Z2996⟩⟩,⟨⟨(R Z347 u67 67),Z4115,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1546 96),Z5218,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2255 48),Z6026,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3163,Z7136,Z3163,Z3163⟩⟩,⟨⟨Z591,Z4415,Z591,Z591⟩,⟨Z1755,Z5432,Z1755,Z1755⟩,⟨(R u112 Z2433 112),Z6268,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3394,Z7360,Z3394,Z3394⟩⟩,⟨⟨Z1015,Z4757,Z1015,Z1015⟩,⟨(R u101 (R Z1920 u97 97) 101),Z5580,(R u101 (R Z1920 u97 97) 101),(R u101 (R Z1920 u97 97) 101)⟩,⟨Z2673,(R Z6582 u118 118),Z2673,Z2673⟩,⟨Z3645,Z7753,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3863,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u83 Z1400 83),Z5098,(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨Z2176,Z5814,Z2176,Z2176⟩,⟨Z3037,Z6992,Z3037,Z3037⟩⟩,⟨⟨Z382,Z4183,Z382,Z382⟩,⟨(R u32 Z1580 32),Z5272,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u13 Z2311 13),Z6090,(R u13 Z2311 13),(R u13 Z2311 13)⟩,⟨(R Z3210 u118 118),(R Z7179 u74 74),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z697,Z4515,Z697,Z697⟩,⟨Z1796,Z5458,Z1796,Z1796⟩,⟨(R u112 Z2475 112),(R Z6376 u82 82),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3446,(R (R Z7517 u82 82) u118 118),Z3446,Z3446⟩⟩,⟨⟨Z1114,Z4816,Z1114,Z1114⟩,⟨(R Z1976 u118 118),Z5636,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R Z2759 u50 50) u53 53),Z6664,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3697,Z7784,Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z283,Z3883,Z283,Z283⟩,⟨(R u96 Z1445 96),Z5127,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2208,Z5859,Z2208,Z2208⟩,⟨Z3077,Z7021,Z3077,Z3077⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4251,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1642 32),Z5329,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2359 48),Z6164,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7250 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z768,Z4611,Z768,Z768⟩,⟨Z1841,Z5492,Z1841,Z1841⟩,⟨(R u113 Z2511 113),Z6512,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3495,(R Z7546 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u32 Z1212 32),Z4916,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2044 48),Z5694,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2888 u118 118) u119 119),Z6738,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩,⟨Z3735,(R Z7834 u118 118),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z299,Z4031,Z299,Z299⟩,⟨(R (R Z1513 u77 77) u85 85),Z5173,(R (R Z1513 u77 77) u85 85),(R (R Z1513 u77 77) u85 85)⟩,⟨Z2232,(R Z5964 u74 74),Z2232,Z2232⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7089 u82 82),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z548,Z4347,Z548,Z548⟩,⟨(R u96 Z1658 96),Z5405,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2401,(R Z6210 u74 74),Z2401,Z2401⟩,⟨Z3333,(R (R Z7284 u74 74) u118 118),Z3333,Z3333⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4699,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1859,Z5538,Z1859,Z1859⟩,⟨Z2646,Z6546,Z2646,Z2646⟩,⟨Z3561,Z7712,Z3561,Z3561⟩⟩,⟨⟨Z1254,Z5001,Z1254,Z1254⟩,⟨Z2083,Z5728,Z2083,Z2083⟩,⟨Z2962,Z6839,Z2962,Z2962⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3848,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1356 u74 74),Z5071,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2144,Z5775,Z2144,Z2144⟩,⟨Z3005,(R (R Z6903 u74 74) u82 82),Z3005,Z3005⟩⟩,⟨⟨(R Z352 u67 67),Z4135,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1556 96),Z5236,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2269 112),Z6038,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3179,Z7142,Z3179,Z3179⟩⟩,⟨⟨Z616,Z4439,Z616,Z616⟩,⟨(R Z1759 u97 97),Z5436,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2437 112),(R Z6276 u118 118),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3412,Z7367,Z3412,Z3412⟩⟩,⟨⟨(R u83 Z1025 83),Z4767,(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨Z1937,Z5585,Z1937,Z1937⟩,⟨Z2677,Z6596,Z2677,Z2677⟩,⟨Z3654,(R Z7760 u118 118),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3869,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u83 Z1404 83),Z5106,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R Z2185 u74 74),Z5825,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3044,Z6998,Z3044,Z3044⟩⟩,⟨⟨Z403,Z4203,Z403,Z403⟩,⟨(R u96 Z1601 96),Z5293,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2327,(R Z6104 u74 74),Z2327,Z2327⟩,⟨(R u55 Z3228 55),(R (R Z7205 u74 74) u82 82),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨(R Z721 u77 77),Z4531,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R Z1812 u97 97),Z5462,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2479 112),(R (R Z6384 u82 82) u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3455,(R Z7524 u82 82),Z3455,Z3455⟩⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z4825,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R u101 Z2004 101),Z5652,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨(R u55 Z2807 55),(R Z6678 u118 118),(R u55 Z2807 55),(R u55 Z2807 55)⟩,⟨Z3704,(R Z7790 u118 118),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z287,Z3979,Z287,Z287⟩,⟨(R u96 Z1452 96),Z5139,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2212,Z5865,Z2212,Z2212⟩,⟨Z3092,(R Z7042 u74 74),Z3092,Z3092⟩⟩,⟨⟨Z519,Z4275,Z519,Z519⟩,⟨(R u96 Z1646 96),Z5337,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2363 48),(R (R Z6178 u74 74) u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3317,(R Z7255 u74 74),Z3317,Z3317⟩⟩,⟨⟨(R Z774 u77 77),Z4631,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1845,Z5501,Z1845,Z1845⟩,⟨(R u113 Z2550 113),Z6524,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3517,(R Z7554 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u32 Z1219 32),Z4938,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2050 48),Z5704,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2924 113),(R Z6754 u74 74),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3758⟩⟩,⟨⟨⟨Z310,Z4047,Z310,Z310⟩,⟨(R (R Z1517 u77 77) u85 85),Z5186,(R (R Z1517 u77 77) u85 85),(R (R Z1517 u77 77) u85 85)⟩,⟨Z2237,Z5990,Z2237,Z2237⟩,⟨Z3137,Z7119,Z3137,Z3137⟩⟩,⟨⟨(R Z559 u67 67),Z4363,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1712,Z5414,Z1712,Z1712⟩,⟨(R u48 Z2405 48),(R Z6222 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3341,(R Z7313 u82 82),Z3341,Z3341⟩⟩,⟨⟨(R u83 Z967 83),Z4715,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1866,Z5543,Z1866,Z1866⟩,⟨(R (R Z2650 u50 50) u51 51),Z6558,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3614,(R Z7724 u118 118),Z3614,Z3614⟩⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5028,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2110,Z5734,Z2110,Z2110⟩,⟨Z2978,Z6845,Z2978,Z2978⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3818,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1302 u81 81),Z5058,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2119,Z5745,Z2119,Z2119⟩,⟨Z2989,Z6853,Z2989,Z2989⟩⟩,⟨⟨Z328,Z4071,Z328,Z328⟩,⟨(R u32 Z1522 32),Z5195,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2242,Z6006,Z2242,Z2242⟩,⟨Z3152,Z7126,Z3152,Z3152⟩⟩,⟨⟨Z565,Z4387,Z565,Z565⟩,⟨(R (R Z1737 u2 2) u50 50),Z5422,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u48 Z2410 48),(R Z6238 u82 82),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3378,Z7347,Z3378,Z3378⟩⟩,⟨⟨(R u83 (R Z984 u81 81) 83),Z4736,(R u83 (R Z984 u81 81) 83),(R u83 (R Z984 u81 81) 83)⟩,⟨(R u101 Z1901 101),Z5562,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2664,Z6568,Z2664,Z2664⟩,⟨Z3619,Z7738,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z181,Z3854,Z181,Z181⟩,⟨Z1376,Z5084,Z1376,Z1376⟩,⟨Z2158,Z5787,Z2158,Z2158⟩,⟨(R (R Z3023 u51 51) u57 57),Z6925,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z360,Z4155,Z360,Z360⟩,⟨(R u96 Z1561 96),Z5253,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2280 112),Z6062,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3190,Z7155,Z3190,Z3190⟩⟩,⟨⟨(R u13 Z634 13),Z4467,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨Z1765,Z5441,Z1765,Z1765⟩,⟨(R u48 Z2465 48),Z6292,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3427,Z7380,Z3427,Z3427⟩⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4785,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1950,Z5603,Z1950,Z1950⟩,⟨Z2748,Z6642,Z2748,Z2748⟩,⟨Z3675,Z7768,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z261,Z3875,Z261,Z261⟩,⟨(R u32 Z1425 32),Z5117,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2192,Z5837,Z2192,Z2192⟩,⟨Z3050,(R Z7004 u118 118),Z3050,Z3050⟩⟩,⟨⟨(R u65 Z452 65),Z4223,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 Z1606 96),Z5305,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u101 Z2338 101),Z6136,(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨(R Z3261 u119 119),(R (R Z7212 u74 74) u82 82),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R u13 Z737 13),Z4551,(R u13 Z737 13),(R u13 Z737 13)⟩,⟨Z1818,Z5477,Z1818,Z1818⟩,⟨(R u112 Z2484 112),(R Z6400 u82 82),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3463,(R Z7530 u82 82),Z3463,Z3463⟩⟩,⟨⟨(R u55 (R u21 Z1164 21) 55),Z4875,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R Z2028 u119 119),Z5669,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2840,(R Z6688 u118 118),Z2840,Z2840⟩,⟨Z3715,Z7821,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z292,Z3999,Z292,Z292⟩,⟨(R u21 (R u13 Z1474 13) 21),Z5145,(R u21 (R u13 Z1474 13) 21),(R u21 (R u13 Z1474 13) 21)⟩,⟨Z2224,Z5872,Z2224,Z2224⟩,⟨Z3105,(R Z7050 u74 74),Z3105,Z3105⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4315,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1651 96),Z5362,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2378 112),(R Z6194 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3322,(R Z7262 u74 74),Z3322,Z3322⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4659,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1851,Z5506,Z1851,Z1851⟩,⟨(R u113 Z2604 113),Z6534,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3525,(R Z7692 u118 118),Z3525,Z3525⟩⟩,⟨⟨(R u96 Z1236 96),Z4959,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2065 112),Z5713,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2934 113),(R Z6795 u82 82),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3824,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1307,Z5064,Z1307,Z1307⟩,⟨Z2128,Z5749,Z2128,Z2128⟩,⟨Z2993,Z6866,Z2993,Z2993⟩⟩,⟨⟨Z340,Z4103,Z340,Z340⟩,⟨(R u32 Z1533 32),Z5211,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2249 48),Z6018,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3156,(R Z7132 u118 118),Z3156,Z3156⟩⟩,⟨⟨Z587,Z4403,Z587,Z587⟩,⟨Z1752,Z5429,Z1752,Z1752⟩,⟨(R u112 Z2430 112),Z6258,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3385,Z7356,Z3385,Z3385⟩⟩,⟨⟨Z989,Z4753,Z989,Z989⟩,⟨(R u101 Z1912 101),Z5574,(R u101 Z1912 101),(R u101 Z1912 101)⟩,⟨Z2670,Z6576,Z2670,Z2670⟩,⟨Z3641,(R Z7749 u118 118),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z185,Z3860,Z185,Z185⟩,⟨(R u83 Z1388 83),Z5091,(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨Z2167,Z5809,Z2167,Z2167⟩,⟨Z3032,Z6985,Z3032,Z3032⟩⟩,⟨⟨Z378,Z4171,Z378,Z378⟩,⟨(R u32 Z1576 32),Z5265,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2287 112),Z6076,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3206 u118 118),(R (R Z7174 u74 74) u82 82),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u13 Z676 13),Z4499,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5455,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2472 112),(R Z6366 u82 82),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3437,(R Z7513 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u21 Z1102 21),Z4805,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1957 101),Z5612,(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6654 u118 118),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3684,Z7780,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3879,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1432 32),Z5124,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2203,Z5849,Z2203,Z2203⟩,⟨Z3073,Z7016,Z3073,Z3073⟩⟩,⟨⟨Z475,Z4239,Z475,Z475⟩,⟨(R u32 Z1629 32),Z5312,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2350 48),(R Z6150 u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7242 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z743,Z4587,Z743,Z743⟩,⟨Z1834,Z5486,Z1834,Z1834⟩,⟨(R u113 Z2506 113),Z6506,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3489,(R Z7536 u82 82),Z3489,Z3489⟩⟩,⟨⟨(R u32 Z1206 32),Z4906,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2038 48),Z5686,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2853,Z6712,Z2853,Z2853⟩,⟨Z3721,(R Z7826 u118 118),Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z296,Z4019,Z296,Z296⟩,⟨(R u21 Z1484 21),Z5156,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2229,Z5956,Z2229,Z2229⟩,⟨Z3121,(R Z7085 u82 82),Z3121,Z3121⟩⟩,⟨⟨Z542,Z4335,Z542,Z542⟩,⟨(R u96 Z1655 96),Z5381,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2388 112),(R Z6200 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3327,(R (R Z7273 u74 74) u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4687,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1856,Z5529,Z1856,Z1856⟩,⟨(R u113 (R u83 Z2617 83) 113),Z6542,(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩,⟨Z3557,(R Z7700 u118 118),Z3557,Z3557⟩⟩,⟨⟨(R u96 Z1244 96),Z4987,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2073 112),Z5721,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2946,(R Z6803 u82 82),Z2946,Z2946⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨Z160,Z3830,Z160,Z160⟩,⟨Z1327,Z5068,Z1327,Z1327⟩,⟨(R Z2134 u97 97),Z5760,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z2997,Z6892,Z2997,Z2997⟩⟩,⟨⟨(R Z348 u67 67),Z4119,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1547 96),Z5221,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2259 48),Z6030,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3166,Z7138,Z3166,Z3166⟩⟩,⟨⟨(R Z612 u74 74),Z4419,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1756,Z5433,Z1756,Z1756⟩,⟨(R u112 Z2434 112),Z6270,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3395,Z7361,Z3395,Z3395⟩⟩,⟨⟨(R u83 Z1021 83),Z4760,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨(R u101 (R Z1922 u97 97) 101),Z5581,(R u101 (R Z1922 u97 97) 101),(R u101 (R Z1922 u97 97) 101)⟩,⟨Z2674,(R Z6584 u118 118),Z2674,Z2674⟩,⟨Z3649,(R Z7754 u118 118),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3864,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u83 Z1401 83),Z5100,(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨Z2179,Z5815,Z2179,Z2179⟩,⟨Z3038,Z6994,Z3038,Z3038⟩⟩,⟨⟨Z383,Z4187,Z383,Z383⟩,⟨(R u32 Z1582 32),Z5277,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u13 Z2314 13),Z6092,(R u13 Z2314 13),(R u13 Z2314 13)⟩,⟨Z3211,(R Z7181 u74 74),Z3211,Z3211⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z4519,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨Z1797,Z5459,Z1797,Z1797⟩,⟨(R u112 Z2476 112),(R Z6378 u82 82),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3447,(R Z7519 u82 82),Z3447,Z3447⟩⟩,⟨⟨Z1121,Z4817,Z1121,Z1121⟩,⟨Z1977,Z5637,Z1977,Z1977⟩,⟨(R u55 Z2795 55),Z6668,(R u55 Z2795 55),(R u55 Z2795 55)⟩,⟨Z3699,Z7786,Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z284,Z3885,Z284,Z284⟩,⟨(R u96 Z1446 96),Z5133,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2209,Z5861,Z2209,Z2209⟩,⟨Z3078,Z7024,Z3078,Z3078⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4255,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1643 96),Z5330,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2360 48),Z6168,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7251 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z771 u77 77),Z4615,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1842,Z5496,Z1842,Z1842⟩,⟨(R u113 Z2512 113),(R Z6514 u118 118),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3496,(R (R Z7547 u82 82) u118 118),Z3496,Z3496⟩⟩,⟨⟨(R u32 Z1215 32),Z4926,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2045 48),Z5697,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2890 u118 118) u119 119),(R Z6743 u118 118),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,Z3737⟩⟩,⟨⟨⟨Z300,Z4035,Z300,Z300⟩,⟨(R Z1514 u85 85),Z5183,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2233,Z5966,Z2233,Z2233⟩,⟨Z3132,(R (R Z7090 u82 82) u118 118),Z3132,Z3132⟩⟩,⟨⟨Z550,Z4351,Z550,Z550⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5407,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2402 48),(R Z6212 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3335,(R Z7309 u82 82),Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4703,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1860,Z5539,Z1860,Z1860⟩,⟨Z2647,Z6548,Z2647,Z2647⟩,⟨Z3572,(R Z7713 u118 118),Z3572,Z3572⟩⟩,⟨⟨Z1255,Z5002,Z1255,Z1255⟩,⟨(R (R Z2107 u9 9) u57 57),Z5730,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2965,Z6841,Z2965,Z2965⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3849,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R Z1357 u74 74) u82 82),Z5072,(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨Z2145,Z5776,Z2145,Z2145⟩,⟨Z3006,(R Z6907 u74 74),Z3006,Z3006⟩⟩,⟨⟨Z353,Z4139,Z353,Z353⟩,⟨(R u96 Z1557 96),Z5240,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2273 112),Z6040,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3180,Z7143,Z3180,Z3180⟩⟩,⟨⟨(R Z617 u74 74),Z4443,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R Z1760 u97 97),Z5437,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u48 Z2457 48),Z6282,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3417,Z7368,Z3417,Z3417⟩⟩,⟨⟨(R Z1041 u82 82),Z4768,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1943,Z5586,Z1943,Z1943⟩,⟨Z2678,Z6600,Z2678,Z2678⟩,⟨Z3656,(R Z7761 u118 118),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3870,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u83 Z1406 83),Z5107,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨(R Z2186 u74 74),Z5827,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3046,Z6999,Z3046,Z3046⟩⟩,⟨⟨Z404,Z4207,Z404,Z404⟩,⟨(R u96 Z1602 96),Z5298,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u101 Z2329 101),Z6106,(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3234,(R (R Z7206 u74 74) u82 82),Z3234,Z3234⟩⟩,⟨⟨(R Z723 u74 74),Z4535,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5463,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2480 112),(R Z6390 u82 82),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3456,(R Z7525 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z4831,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u101 Z2007 101),Z5658,(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),(R Z6680 u118 118),(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩,⟨Z3706,Z7794,Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z288,Z3983,Z288,Z288⟩,⟨(R u96 Z1456 96),Z5141,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2215,Z5868,Z2215,Z2215⟩,⟨Z3099,(R Z7043 u74 74),Z3099,Z3099⟩⟩,⟨⟨Z522,Z4279,Z522,Z522⟩,⟨(R u96 Z1647 96),Z5345,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2364 48),(R (R Z6180 u74 74) u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3318,(R Z7256 u74 74),Z3318,Z3318⟩⟩,⟨⟨Z775,Z4635,Z775,Z775⟩,⟨Z1846,Z5502,Z1846,Z1846⟩,⟨(R u113 Z2551 113),Z6528,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3519,(R (R Z7558 u82 82) u118 118),Z3519,Z3519⟩⟩,⟨⟨(R u32 Z1221 32),Z4939,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2053,Z5706,Z2053,Z2053⟩,⟨(R u113 Z2927 113),(R Z6757 u74 74),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3759⟩⟩,⟨⟨⟨Z320,Z4051,Z320,Z320⟩,⟨(R (R Z1518 u77 77) u85 85),Z5189,(R (R Z1518 u77 77) u85 85),(R (R Z1518 u77 77) u85 85)⟩,⟨Z2238,Z5992,Z2238,Z2238⟩,⟨Z3138,Z7121,Z3138,Z3138⟩⟩,⟨⟨(R Z560 u67 67),Z4367,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1723,Z5416,Z1723,Z1723⟩,⟨(R u48 Z2406 48),(R Z6224 u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3352,(R Z7314 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u83 Z969 83),Z4719,(R u83 Z969 83),(R u83 Z969 83)⟩,⟨Z1869,Z5547,Z1869,Z1869⟩,⟨(R (R Z2651 u50 50) u51 51),Z6560,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3615,(R Z7726 u118 118),Z3615,Z3615⟩⟩,⟨⟨Z1281,Z5035,Z1281,Z1281⟩,⟨Z2112,Z5739,Z2112,Z2112⟩,⟨Z2983,Z6847,Z2983,Z2983⟩,Z3810⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33101 ok33101)
