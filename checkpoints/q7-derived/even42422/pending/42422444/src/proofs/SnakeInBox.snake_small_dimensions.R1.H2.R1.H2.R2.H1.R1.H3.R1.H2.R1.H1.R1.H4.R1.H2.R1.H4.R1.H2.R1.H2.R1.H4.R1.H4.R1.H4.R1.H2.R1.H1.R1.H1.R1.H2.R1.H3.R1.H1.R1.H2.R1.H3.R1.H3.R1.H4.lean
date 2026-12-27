import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s43097 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309863) (lf 90117) (lf 90117)) (node (lf 1324087980348211239) (lf 6346391615862070296604) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 14027399365) (lf 78072573599758) (lf 14027399365) (lf 14027399365)) (node (lf 2105561) (lf 1125977980356362254) (lf 2105561) (lf 2105561))) (node (node (lf 5033385995) (lf 3277139) (lf 5033385995) (lf 5033385995)) (node (lf 11879702695) (lf 9150368773764572102686) (lf 11879702695) (lf 11879702695)) (node (lf 14966972559) (lf 107762944933956) (lf 14966972559) (lf 14966972559)) (node (lf 1974449) (lf 1125990074984267812) (lf 1974449) (lf 1974449))) (node (node (lf 79724190736521) (lf 3473789) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120639543) (lf 9298077842039919706156) (lf 8120639543) (lf 8120639543)) (node (lf 5973401683) (lf 9224065665972369047560) (lf 5973401683) (lf 5973401683)) (lf 2056315)) (node (node (lf 102815008792731) (lf 7379472327789397770256) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114325179) (lf 9372081016405773746266) (lf 17114325179) (lf 17114325179)) (node (lf 138003407790235) (lf 7748380185467472363532) (lf 138003407790235) (lf 138003407790235)) (lf 3227907))) (node (node (node (lf 9463472261) (lf 3227955) (lf 9463472261) (lf 9463472261)) (node (lf 10920724715757726105608) (lf 7379454319987958022172) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 50033081278475) (lf 945844442769276954) (lf 50033081278475) (lf 50033081278475)) (node (lf 16712081637) (lf 9002758790178584969242) (lf 16712081637) (lf 16712081637))) (node (node (lf 81000834017453136196747268) (lf 3514795) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7583703085) (lf 9297978755151535980574) (lf 7583703085) (lf 7583703085)) (node (lf 14027432137) (lf 1157560357721391178) (lf 14027432137) (lf 14027432137)) (node (lf 1675407238955171892) (lf 9076743931454231822374) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 14295474323) (lf 878297595452440606) (lf 14295474323) (lf 14295474323)) (node (lf 16711622809) (lf 9371864822732938641460) (lf 16711622809) (lf 16711622809)) (node (lf 135254830145746) (lf 7453367386077380771848) (lf 135254830145746) (lf 135254830145746)) (lf 140204578660539)) (node (node (lf 10537361549) (lf 9298077826646756917264) (lf 10537361549) (lf 10537361549)) (node (lf 1564849) (lf 882794046778015752) (lf 1564849) (lf 1564849)) (node (lf 8389369885) (lf 9002956940865608237068) (lf 8389369885) (lf 8389369885)) (lf 3293449))) (node (node (node (lf 22541129293829) (lf 3522881) (lf 22541129293829) (lf 22541129293829)) (node (lf 11879653513) (lf 8855274910680699322396) (lf 11879653513) (lf 11879653513)) (node (lf 59928551710733) (lf 909817289648668705) (lf 59928551710733) (lf 59928551710733)) (node (lf 8255283307) (lf 9076743924857162055706) (lf 8255283307) (lf 8255283307))) (node (node (lf 25840603766799) (lf 3408241) (lf 25840603766799) (lf 25840603766799)) (node (lf 20535787572) (lf 7896125284738862252062) (lf 20535787572) (lf 20535787572)) (node (lf 133605092909203) (lf 1157560360539963508) (lf 133605092909203) (lf 133605092909203)) (node (lf 9298262528114529304756) (lf 9224317900536851087428) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 954862087519273092) (lf 981894683016511560) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1126004373065261210) (lf 9372080996614564446262) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564368537) (lf 1107960283043561480) (lf 14564368537) (lf 14564368537)) (lf 114852675792886373586534460)) (node (node (lf 122606218076303) (lf 6420178589958019465240) (lf 122606218076303) (lf 122606218076303)) (node (lf 1728707) (lf 738678858970333196) (lf 1728707) (lf 1728707)) (node (lf 8523604055) (lf 6125057700878335901710) (lf 8523604055) (lf 8523604055)) (lf 3277079))) (node (node (node (lf 110510650499205) (lf 3162443) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879686309) (lf 9372080982320913285148) (lf 11879686309) (lf 11879686309)) (node (lf 990906280989769868) (lf 945847186716147745) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 13429788191944845393964) (lf 7748515306650433257508) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 96217938911367) (lf 3375481) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424767508519) (lf 9371927861033094037534) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564368595) (lf 6124958618387998687240) (lf 14564368595) (lf 14564368595)) (node (lf 1144050661371822262) (lf 1108000964973789266) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 972878685320454280) (lf 8043483056850111528976) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12684992669) (lf 9371900864724097204300) (lf 12684992669) (lf 12684992669)) (node (lf 104576584825608357357895706) (lf 6125012663782550487052) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 17114783935)) (node (node (lf 29140078370853) (lf 9297969744653746339864) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670172896167502018) (lf 725164211931660302) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 778321) (lf 7748515294555805351950) (lf 778321) (lf 778321)) (lf 3473693)))) (node (node (node (node (lf 1597573) (lf 3457321) (lf 1597573) (lf 1597573)) (node (lf 100617059377319) (lf 6862900449926877265948) (lf 100617059377319) (lf 100617059377319)) (node (lf 13490495625) (lf 1098966829294845966) (lf 13490495625) (lf 13490495625)) (node (lf 9445732885817342951584) (lf 6125057707475405668378) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 42332338626571) (lf 3424597) (lf 42332338626571) (lf 42332338626571)) (node (lf 12819226767) (lf 7527082316872943042590) (lf 12819226767) (lf 12819226767)) (node (lf 5436465225) (lf 1107993271278157892) (lf 5436465225) (lf 5436465225)) (node (lf 16846348531) (lf 7748515307749944885286) (lf 16846348531) (lf 16846348531))) (node (node (lf 97316510998665) (lf 3383707) (lf 97316510998665) (lf 97316510998665)) (node (lf 3825541145) (lf 8043618181331607306286) (lf 3825541145) (lf 3825541145)) (node (lf 7986667603) (lf 7748371176069194350600) (lf 7986667603) (lf 7986667603)) (lf 68727731871803)) (node (node (lf 837756402579759250) (lf 7379508356586416799760) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819226783) (lf 88520082333708) (lf 12819226783) (lf 12819226783)) (node (lf 9224371956933029609626) (lf 9224119711366920847372) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3293443))) (node (node (node (lf 1155205) (lf 3391797) (lf 1155205) (lf 1155205)) (node (lf 92919941079177) (lf 7379481341585722294300) (lf 92919941079177) (lf 92919941079177)) (node (lf 12175256455500821782538) (lf 1098962979258638362) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16711983273) (lf 7748515301152875118618) (lf 16711983273) (lf 16711983273))) (node (node (lf 112711552835717) (lf 3228003) (lf 112711552835717) (lf 112711552835717)) (node (lf 91882494582086001678942224) (lf 7600896314765679738910) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14027399313) (lf 1098993768604794962) (lf 14027399313) (lf 14027399313)) (node (lf 139104933028069) (lf 1125991174495895590) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12147957893) (lf 963877533244899358) (lf 12147957893) (lf 12147957893)) (node (lf 4228341787) (lf 9372080995515052818484) (lf 4228341787) (lf 4228341787)) (node (lf 5973401625) (lf 9076680864566774104072) (lf 5973401625) (lf 5973401625)) (lf 1144052860663316666)) (node (node (lf 12684861581) (lf 8043744265628499492880) (lf 12684861581) (lf 12684861581)) (node (lf 1548465) (lf 1157540562082611208) (lf 1548465) (lf 1548465)) (node (lf 14832853149) (lf 1107962482066817036) (lf 14832853149) (lf 14832853149)) (lf 3211535))) (node (node (node (lf 22541666230281) (lf 3227973) (lf 22541666230281) (lf 22541666230281)) (node (lf 12483674284) (lf 8043681221830785957916) (lf 12483674284) (lf 12483674284)) (node (lf 59928551661581) (lf 90170758889508) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930667) (lf 1125984577426128922) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 43432789794827) (lf 3506545) (lf 43432789794827) (lf 43432789794827)) (node (lf 7852171301) (lf 7896134291938117009438) (lf 7852171301) (lf 7852171301)) (node (lf 8929206032956583854226) (lf 5682227753418909384712) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 66528440148023) (lf 9076897070334237114436) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 5838921759) (lf 1144046259834699888) (lf 5838921759) (lf 5838921759)) (node (lf 4094074909) (lf 9298077849736501100602) (lf 4094074909) (lf 4094074909)) (node (lf 9150562459341049888920) (lf 9224479997138087886856) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 1153060609204125884)) (node (node (lf 8191210140627843104910) (lf 7526983234382605828120) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 46734143692805) (lf 882794047046451212) (lf 46734143692805) (lf 46734143692805)) (node (lf 8523603999) (lf 738668411462385678) (lf 8523603999) (lf 8523603999)) (lf 3408153))) (node (node (node (lf 110512261243017) (lf 3293515) (lf 110512261243017) (lf 110512261243017)) (node (lf 12684992653) (lf 8043537107742221467678) (lf 12684992653) (lf 12684992653)) (node (lf 5436465227) (lf 91270270517286) (lf 5436465227) (lf 5436465227)) (node (lf 17114456239) (lf 9224254832549881741348) (lf 17114456239) (lf 17114456239))) (node (node (lf 927828394321764486) (lf 3473785) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 7986405415) (lf 9298275992726942973982) (lf 7986405415) (lf 7986405415)) (node (lf 134704470319301) (lf 639585921125171208) (lf 134704470319301) (lf 134704470319301)) (node (lf 2039929) (lf 9224480037820018114642) (lf 2039929) (lf 2039929))) (node (node (lf 50029859676187) (lf 6862900443329807499280) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341807) (lf 9372026965513663807564) (lf 4228341807) (lf 4228341807)) (node (lf 138003542139083) (lf 9002704739286475030540) (lf 138003542139083) (lf 138003542139083)) (lf 1056895)) (node (node (lf 1315079681179164676) (lf 7527109335172172431384) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 8412670172895966150788) (lf 747686058359308302) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1056857) (lf 9224254820455253835790) (lf 1056857) (lf 1056857)) (lf 3490079)))) (node (node (node (node (lf 106662426886276) (lf 3522861) (lf 106662426886276) (lf 106662426886276)) (node (lf 100067236446375) (lf 7822131141761518780444) (lf 100067236446375) (lf 100067236446375)) (node (lf 1663051) (lf 1125988427059118094) (lf 1663051) (lf 1663051)) (node (lf 1990851) (lf 738675008532152346) (lf 1990851) (lf 1990851))) (node (node (lf 24740957921293) (lf 3391835) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819226791) (lf 6863008537417445982238) (lf 12819226791) (lf 12819226791)) (node (lf 5436448785) (lf 945866983227408458) (lf 5436448785) (lf 5436448785)) (node (lf 2007157) (lf 9224254833649393369126) (lf 2007157) (lf 2007157))) (node (node (lf 7674638256168252833928) (lf 3539327) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416639145) (lf 8043708253324154880046) (lf 12416639145) (lf 12416639145)) (node (lf 974935) (lf 9224110701968642834440) (lf 974935) (lf 974935)) (lf 13946306041455445885018)) (node (node (lf 981886983952621714) (lf 7600878292670588829712) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 516157) (lf 137449759055994) (lf 516157) (lf 516157)) (node (lf 6241869901) (lf 9002893890470824935436) (lf 6241869901) (lf 6241869901)) (lf 3416479))) (node (node (node (lf 1613957) (lf 3473723) (lf 1613957) (lf 1613957)) (node (lf 101716168335497) (lf 7379517370382741323804) (lf 101716168335497) (lf 101716168335497)) (node (lf 120410416455883) (lf 1107974029354909722) (lf 120410416455883) (lf 120410416455883)) (node (lf 16174882985) (lf 9224254827052323602458) (lf 16174882985) (lf 16174882985))) (node (node (lf 918828891648401540) (lf 3359083) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879686313) (lf 8855274911780210950174) (lf 11879686313) (lf 11879686313)) (node (lf 50033618231379) (lf 1126015366369067090) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104664461525) (lf 7748542345840383574084) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14295474309) (lf 981891932425502760) (lf 14295474309) (lf 14295474309)) (node (lf 11585104751533025091610) (lf 9371864823832450269238) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8120901705) (lf 9002920909869565952008) (lf 8120901705) (lf 8120901705)) (lf 68727732084845)) (node (node (lf 2080595983) (lf 5829873772398985314328) (lf 2080595983) (lf 2080595983)) (node (lf 1515681) (lf 1098966828892192776) (lf 1515681) (lf 1515681)) (node (lf 16980353229) (lf 6125012664882062114830) (lf 16980353229) (lf 16980353229)) (lf 3375377))) (node (node (node (lf 9740205152083120300036) (lf 3162439) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1523886) (lf 9371864809538799108124) (lf 1523886) (lf 1523886)) (node (lf 114912724082829) (lf 1107975679092113444) (lf 114912724082829) (lf 114912724082829)) (node (lf 59930564993069) (lf 7231871364596804927524) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 9961593097067841052682) (lf 3277173) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 134702591025317) (lf 9298086841542593069086) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327403610195) (lf 7453115184498247565320) (lf 64327403610195) (lf 64327403610195)) (node (lf 140204444672215) (lf 9076743951245441122378) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1252047979033116696) (lf 7379382255796850196496) (lf 1252047979033116696) (lf 1252047979033116696)) (node (lf 8389107741) (lf 8043744288718243676218) (lf 8389107741) (lf 8389107741)) (node (lf 67626206978075) (lf 7231763265011608305676) (lf 67626206978075) (lf 67626206978075)) (lf 14093889002893577273406)) (node (node (lf 270365) (lf 8855148807692109463576) (lf 270365) (lf 270365)) (node (lf 1459208065542299652) (lf 945844441829752844) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 14967070879) (lf 7231871352502177021966) (lf 14967070879) (lf 14967070879)) (lf 3522841))) (node (node (node (lf 7379454317793297612932) (lf 3457357) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 34637770711055) (lf 8043555122140730982430) (lf 34637770711055) (lf 34637770711055)) (node (lf 6375989263) (lf 1107976778603741222) (lf 6375989263) (lf 6375989263)) (node (lf 139654084542638) (lf 9076707901557701165092) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 1187857) (lf 3219847) (lf 1187857) (lf 1187857)) (node (lf 135802505322663) (lf 9371864816135868874792) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564368581) (lf 6051225685288554807304) (lf 14564368581) (lf 14564368581)) (lf 113643749955258445950812216)) (node (node (lf 32437673615371) (lf 7895918111459421437968) (lf 32437673615371) (lf 32437673615371)) (node (lf 4228309023) (lf 9372026966613175435342) (lf 4228309023) (lf 4228309023)) (node (lf 138003676356819) (lf 7231862344203410636812) (lf 138003676356819) (lf 138003676356819)) (lf 2105599)) (node (node (lf 99517145063557) (lf 8043699234030272217112) (lf 99517145063557) (lf 99517145063557)) (node (lf 21878128712) (lf 882794047180668942) (lf 21878128712) (lf 21878128712)) (node (lf 1827025) (lf 9076707889463073259534) (lf 1827025) (lf 1827025)) (lf 3227941)))) (node (node (node (node (lf 4630585349) (lf 3506479) (lf 4630585349) (lf 4630585349)) (node (lf 1384489) (lf 9150296715071022415900) (lf 1384489) (lf 1384489)) (node (lf 58829979623499) (lf 882794047985975322) (lf 58829979623499) (lf 58829979623499)) (node (lf 1876133) (lf 7231871359099246788634) (lf 1876133) (lf 1876133))) (node (node (lf 42334217805837) (lf 3408225) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719377) (lf 7822239229252087496734) (lf 3288719377) (lf 3288719377)) (node (lf 14027448525) (lf 1098989370558283850) (lf 14027448525) (lf 14027448525)) (node (lf 68727329169461) (lf 9076707902657212792870) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10537345171) (lf 878288799225069596) (lf 10537345171) (lf 10537345171)) (node (lf 12416622745) (lf 9371765743541136310324) (lf 12416622745) (lf 12416622745)) (node (lf 122060287959250) (lf 747672312182259720) (lf 122060287959250) (lf 122060287959250)) (lf 140204713140411)) (node (node (lf 10478164982626875817996) (lf 7527109330774125920272) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 466993) (lf 725164211529007112) (lf 466993) (lf 466993)) (node (lf 8389369941) (lf 9002920912068589207564) (lf 8389369941) (lf 8389369941)) (lf 3547567))) (node (node (node (lf 11208351879) (lf 3408193) (lf 11208351879) (lf 11208351879)) (node (lf 11879653541) (lf 9371765730346996776988) (lf 11879653541) (lf 11879653541)) (node (lf 1679437) (lf 1125984577896005658) (lf 1679437) (lf 1679437)) (node (lf 131956697792680) (lf 9076707896060143026202) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 1171471) (lf 3260781) (lf 1171471) (lf 1171471)) (node (lf 16174686353) (lf 7896107270340352737310) (lf 16174686353) (lf 16174686353)) (node (lf 185823505596499) (lf 141303753916524) (lf 185823505596499) (lf 185823505596499)) (node (lf 9298276040563618513108) (lf 9224281871739832057924) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 954848893111255172) (lf 963877534855512118) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 12819325083) (lf 9371909859828724056118) (lf 12819325083) (lf 12819325083)) (node (lf 14564384969) (lf 9002956938666584981512) (lf 14564384969) (lf 14564384969)) (lf 68727329366109)) (node (node (lf 4228112399) (lf 7526974227183351070744) (lf 4228112399) (lf 4228112399)) (node (lf 2105505) (lf 1125988426656464904) (lf 2105505) (lf 2105505)) (node (lf 6376087631) (lf 693632415188598798) (lf 6376087631) (lf 6376087631)) (lf 3490065))) (node (node (node (lf 110510650499207) (lf 3293511) (lf 110510650499207) (lf 110510650499207)) (node (lf 59926403915789) (lf 9150566931048665137180) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724033677) (lf 1157532867514368038) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792233005) (lf 9002758795676143108132) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 96216999387271) (lf 3252619) (lf 96216999387271) (lf 96216999387271)) (node (lf 16443154597) (lf 9298122870339612098590) (lf 16443154597) (lf 16443154597)) (node (lf 64327672045637) (lf 9076428662987640897544) (lf 64327672045637) (lf 64327672045637)) (node (lf 140204310421687) (lf 9076897073632771997770) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12416393353) (lf 6715317483540607893520) (lf 12416393353) (lf 12416393353)) (node (lf 16980091067) (lf 9371927876426256826426) (lf 16980091067) (lf 16980091067)) (node (lf 50033349713947) (lf 9002650696090946486284) (lf 50033349713947) (lf 50033349713947)) (lf 17114816735)) (node (node (lf 1319069) (lf 7527028270378879615000) (lf 1319069) (lf 1319069)) (node (lf 125907840344261) (lf 1098966829160628236) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587343) (lf 9002758783581515202574) (lf 17114587343) (lf 17114587343)) (lf 3293467))) (node (node (node (lf 1812045835) (lf 3457359) (lf 1812045835) (lf 1812045835)) (node (lf 1360121175480778766) (lf 7600842271570151194654) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 14027448463) (lf 909834881834975265) (lf 14027448463) (lf 14027448463)) (node (lf 1657395039200706608) (lf 9076743930354720194596) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 82209907356971112272592904) (lf 3342715) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 135252279746726) (lf 9371765739143089799212) (lf 135252279746726) (lf 135252279746726)) (node (lf 16443482325) (lf 7748326140072920563720) (lf 16443482325) (lf 16443482325)) (lf 16712130777)) (node (node (lf 10404224882845128286218) (lf 9297870661063897497616) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 8523341855) (lf 9298140915524447191126) (lf 8523341855) (lf 8523341855)) (node (lf 138003676356763) (lf 9076536751577721241612) (lf 138003676356763) (lf 138003676356763)) (lf 3162371)) (node (node (lf 1026919682362613892) (lf 8043744270026546003992) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5436416069) (lf 909815644944941070) (lf 5436416069) (lf 5436416069)) (node (lf 1810641) (lf 9076743918260092289038) (lf 1810641) (lf 1810641)) (lf 3162407))))) (node (node (node (node (node (lf 17314168836) (lf 3326247) (lf 17314168836) (lf 17314168836)) (node (lf 161631296618535) (lf 6420178592157042720796) (lf 161631296618535) (lf 161631296618535)) (node (lf 114912455598217) (lf 88520216379406) (lf 114912455598217) (lf 114912455598217)) (node (lf 1777825) (lf 9076897040647423164430) (lf 1777825) (lf 1777825))) (node (node (lf 1155085) (lf 3293523) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 9297942726354516951070) (lf 12819226791) (lf 12819226791)) (node (lf 999913480378728590) (lf 141300398391364) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 16577896691) (lf 9076897052742051069988) (lf 16577896691) (lf 16577896691))) (node (node (lf 97316511015053) (lf 3506557) (lf 97316511015053) (lf 97316511015053)) (node (lf 3825639465) (lf 9371864818334892130348) (lf 3825639465) (lf 3825639465)) (node (lf 7986683991) (lf 6125057697579801018376) (lf 7986683991) (lf 7986683991)) (lf 69827377979499)) (node (node (lf 120409073885339) (lf 7527046280379342618640) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819292335) (lf 9372063014101892137072) (lf 12819292335) (lf 12819292335)) (node (lf 9224371956933029675210) (lf 747674511205515276) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3252619))) (node (node (node (lf 1122437) (lf 3277107) (lf 1122437) (lf 1122437)) (node (lf 10920724719606218145800) (lf 8043537106642709839900) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 58829174300683) (lf 1157540563290570778) (lf 58829174300683) (lf 58829174300683)) (node (lf 16175112393) (lf 9076545766473557393434) (lf 16175112393) (lf 16175112393))) (node (node (lf 95118293082253) (lf 3539297) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288670225) (lf 9371765731446508404766) (lf 3288670225) (lf 3288670225)) (node (lf 16174948557) (lf 1126010968322555978) (lf 16174948557) (lf 16174948557)) (node (lf 139104664576213) (lf 9224317884044176670758) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14295670931) (lf 878300893987373086) (lf 14295670931) (lf 14295670931)) (node (lf 1531963) (lf 9298086853637220974644) (lf 1531963) (lf 1531963)) (node (lf 5973401685) (lf 7748515291257270468616) (lf 5973401685) (lf 5973401685)) (lf 138005018534075)) (node (node (lf 12684861595) (lf 9371864802941729341456) (lf 12684861595) (lf 12684861595)) (node (lf 1564833) (lf 1157532865501102088) (lf 1564833) (lf 1564833)) (node (lf 14832853205) (lf 9076743917160580661260) (lf 14832853205) (lf 14832853205)) (lf 3326217))) (node (node (node (lf 40133315338245) (lf 3547567) (lf 40133315338245) (lf 40133315338245)) (node (lf 12416524425) (lf 9150422815860589019164) (lf 12416524425) (lf 12416524425)) (node (lf 59928820162629) (lf 909817295487451172) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742795) (lf 9224317877447106904090) (lf 7315742795) (lf 7315742795))) (node (node (lf 43432789811215) (lf 3441009) (lf 43432789811215) (lf 43432789811215)) (node (lf 20535787574) (lf 8043699237328807100446) (lf 20535787574) (lf 20535787574)) (node (lf 8929206034056162730178) (lf 1126035157578367094) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9298276040562678857908) (lf 1098986069003436100) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 3691241497) (lf 981896882039767116) (lf 3691241497) (lf 3691241497)) (node (lf 4094124085) (lf 8043681238323460374586) (lf 4094124085) (lf 4094124085)) (node (lf 16711885001) (lf 1125974681821478920) (lf 16711885001) (lf 16711885001)) (lf 139105067245757)) (node (node (lf 855771900802187406) (lf 6715326495137909162008) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1613893) (lf 1157515273583230988) (lf 1613893) (lf 1613893)) (node (lf 6376054815) (lf 7231862345302922264590) (lf 6376054815) (lf 6376054815)) (lf 3293463))) (node (node (node (lf 92919001391241) (lf 3195211) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879686285) (lf 6862945487022662680606) (lf 11879686285) (lf 11879686285)) (node (lf 990904631520952460) (lf 945847192018108454) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114734799) (lf 882795694166409252) (lf 17114734799) (lf 17114734799))) (node (node (lf 113810124955783) (lf 3408249) (lf 113810124955783) (lf 113810124955783)) (node (lf 4228309031) (lf 9150666011339979096094) (lf 4228309031) (lf 4228309031)) (node (lf 121510330785989) (lf 7231763262812585050120) (lf 121510330785989) (lf 121510330785989)) (node (lf 1117028513516011702) (lf 1126015363751706706) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1269787) (lf 6346391609265000529936) (lf 1269787) (lf 1269787)) (node (lf 16980091053) (lf 9371909871923351961676) (lf 16980091053) (lf 16980091053)) (node (lf 121510733439179) (lf 7453178237092054122508) (lf 121510733439179) (lf 121510733439179)) (lf 140204310257855)) (node (node (lf 29139809902597) (lf 7379517368183718068248) (lf 29139809902597) (lf 29139809902597)) (node (lf 7822338331541218279556) (lf 738678859104550926) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 761945) (lf 882783599538503694) (lf 761945) (lf 761945)) (lf 3490077)))) (node (node (node (node (lf 1204359) (lf 3506473) (lf 1204359) (lf 1204359)) (node (lf 96218610196615) (lf 7379409283991684235292) (lf 96218610196615) (lf 96218610196615)) (node (lf 14027399305) (lf 1157559254183215118) (lf 14027399305) (lf 14027399305)) (node (lf 2900074) (lf 7231862351899992031258) (lf 2900074) (lf 2900074))) (node (node (lf 42334217674763) (lf 3473749) (lf 42334217674763) (lf 42334217674763)) (node (lf 1564847) (lf 7822230222052832739358) (lf 1564847) (lf 1564847)) (node (lf 5436465169) (lf 1157560357318737988) (lf 5436465169) (lf 5436465169)) (node (lf 16577880275) (lf 882796793678037030) (lf 16577880275) (lf 16577880275))) (node (node (lf 114908697043081) (lf 3441023) (lf 114908697043081) (lf 114908697043081)) (node (lf 8120639529) (lf 9297996778346138517550) (lf 8120639529) (lf 8120639529)) (node (lf 712787) (lf 738665112927502344) (lf 712787) (lf 712787)) (lf 69827243630683)) (node (node (lf 981871590655615122) (lf 9297969740255699828752) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 17114325167) (lf 88520216551438) (lf 17114325167) (lf 17114325167)) (node (lf 9224362949183415074970) (lf 7453367388276404027404) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3318163))) (node (node (node (lf 11074117765) (lf 3424565) (lf 11074117765) (lf 11074117765)) (node (lf 11342766245) (lf 8043564128240474112028) (lf 11342766245) (lf 11342766245)) (node (lf 12175328513094859710474) (lf 1098966830100152346) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 15369576617) (lf 882790196608270362) (lf 15369576617) (lf 15369576617))) (node (node (lf 112711552966797) (lf 3260771) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702701) (lf 7822257243650597011486) (lf 11879702701) (lf 11879702701)) (node (lf 16174948497) (lf 1157559258746617938) (lf 16174948497) (lf 16174948497)) (node (lf 139104933028053) (lf 9076897053841562697766) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14295441541) (lf 981891931754414110) (lf 14295441541) (lf 14295441541)) (node (lf 8254906427) (lf 8043618185729653817398) (lf 8254906427) (lf 8254906427)) (node (lf 5973385289) (lf 9224254817156718952456) (lf 5973385289) (lf 5973385289)) (lf 1135045111048782010)) (node (node (lf 14832345229) (lf 9298122862643030704144) (lf 14832345229) (lf 14832345229)) (node (lf 1548449) (lf 88519813726216) (lf 1548449) (lf 1548449)) (node (lf 14832804045) (lf 1125976880844734476) (lf 14832804045) (lf 14832804045)) (lf 3244303))) (node (node (node (lf 40133852274697) (lf 3260741) (lf 40133852274697) (lf 40133852274697)) (node (lf 12483674284) (lf 8043699236229295472668) (lf 12483674284) (lf 12483674284)) (node (lf 100344827939109294114947084) (lf 141298250907684) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722712109) (lf 9076897047244492931098) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 43433863536651) (lf 3539313) (lf 43433863536651) (lf 43433863536651)) (node (lf 64325524299813) (lf 8043708244528061857822) (lf 64325524299813) (lf 64325524299813)) (node (lf 8929206034056095482002) (lf 6051162634893771505672) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1684415537923154006) (lf 9224480030123436720196) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 152835740385304) (lf 1144052856904466556) (lf 152835740385304) (lf 152835740385304)) (node (lf 8389107765) (lf 9371864826031473524794) (lf 8389107765) (lf 8389107765)) (node (lf 1794139) (lf 5682236762817187397644) (lf 1794139) (lf 1794139)) (lf 2089087)) (node (node (lf 999903581619609742) (lf 7600770210677578252312) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 46734412128261) (lf 909804095509110796) (lf 46734412128261) (lf 46734412128261)) (node (lf 14967070935) (lf 9002749776382260445198) (lf 14967070935) (lf 14967070935)) (lf 3424537))) (node (node (node (lf 6198790635083801870468) (lf 3342667) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 846773498580074636) (lf 6862963501421172195358) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436465167) (lf 141298385125414) (lf 5436465167) (lf 5436465167)) (node (lf 17047617742) (lf 7748542328248197529636) (lf 17047617742) (lf 17047617742))) (node (node (lf 927837190414786694) (lf 3506553) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 974903) (lf 9372080983420424912926) (lf 974903) (lf 974903)) (node (lf 14295916741) (lf 9002650693891923230728) (lf 14295916741) (lf 14295916741)) (node (lf 66528440393817) (lf 1126034055449444460) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 32437539397643) (lf 7379409277394614468624) (lf 32437539397643) (lf 32437539397643)) (node (lf 4228341791) (lf 9298276018015710412876) (lf 4228341791) (lf 4228341791)) (node (lf 121510733373595) (lf 9076491715581447454732) (lf 121510733373595) (lf 121510733373595)) (lf 1056893)) (node (node (lf 1315079681447600132) (lf 8043618169236979400728) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 5839118409) (lf 747675612126429198) (lf 5839118409) (lf 5839118409)) (node (lf 106390194915959185433296928) (lf 7748542316153569624078) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3522847)))) (node (node (node (node (lf 1089541) (lf 3359023) (lf 1089541) (lf 1089541)) (node (lf 95668787273862) (lf 7895918118056491204636) (lf 95668787273862) (lf 95668787273862)) (node (lf 50033081294923) (lf 738678859909857306) (lf 50033081294923) (lf 50033081294923)) (node (lf 16242213058) (lf 9002749782979330211866) (lf 16242213058) (lf 16242213058))) (node (node (lf 42333143965709) (lf 3539291) (lf 42333143965709) (lf 42333143965709)) (node (lf 11745419407) (lf 7379517371482252951582) (lf 11745419407) (lf 11745419407)) (node (lf 7583965257) (lf 945866981079924810) (lf 7583965257) (lf 7583965257)) (node (lf 68727597867093) (lf 7748542329347709157414) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1269907) (lf 878288798419763216) (lf 1269907) (lf 1269907)) (node (lf 12416639129) (lf 9372026949020989390894) (lf 12416639129) (lf 12416639129)) (node (lf 135804250415315) (lf 7231871349203642138632) (lf 135804250415315) (lf 135804250415315)) (lf 13946297033705294348346)) (node (node (lf 1286173) (lf 7896026197850478526480) (lf 1286173) (lf 1286173)) (node (lf 516153) (lf 725156514947497992) (lf 516153) (lf 516153)) (node (lf 8389369947) (lf 9224254819355742208012) (lf 8389369947) (lf 8389369947)) (lf 3449251))) (node (node (node (lf 13221798021) (lf 3506491) (lf 13221798021) (lf 13221798021)) (node (lf 12416524455) (lf 7527091322972686172188) (lf 12416524455) (lf 12416524455)) (node (lf 113263389532354) (lf 1157560354500165658) (lf 113263389532354) (lf 113263389532354)) (node (lf 16711753897) (lf 7748542322750639390746) (lf 16711753897) (lf 16711753897))) (node (node (lf 918828892453732493) (lf 3178861) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879686289) (lf 9150422816960100646942) (lf 11879686289) (lf 11879686289)) (node (lf 1522266157846528083) (lf 134151224066156) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139104664461493) (lf 909834884116725828) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14295670941) (lf 981891932693938220) (lf 14295670941) (lf 14295670941)) (node (lf 12685107355) (lf 7896134305132256542774) (lf 12685107355) (lf 12685107355)) (node (lf 5973286937) (lf 9076707886164538376200) (lf 5973286937) (lf 5973286937)) (lf 68727732084829)) (node (node (lf 4228112411) (lf 6715317487938654404632) (lf 4228112411) (lf 4228112411)) (node (lf 2105529) (lf 1098953084527083528) (lf 2105529) (lf 2105529)) (node (lf 14832738461) (lf 7231817309306648477710) (lf 14832738461) (lf 14832738461)) (lf 3408145))) (node (node (node (lf 9740205152083657170948) (lf 3211591) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1417261) (lf 8043708243428550230044) (lf 1417261) (lf 1417261)) (node (lf 121509793849541) (lf 1157560355171254308) (lf 121509793849541) (lf 121509793849541)) (node (lf 68727060930637) (lf 7453232293481722200100) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9961593105863934074890) (lf 3309941) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 16443187381) (lf 7896161313535881281566) (lf 16443187381) (lf 16443187381)) (node (lf 51132995625029) (lf 7748263089678137262088) (lf 51132995625029) (lf 51132995625029)) (node (lf 140204444672183) (lf 9224317903835385970762) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 152837888065566) (lf 7526956208386795044880) (lf 152837888065566) (lf 152837888065566)) (node (lf 12685107381) (lf 8855419042361449857082) (lf 12685107381) (lf 12685107381)) (node (lf 52232909905947) (lf 7453124193896525578252) (lf 52232909905947) (lf 52232909905947)) (lf 14093889002893308837950)) (node (node (lf 270361) (lf 9297870665461944008728) (lf 270361) (lf 270361)) (node (lf 1459212463588810756) (lf 1157540562351046668) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 14967038159) (lf 7453232281387094294542) (lf 14967038159) (lf 14967038159)) (lf 3195163))) (node (node (node (lf 7379454317793767399558) (lf 3490125) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11142112670088899641358) (lf 6862972508620426952734) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 12322848423588720623630) (lf 1157560355305472038) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 17047339182) (lf 9224281854147646013476) (lf 17047339182) (lf 17047339182))) (node (node (lf 9346855575561) (lf 3244411) (lf 9346855575561) (lf 9346855575561)) (node (lf 104465954168998) (lf 7896134297435675148328) (lf 104465954168998) (lf 104465954168998)) (node (lf 16443449557) (lf 6125012661583527231496) (lf 16443449557) (lf 16443449557)) (lf 13872528070710259286072)) (node (node (lf 50029859659787) (lf 8043492064049366286352) (lf 50029859659787) (lf 50029859659787)) (node (lf 8523341879) (lf 9372081009808703979598) (lf 8523341879) (lf 8523341879)) (node (lf 122610245066907) (lf 7453223273088327909388) (lf 122610245066907) (lf 122610245066907)) (lf 2105597)) (node (node (lf 125906229502117) (lf 9298077831044803428376) (lf 125906229502117) (lf 125906229502117)) (node (lf 21878194248) (lf 882783600947789838) (lf 21878194248) (lf 21878194248)) (node (lf 2105567) (lf 9224281842053018107918) (lf 2105567) (lf 2105567)) (lf 3260709)))) (node (node (node (node (lf 2483134469) (lf 3326257) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663461) (lf 9297870667660967264284) (lf 26940786663461) (lf 26940786663461)) (node (lf 50032947060747) (lf 909811792090505242) (lf 50032947060747) (lf 50032947060747)) (node (lf 16443547845) (lf 7453232287984164061210) (lf 16443547845) (lf 16443547845))) (node (node (lf 80999653353768227677749252) (lf 3440993) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7583703087) (lf 7896026205547059920926) (lf 7583703087) (lf 7583703087)) (node (lf 14027448521) (lf 1098989368410800202) (lf 14027448521) (lf 14027448521)) (node (lf 1675407239156768852) (lf 9224281855247157641254) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 12147957907) (lf 878304192388087836) (lf 12147957907) (lf 12147957907)) (node (lf 16711622837) (lf 8043618184630142189620) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568621101266) (lf 9002758780282980319240) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 139105067229371)) (node (node (lf 10478164998020239958042) (lf 8043618164838932889616) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 96718788214909369626001440) (lf 738678858701897736) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241820701) (lf 9076707888363561631756) (lf 6241820701) (lf 6241820701)) (lf 3383707))) (node (node (node (lf 91268995678343) (lf 3440961) (lf 91268995678343) (lf 91268995678343)) (node (lf 101716168319113) (lf 7600896313666168111132) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928820162635) (lf 747687708901818404) (lf 59928820162635) (lf 59928820162635)) (node (lf 136354744303784) (lf 9224281848650087874586) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 17043571204107) (lf 3309933) (lf 17043571204107) (lf 17043571204107)) (node (lf 3959873589) (lf 8043681222930297585694) (lf 3959873589) (lf 3959873589)) (node (lf 120410953392339) (lf 137449758998636) (lf 120410953392339) (lf 120410953392339)) (node (lf 9298276040563618513076) (lf 945863681135755332) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 954862087519273106) (lf 981891933365026870) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 16845889723) (lf 9371927874227233570870) (lf 16845889723) (lf 16845889723)) (node (lf 16711885015) (lf 9076743914961557405704) (lf 16711885015) (lf 16711885015)) (lf 68727329366077)) (node (node (lf 6375858207) (lf 7895909108658213191704) (lf 6375858207) (lf 6375858207)) (node (lf 9445588753034933305504) (lf 725157614727577612) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604059) (lf 9002704740385986658318) (lf 8523604059) (lf 8523604059)) (lf 3522833))) (node (node (node (lf 92919001325703) (lf 3342663) (lf 92919001325703) (lf 92919001325703)) (node (lf 11068316686594672459788) (lf 9298140883638609985564) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 990906280989769924) (lf 909818389160312865) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 13429788193594314408012) (lf 9076545771971115532324) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 113809185431687) (lf 3277175) (lf 113809185431687) (lf 113809185431687)) (node (lf 1098981675520925860) (lf 8855419026968287068190) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 12544308438262711230546) (lf 9224002615577585745928) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 135805995245751) (lf 9224471026222716846154) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14563877001) (lf 6862891436130552741904) (lf 14563877001) (lf 14563877001)) (node (lf 12685058221) (lf 9372026955618059157562) (lf 12685058221) (lf 12685058221)) (node (lf 67626072694811) (lf 9076437672385918910476) (lf 67626072694811) (lf 67626072694811)) (lf 17114816703)) (node (node (lf 1319065) (lf 7895963151853741735960) (lf 1319065) (lf 1319065)) (node (lf 117111478853765) (lf 1157559254048997388) (lf 117111478853765) (lf 117111478853765)) (node (lf 14966972575) (lf 9076545759876487626766) (lf 14966972575) (lf 14966972575)) (lf 3375389))) (node (node (node (lf 5033271307) (lf 3162451) (lf 5033271307) (lf 5033271307)) (node (lf 11879702695) (lf 7895990176750040891422) (lf 11879702695) (lf 11879702695)) (node (lf 14966972619) (lf 909834887673495620) (lf 14966972619) (lf 14966972619)) (node (lf 1657395039200477232) (lf 9224317882944665042980) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 82209907429036952849072140) (lf 3391869) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1107989974287311014) (lf 7527109346167288709164) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16443416773) (lf 693629116653715464) (lf 16443416773) (lf 16443416773)) (lf 16712130745)) (node (node (lf 10404368998033204142090) (lf 6715371526736136437776) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12819325111) (lf 9372026971011221946454) (lf 12819325111) (lf 12819325111)) (node (lf 138003407855819) (lf 9224110704167666089996) (lf 138003407855819) (lf 138003407855819)) (lf 3187075)) (node (node (lf 1026919682631049348) (lf 9372026936926361485336) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 5973286981) (lf 909805198712061966) (lf 5973286981) (lf 5973286981)) (node (lf 2105565) (lf 9224317870850037137422) (lf 2105565) (lf 2105565)) (lf 3211559))))) (node (node (node (node (node (lf 1106053) (lf 3408169) (lf 1106053) (lf 1106053)) (node (lf 161631833489447) (lf 6641539521041959993372) (lf 161631833489447) (lf 161631833489447)) (node (lf 14564270277) (lf 78073983500302) (lf 14564270277) (lf 14564270277)) (node (lf 2105553) (lf 9224470993237368012814) (lf 2105553) (lf 2105553))) (node (node (lf 15944059559947) (lf 3342675) (lf 15944059559947) (lf 15944059559947)) (node (lf 11745419407) (lf 6862999530218191224862) (lf 11745419407) (lf 11745419407)) (node (lf 1712209) (lf 1098986072023400516) (lf 1712209) (lf 1712209)) (node (lf 16846332147) (lf 9224480012531250675748) (lf 16846332147) (lf 16846332147))) (node (node (lf 114908697059469) (lf 3539325) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825639449) (lf 9372026947921477763116) (lf 3825639449) (lf 3825639449)) (node (lf 729175) (lf 7231862342004387381256) (lf 729175) (lf 729175)) (lf 69827377979483)) (node (node (lf 120407194820755) (lf 7895990169053459496976) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819292319) (lf 9372081028500401651824) (lf 12819292319) (lf 12819292319)) (node (lf 8191345281055680184474) (lf 9002758782482003574796) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3260675))) (node (node (node (lf 11074084997) (lf 3309875) (lf 11074084997) (lf 11074084997)) (node (lf 10920724719606218129416) (lf 8043555121041219354652) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 58829979607051) (lf 88521021685786) (lf 58829979607051) (lf 58829979607051)) (node (lf 16175112361) (lf 9224119719063502241818) (lf 16175112361) (lf 16175112361))) (node (node (lf 112710479126669) (lf 3162467) (lf 112710479126669) (lf 112710479126669)) (node (lf 7583703081) (lf 7379535385880762466334) (lf 7583703081) (lf 7583703081)) (node (lf 14027432081) (lf 115459526328402) (lf 14027432081) (lf 14027432081)) (node (lf 139104664576181) (lf 1098969576329019430) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12147990681) (lf 878304192522305566) (lf 12147990681) (lf 12147990681)) (node (lf 4094124059) (lf 9298140896832749518900) (lf 4094124059) (lf 4094124059)) (node (lf 5973401673) (lf 882780301003620360) (lf 5973401673) (lf 5973401673)) (lf 1144052860663513306)) (node (node (lf 103914386186381) (lf 7896134284241535614992) (lf 103914386186381) (lf 103914386186381)) (node (lf 2105535) (lf 909815644542287880) (lf 2105535) (lf 2105535)) (node (lf 14832853197) (lf 9224317869750525509644) (lf 14832853197) (lf 14832853197)) (lf 3178765))) (node (node (node (lf 22541666164741) (lf 3178821) (lf 22541666164741) (lf 22541666164741)) (node (lf 6789194545579406164104) (lf 9297996768450533867548) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 44535388872717) (lf 909817293339967524) (lf 44535388872717) (lf 44535388872717)) (node (lf 8255266891) (lf 1098962979259252762) (lf 8255266891) (lf 8255266891))) (node (node (lf 43433863553039) (lf 3457393) (lf 43433863553039) (lf 43433863553039)) (node (lf 1482805) (lf 9150503881753393463326) (lf 1482805) (lf 1482805)) (node (lf 8043744303020015894674) (lf 1157562559697469558) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023543) (lf 1107993268392394820) (lf 2023543) (lf 2023543))) (node (node (lf 5838725145) (lf 1144026468625399884) (lf 5838725145) (lf 5838725145)) (node (lf 4094124061) (lf 8043699252721969889338) (lf 4094124061) (lf 4094124061)) (node (lf 14564270233) (lf 9076897037348888281096) (lf 14564270233) (lf 14564270233)) (lf 1153060609606975676)) (node (node (lf 999887088878043278) (lf 6862900447727854010392) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 46734412161093) (lf 747686058225090572) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604047) (lf 7453223274187839537166) (lf 8523604047) (lf 8523604047)) (lf 3326231))) (node (node (node (lf 110511187435657) (lf 3244363) (lf 110511187435657) (lf 110511187435657)) (node (lf 12684992677) (lf 7379454321087469649950) (lf 12684992677) (lf 12684992677)) (node (lf 990906280989720716) (lf 945847189870624806) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 17114734767) (lf 9002893903664964468772) (lf 17114734767) (lf 17114734767))) (node (node (lf 113811198828687) (lf 3424633) (lf 113811198828687) (lf 113811198828687)) (node (lf 516151) (lf 9298239963929923944478) (lf 516151) (lf 516151)) (node (lf 134705007206611) (lf 7453124191697502322696) (lf 134705007206611) (lf 134705007206611)) (node (lf 1144050661371592886) (lf 9076897078030818508882) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 17044376608779) (lf 6420178585559972954128) (lf 17044376608779) (lf 17044376608779)) (node (lf 16980091037) (lf 9298140910026889052236) (lf 16980091037) (lf 16980091037)) (node (lf 138003542139091) (lf 7748326142271943819276) (lf 138003542139091) (lf 138003542139091)) (lf 9445881521099733975230)) (node (node (lf 1315079681447624741) (lf 7896026202248525037592) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 8412634141899923931268) (lf 1157515273717448718) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 761937) (lf 9002893891570336563214) (lf 761937) (lf 761937)) (lf 3522845)))) (node (node (node (node (lf 1597575) (lf 3522857) (lf 1597575) (lf 1597575)) (node (lf 100617059360903) (lf 7526983236581629083676) (lf 100617059360903) (lf 100617059360903)) (node (lf 14564270217) (lf 1107974028549603342) (lf 14564270217) (lf 14564270217)) (node (lf 1990885) (lf 7453223280784909303834) (lf 1990885) (lf 1990885))) (node (node (lf 15944059559941) (lf 3539285) (lf 15944059559941) (lf 15944059559941)) (node (lf 1433743) (lf 7896017198347805163550) (lf 1433743) (lf 1433743)) (node (lf 5436448841) (lf 1126007669787672644) (lf 5436448841) (lf 5436448841)) (node (lf 16846315731) (lf 9002893904764476096550) (lf 16846315731) (lf 16846315731))) (node (node (lf 7674638256168252850316) (lf 3473791) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639513) (lf 9371783754641110941742) (lf 8120639513) (lf 8120639513)) (node (lf 7986667603) (lf 9002749773083725561864) (lf 7986667603) (lf 7986667603)) (lf 69827243499579)) (node (node (lf 981886983952629915) (lf 7379517363785671557136) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17114325151) (lf 88521021857818) (lf 17114325151) (lf 17114325151)) (node (lf 9224371956382669815962) (lf 7748515293456293724172) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3326211))) (node (node (node (lf 13221601413) (lf 3359035) (lf 13221601413) (lf 13221601413)) (node (lf 97318121824393) (lf 9297969746852769595420) (lf 97318121824393) (lf 97318121824393)) (node (lf 12175328519691929477130) (lf 1098962980131733530) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 16712081609) (lf 9002893898167406329882) (lf 16712081609) (lf 16712081609))) (node (node (lf 774704907479523460) (lf 3309923) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11879702697) (lf 7896044219945569435678) (lf 11879702697) (lf 11879702697)) (node (lf 8855378520966094717072) (lf 1108000967859552338) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 139104933028021) (lf 9224471006431507546150) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14295670937) (lf 1080971123556745246) (lf 14295670937) (lf 14295670937)) (node (lf 67624193450011) (lf 7896107283534492270646) (lf 67624193450011) (lf 67624193450011)) (node (lf 8120901717) (lf 7748542312855034740744) (lf 8120901717) (lf 8120901717)) (lf 1144052310303523002)) (node (node (lf 8117414157133615939724) (lf 9372026932528314974224) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 2105533) (lf 141296371859464) (lf 2105533) (lf 2105533)) (node (lf 16980353237) (lf 9076897039547911536652) (lf 16980353237) (lf 16980353237)) (lf 3293455))) (node (node (node (lf 40134926016521) (lf 3293509) (lf 40134926016521) (lf 40134926016521)) (node (lf 1425580) (lf 9150503880653881835548) (lf 1425580) (lf 1425580)) (node (lf 100344827939109294114897932) (lf 1098968479837356068) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792478797) (lf 9224470999834437779482) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 43433863667727) (lf 3178869) (lf 43433863667727) (lf 43433863667727)) (node (lf 11363716799950966136868) (lf 8855364983772758523934) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1744981) (lf 6124949611188743929864) (lf 1744981) (lf 1744981)) (node (lf 1684412239320891446) (lf 945866979670638666) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 152837887868952) (lf 5829855753602429288464) (lf 152837887868952) (lf 152837887868952)) (node (lf 4094009373) (lf 8043708259921224646714) (lf 4094009373) (lf 4094009373)) (node (lf 51133398278219) (lf 6051171644292049518604) (lf 51133398278219) (lf 51133398278219)) (lf 14093889002893577470014)) (node (node (lf 1318945) (lf 7895918115857467949080) (lf 1318945) (lf 1318945)) (node (lf 1459212463857270853) (lf 909815644810723340) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070927) (lf 9076536752677232869390) (lf 14967070927) (lf 14967070927)) (lf 3473689))) (node (node (node (lf 7379382255801213173892) (lf 3375437) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1433647) (lf 7527046288075924013086) (lf 1433647) (lf 1433647)) (node (lf 6375989323) (lf 1098969579348983846) (lf 6375989323) (lf 6375989323)) (node (lf 17047617710) (lf 909817291930681380) (lf 17047617710) (lf 17047617710))) (node (node (lf 927837191354318991) (lf 3539321) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 7986405415) (lf 9371765736944066543656) (lf 7986405415) (lf 7986405415)) (node (lf 16443416787) (lf 9076437670186895654920) (lf 16443416787) (lf 16443416787)) (node (lf 66528440393785) (lf 1126035154961088620) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 50029725442059) (lf 7526983229984559317008) (lf 50029725442059) (lf 50029725442059)) (node (lf 8523341883) (lf 9372062994310682837068) (lf 8523341883) (lf 8523341883)) (node (lf 138003542139035) (lf 9224065668171392303116) (lf 138003542139035) (lf 138003542139035)) (lf 1056889)) (node (node (lf 99517413531813) (lf 7527172385566955733016) (lf 99517413531813) (lf 99517413531813)) (node (lf 179226167328840) (lf 1157516373229092878) (lf 179226167328840) (lf 179226167328840)) (node (lf 1827037) (lf 909805197302775822) (lf 1827037) (lf 1827037)) (lf 3178789)))) (node (node (node (node (lf 872488965) (lf 3440943) (lf 872488965) (lf 872488965)) (node (lf 100066833784966) (lf 8043492070646436053020) (lf 100066833784966) (lf 100066833784966)) (node (lf 58829174317131) (lf 747686059164614682) (lf 58829174317131) (lf 58829174317131)) (node (lf 2007269) (lf 9076536759274302636058) (lf 2007269) (lf 2007269))) (node (node (lf 42334217707533) (lf 3318163) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288719405) (lf 7527091324072197799966) (lf 3288719405) (lf 3288719405)) (node (lf 5436416017) (lf 111061479817290) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867061) (lf 909818391442309158) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1728659) (lf 963877532842246168) (lf 1728659) (lf 1728659)) (node (lf 16711622839) (lf 9372080992216517935150) (lf 16711622839) (lf 16711622839)) (node (lf 135804653068499) (lf 7453232278088559411208) (lf 135804653068499) (lf 135804653068499)) (lf 13946306040904549089338)) (node (node (lf 51129237069837) (lf 9371765723749927010320) (lf 51129237069837) (lf 51129237069837)) (node (lf 1056831) (lf 1157502079175065608) (lf 1056831) (lf 1056831)) (node (lf 6241869853) (lf 7748542315054057996300) (lf 6241869853) (lf 6241869853)) (lf 3482023))) (node (node (node (lf 9597689991) (lf 3350935) (lf 9597689991) (lf 9597689991)) (node (lf 11342766217) (lf 7896026204447548293148) (lf 11342766217) (lf 11342766217)) (node (lf 119860459299010) (lf 1125984577425514522) (lf 119860459299010) (lf 119860459299010)) (node (lf 136355549839560) (lf 909811794372542490) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 918828892453707908) (lf 3195245) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16174686381) (lf 9297996769550045495326) (lf 16174686381) (lf 16174686381)) (node (lf 185823237144659) (lf 141303619682412) (lf 185823237144659) (lf 185823237144659)) (node (lf 139104664330421) (lf 9002920942854914785348) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14295670917) (lf 981891933230809140) (lf 14295670917) (lf 14295670917)) (node (lf 16845873339) (lf 9371900852629469298742) (lf 16845873339) (lf 16845873339)) (node (lf 8120901657) (lf 9224281838754483224584) (lf 8120901657) (lf 8120901657)) (lf 68727732084797)) (node (node (lf 6375596059) (lf 6862891440528599253016) (lf 6375596059) (lf 6375596059)) (node (lf 1450145) (lf 1157559253780561928) (lf 1450145) (lf 1450145)) (node (lf 16980353181) (lf 7453178238191565750286) (lf 16980353181) (lf 16980353181)) (lf 3440913))) (node (node (node (lf 84122371432583) (lf 3227975) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926672416805) (lf 8043744272225569259548) (lf 59926672416805) (lf 59926672416805)) (node (lf 112713566560397) (lf 1125990077601628196) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930605) (lf 7748380198661611896868) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9961593105864873598986) (lf 3342709) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12685058213) (lf 8043735266125826129950) (lf 12685058213) (lf 12685058213)) (node (lf 64327135158341) (lf 630578721870413832) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775308983) (lf 1098989367538319434) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1253401) (lf 7895891089861657165840) (lf 1253401) (lf 1253401)) (node (lf 12685107373) (lf 9150566947541339553850) (lf 12685107373) (lf 12685107373)) (node (lf 67626341195803) (lf 7748272099076415275020) (lf 67626341195803) (lf 67626341195803)) (lf 17114816759)) (node (node (lf 270353) (lf 6715371531134182948888) (lf 270353) (lf 270353)) (node (lf 1459212463857246212) (lf 88520082161676) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 17114587351) (lf 7748380186566983991310) (lf 17114587351) (lf 17114587351)) (lf 3244315))) (node (node (node (lf 7379454317793767399556) (lf 3539277) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1360121175547961382) (lf 7379481342685233922078) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 14027448523) (lf 1125991177113255974) (lf 14027448523) (lf 14027448523)) (node (lf 1974385) (lf 945846088949710884) (lf 1974385) (lf 1974385))) (node (node (lf 44531361898509) (lf 3277179) (lf 44531361898509) (lf 44531361898509)) (node (lf 1107989974287311014) (lf 9372026945722454507560) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 134705007206597) (lf 7231817306008113594376) (lf 134705007206597) (lf 134705007206597)) (lf 13872528070710125068344)) (node (node (lf 50031738740763) (lf 8855148803294062952464) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228243487) (lf 9372026969911710318676) (lf 4228243487) (lf 4228243487)) (node (lf 138003676356811) (lf 7748371178268217606156) (lf 138003676356811) (lf 138003676356811)) (lf 2105593)) (node (node (lf 810742502202318980) (lf 9371864807339775852568) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 21878194254) (lf 1157532865903755278) (lf 21878194254) (lf 21878194254)) (node (lf 1826977) (lf 945833994321805326) (lf 1826977) (lf 1826977)) (lf 3309861)))) (node (node (node (node (lf 4630618117) (lf 3162419) (lf 4630618117) (lf 4630618117)) (node (lf 31338833174565) (lf 9371657643955939688476) (lf 31338833174565) (lf 31338833174565)) (node (lf 58829040082955) (lf 909815645750247450) (lf 58829040082955) (lf 58829040082955)) (node (lf 16443547813) (lf 7748380193164053757978) (lf 16443547813) (lf 16443547813))) (node (node (lf 81000833945388945089052676) (lf 3473761) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288703017) (lf 8043600158137004769310) (lf 3288703017) (lf 3288703017)) (node (lf 16174948559) (lf 1157559258209747018) (lf 16174948559) (lf 16174948559)) (node (lf 1675407239156768820) (lf 945847188461338662) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 14295441555) (lf 981891931620196380) (lf 14295441555) (lf 14295441555)) (node (lf 12416524441) (lf 9297996781644673400884) (lf 12416524441) (lf 12416524441)) (node (lf 135254427492562) (lf 9076545756577952743432) (lf 135254427492562) (lf 135254427492562)) (lf 140204578857179)) (node (node (lf 85837127663781805736280076) (lf 7896125277042280857616) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564861) (lf 747686057956655112) (lf 1564861) (lf 1564861)) (node (lf 8389369933) (lf 9224281840953506480140) (lf 8389369933) (lf 8389369933)) (lf 3178761))) (node (node (node (lf 1122313) (lf 3473729) (lf 1122313) (lf 1122313)) (node (lf 12416524453) (lf 7822257242551085383708) (lf 12416524453) (lf 12416524453)) (node (lf 59928551710789) (lf 1157516374705487908) (lf 59928551710789) (lf 59928551710789)) (node (lf 136355549610152) (lf 945840591391571994) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 25839664226315) (lf 3342701) (lf 25839664226315) (lf 25839664226315)) (node (lf 168229171806260) (lf 9298059819944828796958) (lf 168229171806260) (lf 168229171806260)) (node (lf 133605092925651) (lf 141304022384748) (lf 133605092925651) (lf 133605092925651)) (node (lf 9298276040563618382004) (lf 9002956971651933814852) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 954862087250788484) (lf 1144021519950659638) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 138001528610971) (lf 9372026953419035902006) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564384921) (lf 9224317867551502254088) (lf 14564384921) (lf 14564384921)) (lf 114852675792889672658288700)) (node (node (lf 86441664369572614550798350) (lf 8043483061248158040088) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1614019) (lf 1157503178955145228) (lf 1614019) (lf 1614019)) (node (lf 6376087583) (lf 9076491716680959082510) (lf 6376087583) (lf 6376087583)) (lf 3211543))) (node (node (node (lf 110511187370119) (lf 3457353) (lf 110511187370119) (lf 110511187370119)) (node (lf 11068532865974057410572) (lf 9371927859933582409756) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 8117504253868195217548) (lf 909818394999078950) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13429788193594314407980) (lf 9224119724561060380708) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 96217938927759) (lf 3309943) (lf 96217938927759) (lf 96217938927759)) (node (lf 1499191) (lf 9150566932148176764958) (lf 1499191) (lf 1499191)) (node (lf 12544308438262711230532) (lf 5682236760618164142088) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 140204310192311) (lf 9224480033421971603530) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14564139161) (lf 7379400270195359711248) (lf 14564139161) (lf 14564139161)) (node (lf 12685058205) (lf 9372026963314640552008) (lf 12685058205) (lf 12685058205)) (node (lf 67626072629275) (lf 9224011624975863758860) (lf 67626072629275) (lf 67626072629275)) (lf 140204578693311)) (node (node (lf 1319057) (lf 7527046284777389129752) (lf 1319057) (lf 1319057)) (node (lf 125908377247941) (lf 1107974028415385612) (lf 125908377247941) (lf 125908377247941)) (node (lf 17114587295) (lf 9224119712466432475150) (lf 17114587295) (lf 17114587295)) (lf 3391773))) (node (node (node (lf 1812062219) (lf 3195219) (lf 1812062219) (lf 1812062219)) (node (lf 11879702671) (lf 8043564129339985739806) (lf 11879702671) (lf 11879702671)) (node (lf 122609439694991) (lf 909834885526011972) (lf 122609439694991) (lf 122609439694991)) (node (lf 13577380161132188794928) (lf 1098968476817391652) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 82209907429036952849072136) (lf 3416479) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 135252682399910) (lf 8043618180232095678508) (lf 135252682399910) (lf 135252682399910)) (node (lf 9003002018649834406084) (lf 9002704737087451774984) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16712114361)) (node (node (lf 10404369013426366930954) (lf 7379454313390888255504) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12819325103) (lf 9372081014206750490710) (lf 12819325103) (lf 12819325103)) (node (lf 120410684874907) (lf 7231871351402665394188) (lf 120410684874907) (lf 120410684874907)) (lf 3195139)) (node (node (lf 1368103) (lf 9372080980121890029592) (lf 1368103) (lf 1368103)) (node (lf 4899512329) (lf 1157536164438687758) (lf 4899512329) (lf 4899512329)) (node (lf 1810593) (lf 1098956382189486094) (lf 1810593) (lf 1810593)) (lf 3227943))))) (node (node (node (node (node (lf 1204357) (lf 3424553) (lf 1204357) (lf 1204357)) (node (lf 161631833538599) (lf 6715326497336932417564) (lf 161631833538599) (lf 161631833538599)) (node (lf 119310502109321) (lf 141296774512654) (lf 119310502109321) (lf 119310502109321)) (node (lf 1712289) (lf 9224480000436622770190) (lf 1712289) (lf 1712289))) (node (node (lf 24740152582155) (lf 3391829) (lf 24740152582155) (lf 24740152582155)) (node (lf 1433767) (lf 7379508364282998194206) (lf 1433767) (lf 1433767)) (node (lf 5436465229) (lf 1157559257807093828) (lf 5436465229) (lf 5436465229)) (node (lf 16443662547) (lf 7453367402570055188518) (lf 16443662547) (lf 16443662547))) (node (node (lf 97316511015049) (lf 3359103) (lf 97316511015049) (lf 97316511015049)) (node (lf 8120639541) (lf 9372080991117006307372) (lf 8120639541) (lf 8120639541)) (node (lf 6376054867) (lf 7453223270889304653832) (lf 6376054867) (lf 6376054867)) (lf 69827377979451)) (node (node (lf 120409073901723) (lf 8043564121643404345360) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325175) (lf 9372081032898448162936) (lf 17114325175) (lf 17114325175)) (node (lf 9224371956933029675162) (lf 9076545758776975998988) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3285391))) (node (node (node (lf 13221568645) (lf 3326259) (lf 13221568645) (lf 13221568645)) (node (lf 101716168335525) (lf 6862972507520915324956) (lf 101716168335525) (lf 101716168335525)) (node (lf 12175328519692063703115) (lf 141297579819034) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 16711983305) (lf 7453367395972985421850) (lf 16711983305) (lf 16711983305))) (node (node (lf 112711552868493) (lf 3195235) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703057) (lf 7527109338470707314718) (lf 7583703057) (lf 7583703057)) (node (lf 16174948553) (lf 141301337915474) (lf 16174948553) (lf 16174948553)) (node (lf 134706483601589) (lf 1107976775717978150) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14295474329) (lf 927848736225869854) (lf 14295474329) (lf 14295474329)) (node (lf 67624059232283) (lf 9372026952319524274228) (lf 67624059232283) (lf 67624059232283)) (node (lf 8120901719) (lf 9002893888271801679880) (lf 8120901719) (lf 8120901719)) (lf 1144052860663513274)) (node (node (lf 121506572230797) (lf 8043708236831480463376) (lf 121506572230797) (lf 121506572230797)) (node (lf 1548473) (lf 945844441561317384) (lf 1548473) (lf 1548473)) (node (lf 16980353243) (lf 1098955282677858316) (lf 16980353243) (lf 16980353243)) (lf 3244301))) (node (node (node (lf 40133852209157) (lf 3195205) (lf 40133852209157) (lf 40133852209157)) (node (lf 12550791341) (lf 9371783744745506291740) (lf 12550791341) (lf 12550791341)) (node (lf 59929625468997) (lf 945846092506480676) (lf 59929625468997) (lf 59929625468997)) (node (lf 1630370142566047818) (lf 1107970178648211482) (lf 1630370142566047818) (lf 1630370142566047818))) (node (node (lf 25840603750411) (lf 3482023) (lf 25840603750411) (lf 25840603750411)) (node (lf 4094074917) (lf 9371864810638310735902) (lf 4094074917) (lf 4094074917)) (node (lf 8929188018558074372242) (lf 5239505895649074839560) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69827109511255) (lf 1126007667170312260) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 5838921753) (lf 1135026965952036954) (lf 5838921753) (lf 5838921753)) (node (lf 8389107771) (lf 9150503897146556252218) (lf 8389107771) (lf 8389107771)) (node (lf 16711884953) (lf 9224470989938833129480) (lf 16711884953) (lf 16711884953)) (lf 1153060609606779068)) (node (node (lf 999903581619609754) (lf 7379409281792660979736) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 42336097181701) (lf 1157516373094875148) (lf 42336097181701) (lf 42336097181701)) (node (lf 6375989279) (lf 7748371179367729233934) (lf 6375989279) (lf 6375989279)) (lf 3375385))) (node (node (node (lf 110512261177481) (lf 3260747) (lf 110512261177481) (lf 110512261177481)) (node (lf 11611185293) (lf 7895963155152276619294) (lf 11611185293) (lf 11611185293)) (node (lf 1695823) (lf 1157540564095877158) (lf 1695823) (lf 1695823)) (node (lf 16174932143) (lf 9076680879959936892964) (lf 16174932143) (lf 16174932143))) (node (node (lf 783713206245908614) (lf 3449251) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 450599) (lf 9372026940224896368670) (lf 450599) (lf 450599)) (node (lf 14832804051) (lf 7748272096877392019464) (lf 14832804051) (lf 14832804051)) (node (lf 1144050111280234678) (lf 9224471030620763357266) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 32437673631771) (lf 6715326490739862650896) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341815) (lf 9371927886321861476428) (lf 4228341815) (lf 4228341815)) (node (lf 121510733439131) (lf 693631315676971020) (lf 121510733439131) (lf 121510733439131)) (lf 2105473)) (node (node (lf 1315075283132653572) (lf 9371765728147973521432) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 8412670170696942895236) (lf 747675606019481614) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 729169) (lf 9076680867865308987406) (lf 729169) (lf 729169)) (lf 3359007)))) (node (node (node (node (lf 1597587) (lf 3391789) (lf 1597587) (lf 1597587)) (node (lf 819750800968704134) (lf 7600770212876601507868) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 972891882211803272) (lf 1157560353694859278) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1876163) (lf 7748371185964799000602) (lf 1876163) (lf 1876163))) (node (node (lf 42332338626565) (lf 3359067) (lf 42332338626565) (lf 42332338626565)) (node (lf 105015105872015) (lf 8043591150937750011934) (lf 105015105872015) (lf 105015105872015)) (node (lf 7583965261) (lf 945866977925742625) (lf 7583965261) (lf 7583965261)) (node (lf 1126035163149394130) (lf 9076680881059448520742) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 7674638256168252850312) (lf 3506559) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416639157) (lf 9371864819434403758126) (lf 12416639157) (lf 12416639157)) (node (lf 778327) (lf 9076536749378697986056) (lf 778327) (lf 778327)) (lf 67627146502203)) (node (node (lf 981886983818403986) (lf 7527091316375616405520) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 9371806279240076607646) (lf 141303619682337) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6241869909) (lf 882782500026875916) (lf 6241869909) (lf 6241869909)) (lf 3350935))) (node (node (node (lf 1351813) (lf 3440955) (lf 1351813) (lf 1351813)) (node (lf 11879653543) (lf 6863008536317934354460) (lf 11879653543) (lf 11879653543)) (node (lf 12175328519692063694858) (lf 1157559254988521498) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16712081577) (lf 9076680874462378754074) (lf 16712081577) (lf 16712081577))) (node (node (lf 918820095555379332) (lf 3342691) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11879702673) (lf 8043618172535514284062) (lf 11879702673) (lf 11879702673)) (node (lf 1728595) (lf 1157560358258262098) (lf 1728595) (lf 1728595)) (node (lf 136905641074869) (lf 9224480013630762303526) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12147990661) (lf 1135014319085289502) (lf 12147990661) (lf 12147990661)) (node (lf 8254873627) (lf 9371846809433940754486) (lf 8254873627) (lf 8254873627)) (node (lf 5973385241) (lf 909801898767892488) (lf 5973385241) (lf 5973385241)) (lf 2072701)) (node (node (lf 1302559) (lf 9372080975723843518480) (lf 1302559) (lf 1302559)) (node (lf 1515697) (lf 1098953083653988360) (lf 1515697) (lf 1515697)) (node (lf 14832803997) (lf 6051225688587089690638) (lf 14832803997) (lf 14832803997)) (lf 3326223))) (node (node (node (lf 40134926082057) (lf 3342661) (lf 40134926082057) (lf 40134926082057)) (node (lf 1523884) (lf 9298077833243826683932) (lf 1523884) (lf 1523884)) (node (lf 114912724082885) (lf 1157559255659610148) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792478765) (lf 9224480007033692536858) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9961448981879765196810) (lf 3228021) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 12416622757) (lf 9150512888952648220702) (lf 12416622757) (lf 12416622757)) (node (lf 48933972369477) (lf 7231754255613330292744) (lf 48933972369477) (lf 48933972369477)) (node (lf 1684415537855774774) (lf 9002956974950468698186) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 152837888065560) (lf 6715299469142098378768) (lf 152837888065560) (lf 152837888065560)) (node (lf 8389107757) (lf 8043735281518988918842) (lf 8389107757) (lf 8389107757)) (node (lf 51133398278171) (lf 6124958620587021942796) (lf 51133398278171) (lf 51133398278171)) (lf 115457138711704186634616894)) (node (node (lf 270367) (lf 8043492068447412797464) (lf 270367) (lf 270367)) (node (lf 11953868503918762827780) (lf 909804099200434188) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 17114587355) (lf 9224110705267177717774) (lf 17114587355) (lf 17114587355)) (lf 3490073))) (node (node (node (lf 7379454313395251101828) (lf 3391821) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26941189316623) (lf 7895981169550786134046) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302214671) (lf 1157559255793827878) (lf 5302214671) (lf 5302214671)) (node (lf 16107815086) (lf 9002920925262728740900) (lf 16107815086) (lf 16107815086))) (node (node (lf 927837191354310790) (lf 3187075) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 135802102669479) (lf 8043618178033072422952) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704738771141) (lf 9224011622776840503304) (lf 134704738771141) (lf 134704738771141)) (node (lf 13872528070710259515448) (lf 9224480056511715786868) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 50031738724379) (lf 7600770206279531741200) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228309039) (lf 9372081008709192351820) (lf 4228309039) (lf 4228309039)) (node (lf 122610245066955) (lf 6125057699778824273932) (lf 122610245066955) (lf 122610245066955)) (lf 1056881)) (node (node (lf 125905692598437) (lf 7896107267041817853976) (lf 125905692598437) (lf 125905692598437)) (node (lf 179226167328840) (lf 882783596853862414) (lf 179226167328840) (lf 179226167328840)) (node (lf 1827033) (lf 9002920913168100835342) (lf 1827033) (lf 1827033)) (lf 3195173)))) (node (node (node (node (lf 2483101701) (lf 3457327) (lf 2483101701) (lf 2483101701)) (node (lf 100067236438150) (lf 8855148809891132719132) (lf 100067236438150) (lf 100067236438150)) (node (lf 43435877294091) (lf 1157516374034399258) (lf 43435877294091) (lf 43435877294091)) (node (lf 1876165) (lf 9224110711864247484442) (lf 1876165) (lf 1876165))) (node (node (lf 42333143932933) (lf 3375457) (lf 42333143932933) (lf 42333143932933)) (node (lf 3288719401) (lf 7600878300367170224158) (lf 3288719401) (lf 3288719401)) (node (lf 7583965201) (lf 141300801044554) (lf 7583965201) (lf 7583965201)) (node (lf 66528305913909) (lf 9002920926362240368678) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14161240211) (lf 981891931351760920) (lf 14161240211) (lf 14161240211)) (node (lf 12416622761) (lf 7896026217641687826484) (lf 12416622761) (lf 12416622761)) (node (lf 1108007568621101266) (lf 7748380183268449107976) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 140204713140467)) (node (node (lf 10478020867438799962124) (lf 7379535378184181071888) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 499761) (lf 725157614459142152) (lf 499761) (lf 499761)) (node (lf 6241820749) (lf 909804097791148044) (lf 6241820749) (lf 6241820749)) (lf 3514795))) (node (node (node (lf 11208302727) (lf 3375425) (lf 11208302727) (lf 11208302727)) (node (lf 97318121808009) (lf 8043600157037493141532) (lf 97318121808009) (lf 97318121808009)) (node (lf 119860593516738) (lf 1125988427864424474) (lf 119860593516738) (lf 119860593516738)) (node (lf 136355549839528) (lf 9002920919765170602010) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 7527046286980976582788) (lf 3244397) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11879653521) (lf 9371783745845017919518) (lf 11879653521) (lf 11879653521)) (node (lf 185823505580115) (lf 135250735710316) (lf 185823505580115) (lf 185823505580115)) (node (lf 134705544077493) (lf 9076707919149887209540) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 810733705035399300) (lf 918841538581725238) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 138001394393243) (lf 9298122883533751631926) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564384981) (lf 945830695786921992) (lf 14564384981) (lf 14564384981)) (lf 68727732019293)) (node (node (lf 52228882915343) (lf 7379400274593406222360) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105521) (lf 1107974028146950152) (lf 2105521) (lf 2105521)) (node (lf 6376087639) (lf 7748326143371455447054) (lf 6376087639) (lf 6376087639)) (lf 3457297))) (node (node (node (lf 92918464454791) (lf 3260743) (lf 92918464454791) (lf 92918464454791)) (node (lf 59927477723173) (lf 8855419025868775440412) (lf 59927477723173) (lf 59927477723173)) (node (lf 121509793849485) (lf 882796797234806822) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129722466349) (lf 747687705345048612) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 87420906365063) (lf 3211639) (lf 87420906365063) (lf 87420906365063)) (node (lf 16443220149) (lf 8043744273325080887326) (lf 16443220149) (lf 16443220149)) (node (lf 64327403610181) (lf 9002641686692668473352) (lf 64327403610181) (lf 64327403610181)) (node (lf 140204310421719) (lf 1107996566927278154) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10330573028833030774792) (lf 5829873768000938803216) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12685107357) (lf 9298140900131284402234) (lf 12685107357) (lf 12685107357)) (node (lf 67626072694859) (lf 639588120148426764) (lf 67626072694859) (lf 67626072694859)) (lf 140204578889919)) (node (node (lf 1319071) (lf 7379454317788934766616) (lf 1319071) (lf 1319071)) (node (lf 117111747322053) (lf 141296640294924) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967038111) (lf 747675610717143054) (lf 14967038111) (lf 14967038111)) (lf 3277083))) (node (node (node (lf 1006739467) (lf 3359055) (lf 1006739467) (lf 1006739467)) (node (lf 1360121175547961358) (lf 7527055295275178770462) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 114912858300559) (lf 1157562554328760358) (lf 114912858300559) (lf 114912858300559)) (node (lf 1657395039200706640) (lf 9002956954059747770404) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 44533509398537) (lf 3309947) (lf 44533509398537) (lf 44533509398537)) (node (lf 135252682408119) (lf 9372080988917983051816) (lf 135252682408119) (lf 135252682408119)) (node (lf 14832804037) (lf 7453178234893030866952) (lf 14832804037) (lf 14832804037)) (lf 16712130805)) (node (node (lf 50031738707979) (lf 9150296708473952649232) (lf 50031738707979) (lf 50031738707979)) (node (lf 8523341871) (lf 9372081013107238862932) (lf 8523341871) (lf 8523341871)) (node (lf 122610245001371) (lf 738667311950757900) (lf 122610245001371) (lf 122610245001371)) (lf 2105585)) (node (node (lf 1026915284316102788) (lf 7896134288639582126104) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1646665) (lf 909805195020738574) (lf 1646665) (lf 1646665)) (node (lf 1810649) (lf 9002956941965119864846) (lf 1810649) (lf 1810649)) (lf 3326245)))) (node (node (node (node (lf 4630814725) (lf 3195187) (lf 4630814725) (lf 4630814725)) (node (lf 22542605918217) (lf 6862945485923151052828) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829979639883) (lf 909811795781828634) (lf 58829979639883) (lf 58829979639883)) (node (lf 15369543845) (lf 747682207786909722) (lf 15369543845) (lf 15369543845))) (node (node (lf 81000834017446539126980612) (lf 3490145) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288702993) (lf 8855256897381701435422) (lf 3288702993) (lf 3288702993)) (node (lf 14027448465) (lf 1107996569813041226) (lf 14027448465) (lf 14027448465)) (node (lf 1675405039931916340) (lf 9002956955159259398182) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 12147990675) (lf 878294296917508126) (lf 12147990675) (lf 12147990675)) (node (lf 16711622825) (lf 7822338320538517733428) (lf 16711622825) (lf 16711622825)) (node (lf 135254830153943) (lf 9224119709167897591816) (lf 135254830153943) (lf 135254830153943)) (lf 140204578857147)) (node (node (lf 10478164998020239958028) (lf 8043699229632225706000) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1564857) (lf 1157516372826439688) (lf 1564857) (lf 1564857)) (node (lf 6241755165) (lf 945832894810177548) (lf 6241755165) (lf 6241755165)) (lf 3211529))) (node (node (node (lf 13745036271621) (lf 3506497) (lf 13745036271621) (lf 13745036271621)) (node (lf 11342749833) (lf 8043618171436002656284) (lf 11342749833) (lf 11342749833)) (node (lf 42336231399437) (lf 882795697723179044) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117024664285675688) (lf 9002956948562189631514) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 43431850270731) (lf 3285391) (lf 43431850270731) (lf 43431850270731)) (node (lf 20535754804) (lf 7600977379558972555294) (lf 20535754804) (lf 20535754804)) (node (lf 133605361377491) (lf 1108019659557224564) (lf 133605361377491) (lf 133605361377491)) (node (lf 9150688575524852891828) (lf 9076743947946906239044) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 954862087519223940) (lf 981891933633462330) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 16845856923) (lf 9372062982216054931510) (lf 16845856923) (lf 16845856923)) (node (lf 14564368585) (lf 1098953083654602760) (lf 14564368585) (lf 14564368585)) (lf 114852675792889672121417788)) (node (node (lf 105014032031887) (lf 6198817661073102192664) (lf 105014032031887) (lf 105014032031887)) (node (lf 1663171) (lf 725164211797442572) (lf 1663171) (lf 1663171)) (node (lf 6376054863) (lf 9224065669270903930894) (lf 6376054863) (lf 6376054863)) (lf 3227927))) (node (node (node (lf 110512261111943) (lf 3539273) (lf 110512261111943) (lf 110512261111943)) (node (lf 11068532865973856010252) (lf 9372026939125384740892) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 936861435992506508) (lf 909818392851595302) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13429734148749316948012) (lf 7453367401470543560740) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 113810124972175) (lf 3342711) (lf 113810124972175) (lf 113810124972175)) (node (lf 466999) (lf 9298140884738121613342) (lf 466999) (lf 466999)) (node (lf 119311307530437) (lf 6051171642093026263048) (lf 119311307530437) (lf 119311307530437)) (node (lf 1144050661371822294) (lf 1098993765584830546) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 119309428007049) (lf 7526974222785304559632) (lf 119309428007049) (lf 119309428007049)) (node (lf 16980091061) (lf 9372081006510169096264) (lf 16980091061) (lf 16980091061)) (node (lf 104575551798932480008470554) (lf 6051225687487578062860) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 17114783967)) (node (node (lf 1351717) (lf 7527055291976643887128) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 1125988426924900364) (lf 117111747289221) (lf 117111747289221)) (node (lf 778329) (lf 7453367389375915655182) (lf 778329) (lf 778329)) (lf 3440925))) (node (node (node (lf 5033287691) (lf 3227987) (lf 5033287691) (lf 5033287691)) (node (lf 1450159) (lf 8855220868584682405918) (lf 1450159) (lf 1450159)) (node (lf 13893197967) (lf 945863684692525124) (lf 13893197967) (lf 13893197967)) (node (lf 1974481) (lf 1107975676206350372) (lf 1974481) (lf 1974481))) (node (node (lf 82209907429036952849055752) (lf 3441021) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3825655833) (lf 8043699245025388494892) (lf 3825655833) (lf 3825655833)) (node (lf 1761367) (lf 9076491713382424199176) (lf 1761367) (lf 1761367)) (lf 9445854497302812229816)) (node (node (lf 10404369013426501148682) (lf 7895963147455695224848) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12819325087) (lf 9372026973210245202010) (lf 12819325087) (lf 12819325087)) (node (lf 138003407855771) (lf 7453232280287582666764) (lf 138003407855771) (lf 138003407855771)) (lf 3219847)) (node (node (lf 30239724216359) (lf 6198817663272125448220) (lf 30239724216359) (lf 30239724216359)) (node (lf 12101460473106039078920) (lf 945844441963970574) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1777873) (lf 1107963581578444814) (lf 1777873) (lf 1777873)) (lf 3260711))))))
set_option maxRecDepth 524288 in
private def p43097 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dc43ba8b3f175a41bc2048777167a41b433c88c30f26201c64183f7099a41ac293853513ce01a45768225003e41d61f9907387a641c67818850a0df0c2c1868aed00d2279a835cbad0ee21ddc59e906d0cf2230c3c988e50eea2cfc3b3906b0de519e63b88777167a1d9c33c506d854a0a9c5768067132941ae36287710c0217cc28f8511167141a63b88777167a1dcc5a083d71662194c2048baca0cf125c07f506586961d02831c3510b421bd43a0906191c6417e47e88faa0bb18141dc83b7014e044282dc6930a5a166437a905989b6401447150578d0e3c7a82ac7f5109b225442647d18f321f42829c60b108a414647788a4a09f17ec1dc83ad022606b2826cf3b04d5412e1d683a5181e0d02824c07f0855411e25c88818006220445f87848f3b23bc3ce480390063e3e7c783f2a08b045c00850438ee217643045041856207b4122503f8eda149c2db85ea8603149c3b6830106de1b241cd86f3201a20ea7efc4a11fbd402e805819ea07b1dc4336503b874a17cc0e450398c2e0fa2803c5eb200e137281bc5eb0e9e241c44b502983b240a281ac3c10a3140a62d49028a06720a4166503183b20d5c1bd83baa05f187c0fc502d8c3207e2815c247015940a62e68608a03b0ef424d85cd2046407430484310a7e0fa2813c20b048940962f985f50775408e2d185a507d1408641c839aa03f142c1f7501d8936120a80dc431090540660898188a02f085c1225015877a0f9a800d0010735404e0898136a023241c3ed500f8f32228a7a4c20905e51ef67a487bca01b1e4c472500b8bd61f7447e88989faf3f5c0cb425b8736096c41c880f91fa203a804c1d90b6602ac0d650079132401647e8886913f1e5c44f85eaa00717bc2414873914221ca800c837120f242448347d38fa63ffe47887bc9ffb39ec2ac8e729ff723f44144ff98d220b6a7fbc4b71feb05fc43f87d591b21f527f9c61707cd3fc612382109fdf13ec16d4fed83da09aa5e1cbc317820eea7f5c37b04a13fa61eb84fc9fcf076c7e5860107753f960cf82cd0fbe3f8e473882a9fc31a243094fdf87ae103a7eec6850c253f6e0f68fd986b60b6a0e1c1d703853f5e3f1839b0f2e20fa7eac5b10e913f4e167822703f13f4609b8fcf1e7d3ebe1de8fae9f9f15047e54fcd83b615140b04fcb83b605827e4c1d706fe070a7bbcf770ff53f1e432887e9f8b03547e088549f870efc7db47fd81aa1ff47e0c8d90f553efe1df84369f7b10e40574fbb8eaa1b9a7dcc3c11f6f00ec0084fb5822a0042416c90910591d4e3b487529f6723f43ee4fb18ede19ec1cd88c5118e20f27d7c4eb0991219e000817f0fae1e1c433842e9f5b21fc7d5c8d911e53ea613380ac91071874309478b91061a843c588d2916723bc4594fa785b207ea7d2cf4f04053e8e453860a9f431ffc3e0c8bf0f812c3e3bb87730ee22c545898653161d3e7e01084649f3b1a2c7a14f8b9f160fc27cdc89510b11e063c080029f3300d40744f979e561fe27cac1af02fd3e4e00187898f161e223c7c78f10053e4640183f51f1f1e3c42d4c0f83fa303c3448f429f131dfc42983f49f0f01f40d8817f01aa1f4c3d4c8f10f51303e60787730ee2183439383230eee19b41368f74981f1ddc3b88c0f0cd53dd61738c52998311bc7ba4c539e82081a607c7770ee61dc42338f870e521c9419186850d1a19b41368247051a303c1748f311e923e22607ccaf1866303c660807d18a63d8e28583f498a7214c42c877f0f161df440f880100063c9410180131ec6314a7c6c7770eea18d431b83f704320fc41018f8b90b222544004f8788ce1ddc3ba854b1f0e0efc2bd847f08623e346578c33181e01f47c7877f10a63e2a7c7c7750ee61df443e8003096e004c26683e91916135466086850d713e363bb87750ee20ba4336826d040e20043c588591f170fc41fb86349f131ddc3ba87fb10a608141f8821907ee18fa7c3c5fb0be616147c2c3c10d1a184a7c1c02700213e0628883f49eff14247bec3f51ef712e47bcc8531eef23c443e4f758c863c32432c8d910c93dce1ea8f71908a1dec3bcc77900053dbe28684b49edb099c0fd4f6b803e07aa7b4c1c715451fde3c787f69ecf0efc016845507d13d96781887a9dff000c77f81ea9ec708640fb4f6185d23d7e2848f4c9ebb1a543498f5b85823d2c25b4f59912a220a7abc09517ad22ae455860a9eab182c25b88ab91563d4e45f88809ea300bc0fd4f4f8c161fec47888a69e9b12e41618f4b910622544124f4991e2207a7a3c2e91e37182c78d82c29e8b00b40084f438eea1dc41d983a505e61b827a0c7fb0efe207c1614f3f805e04fa79ec05b02c13cee01780109e733bd440f4f37857e3cd640f8f338efe1fec1024f3185d20b0a797c8ab0c153c8e08a8f229e5b2074795c8ef0fd93ca67928f279e36182a792c2c905811e9647787a49e4700c4275813e9e43190c7844ef79dee219278fc7750ee613b435c4f1d8c160b0478dc8ab1e3322fc4114f17885a3c5600188651e2723643c04f1180b2043a787c101006a03aa786cf07085d21a644a88689e1710f42164f09885a3c1e3c188649e0b3be44314f0391de2112780c0031dff1fb447787789dfb00d40084efb914e3be647888528f071e0c454c8a90c153bde46c88a89deb23c43fd4ef38eee1dc4778c2870cd9) (q (ReplayFast.packedGroup 6 0x20e407d839b017206e40e58ac6965f14d40ab4b0f8c3a0b647a843018c0a0ee41db8067022107c63ba877116da1dcc5b7877716d20c045908b0f165e07b40f88b0314a2195465a81330d262d82597c6190eea1ddc31b4b1998d60ba465c4b0f8ee20c0416c8b2083e31dc41808b210ee62dbc3bb8b690c0a0ee41db81ed03e208fc5818111016e268a3fdc6190eee1dd41158636860318643ba877116da1dcc5b7877707660e941628695060232d435d86830c6e32e4115877f8ff631aa180c7750ee21dcc16286190eee2da430283b9076e0ecc1d2877f0d761a0c3438637047e08ac08882f5134606ec0ea82a70ee61dd43b8877716d22dbc32a8b0306962db430085f305762d2c1238b0f06022be628b8b628eff1dc43b98b6f0eee2da4324877f0c151fee17a82e903751dfe453877f10a61fec3ba877116da1dcc5b78695171e0d2c30c877716d218141dc83b70c6e18d410c823f04560fdc0888c6f1346080c10282a706020fca576c69516412a8e452860a9473182c77b842a93cf044c0084995a0aa079a49ec7dd11fa1f2242ec79511891b0e5a5870916cd1af6010826a816f064c1298655012202dc5eb46798eee1dd431b80690c6918fe463885c889b1b0c30686bc8543009477e41bb8eee1dd43b987710ece2d0459e8b3f089a2cbc24985311546279c0e9830d0c7e2be415086550cfa230c3c987cb02ae06ec04187711546279c2268b2f0c0a0ee41db803d009604444ca41bb8ee21ddc59e844d165e124c3ba8b3f0ee62d0431f8af90caa1d9c150867d118a1e5444e883d11821e443ee907b196a1a5458c8aa313ce0c340e986790a6204cc0dd8a388c7f1dc455189e70cf21dd459f844d165e1dcc5a0893d0c0a0ee41db83b3075a40cc34a8b19166a2cc431f826b024604d40998f69002202bc01e804f021e2bb401c90408c7f1ddc3ba81f303da18fa7b4c7710eee2cf43b98b410ca61dd459f844d165e2a8c4f3830d0a62124c3b3867703a63da44614b358ee21dd459f8aa313ce0c340e9844d165e14c43bb8b3d09262cd483180830156029c51c8995054e419c3d987b70f221e543ee883d113a06ea831cb350ee21dd459f8773168240cc34a8b191546279c1868777167a11345978531092618142fd83b7075a119413583c303be07b41ff8aed10be0a94112905d8f322032819c7710eea2cfc55189e7061a41ec3bb8b3d089a2cbc29884930ee62d043b386050bf632d437a865311d22cc43ca885d166a0ffc83183c308c92cd63b88aa313ce1134597803d009641744ca4aa38cf21dc43ba8b3f089a2cbc298877316821d9c1db83ad210e2cd40968127163228e41a583070dea2a8c471826b0f22077c8194b358cf21dc43ba8b3f0ee62cd45a05087a0f619e43b88777167a1dd459f877316822be432a8cb5166b1a5459a507b8eee1dd4226906ea0c7020c3b88777167a1dd459f844d165e14c42498767061a1bd447287931546074c3da8a390146265415380fe9547020c3b88777167a1dd459f844d165e14c43b98b410ece418c5518653132a029c5984b35825a2c6233cc771089a24f433c80311fe519e63b9877116821dd459f8b350d261ddc59e844d165e18142fd83b30cf22cc4232808320fe32d432a8af9014e02ac4ca8a3920f60c2c1838aed1fb62c62842c05b1f95420e08d8010a0ff1ddc3ba906f8c2a18d233cc653078a320a226c7710eea2cfc3bb8b3d0ee62d0449e86050c0219e401e906f1662194c2268b350d2632d4207906b8c3621be01883e8889b1dc43bb8b3d20de2cc424787731682194c2ce8775167e1d9c83f83c320d6420c4ca82a70cfa23043c8886f089a024c51c813309f62c6434a8cb4a1071dc43bb8679007a420630283b9076e043c06c80db0ce141ae83f83db07861dc43bb8b3d20de2cc424787731682194c2ce8775167e24f43b3906b0106113443788710f221e5446089010cfa0e5c3a086951632048c7a2506b8ee241bc5988679007a18141dc83b7022241ac4ca507f8cf200f4302907d8c02103a837c679007a1814300906f081d2a8e3b9877116820d442d08777167a125c15381d50eea2cfc3b383b9154541ee3b9877116820d442d08777167a125c15381d50eea2cfc3b383b90d2614b4551c6f511c623943c887930fba1ed444d819d01f617ac0b181b7017240ec551506f8ee21dcc5a0906f0eea2cfc3b383c307ae2cd4349852d0b3241e637a88e30f22221c26e5077850e085a835c7710eee2cf43b98b410ca624f45eb80931472413c008506981fe1ed47b4c7930f96055a0ddc7730ee22d043b385f307720e942d083510bd606741cd81bb02c63da233cc7710eee2cf43b98b410c0a17ec33c86550ca62be4598906f20d641a42328083014e02ac4ca8a3903aa0a9c2d0835120ce1ecc3c887dd033d41be3b88775167e18041d9830d20de3f2c4f3506b8ee21dd459f8b350a5a1dcc5a086930eee2cf433c86531662195457c8767076e0eb437a88e50f261ed4835905d176a265430a82a70d86419c135906d83da18da835c7710eea2cfc59a852d0ee62d0434987670dea23943c987b50eee2cf433c86531662195457c86050bf641b4833840908c9419e04180a7132a075483346798ee21dd459f8777167a1dcc5a08767175a41b433c88c30f262394837906b166a1a4c29686f4a0d7) (ReplayFast.packedGroup 6 0x1e4c47286f30d8a147a7b4c7730ee232d43ba8b8716ee1a5c5948f51004608fc0fb87770eea41b27a8c3b3075a0b6a79bc03120711dfe30a877e9def055c49e819e96d31b3c5b1c81f11af23c446b477f8efe1dcc3ba86b90d062d8c3b9877f0eea1ae434386850d063bdc576812f07660e945b44ef78eea1dcc30786110d7132f61978f1a997312d4650cf4b057d322e3c2800296c70ecc1d282f716c632e2625c02300211dfe5768b21004604bc3bb87750ee61dc483f861513461dfc34186e10d762b1c31b82dd058a0b6410c8067189607c479b8c6a98970edc1d680af04d51dfe30a8aed1642268c276812f0c0217cc1d983a50a2e0bd40dd89450efe1ddc3ba877118952da617b81bb16d210f41758c8a96d32bb459080230dde2da2576c3bd15d92d8e17581ba83e31ddc3b9877103e22d8c5c24b318d761ae409a8b3096d317ec2f983b3074a0044089858705ee10d40dd82eb19412d9e00881130b0d1dfe65c83b3074a1dfa094c1290021049e30e81f8824b1dd43b98127024a1132377c00d15da1bbc590c6050c02103c83f46ef825e1dd43b886010be60ecc1d280370dde183417981bb0dc22d9c4a2851f16412d9e5b387770eea1dc45b4865317052da601b87770eea1dc430085f307660e941798b6703761b8432989450a3e2da2377c0370dde04bc3bb87750ee218042f983b3074a2b1c34186870a2e0bec5b381bb128a312e590865317062da63648b7a96431dd43b98771170e1b245be4ac78eea1dcc35d81330d711bbe5908ac715f21dcc3b887770dde2e14002812f0eea0edc1d6863d00b202bc1358b6716c7195c5834b21958e1ddc3ba805f20dd2be6005800505b2187409b805b03f12b1e377800b000a0ecc56382d91fa12b1e002812f158e02bc4524ac78ee21ddc84048a58ee61dc43bb8b850c0a0ee41db83ad022209ac4d78b07012a195c5eb46ef801600141db83b3075a0e943778139027e0b647f38005025e0edc1d68055015e2b1a377c00b000a04bc1db83ad114a04dc528805b00aa02bc377861d158f09ac5b381f18eee1dc40f846ef800a1ddc3b883b7075a07e43774a51876e0ecc1d683a51fcd2296276800d15da1adc578803707660e9417981bb0c0217cc28c80350772072c09788a516cd25161738c72914b1ddc3b8865316f6052457346ef96ce09ac0f8c6530cb22c12097c7770eea1dc44a2812f03e2185457686ef00222c8431b46ef914a07c434880b701061dd43b88b6d0ee62dbc3b386010be60ee41d28113022a071c56381cf16c229442d08351033e1f743c888e30dea1bbc29386c515f12d863ba87730242047c2264b218c0a180483f8b0380be103a578c7770eea1814300840f0c692bb627d906a93eb0d0412848a58ee204bc4a2877516da0c2c186830715e227d459090830eea1dc45b6860107660c3484289f483e31ddc3b88b690ee62dbc576865503e21dd45b6876707660eb416d8b210d2a0c1c62788a504322c0c257905b16c213ac643801f132a0f52581c7750ee22db43b98b6f03e20ecc1d682db16421a546558b030a162d8a581c6010be61462452c77103e20ecc1d682db16421dd45b6877316de1a546278af103c61ddc31e83f716d22bb431b8617190e0f44422877b114a19243054aed83e21dd43b88b6d0ee62dbc1d983ad16060b6c5768cb496072c0c10c87770eea309e30a8636960707c46258771128a1dd45b6877316de309c5b08693196a1134835907f058a320c1fb801f16060f42613c1f118961dc43ba8b6d0ee62dbc2668c271906007c1ea8b3f108a0b1434a877b196a207443d86150d7613b43418685194e32e465e84b5096e1b2438482c2984f07c43ba877116da1dcc5b78c0716421a5427d8cb4980f0ecc1d68fee975b10241f24b3f87aa2c0e82a81e893471ddc3ba82350c6d02de09781f10ee225143b98b6f0eee2da41db83ad04d62c0c32a8b3f134602dc528904f00222d9c09781f10eee1dc45b4877316de0eb41db826b1606195459f89a3016e29444a2904f00222f5c62583b3175a03cc6038039048a31ac10f8af096cf0ecc1d2803718d62d2e17982e703752cfe0f887770ee22da43b98b6f075a0edc1358b030caa04bc4a286050be60ee41d28111021a00d4008904f14a2044c61381c7158e059c5a5904b18d608d41428212825f07c43b8877316de1ddc5b483b7075a04bc014826b160619540118bac83031e643dd412f805200f41d983b703e21dc40978af1048a00143b98b6f0eee2da430285fb07720eb413581111606268c32a8bd7012203cc5288c07035a0a14124818101cd04be01e81f10ee21dcc5b7877716d218141dc83b7075a00a413581111606268c32a8c4b17ae07840488b21025e294259ac82d11c11ece17981ba83e307c401587b3166a18640fb43ed87da2cf677d860a966b099c0f84b31824600423d9c1f100561dc43ba8b6d0ee62dbc3d986950d262c845b081ed026602d23d9c1f10056020c0ef87750ee22db43b98b6f0f66268c5988a51016a16841a881ed16420c1c0e88fe4966307c401587710ee62dbc3bb8b6901462c0c32a8cb5105318747d347b38ee21dcc5b7877716d21ecc0f68b030caa0b6465a47b38ee22c843ba877116da0c1c3b98b6f06961ddc5b48497054e07540f8808303be1d9c2f983b9074a0b3441487910f66))) (q (ReplayFast.packedGroup 6 0x208c005800502ce064c4fd813702860b1415e45278eee1dc44a483b707660eb41d2803500723f9c4fd814502861bbc30c8b7b03761b6c30941b98ee21ddc1d285f30772071c5738165036a06c40db8605076e0ecc1d68c4f11f623fc3c887931132149c01a803902223f9c12289ad13f606e457a45278ee61dc43bb8b850b4207440db877517061d9c30283b9076e04345de8be5135a006c24580030bd61e3429385311f1d313e3b88777036e1dcc5c28775170618142fd83b7075a3fe41358465160a0a547a88b270d2a313c12c8bda852b0d442d087670bf617cc348861b052a41ea7fcc7730ee21ddc5c283510b421dd45c1876707660eb481987411ff22c9a1f3c61f07cd41a623081f1025d3bde34a83070599309e0248af4910f1dc43bb8605076e0ee40db8111135a221c3ee8773170a16840e88775170617ec349852d2096137404983c3184d325e1a88b8f8b422e3a613c465016d2e3e0e8819e96c32dec36481ba84b713ec23241b78ee61dc43bb8b850eea2e0c12d8b270d2a325c5738b8f13f60c3429a80830ece0ecc1d2814303760bdc36286f111c61e443ee87b314be06840db47b383a6168482541b78ee21dd43bb8b83171e27ec18685350ece1dcc5c2825b164e1a5464b8ae7028606ec1d983a505ee1b1437888e30f2223ec1a58029036e25241d6801116c204846178b750b321cf4380832f15e1096e3d987770eea0ecc1d6825b0ff6309c16d4809918e2022589c02904ce07da563c1d31ded23963b987710eee2e142d0859914be04cc5ba425b8ee21ddc1d98ac71fb62c141d682db03be325c5738b8f13f6096c4724ac78ee21ddc64b8ae70eea2e0c5c789fb061a14d40e98773170a1d9c1d983a50d220b643bf8b13028606ec17b86c50d061bc447187910c2a2b1c52f85a120dd2c4e3b88777192e2b9c5c789fb0eea1dcc1d983a50c36301c35c868305ee239214ac7750ee613a434386b884b71dcc3b88777170a0d3c64b8ae70f661dd45c18b8f13f60c340e980830ece08245898375052a096a82cc8e70f9540ee01489e6992f06dc3b88777129200a40088113192d409e0148010a01720ec1cd4c978be60ee41d281c695e30d045ad47b3805206dc3b88777171e27ec4a480110eee1dc42f983b907660e9408987b291cb050c0dd459d8eee1dd43b883b7076618d430c90270cd912463bb87710cd506e615180490ee21dd43bb8b83061a14d43b3880711ca088c37981fd201506de3b887750eee2e0c5c789fb061a14d40418773170a25241d681b7072e0d441a5834f14be2c9c58281a102664024051812f135a1244820803d009601245ae8af51e6e18ac57841b78ee21dd43bb8b83171e27ec186853501061dcc5c28767077206dc2f285a10b32167452f8b75025e068409980ab014a2c9c58289ad0d2a0a7c64b903b15ce06e437a504183a641a20dcc1d311ca1e4c3da883b01f606e41cd4c978ee61dc43bb8b850eea2e0c0998b270d2a27ec30080351fbe2d7483f804b176906de3b887750eee2e0c5c789fb061a14d43b381b70072325c379900b8d8a1bba64bc7710eee2e3c4fd81d301061dcc5c285f307720ecc1d288e30f221f748258a5f03421ece0e38ae702861eca5fecb7502662c9a377c7770ee218042f983b3074a147c17d8b7b028e06ea0dbc7710eea1ddc5c18b8f13f614d40e980830ece181430085fb0be60ee41d281cb15ce06dc82c814516f6120c28c851f16e21a2c84286ef097613ac5bf845b025e104c8208c9717fa402c0f880c314be028c4d646ef801600145c787730ee21ddc5c2877517062dd409c869303421bba842c6050bf61dfc78f861b08b541663b887770be60e941dc81cb15ce2e3c4fd9059028a2dea82cc7710eee17cc3ba8b83171e27ec18685350ece180428c851f095e1b14842869109da1bc482c8b74a10b17cc30087710eee2e3c4fd83a50772072c573851f0d8a1464345800b0eea2e0c186853503a6020c3b98b8512921d9c0a181bb210a132481e820d007600f40ab906b0f921a54593879102661f748258a5ea10b1dc43bb85f3074a0ee40e58ae70ee62e143ba8b830c02146425d857d16ea1a4c377cc2f0362302a0dbc7710eee17cc1d283b903962b9c3b98b850eea2e0c30286010b7a171c2e18b7f16e22dec28c8483097615f42188b750dde1a4c61781b71815420e4a48010a1031dcc3b88777170a1dd45c186930d2a2dd40968b26971f0edc1d983ad074a3f9c01080830eee1dc44a48775171e004402d805d0c792e3e1dc87730ee21ddc5c2877517061d9c2fd85f3074a044c08a811d023604640e38b75164e113452f8ae70b321a4c1a58b8f209630bc3f181690f2e2dfc481907b8b0e1c0439e506f8c0a17ec3ee904b20db020c2324cab8eee1dc430085f3195614642858b7aa0d70c34378906782ae4196475906391421f3a82dc0390021412e1a8819ea0831ddc3b8848f090e2dc281cc115098d40ce34a9064969731bc1d983a516953f96011908300e13f463cb81d30f9e055a7d3c5eb01f61e5444e4f698c0a0ee41db80db02191e563ca87b6994f18042f983b907660e947e58c83806a072a461c6010be6045428c467d8ee61dc43ba8b8716ee14b44a5848f196a1d9c30286010be6320c1e284d516be329c20781151ed2183431584c715ee0a94185867d1186) (q (ReplayFast.packedGroup 6 0x3960b7816715c102de0db87710eee02dc52f80e50046413c4a480110ee21dd43bb8b83016e297c091812f024a27ec0e980e5007a1d9c29a906b0d8a18042f983b3074a00dc17d851f16c104be0728123025e00dc5a5412f836e1dc43bb80b714be0394011904f2105039609181b701ca04bc5ed40e581ca06dc2fd87730eea1814099825b089904ce3bb8771036e17ec05b8a5f02662dd44728775170604944fd830d0a6a039409187670c0a11941e19078825f1dc43bb8605076e0ee40db8111135a048c3008bb501e6302c52889fb00962d740978031081d04be3b88777036e048c05b8a5f209e25240088039169503963b887770c0a0edc1dc81b7022226b4091860107661dfc5da80e515ea01247e589fa82471dc43bb80b714be1dcc5c2877517061a4c34a8bfc81cb1dc43bb8605076e0ee40db8111135a03943b98b850eea2e0c0918b270d2a06dc1d687710eee1dfc5ed812f12920edc65a826b089200bc0f78c8707d213ac65540e5825e06dc3bb8771160a07c47ab40b7836e1dcc3b88777170a1dd45c1860507720edc1d983ad074a03940888fe7135a27ec05b812f01262e540248af50efe2f6c34a8b27024607c45eb4123876e0eb47f640b78c0a06dc05b85fb08c103963b987710eee2e141a885a10eea2e0c01e80e516ea048c14a89fb0a6a04d214ac123016e1dcc3b88777170a0d442d081d1036e1dd45c187670c0a17ec1db83ad210204b4593819b0fbe1f8c3c987971056240c77b874103be09ac8344123816e06dc3bb87710c0a17ec2f983b9074a058c0e38ae702ce05a45ad8b7f0b121614391812313f6420484284eb17b6321c64e845d087e04ba072c0b70ee61dc43bb8b8506a216843ba8b830ece17ec2f983b9074a1a4c29680e502c6071c573816916fe16242c28701095e1cf407bc8ff0f2603da072c7710eea1ddc5c1852d0ee62e1434980b706a216840e881b70ece18142fd819b0fbe1f8c3c987971112240c26e874107861174097877f08922f6a05bc0b7022603920dcc52d026b07441868157127a066a072c7710eea1ddc5c180e516ea14b43b98b850d2604d405b816306a216840e8819312921d9c011819b002204e43ee805b0f222bd4471830b0de9039609a80b70eee1dc40728b7f0afa06dc30286010bf6044c29387770ee2252430085f307720e940138011006a072c28c8ae716f605144fd908109f632aa09ac0b702261ddc3b880b702c606e45ba81350eea2e0c1db83a5075a0ecc7f389fb061a14d40728b7f0afa16043b98b8506a216840e8876703361f743c888e30dea1bcc34886c50d1d06e63b887750eee2e0c1db83a5075a0ecc7f389fb061a14d43b98b850ece1a4c443879111c61bd209ac7710eee0edc1d283ad07663f9c4fd80b701ca2dfc2be89490c0217cc09a80110a3206e45bd814515cd04d626687710eee0edc1d283ad07663f9c4fd8605077206dc08889ad016e03945bf857d002604d45ae804b172a2ea404984b710f600c43bd8ba3108a0f5209ac7750ee618042fd83db09fa04d430a86ba81cb152c07241b98be60e941dc81cb0eee1dd43b88601194e00e44fd85190dbe1bba095c0310021039605b8193036e1ddc3b889490be60ee41db83ad074a3efc089818b03960394071904d049902de20887770ee202dc5bf87710eee0e942f983b9038e2b9c2de81690ee62e141a885a103a20eb40cd87db0f36223c2b087010e122bc205bc7730ee21ddc5c283510b4207440db86050bf602dc09589fb2102066c61787e30efe1e5c481829508c904ae05b87710eee0e942f983b9038e2b9c3b98b850eea2e0c30085fb028a050c5bd81bb037204ac5ba84bb0b0e146c36d872682570c3429a83510b4207443b383b3074a1a4c0cd87dd02560bda0dcc7710eee0e942f983b9038e2b9c0a181450eea2e0c29a80b70a961dcc5c283510b420744191812316ea1a4c0cd87df0f263d3407bc88909b502de3b88777129202dc07b81b90021048e3b88777074a17cc1dc81c715ce1dcc5c289490eea2e0c3b386010bf614d4186814502862dec0dd84bb0a36161c36286db0e02184c09186910d2a13f4593861f180d048e1a885a10e7a418437840b78ee21ddc1d285f30772071c573816716b606d43b98b8506a216843ba8b830ece18041d683410e0215ec05b8b750246047459389fb0d2a0c1c29a81450e7a2dec47d851b02571e4436288e30de102de3b987710eee2e141a885a103a206dc3ba8b830ece18141dc83b70d2614b439e88fb11fe240c3c887930f2e1f2444c88890fc617ac26e904b088a02dc2188b71091612244d68b5d02220c04032803d15ea27ec185815681ef1dc43bb83a50be60ee40e38ae7036a06cc0958b750ee21dd43bb8b830a5a1dcc5c283510b4207440db87670c0a0ee41db83b3075a0e9401181111fce221c4d689fb0f220c343e488391132055c1cd80f70bd504ae3b88777074a17cc1dc81c715ce06dc30286010bf604ac01889fb028a2dec25d852789fa11943bf41b98ee21ddc1d285f30772071c57381b1036e25241db83b3075a149c0dc812f08663da44d68093177a00d401c8fe7172a091461389fa83731ddc3b8843103722dc2293c1b1032618041d985270f0a3f2c8408af918151e163bb877102ca18141db83b9036e04344d681b1177a023400187850f0e) (ReplayFast.packedGroup 6 0x18f41528244836f00c43b98771129606dc105801084b7200c102420b8ee21dcc1dc83b300be180401a816113fa00e42f983a505e62d040a38b7d0a323e7428f41b78c2e1dcc3b887770eea0ee42f983b3075a0e9408a81131186071c57581bb036e1b9431b86891e9227d20e4c46107c50486142825080d32e8c0998bb50ee61dc430085fb175213f426a8b7680c30c2c112405f80be3bcc03483b700c2185c3bb87750766091431b405f84161dc43b983b900be252c2f983a50ff6004412d81c9088901a6034860500c21ddc3ba8601081e0484152c6190c69082e0348061006200bc090c6050ee61dc42fd8465114a2dba034c05f0ee61dc44a583b90be60e94034812115d501a60348605076e0ee4030810f00be04cc3b98771129618042fd83b300520a9414a8011022a082c0b084fd02821fec7a842a58ee218143bb85f3090619aa14ac455015d065e1ff87bb1086217a034c05f0ee61dc44a58069204d048681d81c880d31dcc3b88069077217cc1d281a10242072457541218eea1ddc4618115037606dc306863480d3018402f87730ee2252c3028601081e00b4008811913fa1dc43b98605076e0ee4030810f135e020c05b82a7092e1dd45c385350c02103c186904100922bdc1d285f30342072457586170242230c08a820b1ece06ec3728209090614b2030c7730ee21dd45c38295032e0a541528409091e1dc43b98061135e075401e830111421ee407f84911196210c40687cf0eea2e1c1a68af700d22cbc4fe4491816e1d9c33d434d81061dcc3b886050bf60edc1d6822503be11941358b6f012a2c1a180c295091e0a9405b87670601018614a8409054a00f402f81330ee61dc43ba8b87077218141db8061021a019c032808315ee27f418581d30a6a0d342498b7709b62c1c0518a610922055c1a487cf165222847a8880b03be089226dc7710ee62dbc09980b70cae19f2249c7710ee604cc4a586010bf63ed427e434d8ee61dc43ba8b870a6a020c099894b0c0217ec05380a500222c1c530834d09222ddc08a84fc8923166c563448f807a1dcc3b88775170e02dc1dc8605076e179c2f28497091e26bc5b7810d00ce019405380a501062bdc4fe8b0714c20c2c1a68ac6854b02dc3b98771054a0a9c57b8067135d11161058aea852b1dcc3b885f3074a0ee40e58aeb00be252c3bb8775004618f411a801104171dd43b883b3074a045446182f30dca06ea02fc7730ee21dd45c380b70ece0ee430085f3074a017c5af84930a62082c01e81cb15d611144fe805500b626bc57b82a706160a5433d4445839e1dcc3b88775170e14c43b386010be60c340a28b7d0a3e1b1483386f2852b231446388e90de61b1428882948417017c3bb87750b3a18f202fc7770ee61dc430285f309b626bc24884670906017c105903c80bf02dc3b8877309b626bc24b82a70eea2e1c3b383b90c0217cc1d2805f00ba072c57b89fd15d60c2c29a867b118a231c47486f30d8a1112105c26d09b61ddc3ba86050c020edc1d9840f0c2e18dc10582450abe19e47c68b9f01e62f1a33cc00504ce1154058455f9f1a2fb2296c7710eee19c2293c8a10f71136e1dc8605076e3c4222ec2a7092e03ea222c145052b147c5be41b78eea1dc436f419786160c3457b806913f904ce30a90570266268c3b987710c0217cc1d983a5032e1a0c33c851705ea0a544fe41978ee61dc44a581970eea2cc20ccc50b096904ce09987770eea0edc1d98b21006220a431b8ef30489065e30a877108ba1dd430085f31e3e06dc28c86de82671dd43b981970266066422286b908bb1a1c34181b78ee61dc430085f307660e9428b81bb05ee2bac5a08ca7036d11160cb81330ee61dc44a584450c250a5614a8b40888b1a0c27d84ed03321dcc3b8844503762baa222c3b90be60e946418b2083331dcc3ba87711296065c0998199166104a608d8128833317cc34386830ee61dc44a583b9074a06ec57581990022044c0e341998062008c59041978ee61dc44a583b90be60e9401481970332004408a81c715d606ec1edc6830723185430941998efe0e443b88773014e26bc0558a610052020c4a5800b033204e41ed81368333104405b849703aa1dcc3b88775170e18042f98ca715d611145b98431170216542de816903321f6c3f289091086223c451855f207e12bc28c8b7c888b02dc24b82a703aa030c2e380fb0f62242443b8472832f0e4405b87710ee61dfc05389af092e0a9c0558a610106252c0b1903b022611146538aeb0316065c2188b72888b044c3bf87710ee602ac014894b202604e41edc6b70d4e184a1c8c0b70ee21dcc3bf80a7135e125c15380ab14c200a4041894b077217cc1d283db02c640ec0898391088a2dcc0cb81cb15d5111630285f309050e461dc8601076600d40b08b2109f604e20cbc1d50186171c07d87b10f6e242446387e70fc206f41c8819687b71dcc3b8844517020ee42f983a507b6071c57544458bf617cc2c485850d0a42121edc0b7092e0a9c0ea87670b2a05a40cc87e311420c06464867a83771dcc3b886010be60ecc1d2851b05ee2df40a481ba852b1dcc3b8814716f9096e0898f3a83e322843f141b796fa051c4fe41358c36184a072c0e514ba291c0ba8a1c81cb039455b816916b104ce1db83ad025f1874135412587ae1192091c7990fd5)))) (q (q (ReplayFast.packedGroup 6 0x1bd2379c76d0de506760e8819c833707440cd474f8ed21d3a3a8c7690ea11d363b4874c81f3075407c40ff83aa03fa07dc1d501f519de3b7867682af074c0ab473d8ed61cf2408c84310211fa645087e8855320d41544003906a000a413c835104d1f1641a87c48f4720d43d147d9912a1f623e1c8950f851e8644a87a090f3231c43c4871918e21c240bc8c7102d223e47e88908c8f242432348899212223a443c8bf11a11f5e45f87d690ef236445b47a791b21e9a3cfc8f10f3d21be47788cc8c8f22c4323460b915a182a2f5c8a30bd5216644e85ea907f226c2f5483d913217aa40dc8970bd50e6e41f839a8f1b20f41cd42a990360aa2001c78d00051df63be800290a70ef47a241bd839e06f207ec1d501f909ce2eb8272869b17341a643b983ba0ee214ac02d05290f9e01983e688bb075422e41338b2a04ca422c3bd10dd21061de8f3690770f0481c4839877a408a41bc53f1fbd20ae0158fa890530ef47f947738ee63f523bac3171fb51dc60178fd282230774088410f83ba043a1f2c3bd07c904360ee810c835b07640d64433877e10ca0e5c1d70395071e0eb81c687c70ef41f143e9877a0fa2263c3c1098d13161e084c489870f0426143e1877a0f82264c3c10991132e1e084ca886b0efc21a47498ee61d2237fc7750dfd07160eb81c48ecb1dc43b247478ee61d1a3a2c7730e890e5e0ee839682830ef40a0482386c24022111c223073620ec403c8e7100d204e1cd85eb201e2102406c1a1031d1ff641b839a8ff70e6c42188408fd7040405847e5822606423f1c10101cd17ee28485fa80eb01f403a47dd81021f3e21e8f208f7701fc66047938d0e184a3bfc90910251dde01a8c4a8d4f1154135467d86461816129824e8c030a1401c80ee8bf7155c7be4437877e10dc0c380ee8be70a1401c821689230efc30943b3867e09421d2c3c10c25017e779805f1f3a0e921d6cef9103d0e96779805f0eea1dc430085f307660e9417987e480bf0eb430287710eee19ac2f9866d051a120c1df84671de617ec02f81170afa19f4309868d092231da33ec6010be618343dd44918eee1dd431a867d07ee124202fcef30bf61dc43bb83ad0cd6119c3b98c670f260fd442988f1103e21f445384b90a96017c19f872880bf31dc02f87dd058519f63bf8c6a8bf70eb430287710eee19ac2f9866d051a120c13684671de60efc30085f31f1a18342fd81170afa1eea33dc7fd040d17ee33e867b0ef50eb630287710eee19ac2f9866d051a120c1df826d08ce3bcc3ba87730bf60eb41d286a71f3a0f6c3e78c1718ce31bc7a18689068231dc2c3832f0ab62d547ae8b568f9f3e3430687e28d4f1dc43bb866d051a19ac13684671de61dd43538bed182e01f43f5863507ee1f3c1f847ed836203523f5c07d0c32185c61e8c59003e01d23f3c2f30dc9079616481e48fcb146437247e38eea1dc437086df0fbf0b7427f877a8d4f3bcc3b887770cd6119c336826d051a1a9a3eec60b0c822c62353c67d0fba19f460785110d4d1f763bd8bed182e0fd403e87cf83623f123d7c8350f5d1eb644a87ac8f97225442c8f808f932a6c06189928f77147c26547b9804609123dbc0371f051ed62be84368f63099c23247ab87ea1b3442b879b917e236a3ccc8bf11e91e5e06280cd12e11e4e639850918cd1e464c980c115351e2630590510fd91e1e08b85828f0b152c25c4783806607da3bfc6410c151dee7c882068ecf3e2c10347419dea211a39fc6450102157421747238f0623ca378c4671f7d1bbe10386db80061e2440046b78c16000c3c488ac8d4f33146398c33065e314a33dc5110cf51a8e1368c528cfb0bac4a2467b8a1632ba33cc7151f5a12e22f3c3f50bcb000c42988f10ef9167e45584b88b3b3d3c102455f915e182a298c4ff07e914b601a8f8280bf1c34384805e89b7124c4b980cd130d124e06180c514f9124677d83f080eb06c406a80031e261eaa039c075000a01ca247c1d10612055a222c6a30d62184a1dcc2b302190ede0ac813c872f12ac15c810e869b126480d4301837a1f9c48487b10fb603ec1cb819c854b12842d2860885371dbc33d427383b6072a105c77306361ab437f41bb86a21cfa0a0c0270c2e2eb209dc141000e04ea0dbc5ed0be211820cfc5390ba6126c30441618c5a18bc037413383a20d140b7819a825300bc81640b783aa024c2cf819e80d31a1c1e0811509da132202fc7710ee602dc4fe805f00d200d40998775170e252c1dc85f3074a008c0948011165204740898b77038e1a5c5a582850426018c07340b780be01a401a803d0ee61dc43ba8b8712961d9c1dc85f3074a074c186853502ae1f3c45088eb0046004408a8113038e2bac0dd86c50de501a63b887730c0a0edc1dc8069022226bc0ea8775170e18041d9816113fa0c3429a80b711ce1f2c0db8b5f0096055a0dbc605036e41f205bc7710ee618141db83b900d204444d781b7016e125c15381d500be02e430087b501fa012c14d4069836e1dcc3b8894b0772181430085f307660e94014820b2076004408a8161038e01a44fe8aeb03761b14139829b881e2d7a139c7730ee21dd45c38535061a017c05c80b70ece0ecc1d2804f0de62bdc47089091026050c5a08f4905e62c540fe829b06ea09ca105c1b700be1ddc3ba86050c020edc1d98039081e) (q (ReplayFast.packedGroup 6 0x40c602f90308c13017c30443bb80be0eea874c1b105d62a6a873cf191e4943962a586f0a1c710e4870c4670865437e1918250a143152c7df465d8cba196c12990a0a1bb42cc56f50db82d22912586c0771f252c2e5858b0d0e0a2c2286cc84d11a5435e41382c0a1ab119c1f850d388aa0502868c21903f1433e129824ca06f17241bc9036a19b135445150cb8b920de44094ac3a0a60f524ddca13028626ea525ca4b1586059c5a250c9822e15fc0c550c7940229c40b78a6aa18b091c3364b2585922c92861c10100d9430620d86b6a17f0cfc12750bd83e2066a85dc29b10ba23a285cc0211e2542de2888af385da096a533ca6715e6030c4bf50b585ce0afa859cb5702ce296a3f6c07d0fd9034e3d480d2a16304547d747eb80421faa857c78903d142b62ac84b6a15702042174f079e0e109a854c01f07a120fe806883ea14f3cbc852cf19057d428e1e990551fe5428621c824f086a0c8c2a58712a13f09b4126509d858a426e01481a1022604fa84cc207212f06bc13680eea12b21dc32f5093836201f40bf87d302a54246286859ea11f00d4789508d9e563daa845c037002142262be843495232ab454881471389421e22a8432a10b13b4263508380964102840c465086941fe035862b00d941f63218a388d8f1cec40943ed8d8e0fb283dcef907dd41e616e85f2a0df0bac468506b86f21d42834c3eb0969415e0129056975b2eb4330506785d21dea830c01f07a9415e11481f69297007c4a550519eca12d2827cf97040541364138f24989700dc6254cb5843232d2825c01f202d2b9e57383f48f0b1e147df504587a240fe82a81ea994312d41648ca0a07b08647f950399f360fc2819c21904a63fca816c07d1f25408e0898776a03713f409d5017a0a60f4a807d05f10791f8642e87e0a013155c25c50018862160a7fcc2e71e353fce00f81e691f701dc47d4f339e661fba7f6c6db04093f9e1148fde9fa33f441cd4fdf806e084a7edc01d07a10e6683883f083ab075442c883f0f2a416407e839902ad3f5e0d6835d02793f5601983e497eb2fc45fa86089fa71a342bf811709913f162f283f09f6b00bc0fb4fad8dd21b32484c26d12113ea628483f49f3b0eb415f4f91861e0bda7c7c15500e13e361158c83042a07e4187838305ed3e2e21e83d5085a3e0e266854b09913dc616e82149ed304543468fae9ebb0bb41024f5789fe3d4626684c69e9318643094f438afe045c19e4f3d88ce19ca79bcf191e3f0bac1614f1387824112788c35b05560eea5e9cbd317a20eea611cc2318420eea77dc2e904013bde26a86a09de70ba415f4cc58432080a660c441087a35f265ac2c503f132be1748cab840a329e10c8b9f03f132766d983fd19b92dde2868b76990f14241f94c838456084a63bd0010ea131ce11e82d185a2049a637c4cd18d7152c25b4c67894a0ee262cc1131c41313e00c8d02987b0084008420fa02e083a5bac40916e930ce21e83d4985f3c646454c278e5a1c941ac8748982f0d7c3a44c0f862a1bfa605c68d0992131c1f18571178d2656346883a929726541e848af88de22ba17ec4c90986001c27f894a85f30bf41cf82f8915f22bc1f8450387f6140c1f94c0786463cc25fec26d040d251617682070d9e09b44a24bed822a139c2644be58c3613a41f44bdb8a9613fc19e4bd789d620a25e3c5390a3d2ef62b285710c112ed608a84c8975b22cc55148ef9e5624f219ec68d0995040e08180ac866f044c0d08029101a062c09c813f066e0cf40eb88ee97533dc41e84ba388de3e6c1fa4b9f858a0afa5cac42f170f3f1c25b4b85806220a25c1c18b03b2069c3044b818d0a0e4247fc55911fd2dfe1758b1496fb10244144b7b899a12da5bbc2ed02a524f610f893c96eb009c4144b73802e3e4a5b8c2ed040d2dbe7ff815296cf152c2174b619e0a10ba5afc46712892d763f4883296b700c41f2487990f221625accf59096a3e4c1e483f296972cf41f94b4188722cc626683e8965f10f451c4987a0a6261a594c53b0dfd2c9e1de86170c252c8601180709633007c00b8d12962b0b2415f4b0791fa1c9a582c3f7099a405257cc2c503f51b2e36686cb0ed20dcc4668750917f22fc3054af788de10ac78283f495eb0f941f483f7099a2bc61f98ae79ef212d2530c14f0f82322a52fc0191f2529767c98825057d1d6e18882f68e871a14396872b0eb61d0c1dd4a518c3e22c2523c4a5021d27f62a3813c93f70b540fd49f591c6417c39e49ad857e1a7c4d1c86f1039261e21e801907a1252e80a83f707e525261fe83f2928b1d2c339493d802e079a484c2dd042d23fe2178fc7113123f61b1874891f703cc00a87810f4e027a47ac2c911e70afc478cf2d03d523be18c83ba91cf212443b866091cb006c0f348db877a2366342813491a33e8c46b86cc919b227c48748c78e5e19d432d48c5834202d2461c61f00660fa245fcf59096922de4558898916300cc0fd48af88560fdc21c83e4915b1df4453cef907e522967e3842c914712d47b283d491431a14441480d8226203244ec2bf0f7a053a44dc441085522662ac84b8912f11bc1fa43018d9e12e43a5854b0e5907460e88300912b16945b3489183a23f5a0e4c3bd039106e62cd81b8891f14bc2474843863a3cf21dbc023076d06ee3b581ba906b074482546f58eda) (ReplayFast.packedGroup 6 0x265e3988bac931b31745d2893d188526260ee81d703b2039c0768005086202ba4bec01f20890806014820092bb17241bc81bc92a30d4439e48918c2a1fe637b863a8f3f094c0f5420183ba075c3cf896b03b2282c10087f9152625444db8a65041229d400280e7177602f40188bc900260ec41d583b5074600bc5e181d903b6000c3bc884f23991e7e4a880311792008c5c9895d040225f43cf89b71121260661782c291230e8c1da83b1075600bc5e180231726004c0ec81db11222dcc00187f5109e28c23cfc023172625743fc802f002607744cb898103ba26244c683a307620eac15e82db103e1e7c02882190c2a18ec37b82f69303008c5c9820100622f240178005002607640ed82c5027613344c0916307a526061d183b507620eac5e181dd0432084c0f08247130126de0ee81db043201240398b9292a300c45e48007002607740eb81d903b625444db89c704021fe45108a8709fe142c5e8868b098e133483983f1000a07740eb8467018603a45dd4a87802622445304a2183b607644db87f913c6275e1d883a305ed25f600381d703b20c8c0b38189177d1fe6100800505ba25f413687f9043208524bec005042d1fe601787f900462e4a448c0bb12fa2eea3fcc03117920e8c1da83b107562f0c00381d70402002400986030bea07643fc879f00a601440a182ff028e2ae444881e9150e1fd45b9897d177602fc03a807f177e2f340c5857d05b60f6c28d48918026076c5c481d9058a0d2409d84cd21460f4c14f884f000625f45dd80bf00ea0b94448497d800a44a23fcc1d903b61fbc4238a308f73133409d420180622f2400983b103ba075c1d583b50746076c5e287b900e62e4c0178bc3043e25f453289d714421fe40a182008ff307640ed88010ff221348e6cf2b14630f4c0f48a29899a0b1409d4a21800a07740eb826d0182039c5dd47b987620ed401787b892bb00f41d881dd03b20ed40ed895d136e01245108a291462082401782449463076c0ec89b703ae282c0a18a30945307640eb8a0b03ba257400280e7145203045dd51cb862e0c3c10a51c987fa42da4fdc26513f5471e2ad84b8a38b01ac03884a9077125564b8814312a9470e23785e6a38301c40358539095218228dfc2a7092e0a6a290c6110c1e1ae435f835f062e0eea28ec5210bde14725accf9b16b146f62ee81caa3773e8c46b86cea373156c25b51b7896a3d967b283d2a36b0b640fc51b388fe10ca8d8c79d00a146be2668138a35b06840c451ab8452009401b8619190607e482b91a9842a0e0c187805ea34f1dc48cd51a584ce093a8d1c771077546862d38746a33f00ac8cec2cf03e946661309198a337093c128826504c20a0c1dd5167a2ce07e28ccc265045618641238c83042200141bd81f9061e0eea8bbc26722ed465e18a83baa32b18647f05177a2ee0932231c5b108c5464e11e86fb0c79464626a9126a31f0fac25c518d8b9e1c843b2518b87160e04128518987063faa8c3c669230b1ca439686850e9145e6019861f22f1118e88184630e8d0e1e1c38764a2df10cc019861f22dd45462e59150a2ef0a2c127802b04ce2c4c8b8917703f52e562ab8b94a3070cfc8c0c6690e51403e807873ca2ff00148bcc24f049a07dc0fd917506a645e28bec5471f9545de1a99176a2f70cfc0c7517986fa45de15683baa2eb07ec18b81f6a2e70b3c012823b03f145c6133802b16260c5c0fd516f9faa11fc80e8434a2db002c19e84c90a6e147a8b5c025045245aa8b1d16300a143e616a90f8a2d707dc1ad81f8a2d308ac0fb9167800a08528b2c265049d118e1ac824e88bf118c2fc845ea2c71e8c427516187fa0f428afc53d1f95453e2ab914ea2bb17342e984caa28f0a1401c91470241456e2bd833ca2b309441aa824ca2af09ec15a824ca2ab0a1c12641a38666068c0c45153846a3f7a8a8c5390549453e217914d9f8e12e28a5c2870765452619a824ea28f084c126837b228b0c44899514386f644d689a8250a283175c0e5513f8bb6072a89ec5d1039544e61439139223644ee1bf81caa273176c2ee8672a26f09a41275135849a44ce1588355077544c614280390425205682c8814a25f08ac31d512d84c20932892c039224944ae0ee81db006e0094114806aa25307740eb9124a24f44841ea5125850a039a891c5fd0c0e1192890cf65096d299e2858f7c91df087c10188ef0ff126fe10f89a50fde24f24d2c1d703b63be477a83f5040a051c0a489be930b07744d281d712e203344c289f702861f2406483b107460bec1048a67008a013c456511f806204e24fbc1dd03ae076c4fb89550186273288ec02300d5446e1438250a233175c0e2511782a60fd488ac7c510b5444e29b91118ba61822887c7550dbd44361bf85d1030e071a851c01f21453fb61738feca2170444884c2af0499441e407825ca20b175436ec3870dba1d92881c3630e8d44062a3853d0dc943fe3158612a1fb1d1c87dcb810e9143e60d487e9805204da07ac7e9113e03d40de46a58d4a184a87bc57b086943d6126837d049d43ce2d285ab099143c605a80af0566043a877c5f70356139c876c13f02720c647e550eb88ae10ca788c23305de085202fc05f1e210cde02f83368e87017c3a14b8380be2e0a5dec05f17790a9602f82a4833f017c0cf501d80be4072814c05f2051))) (q (ReplayFast.packedGroup 6 0xe8c5c087650b0e058c041850d09722214413887d1df20eac2fe874703ba075c0ec8f7d07e612241758f1f1322264c54d8a3516722cdc1b685c70b42074228bc4af0a2e303430185f5076207740eb83a303b6146c17b899101762a5c05f8955028e253205dc1dd03ae076c05d814912a92a5e0eb81db1396051c564499183ba075c88e899101762a5a88ec1dd03ae02fc06489668a2f322425786030bea0ec40ee81d70c0e0e8c0ed8f9901d2145c2078bb70072142c1fe82fb165a2ae40a189ee9667218c0ee81d70a9647bc43184af0c0617d41d881dd03ae0e8c88e807717ba146c17b850d05d62cca88ec8631776303425786030bea0ec40ee81d90746146c17b850d05d6474a4c2d1e5086607740eb91e9130a09b407691db10c612bc8f98bbb00fa47c45df49858a96218c8f291e9086607740eb91ed23b644744c2803901d1261630185f510c612bc28d854b0a163df48f98b93177602fc4c251f390c612bc03c807717c247c62c0868ea23b07740ed8037046a44728f6c1dd03b647b47cc850b097221f477c8ef507e60fdc039821904062f1403b8be8a3df44947cc80ed04da47b628583a307620bec25786030bea145c8f684b910fa3be477a91ef18e22f748ee8206a3df0fcc0ee8b71178a2e748ee804d132547b625786030bea145c1d183b105f6077428584b910fa3be47ff8ef504062f145ce91dd07e6264c025814ea3d307740ec8295105647a28f2c3bf07b6479459386130c3247a28f5c6030bfa13f48f3c3b103b20eac8f351e98bfa0eac43184af0c0613f41d881d923cf076c8f351e58a96218c2fe85f5095e1a242c391e5095e180c2fe81dd03b20a5427e83ab0762076c41591e785b604ea8c8c0012321479625786030bea075c0ec91e50c0214648f4850b0972221441391e723bb07740eb81d903b647728f4cbbb095e180c2fa81dd03ae076c2858519097227dc442882723d225540a180bf159147a60eb81d923cf478c16151e5895e180c2fa81dd03ae07640ed91e5178a01dc5f480e90016062428c83230a1647747a651e583ae07648f091e3864640628f0c50b05ce3d328efc3f7043218ea8eec9bb010a25528edc6070bfa2c9c2324f9983ba075c7cc4f0782263082431cf0710c6476c8e6807723ae458a8edcf0710c601f403c8bbb23af07740eb828d08fe03b28e9c993010a28d28b1cbff0afa2f82599c7c916653c1e4318f070af607640ee9163004202b412991d31056076c8eb807d17c630441978b89058a045409b51d790c60eac783857b0afa0e8c1a0825104da07640ee9163004202b4129882b03b6000460991d703ce07ac10c82c500d6002c09b51d7a3ae218c783857d03ba07648b18021015e10e40ed80010fde1fd477a884d07a20fdc0368073006e08648ecc20318293c1e0ec81dd22c600840568253015e10e48eb91d31056075c0ed800117fe311c03e8c211e0e2e240f583230fea0624426800b07a20fdc0364f0783b2076c7835163a2c6475e8e9886303ba076414a86030bea181c2fe8bf518fe01f42be8c18a2c7474c301886303ba076414a8607081e20ac041916317fe311c6528ba700fa0ff461082010b0202bc0568cb10872094c32090a91296212410c88770cbe198433a87310c7218546545163a3a6180c43181dd03b20a54303840f1056020c2bd916300fa2f8c6018b9718220ff43208201015e02b421c82532152252c424821910ee197c33086750e6218e430a8c08a2c715f42bd860303ba076414a8607081e020c6098c25186e458c3208201015e02b421c82532152252c424821910ee197c33086750e6218e48eac6151855474e431828d131147465d08c3f11de315a8e7c3fd043e252a822c1dd03ae0764003800b208a02ba8e6c3b107560ed41d18bd30afa2efa8b1d0730afa0ff45d3507387fa2e62822c43101d13c1e1629012971300044df4a2183ba076447c49bf91e20b0247cc029015d218e43185f503ae07643038483137e32445fc83c100ee01f45e68c1d2192045c6518189064623e462e8b891ff123e619181dd03b220ac62183a30a960a1c3398c950e964634320871507b623e48268c98937f07740eb81d90746152c03d808100fe2f845dd8bff219220ac1e0811718222f8c0c4864506463fe45f482870ce61d2c8c6871507b623e48268c0890c707740eb81d90a96218c146825101ce0c8c0028039015e26fc03d8081178a2efc1d98bdf0c8a3fe24dfc1dd03ae039c01a8039000a09441918c91137e0ecc6518a211713190464a486383ba075c4318a87851a039a4dbc2e7040d218e21c854b000a00e401a89b710c629d6146825090c70ec40ee81d703b20ed44df807b01022efc60a8b99015a20ac123824518263094076821f0c86119c4d28863084d26fe0ee81d703b2307403c8bcd015a20ac129824701da119c4df46bb8dee1aea532c00d14631a2c3094a2187460ec401c82f303ba075c62e8ca305ce314c161826d103e20840768ef91f56119c1fa8f810e2a13fc64f874b0d161b9a4dbc9b70c0e17f423049bf87620ed41228c5d174a310c510898c936f00e400581d903ae0624002803503ba02b412983230872152c415833f048e03b423389b718ba325465182e70c823c6a4dbc3b1076a09144df89b718e926fe4db8c55137e2ee2510c21f134a1fba4dbc6451e0d) (q (ReplayFast.packedGroup 6 0xf3c3198adc8d6b1cf456f43cf864e059c0eb83cf151e20fc0ee8973039a18ac1a2900b20b20e6c3b68abb0c622b6c0f887fb111a24140b583ab0bfa26d43a486910d6a2b542cd80b6879f073419381670c560d148059059107e0f3c0ab40b782ae02dc26e803f175126d6193834502ce07540eb81d9137a2b7c0dd873d0d2a19543488a8f0eea431a3b6c04b02ad18ae0eb876f0eda2b6c3178adc879f075c193816712560eac2fe83cf0ed643f456f43cf864e075c0b3883f03ba25cc0b5803f0006213c0258abb058a24ac1a281d50c0607340ec85fd073607c405b8a4b0f722b541e783d7191a18ac3098b810d1a13f23dcc1d903b61ee24b0c50b0971232e02482a31fa10c9e0ec83271196296a483c6850e59232e0ec85fd07561d1c3a48685123a1cb435ec5f507460f6c8fd432783ae076450a836b03ba258441f872f068e0c9c52c830d0a6a1af439488cb05320a9c515866514ad232e3978729061a1dac0ec81dd12c2075c50a81cd0ff61ff4465877f139e3ec452b86630cca294c51580c304ed1d36344872a8d7b07640eb81d50bea0e8c65d86bd0eca03940eb81d9142a17243b581dd12c207343a68a57054e125c3fd881311da1ce437a474d83ae076450a85c90ed607744b081cd0ea2242c4878911201a1fec37a82990e7228ac44f86670916294a35ec76b03b207744b081d503ae073436286f311c223b448387fb05320a9c5158a570cca1d3407243278e5e20fc193872903aa32ec0ec81dd12c2075c50a89b514ae194c32a8a4b144a1af45dc804b009229243198a228d7b077430385fd03b6271435e863308123e7c03546bd83ba0eac1da81db00e601b411f86bc938b00d40d88c10936b07640ee896103b618bc3168a230aa301cc0248bb8864f1cbc30185f507620e8c19387650dfe1a14395432783ae076450a883f0da6050c51b41d58bea07641d1870103aa1d9419386d30da215444da883f138a059c52a8149146d27160eb8a9d028e2b5a4dac1d7155e2d440a48b2a8aa31c042fe83ab0e8e075c0ed85510aaa26d40b48a90936b075c0ec8a090e6f050c517455183ae076439b432783aa17f41d587010e8e075c0ec83270aa21cde0ba816f0e12286a2a8c7010bea0e8c3b286c503ba07643ca85510e6e05a44ad8497091629043318a3a8aa315442aa48e983ba075c4b482a715611e560eb81d9156605a4521478d83ae076486d473783ba075c4b4849709162ac43318aa88aab075c0ec81db136a05a44e245518aaa15440e68794864f1c042fa83a303aa1d9436285fd07561d1c0eb81d90f1a0c9c196873711d229640b38adc91d320fc36281cd0eda0c3429a86f311d223b442e87fb16ae1e540da81dd03ae25cc8df829915b6199453e4b5783ba075c4e7816712e646fc2458adb0cc62b2a4e7c1dd03b225848df848b14ae198c52947378bfa0eac380874703ae07644de891d14b61ccc39b83db196526f60b385a115bd20fe0eb81d903b6273c0b389bc8f2b1db41868535107e1bca3c6c1dd03ae07340ec81db155e266c5ab8a3f13d62d543b585a1061a14d437988e911d621748df8b530cc62d342e3848b113d07562fe83ab0e021d1c0ee81d703b2076c072876921ba483c557899b16ae28fc4f585c90b420fb415382a305322d4c5778b0b0c5e18c43338b5516862d3429a804b092a030c0ea43ed83b228fc2fe83ab0e021d1c5ab85a106a2075c55785c906f2076c4f581dd13361da40e6878d07361fec48887530f2a2d4c1f68b550c5a2d0c24a853310250fb60ec8a3f0bfa0eac380874716ae168438181d7155e17240ed89eb03ba266c3b481cd0a6a227c24a848b07d91e560e687fb119607748df899a8f1b075c55785c903b627ac0ee899b0ed20734184830d15de2d543178b53092e18cc14d8b43119214cc44f40fd81fa1e543c650dd83ae0764386870721b9483e0eb81d90e0a436e86d8ab4a41b07740ec83ab076a09ac01680aea41730745df844118494826334872ca40f0f34902c84710963be47a983f121ca12da901c2ab04d548062e58518a3ff074c0e7850b029947f63ea817aa3f72e043b241118566044227ac07d000513be27784f50c1123fe04088fea3f3193c35051f78362052a338c3b9093e12ac3384ff5a38e156c7fa51f5886a12647df51f3804e0f8a8f8c5a508c147be30f84eb1089458600c9160a3db21ac2174821904221fc16084b7058a47a6266813ea3cb17743b247b5877e1ed28eec28904fa0eea8edc1eb0cfa0b028e9c323049d444e24c868d21e61a3419e9113099144761e8841507e1406626f882887cf0ef41f34b5d80423bf259cc28902020eec0ac806a966f0e7419d918b230923e61b5833116ba06f2431c007015d02ee05d85fd0bea218c25785850b0607640eb833f2031239643e88851dea07464138990817b096447240bb817a074421881dd03b223e405d40bd88fe074205dc8630a962ccc0898b33095e180c2fa81dd03ae07640ed818906462cdc5dd85190a1647847a68955178a02ec05e828714f52cde59981d903ae062419184af0c0617d428c850b23ba3d32599cb3300ee01f45df4b33977601e45f04a978eaa19aa4ebc2e71323081c161898584da437a4a6c3230581145e143866e83a30efc8f2898513ae180c2fa8863095e146c2a581dd03b22ccc14a85170bfa) (ReplayFast.packedGroup 6 0x155405b87950a6a075c0ec8169141216540e681b30bd61f440c0889f11d60c340ee8969124a0d9c554816b0cca0c9c53986f50f1a0a6406286930eda03ec55581251549117632186b686cf198c0b541bb8fa2055a0d9c0fd03ae05a42dc8aa9032b19a4128416b82d2075c55880fd0aaa02dc3ca8535061a0764504859503ba25a449281d5064e46fc3c688c911820d440f8905f06ce06ec34986950ca619545558a85154e06cc86340b786ea075c0b4892501fa07640ca816b016e16dc2dd8aad041603921bac1d702d224940ec83ab0bfa1da43b580e50d7a2ad20b5c1d702d203f42aa852f0a662aac55281250c5a23a40eb8ab1032a07744b4863314c6012407f852702d504960eb81dd12d2076450486070bfa020c0498125154d06560eb81dd12d2125c24a8ab10c5a2a9205bc0fd03ae07640b48a090b2a07744b48555039a227c41e85eb1206202c7d990050fa202dc558862f0c5a298c55283090ed902de07e81d703b205a4504816d0b2a07744b4855503aa0eac30385fd0cea0a9c05b86910e921e340dd86530caa2a9c8638195155606cc54283050f661db40418125154906ce0eb81d914120d440d98083171d06ce1d586070bfa0ed413584650c3207b41eb8638832b075c0ee896903b228241d583b50d3220d4542808304d6077c0f68a6300920c2411240b783ae07744b481d914120eac2fe8951156a1d2435586ad15562a1418283490eda02da0b4c1dd03b203f40b4895b06ea290424b82a703ae065407281b30b7a07541e7c751121a217414d4379875617f48c2437583ae07640ca80e50ed206cc0ee80fd02d2256c48d85bd0aaa07540ed83270ea21e34394890b121e24442c98cbb201a0dd43ca862f0c5a154450f437583ba07644ad81cd061a14d437a889f0e76122c3fd8a3b0532199c5134195836607740ec80fd02d2256c48d85bd03aa180c1d881d7039a065452086650cc60c9c5138a3b01da0dd43c682990182122c6018c110ed61d545c08c0d0dfe30243ca86eb0dda1b1a0cac0fd03b205a448d85bd0aaa0dd40ca879504121cda0cac53503290dd60ec891b075617f42c9858f148a28f4151c4450e9106560ee81d912b6125c153876f039a227c0b5c8c9053503f60eb81d901fa2abc0ca8b5302d60de41ba80e50cca2c220b5c1d901fa28fc0eb8aaf127e06545a9832721660d442d081db13d605ac5aa8535061a0a8c0ee899b03aa07341e780e50b921d444878911113e1fec2458299169a199c58443cf83ba266c0eb8aaf039a19943318b09169a0a642e3848b10250dc62e4906a86cf27d437a4327875617f487e419583b603f44f5816b16aa14d418682a3127e076451f81dd1336075c55781cd075617f419390b30e8e1d243428367032a0d2458d86b30c250d9e0eb81b3155d06560da8497054e204c1cd81950a4e06c422e4327836a0d442d08497054e14d418681b3102505ae15180fd127e076c4f581d9147e07744cd81d7155e075430183b1039a0eac2fe83cf02d60c2417f830515de2cac58d862f04122d4c07284970b920c9c3a486ff0c6642cc3628b430b4214cc81b432783b627ac0ec8a3f03ae2abc0e686910d5e1ab45a790b30b3614bc80742a381fa24fc0eb8aaf03aa07641d585fd0ed62e4487d90b282d703f41b883cf02d6076c4f581d9147e07744cd81d7155e07540e683ab0bfa0ed41cd90212016149c831832720be201c5a1836715de01242478b4f05461d24859862d0b4206ec1128b5303be125c32a80ff15fa020c135436781fa0dc41e7816b06cd0dc649f81d7155e07641bc837101ca082459543cf83b203f451f81d7155e0eac2fe834906a22c6c1e790b286cf076c4f581dd133607341cd83270c662d0a193d0630a661db2151c6910d5642cc2d0873c82d707744cd82a3054e2bbc3178b5281fb07540ee81d7039a076441f832702ce0d14495897301fa177c2f485e30a5e14a4299853515aa2b5c55d8add02d6082c07283670b821fec15182a714d218c456d45c183ae0c243198a6886cf180c1d881d7122224143a786c50dfe1a4435586b48417180c2fa83b107461b448fd86fe82d7075c49581d906ce0db454e820901c903f60eb832702ce07744b9892b068a20fc0e681d902d629a402482a30612082c07280fd15b61dbc24b839306ce2a741048add20820c24151804903ae07641d583b501060244863815704d61f340ef880900c10e4e18488ca81fb07740eb8973039a198c3328acb01da29f4245849306d22e2c07e420b907e0c240ee81d702ce25cc1a281cd0ed20db4465416b83ae0c9c0b381dd12e624ac41f81d5039a07641d585fd0c5605ac1c982ff061a0c1454e8add151e18bc56d84970412039410586c50daa2b5c2e0874f121e227c4de83cf8d5a1d22105c1d702ce07744b983450c06082c60789bd15be1a4439e890110ba46fa104c6030bea0e8c36991fb181d05ae193816703ae24ac0b581d503b20f3c1b4836706da29f454e80e50412199456d888d15be19a432489b587620e8c17a46498eaa32ec32486531f7e3c24651488d875617f435ec6bd0e910f3e19381670c5607740eb897303aa07340ec83ab0bfa0f3c14c82a714fa2b6c31886670cca2aec56580e5230a12542e287470ea226f446643cf864e059c31581dd03ae25cc1a2883f039a402c82c876d1576))))) (q (q (q (ReplayFast.packedGroup 6 0x6ee61580fb171a07740e681d90c0e17f40dd8bbf08c22d245278b6b13420dac1a286eb01eb03d44198330837730ac1d881dd03b20eac4158c1305b6094453a82c90cd22f8459180c3131506560eb81d9031a02dc61b81951856075c0ec818d016e309409980fb033b18140b741958bea0e8c3b280b703ae07640c68c370bfa0eac3a38c31026630741d883b50d0e308c2ab819503ae07640c680b7184a04cc60e864301f60674383824f04a62eb20cec1d703b2063405b8c250266307432181dd13363d1c1f68c1505320a1c5854195816e075c0ec818d18620ec41d18251050e305417a82e9167504ce21a8439049e094c128826d1f7e119c1df81d703b2063405b8c250cd20a1c1bc8c15186e04cc30991d502df19044cb41338c8204cc4cb8c2a82670ec41d583b507461a0c3438c31184603f6284906681cb067407281951f7d03960eb81d9031a02dc07d860501c903ee60e8c2503ba076421c920b087a02cc415920d183103960eb81d9031a02dc0728c25183a190c3978bac81cb03ec072819d02de03f40eb81d9031a02dc612860307621d54618872b0c1a1a3434286ff18560d1433a81dd03ae18dc31a813303762b744bb8595237e1f840cd413387620eac162877505b608ac60a813305d2192c853413383ba075c538813312c506ee0ee81d703762b7c4bc8133a37e23240f881328377180c0eb85fd0ca61a543498a891fd22a2a072c19d02de03f433a81d703b2063405b8c250c060ec43aa81bb156a1cac32a860d0d0a29ac37f8c2b15661a540728a848377075c4928326833b0de40b7c1d703b2063405b8c37184a06ec0eb81d9031a02dc6128c370c8217f41d5874701fa03ec5c68adf156a1654386834515d605bc19581d703ba25e415381cd073607c40ce809101262eb20b7c1db03ae274c49782ff061a2a841048ae8824b09b40ee81d708ce05ba07ec0b703ae07640c681dd075617f407e8747186e04941518adf156a25e43868aeb0cca198c0ea816f15050a8e0eb80fd016e07640c68c37184a06ee2fa83a30e6230ac1518aaf124a1c140dd8ab6854717d40eb83a30e121c1c4958ae103770f6c3b2412595622b6c3848ae481fb075c092837901fa19943348acc81fb0de409281d701fa29e43318a7e81fb0de409280fb016e075c0ec83ab0bfa076c0dd81d5125a2b9407e874883ab075c3318927064e2b420ddc75503ae07640c68b8d0c060ec40ee81cd03b61cbc2d083510e561a1437f81d50cc62aa44e5896f03762b3a0eac3510b4207740eb81cd03b62744558897515c606ee1b48299061a42f41cd4125816e075c0ec818d075617f4092918508ce07740eb81bb0cca03b45f081d512f2031454141d583ba075c1d585fd0e9207540628913064d07564908b8082df03b40b741bb8bfa0eac0eb8ae50e9224b40ed81d901f90496397872908ce1c0405b81d703b2063430183b103ba1d54618872b0d0a1bfc0928be101da19941498c15136a0ba454f412583ae07640c680b701f62e340ee81bb024a25a455880c50cca29ca0ddc1dd03ae25cc56d8665092504961a885a103ae07340ed85b9024a06ec24582a30cca27040ea8a8085470d442d081d7039a076c4e88ae303ab14d441e8fb3033506ee0ee81d712ca19944ba412586a20da409987db105a0cc207dc0b703ae07640c681dd1412285448c895701f6285c1938a1b0e1230dc39486650cc606ea07dc1d903ae03ec0928a1a8377280c0768a0f02df03145f041258bfa0eac3a481d903ae24640ed80fd82d606ea07dc67503ae076450a8a09031a02dc612860307621cbc3848655186e280439487550e56183434286ff1856286434a8a0501cb1dd431b40b783ba075c0ec81d501fa02dc0ba816f12ae03ec50b82a7092e049415180e506da0f3a151c12503b203f405b817503ba075c0b7895701f6285c24b876f123207341d585fd068e46fc464889f0b26163c50d82a314210d1e0ec81d71232076c4d885290a6a284c1058a188377111409d412583b203f405b816f02ea075c48c83ab0bfa04941a38343143628143a4816b8d661a92092c0b701fa05d40b781d703b216ec07285b9141e19a4501836903b626c448c85b71426082c50c830d03ba255c07d8a17092e0a9c0e68fb081f703f405b816f02ea075c0ec80fb0b7616e40728663141d03ee07e80b702ea05bc09280fb03ae076448c832714360d1c2c9876b03ba255c0ed89b103aa180c1d881cd113e17ac48187d10e7a1a440b58a0b009606cc50c862f0dfe01cc3a68bb88367075c0ed81d913620c340ab416b824a075c0ec81dd12ae076c4d8862d0c6228644ff830d02d301240ab412583ae076c0ec89b10a6614d4505862d143103ee05b81d701fa05d40b781d912320c9c50d83470ed607744ab81db136207540e685e1091612545078a0b0cc6199c31680e5140628641b68299061a31da05bc0fd03aa07740eb81cd03b20eac2fe855502d22494504896906ea02dc3ca830d01f6178424b848b15622aa4331866721fa0394539878d06ee0a641a88c7681f703f42aa80b70f2a14d4186837503ae07640b48a090b2a07744b481cd01f603942dd85eb0fa204943b681bb154a01243188a62824b03f42aa80b70f2a14d40e681d703b205a4504859506ea03ec07285bb113e23240ee8969237e2ac207dc37501fa) (q (ReplayFast.packedGroup 6 0x7c6ee8dd70e62190435088d3119e235442688771f561fdc830865d0cae07aa329c24f21ea0d022e4c6530b921acc35a46c38eaa18ac2b486af0646152c2ef86c70d863d6c1648c088d8f2f8c361c6ad0c1a18ac2a58569096e1abc44283230676209c16183bb05ba1bec370462b8c1a18ac21a46b58c1a1ad426684d51c0a37f40148641027e3cbc0d08f191ea61e646dd91c7065e156c27f82c30e2a0b743a586e68d6b192c6e7850b0d691af61fe920507a51ad645f86411b91194e2e486530d671d54359856908ae10d2359c60d0d5e0c8c8f0854b184d1abe3068b07049d0c568c4831505e51ab613491488d570b9c28584b510fa3be477a83f5040e1956233826d0ce5194e32a84d51c0a044c3298dba8d4b0cbc2ad8f4c8cab192c32a469588ae1822333c587016d199616486488cab373c32981131b5d194e197855b23c117262e48dc08c97007c2e14649865e156c7ad462f8af643dc315c457184d180609b8fcf027d17a643b88488bc7152c2f0c4390869177e131827f0499172600f8dd909aa170e28585c1896a21f443d8ef91e0616f61ea90e307e916de44084b68b3701fc45745958ed2432a2c6c07f238505ae0b58c168b17190c5974555803e2b0a2a8c02921dd14a603f8af68a4f02dc3a141d58d0e075224bc1112215124e13d912c891f008486141958a6a0652222c61b006213ec80a43ed880a40621e7c02911890e4e8a385f286f318648b443758c3244ba1b5c6891f750d9e344910e86a30a1c339434783b6210a195c38d23c90a9e1c691bc854744ac8d5429b87024632105c5b12205082630f8fd48403152c27f84ca83ab13a42638007202907362cb844a837316342f6858a836714441f9419b816e075c0ec8a15033608040eb81d9068e06e450d876b0b2607744ab8a0f091607342dc85eb0fa2075450c81b303ae076c0ec89b103ba255c48c8049009627fc87f8a0a83ab075c0ed81d9136224640ea419b83ae076450a80b70372286c2c981db136224640cd8a1903ab082410581d48403075c0ec81db136217d41d1871f0eca1b5c36c81d59426051c503419b83ae076450a834703ba255c3318a17092e0a9c14d81cd0ede232444f85b71426066c36286030bea147a0cdc1d903ba075c4ab8663142e125c153834703b6066c4d841b9875617f438c8746833742ec0cac30d0de506363418612826b0b243c584b482672a8c43786a0824b09b407640fb83ba075c56589a701822c4207ac47f1f7d039660c86030c0e41cc2078200818708fc0fb40b78c0a04d407a81d703b2063405b8c250266307432180fb01ca07740ca8c1310562efc03d819b037230dc395872f0cc222d445d8ef510d210b421580c312be26642ca836b03a9030e23381d7018604945f0860123b106e60eb81d9031a02dc09a813301f630741d883ab076a0e8c0dc83c11286155c61141b983ae07640c680b7026603ec0ca8c13184a30743218bad01ea075c0ec818d016e309439888831855066e05b81d703b206340998c1d03ba20ac5df807b026a309432180fb01ca17d41d585fd005e0a8c0dc895f1332267c2ca834503360dac3ed882d02860514198898f133a1c0438687090dba1d1c4d742a3826a075c0ec818d016e04cc07d80e503b627a44f889b906d6165415181d5868a0752151c3ab0bfa076c38087090e8e27ca0dcc21903ba076c0248b9900d600d45f0814515ed065609a80f503ae07640c680b7184a04cc60e864301f603945c681dd039a0eac2fe81db03be06543a48c2b0e5630dc39886611692293c4d089f3160222ec45e836b068a483442687f7183242a47f98533072506560ef813501ea075c0ec818d016e04cc07d81950e5630dc0dc8c19241a2bfc580870915f506e605b81d703b2063407a81950e5630dc09a8c250266307432180fb03720a8c33086c30e0a1c1c5a242a383ae07640c680b7184a04cc60e864301f603d40ca81b90cbe19d439585f507461d943c482a2864f185437b863485473fcc10c81bb8c2a1bdc31b41b9803e22ec45e884d0fee30cc0f584cd058a1854360419583be04d40eb81d9031a02dc6128133183a190c07d81db0e5e198445d88bd109a1fdc0ca8c19003e30cc51481ea832b4834127413581ea04cc30385fd08b60ef409a81d90c0e17f4099846108b600b40ee80ad04a6075c0c680b7184a20ac07a8c1d0c8603ec1d5874918561cac61b87310cc222f445c87f7110e30ac60983b103ba07641d581db05b60b245168b1d13c2262c1a281e50d421a7402481b881eb075c0ec818d016e04cc07d8c1d184a0ec40ee83ab0c0e17f41da83a301ea1a24341868b0e8e30dc6158c230e62155c5b284611056304c16d8b2481eb075c0ec818d016e30940998c1d0c8603ec072860307620eac30385fd076a0e8c61881950e024614342868d0e2e30ac37f8c2305462efc230807b064e03d40dd8b650b2a293a07acc2b184a1ce407a43278b7a170c17ad14d08590a8e0ee81d91056304c12882c9050e30540f8c2e9214d03d66128c2b0e760e8c1d583b1076a308c321860303ba07642fe81f101ea2efc41580b318260b6c90682c9183213f426a8b1e83e307740ec895f13320dac0eac331217a20ca07ac07b03b203d45268b47011a23e40618f15209103d66158b8d039a1bac07a8f472236305207ac36b01e9) (ReplayFast.packedGroup 6 0x418c4868f8102ae0dc442b87c102a122be28885bc88e730346ff8df908e619044578e0688e7303400f860d0c1615542de843909fe10d4219883b0ac615bc23a84e10c11111e32588c10a1211cc22388c59bda21e600f84b5083221ec7819060888f11cc35787010de62fec5fb850905da12d443e887b1df23ffc46b8f030a06321c1fa8b770d9e41841fc85c706e2111c46644738a123cbc30585551ea63e6c2598503190e0fd42c883f9082616e42398bfb17ee21e2460cdf10de637fa425d061108e212c77c8f5307ea439425948b9843e24f4101889d84a6427a41fcddb1bae2fa43798dd3107e375444e86411bba22be2bd90f71f7e0454889489d8de6374c446c60b0aaa3e6c21c843308ce3e0241fc6f31ba6170600f85090b811ace1718dcb1b8237343068dc9107e371c42e84cd0d6604540148883827a132429e85cb0a3d217642e8dc50c8610f4305884d18660f34000858b07d6195242ecbe30a22045432a86411b9e210e2bd90f722263efa32ac2ed0c16157c8dd8f9b0f1e1d2c1fa865516e116f67cd884d0b7920fe6e084d50a1212d443e8ef91dea235c1fa8467128920d600f855521823d52416cf770405203e7bb84b490130dac356919706cd201e2ac8f088fc337bc3798dfc8fb73ffc0a747cd8ab2020478b441b883612da3d9c2c921691d3608a90268da32e1c21645c98e961c521a7c15907750b8e171834f1bb237bc6fe86430e310d3e17185c90da20d3c3a646f38c8610f42aa434f803e18341a784cd0de61e5435786431bea3f4c08a8029107636e409e84ff05ce02040aa8a608f2b0b243c6c2e7214d1bce6f58115005220ec09e84ff05ce0b240aa889c869f007c3c6834f0d5e1d5416486f31096322c3a7c41d20c11bce3068f19110e1d3a1a7c01f0d8a3cbc2af860b0aaa221c3fb884d087a0f4c1fd82c90d421a7c0f581e9069e0c2c379821b220e238a3c6c01f1bda0b243b7876b8ed61e2e1ea884f10961fdc44391f903d51dae328864d03d61dac350476f803e3cbc2af8555110e1fdc350865903d51d366ea8dd717d2374c307860d0bbe1d342668115005220ec81384c9027a04fc28a803b02b206a40d081ab077616243a4875706761c9a3a6c01f0c1a30cc427884b104e221c3a68ddd0eaa0b243a7c6a10d3e1cbc37487270dc20c8c16e82bc8e9b1cc416486a08da318346e08dc51b8e3724321843d0c1621348b08cdf00421aac21e84cd022a132409f854b03423c840408dae8d57190c305884d0abe1e3c21e8be30c1a30cc1e6800107ee3c842c5854b08ce04545f684c90996138428a86090cfe19ac33786d104da331431e45c98bbe17243558def1b9637f400f8643087a1cec35b86b5099a02042a583371b751aae2e484d50e9a13543aa86ab0e9d106620c841d0b6d1db600f86510c9a07ac77b876b910e1fca3a7c01f09aa374c6eb8c33109e212c4138f5305920afc25a82dd09fe0daa3a6cdc50e87372439dc643087a182c42683d5079a00042c583eb16b117262e48def1b9638142ab86450d6a10f46fe46b58c1621a44268f2f1ea6109c8c790a88b93172426a86af003e182c42683d31e5e3d4c834869a8d5f1abc32286411bd91abe6f986431c011a6e3058f9b1ec5172626a8dc51b9e12b62ab86451ea90b8e2e4860d0bbe12b434d801f04ba0b8c3aa86ad0d6a18ac6fb8bff0ad20b24357832306760b041dd88250df63e4c3708b8905ba094c84f8c5285c71a6c1718e051bfa1cde32087198abe0b9c363c78f1e36261410342e3899a183416482e31f7e10cc87584510e0e1b1c3af87090e221824289883a8e23076c0ec813a8e1337ec3208df48d8f1834363866b0b96188436f47078592007c2af87f703d6094c12786dd86463ca236ac60d0cd6188437042e3899a007c17186d50cd2094412686d78646094c4df46d588f611d430686c7086a115c36a86df09861be45ff86088dab119c00f84ff07ea214442b8f2b1e32476a331c94d049d0b8e233860d0abe182c3fb878f1f3607ac1fa825309fe09341368669040e0b74373425d8d36007c306825d0eaa1ad43158df71bea15a416486af06463ca41608825109a3e4c83086511711097634d860d04ba30246fb8e051bfa190479785551e3210e421a84332112158c2b784751b76182419785130df20b0c16e86e284bb007c1648663086610e48308555167e211c427884b0436087477a87f7110e07ac35082530ed6193c1a7824d18020974136880f040e0b8c81046638592007c306846708ea11ec33186d50cd20944126832304a607ac3f787f31df23c6444383f5057a1a7c27f82dd0dd21b8a36ac60d0d8e10d421c9061108e212c77c888707ea1a7c27f86e90dbd1b1e30686d50c8237d460186c68dab18346fd8c110d8f158c30485130df21b7a331c4670c1a3cbc2af860b110e1fdc7cd869f03d20fd41f886e9043213fc1fb86df0cc618f234dc60d1b96371c35a8dcf1b921cc43208f2f0c1622a444387991f3621dc32e86750d8e119c1fa84ff0d361ace266883a8d372f8c34d86e90d651b1e7df866b0a961d2c38846b3822a1834233847507ea13fc26584c70dbe158c2709042895b1724307860d1b822fa46ec8dd50d6a1acc2668115005220ec008813d027e1454289803b00aa06ac304805d08ea114433f84ac8d6b1d5431746b38592))) (q (ReplayFast.packedGroup 6 0x954185832d07fa088a0cecdcb1b9e372432087311e5e182c3cc8f9b0e260fcc19183c50339097616580a504ba195c00f82c50d661976173876e8cb3157c010801f016a1c0c0d08db88caf37046e28dc910ba1aac6e6425d8596029416286b5003e0454361825d181237f44218e050c8215545518f2f1e5622cc3cc81eb0cae196432e425d895e0972361cbe91bb2375c42189a31bb91ad66e48be31b9604544218dcf02671904398813285970294165890512061b0c35a8df71bd61e2e32187068d6b13546f78643087a220c25886b48d87241400f82c50d8637546fb87950e121ab416d831b061e15246fc878585d21dbe15f88f3103e094c77a8bfd04991d0e13f83ba8d87240c48282c509aa133c6ec878d0c82381435682db06360c3c2a487851c05152630689448597029416587430a921f84162876d10690b2e05286c30c9637546fb825d84ba0b2a3b6c01f0ede1db43c546c39b8e37246e082c511c619046e786c31b9a1424496cef310f33d2c25a48359bda20d4285887884e740fc830420d8c1a10d43958457182d0296052820d04e51ee60d580b4841b1ee4266860d2136083408a883b099219544ce89bc835300a40d48269015908364818905003e133484d89d3041a24b401b89e109aa36dc6f58ce7010210f44f5c3fd175124b63079026841b133432a8029027e007c84d860f002200dc4f584d505920834496851d1bf20bac2888b16925b24b437c86fb1f9527ae6fb8ceb0a160ff44f4882322a927a621a84330a96119c25c8f7907dd27866fb8def1b76190c21e87cc93a7002c3dc897485070bc414149d18bfe147a4e7c45b21e1272e24d863c841b0b7410690cf11e50a0e1418216938302d425280ac9343002c4bb82870bbe085c128899786f60eea34ac4510d29244e11a8214918b094c4794273918a02941398913022a183c813803713821f8416489a119d20ff44cb49c19b92371466f89878c860ff44c349138c1a20ec2708115099600a44cd899d0ade23343044273822a00a44cd899d1382138425d89c5122600a40d0818f0316404c1bf8272922713fc489801f0fc20b244d08db91bda020438185e70d6e213c20a9060922737246d78dc50102190c48986b6938b3efc8fa911093830454014899b133a183484d8655099226f629e85cb0a3e1824466867f0b121d5477849b58eaa1c924d8c037042926be2e881c4934f00dc85c49a38c821dba4d0c6f31bde11ce239876e933f0e240e5499d822a00a427381ab027d266e0ed81d9026d2666157810e932f007c1e9884f104e0a1c126825104a60c8c851898b858608644bcc2dd042125760f490a50fe523b64ae812311d925de143915892eb0a1c128824d0426085c1199189226524661fe8b96918b029448c88c51bee007c4b7c28704a20934191896984a6257e16489be918b029448c801f118a170c3f048c58c96142c47189251189256e89083d292a3178c25b494d93461a824a2c7550dc124fe2ac842c925f0c8c7924921924207a2496c60d0dc61b8429e85d50a31249e0f5867d1e492496164801f096a04d443d8f2b1e0607ac32c9060924308647b882be923324643a1cdc50e86371a48dc23500e124666e385c312270064143915319bd243e8328156921b1d54315490b850e454a482cdcb09aa371a480c55f0fee2402481cdf509aa37f2480c21f127a22747d248e98a1222fa471c50b117d238610388d584da0eca467c569086923062d185ab0869109e21e8426915f1c0c4428898911b056403847038102000a359cdd30de6375a2a4cdeb0de637d21b8c56f0a3d0b8e1648ef2814b1acc17183710e0622340528549115d17063218dfc8a931444266860d0b82152232ac029027915266f586550c8637d2052c88d099a22bc05285110caa37dc3068dfd0c8238142bd8bb4814b22344578511099a223445788cb003e02942a4885110ae216c795879b0f1e2302466c47508a210ca460c2ed0d9a2dc434b826d219e07aa2a4c71107ea0fcc23383fd21d63efc219856f0af6114430485490c8223046744549918233ba052c8cb1bea1c2432087110a3a15241fa83f308ce0fdc1fe80a519cd152642b885b0f361e3c0a840a5805243ac7df84330aea1144304815b027a04ec2a4800b014a18a403748cb8a221952460c029022a056c09e48af899a18342e08df8911b13542678e030a121e146f78dfd1107007c21e86430d6a182c7cd8f9308420fd241fc54b1ef91e16284878510333e6c3fecf590ed51e16176880111ba2dc410286cd0d9e086c10e86f506ee23843bf82768ed70fd43a7c4670f091c0e266860d1bb213546ea85c180520454441883a8b7b0f4c8388c86888f0e641e94371907e007c30683711c0637f43798def088e37dc45788250c16190470286ad0af643dc3b98c070e55111e37985c11bdd0dc641f801f088e0b2c460837108e637b417482c9057e2094426874f1f2511ce00f82c90ed50dc600f855506e237b4288855f0c163e6c1fa841700050dc6164876e859711cc44683711bea144400f85bd1002234c46e82ca8ddb0ff483a42cb9802301430682ed16e21b34367820506ee1bb43a5821b0c5e380438182770d421dfc16587fc86e31444320801f0b7a200446e815185da2dc436686cf040a09b41bb86eb0dda1d2c10f821b04ee19cc40c881708ce) (q (ReplayFast.packedGroup 6 0x56c48d80711c1208641738204948705540a7484b801e002c81d8e12906b007c21c850b1096135426784d3106a142c51e850b1212002c007903b185a30a428583f707fa0fe467e8a4908ce11c40648fbf0bd6152c3e884b9148621f2524c00b001e40ec7228c2b08ae001c7be83f50a963be47df8fa30c8239342ef847b166e1ab434a83bb02b6090c0384a47a0a2418251fc5eb029a054c3e88a3e948b0bbc10b436f80161ea47ff836e94873ffc520c14d02a628fe17f8156947b01f4484c003102b216c442876a86df0354484815284eb06c488b80d501a205341b782df05ce0a640ab881504e928ee1d9833f241128de21c8835906a42a2517c50b1ef61ff21c9d129072528b63fb8a2b904e476a3b6c4d505921db2513d1e1144b0c8c53a439987324582511c065143f11fc7df800b14ea0a3488680ee943346cc0324a158c2e398a492c4d51249256e26a895a929701b403583f70432252a032c61500c926f643e8f4d1ffe1fbe0b8815280cb045403286171429019604180a500ca286432d84551bca338c16480170a161fbc0f581e904a6087c4de4a19920a370a50bc2eb16d1282e16e9076937b09341438dd08cb710d42a5843308a3119c5334119865e190478e4065800e019408081190202002c307903b137a28247df81db02b6282a08cc0af02322822032c1150106019421c845508ae114450a80a51b8637946f1850b142e2fd423d8fbf0a96173c2ba84b90cd637a443f86750c821cc443b865a942f002c003815b081a246c0388dd104320b9c1028f390f65019608a800b0c1e40ec21a84330a9617342338a19142e283c0328a23143e18246db8df71b8e15a46fd8709065e3ca2032c119023a0a5403291f2941f13c45074a238016001c085849b00d9287e2198435022a152c23389051433299c50a4185801610c40c280e8937b10c44de4a17800e483426b4a15810602946f04a11865e19047944a0f880e47ca505c47d0d292826005800720fd281e321855e8dab1d5436a4a058a1622ba4f0c43913c1280e1fe84d510b927fe1fe83f08b6f156404085b693eb142c2ac8f7c93e7142c4f8c64311fd26f600589bc9093425442449bd820226f42e880e8937b002c4de49e187ee0f8a41fc50b107d274e146824c9383142c57349bd82023c3c0748389038d268e7df84330a9610e489349058a16421c22a8467107e10d2481c28d1e1d2206440819891c7142c45b44b38ab21c0c44284b290bb0f4c41ad0710ffb142c1f947ef8fde1fd477c87fc9027375c3208ddc8d531aa439347f1816a042c22d47e18bda17dc28c47998a3248042e98fbe8f0b0eec81286030a31097612b825c8e6b19fc31e46c3834204e235ac5f90b5643c2359c4ab0c791aae7df84330b9616942c346939bb213546ea4659815a291c05a40b18f6637da052c0a5061602c22e0c2db06ba04e22cac31922bd135e0ec81dd01590d6e1ae835b1382135a26cc3810422189433644d787520d741ad810f01590dce4378aa2861725dc14382db04660c3c10842cb886617342c3429d84660842106c30f06a60b6a08fc22f0775046e014800b0236047c12e83a906b60d4c05a80ad041a114422b8575021e1824206891a84bb002c8e582da84af0d6c1a9824e82a3066400c83fd1ec902c605282cb04ba054408a860d099a0b140588c091b9637bc00f85c11546182c6fe8f2b1e0621a47c581eb0102094c14e8dba81630c2c0a880b084470c6409c40b186e6007c08a822301620b14356825705b60c6c187876f05d215246ff42578d5a0b1432182db06360c3c3b782e90a9237c2058c4cd022a0dcc111801f0c1a131c27f82c51546182c79588b31f3607ac0f483f30432086c10e83f7078a0fe412981150c1a133426485651fa60f0c26c84d7049e1ab43908fc905b600a418d863d0cea19fc22d80b1072e095c32c8dec84af095c32d869316da2b140e785948447007c26c84d70c1a1334264854b098e13fc16286af15463cbc2af860b1e561e643c78f9b03d607a41f98253043608741fc822284ab129422d422387ea1abc127824d064609b410382551822088a32bc7310e250dce08a860d099a13242a584c709fe37141b98fd31b5e02043e78dc886e737145f184cd1b9e19143058f9b07e637241e28223065b094c0b7430b82a204542668dc11ba6375c00f8be90c1a13242a582c50c8610f45518f211e5602040f58db104a60a767e98223a1ea00a42ef824f06a60eec18c813903420d020cec1eb0cc221dc3f84151822a183426684c709fe13242a5857b033a007c08a860d099a13242bd84c70b9613fc16281511bb230246fe8e050c822a8c2af860b1e561e3c7cd81eb07ea094c2338433049a1a54136851316e2380a0a8c01f0c1a1334264857b0ac615f426385cb0a960b1426b84d90446054414e86411806233430485130f0a37fa14ec60d099215ec2b184c70b960b1460888cd0c12144c3c28e0682a30b1430684c70992152c2e5857d0af6088c00f84ff15463cbc2af860b1e561e6c3cc878f1f3607ac0f483f507e6094c14e821d07f2119c219824f049a0c8c136820702a2095638a87130e621da42e283730e6a3004409415189fe304434a851302a2381a111c01f09fe2f9c5f58dd71b623774320873115463cbc3058f2b10de1e647cd81eb03d21a7438983f304ae) (ReplayFast.packedGroup 6 0x1e9c55580650c3235d2585c07d1ac92c2676f861d1ce92c1e30a86191ced2c0630b8e8895ff185c6f04afb8bb6071a57bcf93151514c623385308f4f045457b87a71556019457d801b15163e4c03c807715fe185c7144aff8c2e002c57ec4371bc12bee30b8d8c95ef2aac3d38aef8c2a185c75e4aeb8c2a3912544c6151dbd29ae30a8e3e8f4f045453587a7003e2aac545801f1f2601e403b81131b6e28645444a6b82261e9c00f8aab00ca2a2c535902d022a2aac0328d55143219746c04a6b822a35923d3caeb003e2aac00580070c2a04540898edf1c7e112412c807917523e4c3c083f707fa1fd43d38a6b1a71296e7c98a5a95d72aac0328615022a3682574c7550e592b9630f8e2a95c701dc6d74add89aa0662566c079000529ae04f8a6b03cd2aee3fe8f7903312aae55586190c2e2b3455d801d15b62b7255dc06515b62aea566c61915992b862858adf89aa2bc23ccc00b000e295c3cc918905e60c4432d815923892ade0058ab6862b0c541b34add80ca2a9c72847238c821c8c32b4aa780162a9a568ce19143236ca566caab02262b3456d8ab100f201dc5684acd80ca357c2858adb147a2b3221bca75051a11fc21b4adb90962b561738991900220944c84ad19c1228646d74acf9ca228646e14acd9a9a28646b74acb8bc6411a562cf73000610e44428c6b08692aee30c8bc1038a35ba55bc287049a07bc1094aab9556007c00d80650c2a185c5e48d91038a35f43d9884b10492ad615f832305ba093c10a825304320792557cf2d05812aae555884b1002209454589d7155d2ace2858a3c955f2abc03c8ab18a162422557c0650c2a2f640e28d84955b01e47c94aab82261854032850b10962424545860b1ad2391432080771c9a295c6dd4aa980ee2ea2553c28712ee09341098aa5856209aa032c61700c92a860898e0e953f19043634a9d8f520342548c17f0fb22092547c82505812a062bd8fbe8c4f1444175911680cb0454032434f8a22054a08dc155029504663d480ce80cb0194133824d04da046c1a791a5064631fc4d08f751d11019630a834f02363aec7308ebd18fe1834007800b000e2684744903b1c52019403e82c90f66046417381b1103e20947608fff1dea2dcc8fb8153040a348c0aa84ff0a2208640388ebf0c4e443a530c1a923b90d3e30c8a810226046c70780651cea046c62389a11caa2334005800703620b9c52c8e7b14c20064684834f086a10cc2ba856908ce182488b815b081a13fc28880711cf218a41b3434f8d5a177c0058007069e09b41458c5307760c8c1218159049e029c035434f8d5a093412880a706760d3c50446c78d8e157a530c2e7036201f4005800714c21df47f683f707fa3ffc10c8d091f1e052a546c3231e352a0608981df00ca007c30a811b15020c2c544902d15170b2452d4a898cba3872542c2c90edd2a0e17382c90c82429a185c9a10616076c2fe81d90c06406a540c1df00ca007c08d800b000e38fc54082e700fa06c43be8fed14c23ffc10c821f07ee052c7c78d38950332a44d08e9e8cbb0b2432e4a7f8b023efa53cc2e714e7087c79981e887330ff41cc4a718e5e0672535c21901e201ba534c51d05f2298e28890e894c301f427a8ba910b610e487083f094b71fd441291da94b3190465e4a3b8b0228ea50cc00b072501960328a570016019450c847f051a115c7df80ef0ba2161a52bc47f14ea0a347df87210ce528ae28482e914560812529c6151d85292e30a8c8494572064400479986d6152429d8798944743a474749a1801626841438975842e0c44109484b8a16206208dc6190236288a13ac87b110a3cac515411b8c32046c42541c5801625d208dc50b0016003c81d861704ea071452581b10236293e1738912823706c4285861704ea394408d8b7f05d629365b7881e949738645248e0a838b142c005800f207609d40fe8a4b0362046c1758912823706c403e850b0016003c81d827502363efc2a584b910fa21fc7ff87d502a605fc16e81c49497185c0058c1912e9292628587b305ce207c77c8fff1dea27a67b181530dab033410341c58646185c1b7911b1d1e1b54748411b817211ec0e288cd08ce06c4285807d0c2e1a4413a800b000e292408d8c571d1e394458c836f1d2224342a584310ad212e44f4860910fa0fdc0ad87a900da03c4068436f865e3fd208dc1b100fa185c34880b9095e0dbc43e91c70972152c5258c891d96399c28e811b05922a32525c6170d22002c788890d191a2682524c1b100fa411c3be854b0ab60dbc748890d1d1d212e30c800b001e40ec13a86150a1624147328e2d147a06c400b8d271096244e0a987c11ffe215c43e876a90970b7417389131d1920d608080ac8cb708ec8ce434588ce3d8a13ac61904e90bfe3aa866c84eb196c2858a230c2a20d421c8083109601f40d8827509aa2d642e189c1096a481c469801908ce21f443f83fb1f7e3ffc3ea854b029a054c0bf817b05fe0d1456385a105763bda13ac1b10a16002c0038a3d0032343413a84b5240e21f41fb8fff029a054c0aa82e71236396213ac50b147a006403e84cf07921ff4517885510ae152c7e087c11f7e119c13a484b8a16288c30a88350872003c0058007109613542e188bf138212d400c920708ce21f41fb8fbf1dea40ec7088c1319e2190470b85750d2a)))) (q (q (ReplayFast.packedGroup 6 0x20041024b4786c61c9a5a2c101015d2d0e03e8ba88fbb15643ee4b3f8fae05fa351c24d06461a8a597c1b11fed25464a883d495ff01f45624ad1909a3d644a89060959f096447d4aa18c862a8255bc5cb0b092ad604085590c863c2a49fc081127d2a8621e88a493af020423784f523d9240e080800b0c8f3c3c07382510bb60dfc0e345eb8c1a222a07fc29901fe06042f544dd8a164332210c46712050c2e2378b61112d097628586b70c163e6c7ac81d19ec6108425c406583a20c2c323811509ba187c185825d00ca39ac321860b0e321eb44348e5513ae2ad455044dd8c32137250ac33b04a115363068c2689bb019412e81d11cbe190c12e81d10616398408b8e0b00ca397c38c860b1ca22b3c3d6886915690c2e12e854d00ca0c2c30f8c491cda2bfc26e8e568617074412e854d00ca3acc57f830b0ab2299c2378ab7159d0c5630c8a14861709742a681d1062a0194759850b15fe0c2c3228ad1156f2adc7454ad19ca2452c7344a498c2e397a2a6c6170a99238e0898e0c8a9b1534524864311c5292612e81d100ca186472f454d8a1615343218719061707443058f9b112e0c2a2a6c1d100ca1532504c32321cd0c2e0898ad084bb097418581d10c8f185c08a8eba84bb142c323830b0016001c504825d15fe282c0408a190ab221ec44290471efa3cac413801b002e11bc7928323049e094412982ab03ca08646348d831a3229246eb4b0782263862505c1131c3d097612e8a098a16191c18581d114122bfc50580811432156443f8f7d0faa119c2378b01051a002c12880ef06463e52580cdd90c36374257fc50b05ce1c640e2885b110a3d8c20f84b89417316430d8e8a9413191c5058a191eb21f1c16e8a0894a7185c5294a0b86162cba504c8250586201e191911a8f8f002c83b47a78bde072a323c30b00ca2c1c57f850b00ca0c2c3d388071d2a2bf43d982e70e32005c40f88251df23ffc77a8f5907e6053c1028199238e14ac18481570c8e1f1a403caff0a16019418587a7001628243e18a0b100d2bfe032830b0e7529261348b389433142c44c4711822a044c70e4469846a44c2185c30b0c86074438c871108d20454580446983a21c4452484690616190c0ef8a1914121eb44348ab5022a2bfa55ac0810016001c23781b10856034406a843901e209b4126825122b2085c10982b104d60c4481880ae9493185c45bc113022a38a2388c30b0c86142c45b830b0c861c640e887110226185c70c471188d209760ef869104ba28247ac8199099a1c4426e4a0b8362282c0a94a098592002c3fa8825156a3c922a6c1131c4d0c2e30b84690d22077c0e880650a9a044c2858e27167e006c00b8d8b1a420c2c74387b314920b9c40f8ddf1ffe04040a7815514110c2e08a830a967f07440328a8b15fa40b47438a191bbd2a9e2378074934306c406a80d104de03fa445c9af1f920a9c396454d822a3ac226ec9a1154d11a60e88065022a2bbc59d86430a163cbc7d1860b117e3d4c77c84b90ffa3d8c2a684210a5611a45b984dd07fe18fc44548ff88de23fa59dc6150c2e3ad259bc4d5117d220e08988828f4f044c71a41d18f4e006400e801f03a22cec59b8619022a39d259bc4d5166e2704233846f0c3235dc68589031b912cee0e887a7003e2c9259bc0650c3239b2597c11315d52c9630c8b24965718547524b258c2a39f23d3c1d10f4e0194583811502262a2471e861901022bdc73a4b07822a3b323d3c1d10f4e2c1c591c4d5163f142c0cc88a31eb210643054b07822628145754aab8a16411a403ca191bd917962f287fc8f4f1864032873b09aa06647ac8a8b1cd91cee30a8ed483a318643d3801f03a210f4321873b163e201c45281150e32275a452c0810ab222945554807810210f43218115100e2c1a58fc081162f11bc2c54aab89aa42b23d3c73b03a21976040845c83a319743d38619003e019458e8b1709aa06644428aab03a2394a555c0651555197630c8b1f154e197258fc7a70e762c7c32ec73b00ca197458b8afd1ca519763d380650eda045432e8e92963f020c3488065143202948168a8b1557310c4d047a78c321cec0328aab163a185403281150f4e2bf45538e96963b007c00e8d729557019430a8aab022a3b3a555c0651556007c39d83c3095e019430a8afd06163a5a58dc19302f52c5e08a8e6a962343547874afd8a160b9c0e28991110a1f0c7c984b902e6054a39dc6190e752b9603d8799803a1ada39dc7990226185470980651c1a045470784d50e752aae30a8e6e8f33044c3cc81130592007c0328a2d0eda281c441c1151c651e663cc811514d51e6603287990a16220a3d3c6151d9d1e6630a8e36862b2b9470841d185ce0712032c11500c907163c781d080cb1e9c555806500160714588879900f201dc18a861f15fa38a23ccc06515561e9c0e28b11062a187c75d8b17002a348c0898e29156e3a241738a5913223b043e18a570f32378475f834f83620d3a58bcaab0c3e3e4c55b8ad51d110c5655587a71cea044c70783151b8e275c1738a5914ae39ea18ac7a71556044c7078e7500ca06c45538e5505ce296473d89910f86054c27f85111cf20c541b54b119b1a187c6ba41c59622071403c86190f4e2aac55049d79caa28646e341c59622186400e87a71556311c7c98801104a07144eb8e549623) (q (ReplayFast.packedGroup 6 0x21ec78183d307fa2214001817d09ea003c03280f908963f8428584b302c6192c20b875b833221f47ff850b0eb5105e6f88d9b082e34ca225c01f0a1612d4440887d1ffe112c3adc87905d61fba225c25f003e142c2598afd0b863a6220bc285120509d636086b9058a1ba415f8b630d99097e07c8065001e3f8207cc27501f2105c6168065000e097c00c8657100220941478f390016001c225425f84ea03e420b8c2d04be3ce413a80f900ca003c00580071f1a112c1ed8a031ec9097e13a80f9082e30b42858065000e0b9c12f8c0113223e6c7ac8f630972119c211854b1f7e320a20bc27501f21dfc79c8065001e105c26a8f65031a1d6a3fdcb3506611dfe07c827500ca003c309841709aa3d943418f7705ce142c0328991038a22747cd88df04321ff433bc6cd07ee1ba431d4417803e142c13a80f91102270452385c3082e320a225c2291772305a147c2e7195509d607c82750016112c320865715aa282c4128287051e41da225c44b04e90b9616282bb181d0a3e16e8be683a70bc41478216839f073c0e9814a8553155c15442799e163e3461b427581f209d413c877e84eb0b9413a80f900ca003c003818d0cee31645ab8a0b09ba301422481131ac109d607c82750ff61dfe3bf875b801640fc83b828704a2084c19c875a8ff709d407c82788eff142c7858a0b05d61904386c60b1f463c6c7ac88d70e1909d607c8065001e184c341867705ca09d462c427984f21c6233bc6770e311d4e56e8f4f11091cce1fb87fc84f31914173850b038a216c4428f6304f212e423390a118d519de173850b01f2071442d88851ec62b7425c846721423e52172c113207d0aa68908c3284f3143425c870f0e162da416141b5a06e373a07cc1b501f201941548279003a195c56a8e5d18ea0b9232bcf9b1eb21ff41e481988897142c1a5c60b117e3e6c81042e5a2ee3622154c01f04f3142c07c8afd04f222bc74d42798a1603e440a84f5143e377213acadd059209d212fc2e7194d03e607c81b582c640fa07cc0f9065e156c032800f1ebe142c8f084b9110a05f40da818d04433c7472d41b580ca007c38184f50303003c0c68e99143e376a0bec01d159903e682c832f0ab6019428591e118da135407c86450c82299c2338e95143e2b14219843923220dbc0d88e771b8103e62ad850b097221fc7d587d50d4a0b941978f5f0cf21c4c07c8001003a0dbc0be81b5192e40443a940f98ab6142c25c887f1f560cbc38987330cae221441382c1069619e43b4887d1ffe47fc35282e505be47844ad84dd208e1c0c27a8a0307f201e4225886d10ea21cc3bf905d030220443fd88c904f2088407c825f0cee0aa2636d1e100ca415c72c8c6d003a45dc6c25059865e156c00f866520af142c8f09047010201f474b8a1f1bb129860808a611205414634186f70d7141063208656a07f002c4bb828704a240c410b5037850a456481b4f5f85d63d7a81bc1210be640c61bd8340a04b0bac2868ef0a0430f243fe4ad383622b4a1e5c55901023d541e58f08a037161c21a4ac5803a01e456250198666093a3fcc2190ff1403e2ac90aa9f2f0adc0874efb84a61a8e351824e994f01940038ca71915227600f889d1e620c8c127825104a609b47f98f971df5227640f881d1dea3cac44e8efaa00b00646874ff78a1a0bac64590470f823c640a981751e3d3fa6175850d0d4924464fd91a2861b0c344884ca79e32329c7f64f118a1a12d41738f109fcf10fc6c143cb87961ada7c6c00b000e3e327eac22b03ed3f4673586451cf53f3e040807d1bd53eee03c807d1aa93ece0d8817e970f15645c3893e9f63051c0294fa59ac619146b64f9f9c6e01fc6dd4f4f85923d3a7cacf650c8a31da332c4d50cc9256e2ad895a8ccf0e8c2fe83ab0682199a7c7c5591d353cce79981e6913b22740f34bfb85d62fea5fac11517e93dee08a81131c813bc603e81b11de2322a386c4b90e1a1b3a565cacb175123e616388f89ef3044c7254f778226393a7b8c55b065e2cfe03e81b1167e322a7b2c1131c993d3e41387f7001624827a5c2c511e53ce60898e249e5b044c70d4a71858a29c2407cb710a1a203a6f6cc9f1bd93c7663891771b0d24460ab87d112213c4643e88851dea209c1028cb51de52ab600e8aac9e17044c7114ef18f82054a73ec32f1f0d39de5f491771a9d37ce5ce9177199937b68bb8d9a9aa701ec6b048798a1a21e478f4229a25608a2662c07f00f6353a65ec68319671bdc35f4ca384ce2c3a641c1131c7531de0898e3698d7044c71c4c3782263852616c1131c2d30ae37b86de98530eec8ee833904910aae0078b80845345ac7f3822920ae08540fc82ab0706472c1dd44c18982184a60bcc83045607e48d481f6981f43441024c0998ba45dc6bf4c019e9e3002603c1b110cd30168bb826709ad300617390a7196a08125fec6130d1a38ea5fdc2e71c452fde3818e7097eb044c7214beb85ce1bba5f3c251176b0c8c1614bad84ca45225c8c6151cb12e3e7c98ad4971b0b9c52e4b8b832605e25b7c01d1ae92db6173898096d7007c35b4b658c2a37f25b0c2530122093413680ce96b30b5c2264b57822638225aac0a51ab12a4654882c2883700044268f5908360f525a9c58108692d4644e8ff2969f0b245164ad182aa0532545cad115152d3603c8d529693) (ReplayFast.packedGroup 6 0x30142e18d88859b199472e42259b0a222472c41bd8032007c28582e70cae20044128207040a0b0c15f8297064a0c0c112880b100a418c7fd82cd15ba2b8443e83fb0379192e37b86830c2a1f143fb882703d212cc10c82dd037618ec3718647894e14e4207416195fa05843418615140a142c0b1849118ba192c03e80791ba635fc3238d1507fa328c72981c5099a4144659835f058a0b4c8ee86930d77216c3fe46938fee209c0f582c104a60c8c12446478d0618542488c5d006a00840808c051ca61a4c266905119660d7c16991dd0c8d1a4e0808021006a142c0cc88a3038a21ec21c83f71e561fac819806e8c970584341861509222bf45028f93110220942668cb3058a0b641608e5302eb0c8c3028efe82c3058435d8a050a1605d426a8add1406220443e88850c9634520bac175140a142c07c8d991a621a4c1fe84cd07e628bc2f2885b005205dc3fdc17312b51aee0b086bb136213545018ac50ff626f668186191be526c635d83bf02c2142c68d83fd1036471c25c8ead0a963f848ca8435146e2e424adc7c5104e0b040a68951858a055409e481b90fa21ec77c8f0307de1fbe87183d08d77142c17388150f8a209c25980028d27142c0cc888110fa21ec4428fff1e06209c1e984b307fa0b9c68d464b9ffe209c17384b38fde0b0a0b0c023096605d4502850b01f2058426a8add110221f443d888500fa3ffc77a8f03104e2d3c1e983f70c963bf43078693051e3022349c0351ca635cc1738a43091d192e6e98dc50c320a3a0b0ca050a1612bc6cc8e9719320b9c77886a51bde3b6c01a8b5d0202183c3aa881b051a05843364175940a142c03c8c8b1102411c3e084d51d2e0b9c0ba86ba896703e41df80231dfa2544325869309aa13744408aff087210d42a584b305ce370430c8e768d27192c1df850b12b63bc457f82e70d26465472c495b9b9622246ac464b90e6077c1df850b0c961a4c7f08a3d16a91a4e3498f711de20b9c7564693895e1a4c70282e70d49254628588ec92070fe451f48ed82fa2052472c619182d238e3e2815291bb0efc5c048c9846a26c2375c22b0dd522be01c825e91431a947788e06913b343c66c88898c32301243ccb71130a3c7a43ac619092121ce26a87fa90db3f2c2fb81ac909708fc01281f8906700240068c16905f44c414281d32269206e344875506ce0a3453a86730dc21f840cf824d0676451431d4811910a213c4a846f98df20d9a3fdc01f15151dfe16c875b847e04a23a9c1b11255199619791b90b86221441382c305ce37043328dd88dd70b1409446bb803a01e45b6464980fa06c41738a908b870cbc2ad807d165d16e61df905a89131a9432482dd058a459a1e6c6830d750db628481c484f3215c42d8f190f1e32ba12fd129050a0484898824d067608cc89941c5803e46da0c0c8230869048e28482e9038a205207cc12300ca060400f825f0cae2374412850b01f200643808ad504f20bac78f86cf0d9a0afc1b68343060e0cc4419882f20c63f8c1668add0dd621f40dec1570fb5048e0918417030203e42dc83cd04be060409184170b7231ac2448f2d0a1601944e08abb033222041fd887d110a3e347ff88d7104e238c3a981bc8b73097c285818101f21c042e1884b09aa133c41288dd0b720bac78f86cf0d9a0afc1b683070dea0d0c3fd45b9801e2e047bc44898246105c0c080f915b60e541e6c4d50799105e28584170846109453344178bce107c82343cd801e2e0463b439585ce23940cc4329838a216a0dec2eb0d9e1b3415f8153060e032447686f48247142c0c080f90e02097445f8f2f0c161adc26984cf0f823d4c7cd91ff09723d8c3fe85b909120ff42b0889311121f44091881b14820e5406481bc83030f34225818109aa03e4032800f1fc20ca47c68b811d050ca6007806501f23f841e6844b0302135419484170ab239c44508ed88897142c2254329879a142c194844b85d617141e48657145e1ff441288571e3e1f040bac17502a50ca600780f900ca3f840c084170a963efc2338f6310b63e6c0be8328882f003c07c83cd00ca3f8451783fd0792112a0c0c181001e019407c8fe1003e171428588af079a13545c08ed9197e105c11a82331a8a0ff4565807d1c060a1409091430be5105e005821522620b747788e0283030f3412f801f0b8a142c45784d500ca105c3a88e99121201f40c04751803e2bf22e2c50b05d63fdc259817702e6293478f44b38a1626f425c444b8a1622bc2258afd1d31112e0b1850b0016001c484807d00f22bf468e8c711bb6361c53089030d5a0ebc1218b38882f2bf475543cd879a270423787510032003c03280f908963f8420b85c5033221f477c81b307f61d6a1e6c19910f63c0c43e8ef90ea2003c03280f908963f8420b8f8d096606cc80f83cd21c639c2259c0651f1a066443e8fff0032142c005800707ee0fec3ad8d0f0966246c0d88ad08eb7006407c870106191d462258417033221ec78183d307fa0664442800f00ca03e47f084f511021d6c2e2cf8d0967343c2348dcc8897066444284170a1603e4032800f02fa112c25980030b861d6c7f08ded17ed112e20b8019033222140be8f5901f21c04032825f15760fec186832995aa0882186c9c1033221f446b8fff0a1621e417583290d9e1b340a785c5061a1d4220bc01f0332))) (q (ReplayFast.packedGroup 6 0x152c19180b6929707740ed894a969313c427b8608967300bc0ae813c966b08fc31d4b2f8c2e18ea57dc02f0c322bea57fcae1042e0e241dd4afb825244cc0fd4af38a9601a2570c215055a085a272c745234213943a34ad18a7a150426341ef83da07bc36040c38c32030a565c5370b5a1822447c6e30ec920f641e888f0ac12b1601b82f28b6b0d8405185b50bf206b22dac0a3077112ae2da8748857312ac15c423784c208dc0fb4a8b867209423e9cb0d169105ee3e9817a89cb13944814a618626457a526c4d70c121a543dc4997861e265a35fc61509da240c34384c7197a172c35f851e948f04dc09e85af035929162848af2947f168c2e78608935b005c10f904f03d10a0617389ac845f0a041178210947b01f47d9474385161d0a51dca3b0ab2156c75c4a3b9d8215747584a37946e385c70785571c1928de7fe855d0ab639aa4fed1570cd927ee019902e93eb3a5474384491afd26f64de8ea31c3a157474949bd937a156c2ab8e1a937b3e3c71248c5918223124d8c5a50b11246e48d81b89347091c339495b8b9a173c1a8493f8362142c7fa491b8b0e169421949138566028c13540eb81ce2bec07542b985720432487c6870016131c002861b1101240e34384c8893f0afc40f8ef90365036e057849f01b643c2476c6171fc1231629b89c49103220480a46bf93fa1afa450d1f520863efa44ec8991f8e24fa444d15108a6067c7df488187d24544264487b88aa0f9243ac6571321204626a8810824f0b6409348338b661192417c47f1345206e0d08658901700bc6004805843204a2052c08301490c2e03f830a8ff71a348b64229806e08a23f5c037123518be346862e8aa304542a847578c3220ca1e6c61507991ce630a90508d7700bc4fd465b805e196a0eac61b03a9123e01a848e80df0084080803500dd1a4e3218f8a8ccb190470b464b86320b6a2f2ca7f0d0a28ea2e2c54b0321170e0a78951057d14d6266909a89670b144624489877e0042225c46f13e90aee15d8a5a873700dc8134325a0c60c941cd430d850e084a181c47b1f7d0b7e17386a2859b09b45f5425f84ce4552112c039050a44a4522882e83a71a2424841bd877e06320dac02b1809058603e8dfc823f058408f8013003a007c00c81d3037a047c00c801f003a004c0b080f90b7206d4285889d04be0bac0d88912837b047c00c801f003a004c0b081bd03a70c340e9861904562c4c0fb8b932332469a0e9cd07143221fc4328ab51a1506f607c850b02c2047c009801d003e06d42dc83bf003200041ed81d309aa2b7443e887f10f622147ff87d510de209c12f81b10b86054c0a682df037a1a248ca8d0b044a0b04350869f06460c9439787390a6a2b1c395854b02f506f65dc8cdb037a344212fcb97198e06f466f41d39762335c68681bd8c3245da0dac3bf2115047e08f8a050b8a05842858163036a06f469983fd0bca01f46f888af206d06f611a88c922620b747788df0836b047c2e281610a16058c0da88dd206e228416e88c9037a01f4703830319d906f68238acb0ab60ff46a441b5823e17140b0844b036a06f403e88af19da280c70141bd8a16220456584d507fa35120dac11f095e1a3c43a81b4823f06f40b0830d09121854341825f07fa21742668cb305b205842448615037a0c3412f83fd10ba1334828868319660d7c08f8a0503a60b346e241d3891218540b081bd061a097c1fe885d099a1a0c65982c50a160f0c52d864b0d75047e89880392252074c119811e84bf1bdc3418615140a142c5d284b31a6a3f84006825f19ca01f4778888105ba133437082150eae08bc29044b39ee21a9483c8ce489130c340de8a0502c20e4c2448393140a34c46f783fd0599122626a8a03110201f4672430d92160582166c07d0bc906f61df81610a160f6c0de8619054608ac8ca9131059a13545018aff091233ba0dec3bf02c20f6c28581b51fc2112c1c981bd09661354501830c896734346e583fd00fa2b2a0dec50b10e606f41fe8acb00fa01e45aa41bd837a133c26988730a162ecc5d78ceb00fa06c4645904715961f042a98902872700e41c9444b877e058407c8c4a836b05842858163206e06d416e88c9059a13545018873061b2bfc66f42cd859a01f46758e0506070ff440d91c6859b411c565855b07fa351a0dec8730a162bfc0e283fd19d506d60b18ef10d4a06d44398e0482c306f40b082cd0606186400c801d002637cc78e823f0cae0bac0fc8825173d0c0e00c801f1cb63fa4225830d07f62aea166c161140a06f42e28e990a160b3472d861911da3c72166c161140a06f42e28e99077e142c07c88150f8a209c001817d145a0b342598d87057634741fe80291036217425c84cd0ff50b3627a817d1bb62d746c341bd837a2bf2112c14d02aa0c0a0b0c161037a006400f801d0026089416686150cca46d411f8ca3199919967298a1910fe219455a8e56859b06f400c801f003a004c16686190cca301466646658c3208fc5898d7f1b0a2a846c142cd9cb2394c5508e56844b05840de8019003e007400980f9077e089477e89bc844b0584009801d003e06f41df83db044a2b7443d886f10fe1f5443e8fff09aa0064362850b01f20b3430c8dc10362054c0a682df02aa0c0c34f81950a6a243a181c01300020b1415d8b8b026d0b367f082cd1cee) (q (ReplayFast.packedGroup 6 0x7740eb912517e2304463d807f191a19145ef89d50bea0764303848308de03ec63f811718ee152c217886b0006004c057908b19062f2207dc5f50bfa12bc2ab858301f5304621a854b08662f7c2be845118fd2f7e2fa81dd03ae0eac2fe83a3068202dc2a5858908660944233826d17be3064646832f1f0e2fc48928f7518ad04be1d583b5025d2f7e1d183ab068217d42fe80b70b1210cc6088c1514422f7a60ac25104da10cc23380b70a96475c5108bbf1cfa2eea608c01d07460eac1a085f50bfa02dc2c482510176304416682871829304600e826d08ce07740eb80751bda0cbc608912517d631d26f6cb6d23ae0a1c5f44d4984a645526a3c029144b07740ec8a2493cb00844f28cae98e307740eb80e9000a135a636c11518d9305e0c4818b0646152c60b4c6b80363bfa628c54b18ed26ce30181d90bfa076c4d9813a9497119c3da4a25815e279605484d693b7045c2be8c76938f0fdc1f349c383ba076441549b389fa04544cd49a58d121b8a4bfcc19167e2fc24b3c1dd03b601b487f806a913707740ed8027081201b2021c043006a2a1a3fdc33f0b0202da3c2c2c912b9049601484d6808f01ec321889a80871e14021868918d607740eb912507620ed402383fd164e315c8ca8245187e087c0924785801a2a1a092c3fd03ba075c8928689164e315c1d883ab076a0e8c092881f12ce1e1463f850b0ff5259e3448b2707fa0f047c2919514961ecc61f412583ba075c77a89a50406119c09247fb83ba076c4bf804b13b5011e0218689008e180c2fa87fb138e14647c2828d0eaa1524310866c8ff707740eb912502cb0ec41d182f2808f180c3038b27081d010e0ee81d7224a180c2fa851f0086209402382e705d631c2023ca250585010e0ee81d7224a31ac7cd80470ff60fd41f9846701d2002c1d881dd03ae07641da81db12aa26ec021804b009a27344ed82451f2620ac05d808502ca31dc5df47fb8a220bee1738c70808f3e6c0ee81d7224a0ec41d182fb008e07740ed899313ca012c1f940479f3607740eb912507620e8c17d85f503b20114864894f008e0fc423380e90ff602ec7c9851118a1253e2888c30808f07740eb81d903b6011c4a789b31386010c0b28f92808f07740eb81d9008e012c7c9895902ca259a659c3bf001e0f043d88cb298d7075c0ee9125173a0ec41d182f305ce0a3412880ed0646119c63584ff0a220dac5db4a8783ba075c5434cbf8a16205265dc28d076532ce2fa85fd077e0f042c24c5980fe316212dc25b18ad31460ee81d9002a005c5ee882b18a1200e40182068db71b6c1014caf83ba076401080ae957f03040628abe9957007c0f44ca793363fbc09c4c9988722ea25fbcbf718b9325e30c8fd4990700545d0494b8c06077430381db1296103a453c8a7103d31de0eb81d9031531b60ec81db09d6447a635c2c31f12207a62cc46f112e3c1421443df87be132262ac46f0f763c343228cba989b13ac1f34c379f560c8c8204c2d9e4a005c6174c1783b2076c16291af1eb5303e7f08666965b0ef47ee4b039742315c45c8c3e91b323643334ab9802a3e4a4c1c0f307460ec41d583b517a6311c63f81dd0c0e17f4652826b08ca112412c89829527180c2fe84fd03b2076c09c802f23d5199e2fa866684b7008c0ee81db00d601b410c83f704b527be30186071605278e2208f2093ab17d40eb81d90bfa003c1e085830315271e0eb81db13aa278c4e3814913dd27564ea8b2d028a2a4a4eac14702862ae24bdcbf9174a23ec5e640458a161444656404183ba076c020897b007e2752020c1dd03b60114020894e97ef11bc5f44bb183ae0764431c1130315136e0ee81d910c503ee0ee81d709b603ea5d7c46f07e1252e11a806a8f6317d40eb81d90bfa062c0c4833f0b05083e1d883b5041d1a9e1d883ab076a0e8c5e988fb17fd12fe1d583b50d4d02a621c86070bfa0f0c3d880a904a6252c5d784bf022a03e45d380f9239e318a5d7c4bf03ba075c89280f9175e04545ff4baf803e03e408a8f07174e0ff45a144bf81f212fa4a5c0f90016001c4a584bf822a311a054cc0f077e0f0c30385fd0f62075c0ec80a9097e02dc0c5802307620eac569cbb115930b6c4cd44bf8152094c21c80bb097e2b1600f81dd03b62ea43bc83f71e5640f403944bf8152303c25f8023091112fe1e186070bfa1ec45d78c3b181e10c40548ad30c0612fc5648c13158a14442858c510d16311a564c7b515b6311a25fc4bf24012b167cc8be303620ec40ee81d707462b2456282e70f912b4e5698491181d2b4e1e186070bfa1ec40548c0f08623e645f182530872180c2fa81d718921854626816f18aa15ec2c08c470a3213f4609850b09aa2b4a5d7c0a9181e0efc62540a98786181c2fe87b107560ed41358c0f175e0f0c30385fd0f6210e405480bb13d602ec1298b9b003e2fda4f5c01913d5303e1e18c058c0e17f422d4baf83ae07640c583c30c0e17f43d88253175e02a407a8be717362e5c5cc801f00fa2fde77f82c513352f9e21c8bb31f7d2ee65f48c1518c640946384bb388ce0e624dac68913692ec61d583a317020d025d7c3c30c0e17f43d88b9f87560ed41354b9182c6045c8b191cd11f62e9a5c5c02f05b2266a5b4c3bf1df9212e16c884a96c721348b04b578c0607642fe81db133604e416c84fc96ab) (ReplayFast.packedGroup 6 0x3ec5e4804d1902023c63f84390c0617d40b78c8d22b618bc3aa851e81f717f4303906d0099021628581dd03b210c48238a55010a26a2047c5fd0c0e0134836808f01673014026408f9792023c05b8323095e180c2fa81d703b6146428589f915ae050c7a6408f877e12bc047801301662fc48228b5d1742005c5ab8c3e816702cc009804d077e12bc2fa81dd03b220ac61f8017174222548f5868512cd02ce00983bf095e180c2fa83b103ba075c0ec85fd0746076c005882b187e005c5d08139211613f462b851907b6142c1798c8905ce1e443e49066811f07740ec882b009a10c41df81dd03ae023c5f8904513122d740748c7104da00e412991d0811f320405d8f93011e30642c08c8d012b1904305408f8176000c4428c3f03b2076c59f8323049e094c77f82c516f604ea026c04d012a023c219843521ee119c2a58a6718fd025604780fb009a023c04a804317e217d40ee81d70c0e30640d880b312da04bc05b824714ee120c55f412f809a3064047804317e207740d881d7016625b45108bc903b2283404684f510d631ec03d854b08de10a2059c04d18f628845e484411901027e64587d7016502560268a2117920254026808f008642fc5f881b11831013604783b103ae0e8c0268013003e007400c809f01822f345e08b9322562f1417982e700862f545dd843d152a06c45df80fb822603ea060c1dd03b202ba04fc08f21ee013400e801f14422f04026801d00260ec41d583b5074628840608b56809b023c0268b53086a10cc021854b017615ec233809f17fe047c5f0409f87620eac1da83a3013e2aac61140e58a16179a04fcb3f130a01d2026c09f009a04bc5df8a25195e0392097c04d011e0ec40eb81d907560ed41d180fb2192136c06040fb83ae076407d404d811e075c0ec804d022603ee86487b0809b027c047804317c2307421f80fb01060514129804d11f604bc5cc86a7158a304a0a2c08f00862f8421f8095028e05142c640fb817601ec07d8c1c812b02543c3414783b2076c4dc81dd03b627740488952816706c40bc8b55028d027e04780b300f2212c4ab843f013e3dcc26691e6813f02cc03c808f0086212c4ab843f009a2ab4412802f13660b14331404d8ef21e940ec81db04a6027c7b984cd02760b145d48eff07ee256447d804b009a2f8c0f689d892b3479c0ed81d90276077401781ed027201cc08a80f9174d255e04780b31096010c0418bf9036202543c3899b17f207740ed897b1686008c1fb89b301331dd4039409583ba075c0ec8095141a02444b6409583ba075c0ec8099012a255a425c04310962fe40d88959161e1e1c64a825918852566021808304a604bc5cf899b0d4d212e021808307560ed421f895904a604bc13586a79716212c08a80f90d4e2e9a4acc43f0d0a2ab43fa817d109e21ac03c81d903b62c3c7b98ba9099a04ec162895918922ad462381150d2525661fb807903ba075c0ed8eff03d2096410c8c0300e606c45d589c9009625b2059c0b302c6023c0ee81d9008625644158bcd17762ccc3818b3f10d6213c2ac8bd107821a3430980651385256604780430166058c1d883ab076a0e8c6a38bcd17762f0c5998b3f1f26152c2ac882517a23c940348bd88167023c0ee81d9064602dc05d87791e56010c403898d17762fa4059882b04a632bc4ac498d816e02ec3bc8f2b0006213c43585f50bfa058c2c2868d03ba07644ef89d509b602cc1298caf13ca1a4c4c649e59756312449e8c6893bf07740ec882b13ab2f34128826d154d270e3498bd49337112464a498f8aae3c5a4c1c5f50bfa406a4b1c02316d11e7e162879e92b32f8c49e8b9692331434823478783ba075c0ec8a6d1402024c4b1420f87fa3f120a3c1b123fa1e0204bc4670bcd023e0eb81d917be478c0478bdf012e03ec05d8147041e276c3c38c5d16da004c00e8a2517991e1e65980bb18962e9452f882505860b0416e82c51336001483b420f828e2f7c047809701f602ec2a5820f14422a4c5c58787003a007c5e0478783b2076c0018f93110a209425b8a290581083e5ef81470f62023c04b80fb02c6288465980bb03ba075c8e6801d16da318c8928bff1f26209416082c51336312c0178983174d051e0898bde81f7075c0ec84350316045c07c8c90812f023c5ef83b103ae07641d583b50746025c05d807b0316136c08b80c181f22f4a04bcbdf0822275404780fb012e004c00c8a251726044c63b8efd0a9631545dd409797be03ec208808f012e10f44c08bdf0f0e023c16e8bd5041e0b9c634409788221e1c0ee81d7012e44944c082dd041e2eec06081470b19083e0ee81d90166270c4f280af048e001410740c183b607744a981d71392030414389de81f7023c07d82dd003a260207dc1dd03ae2f7c047801d087e025c208878703b2076c4c08f93104a0b0416280fb028625b4506809114da091c10b8005202503ee0ee81d7224a07640ed89b91392254c04889dd048e277c1088217018227bc01b891913d9025e5b68c750c8a3c5c0eb81d90a96155c0c5811718c5023e5ef83b103ba07641d18c1118f603ec1798c5705ce320c3c3832316da004c0578bc9011e263c0468a32811f07740ec8097011e25623c3c5f503ae07642fe80b70f0e0622641c1d703b202ec03d818b09b62f2207dc28701f53056322914e81f7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7740eb81d913b6011419180b70312152c0038065030a027c1278253097e2e44147912b18c50116024804d0086276c036803f1f26209421c80910176011478f8cac808b010c4ed8045007e01b4484409180861fec4ed803f00da3e4c45d882503ae0764048812f013d02460248ca5196232a432087311e4a0b043308c47058a094c04888b081770ef430d818c816711bc824409f8a1601b401f9046809b0134036803f1f262094025843308ce00fc03685e70092010c0ec81db0a16027c16280312025027e036803f05822e34191911b18c5024e001885b07dd024630f8048810b187c3c1406d808602ec5d8404b8152010e2fa85fd008601b42c483a30756012a036c04918da02cc02481d903ba0a540368bdd1862010c66186030bea147c01f85fd0b0e32b44c18fbf0ab60212036c03f0a2201b42f384670092010c2fa8fbf18da246a036c04307560e8c05d804b868202da021c0b3007e01240ee81d900960a540928043129e01b404b8a8080db012c0598043129e01240ec81dd052a049401f89091841010e021806c811b009c5b4406d80da023401f851105d63bc2046c06d036201240ec81dd00960a5409280b30c0617d428f803f03ae2f7404f8c6d008a3bc44b8809301e602445608bb714de12fc89582fa80db01240ec81dd00960a5409280b3007e303428880030bce119c540881517fd012e01f8049011a00b40608439008604ac0258bf90cba300a025c12b016600fc27a886b0096327c65b846f0c864122025c03f025601f43be8fff09ea216c2fa8607090602cc301851f007e07740eb81db069e14440d98f8105da25542c689f707ee2fdc0258ba5006e01b2095c0b3186230746128be10a22190c294408d809231b4092808d099a02cc022803f0efa322c77c8f53025612d444b804317fd04ae25a8c90811b02cc30185f50a3e00fc303808d016e04ac09d871f0086120c5998f93100219cc143826d136e2ee209dc13b0c2e01220a2c64304b904ee02483bd0c2504ae34684c2811b0234024412580862cca07dc3bd025502ce0248c6d00920ef44768666809b31b40244041800e0f7a01fc3a30762010417b804d002600fc02480c1077a31b40598113181e23641ee91e6808301043e380b3809a004c02483b103b20eac0ed8ca6811b17d42fe8c6d0b09010601f801309ae0234026804903b2077414a85f507620eac2fe81db18da02a42c280b7048e010409280b30016329a020c165009a0ec41da803d048a03ec02041258bea17f402481d903ba00fc14a8585016e0c8c0eb8bab174a2e9c5cc86430362156453e8973018a219a07dc2e7009a30ec00b8b9c8167226c024408d811a01246368bff03ba142c0ec803f052a2fe400980c11806190c21c80a9113a2f82054c04918da044c3d8408d807e01240ec81dd052a2a1c005808d18da1ec2046ca7500860eac1d18340809b07640ee882b007f004c02483b1075600fc026801b002a2e6c44d8b75001613ec564404d807e012430185f5076207740eb83ab076a0e8c0ed8bc1002e2e4c636889b16ea00dc2048bd30a3200d42668bc500e6142c5dd8219138206643cb882c807f012430b8013077a0ec40eb81d907560ed41d181db18da01345e9803f088a02346078113182e404a046c04907ce133430b860307622f7437f8f1106ea2f1201fc04918da013401f808d177e199c0d88043177502361d183b1009231b41d583b5009a2f4c1fb801303b2076c08980a902710136092804918da185c1de86030bea00545d3813b181e03ec28c804d0a1602cc046413b802a2e9c30185f507620e8c17b851b176e1434175808c824b01240ee81db081208fc03940fb8026076c0ec81130272133480982c5009231b41d883a305ba0bcc8958ba7057e20947ac8c51096d02360ee81d9146a02344c940b383ba075c0ec81db029226ec04689548153133455d404d8c0617d42858519009900fe1d183b107560ed45e986030bea146428583b103ba075c1d181db12e2273401f8b9322560bcc5e282e71535023e2668198809b07740eb81d912e2023450940498166013402480a90c0617d430385fd011e1192061c0250185023e0148a4c8093013460280fb0092004c09281dd03b220ac61f801717420efc1d883a303b604ec62b82f305ce023c244903b00da01ac12d81150cce18cc27f89a50089023e303808f0a9617d405b80fb0092004c09281dd03b220ac1df86030762075c1d5800b17062b4a09dc0fb009207740ec8125105630fc00b8ba10026076c01b894b00d90496891804c81f7049407d8c18825f152c4314125811e152c0eb81d9075617f403e817302da2fc40cd8a1d00861d1c64687051435012602686070bfa116c02484672142023a07dc08f0a962ec2024c5fd0c0e013423280fb18f6023c2a581d703b21de43be8f2b1dea0494024886318310496092847f18e10496047854b016e07740eb81d91056449412380e7006a2c0a024c77d1ffe1e047e087791e5607740ec81db17e201d40d8826d01a20494129882b187e079c10c8049174201cc1fb8fc48093086449e804918ae25e40a540fb809a181c2fe841108b5023e0268c05011e475c5f8408f8166023c63f89db183202e407d897f064602dc2bd832f191903ee0268c05011e31fc0ed81d90026045409c84ed01f62f2426b8253190a) (q (ReplayFast.packedGroup 6 0x65434f8d0d05a60b5c15283da82f7035418782dd003e052400c82c50f06004c3c882931a120f04008803902f621561ad82da82f7052400f80190f06004c3c880d5058a0a4c68483c1002200e466f800109da244403484ff132616542a58cf1027206c40c9817b02a50a4e00c801f0f061e44009811f0a1633c415f81a1103e14847ff8a4281ab006400f81490f06004c1498cf101aa00441df83c11a0e34242ac8149003e006442a839319bd21560a4801f0032215206ac149003e00641498cf10f061e44000803919be047c0d88d091436343c34580d509fe131c26584e10a962884688832f15220b743738855076223346834a21803e052400c8783052633c408f8d0901aa13fc01c8cdf1436343c34584cb0a96076442a8d06943b19fc17f48558f76342a06ac1490032007c1498cf1023e342401c8cdf03621e0c009800102fe34440ec8d0708de225c42a88571f821f543e080d5029a09b40aa81370326437c0bc417f8032007c08f8d091436343c34581b10f0600041978a1d02fe152c2ae84cb09920f7c6834a1d803e00643ea88a90c82342a50dc019003e047c68481b10f061444175834f222e3ffc237881f1a0e3c7c0ec832f1a210a4e00f814900321e0c00987910342426c09b815505263c4c01c86010bba337c189899b1a1e1444175814f0f82215c7c0889708ce1ed4683499b8d16266c25d86e28527007c0a487912136004c00c8783034204dc2a08155099a342414980390c020d1c2858199075e0c4c43e86591ffe05340d78ff103110a4e00f814900321e440098783034212246838293003e052400c80130f06122468380010b16342a149c46f19be0a4c4ba86008f070f0c08a8782854b00341524291852208424cdc68b099614544cd4a178b961622509c37b070a0622506c84307120622501c2eb093d05268aa861902921dc40b94a0185da18223a1c46f00fe1d0c1f449f98bfe400a4fbc07f1f3621a47c980130b3527be03b80f3153a1df21d5c353075512662e68499015127b6130918b013d150e2a186fe855b0ab41d783a1028d170e3e08f190b85279630c825b0c2504ee1bd81fb03f20c4409d49df8c3e08a2025c3bd0812009c5ba804b2115271e26689c6875b3e041d68f1e93bb1a2c26484c70ac6144c05449db801600141d1c4eb1f5e183421a83a3202924fe03e893e87af176c3da43a387ae0e8c26249d988924582331c30f0cc609424eac6450aba3c224e6c02f0d7607e40fd82b1013d27264fd8071025a0f9a093c02f024d27168ba89c3898609324ddc03107ca405424c84be937304f418785c093670b2423949a987fa33ea4d3c94920e245822e0c5c10279269622482590339266e01c81a1132612ec4cbc18b2276063a4c9c0290342426c4d38956931b3e0c35049898c823b6a098cfd30afe0cfc098818e92e7093c1268339066625ca1d4c3a9075e0b6a4bec44904b225f24c2cf9b109a1fbe3f783f0930716048bd494f800a253a4aac60d0afa2554265497f820a02ba4bdc46f20f925ce13d809e92e3159c5f6496d89d63f4a4b3c4ed1fa525667eb813892af165409c49558c1a15f41ef84c892a714f409c494f8342036a4a5c46f1bc10d362e6800b000a0d341f183e90936183424184c70ac60302488c6872109243e2339086871b11040b741c7871a071a484c3532061091618e824491cb0e2c3b244e389c621143068bec91b314e405448c586f604ea458c359013d1cf61e083bf0b9e160a24ac4950e7922861aa889b8676027a44ac68709da20ea444c52b078a401a202c40510510c1e18386f4910301fc78645dd864245f20e3c5dd038d218e02e8fcc8093129402445478a8e0c8437f473d8a660c1484140f781ee1cf2425c68b0a2a132a421c35306fa027a416c5571e11202626f80a88ff729fc1d9858123051fae00287d7886602dc21a47c788aa04923d8cb3d190d1516005800509be1514568860d20290ed627483b48f2f01e45714791803200746654787942e3c7a3c1cd0901f234123abcd1b0592340a3a1c43914711c1625f90148da3007c0f5905507a51a9e00f8c328d2b0d540c7422384460b6a333c115006213ac01f4663849e0e0c02f465d80ca184a317c2e70c13081c7d0815284633b541648e6c845b08b4118809e8c0f1a2457446038d0e13a401f45fd874e0c5c52345f58aae3c322adc58b1ce9148609b8139058a133465c451b88de2b9a277c07f08de305201fc03f098d129e24d84a7152d136e004861289af23342b480a8807f00fc44044c3807e1d0a25fc03f169110c601f8aca87bf00fc46243bb807e22821dcc03f13890ed601f890e876300fc51f43ab807e265a1d1c03f11110bee01f8afa854b00fc57f425b807e1d5a0f6c03f1221077601f88e483b700fc61441d9807e210a0ebc03f0d29067e01f8808833700fc2774185807e14820b9c03f233505b601f91c082cb00fc8ee4149807e46620a3c03f226904ee01f9132825f00fc8bf412b807e45e2092c03f22dd017e01f805e822300fc5de410d807e0a92060c03f033d02de01f901c815300fc304409f807e0eea048d19109aa1b42036c019140501365bb909716e1012e08e87ea8093029c08840458a1214a2021c10d0772442201fc04903b2077401f8295009500fe02180a900da00fc7c988251002013421c80430092) (ReplayFast.packedGroup 6 0x2c9400f885b109e44742af407594a62f4c592801f00ea09ec5e6895517b109ee03a8955151201943078bc480eb2f54032896315d62f545e9827b109e216c5928a53003e2f743f783f700ea0fac0ffc2e71de101d600f87791e5607fc5a8807483ff1df43d48c8b0f8208640d8807501a207fc078814b02aa01ca5eecbd500ca183c6258b2a97b32a244f58439086a152c5554bd78fea200445c4bd384f6213c42d8a53164a01943078bd715d601f403c8b6517922d745e94bd780ca183c4aa8a8917aa2f166258bc497ab294c592827b109e216c5e9cbcd07fa42a487189fe978b2b6c595496392c62d92557c021091124f65578f6a8b733c0449e427b964a1fdc3c785b9165609ec45c8bcc84f709ec5b2806512c516e613d8b6500ca16e45e88bcd178a00a45e44bd180ca2dda5e6c6151a7d09ee13d8b2b179a2bac4aa8adb15112f365928a53003e13d213dcb2514a6007c13d84f515d509ee5928a53003e1fdc13d825303d60b141e18955000601dc5e4909b0fd223042a0861509f909ee05c8b2514a6007c032860f049a09ec001807700fa2bac5e48c4b10352f2630a8da6903700a440d4bc5964a294c00f8bc500052f0e3c787f717862c925e2c78f0fee2c9403b8b6517870e4c45c8b2a97830194306801f177f1e040018865109e1a4a5dec02d08b20f8a458c37d11612eee18b88429773018c18e810f0bfe3f2a5dbc0a718cd14e61b1920288fb0c6402f4477a10e11dc23e447f8a72146207ac0f5236611fc53a828d221a0126126804901d908b61168fde8f2718743c9494f929e40ea377c2511f7e0336191854b1479031e063860902a6445c3e080cb1915031e063885b07ea033406486ee818f1e3c00180c7040d2ec67078b3f1b8d2eae1748990809b119c026447d80ca3d9c43d9087118214fc23e80a8974f0fdc86a4b9985ce0bac72d429f88f602a2043c087053e3e9a29ecdb10102374a247c53d091d12ae03c8b9886cb0d9425547bd8f7a3c7a5d2c643201d2e8628682eb02a52e7e00d8d50973b190c6f14b9b85d229ca5ccc25918d52e5e005810114aa2e561bf80e6972704040d44b9188722e1a5c5c5570b3d2e0e019861f025a0b3c7e6901496fb0ebc1d3826b0ca5255e4ab813e96f7158c0544b778c1e312a193c43d18660f4426683f7064d2aa62248aa894e7005c5394b618d0218da5abc45f08c216ac5be4b5580622f5a5a4c2d3076d272601389c8941b0e84506451b89aa146a59cc5a70e9123b61de88ec8d7f045435f41318afe04c24eac08113a925ee03f897a962f01fc58b49a5803a26924f7c01513dd27b613289ec905b19144164b338c8a2e520cfc5df033d109e321842689af15d426b4b03859e2ce20f6c02f03d91fa608987e8946728cc24c435b8c1e0d6a1d1c57d074529060148a4095ff1a0c61549df804e277a3c8c01f0f211976007865c95f7007c1e94ae986f63e424fec27b13f921ee016887a846f009411b4229804a08a2573c615197912662d2849892ab045c4aa4ae3872644e2139c01f04e51ae603b8b6083db124c0f645d58dee1a0c30a86b906be32f2254c6e30baa1b82033c4a900ce3e5a510c6e70dc21f8451085d70a7602a2462c00b042741dc1439155042625d44628250931f1904220807b131d2b5e2e985d50ce52b4e051813892a714dc4a94acb87521802564c5110a163a82562c53f02792b062338f0c957f044419e4ab58e56173c3934a9d86fa017a13ac2eb04e92a6e0c18822918f377c07c8dea8b3336c408f8dd081ef166407b43278e72231c19348f185920964792801b11e12a562b980a894fb10245ba875b047e29f2549c4c304a10bbe17882ef013d255e4ab84c6950f008c847494d859225347924a818d16132a24dc84516b6126c25f4a7d825a01ca048c43d012129de19f860694db0b6479f4a55806a04040754973874e09a44b94a4d856a06ea521c0330c3e3002520c1a1015928fe12787290b6223f2301c3c114610f5630d860282630f04098833f076600440c880e1146902863d28f0301420f540c991e8946b0e248a04a338bde17dc8004283801a0a0a444c5790e591da659e81b286ef1da41bb900a891b12342cb8888945304342ba81b6944b00cc0ee4a218be217fc28c4a1b80f63c2234ec44f01510e8e08b803107450dce1b9869c9337185c33347e983421fa24c9c6870c36199a488c68d0ccd010630d84e90d0e0f8402090148ff30ff400c911d07de10bc27f854b07a6133426247ab8bae44ea3c1d0150c1a20ea32bc94f086517d632285f486b7019400842d78c8a11bc2fa42a58456049a149c6150ff1065626a84ac82ff14243d583f515ce1a5c7ce417b822a03e468b40d58292007c00c8783002606541e080110072337c3c880d5034205fa06ac013003e05243c880d500321e0c0ca83c1002200e41ad8cdf058a0a4c16d831b062e05ec687851114360bac67882bf093e207c1fb8ef9112e18ec4aa8d0682f7006400f81490f06004c06a8791032a0f04008803906b60a4c16d831902720c6c66f817b133605fe6788019003e1e0c000817f1a2207646838b171a150a4e2768957122106560bd801f0292006406a82c50f061e446848293023e142c1758cf11a1e068432b882511a60b04191880d0312152c0d78a2f09720fec1e4887d1ffe0534520906311d6))) (q (ReplayFast.packedGroup 6 0x38cc0a7847316ca38dc34584c7099a266c713849f1c1911ce23984bd1c4e012c7068e3918d638dc67b804f802e0b24175851116fe280c4ae881f009e1f6a25ec883097a11cc71983c1189512f671c8e0d19ee0ff46358e370592280a24fc2c918b911ce71c8e0d1c66386c1748c6b1c6e11cc5398e2688e7383471c8e1b003e0ba46358a851c6d0dd61fe8afa829f38cc1ba8a310d1627940a74375829e12f471384c11c7211cc518822b13f60b14594837507ee127a25ec14f14620a8c26083c3029e28c427f8cf701aa0ff483a84cd110600bc63a8619097913060a78a311c66130471383b5144913060a7861d146208a41e1814f0c3a38e42398a3109fe33dc4a488570f361b3437484bd845618dc3238374829f383451884731c660f040a783a51c6e0b2426090a716ee2ff20a7ce0d029e38cc67b8a6118d613042ca8e27133612f401889b88b2b31ac71b82c90b29053e518847309fe232467b801718d638dc1648a5d12ba0afc10c881f042a3be47ff803902a6053c6da80c9009e0fba2cac4ff0ca111ce2398a311c660bac71c868b13c911ce2398e271c66185c1758c6688e7383416e8a31119233dc1fe8c6b1c6e0b241758e390b2a322471a897d1ac611cc0328e330d16132428a8a311192267432a85890bba15222cace330a2a383471b82c919ee0ff42ca8c891c6a25f46b185510b8211ce26684728b83383471b82c912fa358c0148e33022a1a2c26485c10b120c6c2a44c898c0638ca5a5c5a90b1119461fe894910a23be47958f031f463dac85486511c6928c65188b4b1c4d32163458b269697185c27f8e331c6a3e1471d864116960fdc5aa4a73859229cc67b8c7b89d62dd2518ce1b18f6186471983c1146238cc1738c6b0c3213fc7c28e3b190a33dc3ad8b2918c6320a642c3fd18c62d2a640cef91901320e3058fa31f36320677a83f323be081263dce0d003e386c6358e3718f62a1239ac40b0e6931fe1e0877698f70b9c70d4c779dfa36d263ac547165204f2260c3c1098131c616c8ae698db2cf44a443a58c2a0e92635c6151c660e9634383a498d3318c71d4c678cce38e25fecc6317f91e4e1e0879298c7190471a4a79802e29e262ec4731c692c8659085470c75309e1de8fe089bf190c7974403880e100a1ddc3f703650c26346846508c213a426f83bb184d05a6184816898af3d0410248d98b9623625e9cbd31d0d31566de846f1c712a0616280a08bb31a2c26483df15010e1e2ec838698a301fc2378092809b14340058ef91ffe3bd402683f4989b3cac624c78f1171277634589dd0ade132214fc475053d030601880c0988f00b405a4c43865e0b02060cc3f09d603041f14c3f806213ac08a83e90c1a131a61dc00700ca0f922b1c7d707c9138e2b184e2986310cc21a847516f530ae30f81b49853187c5894783806213ac3c148098b562022612c5a50b561312528c027211d266625289988e8f137c5bd435f84161d1c1af8a50984713ac610c115098930761d0826a983300b42444c1780561222260c06509812f1e0db8bc696530c6c5944c1380521222201c4030151304600380652029303e1c58250981b480c1284c058432049a34ec4530d392fb6346856517d9300e89d82508b1f163c41e4c01904e3c7a5ffc8bf160a1ec25fcc3f718992fde30f89108db30a9c51046678d16199a2dcc0170b710e1e36c838697e313342e14b6f803e2dba424c84907a12fa630c81b496f715bc5bd4be3a0a60f42554c01d15512f865f0801b002a34125f0cd71002e333a5efcd17023e33ca538c21f19551ce65738a710e712f7621e866097b31ff458281988cc7142444b420d841a198a5e9ce910aae3a225e8c0650c1a457213ec27d0512017c421824e979b01f46a74bc9810201fc6a540eb813e0594075410780ca18347788201167d03ae01a810701d52eee2ae872294a719142af436d89aa0db2408c0650c1a3e6c426881107e528d613f8bba93cf19145b5492780fe3e4a408c4ff1ea22bea39dc02313cd1816237807f1f89106e7958f19124d0aee529860519aa204415d8d8317920b2453c42bb90222f2439d82bb14a60b2452e42bb94a61cec15d841a8e7707f420d832317920194306873b072609441278a5300fa094c0ef8d6711ea480c0d182dd05d60a9c51a86e71b5118163028bd11b05181652986171b1e007c20d832317920b9c30288f48837106c408ca53003e204220dc41b1023185c6c7441b97b2207479588251f26106c6cf88111b2e2f3403f80811aae359c5298bd31956087c5438cd4902325546b3807d0e76294c5e982e71df62e2220dc827104a2f2426a88110836365a5eccbc91e4a294a5eac02521152f4e52982c900e92f3603f873a978b06cc1769115069d2f0e27f889491cf190c353843d11cd2d961e083da95bf0ff456f4b5188de17ea595c50910292c9601884eb0e852bae0d88a898a16054a4f3c60f006a279a529c6191aed1cee6c183931aad01d6032860f164a294c00f80750e7609ec5b2807f15122f245758bcd0042422c5c78b2a95d72c94529801f04f62d9403a873b00fe11bc1074a8980ea1cec529843f00ea1cec13d8b6500fe2c94529801f08de16347b980030fde21ac5448963896210a23f7c07f00ca18342c68f571ee509ee032860f04f61ddc5e6427b9786294c1fe80750e76) (q (ReplayFast.packedGroup 6 0x61470c8e09003e071470e81451c3d0716704801f07821a3470f8643087a2a8c3058f0310d245840598cf30cba36c43498b5d1aa506160e28039052e061471585090c860ba48538fa31e5e16740f18ef91ea6074435b4185803e0a44284830103090a4600f8685082e14247d18f2f11ae3d4c148430189aa0bc6164892c854b151c03842978072382c07c85091c22190c21e8fa31e5e269c29488d71ea633c46d780231dfa1844148c2e9151a0c0212dc2e90f0908ae40887f4838b00e40e28e0b1c520f04715864305d2157c4138b81042f2c5471641c58072085410b8b81003e232c32181c51c89053e174814f09bd085e01c83c11c7a190c21e82e9154624dc2ce860b1e06117c10c821f10d242a467c80b307ee01bc6db41f1859207c210ace1103db190c46541c585d22a120c2ce450c86182c7a3832314ea249c6dd414f9e322c52042c21f05d2167202dc21f0b3900e602d8185010a071401c4085810a00e402d81ed13be00e4019861f1c720b7402d814f0456289464b89fb00162e0c286852110462bd20f6ce391c4e00e402d814f0546096c5c08cf701aa38dc26a85090dd9021601c805b010a06140e2c68913c902160c280851c4e00e4019861f029e38e4284805b13be2bd41158a2506f227ec175800b10462e0c29040858072016c0a782a304b62e0467b806d1c6d00e604283bd0c2e00e47f0818480733834042805b009633dc01c8e37009e38e201cc03918d2236c042418598d200e2042ce0d029e389c0428e3709aa061416e82c90a1632e20c2c14f00b6232425e40859c1a389c042801f030a0b740a7868300b6185426d81c519ee08d414841c58a1603e41fe81510ffa02262668088830b383471380850d06016c0a786f707b6232437186e1001a33dc27f8215042e2b841fe838b038a13340c240859c7202147068e2705ba016c0f6890b19ed07b60a78509003e00e460d8c1f07fa09e40e2885110ae133c2698f031ea61e6c1e884b90d9e1c2c2dd883d088638d2042ce27010a3832044c5c310ad02160428219003e053c07c805b119233dc28483fd04f2071442888ad099a1e747958f0300a2014c65583d10112055416286551ac5021602d814f010a38dc1b688c919ed021602d8039029e232410a8cf7001a0ff413c8b81145e215c71d870f1e6d00e602d82a5052e0c3430f81ed00b60a5c115814f00b60a9414b89df19ee00cc30f8085042a094c01c850b1b6a2bd421c88fb04ce358a0f6c2f103d90c3671c814f052e0a9401985090c3e2ffa152ce27029e0a9471b8f2f1ea62b72152c297054a016c30e822919ee0ff406a814f0c8e2172152c14f1c720a941868e36854b0a5c152805a852f0a5c797860b1ea63e6c0a781990ffa1b3626683f717091a7e284803117fd19462848bfe852f383471382971c6a194471b876d029d1946713869f00b6007c32882908d671d84370469f803e0864148c05b029e06ec37b86150c760fdc42e84cd0baa2b9c169868105de0a4404f4651846a33dc1fe855f20961fdc2668cab0c6f0b145734297852e3832186c4d511d10a5e71c82970f12016c6a48ff2852f016c10c829719ee00dc1864297829e182c7cd82798a12252202dc63718d2016c14b861f184e09e231bce1b00b6290c14b42818dd20a02283c16f0e6210e459886a0852f0a5c706805b1c36053c5ba84cd0a0e38dc2c9c2c90ac3142c1738cb88a0f0a5c02d82e58812111214bce1b1c1a33dc13c805b017618da13cc279029e38e470d805b08122dd426685091ede21f477a88d705da3d7436682190dd22cba13cc14f1c72386c02d82970066187c13c80330c3e3c444e38c86852f33dc7068e1b043e053c71c805b1eba1ffc78c8ef3059238dc030c44507ee291202dce1b05ca016c3288e2703be00f40a7875b058a0b6471b84d505ce429c15f8cb918c6207c412881d0a0e3bd47ac886f040a081c25b8ef70d3e0a5c2c9856100c2417444946519c4e383400f86511c6e0b9c0a784d515ba142c06389c110fa36d42338fff1dea00d484c81528ca3053c00f82e70ede0b1437b861515ce13342858c8110fa066202dc2e51c4e386c0a78e390ca2009402d8e3709aa1864788405b9c72053c70d8e2705ca1944284802505d203e4257861d1e22133416c8127027a016c79d82f90a3a24e2328ce0d1c4e007c71c8e1b05d2053c17280f9095e142401182f90a3a031c49c8c768b2b1ba464042e59c4e0b9471b814f097b01b467b42e58b2a12f47138cf71c361874341814f00321bdc32383fd15e213fc37182dd07a6211c4278ef5104e0afc16184db05c9191e2668c708b2b33dc70d8e0d0b2a18de71b85c1859229e22cace271c1a386c25e8cf7043e0064173895d058a2b9c26682050e820dd225ece2719ee053c71c85951c3633dc25e8e0d029e0ff46028a448b2b38dc2848ade8983112456144bd803211ce10f82e91df63cca1b6c3fd06d9053e71983c108e6053c24fc68b1e91053e24f8473029e0a8c70d414f9c72127c239814f1c66045444a86190eb608fc4058c63058a0b3c71d8a03067a26542b883f70b46138409680a90dfe1acc039449f9c7211cc0a78e33093e00cc28882eb022a13ac3c185c307ee215c0d9449f9c72389c24f8cf707fa11cc3758a02893f38e470d8cf71c4e0ff42398a0323920b1440244739106) (ReplayFast.packedGroup 6 0x2a8a221c8ed1c310b9671082e51c3d080e77a8ef90eaa081410182dd04da0dac2988672884f0c8c2e442f1822a0516345803109d642c426389570a2a2d2a047c145011e010401c88ed05e202ec1838426885f3c5421744279c9a0b241b6878c8843005c12e43019f262a3a178c1450072010404788ed1c2e38441788094842f155c5554145811e010401c88ed028a3214721864501760c020a2c6170cce383a047c08f028a00e410b8e31060f191430582f19eb2021210bc08f028a010401c8217060e0bc401c8645003e0972183c6f70d06007c58f84cd0baa2b9c16984c304a22424359834085e3007c72482e51c99085e25780391c2e28dc32282171c210b5e03f82d6842f1f3c454860b000221dc42682f0828b023c0208145007238c43228e290d160f04705855f104e184c1738216828b00e4047836d008205147078e3d003e0184180c7951c7d018645480610c1505160478041028a007c01c836d060210f43058aa3109a22cc8b08327022a00e437984cd1e5e3c643058869109a007c34583c1052e1a4c26384c90a2a16243d98421060d0c0601c836d1e5e3c645b28300884335a45ae8f9e860f154466441458d1600e41b6811503a9023e0208039011e0c1c0a28e2b0c863cbc78c84210f6638b2210c6890eaa1bdc30a8aff0dc213fc16e8c8285232db433e85b8828b010404783070072108400f8039028a0a42210c6f7003e1a2458f84cd15ce1754169875509861b8417f82510d020eaa1fcc07f00f602945e443cd8a9626d2186c24300d50c1e70580391c22190c21e88a90c16219443b884d016645846d78cf105e2000400e858b0842357a178c64305ca0c9c70942e58c8613548298c32845709b417f408f8072023c1158e291c1e38fc3c58e3c8457023c020803905ca3e14115864305e21e5471642f18072190c03283c10eaa2f04383803900f610f47cf8d69051a2d743398bb319f908ae03283c1007238ac03a801f059208ac67d8b8d00fe01ec6dc8b5d057508ae1fe822b14e10b963448e0b04b738443218f8500ca0756551860b1e0621a4186408f80821a2401c86f7011e38a4707801f1c7a0614129824d04da075477a820705ba25120eac643108e22d41934185887a190c00f8739099a239c139814f8e5e0b141e6408f80b60102030c877109a0c9a02dc61507823f82020c05b1c46061401c804119e62dd4266808f1c3a0184474408f80b606140208c7b19e5010602d81850072010470e8e230c2e1a7c030c6431c3d010602d8e09030a185c71180610082013c710404180723894322860b1f360eec020406185c2061202dc185011e018470a8e4f007219140a78e410aae016c67f8b75099a3d5202dce4f0c8a2fec02d414f9c9e00e432289931c960b240a78c7b19fd053e10f8017215d0216285900880c3023c0c2814f010a018401c836d0abe209c172825b03aa0b8c67e41d585da0752172c2e31c99018601c837700c20b946804061843e018212dc3f916e908564288c4d10b507c63fb8c48810b053c0478085030907560ea864500b5021601c8085042a390c71f864503e1085601c821504b6294c4138b5508122dfc67e425b98f6340210ac21f002e04540188b5509d60fdc0ea8a530f461fdc029895103d1075600b821f04b63932042c0391326390c322808505ca33e2020c4e9008207541f085cb1361053e04780391c2e0ddc707808f1c2e061470880951f360eec5aa408f842a061401c814f05c23904723864311b6392c26f8f5305e233fc0478b7485e3157c3fb821f002e0b240f4414f830a085401c842711b6053c5ba84cd060e142417843079c8a142432188be829f236c2218307029e33ea221ce4519fa190c04244278c2e00e41708e3d165a053c71f430785922e6a10ace15042a00e20e8c8d703a10b8630b8f84830b00e40c282e1060e38c41bb8e2e860f0b840c280391c3238a41e08e2f1c62382c1748a53104e085c309868716fe38b210bc615042d0b860c28039060e0b8470a8e4f1c8e0fae322860b10d23cbc7a98aa31e06155c21e842721520fac80442e1830a0c1c01c82e106ee3892170c443030a0b8418343f9899a12b2170c03906ee00e41b68509187230d47d187b11df2235c1fd83f907ea11b472486f309aa134c72686cb113e185437488eb19020b8437a4443830a0c1c01c838b9c2e0dde322850917150c1e0c28039060e393c70a8e47087a39041e086451546182c781886922c202cc67f8dbd1ef62d741bb8d6b0d0e09640b78e4a86ef0f0414b8b5d1ad50c1e1838e1d0782061471280390c8a387c21e860b109a21a48b080b319e636c43888776861b38441868343887a02ca196c8951c990c1e0c2803906da0cb4176855f104e3e8c46b8ef51ffe3be42818207040a14443d98f1f043a086c367906f039e429c1a18377201a0c1a1bcc511112d0db632286431c910ae615c8072865b00e47078e170c8a294c551860b0f1e3c0c4348e11087a02cc174820704da0db4343824d065a384a1b6ce0f0cba0c36708843d22c233c46d783c1061a3bf40098d5f00f61a4a186ce111b5e10f45ae916119e10c063d98e44852f10fc50d8f830aa90a465918e4483a33eb4640418585f200e40c28e231c5e385400f81d1028a391a0e8ce411c8e190c70a855f104e07143d98e4a838b18547c241858072)))) (q (q (ReplayFast.packedGroup 6 0x3422cdcafd05ce142c40a878f0a2b209c10281e3057d05160a284d381ea0efc50f877686130ba452e42fd84b23bfa0a2c14506120efc30b8fe109a6356c17489911f360bf46aa8a2b0aca087c0138cc689a70c241df86171fc201f4269859b002e16e46d1851519b116e617489910f860d3a2cdc00306f2216c17e8da289a701f418483bf0c2e3f842698013002e159466c814116ea113c26684bf138215d43784565975614c67cd8f590a41134e1df86171fc20de457b84d31b590c2603c801b077e185c7f0800310b614c417e837915ee134c77242fd8af61a3487b830905f914c600d8afc89a700c427d8aed088a10141fb8a290de23f120a2c4d3077e14c46a8801b00f20de46f383db1bca05146f1453189a614c42b282251b1916260328f848acb142c0d88a4e8a63006c2698531071615941df868907b619740ec8ebb028a3af22b2c2251d7d14c603e801b156114a62bd8f688a433dbc5828c868a2b05045ba8309889e16ac2bd83088a2713345ba44d3844a134a286ca811dfd134e3a88fbb003e2e3a24ec2ed069d110e22a8435119e15d420191f3119a12fa210c02d08aa1f5c43d43e5805a115484384350c2e02dc1f2438b80fa0de2075c0eb02ca28521bccf931755089608a81d882eb42345514145859212aa090c07b003610ba027c43916b5012e59e89fe808b007c0a24041809e048402283bd008200e4025861702ea0e4c143818d044a0e2c210807f08de17d468083791c9910866df8db91b76155c285900910fe30dc128438b872633e471f8db700fe0de64038c2c844b385c70782d71b5d05d602286170cce013e0908045008200e40258379009e05d411280391c9e390467f86450aae005c1c5404f88420de402286170082012c0908039164e1a1c1b6860b1f3621a4027828720ee25d47f582f6809f00142cd804f1b7510861bc80450c2e048401c8e171b5e19145924379808244c42f9823323120bda112c36d1f463be41bc8cdd084236da0bace171c2a36bc5a88e0e824308942218045008200e426988db009622bc24e82c90242190c027807f02ea352477f4175802e33ea027cdbd009e3372090c04b093a0b2430b8121000a14346de8cff00fe005c0ba8c2c8a1b140c3288db68243012c24e82c90c2e012c090850393ee182a090c12119b913be7cd88690b3512767258e3f1b7633f4284849c89a70b8402244bd85d6429a24ec0170b19110e02288ed0072011470a88db1c26010430b88af1f0a36bc70782eb08de05fa1fcc68909d620ec85885150a261594088840317790a161758f1a85072e8c3054121802e12f2042c0170d6d018616490a6808b010401c8061008a0a14718850b072613bc6d94045808a018402080390242007c1428393050e021403f897704a236e41a0843d09ba0a0c1ed8f9e810b322c7a9845d010a39221acc557085d0a16022822580821a241128755050e0d444fe82ff093a120c2e985cd06d61c94303835905dd04860228041007208941fc40458082018402281211c5e00e471586430c163e6c3318442824300e40908041050a393c2ab8645003e0e4c1c5c0391b7a315403f842e850b007c28483770b1a0e4c6df4121803e010401c81211c8e22bc6de807f08b9048600f850904ba190c1c9858d1b71011603080410072382c70a838b0a123844321843d008a269c6d78cf102420a1419d822d866a08b20eac25311f50186020806103aa38a470784d30072390c1128db700fe279a269c01f007222bc6db807f1c7a190c21e8f150165075601c84d303aa38c402080611c1622dc71586450d160f043098287072618548a98db31c5a33d403f846f16e60b243988017085e234c4c643f99c222c5c6d741d589a6018408a804100720db434583c103aa2dac1c986130c2a0fe20eac68b03a9136e2f38bdb085d134e03083c100823f844578755050e0d4417f8bd1099f19fc24144bd9e5e157c78c87f7124111a616e8f1a811f01fc5b54061811e010401c80611c5e38c43228fa31df2144444b8443872636ca030c08f00c2010401c836d0c163e6c4268869088610f485480b3050e0e4c8a98c9c88870a1c1c991531b7233ec1f5c46f13fd0b961fe8768828b005c67a408f808200e40478061008200e40a28e2f1c8e007c21e88af1f0a1fbc6de414580c2051401c82e51c5638b43218f2f1e322dfa172c0410072007c4578f8505ca190c6dc82870c0a454c4d442e585ca10f414391530c1621343f7916119b90b966dc825b924e182a0a2c04100720714047ce291c7a023c23783931b6d023e4578db700fe162a030c0410072382c70780611c2e1914305884d10d2384421e9161016633c42348dae80c3382c01c868d04b5010601c8041011e018417281451c4a155c05d8e211c3e0fac03f8db10a16402443f8c3714e90fae71285570c8a20b47aa8439099a21020a2c2e5011e01840208e1f1c3a1a2c1de80390e2200c485881451dfa152c3dd8db085cb023c01c806105ca382470c8e2507d6387a20dc5df013d0b960478e091c32007c01c80611c4a19140208e1d0d16387c21e8b651c421cc4164819d134a094c6b082e5099a1c44014883b099214542c490f30f710b9635390d90d41018604780411c12110c01c801f08360b9400f80391c3e190c030441b803e387470f8643038a388416484df0836) (q (ReplayFast.packedGroup 6 0x2e040b441cf9f2620943468bbf038a1ecc6fe419785ce07145428dee82d31ecc6f2414b814a3e1202dc0cf0d1a033402d814b0026007c00b8bed02d2065c27590b1098e152c27f88970616316442b885b0c8610e478c878f07c621e446c84a71a81065e067805b0296007c1e081fd09a22f820b4c68d133634820a5c05b019e01f4148807d0006216c066814b08de225c26d84ff0c86225457b8d3e829701f41e08b8115ee34c202dc0cf00b6052c00d801f007a01f4346899b08de154c0d882e7222e19ec27f850504da131c44a84cd09c22afc2428169040a20047cd87ad175e065c4d04169803e08640f18a1d1d920a0439a41578f1e209c43c414b80b6033c03e877d0f52322c3e084f510d600f4346846f0b1a181427f8525098e132c270854b022210a42428157087e0ffc42f87d103620b9c0a58fed02d203420abc60508de01f43be87a919161f040d882e7154e052c5c680d104de1252083c4ff03fd016e06780cd020e007c00d868d1336362c35681b105ce055c75b805b1d6a1ecc40f8fff02a61d4427f833b033d055e17383c1069e3ffc5c0881f162a3ad2083c07d19163c643e080cd019e00f41e0863f00b63f840d882e703fe3fb45f587b3039e052c0838505043a086c1388c9b064a055a31fc07d19163c641c587b317023b62236c51105da445a101c54b167d033e0668203003e005c067846d1bd618be6f08ce7077a102430b84451bea37dc32182c9214e0ba42c2cfe11bf111b60678203002e007c066846d19ca338c2c288ed19d91616284876b113111b60678203019a11b42c28559077a05045ba8617087213347f08b87096e190c3b58dfe8b0b142c173840916ea11142668ca11bdd11b600f80011bbe156423685019bca0b243c6848d973a377a236cbef17e6377c3488b9d1e123c347d18f55090e11b477c8597091a0fcc2809006857f174c81a40cf8406005c00d801f03fa033c15f8d2319a60ef426844cf85d216743218d36857f033c1018001019a133c1de8617028210247f08439088a0afc237855320fa3b822a9c46f0a9f06c431342bf9d9e3b4416482e9057e207c7ff834e899f006c00f8eb11b1a1ab40bf8ebf0d123ac44a587551d76190c2a78aff0a4e09b4336867315ae133a2a7cebd0dba1d42293c6f715fe1f7c370417f803e0ba43678eba819f112c066820302fe0ef400b801b03fa033c66884d18076409a067c203019a05fc06783bd164e2dd45c08689099a164c76c40cf840603340bf801302c607f436285090ed612d4266851d05f22f1406790e8875706c428582e70c5e054c1368fff04a2207c5da40cf87ee033a0bfc44b003e05fc75b83ab0a961d5400f801b1b161ab40b184d10ea20c8c8f044d195fe172c3f0858487571d54344801f0036362c2ef86ad002e348430389b50676067c1d5809e886313345a443ab82b2004c37d82430dc21cd416e83ab0d4604f41238ad7086105fe00f801b1b16177c35680171a4231e463e850905d21dac7b784b9099a152c2a9854f0a4e3ad4171817f09a2207c2358ef910b20fcc31f83fe8a4f2d2444d85268edf130c3b6ca15013d1dae442882710fa3bd47ae81e31de51d463aa86890c0e2ce439346cf8c861b3a101c0cd15fa3f3c10180030e7337ac5038df484071ce40668afd0406163427f8fcf0efa3bd43aa836b15fe0b74103826d05fe19cc33f84830bda17344da91590e9113be277860a8e73033457e820306873f3c3be8ef519163c6400183430d0a281c76f82e31dc10d0e4358b2710f23b8475f82938c860d0a101cfcf19161df478c8ef510f23b4457b8ecf0e720a4c101474184c6027a1f0cec50c2e0f8239cc3f71f8a22b423384ff152e18b41b3470b8ab2275a379caf71a71170e40087f50c8622e469b45b9899a2e42286c50d0ef10516040807d169903361128a5715b6051438586f31c1e371c0668433086a119c26b81b105ce16e488b85c31cf1033656d81450e161bcc70783bf1b8e2e04356877305ce16e44c88e790fb21a243aa89b5019a1c9a397c03501e91c3e8d887788e17051456d870b14ae371a385cadb028a14e470783bf0e16398430b8fe10b7239e2385cadb028a14e47078d750e0f01e41bcc01d171d051652b822506f2051456d87070de636da383cadb028a0de4379870707ca38a2383c3bf003e0b9c06385111c823f845428a6a86f314e41bc46f99fc2368a1bcc14515b608946b28db7003601dc1df8af706f238fc1ed8e408deb0ff400c8fc48de72d4c22b858114fe1ab419f918707651bb65a98983015642fa375c50b05ce20544c887c50f1e3e6c4f446cfa14e078c2ce46cb85ce142c3bd4539876642fc29c87fa8bd701dc001416782b62562067c5eb2029026e1918251049e09b412980cf02ce026a1dcc3bf1fc20dac2a4853b09ae10d422b83b88d670b744c8469f9b8600746a646939cc600746bb4647a1c63f122f9c07900fa35322eac60b1eb23e6c284876a8b3700546bc42bd87fa26120a2ca57044a166c0a282bd003e0efc1f28de105ce06c42dc8ebf1fc20f6c5778b15103e3ffc0a9890d09ae170e27f86f8857b0af417385c28b930f6c6fc45c3877e1a8c12988f5170237da2ddc3db01490af6041807d1f261df43c088250f523ffc3ea82e703623fb45f5814b043609b412886ef0646119c15e8fc5092a) (ReplayFast.packedGroup 6 0x5c44c886a31f361f0c2888f810366054c23383f7035e30ec60880e9094a16ac053846082e30ba4026800b13223e6c3e188830a223e040a98467035e03bc1368b7118a61ffc0b88f191f262dfc00f8eb4809b01940078fe101f2013476c8eb705920b9c53c850b066234ca026c065000e0ba402685311321013607c8eb505c6013440f427b822a3b420e2c2ab00b50476089804080b7013c65d805a81ef008c121888c819f105c12e40b9884610741cc4089804606845a2408780f610fc286405b809e0334044805b010e1a344cd804f00b6004c0668089010e0f0477e8017003e34840e28d270f663c6426f8d24810f005c00d801f010e0ef430b82771fc234b469d82e91a6e190c08e84ce810f363410a8d2280b7016c170804f00b609dc04480cd0082185c1de8fe1010e02047c98801104a21e41488d3a810f3b442398d2c80b70334020804f010e016c1e080b901023e4c63f8bd717020c3205cc28d14ea3e14126832312d22cea02dc087019a0104027805b01021a345df8af704f63e1202dc68d00b60f0463f80b900f2334401482e706121a8c25986be81733e4c57b8801104a34c443c83db1a65016e5eb805b109a033a043c089019a01040438eb10102117475d4087809e02240668041010e020405c8f930006200441288bb17ae213c37988791a7634dc2e1832681730334020804f0112021c06680410102013c0448f9300062004412886b15ee21e405c8edf1dca190c21e8755051a3cf421540b995ee000c427885b1f2622ec3fa8701051a09348ac82531dfe3fcc163821901720a6421e86a717ba2ea41fd80f685333b8410d821504d502e6321911d07fe3b8204bc68104d5021e05c8c93191e025c696821f07fa2f5c02d8f9b0f4221347c98aad13fe014c02883752152122c2df852f0b2e021c7d3829911dd025e1b48f9315ee20044128ecf10f23b4437b828d0eaa0d9c04b867286d301e410a8d94861b2bdc693424182fa157a044c0cd008202242ac8a27009d022612080cd009e0c3430b83bd0026005c77e8fe11a661dac17485091ede0224290430d803e005c00d8d8b042a3482184c6a304a623d4799821f1a6109de1de852c8483033457e8040843b2dd42dc8140843709045264215806a1ab4014810101d60564186405f84b21124286405b842a2522027c0cd00b6010408980cd00b60104138804f00be005c00d801f019a016c0208d51198e25b46aa8b75099a185c1de83b31fc209b44078d5a81fb13fc0cf404f80be033402d8041043a03f400d800104e2185c1de821b0262013c37c421b8262365207ec2710c2e0ef410d801b0e022f3c5e583b31fc209b407e8d9a843b017c066805b008209dc00f833f076642fc098826d1d6211bc0bf821d1d7d03f63b582e90a1203f47b784b910060a0623584710a56163a13bc05f0036007c066805b008209c46c5821b876611bc13686ca80bf0a0402f80cd00b6010410d8617077a09dc098858484ef09dc174855f0f1e238213bc2770c8604c46fa4277826237aa10dc0cd00b601041de861704ee086c12e86431fc237fa10dc6170e02086c16683088663144c65c43098a120ba47d1859511a10b3621284231efd09de85f8fe104a637c417488f51fba37ba10dc2e91f260c244008825058e3d741038f3104360da41988277102e20c2027c8d508de0ba430b82070ece19ec40083f7035e21a419f81910a96013c214405f872a0a04066805b0082017c19f83b3217e04c46f082cd091a0eaa166c281019a016c02083b304da0b346a8405f819a016c020805f04e20f821ffc3f711210f861d9813104da3554166c07b17d5017e066805b00822c7c26682cd0052068484d86c306320ecc85f8a0d00bd0b3602d80cd00822c7c26a84cd067e0ecc85f825307c20b14166807b1ab23034342861506c61b021f0cf6b1dfe1fdc03d8a071aad0eae4558342872b0a04066805b00821c040988deb217e094c1d9826d05ce142c30486cb11e6314c2e388f8871306842bf8f4321921eac4064281819a016c020827105010d0e014880d235a0d0c2a58389096e11f426686c28687426c637880c861706bc2e24281819a016c0208281076609b4098830b124e20044db432588de01fc58f80030c0a163443583c512c50c2e0a38d948503033402d804100ee0b341d9414785ce051a138c33f076620348d68579133d09be169909a843b1a243aa8527040b1a243aa8b470ea107fe27f851a839f142428d4197967a198a098c1311e85051e28580c6823b078c853405b80b6045402d80cd023a051c0cb801f002e18bc1738a1910fa221477a8514832f051c040811d0006281439c4147823a231c6f58afd002e33945ba84cd07290476032800f001601f40cb801f002e0474237844b03620b9c2a7867b04da073c5c08fe11a761024590825104860cec0a341cf80ca003c7f08ebe823b065c00b801f0016001c1d58eb11a5a10245ba8445023a0b9c76780710f66086479a419780ca003c0cb81cf1fc20d0a0e7c60507ee11bc03e800310d6216c032800f01f215643858663174a10a421c84191fc213341f0419780ca003c7f0863e82d30ff400b8003115a213c067c4ff1ea20dd202dc169003e016c067868d019a266c0e2850082d3016c06780cd02d1025e27f809682d31a341e0899b032e02047c98825039e))) (q (ReplayFast.packedGroup 6 0xa1c8aa825104a60c8c4af8e2d1c7e33f41fe8151099a4554129828704a20c8c285800b000a26fc47388d1058a3e6c3e1813d07de0554064814c92a3084c0058005129e01043f588e700ee25bc1f28d688fd7111427d861b0fd63d9c22988db16fa218c4ac494fa05a23424a5c08111cd244e04089131f9d25161298323127924de6f78a051bed24b667c83fd1c51248600b801b10ba112c668474d87821d32489c11f1bbd243669a83fd1d7110a623784f510d616dc2ac84cd08522784302490786ea3ad239fc46f0e7d240e6db80791aa923e60678dee91df1a3432e887a8c9700a432548eb88f6265a325c4170c96426a213c5570c8a01fc493842f11ee119c1438351084e094217ec07b05f916ce45f85b282e300a427d8445213605c420b48e79f262342470c9530a3d236634384ed06d11e760d08029076a1e7246ac92711a320943fa88cf850e455412882530646262c0f343df8d0e0f7c48148c98bba1132463c07d14b522de45b843487af062c1eb89968f6f0ebc56540db88aa108406d90890f09036e1df8455210e10843db894f077e115484384210f6e036c60c48bfa11215f45719155116f02ac0c542f7875e0bdc11745b38afa47d4844811708ca2b8c2d9818a916b190c6a1489f80ee227a456c02d07a922ae2d5845a913f03cc3874899887e10f46bb48978b5613f2210c06508411f4e3e98d06912701dc585422d850e08b4128488d803e2bda441c26d0ddd21fe2248ace90fb452c020487b82620764020405f8036017a42fc01b002e334242ac01f10a9217600d801719a5215e5af8a668e67142c30588bf1f361cca42ac0171a451a5e28488e9214e1a5c468464787fa191c4f54851810203a2399c4cd0e663042423c1c10b0520f62d280ae85cb34b475882e51da120ce080802100d519de2888677036520c601b8aae905b16a42c148178d8239423cec4eb0f3a3c8a408c4eb21391f2e3e58baa901f03645204807822a1e12242c07f0909201608b857d0bb11ffe30d868709211e5e27a8b2a8833135420c45f38be61e5c6af4399887a0e623fdcb2b0f8a2e823fcce731d02011c6bd47df920e28fa3edc2eb069d1f5e135825107420d023e9c0151ae51d0e59984cd0e851f4603d8015085d1f3e2fb85ef0b05034e03b80d28f9b1c8c33e816e81b710d406d85cd0356161a3e0c4331f7e15dc34e47bb90b621ac42787f88f730cbc51e472180320ff47d18ef907e63d5c80b44cb87fa1c821efc3df09951ece26a90168f5b119c21c83988f57142c47f45e78d1610bc10085e68b37166c68747a39482035c1d5479d882e0c6442a40d3802a03cc069877c8f2b00d43674791877e11544a790868f1b39cc3208e6c8f17190472b4521910a14823c4c3fd003226123a7c60b1eb2142c3a7869a8f0b13ac018863f13b60ffc1a6856f210e10cc4ac85450d391dee5bd84e113b91dae22a80c1210d1d9e1fe80190e411ce604f826304991cd64aa84908e43261430546f995ee3a7a379c64512010c2e03d89ef061610ba124c33304911b3e08980fa8d9701fc03d8d548d931f4c65a8a5c8b87170c75c46c59da6190476646c386463fe2259c08105d612ca116c33b050e08b2360c01f003a35ba353ccc11fcd1a7e2c58e568cf700ac7b6463f822a03ea317cd1f13aa33ca304c833132d17f6015826715f1171e03b86b68b8b36743208d968b87190475945b9899a26522cac0771b39163e734801d1af516163208e948aff0b744c0456780fa0cbc297455380fa0cbc5b6453d945a157a298c57d00d114be6178f1e8a5b2c746c5801b1cbd14ae6e9804d1b890cf688c89af0679149e728801b1af9149673480171a55131e2638d13002a35f2260cb19098114566e0801f1ba1144e34f801f173d14062808cdf003e338a280c0170032370a271c4e3002e006c66344e399be00546a644db9a3e00546c444d199e600546b044c78032131a267ce8f003a361a263c01d01aa3332262d0051ccd13066278e50896706c4197855d1521129e3908250892b099c523448d8c8619147634129859e04a222ec45d1b91122e32186451d01121603d8d4c88fb190c03a861288e7190c3228eec88e31cc45ee446d9d061cc473f44238822108a235ca5f0c151146098853c8857190c72b44258c86191475443738d920dca211c07f0a7910762518b5684e3044c1384419803a13021c8c3bf07210c7618e85fc882f044c361435f8b620d7a06dc00501b50ffe22984e287f701ec5e443e18f222f821d5c11323590ade15b8bb8872b0d84489404d83be0132050c01d01410da608a895686632bcc217432785d62962186c7cf1bad0c2605481170ace13142d7899685c717c44e742c7822e17b40d38567132d0a6668480151ae90a463218e7484f72c5c73a41ed9cf207b473a41c5836211b20bfc3c1022a1dda0b8c2d310c504c60898130823b01ec35b40e98ab23d545a08f0880b71f345a085b6809f0cfc020404d809e016c02680e9023a05c4032800f1fc204541468a75164e0c8c38f867308ce0b9c56a8f9b0586209c5038f811dc105c6032800f1fc2007c08a817f1d7d03a6026804f019a03a40408b8e82a7020435b411d809a016c02780cd023a01940078559051a29d4309871f08a219ca074ccbb0081013602d8065001e013c06681c51fc2013413d800b05d2) (q (ReplayFast.packedGroup 6 0x36c3a7885c853b25dc13791550a2e455c135426f850e25dc2ef825106720662111c4cd04d609bc04f420b8cc217a4854420190b614820f3c4050d390666177829d013d0326320874e817f0324022914b0aa202fc35780bf021e0af40b4cde90c82378a087ccef0c8233a2064c0450446236c576803109f6044c143915511ce0944129820b06462e2416288c9027902fe111810f019202fa065c46f00fe0a0c1008f0c819311bc03f868707821a4423e8330817f088c08780450332079c343811705ca119c39a8169019602fc0648ae3050e145c1cb896482d31a1c35b86411a5e05a475942e591a23e6c5e183f48333079c4b38687078206641728467017e032439a890d0a2e2b8c30983970c4625aa172c1e712ce14c448683f11f3623420ccc1170e6a3ae40b48d34821f23541118045070e043c109800d0b6606644688f9300ee36541ed817105c906661438251064645541298213001a2b8c4df88d1058a3e6c7ac8f9307b601dc28e85350332366a2d9c213001a23447cd8f9307b61b141438ae30a3a14d429ccedd0c823b5a29ac5091f52032c0648a7a87df34d43208d2e821f01141df822304262314571828712ee4554002825104a60c8c19c88e70c2a0f6c17b8b8904d6027c16288cd116e1bf4119810f2342060c226863b106e02ba0ccc53503310e1e8a58044844714e41c38223008a0fbc4b785b28b9326d42d6854c8b6704c470286450aa33cbc78c8aa31e56233a29cc8d512de14e22a4c11707821e747a24539870e088c0228d31050e084c468915504a221345b98253064601dc5c48d99058a426c3ce84cd120d0e1e1c3822312de23e46fb43ef92de37ba1c3c96f008a0e1c11188d51d9e23444bb8f5903321334325438784460e1a1e6c07f08de0ea62ab8645085d0e1e1c388d51b31088e0228223076a0ea21dcc7ad21110ed608b85b28753088c02283a912de33ac6fb8de507fa03e414388d1049a084c128884d1f26094c002832306ea42a45c484cd08720b1409f818308690ea64b78223008a0ea41da83b91d7a23445718287118a0f321dcc22307520ee402243cd849a084c2ef88cd109a22dc1288005021e45840c18fbc877323447ac850b0972152c5718287118a22dc12643b5877e34e469389732076195c3258439099a142c45143a987520e1c6d043a987520ed476182bd857a23421dac3a9076a10e4219843508ce152c1dc83fd11a23e6c80f43b99b2201dc55543b5959e36445b188d08753335c1c3c07711cd0dbe29c8b5308ae29fc2c086ad07660cfc3a49180844701141118791050e09344bb826b22ae0ac44fe851704220e1c59342f180ee2bda111cb5308aa14e2106c77b0bb1079e1da821283cb0a1c8aa89770fad06061d4818082f300c4214414d919a1dea049c42118310116109800b0126005c02284e30a0233a40a68ce50c8605e467388ad19d6064e14386dd04a105e666e8a19110a0a1c0f2882704a224bc675414d88aa421c3c2843508ce20fc67340458126005c00f8213008a01040a6817907c234840d8846f0c4e34a414389770bbe29941288d2505de0c8c321821110ce18a42ae85490a4905e61098093008a01040a6800b000a06c44c984eb002e006c00081e7050e25dc12883231e4a20943ec81790326088c79141e78362264c66b8d311a7e1544143915508de190c12888fd0a9e0c8c6a28867079a0bc20a6c0450082024c00b801f04260534690844b1a4505360a681e5850e45544bb81e704a1053600b814d002e2484143915512ee177c128825306463c9440f881d1ffe3cac3ed81e50432084416e82ef15d634ea0bbc50b08de27c20a6cd391a62142c23789f11a7d01160498017003e084c005814d0f0a0764022828712ee09441a0918b23120d44336821108ce18942a78a651a51053604980170036084c0a6804519f22414664414d802e007c000814d07c2348c0d8850b0ff60dbc69485250d5a177c17783b8829b005c00d8001001600140d8814d09f6186c05d8f6710ba1fec66c414d829a06c4143915504a2094c1918f25104a20743ec8f2b0dde05e40f2847508f6064c10c84bf027e0834108414d87ca335a049c213029a05dc0208093050e455412882530646257c1d28dba81273374006800b000a36dc28585c91b6601b404983ef1b751726143915512ee0944129832303ce257c6dd4177829a084c0bb87eb0b9225bc4c9894b1bdd1fae0bb814d0426002c3c285c9874a25bc6f28ceb11a20ff47cd8aad0366356470180a514c905de0a6821302ee0a1c8aa897704a2094c191895f126e079c48988e683cf002c002844509f6186c46d88450682208c1cf8863027105de0a68177050e455412882530646257c0f38213029a239c8aa8253050e0944191800d001600144688b891f363d6416281811bc2339c1fe81b30b9105de0a68213001600143f5817712de37da0bbc8e700f221ec5a7888512c205dc6a4895e90f70f946ac41e79bca047c6fb414d8426002c4a7814d10f60a1c8aa897704a2094c1a08323231646243368211043218941d28a6503ce1fcc78c895f05860bac725414d929e01044a88213029a0034005800511ce0fbe14382510646455412988d117123e6c7ac82c50d22060449681b314d6063472041818a16066425c84cd0a96060409f409387fa27ac8718092829b) (ReplayFast.packedGroup 6 0x5dc119868b0c260a4402081a322aa094419c8199053a455c4fe82b1045e27e45e886d3220a272c184429184960f04119868b0c26080c1438177069a177c4bb825103320bbc26c4233850e2b8c462829103464554128833905ee027c119821115d20c4c3f4826a8523080c022828702ee010427a886b04a20c8c12d846f0e7e0a42101c045050e2b8c462824b02ee05e41098251006e25dc19183b50682462c8c483510cda08441d284e508ce18c43128a6504060eb426242038522080c1d68d0f1c2a11b41fe81b115790a4670b854f1d09080e73482911cce20142ec82031c150a461d6856708ce1ed4705424b849608d4022846904960a44735807f00060a4a148c04508d2092c0bb847d0426003401b829107fa142c0368c5107b639ba23ec045050e11a41258177042600dc128829106460ff430284291ce111a6022824b04260a1c01b82510646088c68483fd085239e4234826f1aea2aa473a44699762383c2a585e1168510a628888a71e3d088e14382510646084c01b915512ee0efc08f850b045a088c1ed8469067206648ab89fd056208bc14e86d305ba119c31e82c307ee41ec40f42239c2a343c19c806d02a20bdc1118e82849701140bb81791cd2398412582d71cbd092e022817902ee39a41098287006e09446828323127e382c28583bf1cd20a1c4bb915504a20c8c19c822d1cce0f6c13781991cca35c44fe822f056603cc3a28e63220a1cc44d5422d98022caa0bbc04502ee08b4214823511de0e947c2868d0cba11f41ad854b167e0c8c1028287049511f627a807d078211f423787ef177e1eec44c82011a1511f603e877d1ffe1f6c7384429845a01140bb8f850d1a19740bc8e5f08fa0c521adc7550d1a172426442bd8c86398a116c22502ef01140bc81771cc208d40bb914b008a05e41168e6b1cc2010427a829390d60a4c73a4235921603520bbc04502f208b443e811f008a05e41168e5f10fa05dc731422d91ba10a4298822d002603545b78037046a145c1cd835b081a2c82116c22d057a383a116c07d045a0a1c684825113d60c8c2f18b3e8a630af446e822d023e11a6709806d19e110a67308429057a382a214c429045a0a1c1f0897704a2177c19d81b103321fec2624429850e1e5c4bb82511cce0cec3aa89fd033109ee13d8e6a850b11bc3a14179921605e20c0c55d180d05e60c0828502f20a1c4bb82510a920a1c1a0837b07020844336863116a90a16214804503020a1414c8179022e2b8c14381a322aa09441358323056211a41084429850a0104022818102f20a641a680130a021f4a1a6c045050e40b427a882510d60d3419782c305ba25dc8aa8aa504210d366bd8e7306623a0214cc48b0f190a160bc83bd050a00b422a88cd0842421c21a80110e8e0d32142c179030207961d181e483030b840bcc17903020a1414c80db008a39ac2378fd1050e09441cb8323008228dc6034299850a05e421480450a62122c3d582988a630a1c12883231ce624fc14c452588de0eb2214c28502f2109e0168455119a421c21a90f108f616a43c88586850b05e414283e5008a39ac237914b11da01042a78e7886b30bac34b428582f22414022914b050e23b402082510646096c23785591efe27cc29a425b9ce21ef43ed418182f2060414280db008a39ac7e8825a850b05e40c080db008a0a1c1288323050a0d64016807f0852109c020826f1d090d667398f7105330e5c02042919a220b5c68342858a1216347398e6d0c820a120c0c179008a06041f28e6b124e0a44305418182f22414022802d22960a1c476804104a201f481684290646209478f8e7082f301140bc8299030201142a88015008a344468586411e4e14920c0c179030201143e9846f11da166c7bf855910f9060600988db057a2314292897722aa20941358f59030105e6022853102f20d646ba807f008a1e0443285b286b311bc03f80450f02219420887f909160d620bcc53100fe01143c0886502f235d42d9c3311ce905e60bc85308a6b01144768e7e82f301fc208914b02f20102298c531008a14d403b85519af6149478c8d770c823cba298c0450a6235cc03b877d19163be47a980451cd623b4738850907e61b347b745318a6214d67c988250a4914c602282bd0be51496143897722aa09441358323055a25e416145218d1a032a28bc83100ca074a280c4ef09af183403280ca88fb190c065439b89ae10d47df847b03ad0e1e27f85b8857318ec2a382b8866311bc02342bd8bca0dba100c8c50735064e0018200817f11044bd40459216011405f819309c614042a48791070d064e05f8017003e004c0008045057a045c0c983e10712068429288d90f6e349c40d82c9117e09a46928d210c96190c398846f099a1a844a688d3064621a45b3880c8327011415e80bf06621524009811707aa005c00d896d19b619140c98cd6866315241d1885e857b0af405f801f002e011442a83311a42452c16b852486630f840d08113002e007c692833101921492198c58111d629fa15ec2bd017e0cc415e8411008a0e1e1c38397834223141098ae312ee05c40c5864b0b46256c2c1433188de005c00d800110ba3354321819719b223b42fa8cda857b02fc022828704a20c8c109914b002e0af442f83ef1e5205c469842bd802e006c06d82bd05cb33543208cda857b))))) (q (q (q (ReplayFast.packedGroup 6 0xbbe0a080c305c72edc53e42cd89f611140938aed05b20af6319835f08990ac603d89e2853b1904238429387861a9a10accbb0429024632180908523005444f4285806e1452140c6c10a4d09ee0668040849704a417d423d88ee1082119c035106508ae01484168297041c72a4129847a04a2083c393006d021e00e808681cb044c1a140c9820e03940648dc707822e0401b81071b820394066852b1b9203246e381311b5e020434681150456370c5df814b0a2508ae08380e501920b846e340e5820e373c08380371b821cdc6e440c9820e372408380e51b8603e401b8dc10192033429586430fba182c6d78f59067e42fc1d983430a26121435b40e5806e041c6e080c9019a14ac6e486430abe03940ab8dcc81cb23b4064c10701ca37146e780c91b91039608380e483ab17b417141bd8d5a0cfc3a841819cc60064685414d88720752083c107006e05340c08e55037a1a140668e6b08de01fc5938232837b39541158e61037a09ea117cb3d175d06f673d8691045e06f473c82e9153e39d2117c737161108ae1de861b045639ac7e889f7100220940c688791cf108ae30d81bd1cf20ba44c88f9b077611120c0c03705020534115822f11b60602117c14d04560a0401b88dd1ca507fe03f8645045d073e1999136829b041c01b824b029a073c72a80cd1cd601fc2378232839f05341258037050239641428e51039e0c940ff8816839f073c72d41ff8d5a177c3b7839f03fe067a142ce531ca20dbc08f8e08809f152c2ac804f0c0d05361258107006e0a1472a80cd1cd6185c73a864302990a1601b828104960a1401b8e5311da396c2158196850b0dbc70488ed1cb62cac3e287da85030a0423782e706523d8a140c24b019a3104622870105ce26442858f9b0f863d647b187fd15d612d414084b884df0064323424b849608ae115803704de395c0648e5c84df092c375822a84b717bc23d87c08497041c73d80371caa1cdc73a42338ab63982115c22b006e08cc72982990c16157c3e1878f0d360b9c36a8a88846b0b9c4c88f9b1eb22f62119c22b08de0a6434d422f850a004c1e6422b806e041c72a8fd10e31080e018844f08a6066625f84050151053603f846f1cea28e42778441005a35d2083c14d01b6041a0a6c107006e05346428e5305c239c414c88ca829b041c1e18199029a2444321831483330a640a6c0310a01041e0a68225029a041c72f82bd0455041e0a6868d033219741e08fe1006e08bc72988ef17020d6c2a5824b00fa0f047f0877d1dea041c101422f829a0f040cc8fe1045e1a3432e80370c8623bc72b8b8106b6152c11982350d2508ce1e08fe10b1a1fbc27f8233113108be0a683c103323f84346865d006e23bc03e822f1ca62e041ad854b0d6e092e29682358d5a1d4419186488467067c356833b0ea108be0a6822b8d1a1974290420386d60d9c16e86210456081a0ccc1990406066401b814d0d1a0f040988041045e394c73882e904662e0432e82350a5a0f243568bed0e920cf417c825b14c606c41918a9909761caa11ac38b1ca508ce7298131178a0102117c46f0c86153c73f4203857a397a0ccc037029a16243468fa31e5e032c77a8f191ca621e4738414d806e080c345819905321974402822f0bb201f41198e5d171e05342c7423384060664345865d053217642a58805045e00dc320832f0c92395a0ccc03703321c6472e419984060664345865d0bb2152c1e0861312aa00dc30587d90e321ee47044199840600dc0cc87191ca506663458198844713844ac42038446080c1198e850c8239fa119cbab0f860a643e5849d08ce1ed4117c6651c2108b61748511018d088e01b820317321b1a101c0371cba396c3c580371f4606047298fff1df21f6c7c08a4b1c110606237807f0301079632280ca8333197406541818d3e39420bbc5570cf103961838dce81b70e8c40340d584ba01161668919083e039201bc19902ee0114109803719be0ff4005818101b637141438251064610a46e6868b01aa373c322872081ab084c01b8181008a05dc06d8dc511de02040cc80d5008a06040bb80db1b8a1a3432e8bbf1b91060602281771b8e0664109803701aa06020ccc177008a080c6e781e50332004c6e180db1b8a2314143821307aa00dc6e5825109c60c8c2a48dc917760102101c04502ee370c17081e5808a05dc6e382130a16066401b84e30002370c06d8dc5050e25dc12881e51b9e0e5c60a834108ce0e041a841e5808a05dc06d8dc51b92190c6e388db11da372c1ac8dcc833305dc02282131b8600dc0cc80db1b8a07946e786450d6e0204242879d008107960bb80450332036c6e288ef010211720ccc04502ee371c0c0c04501b605dc6e28a0500820a1c8a582511b9e0c8c2ab8aab1ebe12141378dcc81b705dc0228213006e337c06d8dc307fa002c143897722aa094419184291b9a06046e381d9076a29941a0861507420294135418182ee011406d82231b85036e0bb80450302371c29480db03c90606022828704a20c8c0bb8dc9045a37340c080c91b9d060630b81d282f33f142338c99086505de0bc8045050e080c11782331cbe11bc1098177006e01044bb825107c20c8c19c83ad0bbe06647334177840601140bc82331cbe11bc0bb8e690c8a08bc1978180846708d4117c203050e2b8c462824b0782) (q (ReplayFast.packedGroup 6 0x291c18e816513da094409d91011f9511b635d812908b90b56167825b05aa059414a846d01ea094412689ed064611dc20fc2f7083d11de201847188ce1a6a236c2cf05aa11760b28315862a09321f0ca8b013d096e12d860f01f200bc0fe8fb684b7096c07c802f0cf607e435d845d148e0c744e683e10ec2100c4fc8fca88bb00bc35d812906510f8607c83e087c700bc1f1425b859e0b5412d81f31385096e22e80b1036a00bc16782d506520b6412d809f01f2130c3b084030cda27e433f84830bda11a627e81ad21d9118e1928039205a2a3a22ec1fd01f211660178fc2889b34f44c38ee2885721b430043c7822a13b4536422f88de1adc51c83c7045d10a66f58d95084f01dc5c74421803a0064669441f823e00e2050c01d01421de2200c26713a50df61238204846f1aec11b9173013d0a5609486190d76096c3b741ed803a1b2205bc1290c3200bc1be824b146a2a740fb40b18162013405b89110c3e032434690b109d6045401883bd1dfa0da41468a7511da093454d8c0a816f02c40268401019a107c05b81ed1cd502de20f80b701621004018804d019a0a3453a83b30646010414a86170ac90a5614a8e70883f23b4058440588b225fa200c0b70162187c35d812904b605943b643eda2e60ca21f1c6bb065102de058804d0192187c0da80b685631564158429184320a4205bc0b1009a0324094861f00621aec1f1840508020fb446184f7097e0134064861f04b6027c3ae833b230a02dc20143ed8162105c200861f07d91016058804d0192187c0948417077a46541f183e7041213c427b86ff080a118220bc3bd0d0a111487f8126880b128c31a4403898619ca1f6c6bb0252096c04f833b23e21dcc607872887c7187c35d8129024a114c095840304c227b42ba88a12309066627583e723de187c3338115077a0a841f18bc703310f8e275811500620ffc1d18959059a3f321b6c3ff0ed507261f181c9036e27420ccc783187e12840cc42cd874e25640d68319027d066661f91f1184502c605882cd0062185c3338b55080213ac42083ed022a0a341b68c251846066424c83d58b9e19ca1b6cad70a3d0b3605880db09d6210430b866716aa10045ba803107da07f408a803b0e9a06dc230810f8a3e3092058c0b1059a043a17bc36d052b15648f0410f8162043c30f86bb0252096c04f8165006229d459389c513da0dec339868f0cda12044dd847f07a9043e058861f0d7604a412d809f021e00c45f48b270652130c34787610cda19cc33f8483036e174c10486310c5a07e4372890904a1096e13082391f6907c6092844f0c3e1aec018811304b60ca434e84bf1605043e17b80b1816200c41de835b016207c405883bd00620d6c08742359126240a087c10f0162100c11a83e508f6096c7df85cf0ce609b414a88931bee37ec6fa8a111b6d0a565f5801b1b4236946cf8a111ac9043e0588031077a043c1ad81f188062bb4231861b09f63d9c222847b04b63efc5be85cf0ce619ac261862d16b1043e1de803101620d6c058810f03e211548438435012608f42e682e50bf2042c2c381a105290b962e68a0f006212fc81483e300ba04e20f8c0b1080a02c411a874f05ca006c0f886eb1aad0b961728641028e2bf46df42e5828e2bf46dc41f18c821bac6ae410f8162109c11a840516fa07f459384030d1e1d7c23d8fbf0d5619ac339854b0516105c26684b7110a3d540f8810f05ca006c2f54417806220a431687e6880b096c201c0310c2e080c2b143e1891207f401d436f8c76151c0394359891207f41a8c0f5007509f613e824c84631b2c35b41e986721fa40ac809e816308d405884fb088a02ec5ba83f703d208c47688d2d043e42da118c1e9016211141fb84fb01762dd41188d371a7a34ec3208768846308d410f86f306dd07a6058823503d202ec27d8b75088a0fdc11883511a6634bc32087b086a3087c4808641148a3b5a118cedd06a234d20f4c0b1088a0fdc11a8359088a0fdc27d8b7501760f84321847306a2350a058c23503d202c47698ecf15063b32058c1e9046a100c1188645028210e430b803113aa13bc79780411e32044c13b80b084633b9c16482e70462429a201c1e9046a00c420286450c2e100c7978aa30abe29d478c8f2b0f1e0c8c45c8f251a71101677385c11a79100e2778aa30abe313467342318c863b8a0f4c617046a00c420181e916ea1334202834d0c8208c42b044058b263b6a0f4c031080a105c3208ed51a5e08c40f444178c2e24047978d311a5e221c1648f290cfa141a202cedb0b8234d20f4c21f002e26b40f4826d0fe628241284403846a100c5ba84cd07c2191432185931dd5100e1f086450c86350c00b80ce87c300c430b834c87ab18b437243bb80f62dca1a8c21f148906660188198846b00c41de80c906b608d41a88e75060e39b21a8ce81046b0d4417b8234868701e46df4235846a0d0c769864314850ed611f8409006a272211ac61f006208d21cbc61f071700c41a6cfa3069a3cba1b7d0b71dd10d460648031077a0d441adc0f5143e3bf20b8c1710d9d0d662ab8a2e86a3032414c86c314e90d367a98ef917b10d0e3208a42867b00c4229844f08061c12147c801104a0a3a194c4c3138a0c56128826106130ce404f42fb802a263a17bc1290c3e1aec26181250256080c4f6847b0ce5) (ReplayFast.packedGroup 6 0x3a1a088c6430a4a3a9a02ec6ad0bbe1dbc7c2861302b20be428e8ac9111624e448a81431251016635685df0ede090c010805900ba184c31d800d0549017635685df0ede016402e8159048601940108ad300e5017635685df0ede090c02c806f0192013401b82530042056413880f700e60be402085b51116002c006810b026e184c162844d00fa06ac08884e10a6e0172088c4fd015204443ac854c835701f417c804d17da1f8402ecac91dfe007c511405980421034205827b0c1e01943118c3d00b201740d580af115604e20d5c365035602a43ac90c5156909ee12986ad0bbe1dbc12180211f0a184c007800d04f6056409c839500d509ee0078107081a0fdc01084cd09fa08540ac85ad0b4616bc064872b0e4a04dc02683230e960b143688ac90f0e3a3a0c0c1d1103d03f665f850b0362238a05cc04d006a032453a833b051a45644e986890eaa0bfc339868108ce09ac3b7819f0df613fc37083fb07e9011601a8045009a190c05c8e75078204c413d808101622e3c064818108e21a4a05cc045009a00d406486430822274c1468a7522b20ecc191833b008215647b08e7f0eaa0bfc339868108ce09ac07e8f7c808b190c3228035091a122c00f80b916462c7c19280451dd613347008eed0c6e12da05cc0b90c86191477180350916007c1d28af7051d02e632186451dc60f042088035017201fc040807b1a86380402082cd1b5512de4e9894514e912d603f8594893f02c46f4449d81623b0224bc04d003e005c24ac0b11a551236058848c890b01dc2698dd688fb29d436b89d288ef388470f816f1c4911ce23d85771f7d11c61468a75172e1dda1a5c6b70a120d2a236ce9d0c823a8a234c6411d21118e12891811f7d0ca612883291f7d06ce0d98dda88bb386470e89251c4111360528dd085970b2c21a42f19ba60bc46bf44378592264c74b442b802e14f2214ce9514223a5a166c11716b906b60d68445006212fc608813f059a0b6a210c4211b6201dc6b0442180f22f3220fcaad0892096445d8660812f025c337440789aa20ba1ebc1a10afa0f5a168c1a100522a1c46c42b9857218e2103c0d7020a2a540c5408994aa3c3c044909b08f222aa0fbc3571069079e7d1859d1df23bd410c820700de09b41fb8b108337113c0cd81e683eb1a1430e8613001231cc0fa8bad0edd07d613082ad03ed043e11d82d080af113c404810e805706d40328c17234a099c015825706ae07d402b882a87f73e6c35943b58e5e10da1b0cb5314fe160419f83b3065319a43ef429f8ade0c0a14ac6031b510a3e32286431dd508e630681b4846b186411c8b610d02150c31c4223876a0bba0f6c55f0d6e05f403d8038827720e42c140a7814e0dba087c3e9202a101c34e4103a0a6276201ac619036a00d40878234806b0d8401a811507820a5409d8267187a196c0a281030ca5051612d82d4821f00d435d836122e608dc0178329035e043a09dc61906c200d435d9173046e04541e0802f1dfa202c19481af021e051401a8295005e1abc173828f0c0607b43e1813b093a3e92087c6bb006a04548c58603098619cc618847b021e0a7a0d7c15b022a17dc111411b87561fa40d7811a87db2334106c11504190f8e3458bbe86c30d8401a811507820a5401787190022186407a8a7514ca0b9c56a832302763e6c07781570432237c33b43b987721ed21e3c5a9142d0e3e71886411c550d8601a81fd005e04547dc41ef89da2c3c0938069078e1a1c0f7836123410de61e0849e863b11bc44042a9899a0aa201ac0b1052a00d418e8ec10e6e3aea18ec0b1052a00d456d831c86b300bc1df835a863b07e438c423581620a5440581f9891a170a0d4cd930c82363a081d0f900aa06a201ac619036a040c01a8295005e07e418e860f00ca3bf411a871906f209f218ec103006a0a5440582890e0e09f215fc079171d09f66d286411b3d07e60818295005e0c7415f806504fa0a3453a915906820e7c0fc42bf863a0a5401a8421101603d415f8d9f1d9a01ec5c7431d820600d411a8421171d0afe32186411da50a2672186411c7908c639d86bb057d040e30c802f0206096c1f64103822600bc058823104ce328c14481a1079e040c13e8f3f026e150444b42318c3208c213ec1f3059e09f2118c46d063a00d42108295085211343228035046210a218ec02f02260d62144c267079e29040a3c999049904ee239853881df0b9c62b40358c3206d435d8289005e051c07c829503b6059409d8237006a2da4128832306fe03bc233841f0d3504ee07c828903b61aec01781f905b204ea0fcc42b148d04ee35d8289052a051c07c81db02ca09441a0837f005e04ec058868f03f2125c073800d0c2507e62fc85ff08d1076e01782cf063a07e2081c267005e068408186bb22e2076a144c61905110afe8b9845c851311b40a3cadb052a1c6435782e710ea051a12dc265203104ee07c802f0276096c77e80350c1e184411b91730512093412889ed06f60dfc37086e701de14ec15f425b8c32096a17bc02f074e056424a865a85ab130c18a425b8276096c3ad4145828a0fec01c425b827608dc14a825b051606d4162825106460e0416a8adb0d5e118c17b801d0b890b56238867284b704ec8b983e283230e3c0c881890ec620b209dc25b05aa186401780f90cf607e40fd86bb08da))) (q (ReplayFast.packedGroup 6 0x2c402c8169084e06a2049c06f0192041c02c801f003603bc3208093028602c46c9414381de190403780c9003e0164083801b0126127c24b801301f7233402c80b101f6119c2198fbf0a962b6c24e83ed022a15f45bd84e11d9638c40ad81390a220bb441191d3212503ee02c80fb15b6127207dc05901620fb43e58eca81273a446c48d1f08aa421c049823d119a03ea077c06f0192006c00f810701de34646c190d31d1503ee172843481df01bc064801b003e016407780b1035103be03780c9003e0164058816901de2b6c75d40ef81620fb408a8ec507ae14441768e2b069e06c40e287bf1402119c3ea888280df134c02c829900de006c041816b00b2134c0a189d304a60a348ac8a7506460b9c0778b8f11ea086403c8039067209ac15a80970cda12043b281bb13123b52037c4d302d6050c53a8323051a03ec0bf8ad501de3e6c10c817b1e1e2e9c037417b89a60a348ac89d31b2a0d1404b416b8286134c083805902cf161474d4143820e016432280fd8c86011475440fb80b203ec32288b481f70fbc02cc059020e0164075c0eb0145029e051822704ce467a051c493028501660518059014e0efc1b080fb049e09448d28a7504ca0a2c26182cf01fa059c0328f3b05ee00ea0b3c23703b605ec68940fd824a084c19440fb80b2028c1128a5706760d840538fc90c3208dc0e98cf319c229a468e40a38146016407d80fd086610d433484a681fb08941b080a7030212440e3875509a62b2428e81670eb22edc0b580fc83031c7c38e871708c505ae1b080a708a615a42d8845704f6118c14084211c460c8c29740fd838e03f42a58fbf23ea119c334825122b20c8c0b5827b075a388a0b5c45507b206b20b3c2f91c3a37548748ea081fb0be407e8db117f61f2453340fd80ca0efc07e8013002200ec13d806508aa0f740b3869c81fb12e4442904709ea108422a85988147028c07dc9d3019203f407d8059014e08941278323030205ac68b8e9d11e2110c6c041819d1205ae8268cbe81fb03ec02c822513a6029c1df80fd17023a3207ed0bf014e093413688db1c42376474f807d197e2ac43d7801b0fda243c6c240fb93a6016411280fb003e0f0c4e990bf014e0efc07e859915662e0471040fd814e0efc5c08e9e81f7007c85f8059014e08943488873030103de26980310c2e080a051c059014e0d8411284d301463a746eb8e1f023e03f474582eb0c2e074c75340a380b2134c07b80a3006203ec01d86170ac60cf4109830281470894053836109a60324129816b06460cd47e4824704c219b43068391056a188c312826b005212241cd862b0076056c2a58073014604e409b84cd058a3d6c49e8e8882d7089426980c906c20efc128828b0386098430687270e5a169c1b1816b11fa303426186b10736057432a4261814e0efc0e98fdd15920be428e827f08b903de11284d301920d84053800b00ca0aac0e98ac905f21474130845d01ee094414581c304ff09ec6ea8a631d4103de112851d014e2b241b084d3066a3f24123866d056a09ac3b7839b04f6345c20680f684f70be42cc811f14450986032800709a6080e2b182131f7e11ec10142138aea080a0c0c6f91c3a01f46ea40a7806a033202cc0a702520162050c025073e08dc167865b00ca094c05040a780b2029c8b28a9282e7387c3218038814f016419a80a704c2270a0a1c0a702e503ae1d38227042623148aa8287229600141088267061e03561898a46814f0cd444d405d859211f202cc0eb00b2017468a86431a31017602c804d008a341a02cc059164e009c30b8b750282102446d86890b56017453a8251049e09fc5db836f04861dbc3568461083a17fc37f863480bb0164593868911b610240a08617004e0cd419d871f00ba19b4340841d013e090c053824c80bb0cfc0208059164e1c6c19d83230d121a34075828d048e0324026811103861474564805c80b303ac02c86890eaa0354064804d0222050c102801f03020c8c19a833f0986010437d807d0afe1b820c0c7550d12181c39381810af2169c85f837d06c62e0437b8aff0986002400686e104860c4c0b642059d16190c74341818eaa1a2430387270b4e0604100c205049d06061d28ab715fd050e06a825105fe1a043aa8673143a0cd419d809f0df6120c56b836681ab274c1468a7522b20ecc17f833b0d022954135405981d601641d28615028629d419180d5009a01147388e6b05d23cc4284818081ab050c14683b3008203ac02c83a503560354743811f1d2503563218ea71d163a7400f80d4828703ac02c83a50192013408881430c863a2c74e801f0649050e0268615170200241d282ab1d323a1c749801f02861ab42ef876f04861bf431d83f7086216f20a1ce87003e3a546bf89f500ee096428640eb915e00da02cc05901d606ac1008e971afe3a540a182c9026212ac020420181d6016414086431d160a4c3218ea51d1606ac0a182c91f0a12dc3f7811081d7016402680c913a60a348ac83b304d60ebc075405980b2184434682010286013410a80c88287050c0d5ce570c86394a0a1c1430c863a9c7458ea51d3a142428d82c9096e375a0a1ce971d323a1c74a8e930a122492088cdd70c86374a02ec1b102222b64537864f1d29016602c89d3217e455412780c900820c8c026805d089a01f40888e97111a) (q (ReplayFast.packedGroup 6 0x10e41498e8b118647bc26685b71d39014e02286430012014401590bf0766094c133826d051a360c08888fb082a034a004c04500a200ac08381ab002e016402986431d3a017402090bf07660cfc129828d022201fc6458af71ea63a945058b8101ca236c0048d83010e081202ec107008a014c321802b0356005c028808100ba236c037caf71d490176029810700b201143218e9d008a0172029c107008a3a540d5805100a601041d9828d022209c401580171afe0bc443f8e9711b63a1a029c10700b20114749805100a63a5c46d805d823e081202cc05102620104346802b020e01140d5801700b2190c040877d1df201bc752805d02222c9c1f5820480df0f045c0805080b30144098804107820114083805317023a5a029c02b020e01140d5801700ba0b244638110808b0144022805305ce1a340268035005626447cd884d164e397c00c83fd12920e1c1e9405380a200d40268045019229d4191802b1cd602e473882e90a12055c798885b103e09e452481d080a30144077842502cd0146015803501620a640fc8017043e0ff403786af00b201045eb8f9b0f4221341f5805100a60dd40798155099a08ac2e2406f80560ff401a8299043e005c4e98bd704a63e6c3d08f331f62252202cc02b016207e401a8299043e005c03e83fd0dea1c3c06286da805703bc02c807501fa00ac077805900ea3a6c01a80c7008201bc06480b103f2007c3578d3505ce2e3c56a82df096a1f0c129826904c6024a063c0ef00b200ac03a8e9b006a01bc06480b103f2007c0c686ae80eb016401580ef0c8a190474a803500de0324357807503f2007c06385530081031e02c802b0c8a03bc3208e95006a01bc064807503f2007c35780c7084e365a063c0590056191407786411d2a00d403780c900ea07e400f8d2f0bbe073c1738ad505be1f0c12980939e96046a03ac02b0c8a03bc32080b11d29010e16981e88057010c015825f020d00ae02c80750086031c01083bf06b6204c091846d005606d430180c9012603c412980fb00ae01f43be8af71dfe3ffc162814881e303c40218075018e00841df805906b6048c23680fb0ca503c6021802b036a024c02c8075018e00841df835b1026073c134913722b20d5c02b826d015a01f40d880f08057016403a8043018e00841df835b1026048c236895500ae01f40d88161005609a489b915906ae024c13680ad01e31df4078811882c3016403a8043018e00841df835b1026048c236895500ae01f4466865304a6099c06480931dfe1df457b82c51ffe08340a4c7db0d7e3aaa091c04317d2024c02c807509a6204c0918ab300ad048e03a84d30086031c01088cd039e11cc0d08113132e152c2b580a902b61fa409c82c5099a13cc7ad82db06460e7c0e583aa80af38943208e1e808703bc02b80750246360c74e84850085048e02c807501de015c26988130c82362403b8ea30087010c0498ab0808701d407780c709a6010c09582e30249010e077807500b2010c05086411b06007474540a19b120074748404380ea015c0778059018e048c23380a109a611d402181490eb60b1412b84c305aa09442108323060105261fb823b02b201ca050c4d31f8a028421084cd04b60b541678113076d048e2198fbf0b4a11942f884a10946246c337866b04b60b548c988e48143111c55d8e8880af01d402c80ef018e015c03780c9014219046ee8d8900ee008c06d811500be3a42050c057012601bc064807500b20a7c0778ea91b06375c03b80db0286387c57b85671d4a2d94753405780ea0a7c07780c706b2015c0508d831bae3a2c03b801d02f20fdc30c879306f208fc15c40a180b20a7c07780750c82362406380571d2200741ac8ddd00ee05e405083f70c32030c3c98379047e09944f6836f098619c202bc0250c3e015c09240a180ee112405040c780b2031a077c149020d031e68f86411a3101d601a806f018e024c0648adb05ce2e3c56a82df0f86094c47a88f3058a048c1348075004200d42ef806f018e190402c811b02d6045407786bf02c105ae144807d1be9046e0f4811a81df00841eb86bf1c8901d601a809300ea031c32080ef1a6e0e9406386411a7e00d40378ce900ea34dc0648af700fa33ec07dc11707ad01d60638641006a01bc06480b100ea3492077c03501dd031e01a806f00b207f4063803b092a03bc3a68c1301f234f2063c03500de0164063849f0162008c0b58b8f00ee03ec6c9416b806a024a063cadb006a01bc064801f00b22e3c17386a304a623d447982c5018e37ec70280230d7d031e17383bf045a01f40638bf509fe05ac77383db1dd105ae19688050afa0f7c77740ef80de0164091809302f605ac077802319de060469e416b82f6016456d827c81df05ec0b5806f00b2048c04980ef019206b4089805f00ee2b6c38441ad80de016415f8e43030236fa0bdc16b00de0164091809301de02c4064829f028606b40bd8059084e33ba0d6c0591aba35b40c6c07d171d05ee011811500be01dc1a1416b824601646d5816b0359048e037809300b219040918d5705762b6c13e822d0529048e320817b035901d61df8873024601d469f818d1a8106b60378093171e2b6c03b8df4830301dc558417b8c8205ae03780b1053e050c049816b057e36e20b5c093084d050e08a87b50afa422423a860881df) (ReplayFast.packedGroup 6 0x1a049c12705b213ec42282bd0889021e002803f0e9e375203ac087007e375430b83bd1ba601d4670803b1bae024c06482c9002e0bf45028d4f207636c203ac03f1baa142c30b83bd05de2dd406484cd026a3f8403a8ddc81270ef40498fe11bb9024e01f8dd51ba60bec6158d4e810f376c01880050c2e00fc3288dd480eb1cc46eb406f800a05da02ec0050c15016600282eb11d22fc4797405797aa00da028c01f0011001e02b8005000e187c0288df700b21da43338e0280b32fe40034051800e014408380b11bb101460028397000f37940038df700a23764002805d0c163e6c02c405d854600da02ccceb07fa1ff2028c0071bee379401a80c9003e0142003c00700af00dc6ec8053800a1c62003cde5000a00d46ec82a319d60ff43b48e030d161c84003800b03b90146002860b0a16097440c8dee808b00140ba403f800a00fc0288ddb0c163e6c022857d0de23e02022c00500a2376c0228ddd0abe209c6d8832f1e3d00fe002806f00b2374402b8dd91ba601446ed80451bba375c26f80951e321e6c7cd8c2b019200fc30682c900ba10ac670403f80ae01646e8806f185603246eb8dd9059201146ee80571bb201646e8806f005a014c6d881170266133430b803e80df00146a7806f19c200546e98cc50d6d01be00280591ba2014c6d8811700a2182c7cd806f07ee06ca037c4eb004e40548f987830c1a43cc0e44059800a016430680511bb6015c6ec8fa311ae157c413860b1f36374c02e8ce1130e375a02ecb7f05d6032411f867680b300140228ddd00ae37640298db1022e1c84670805d058e016202ec00500a636c408b8dd30782353c14b8f49019101660028023154622cc1e18dd30342375c14e82530fe2290202bc00500a636c408b8dd300a201143438057112a07bc03484ff0192172c636829719c2353c01181a111c1015e343869107822c0430940539ba601146ee805700a6376202bc32f0aba1c8c6eb4053808a37742ae808113260c346e84051822a01441bc80c880a300146428dd11bae007c0ef868b008a37741e0805100a636c41f18dd309220f6c6ec8731089a107c6a740539bae007c3458805177e374a028c1df0d160f0402988051ba6014466240538842108c6e985bb0921014630986150149011602280370d1a2792022c1150d1a2c9c00280450d6e00ac14286191f09011601581d908a100ae01a804d0191002635b8005801201141b080050056041c0538044800b00ac0838009077e01440328f3b0056041c0288065008a028c11383a7000a0a1c029915480a300ac08380450ee2028a015c02b001200f407a804500120d840288045044a0022028c05100ae00ac01e80591ba23864744805d09822fa4263405d80fa015c02280510012000c7c98797102a209474784ff0d12074c3aa836706d60b7416183230d52080202cc04501ee002202bc009008a015c0288361005600f407a80f90032016460984210c8d0166004802b007a0d4202bc04500a20024015803d01ea0d8402b8dd51c3a01f4137405780120114015857b17ce43da022c051001203bc0228057005600f407a805900ba11b202cc051008a00240778057005611cc01e80f51026021c03780930192005c04d807500ee191c02c803103362bb204dc113005600f40148fc280eb03bc028807481270144022800901de015c089802b007a03d422c40878056014400480ef008a015c01e80f5010e03240f880590032135435e408780a20024077802b007a03d4409804500ae005c57b887300ee01643c880759b0619046c4406f81de014475686411d4901761dc80db00b10116077804500a20024015803d01ea204c03e826f00b301442348e8a808b0144004802b007a03d407780591026190403e80451cae005c02e846d0ffe01ba02ec02b001203bc02c864100a2011472b8017007a03d45598812808b00ac028800901de0164320803d01ea204c0ef812502560534022405980a20024015803d01ea03bc6ee807d01b611b402c80c9002e2ac202cc051001200ac01e80f51bba1f1c092812b029a3622028c0b100b20024015803d01ea01445eb8789002e00d4066902d02d10166004802b007a03d40288bd70f12005c01a80cd03fa0efc02c80b102d22c340d4803b20750166015800900a22f5c00b8789006a03341c780590c8236e458683e51acd016601a80cd1b7e2c341f28d6c80a300d4004802b007a03d406440459cae1f1c6c1400980a20024075804480a708440f980d4808b0024029804500b22fa46bf4059808a014c02880091d2a00ac02c8083002a01dc03a8173217e094c7c988fb11a610e44fa864d00ba230c46d82c5099a1a8474b40758056016400a80770efa1ea43bc87a501e601d4162809b060101d60158059002a01dc022805300121df43d487790f4a03cc02e88fb013a06c435c405d810610e44fa820913f60fdc148405980a200240298045005603bc74a8111051a274c53a83b304ce0c8c0b98d7f002a01e47c98779104a3c0c4ec8e8711da3c7c74c405381de0114321800900a200ac02981730102016408889d314ea099c1918d8315722094161805d1d1623b41758ea680bb00ac14989ea80b300245f4802b008a014c0b986430012360c00a8927104a0164129824f00120144191833b05820b1412540598056190c6c1801511f6)))) (q (q (ReplayFast.packedGroup 6 0x35fa038c0911a2901b668a807100da3a5a06dc0db1d2e031c74980051a2a0ff406d8e9700321eca06dc0711d26035668a80050d0a022439040d3800a157a063c0c7000a022434687211a29031e0638e9a805b00b474a40c780ce3a52062c5c7000d028e003809d80ee0022038c09d000a01c40148d150c2a028c74c87b107fa02e63288e868147394c05d8e8701460b1425b809a814734547438ae7099a0542038c0051a2a394c6bf80a31d0e0ff43d88e991d2a25f40a780708147001422280bb07ee1ec474c409d9a2a328c30e809d0127105c049409d800a3a546bf81031d0d026e003809b00ee01f46bf8039039e027426684d51d2e426c16980c4813b001428581511a2a00345f48e5311d23a641ed8e97124a3a5204dc08f1afe002400f8be91ca5023e00287988113045407c8e9280e300147438d7f13ea09641054067800a01c40168e8700ce04cc8259017058a394c00c875b1a2901c60168e8707fa34540338133058a1d6c4d98e5280cf00140168e870abe04541e084cd00ce0ff41e483c51a2a05bc01182530186394c12c8d7f204e3bf400384f5007208ac02a8a4080cf00140168e870c1621340338d7f13ea3f6a033c005005a3a1c2af87f70c16213434880671ca642a400f8439085200e484d879f079d019e30c8083181100b60168c851d3100b60338e530c3e00b2033c005086e12f2016c02d0066019c74b868709d22f941af851104e9019e0168e9b09d600143058f9b0e6200cc80a83e907ee10e40b7825303f60b141f98373214d00b6033807112220014000802d0d1a1c0425780650c3e394c00b8d1500c613ac85883f9000e20ec04e854b0ae206c428f860b12a61f6458d40719222001430f8e53086e14f2033cd7f00ce04c401c806b80f20022033c01b17ee394a031c00d16b90086010800d002101360c7913d031100ae0638e92801b183c0da806302b2019c0158063001a0084026807107820ef43f4822b05a614fc2d184fc809b00ac026806280cf019c01580630782003c1de81590fd208ac0d082d3132e17b42f784fc80cf018c1d7839f077a0efc53a828d01720222015c063074e0e7c035802b0782028c1df8041037226f41a08a75000e070c3a940638bbe0f04051802b01aa01ac1df89bd037201040108083007a023c13491591726093c45880c906ae0d4c4a380ad123a24d406985a100ce018c4a089170a660c1404d408f801a130c047892b0fc6028c0d8800681ab073c062c5df09860f8205ac09f0212098c52040a78d5a177c3b7406b8d5a01ac2ef81590edd01ae35680a70ede00340108109055a01aa053c02b0782028c10a8007019218441df839f014e02d402081b1018a13fc28e86fb0eaa1b8416e8311061e3bc448f81e3124503161e0819f159224a205ac21504e1029e30881c3054e072c19f8888811f4564128837f013d013618b87e880570084026808f0df60f04006861100561b8c25487e1206a057c121816c80570084026800d001e0c3c189831100e22b140268021001a0c4c188807107ee0b741e0802b09fe1464401826d15ad00ae006804d06260084188806b0216023c05386fb061e00ac064800f0c220efc36f83b70fd204dc1d880410b6a03ac06940a78782184405380c50dc612a428c847f091d029e18f83210465023e1e080a30a3a0be404783c101460be428e80a7000a0f041de83bf1da23afc73c82e716d6079c03f8df8809b001402682e703cd029e28582e71271023e1768511127101361e0804d01460be428e80c905ce24e4288800507820ef41df850b1bf23b440478ebe809b003407280a7009a032408080e7037e0ecc05182f30202003c01080d4809b029c07280a3001a003c010804d016a040407381bf05e6035607880db083502d605380a3001e02d417981a1142502d602680a701ca0f0430880210db2035405a873881e303c40d3883c81e30f0430883bf01e102d61e0800f0c220efc0d2818903160d5405a85a501e3160c39e85cb0dcd03561e086110db2013405380e5001e0efc19c8190814f039405380c900560352053c3c1001a18440808a5501ce029c0e38a2081ab03941df80d5008103ae07980f081ab001407983bf078206e41de80d501d60b9c49d40e5804203dc01580e5039e130a07bc02102ca09a40fb824e81cb039413484c281cb0efc02080f3049e194c1ab8353016a02b421c80e481e70f041de83bf00fa244a072c0c9077e0f040dc80e5008103c600283c1077a0efc075cb6b147503961e0800f077a0efc09b813f056e13340698a3b003e3dca06dc1a50d2a20d206ac25122b209341bd874081a724d449881e112650336002834a818f10f474e40c586260c4411940b9820200341a980b910862e5404f40b986320c5c11940a7801a0e0c1c280e6814b001403f822e8147183c1148106813b01047498fd31d35026e1a48ac6812300142354087800a2f8a021c0051f4500fe00288e8800f375c0038005013600fc6ea80951ba2021c6e98ca301920f2c6d885df039e02446ed818504a643d440d824f0086027a048c005007e37540438dd3212223a41bb854b099a0cdc6ee4007800a00fc6ea80871ba602546e88dd7000e02442ab8ddd09aa23a46ed8aa11b6206f404dc005012a37446a7808715ca374a04ac005006201d430d803f069a375203ac08700ea) (q (ReplayFast.packedGroup 6 0x40aa04cc0e1221a0942026c1a10052044c789804d0afa0f5c02bc18b01c63efa026c0290342044c789804d09ce138402b8207015e02640e080a909460384071866e813300a40d081131e26013427384e100ae081c05780ad0756062c24c824701d9015e02684e109ce00a40d081130712015c0b38099015e042c0548573109620340c5832b0bb6268a04cc04d00ae139c2758167176e026422d85f102d2300a04cc4ed09c2068408983ab03160d542b9810d04c607a4096809882d305a412383aa82d3267c2f8845a82cf013427384eb02c70f3c034845a80af00a402b803b1e25054e131830880af00a41e0811300ae00dc02684e109ce13ac0d081d50152099c034ca41094a0f3a026c0291e26058c0a9804d0456225403481130d0e2b441a3909b0632218c2e588910a3d058e0d08267105608e41e78c2b12e209520b0c1a10052290401080d70cb23f2c1d087a681cb09cc7458e910e6203920afc5f70bde055e2c1899682ab068401480af05660f3a02ac1a10052044c40683ab0ba2160c2fb85a30b4a08ac057805521d9054e84d822b06320f0481d82d10c963f641a987a28043044c52080550041013632581130342426c1ce8353009905460d0811314260bcc189830f0fd1053e0408d52800b001418e414d800a1d9a0a4c0050a0504de0028850826b0014280412b800a054a093c00509dd04960028282819700140654123800a1cca090c0050ed10476002830a823700143904119800a1f4208bc0050bcd0446002901680b7001402d4109800a167a042c0050109040e00281968203001410e40fd800a10ba07dc0050ca103de00288488167001405940f3800a1a6a078c0050f6103ae00282f481d3001444e40e7800a2292072c0050339036e002855481ab001479440c7800a3c32062c00520dd030e0028a388183001445440b9800a19e2053c0050cbd026e002842c81170014389406f800a1c5201cc06f000e00e4016846f00fe022c746858b1d49022e002808b00de001c01c85030059022e002806f000e00e4016808b09ae3a7a049c60d03c9022e0028039005a01bc003807f0116000c42d846f079a198c385842f1d5a3aac710854b14ed022e04580931d1a00745f48d84812700e4016808b01263aac0378007077a187c7f081ff1d59024e0028039005a01bc0cb80068117001401c802d00de001c04581971d55022e00280931b0a022c75680a7073e01bc0038039005a06f40cf8e2109fe23fa049c00501163ab472c8039005a01bc003807f003611bc001812110b6013c0378007007200b43318eaa811700e4016806f05ae001a037c00501163a340378d8500722b94016408b94ea00140458e21007200b40378d8500f6024c68d802704ee01940bf80e91d3d024e4e983550646022c7108039005a01bc6c2807b002a2ae450288251d3e3c7c75588ed0c060d0430f8c1c811700e4016808b1d3e29d419f83071d59022e002806f1b0a294468d801500720474016406f880239640378e9f011629d44e9832304a6024c7108a511a36005c40889be8127100472c806f1d3e022c4e98253051a29d401c802d02c602040498d1b002e3bfc16284eb1e46208c4204093972e09da045c039005a3a340458e21010229d41468ea5087a27ac68d8b9700c5022e7528e8d00de3a7c08b80631a3600e44c3802c80df00142008e59007200b453a89d30646094c752806f1d1a007c49e83cb058a388419f909b05523ab2037ca7506460a3401c802d0116388419f8ead0a16402403788850e96209c33982c1090211e416284bf2135022e0028a7513a60d5401c802d02c602042ac90911d5623b41a0839f07022b042014039811600e472c809306f23aaa049c0051d4a024c756860b1f363e0419384670f6a3882049c06d044a3a7a01cc08b000a00e41b68e8d003e024c2658d1a812700e41b68e8d003e0894756811500c6001c1eb8e210ace0fb4755403980da3a7c14f8039012638841da8142812700146c2806d1d3e00e41208e8c81173a7c036c0050e9d019e00285d4809700140254039806204541d183ff06da13ac4ac80390912113c4ed854516f500e61ff802f818210ca016c0391d2600bc0164039807200bc5938e86805f00bc0338e52805f01b47498be9005e35fa036c06d005b00b4743406d80da3a5c0f7802d1d0e1dfc06a406d800a02240368e930782031c06182671afe007415080c480db00bc0368d7f04ce030a017c0051d2a00bc743806d047e049c20c8e9680c31864049402f805e186402cc005069900e602c81df00c200e202cce5300b23a64030c683000a3a5c285860d166e0e2c74340598a160bac02c8e970d0a3a6c002870c80b300140304039800a3a64285860d1ca600bc01c8e97166e02e201cce53005e0bac28586851d361a9401c811300b1019e069808b1d26026c03389d281170e94045406781360a3453a9159064603e404580670136018c4138f1f1d32077c048c21b04d5022e74b801f00e30b24002853c80cf019c0368e9280cf001468a83fd0032317c62d80912096157c305804b17c613343fb8f9b0b2e121c1f984ff0b7e148c42c887101b63a5c1648f6b132a3a6c03381cd011601c206dc0051a2a0ff43058f9b17860fca048c0051a2a006472980db018e3a6c74b86870c3a1c842af8117104e00e40f68c430bfa) (ReplayFast.packedGroup 6 0x1fc237877d1df23e0408b8eae80f3010c0168d1f010a0372033c06500cd013600d80430099019e7488ea3008600b40628d8900f60282021c06d1d46010c6c4802f1d22036405e843900f210d42be8e24805f002c018863f07fe276c27583a30ade25642a2869d005d010e0328e910086053468f40438016018c003804300ce03760328e9080cf019c1f68ea3018b003406240679d5e3e0423390871d22019c75180bd0f6a01f471240bd80a2397405e80c5001a362406c84491d51036600e80d907a20ff468f8009077e01e403b8e252046001a06cc84d00b9035e0058063010a347a062c11f1c4902861e180a1001102f675180bd1c4a18640da8d89155a017205ec80512aa3abc2888121018a05341fb86e9166a347a058c0b1062902de1d782348137008c0d74095804a043a027c411009d022677e8006810b02141cc8ea8810b00641fe846708de001c4e9828d04a63aa421e80f70cea19ba035c12b002604da032c06b00ca389404a802d0102022468f8617036a021472e40958112019404a8ea301a60db47128d8909b62b3204ac0650c2e12bc0358f6708aa2304165406b811201947128d8909b601aa044c00b00ca389430b83bd004e10240a08efd0872001c044802d21a6362475482ef1cba006c06b8259205a22f405387f50cea02f410c863881132dd404484eb1d45022603281011c490196044806500590226044806d1d45022603283a3005901960068d891d5201ec22080c1018621dc233846f000e274c14682530cde19d4053400b918a014c00580650a160424079854b0ab2119c7df802c80cb002c07c8b070246002e08a800a801f0a4c04d400b80a6044c4628065001e002c38880951d1202240a58e9d036a360400e817d00f211244278ba922c20fdc5ef875b047e3f92044c8c5012a3a2438880b7010201f40448a1f000d02de462809500a23a2204ac8c50e22044c032800f016e052c069805d01ae360411e802d010205245b9809508e2345a06bc01b159902de4628711006e088c68b80151856360201fc0e9168200fa05ac92700b902c61328248815f00346be40ad800e040c747846f013e01fc20883a901fa013c748409f801a0a0204ec50901d206d404dccc11d15026612780b7049901d60048421029e101c0164069887e3c5405940598292001a01ac0350066016468b4057824e001a02ac99300ea0154032814880ab1a344c980cb00e9010e77c8042809b00b403d8008809325ec0034037985601ac6c04021803a0272006c04d0342044c01b800d0092008427b80550756062c19f83390b0617c404c800d004213ec026805507560cfc0d081130316152c19184cd005201240588037020e03240168095007201fc02b843901362184432886f059220843508e9d0e623a8a02bc1a1022601540c58037001a008427b804d07560cfc2c185cf0b9a015c62340558092044c0068853006e01340d0827100aa0ce489d85f100d20266415861f185208dc7cb4069809200dc0268113001a214c13880552276176c2eb8333054e008427d810702a2015c03482db02c21fa2034c021001a0f3c1ee804909f6013401b811310a601541998029077a06841d7865903d20c6c372868f0c25015e024800d009a00dc089885304e2268c02a402182260034429822b21360c64010886302c205c41f382690c950086115909b063201241d583330672027c0aa8263148200840a34049801a00dc02681a10052044c031804900d2062c02b87cf09ee43b2034c037009a044c00688530092015419981710052068420281c101ae12fc415864a80af015c0268049006e044c0d0818b0b0617341ea4057806e0134089800d10a6012402a8247101d0126089800d10a60ecc19f80e10755003601b804d034200a4024822b0fd2003413883b30d5a0cfc0b2880d07560b4c2b680dd09fa02bc2ff845a801b01243f4822b006e06840148113001a01a402b8333067202642fb85ab0b4613e405783cf02aa062c3ba809f0636036204cc03702c600dc024822b00d2015c19c83330052044c1c981510fd201340d08263048e027c18d82d309fa17fc2f789530f9e116c0c580af01ae037c8138611111e19ca034c00d009208ac01b804d034200a408986b503aa055a006c0490fd208ac01b804d0342044c0068063187a073c02a833900d2057c27e82d3016901a62f685a3132d012601b804d022601240068063187a00840ac8271039e054c02a4049806e01340d080290226012413881d5132e160c3e786b521d9015e026880d0756168c42340499976044c0348037009a068401480490f9e02648764049822602b4024806904c6091413485dd034220340c583390382027c18c815d213600a406c80af00ae20dc05484a30c79036608280d7081e409c307863a8133168c2c185d10b9a173c4d183aa80d300dc0d0802902260f3c0348098815b00dc0d080290226099c1e780690042026622d80578bee16ac8764049834200a408383930926099c0108658806f06840898049006e20340c58fbf06fe44fa01bc0490aee00dc0c3899f04a100de0898049182602641268267006e00ec1d581130346026412682630646015a04cc3ab0646044c0d18049048e29041e782af1332015e0f482c521ae034a024c1130dda304c02681a100522da432b8057146602641d5804901b2))) (q (ReplayFast.packedGroup 6 0x28402c40118016003430f81b51b020ef40198023005a00440978253002a009465d8056802b3a741c68038801b00340178023005a006400a814f0802108a00cc023005a38242ac850b021100560068039002a18640da80211c32358400e8018804306d4011802d00420a4c0734021836a3a2c6be8023056200b200cc0751c3100560068023005a0ef430f80330032008400a805b1c3e064c4c78e231fc20092010c61f036a008c010802c8033187c0da800d004600b400c802180d6358200cc3bd0066187c0068023005a006402d8e1f19e6110405080488033187c0da800d0016008c0168019000e036468c804d0882142c07540198066187c0118127005900360068037002a00641de802f004200cc008861f0016008c016812f04ca0b5401d80bf000e1e5401a403ba2e6346201bc019077a00bc00680210066187c011802d00f600dc003846f0f020ea40c98865004a0cc47f08ea6806f008c016807b1976085c0124021804600b403d80c90f2a32ec6818025002a085a00cc023005a003403d8079001a008c016807b0106023c011802d1d16330400480c3098e11bc1188006801b003401d802f0072006401080af0016008c0168d6f1b0606dc30f80330d761dcc02280250276155c01b8731099a0f9c23f850b16f1011601c802f0032008405783bd1ade187c01980fb232a361a01dc02f0072006401080af077a00346b788c3041213341fb80f11b0e00dc8ca8024806f008c256802c8043008c01684dd00a242fc0ca8024803300dc04f80af0032011411f8619162608c40104037806e00ec0124037877a004c01786171fc203ec110402f804600b40ef802f002e006c01b809f008a1e54003850b024901160068ccc8077008c183802c806f077c0118041004600b40178001007215640638023005a11bc0038a7506460352018c12b008100be01180cf005900a605a8006801700dc01783a5007200c4014800713a63a2c0058025004600b41298267071a35f2005c0d3006200bc005803d006e008c016868d0262032c70c80070102274c0018267098d00a6011802d08de01fc018802f006e2fa40144031874a00e40178037004600b47288031000e032c00281250d1a152c27f802518420b2426681331d1500c61d28039005e00dc06988271ca224bc53a402f85c2008c016800b005e0a3453a803d00ba3e6c275803100761834345901507ee0fc41f9846709fe19cc14d8c22807700c427590b106d220ec0c183c6805f0114003400b806e008c016803b0096015401d8007004600b4017803b000e008c016803708de002c02e86031f363e047474055800e009c09a404b800e344c022c055004a002c0a4403b806e0f044e9803b04ce02f40cc8d12807729d4191803702fe344c681899301aa00e201bc023005a00ec0038a7513a60c8c129803707fa006406080d30096037404381111f561fdc209868d0d0e01440f5802500721a6404540378076001c0bf8037008a340a01bc3a50076001c0bf8a7513a60d54011802d06f202dc09482d50ede00dc3174045874a00ec003817f13a6094c0ef875700890146011802d087a0a4c1338e568077008c052802c806f10f414980631a3100be012868d019500a66be80c308823a2a011c0ef006e00a4017802301ea001c036857d098e0174069803b09ea0142036c435006e00a401791f508ca0a7c2fb807280a31e24679403b89ea3862011c0ef005200dc0bf806d084200ec011802f044a009414f8c31087201cc23a91f50946152c02886030cd61864337874b050203245be84c304ae01bc1278253104601dc26684ed00720b24072406f864601bc7c988f680a300dc014803b053e30c403991f50a9610e40bf806d004600bc0778225004a014401c807d049e194c12b8357013201dc06484cd0f9a036c745407d81de00dc014802f0076014401c8225053e30c403991f50a9610e4036802504a601743e684771d162ab46c14073841a02a428f80c480db05fc0178085028500ee0bf802f0bde050c04d4029806e00a43438390805301f401b8225005200ec0bf800d00da1384044808d06ba194c2da80ab08661dd4233807307ee40e402e406d80da00da03ec0370076056c036c29f03ae30c2028c0e106e2225201dc0f5006e03bc01d874c806f01b407780371b02003470e80931d1201f40da814b09a60144003407d80da03bc70e86190296007c269800700fa185437c409380da03bc01b8d81210e115421a85cd0c2e126a01bc06d006e052c00d80ef09a6028a005c00b0125032e00580ca81c3002c1ef405f8016017a06fc00b02390376005811a81b3002c13b40d780161dda062c00b184902f600582a080c7002c03140a180163bf2046c00b02790226005813880ef002c09f40118016004201bc4d301de001c01b806d01de01dc0478e88810b17b42f88577210100de03680ef010a005401b81f11c390216005806d01de345c04682ee8043001c010811f1ac204a40a24079813e0022028c07d00a101c6038803880d3010c70e4067803a01fc0344065802a00da026c4d10ab2345c00a8d80808700346c04025801601947488043005a02146c4843f00f601e40268e5d004a019c1e080c308de0222042c0651d22010c01680d7000e01fc237858b1d51013600580651d22019c021802d003e01346c480d7000e) (q (ReplayFast.packedGroup 5 0x3400080090006002c03d807f000e018c65d8a7513a6009419983770122361a005c00300120004011802d0016119c237800700c629d414689d30666025a005c003000a002c30d802711b60054012400b8012000404f800d000a008c01683a901fa00942a5868519760cfc39682a70fc9000e0048001001a0014011802d0016001c064807f08de003c008801700061632008cd1d019a17ec68988db0049003e0068009004600b4005800708de01fc00280bb09820ea407e804f0049000e003846f00fe032400b8003075203f442780250962236c1ba80ac801700040068023005a32ec53a828d004a0c8c2ab850b10ae02e2004c00f0012001430e8001004600b40da8011000e096c23782d5012a131c0098019004600b423780010016344c06f8119067e2f4a00cc023005a002400780050c3a06d4008800708de000412d82d5012a019c009c4c71afa083c6664011800a18740da800f001200040068023005a32ec14680250162155c04a84c71555003e00480050c3a0004011802d00f601fc00381b5051a02c404a8d7d1b06261c666400980c20012000c005001200040fa802480130034011802d0082006c0028001004a236c00884c100c60a02000c009000a004c0308005002618740da800b0002008c38081b9005a00342ab8019099e1a0c309845f001e250a00cc0cd013a386200ac00d004600b41de801e8027004c00a800d000a008c01680410032007414083bd0c36007e05081ff000d00760068023005a018c00dc44b000d006600984c10c3602ec68e8509007d0056011802d001a155c002803d0012005c00a84c1008202ec1978f5f1cb500560028ca300c2131a004c005004600b40048081029e328c0204011804600c4016400d800a002c0068011002a328c6c04015803a01847444011801a002c0028023005a052c00f801700363a2468b8d810086236c05d80631c3a009475084b3000d00360058023005a002403d808100d10016002801300310016006800b002a3a241de8011029631846328023005a008400080170036345c02180d71c3a001c74e81b108de0304092800501863f04282850f0b2210ec3f680ff01a10086011802d0052003400580151d12036468b800d001600440a58023005a017406987031c3a0eec0214019801a002c008807102950056006800b0022052c00f8023005a00540218e1d01021be200ac00d001600440a58023005a01ec02f8e9c80230304006800b00223a24011802b005a219443b80b3000e0a344e9825304ce3a740538d81008e19d4233866e8023002c006861f036a36040088e1d002a019468b40158c3e0ef40198023005a) (ReplayFast.packedGroup 0 0xa603bc011802d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43097 : (runProg 6 (evenMask 217) (s43097,get4 s43097 0) p43097).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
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
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [15] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 57] [63] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6337 := (m.poolC false [12, 57] [15] 0 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6339 := (m.poolC false [12, 57] [63] 0 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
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
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h11 h25 h35 h50 h51 h57 h69 h74 h75 h85 h89 h99 h116 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u119 (R u116 (R u113 Z2602 113) 116) 119)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s43097 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3505,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z958 u17 17) u51 51),Z5058,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u116 Z1856 116),(R Z6149 u118 118),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u112 Z2482 112),(R Z7166 u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u1 Z212 1),Z3703,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u119 Z1181 119),Z5232,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u119 Z2023 119),(R Z6550 u118 118),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u119 (R u116 Z2873 116) 119),(R Z7560 u118 118),(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨Z380,Z3877,Z380,Z380⟩,⟨(R u32 Z1420 32),Z5479,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u35 Z2191 35),Z6792,(R u35 Z2191 35),(R u35 Z2191 35)⟩,Z3105⟩,⟨⟨Z647,Z4803,Z647,Z647⟩,⟨(R u96 Z1602 96),Z5868,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2341,Z6964,Z2341,Z2341⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3557,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1013 u52 52),Z5078,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1886,Z6322,Z1886,Z1886⟩,⟨(R u116 Z2665 116),Z7420,(R u116 Z2665 116),(R u116 Z2665 116)⟩⟩,⟨⟨Z272,Z3763,Z272,Z272⟩,⟨(R u32 Z1216 32),Z5256,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2067 112),Z6624,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7616,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z492 74),Z4200,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u96 Z1458 96),Z5624,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R (R Z2241 u75 75) u99 99),Z6840,(R (R Z2241 u75 75) u99 99),(R (R Z2241 u75 75) u99 99)⟩,Z3147⟩,⟨⟨(R u74 Z702 74),Z4874,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1645 96),Z5990,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2364 48),Z7019,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3357⟩⟩,⟨⟨⟨Z153,Z3619,Z153,Z153⟩,⟨(R u116 Z1034 116),Z5144,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1934,Z6369,Z1934,Z1934⟩,⟨(R u49 Z2686 49),Z7472,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z308,Z3827,Z308,Z308⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z5279,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨Z2125,Z6704,Z2125,Z2125⟩,⟨Z2997,Z7753,Z2997,Z2997⟩⟩,⟨⟨(R u74 Z511 74),Z4572,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R Z1515 u89 89),Z5707,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2281 112),(R Z6876 u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3184⟩,⟨⟨Z765,Z4923,Z765,Z765⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6046,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2407 48),Z7082,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3427⟩⟩,⟨⟨⟨Z180,Z3661,Z180,Z180⟩,⟨(R u85 Z1122 85),Z5192,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z1974 u118 118),Z6421,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z2759 u50 50),Z7524,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z343,Z3858,Z343,Z343⟩,⟨Z1369,Z5306,Z1369,Z1369⟩,⟨(R u74 Z2166 74),Z6735,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R Z3047 u115 115),(R Z7825 u118 118),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R Z616 u75 75),Z4763,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1559 96),Z5801,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2319,Z6933,Z2319,Z2319⟩,(R u119 Z3255 119)⟩,⟨⟨Z894,Z4989,Z894,Z894⟩,⟨Z1759,Z6110,Z1759,Z1759⟩,⟨(R u48 Z2458 48),Z7130,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3512,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z967,Z5062,Z967,Z967⟩,⟨(R u116 Z1860 116),Z6158,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u112 Z2487 112),Z7398,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z251,Z3710,Z251,Z251⟩,⟨(R u85 Z1188 85),Z5238,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u48 Z2035 48),Z6562,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2930 113),Z7590,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z391,Z3881,Z391,Z391⟩,⟨(R u32 Z1430 32),Z5537,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u35 Z2203 35),Z6799,(R u35 Z2203 35),(R u35 Z2203 35)⟩,Z3115⟩,⟨⟨(R Z665 u69 69),Z4828,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1606 96),Z5879,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2345,Z6970,Z2345,Z2345⟩,Z3325⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3564,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1018,Z5105,Z1018,Z1018⟩,⟨(R Z1893 u33 33),Z6337,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u116 Z2669 116),Z7446,(R u116 Z2669 116),(R u116 Z2669 116)⟩⟩,⟨⟨Z292,Z3769,Z292,Z292⟩,⟨Z1224,Z5260,Z1224,Z1224⟩,⟨(R u112 Z2074 112),Z6642,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2983,(R Z7626 u118 118),Z2983,Z2983⟩⟩,⟨⟨(R u74 Z499 74),Z4232,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u25 Z1478 25),Z5652,(R u25 Z1478 25),(R u25 Z1478 25)⟩,⟨(R u48 Z2249 48),Z6846,(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R Z3155 u117 117)⟩,⟨⟨(R u74 Z714 74),Z4889,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1649 96),Z6004,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2378 112),(R Z7029 u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3384⟩⟩,⟨⟨⟨Z158,Z3635,Z158,Z158⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5152,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1943,(R Z6382 u118 118),Z1943,Z1943⟩,⟨Z2736,(R Z7482 u118 118),Z2736,Z2736⟩⟩,⟨⟨Z315,Z3831,Z315,Z315⟩,⟨(R u25 Z1316 25),Z5286,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨Z2134,Z6716,Z2134,Z2134⟩,⟨Z3009,Z7766,Z3009,Z3009⟩⟩,⟨⟨(R u11 Z531 11),Z4720,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R u32 Z1531 32),Z5723,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2292,Z6883,Z2292,Z2292⟩,(R Z3210 u118 118)⟩,⟨⟨Z774,Z4928,Z774,Z774⟩,⟨Z1727,Z6062,Z1727,Z1727⟩,⟨(R u48 Z2411 48),(R Z7090 u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3433⟩⟩,⟨⟨⟨Z187,Z3668,Z187,Z187⟩,⟨(R u85 Z1129 85),Z5203,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u35 Z1978 35),(R Z6430 u118 118),(R u35 Z1978 35),(R u35 Z1978 35)⟩,⟨(R u119 Z2833 119),Z7530,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R Z348 u69 69),Z3862,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u25 Z1375 25),Z5310,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨Z2170,(R Z6743 u118 118),Z2170,Z2170⟩,⟨Z3052,Z7832,Z3052,Z3052⟩⟩,⟨⟨Z622,Z4773,Z622,Z622⟩,⟨(R u32 Z1574 32),Z5813,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2329,Z6943,Z2329,Z2329⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5003,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1763,Z6118,Z1763,Z1763⟩,⟨(R u48 Z2466 48),Z7136,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3534,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R (R Z984 u81 81) u115 115),Z5066,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1871,Z6166,Z1871,Z1871⟩,⟨(R u113 Z2518 113),(R Z7406 u118 118),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z261,Z3735,Z261,Z261⟩,⟨(R u119 Z1192 119),Z5247,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u48 Z2045 48),Z6602,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2946,Z7596,Z2946,Z2946⟩⟩,⟨⟨Z405,Z3886,Z405,Z405⟩,⟨(R u96 Z1444 96),Z5561,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u35 (R u11 Z2209 11) 35),Z6805,(R u35 (R u11 Z2209 11) 35),(R u35 (R u11 Z2209 11) 35)⟩,(R Z3126 u57 57)⟩,⟨⟨(R Z670 u69 69),Z4841,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u32 Z1627 32),Z5951,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2350 48),Z6998,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3331⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3594,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1023,Z5128,Z1023,Z1023⟩,⟨Z1899,Z6342,Z1899,Z1899⟩,⟨(R u116 Z2673 116),Z7452,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨(R Z296 u69 69),Z3801,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1238 96),Z5264,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2084,Z6650,Z2084,Z2084⟩,⟨Z2989,Z7741,Z2989,Z2989⟩⟩,⟨⟨(R u74 Z503 74),Z4296,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R Z1490 u21 21),Z5679,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2259 48),Z6860,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3163⟩,⟨⟨(R u11 Z735 11),Z4904,(R u11 Z735 11),(R u11 Z735 11)⟩,⟨(R u96 Z1653 96),Z6018,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2388 112),Z7069,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3392⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3642,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5164,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1954,Z6394,Z1954,Z1954⟩,⟨Z2744,Z7491,Z2744,Z2744⟩⟩,⟨⟨(R Z322 u3 3),Z3847,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1348,Z5290,Z1348,Z1348⟩,⟨Z2139,Z6723,Z2139,Z2139⟩,⟨Z3031,Z7801,Z3031,Z3031⟩⟩,⟨⟨(R u11 (R Z537 u3 3) 11),Z4741,(R u11 (R Z537 u3 3) 11),(R u11 (R Z537 u3 3) 11)⟩,⟨(R u32 Z1535 32),Z5738,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2305,Z6891,Z2305,Z2305⟩,(R Z3235 u55 55)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4933,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1735 u33 33) u50 50),Z6074,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2431 112),Z7097,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3439⟩⟩,⟨⟨⟨Z191,Z3675,Z191,Z191⟩,⟨Z1165,Z5217,Z1165,Z1165⟩,⟨(R u35 Z1995 35),Z6442,(R u35 Z1995 35),(R u35 Z1995 35)⟩,⟨(R u119 (R Z2837 u117 117) 119),Z7544,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z353,Z3868,Z353,Z353⟩,⟨Z1404,Z5389,Z1404,Z1404⟩,⟨(R u74 Z2177 74),Z6779,(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3075⟩,⟨⟨Z632,Z4778,Z632,Z632⟩,⟨(R u32 Z1578 32),Z5834,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2333,Z6949,Z2333,Z2333⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z923,Z5024,Z923,Z923⟩,⟨(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51),Z6130,(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51)⟩,⟨(R u112 Z2474 112),Z7150,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3542,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z989,Z5070,Z989,Z989⟩,⟨Z1879,Z6310,Z1879,Z1879⟩,⟨(R u116 (R u113 Z2552 113) 116),Z7413,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨Z267,Z3759,Z267,Z267⟩,⟨(R u32 Z1209 32),Z5251,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2058 112),Z6618,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2965,Z7610,Z2965,Z2965⟩⟩,⟨⟨(R u74 Z486 74),Z4124,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u96 Z1451 96),Z5597,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R (R Z2237 u75 75) u99 99),(R Z6813 u118 118),(R (R Z2237 u75 75) u99 99),(R (R Z2237 u75 75) u99 99)⟩,Z3135⟩,⟨⟨(R Z693 u10 10),Z4850,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u32 Z1636 32),Z5970,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2360 48),Z7013,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3615,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u116 Z1028 116),Z5137,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1924,Z6347,Z1924,Z1924⟩,⟨(R u116 (R Z2677 u115 115) 116),Z7466,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨Z300,Z3814,Z300,Z300⟩,⟨(R u96 Z1247 96),Z5271,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6684 u118 118),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2993,Z7747,Z2993,Z2993⟩⟩,⟨⟨(R u74 Z507 74),Z4492,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u85 Z1506 85),Z5697,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2273 112),Z6866,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3175⟩,⟨⟨(R u11 Z741 11),Z4912,(R u11 Z741 11),(R u11 Z741 11)⟩,⟨(R u96 Z1657 96),Z6026,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2403 48),(R Z7077 u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3397⟩⟩,⟨⟨⟨Z174,Z3649,Z174,Z174⟩,⟨Z1114,Z5184,Z1114,Z1114⟩,⟨Z1963,Z6412,Z1963,Z1963⟩,⟨Z2754,Z7498,Z2754,Z2754⟩⟩,⟨⟨Z332,Z3854,Z332,Z332⟩,⟨(R u74 Z1353 74),Z5301,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2153,Z6729,Z2153,Z2153⟩,⟨Z3038,Z7815,Z3038,Z3038⟩⟩,⟨⟨(R u74 Z605 74),Z4756,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1549 96),Z5746,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2313,Z6898,Z2313,Z2313⟩,(R u119 Z3251 119)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4943,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1750,Z6090,Z1750,Z1750⟩,⟨(R u112 Z2435 112),Z7104,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3684,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1174 u21 21) u55 55),Z5227,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨(R u119 Z2013 119),Z6537,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R (R Z2862 u52 52) u55 55),Z7550,(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩⟩,⟨⟨Z375,Z3872,Z375,Z375⟩,⟨(R (R Z1410 u75 75) u89 89),Z5453,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R u74 Z2181 74),Z6786,(R u74 Z2181 74),(R u74 Z2181 74)⟩,(R u116 Z3086 116)⟩,⟨⟨(R Z639 u9 9),Z4782,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1582 32),Z5855,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2337,Z6957,Z2337,Z2337⟩,Z3317⟩,⟨⟨(R Z933 u81 81),Z5042,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u35 Z1819 35),Z6138,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u112 Z2478 112),Z7156,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),Z3506,(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5059,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1857,(R Z6150 u118 118),Z1857,Z1857⟩,⟨(R u112 Z2483 112),Z7170,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z247,Z3704,Z247,Z247⟩,⟨(R u85 Z1185 85),Z5233,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R Z2025 u99 99),(R Z6552 u118 118),(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R u113 Z2921 113),Z7564,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z382,Z3878,Z382,Z382⟩,⟨(R u32 Z1424 32),Z5480,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u35 Z2197 35),Z6793,(R u35 Z2197 35),(R u35 Z2197 35)⟩,Z3107⟩,⟨⟨Z654,Z4804,Z654,Z654⟩,⟨(R u96 Z1603 96),Z5870,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2342,(R Z6966 u118 118),Z2342,Z2342⟩,Z3322⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3559,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1014 u52 52),Z5083,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1887,Z6324,Z1887,Z1887⟩,⟨(R u116 Z2666 116),Z7421,(R u116 Z2666 116),(R u116 Z2666 116)⟩⟩,⟨⟨Z287,Z3764,Z287,Z287⟩,⟨(R u32 Z1218 32),Z5257,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2070 112),Z6626,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2978,Z7617,Z2978,Z2978⟩⟩,⟨⟨(R u74 Z495 74),Z4204,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1466,Z5630,Z1466,Z1466⟩,⟨(R u48 Z2243 48),Z6841,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3150⟩,⟨⟨(R u74 Z703 74),Z4875,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1646 96),Z5992,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2375 112),Z7020,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3359⟩⟩,⟨⟨⟨Z154,Z3620,Z154,Z154⟩,⟨(R u116 Z1035 116),Z5145,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1936,Z6370,Z1936,Z1936⟩,⟨(R u49 Z2687 49),Z7473,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z309,Z3828,Z309,Z309⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z5280,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨Z2130,Z6710,Z2130,Z2130⟩,⟨Z2998,(R Z7760 u118 118),Z2998,Z2998⟩⟩,⟨⟨(R u11 Z518 11),Z4604,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨(R u32 Z1520 32),Z5712,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2285 112),(R Z6877 u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3191⟩,⟨⟨(R Z771 u75 75),Z4925,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1712,Z6048,Z1712,Z1712⟩,⟨(R u48 Z2408 48),Z7085,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3428⟩⟩,⟨⟨⟨Z184,Z3663,Z184,Z184⟩,⟨(R u85 Z1124 85),Z5197,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z1975 u118 118),Z6422,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u119 Z2821 119),(R Z7526 u118 118),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z344,Z3859,Z344,Z344⟩,⟨(R u25 Z1371 25),Z5307,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨Z2167,Z6738,Z2167,Z2167⟩,⟨(R Z3049 u115 115),(R Z7826 u118 118),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z618,Z4769,Z618,Z618⟩,⟨(R u96 Z1560 96),Z5806,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2326,Z6938,Z2326,Z2326⟩,Z3256⟩,⟨⟨Z897,Z4992,Z897,Z897⟩,⟨Z1760,Z6114,Z1760,Z1760⟩,⟨(R u48 Z2461 48),(R Z7132 u118 118),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3514,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z968,Z5063,Z968,Z968⟩,⟨(R u116 Z1863 116),Z6160,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z7401,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z257,Z3712,Z257,Z257⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5240,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u48 Z2039 48),Z6564,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2933 113),(R Z7592 u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z392,Z3883,Z392,Z392⟩,⟨(R u32 Z1431 32),Z5540,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u35 (R u11 Z2204 11) 35),(R Z6801 u118 118),(R u35 (R u11 Z2204 11) 35),(R u35 (R u11 Z2204 11) 35)⟩,Z3119⟩,⟨⟨(R Z666 u69 69),Z4836,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1607 96),Z5883,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2346,Z6993,Z2346,Z2346⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3566,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 Z1019 116),Z5110,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1894 u33 33),Z6338,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u116 Z2670 116),(R Z7448 u118 118),(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨Z293,Z3771,Z293,Z293⟩,⟨(R u96 Z1229 96),Z5261,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2076 112),Z6644,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2984,Z7630,Z2984,Z2984⟩⟩,⟨⟨(R u74 Z500 74),Z4236,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u25 Z1479 25),Z5658,(R u25 Z1479 25),(R u25 Z1479 25)⟩,⟨(R u48 Z2253 48),Z6847,(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R Z3156 u117 117)⟩,⟨⟨(R u74 Z715 74),Z4892,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1650 96),(R Z6010 u118 118),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2385 112),(R Z7030 u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3385⟩⟩,⟨⟨⟨Z159,Z3637,Z159,Z159⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5160,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1948,(R Z6384 u118 118),Z1948,Z1948⟩,⟨Z2738,Z7486,Z2738,Z2738⟩⟩,⟨⟨Z316,Z3832,Z316,Z316⟩,⟨Z1325,Z5287,Z1325,Z1325⟩,⟨Z2135,Z6717,Z2135,Z2135⟩,⟨(R (R Z3020 u51 51) u57 57),Z7768,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u11 (R (R Z533 u3 3) u9 9) 11),Z4732,(R u11 (R (R Z533 u3 3) u9 9) 11),(R u11 (R (R Z533 u3 3) u9 9) 11)⟩,⟨(R u32 Z1532 32),Z5724,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2295,Z6886,Z2295,Z2295⟩,Z3211⟩,⟨⟨(R Z775 u75 75),Z4929,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1730,Z6069,Z1730,Z1730⟩,⟨(R u112 Z2428 112),Z7092,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3434⟩⟩,⟨⟨⟨Z188,Z3670,Z188,Z188⟩,⟨(R Z1147 u118 118),Z5211,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u35 Z1984 35),(R Z6432 u118 118),(R u35 Z1984 35),(R u35 Z1984 35)⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),Z7539,(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩⟩,⟨⟨(R Z349 u69 69),Z3863,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u25 (R u11 Z1376 11) 25),Z5312,(R u25 (R u11 Z1376 11) 25),(R u25 (R u11 Z1376 11) 25)⟩,⟨(R u74 Z2171 74),Z6745,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3055,(R Z7847 u118 118),Z3055,Z3055⟩⟩,⟨⟨Z626,Z4774,Z626,Z626⟩,⟨(R u32 Z1575 32),Z5814,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2330,Z6944,Z2330,Z2330⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5007,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u35 Z1770 35),Z6119,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u48 Z2471 48),Z7145,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨Z35,Z3536,Z35,Z35⟩,⟨(R (R Z985 u81 81) u115 115),Z5067,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨Z1873,Z6294,Z1873,Z1873⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),Z7408,(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117)⟩⟩,⟨⟨Z262,Z3741,Z262,Z262⟩,⟨(R u119 Z1193 119),Z5248,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u48 Z2047 48),Z6603,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2958,Z7605,Z2958,Z2958⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3984,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u96 Z1445 96),Z5583,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2218,Z6808,Z2218,Z2218⟩,(R Z3130 u57 57)⟩,⟨⟨Z671,Z4843,Z671,Z671⟩,⟨(R u32 Z1628 32),Z5954,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2351 48),Z7000,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3595,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 Z1024 116),Z5129,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6344,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u116 Z2674 116),Z7461,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R Z297 u69 69),Z3810,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1241 96),Z5265,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6678 u118 118),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2990,(R Z7743 u118 118),Z2990,Z2990⟩⟩,⟨⟨(R u74 Z504 74),Z4352,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u85 Z1500 85),Z5681,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2260 48),Z6861,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3164⟩,⟨⟨(R u11 Z736 11),Z4909,(R u11 Z736 11),(R u11 Z736 11)⟩,⟨(R u96 Z1654 96),Z6019,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2389 112),Z7072,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3393⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3644,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1095,Z5167,Z1095,Z1095⟩,⟨Z1955,Z6396,Z1955,Z1955⟩,⟨Z2748,Z7493,Z2748,Z2748⟩⟩,⟨⟨(R Z323 u3 3),Z3848,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u74 Z1349 74),Z5292,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2141,Z6724,Z2141,Z2141⟩,⟨Z3032,Z7802,Z3032,Z3032⟩⟩,⟨⟨(R u11 (R (R Z538 u3 3) u9 9) 11),Z4742,(R u11 (R (R Z538 u3 3) u9 9) 11),(R u11 (R (R Z538 u3 3) u9 9) 11)⟩,⟨(R u96 Z1546 96),Z5743,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2308,Z6893,Z2308,Z2308⟩,(R Z3236 u55 55)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4935,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1736 u33 33) u50 50),Z6076,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2432 112),Z7099,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3443⟩⟩,⟨⟨⟨Z192,Z3677,Z192,Z192⟩,⟨(R Z1169 u21 21),Z5224,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R Z2001 u55 55),Z6444,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),Z7545,(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨Z354,Z3869,Z354,Z354⟩,⟨(R (R Z1407 u75 75) u89 89),Z5391,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u74 Z2178 74),Z6780,(R u74 Z2178 74),(R u74 Z2178 74)⟩,(R Z3077 u52 52)⟩,⟨⟨Z633,Z4779,Z633,Z633⟩,⟨(R u32 Z1579 32),Z5837,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2334,Z6951,Z2334,Z2334⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z927,Z5027,Z927,Z927⟩,⟨(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51),Z6131,(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51)⟩,⟨(R u112 Z2475 112),Z7151,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3551,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z990,Z5071,Z990,Z990⟩,⟨Z1880,Z6317,Z1880,Z1880⟩,⟨(R u113 Z2556 113),Z7415,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z268,Z3760,Z268,Z268⟩,⟨(R u32 Z1210 32),Z5252,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2061 112),Z6619,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7611,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z488 74),Z4148,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u96 Z1452 96),Z5603,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2238 u75 75),Z6815,(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3138⟩,⟨⟨(R Z694 u10 10),Z4854,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1642 32),Z5974,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2361 48),Z7014,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3341⟩⟩,⟨⟨⟨(R (R Z139 u75 75) u99 99),Z3616,(R (R Z139 u75 75) u99 99),(R (R Z139 u75 75) u99 99)⟩,⟨Z1029,Z5140,Z1029,Z1029⟩,⟨Z1927,Z6350,Z1927,Z1927⟩,⟨(R u116 (R Z2678 u115 115) 116),Z7467,(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨Z302,Z3816,Z302,Z302⟩,⟨(R u25 Z1255 25),Z5272,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨Z2110,(R Z6686 u118 118),Z2110,Z2110⟩,⟨Z2994,(R Z7749 u118 118),Z2994,Z2994⟩⟩,⟨⟨(R u74 Z508 74),Z4496,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u85 Z1507 85),Z5701,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2274 112),Z6867,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3176⟩,⟨⟨(R u11 Z743 11),Z4915,(R u11 Z743 11),(R u11 Z743 11)⟩,⟨(R u96 Z1658 96),Z6030,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2404 48),Z7079,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3399⟩⟩,⟨⟨⟨Z175,Z3651,Z175,Z175⟩,⟨(R Z1116 u21 21),Z5185,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R Z1971 u118 118),Z6417,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R Z2755 u50 50),Z7499,(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z333,Z3855,Z333,Z333⟩,⟨(R Z1355 u89 89),Z5303,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2159 u10 10),Z6730,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3041,Z7816,Z3041,Z3041⟩⟩,⟨⟨(R u74 Z606 74),Z4757,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1556 96),Z5749,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2314,Z6899,Z2314,Z2314⟩,(R u119 Z3252 119)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4946,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1753,Z6092,Z1753,Z1753⟩,⟨(R u112 Z2436 112),Z7105,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3697,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u85 Z1175 85),Z5229,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u119 Z2017 119),Z6538,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R (R Z2865 u52 52) u55 55),Z7551,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z377,Z3874,Z377,Z377⟩,⟨(R Z1411 u75 75),Z5455,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u74 Z2182 74),(R Z6788 u118 118),(R u74 Z2182 74),(R u74 Z2182 74)⟩,(R u116 Z3087 116)⟩,⟨⟨(R Z640 u9 9),Z4787,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1599 96),Z5859,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2338,Z6958,Z2338,Z2338⟩,Z3318⟩,⟨⟨(R Z934 u81 81),Z5053,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u35 Z1820 35),Z6139,(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u112 Z2479 112),Z7157,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3509,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5060,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u116 Z1858 116),(R Z6151 u118 118),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u112 Z2484 112),Z7171,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z249,Z3706,Z249,Z249⟩,⟨(R u85 Z1186 85),Z5236,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2030,Z6558,Z2030,Z2030⟩,⟨(R u113 Z2924 113),Z7566,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z383,Z3879,Z383,Z383⟩,⟨(R u32 Z1425 32),Z5505,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u35 (R u11 Z2198 11) 35),Z6796,(R u35 (R u11 Z2198 11) 35),(R u35 (R u11 Z2198 11) 35)⟩,Z3108⟩,⟨⟨Z657,Z4820,Z657,Z657⟩,⟨(R u96 Z1604 96),Z5871,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2343,Z6968,Z2343,Z2343⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3560,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1015 u52 52),Z5097,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1891,(R Z6330 u118 118),Z1891,Z1891⟩,⟨(R u116 Z2667 116),Z7422,(R u116 Z2667 116),(R u116 Z2667 116)⟩⟩,⟨⟨Z288,Z3765,Z288,Z288⟩,⟨(R u32 Z1219 32),Z5258,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2071 112),(R Z6634 u118 118),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2979,(R Z7624 u118 118),Z2979,Z2979⟩⟩,⟨⟨(R u74 Z497 74),Z4212,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u25 Z1472 25),Z5645,(R u25 Z1472 25),(R u25 Z1472 25)⟩,⟨(R u48 Z2247 48),(R Z6843 u118 118),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R Z3152 u117 117)⟩,⟨⟨Z705,Z4877,Z705,Z705⟩,⟨(R u96 Z1647 96),Z5998,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2376 112),Z7021,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3372⟩⟩,⟨⟨⟨Z155,Z3632,Z155,Z155⟩,⟨Z1036,Z5146,Z1036,Z1036⟩,⟨Z1937,Z6371,Z1937,Z1937⟩,⟨(R u49 Z2698 49),(R Z7480 u118 118),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z310,Z3829,Z310,Z310⟩,⟨Z1307,Z5282,Z1307,Z1307⟩,⟨Z2131,Z6712,Z2131,Z2131⟩,⟨Z2999,(R Z7761 u118 118),Z2999,Z2999⟩⟩,⟨⟨(R u11 Z519 11),Z4620,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨(R u32 Z1522 32),Z5720,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2286 112),Z6881,(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R Z3206 u118 118)⟩,⟨⟨(R Z772 u75 75),Z4926,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1723,Z6050,Z1723,Z1723⟩,⟨(R u48 Z2409 48),Z7087,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3430⟩⟩,⟨⟨⟨Z185,Z3665,Z185,Z185⟩,⟨(R u85 Z1126 85),Z5198,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R Z1976 u118 118),Z6423,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u119 Z2822 119),Z7528,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z346,Z3860,Z346,Z346⟩,⟨(R u25 (R u11 Z1372 11) 25),Z5308,(R u25 (R u11 Z1372 11) 25),(R u25 (R u11 Z1372 11) 25)⟩,⟨Z2168,Z6740,Z2168,Z2168⟩,⟨(R Z3050 u115 115),Z7830,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z620,Z4770,Z620,Z620⟩,⟨(R u96 Z1561 96),Z5809,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2327,Z6939,Z2327,Z2327⟩,Z3260⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4996,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1761,Z6116,Z1761,Z1761⟩,⟨(R u48 Z2462 48),Z7134,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3515,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z979,Z5064,Z979,Z979⟩,⟨(R u116 Z1864 116),Z6162,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u113 Z2508 113),Z7403,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z258,Z3715,Z258,Z258⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5241,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u48 Z2041 48),Z6566,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2936 113),Z7594,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z403,Z3884,Z403,Z403⟩,⟨(R u32 Z1432 32),Z5541,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u11 Z2205 11),Z6803,(R u11 Z2205 11),(R u11 Z2205 11)⟩,Z3121⟩,⟨⟨(R Z668 u69 69),Z4839,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1608 96),Z5895,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2347,Z6994,Z2347,Z2347⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3589,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1021,Z5125,Z1021,Z1021⟩,⟨(R Z1896 u33 33),Z6339,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R u116 Z2671 116),Z7450,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨(R Z294 u69 69),Z3773,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1232 96),Z5262,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2079,Z6646,Z2079,Z2079⟩,⟨Z2985,Z7631,Z2985,Z2985⟩⟩,⟨⟨(R u74 Z501 74),Z4240,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1482,Z5666,Z1482,Z1482⟩,⟨(R u48 Z2254 48),Z6856,(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R Z3157 u117 117)⟩,⟨⟨Z721,Z4900,Z721,Z721⟩,⟨(R u96 Z1651 96),(R Z6012 u118 118),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2386 112),Z7034,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3388⟩⟩,⟨⟨⟨Z160,Z3639,Z160,Z160⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5162,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1950,Z6390,Z1950,Z1950⟩,⟨Z2742,Z7487,Z2742,Z2742⟩⟩,⟨⟨Z320,Z3842,Z320,Z320⟩,⟨(R Z1333 u10 10),Z5288,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2136,Z6718,Z2136,Z2136⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7798 u118 118),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u11 (R (R Z534 u3 3) u9 9) 11),Z4734,(R u11 (R (R Z534 u3 3) u9 9) 11),(R u11 (R (R Z534 u3 3) u9 9) 11)⟩,⟨(R u32 Z1533 32),Z5727,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2300,Z6887,Z2300,Z2300⟩,(R Z3233 u55 55)⟩,⟨⟨Z777,Z4931,Z777,Z777⟩,⟨(R (R Z1733 u33 33) u50 50),Z6070,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2429 112),Z7093,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3436⟩⟩,⟨⟨⟨Z189,Z3671,Z189,Z189⟩,⟨Z1148,Z5213,Z1148,Z1148⟩,⟨(R u35 Z1988 35),Z6438,(R u35 Z1988 35),(R u35 Z1988 35)⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),(R Z7541 u118 118),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨(R Z350 u69 69),Z3864,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u11 Z1380 11),Z5362,(R u11 Z1380 11),(R u11 Z1380 11)⟩,⟨(R u74 Z2172 74),Z6746,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3056,(R Z7848 u118 118),Z3056,Z3056⟩⟩,⟨⟨Z627,Z4775,Z627,Z627⟩,⟨(R u32 Z1576 32),Z5815,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2331,Z6945,Z2331,Z2331⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z920,Z5012,Z920,Z920⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u51 51),Z6120,(R (R u35 (R Z1786 u33 33) 35) u51 51),(R (R u35 (R Z1786 u33 33) 35) u51 51)⟩,⟨(R u112 Z2472 112),(R Z7147 u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3539,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z986 u81 81) u115 115),Z5068,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨Z1874,Z6298,Z1874,Z1874⟩,⟨(R u116 (R u113 Z2550 113) 116),Z7409,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨Z263,Z3756,Z263,Z263⟩,⟨(R u32 Z1203 32),Z5249,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2048 48),(R Z6610 u118 118),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2959,(R Z7607 u118 118),Z2959,Z2959⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4100,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u96 Z1446 96),Z5586,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2227,Z6810,Z2227,Z2227⟩,(R Z3131 u57 57)⟩,⟨⟨Z680,Z4848,Z680,Z680⟩,⟨(R u32 Z1631 32),Z5956,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2352 48),Z7009,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u116 Z1025 116),Z5132,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6345,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u116 (R Z2675 u115 115) 116),(R Z7463 u118 118),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨(R Z298 u69 69),Z3811,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u96 Z1242 96),Z5266,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6680 u118 118),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2991,Z7745,Z2991,Z2991⟩⟩,⟨⟨(R u74 Z505 74),Z4452,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u85 Z1501 85),Z5692,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2261 48),Z6862,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3165⟩,⟨⟨(R u11 Z737 11),Z4910,(R u11 Z737 11),(R u11 Z737 11)⟩,⟨(R u96 Z1655 96),Z6020,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2390 112),Z7074,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3394⟩⟩,⟨⟨⟨Z172,Z3645,Z172,Z172⟩,⟨Z1108,Z5178,Z1108,Z1108⟩,⟨Z1957,Z6398,Z1957,Z1957⟩,⟨Z2749,Z7494,Z2749,Z2749⟩⟩,⟨⟨(R Z326 u3 3),Z3849,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u74 Z1350 74),Z5293,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2144,(R Z6726 u118 118),Z2144,Z2144⟩,⟨Z3035,(R Z7809 u118 118),Z3035,Z3035⟩⟩,⟨⟨Z565,Z4745,Z565,Z565⟩,⟨(R u96 Z1547 96),Z5744,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2311,Z6894,Z2311,Z2311⟩,(R u119 Z3248 119)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4940,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z6082 u118 118),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2433 112),Z7100,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3445⟩⟩,⟨⟨⟨Z193,Z3679,Z193,Z193⟩,⟨(R (R Z1170 u21 21) u55 55),Z5225,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R u119 Z2006 119),Z6446,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2840,(R Z7547 u118 118),Z2840,Z2840⟩⟩,⟨⟨Z357,Z3870,Z357,Z357⟩,⟨(R Z1408 u89 89),Z5414,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2179,Z6783,Z2179,Z2179⟩,(R Z3078 u52 52)⟩,⟨⟨Z634,Z4780,Z634,Z634⟩,⟨(R u32 Z1580 32),Z5849,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2335,Z6952,Z2335,Z2335⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R Z930 u81 81),Z5028,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),Z6132,(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51)⟩,⟨(R u112 Z2476 112),(R Z7153 u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3553,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z991,Z5072,Z991,Z991⟩,⟨Z1881,Z6318,Z1881,Z1881⟩,⟨(R u113 Z2557 113),Z7416,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z269,Z3761,Z269,Z269⟩,⟨(R u32 Z1212 32),Z5253,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2064 112),Z6620,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7613 u118 118),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z489 74),Z4172,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u96 Z1456 96),Z5606,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R (R Z2239 u75 75) u99 99),Z6816,(R (R Z2239 u75 75) u99 99),(R (R Z2239 u75 75) u99 99)⟩,Z3143⟩,⟨⟨Z695,Z4870,Z695,Z695⟩,⟨(R u96 Z1643 96),Z5978,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2362 48),Z7015,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3351⟩⟩,⟨⟨⟨Z141,Z3617,Z141,Z141⟩,⟨(R u116 Z1030 116),Z5141,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1930,Z6352,Z1930,Z1930⟩,⟨(R u116 (R Z2679 u115 115) 116),(R Z7469 u118 118),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨Z303,Z3817,Z303,Z303⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z5275,(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨Z2112,(R Z6688 u118 118),Z2112,Z2112⟩,⟨Z2995,Z7751,Z2995,Z2995⟩⟩,⟨⟨(R u74 Z509 74),Z4512,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1508,Z5704,Z1508,Z1508⟩,⟨(R u112 Z2275 112),Z6868,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3181⟩,⟨⟨Z748,Z4916,Z748,Z748⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6032,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2405 48),Z7080,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3424⟩⟩,⟨⟨⟨Z176,Z3656,Z176,Z176⟩,⟨(R Z1119 u21 21),Z5186,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1972,Z6418,Z1972,Z1972⟩,⟨(R Z2756 u50 50),Z7500,(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨Z334,Z3856,Z334,Z334⟩,⟨Z1360,Z5304,Z1360,Z1360⟩,⟨(R Z2162 u10 10),Z6733,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3044,Z7817,Z3044,Z3044⟩⟩,⟨⟨(R u74 Z607 74),Z4758,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u96 Z1557 96),Z5785,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2315,Z6900,Z2315,Z2315⟩,Z3253⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4957,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1755,Z6094,Z1755,Z1755⟩,⟨(R u112 Z2437 112),Z7106,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3699,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u85 Z1177 85),Z5230,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2018,Z6539,Z2018,Z2018⟩,⟨(R Z2866 u52 52),(R Z7558 u118 118),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z378,Z3875,Z378,Z378⟩,⟨(R (R Z1412 u75 75) u89 89),Z5459,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2183,Z6790,Z2183,Z2183⟩,(R u116 Z3093 116)⟩,⟨⟨(R Z643 u9 9),Z4789,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1600 96),Z5862,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2339,Z6961,Z2339,Z2339⟩,Z3319⟩,⟨⟨Z936,Z5056,Z936,Z936⟩,⟨(R u35 Z1822 35),Z6140,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u112 Z2480 112),(R Z7164 u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3510,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5061,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1859,(R Z6152 u118 118),Z1859,Z1859⟩,⟨(R u112 Z2485 112),Z7172,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z250,Z3708,Z250,Z250⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5237,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u48 Z2032 48),Z6560,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2927 113),Z7589,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z385,Z3880,Z385,Z385⟩,⟨(R u32 Z1426 32),Z5508,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u35 Z2200 35),Z6798,(R u35 Z2200 35),(R u35 Z2200 35)⟩,Z3109⟩,⟨⟨Z660,Z4821,Z660,Z660⟩,⟨(R u96 Z1605 96),Z5872,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2344,Z6969,Z2344,Z2344⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3561,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1017,Z5104,Z1017,Z1017⟩,⟨(R Z1892 u33 33),(R Z6332 u118 118),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u116 Z2668 116),Z7445,(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨Z289,Z3767,Z289,Z289⟩,⟨(R u32 Z1221 32),Z5259,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2073 112),(R Z6636 u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2982,(R Z7625 u118 118),Z2982,Z2982⟩⟩,⟨⟨(R u74 Z498 74),Z4224,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1476,Z5649,Z1476,Z1476⟩,⟨(R u48 Z2248 48),Z6845,(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R Z3153 u117 117)⟩,⟨⟨Z706,Z4878,Z706,Z706⟩,⟨(R u96 Z1648 96),Z6002,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2377 112),(R Z7028 u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3375⟩⟩,⟨⟨⟨Z156,Z3633,Z156,Z156⟩,⟨(R u85 Z1070 85),Z5147,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1941,Z6374,Z1941,Z1941⟩,⟨(R (R Z2705 u21 21) u55 55),(R Z7481 u118 118),(R (R Z2705 u21 21) u55 55),(R (R Z2705 u21 21) u55 55)⟩⟩,⟨⟨Z314,Z3830,Z314,Z314⟩,⟨(R u25 Z1312 25),Z5284,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨Z2133,Z6713,Z2133,Z2133⟩,⟨Z3005,(R Z7762 u118 118),Z3005,Z3005⟩⟩,⟨⟨(R u11 Z522 11),Z4704,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨(R u32 Z1523 32),Z5722,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2287 112),Z6882,(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R Z3208 u118 118)⟩,⟨⟨(R Z773 u75 75),Z4927,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1725,Z6052,Z1725,Z1725⟩,⟨(R u48 Z2410 48),Z7088,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3432⟩⟩,⟨⟨⟨Z186,Z3666,Z186,Z186⟩,⟨(R u85 Z1127 85),Z5202,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1977,Z6424,Z1977,Z1977⟩,⟨(R u119 Z2823 119),Z7529,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R Z347 u69 69),Z3861,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u25 (R u11 Z1374 11) 25),Z5309,(R u25 (R u11 Z1374 11) 25),(R u25 (R u11 Z1374 11) 25)⟩,⟨(R u74 Z2169 74),Z6741,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R Z3051 u115 115),Z7831,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z621,Z4772,Z621,Z621⟩,⟨(R u32 Z1573 32),Z5810,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2328,(R Z6941 u118 118),Z2328,Z2328⟩,Z3264⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5001,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1762,Z6117,Z1762,Z1762⟩,⟨(R u48 Z2465 48),Z7135,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3528,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z983 u81 81),Z5065,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1866 u99 99),Z6164,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u113 Z2509 113),Z7404,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z260,Z3733,Z260,Z260⟩,⟨Z1191,Z5242,Z1191,Z1191⟩,⟨(R u48 Z2044 48),Z6601,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2942 u89 89),Z7595,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z404,Z3885,Z404,Z404⟩,⟨(R u96 Z1440 96),Z5558,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u35 (R u11 Z2207 11) 35),Z6804,(R u35 (R u11 Z2207 11) 35),(R u35 (R u11 Z2207 11) 35)⟩,Z3125⟩,⟨⟨(R Z669 u69 69),Z4840,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1624,Z5942,Z1624,Z1624⟩,⟨(R u48 Z2349 48),(R Z6996 u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3328⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3593,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u116 Z1022 116),Z5127,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z1897 u33 33),Z6340,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u116 Z2672 116),Z7451,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨(R Z295 u69 69),Z3774,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1235 96),Z5263,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2083,Z6648,Z2083,Z2083⟩,⟨Z2988,Z7632,Z2988,Z2988⟩⟩,⟨⟨(R u74 Z502 74),Z4248,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u25 Z1485 25),Z5671,(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨(R u48 Z2255 48),(R Z6858 u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3158⟩,⟨⟨Z724,Z4903,Z724,Z724⟩,⟨(R u96 Z1652 96),Z6017,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2387 112),Z7068,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3390⟩⟩,⟨⟨⟨Z161,Z3641,Z161,Z161⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5163,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1951,Z6392,Z1951,Z1951⟩,⟨Z2743,Z7488,Z2743,Z2743⟩⟩,⟨⟨(R Z321 u3 3),Z3845,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u74 Z1347 74),Z5289,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2138,Z6721,Z2138,Z2138⟩,⟨(R (R Z3025 u51 51) u57 57),Z7800,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u11 (R (R Z536 u3 3) u9 9) 11),Z4739,(R u11 (R (R Z536 u3 3) u9 9) 11),(R u11 (R (R Z536 u3 3) u9 9) 11)⟩,⟨(R u32 Z1534 32),Z5733,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2302,Z6888,Z2302,Z2302⟩,Z3234⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4932,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1734 u33 33),Z6071,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2430 112),Z7094,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3437⟩⟩,⟨⟨⟨Z190,Z3672,Z190,Z190⟩,⟨Z1154,Z5216,Z1154,Z1154⟩,⟨(R u35 Z1990 35),Z6440,(R u35 Z1990 35),(R u35 Z1990 35)⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),Z7543,(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨(R Z352 u69 69),Z3866,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1395,Z5368,Z1395,Z1395⟩,⟨Z2176,Z6747,Z2176,Z2176⟩,⟨(R Z3074 u52 52),Z7852,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z628,Z4776,Z628,Z628⟩,⟨(R u32 Z1577 32),Z5816,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2332,Z6946,Z2332,Z2332⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z922,Z5015,Z922,Z922⟩,⟨(R u35 (R (R Z1787 u3 3) u33 33) 35),Z6129,(R u35 (R (R Z1787 u3 3) u33 33) 35),(R u35 (R (R Z1787 u3 3) u33 33) 35)⟩,⟨(R u112 Z2473 112),Z7149,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3540,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z988 u81 81) u115 115),Z5069,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨Z1875,Z6300,Z1875,Z1875⟩,⟨(R u116 (R u113 Z2551 113) 116),Z7410,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨Z265,Z3758,Z265,Z265⟩,⟨(R u32 Z1206 32),Z5250,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2050 48),(R Z6612 u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2962,Z7609,Z2962,Z2962⟩⟩,⟨⟨(R u65 Z450 65),Z4104,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1450 96),Z5592,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2236 u99 99),Z6811,(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3132⟩,⟨⟨(R Z692 u10 10),Z4849,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u32 Z1633 32),Z5958,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2359 48),(R Z7011 u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3614,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1027,Z5133,Z1027,Z1027⟩,⟨(R (R Z1923 u69 69) u117 117),Z6346,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u116 (R Z2676 u115 115) 116),Z7465,(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨Z299,Z3813,Z299,Z299⟩,⟨(R u96 Z1244 96),Z5267,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6682 u118 118),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2992,Z7746,Z2992,Z2992⟩⟩,⟨⟨(R u74 Z506 74),Z4480,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1502,Z5696,Z1502,Z1502⟩,⟨(R u112 Z2269 112),(R Z6864 u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3166⟩,⟨⟨Z739,Z4911,Z739,Z739⟩,⟨(R u96 Z1656 96),Z6022,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2402 48),Z7075,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3395⟩⟩,⟨⟨⟨Z173,Z3647,Z173,Z173⟩,⟨Z1113,Z5183,Z1113,Z1113⟩,⟨Z1959,Z6410,Z1959,Z1959⟩,⟨Z2750,(R Z7496 u118 118),Z2750,Z2750⟩⟩,⟨⟨Z331,Z3852,Z331,Z331⟩,⟨(R u74 Z1352 74),Z5298,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2150,Z6728,Z2150,Z2150⟩,⟨Z3037,(R Z7810 u118 118),Z3037,Z3037⟩⟩,⟨⟨(R Z591 u10 10),Z4751,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1548 96),Z5745,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2312,(R Z6896 u118 118),Z2312,Z2312⟩,Z3250⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4942,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1749,(R Z6084 u118 118),Z1749,Z1749⟩,⟨(R u112 Z2434 112),(R Z7102 u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3680,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1172 u21 21) u55 55),Z5226,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨Z2007,Z6448,Z2007,Z2007⟩,⟨(R (R Z2861 u52 52) u55 55),Z7549,(R (R Z2861 u52 52) u55 55),(R (R Z2861 u52 52) u55 55)⟩⟩,⟨⟨Z372,Z3871,Z372,Z372⟩,⟨(R (R Z1409 u75 75) u89 89),Z5417,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u74 Z2180 74),Z6785,(R u74 Z2180 74),(R u74 Z2180 74)⟩,(R u116 Z3080 116)⟩,⟨⟨Z638,Z4781,Z638,Z638⟩,⟨(R u32 Z1581 32),Z5852,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2336,(R Z6954 u118 118),Z2336,Z2336⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z932 u81 81),Z5030,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1818,Z6137,Z1818,Z1818⟩,⟨(R u112 Z2477 112),Z7155,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3555,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z992,Z5077,Z992,Z992⟩,⟨Z1885,Z6319,Z1885,Z1885⟩,⟨(R u113 Z2558 113),(R Z7418 u118 118),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z270,Z3762,Z270,Z270⟩,⟨(R u32 Z1215 32),Z5254,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2065 112),Z6622,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7615,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z491 74),Z4192,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u96 Z1457 96),Z5618,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R (R Z2240 u75 75) u99 99),Z6817,(R (R Z2240 u75 75) u99 99),(R (R Z2240 u75 75) u99 99)⟩,Z3144⟩,⟨⟨(R Z697 u10 10),Z4871,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1644 96),Z5980,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2363 48),(R Z7017 u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3352⟩⟩,⟨⟨⟨Z152,Z3618,Z152,Z152⟩,⟨(R u116 Z1031 116),Z5143,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1931,Z6362,Z1931,Z1931⟩,⟨(R u116 Z2680 116),Z7471,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z304,Z3823,Z304,Z304⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z5277,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨Z2121,Z6702,Z2121,Z2121⟩,⟨Z2996,Z7752,Z2996,Z2996⟩⟩,⟨⟨(R u74 Z510 74),Z4536,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u85 Z1512 85),Z5706,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2279 112),(R Z6875 u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3182⟩,⟨⟨Z764,Z4921,Z764,Z764⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6042,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2406 48),Z7081,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3425⟩⟩,⟨⟨⟨Z177,Z3660,Z177,Z177⟩,⟨(R Z1120 u21 21),Z5189,(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨(R Z1973 u118 118),Z6419,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z2757 u50 50),Z7523,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z335,Z3857,Z335,Z335⟩,⟨(R u25 (R u11 Z1363 11) 25),Z5305,(R u25 (R u11 Z1363 11) 25),(R u25 (R u11 Z1363 11) 25)⟩,⟨Z2164,Z6734,Z2164,Z2164⟩,⟨(R Z3046 u115 115),(R Z7824 u118 118),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z611,Z4759,Z611,Z611⟩,⟨(R u96 Z1558 96),Z5788,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2317,Z6932,Z2317,Z2317⟩,(R u119 Z3254 119)⟩,⟨⟨Z883,Z4970,Z883,Z883⟩,⟨Z1756,Z6098,Z1756,Z1756⟩,⟨(R u48 Z2457 48),Z7129,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3701,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5231,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u119 Z2019 119),Z6542,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 (R u116 Z2872 116) 119),(R Z7559 u118 118),(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨Z379,Z3876,Z379,Z379⟩,⟨(R u32 Z1419 32),Z5476,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2189,Z6791,Z2189,Z2189⟩,Z3101⟩,⟨⟨(R Z644 u9 9),Z4793,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1601 96),Z5865,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2340,Z6963,Z2340,Z2340⟩,Z3320⟩,⟨⟨Z941,Z5057,Z941,Z941⟩,⟨(R Z1844 u52 52),Z6142,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2481 112),(R Z7165 u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3503⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43097 ok43097)
