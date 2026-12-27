import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s13376 : Store4 := (node (node (node (node (node (lf 1138823) (lf 185823237144659) (lf 84665750994952) (lf 129753513033766)) (node (lf 1269787) (lf 7315742795) (lf 76969169551372) (lf 1062964968028782642)) (node (lf 11879653521) (lf 1130536563082215610) (lf 82466727706644) (lf 11879653521)) (node (lf 112163609419970) (lf 3211639) (lf 84672461881366) (lf 112163609419970))) (node (node (lf 11208417415) (lf 16376307908) (lf 1125991174495322120) (lf 111063828348996)) (node (lf 105014031999119) (lf 13503584177088541573198) (lf 111060070252556) (lf 105014031999119)) (node (lf 101717107859607) (lf 3244315) (lf 84669777526804) (lf 101717107859607)) (node (lf 40136939708425) (lf 107760797122568) (lf 134150485868566) (lf 40136939708425))) (node (node (lf 918828891648401546) (lf 67626072629275) (lf 127550328553480) (lf 115462277578826)) (node (lf 127005875364007) (lf 1675405039931916340) (lf 7453160223793056235534) (lf 127005875364007)) (node (lf 12416524441) (lf 3260743) (lf 13288128532) (lf 12416524441)) (node (lf 8634058123378647646346) (lf 747675606019325960) (lf 9076707893861119770646) (lf 8634058123378647646346))) (node (node (lf 14161240211) (lf 16577781959) (lf 1044950569250865160) (lf 135255500439656)) (node (lf 11879686285) (lf 1112522164304265398) (lf 909805195020877838) (lf 11879686285)) (node (lf 12819226783) (lf 3162467) (lf 137447141163028) (lf 12819226783)) (node (lf 61028197556239) (lf 127550328307720) (lf 108861986488346) (lf 61028197556239)))) (node (node (node (lf 1597587) (lf 118211795902611) (lf 1044919782924828680) (lf 882796793812254758)) (node (lf 120407060603027) (lf 16846266603) (lf 76973196083212) (lf 135247849963570)) (node (lf 168229171789875) (lf 3219847) (lf 1044917583901540372) (lf 168229171789875)) (node (lf 1468220762757857351) (lf 3187075) (lf 9002704744784033169430) (lf 1468220762757857351))) (node (node (lf 4899151881) (lf 65426781003799) (lf 13556596744) (lf 13154238532)) (node (lf 104464276177038) (lf 132507057856689) (lf 137448349712396) (lf 104464276177038)) (node (lf 135801968320663) (lf 3227943) (lf 882796790993436692) (lf 135801968320663)) (node (lf 128106595147973) (lf 747674506507681800) (lf 1062931982679687190) (lf 128106595147973))) (node (node (lf 43433863667727) (lf 137453652033690) (lf 135247849472008) (lf 134153975529546)) (node (lf 1035927981128999046) (lf 136355885498548) (lf 9224119712466432475150) (lf 1035927981128999046)) (node (lf 67623924949019) (lf 3244363) (lf 15838576660) (lf 67623924949019)) (node (lf 59928551710733) (lf 891790796242665480) (lf 9002956946363166375958) (lf 59928551710733))) (node (node (lf 47832447000599) (lf 1621361844068098088) (lf 6124958620587021942796) (lf 137454792163436)) (node (lf 15906218125) (lf 136905775554745) (lf 7453367389375915655182) (lf 15906218125)) (node (lf 1564849) (lf 3309923) (lf 1107993268392067092) (lf 1564849)) (node (lf 113813078204559) (lf 137447140917256) (lf 134150754304026) (lf 113813078204559)))) (node (node (node (lf 565257) (lf 64327135158341) (lf 91262820859912) (lf 14093533234)) (node (lf 15944730714125) (lf 13429734148749316948012) (lf 6124994649384040972300) (lf 9003056050843736145988)) (node (lf 16443187381) (lf 3211535) (lf 1107967979624251412) (lf 16443187381)) (node (lf 118210990497927) (lf 3416479) (lf 10066739222) (lf 118210990497927))) (node (node (lf 13624254603) (lf 135804116164759) (lf 901128) (lf 111063962566726)) (node (lf 1474728) (lf 16443662547) (lf 747675606019375118) (lf 1474728)) (node (lf 3825639449) (lf 3195187) (lf 1044926379994693652) (lf 3825639449)) (node (lf 1663051) (lf 945832893064773640) (lf 1125982378402398230) (lf 1663051))) (node (node (lf 7600842263877932630150) (lf 2900074) (lf 1044942872669356040) (lf 129756465823826)) (node (lf 11879653543) (lf 66528440148023) (lf 111060204470286) (lf 11879653543)) (node (lf 12685107373) (lf 3195219) (lf 16778215444) (lf 12685107373)) (node (lf 130305886871693) (lf 1107963581577674760) (lf 1107967979624972310) (lf 130305886871693))) (node (node (lf 6715326495144419672198) (lf 1117024664621465800) (lf 7305550241306580729868) (lf 135256305746036)) (node (lf 97318524477583) (lf 136905574121656) (lf 8560199055398266290190) (lf 97318524477583)) (node (lf 104466222612656) (lf 3342697) (lf 1062960569982205972) (lf 104466222612656)) (node (lf 1974479) (lf 882787994900283400) (lf 8707809043382299934746) (lf 1974479)))) (node (node (node (lf 1170973287853948936) (lf 102762974726248130400518164) (lf 945847186716147720) (lf 16375513138)) (node (lf 17044242358287) (lf 131957302050988) (lf 7231871351402665394188) (lf 1062958371093446726)) (node (lf 30239992635415) (lf 3277079) (lf 882790193923571732) (lf 30239992635415)) (node (lf 8486466154191170060422) (lf 1116992771468492854) (lf 115458787917846) (lf 8486466154191170060422))) (node (node (lf 909811796654784651) (lf 1794139) (lf 107756703334408) (lf 13288456262)) (node (lf 161631833489447) (lf 2007157) (lf 909805195020632078) (lf 161631833489447)) (node (lf 16711622839) (lf 3350935) (lf 1107976775717404692) (lf 16711622839)) (node (lf 1486246157188972619) (lf 1107962482066030600) (lf 9002902903167637831702) (lf 1486246157188972619))) (node (node (lf 97316511015053) (lf 133056612319426) (lf 1107993268392067080) (lf 137453047332946)) (node (lf 15637815465) (lf 136905775308983) (lf 9530359822) (lf 15637815465)) (node (lf 12819325111) (lf 3342675) (lf 127550328553492) (lf 12819325111)) (node (lf 130305886822541) (lf 3355607048) (lf 91269800181786) (lf 130305886822541))) (node (node (lf 13745439023113) (lf 1117024664621220008) (lf 639588120282644492) (lf 107759522054194)) (node (lf 11879702697) (lf 13946306040904549089338) (lf 1107963581578461198) (lf 11879702697)) (node (lf 1728707) (lf 3285391) (lf 1062964968028782612) (lf 1728707)) (node (lf 1679505) (lf 1098960780235292680) (lf 11140481062) (lf 1679505))))) (node (node (node (node (lf 1204359) (lf 185823505580115) (lf 882790193923571720) (lf 11140972582)) (node (lf 1270064576834273307) (lf 8255299691) (lf 882782497342128140) (lf 115456103563314)) (node (lf 16174686377) (lf 1130536563082215610) (lf 882787994900283412) (lf 16174686377)) (node (lf 116561655931074) (lf 3252619) (lf 7231817313704694988822) (lf 116561655931074))) (node (node (lf 13355901063) (lf 1761367) (lf 409608) (lf 115461874925636)) (node (lf 87421510402190) (lf 13503521126143666798638) (lf 127552744914956) (lf 87421510402190)) (node (lf 135802102669479) (lf 3277083) (lf 1107970178647539732) (lf 135802102669479)) (node (lf 57729259986953) (lf 639588113840177160) (lf 135249997512726) (lf 57729259986953))) (node (node (lf 918828892453707914) (lf 138003407855819) (lf 129749620244488) (lf 127556905664586)) (node (lf 819750800968704134) (lf 1675407238955171892) (lf 84671925010446) (lf 819750800968704134)) (node (lf 16711622825) (lf 3293511) (lf 13556596756) (lf 16711622825)) (node (lf 8634058124478159274122) (lf 9529573384) (lf 8560235088593331830806) (lf 8634058124478159274122))) (node (node (lf 3556974613) (lf 16577781927) (lf 115456103563272) (lf 15838593132)) (node (lf 15906250925) (lf 2039929) (lf 1044913185855258638) (lf 15906250925)) (node (lf 860289795624386718) (lf 3195235) (lf 909834881834975252) (lf 860289795624386718)) (node (lf 61028197523471) (lf 7382138888) (lf 127553684439066) (lf 61028197523471)))) (node (node (node (lf 106662426919046) (lf 8929188018558074372242) (lf 84669777526792) (lf 13153894450)) (node (lf 8043492070650799079562) (lf 15906726091) (lf 1098955282677137420) (lf 137447141654578)) (node (lf 168229171806259) (lf 3252619) (lf 1062931982679457812) (lf 168229171806259)) (node (lf 179225630408775) (lf 3219847) (lf 9076491721079005593622) (lf 179225630408775))) (node (node (lf 40134926082057) (lf 65426780905495) (lf 14093533192) (lf 134153572876356)) (node (lf 270361) (lf 132506990739632) (lf 9076680866765797359628) (lf 270361)) (node (lf 1107989974287310998) (lf 3309863) (lf 891803990382395412) (lf 1107989974287310998)) (node (lf 15638012103) (lf 9395339272) (lf 82470754467862) (lf 15638012103))) (node (node (lf 1216014783430770703) (lf 6241869909) (lf 137447141163016) (lf 135253487173706)) (node (lf 1035927981531652230) (lf 134706416484532) (lf 9529868302) (lf 1035927981531652230)) (node (lf 137451571470490) (lf 3260747) (lf 901140) (lf 137451571470490)) (node (lf 13758980293) (lf 945833992576417800) (lf 9076843001849941131286) (lf 13758980293))) (node (node (lf 1252047977422454807) (lf 1621357445551554600) (lf 78074720927756) (lf 16375513198)) (node (lf 1062952877965025420) (lf 136905775456441) (lf 8560172033800502018062) (lf 1062952877965025420)) (node (lf 1548473) (lf 3342691) (lf 1126007667169984532) (lf 1548473)) (node (lf 113813011087502) (lf 747680004065902600) (lf 135250265948186) (lf 113813011087502)))) (node (node (node (lf 172045) (lf 46734814781461) (lf 882796790993436680) (lf 15570108466)) (node (lf 12617752730) (lf 13429788191944845393964) (lf 82472767504396) (lf 9224434994127162933316)) (node (lf 16443220149) (lf 3244303) (lf 1125982378402168852) (lf 16443220149)) (node (lf 8486466157489772093634) (lf 927851487487967304) (lf 107762206408726) (lf 8486466157489772093634))) (node (node (lf 10403045515) (lf 1108003719927611542) (lf 16375513096) (lf 115462009143366)) (node (lf 1474732) (lf 16846348531) (lf 9529622542) (lf 1474732)) (node (lf 12416639157) (lf 3277107) (lf 1062940778772611092) (lf 12416639157)) (node (lf 12175328519692063703115) (lf 1044912086343319560) (lf 7748515298953851863062) (lf 12175328519692063703115))) (node (node (lf 7600842271574581174410) (lf 1925351) (lf 1062957271447273480) (lf 14093762642)) (node (lf 12416524455) (lf 1684415537923154006) (lf 115458251046926) (lf 12416524455)) (node (lf 12685058221) (lf 3227987) (lf 107756703334420) (lf 12685058221)) (node (lf 15906480325) (lf 1125977980355592200) (lf 1125982378402889750) (lf 15906480325))) (node (node (lf 7895918115861830975622) (lf 1117024664621465768) (lf 7453124193896525578252) (lf 137455329034356)) (node (lf 105015105872015) (lf 2056315) (lf 8560235084195285319694) (lf 105015105872015)) (node (lf 1614019) (lf 3178861) (lf 111058056986644) (lf 1614019)) (node (lf 1695889) (lf 909809593067159560) (lf 945840591525789722) (lf 1695889)))) (node (node (node (lf 10134610055) (lf 134704470319301) (lf 91266847391752) (lf 16509747250)) (node (lf 87421577519247) (lf 130307833036972) (lf 9395650572) (lf 1062960570116702282)) (node (lf 65424633258023) (lf 3293463) (lf 891797393312530452) (lf 65424633258023)) (node (lf 8486466157489704943750) (lf 963880279876485192) (lf 127553416003606) (lf 8486466157489704943750))) (node (node (lf 1155085) (lf 67626072694859) (lf 108856349179912) (lf 134153707094086)) (node (lf 161631833538599) (lf 66528305913909) (lf 78072707710990) (lf 161631833538599)) (node (lf 12416622761) (lf 3162439) (lf 1125991174495322132) (lf 12416622761)) (node (lf 129207314784459) (lf 1125976880843948040) (lf 8560199059796312801302) (lf 129207314784459))) (node (node (lf 9731956877) (lf 16577798375) (lf 1126007667169984520) (lf 129757942218856)) (node (lf 15637881001) (lf 1117028513516142806) (lf 134149948997646) (lf 15637881001)) (node (lf 12819325087) (lf 3391829) (lf 7382384660) (lf 12819325087)) (node (lf 1695823) (lf 107756703088648) (lf 9076545766473557393434) (lf 1695823))) (node (node (lf 84628054252200188107194376) (lf 1925227) (lf 9076437672385918910476) (lf 1107993268392067122)) (node (lf 16174686383) (lf 138004951548122) (lf 693636807732150292) (lf 16174686383)) (node (lf 1613893) (lf 3309935) (lf 115456103563284) (lf 1613893)) (node (lf 1974473) (lf 1107967979624251400) (lf 107763280150566) (lf 1974473))))) (node (node (node (node (lf 1597575) (lf 185823505596499) (lf 909811792090447880) (lf 135251071254566)) (node (lf 1270064576834289691) (lf 7449960523) (lf 945832893064839180) (lf 1098993765584617522)) (node (lf 32439284441139) (lf 68727732084845) (lf 891795194289242132) (lf 32439284441139)) (node (lf 116561924366530) (lf 3277175) (lf 8707556839604143472662) (lf 116561924366530))) (node (node (lf 13356032135) (lf 65426781003847) (lf 13153894408) (lf 127556503011396)) (node (lf 104464276209814) (lf 13503584176538449985582) (lf 9396142092) (lf 104464276209814)) (node (lf 105015642742935) (lf 3293467) (lf 11140382740) (lf 105015642742935)) (node (lf 57729259970569) (lf 76967156219912) (lf 137449020801046) (lf 57729259970569))) (node (node (lf 918828892453732493) (lf 120410684874907) (lf 7382384648) (lf 129755928952906)) (node (lf 1035927981531660455) (lf 136905641074869) (lf 747675606824828942) (lf 1035927981531660455)) (node (lf 16711622809) (lf 3342663) (lf 14093533204) (lf 16711622809)) (node (lf 1679437) (lf 78068681129992) (lf 8707809041183276679190) (lf 1679437))) (node (node (lf 46732801155093) (lf 15503777959) (lf 1126029657402867720) (lf 134156257230956)) (node (lf 12684992653) (lf 66528440393833) (lf 1107963581577969678) (lf 12684992653)) (node (lf 1564861) (lf 3228003) (lf 1044942872669356052) (lf 1564861)) (node (lf 13893197967) (lf 134148203380744) (lf 129752707727386) (lf 13893197967)))) (node (node (node (lf 106505) (lf 8929206034056095482002) (lf 1107970178647539720) (lf 13288128562)) (node (lf 8043618171440365453450) (lf 16846250187) (lf 1107962482066096140) (lf 1108019656671526962)) (node (lf 1482805) (lf 3350935) (lf 82470754238484) (lf 1482805)) (node (lf 179226167279687) (lf 3244411) (lf 91269531746326) (lf 179226167279687))) (node (node (lf 9597722763) (lf 135804116164807) (lf 15570108424) (lf 135253084520516)) (node (lf 12148121769) (lf 16577896691) (lf 9224254819355742208012) (lf 12148121769)) (node (lf 1107986675685179542) (lf 3326247) (lf 909818389160312852) (lf 1107986675685179542)) (node (lf 15638012101) (lf 76969169485832) (lf 1098960780235522070) (lf 15638012101))) (node (node (lf 96217938911371) (lf 6376087631) (lf 891820483057057800) (lf 137452510462026)) (node (lf 1384489) (lf 2023543) (lf 107761669537806) (lf 1384489)) (node (lf 137451705688218) (lf 3293515) (lf 16375513108) (lf 137451705688218)) (node (lf 130305886871749) (lf 1044913185854963720) (lf 9003074039953478221846) (lf 130305886871749))) (node (node (lf 1252047979033067543) (lf 1621361843598065704) (lf 639588116256112652) (lf 16509747310)) (node (lf 1433647) (lf 136905708437736) (lf 882783599672721422) (lf 1433647)) (node (lf 1548465) (lf 3178857) (lf 108859033698324) (lf 1548465)) (node (lf 1695949) (lf 10066509832) (lf 137449289236506) (lf 1695949)))) (node (node (node (lf 565261) (lf 64327135158293) (lf 891803990382395400) (lf 15838576690)) (node (lf 12617752716) (lf 132507057627309) (lf 7453160222693544607756) (lf 8707773038774536716358)) (node (lf 134153036562613) (lf 3293455) (lf 10334978068) (lf 134153036562613)) (node (lf 7896134315035445444742) (lf 8855274908481676066840) (lf 108861718052886) (lf 7896134315035445444742))) (node (node (lf 13624270987) (lf 5973385289) (lf 16509747208) (lf 127556637229126)) (node (lf 1368103) (lf 16577880275) (lf 78068681179150) (lf 1368103)) (node (lf 12416639145) (lf 3309875) (lf 91266847391764) (lf 12416639145)) (node (lf 1486246156383649867) (lf 76973196017672) (lf 7453376400973216923670) (lf 1486246156383649867))) (node (node (lf 7600842271574581174406) (lf 1990887) (lf 107759522054152) (lf 134154512400466)) (node (lf 15637749927) (lf 1684412239320891446) (lf 127552879132686) (lf 15637749927)) (node (lf 12685058205) (lf 3277139) (lf 108856349179924) (lf 12685058205)) (node (lf 13758931085) (lf 91262015406088) (lf 9076897045045469675542) (lf 13758931085))) (node (node (lf 7896026202252887867526) (lf 1080992019110232232) (lf 7748272099076415275020) (lf 137455463252086)) (node (lf 104465417232526) (lf 69827243499579) (lf 945833994456023054) (lf 104465417232526)) (node (lf 1630403) (lf 3211631) (lf 1107996566926999572) (lf 1630403)) (node (lf 1679561) (lf 945838390622994440) (lf 9002956948562189631514) (lf 1679561)))) (node (node (node (lf 11208351879) (lf 14295908548) (lf 1098969576328445960) (lf 16778215474)) (node (lf 105014032031895) (lf 131957301805228) (lf 107761535320076) (lf 9224434997425697816650)) (node (lf 65424633258007) (lf 3326231) (lf 909811792090447892) (lf 65424633258007)) (node (lf 1646665) (lf 1117024657305698416) (lf 129752439291926) (lf 1646665))) (node (node (lf 774704907479523466) (lf 50033349713947) (lf 111055640870920) (lf 135253218738246)) (node (lf 127005875314855) (lf 1675407239156768852) (lf 1098956382188765198) (lf 127005875314855)) (node (lf 12416622745) (lf 3211591) (lf 409620) (lf 12416622745)) (node (lf 8043708269824413548682) (lf 78066667864072) (lf 8707773012386257649686) (lf 8043708269824413548682))) (node (node (lf 10403111059) (lf 15638257863) (lf 945866977925742600) (lf 15570157672)) (node (lf 1044936280432255142) (lf 1117028513516142774) (lf 135249460641806) (lf 1044936280432255142)) (node (lf 12819292335) (lf 3318163) (lf 134148203626516) (lf 12819292335)) (node (lf 61028197556295) (lf 108856348934152) (lf 10335174682) (lf 61028197556295))) (node (node (lf 12349284502) (lf 7449976939) (lf 747674506507747340) (lf 945864778902454322)) (node (lf 11879686313) (lf 138004951417018) (lf 747680004065902612) (lf 11879686313)) (node (lf 5167980613) (lf 3178869) (lf 127550731649044) (lf 5167980613)) (node (lf 1646737) (lf 1125982378402168840) (lf 108862791794726) (lf 1646737))))) (node (node (node (node (lf 1204363) (lf 120410953392339) (lf 945840589646282760) (lf 137450094542886)) (node (lf 120407194837147) (lf 8255266891) (lf 1044912086343385100) (lf 1108013059601662002)) (node (lf 168228903354419) (lf 69827243729007) (lf 909809593067159572) (lf 168228903354419)) (node (lf 1630279) (lf 3342711) (lf 693636813369327638) (lf 1630279))) (node (node (lf 891803995751956615) (lf 47834326425623) (lf 13288128520) (lf 129755526299716)) (node (lf 104464276209806) (lf 62129856946281) (lf 135249326424076) (lf 104464276209806)) (node (lf 135802505322663) (lf 3211559) (lf 91262820859924) (lf 135802505322663)) (node (lf 13490512069) (lf 693631310173929480) (lf 1044917583901769750) (lf 13490512069))) (node (node (lf 1171471) (lf 138003407855771) (lf 134148203626504) (lf 13556891722)) (node (lf 1035923583082487942) (lf 136355885498580) (lf 9076545759876487626766) (lf 1035923583082487942)) (node (lf 1531963) (lf 3195211) (lf 15570108436) (lf 1531963)) (node (lf 59928551710789) (lf 882783596853706760) (lf 945838392502534166) (lf 59928551710789))) (node (node (lf 1237015) (lf 1621361844068098120) (lf 639588114242846732) (lf 135255768875116)) (node (lf 15906349229) (lf 136905775554793) (lf 7305793436785970806798) (lf 15906349229)) (node (lf 1564857) (lf 3260771) (lf 107759522054164) (lf 1564857)) (node (lf 13893165199) (lf 135247849226248) (lf 10335666202) (lf 13893165199)))) (node (node (node (lf 172041) (lf 1744981) (lf 11140382728) (lf 13556596786)) (node (lf 8043618172539877081226) (lf 137454793089226) (lf 1125976880844013580) (lf 891820485741428804)) (node (lf 64324987412501) (lf 3391749) (lf 1098960780235292692) (lf 64324987412501)) (node (lf 179226167328839) (lf 3277179) (lf 9224119716864478986262) (lf 179226167328839))) (node (node (lf 10403029131) (lf 118211661586583) (lf 15838576648) (lf 137452107808836)) (node (lf 1409192) (lf 16846332147) (lf 675618010907705358) (lf 1409192)) (node (lf 1107989974220062870) (lf 3162419) (lf 945847186716147732) (lf 1107989974220062870)) (node (lf 127556839325892) (lf 882782497342062600) (lf 1107967979624480790) (lf 127556839325892))) (node (node (lf 7600770206283894702214) (lf 12987084340327049003040) (lf 909834881834975240) (lf 127557442535506)) (node (lf 57727112241161) (lf 69827109511255) (lf 108861181181966) (lf 57727112241161)) (node (lf 12685107381) (lf 3342667) (lf 16509747220) (lf 12685107381)) (node (lf 112713566560397) (lf 1098956382188716040) (lf 9224434968838395494422) (lf 112713566560397))) (node (node (lf 1252047979033116695) (lf 136904835670185) (lf 7231763265011608305676) (lf 16778215534)) (node (lf 61026049777679) (lf 136905708437688) (lf 9076680867865308987406) (lf 61026049777679)) (node (lf 1515697) (lf 3211625) (lf 945866977925742612) (lf 1515697)) (node (lf 1695945) (lf 82466727706632) (lf 7748515301152875118618) (lf 1695945)))) (node (node (node (lf 565269) (lf 64327135043605) (lf 909818389160312840) (lf 901170)) (node (lf 1302559) (lf 131957302051020) (lf 91268860657676) (lf 909835983762571334)) (node (lf 1499191) (lf 3211543) (lf 84665750994964) (lf 1499191)) (node (lf 8486430125394151096454) (lf 7896107283534492270646) (lf 111060741341206) (lf 8486430125394151096454))) (node (node (lf 13624369291) (lf 5973286937) (lf 16778215432) (lf 129755660517446)) (node (lf 161631296618535) (lf 16846315731) (lf 882783596853755918) (lf 161631296618535)) (node (lf 12416639129) (lf 3326259) (lf 1098969576328445972) (lf 12416639129)) (node (lf 1486246157188956235) (lf 1098955282677071880) (lf 7748524306153106620438) (lf 1486246157188956235))) (node (node (lf 7600842271574514024582) (lf 1990891) (lf 1098986069003108360) (lf 135254024044626)) (node (lf 128105521160359) (lf 1684415537855774774) (lf 129751902421006) (lf 128105521160359)) (node (lf 12684992669) (lf 3293523) (lf 111055640870932) (lf 12684992669)) (node (lf 15906480269) (lf 163848) (lf 9224470997635414523926) (lf 15906480269))) (node (node (lf 7896026205551422750854) (lf 1117020816129196200) (lf 8559928838321111941132) (lf 891820483057057842)) (node (lf 11879702701) (lf 13946306041455445884986) (lf 1044913186258354190) (lf 11879702701)) (node (lf 1663171) (lf 3244399) (lf 1044950569250865172) (lf 1663171)) (node (lf 1974477) (lf 1044917583901540360) (lf 9076843004048964386842) (lf 1974477)))) (node (node (node (lf 13355835527) (lf 16376307922) (lf 1107976775717404680) (lf 108864805060676)) (node (lf 105014032031887) (lf 69826572574799) (lf 108861046964236) (lf 1126029657402884204)) (node (lf 65424633159703) (lf 3408153) (lf 1044919782924828692) (lf 65424633159703)) (node (lf 57729259987013) (lf 107756703195144) (lf 10067230742) (lf 57729259987013))) (node (node (lf 918820095555379338) (lf 67626072694811) (lf 115454224252936) (lf 137452242026566)) (node (lf 100617059360903) (lf 1675407239156768820) (lf 82472901722126) (lf 100617059360903)) (node (lf 16711622837) (lf 3227975) (lf 13153894420) (lf 16711622837)) (node (lf 8634004080183119200394) (lf 675618010907656200) (lf 909809595483504662) (lf 8634004080183119200394))) (node (node (lf 14161207443) (lf 15638257831) (lf 1107996566926999560) (lf 134155988795496)) (node (lf 1417261) (lf 9150697582724241866934) (lf 137448483930126) (lf 1417261)) (node (lf 12819292319) (lf 3408225) (lf 135247849472020) (lf 12819292319)) (node (lf 43435743043599) (lf 115454224007176) (lf 107762474844186) (lf 43435743043599))) (node (node (lf 1507481) (lf 8255283307) (lf 9395404812) (lf 1044950569250865202)) (node (lf 16174686381) (lf 138004414546106) (lf 10066509844) (lf 16174686381)) (node (lf 954875284611965122) (lf 3277173) (lf 6125012669280108625942) (lf 954875284611965122)) (node (lf 1728595) (lf 10334978056) (lf 127554489745446) (lf 1728595))))))
set_option maxRecDepth 524288 in
private def p13376 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1bf23f2c22f04191f8e11e82028f83009406442d38f820b4a3f0c021018d1f7e36886cc862b0c5402547dd8062002a3edc031039e06fa3ecc1df0d511da614087688faf0db41b147d5844a0e2a3e9c0250331105608e84148ee703bc37242d3860e0b4a149c77305251f461b4836086b700741ad4371861a0dc23cac0cd0f291f3e3a1818e8f9b0b9416947cb8686062a3e4c21107151f1e07780b68f8b007c38047c3847608123e0c3850d891efe36181068f7b0d8c1b6826c8f77077414286a88f730a2c01881d1037d1ede14581be8f6b055c07547b3828201fa3d8c2a70ee60a423d7c2e504d1120600b84808f5b005c2aa41b583ba06d22acc559001e1102230c00f08c11eae1538267059e0a821fbc509001e0fda3c0c7810f1f1e3c22a47a98ab6003c22247a7830a083c16147a5848e01843b7474b81be1d2a3d1c16d02de04523d0c11d02151c4e0bc87128e0305e4380479f827a04cc05380708f3b054c07b81708f370b9413647998236041a15fc2e5057d1e5e0fd81f703011e5608680b08f271b1419983630d461e4608d876b817203343b5412f86ca09441a48343025d1e3e00785668e77089439d478d8a6a003c20d476b8ed602c23c2c25f0f091e2e276801709751d7e114875e8f1308940c6478783e2065a3c2c0d5018d1e0e007857a8f03005c00883e28eff036c08880b086ff0d94128834906fd12c61e0800f09611cae0ee872a86ff0d0c1bf477d82720bba3bdc05f0a1104be0ef837e825b04bc0b3812c86ff0dfc0c54779823a1af23bbc0cf0171050e0a182ee8eeb06a40c0477386e60d823b8c21b03091dbe15b820c8243097c090476d83be1c8a090c0d7024203223b5c10d020d1da60ee86c08ecf04ac0624765854e09aa3b1c21504011c1e11e87068ec3083c101475f823e01ba17fc1a7032d0bf617f825705f91d7638286a08eb707b40c0475983ba06223abc11f01751cee382873b0306083c1c547558e0a06320e3c1c70d811d4e0ce868f841e060a2b6c68f002e15b23a8c1a303191d3e101874d838a083c0c2474b819a02ba3a4c2e505810e2e1c582508e8f06040c2819d041e1d160c68743867a08021a7c34f03691d0608880d301611cfe083806504011cf608781068e7706740c647398446076c0cd470783721bac1ae46b1842a043c38346af833a076c0cb452b85ca10561b1838105a905460a880ea872314ac007841487170d5c10043898d6206d2019c0330d5d0dfe0da837d833a07140c0433982ea0ce21bcc1c903690d7611e82048673008c38640ab83be063a03dc0ab00f50cde19c8336863b0ce418e432586ba0c9218dc35d063500661c8801886df0de41bf432386f20c8a1b6c38b06dd0da61c4837c861f0e241b6425186d2094200cc30f00311cde0b986ac8e3b0a0c38e471582ee1c520c0c173030106fe0bb81be830b05cc0c2420b82f2082a0bfc17302fd06660ba8198832b05d40ca419782ea065a106c1790419070e0bb81c2837b05dc0de41c182ee070239ac23d03711cce143827f0c891c7613e86688d4b00cc38e437784a21a941bb42a585060a92355c2270d551cc615b82588e5f0a1c365472d822e088c38d431586ba0c52395c22b031d1ca611f8204870b0de41c2438f86f20e3a35cc2850d711c9e13e86c48e4b08e4102438d867e0e0e1c1837686170a1c12081b885f30be4185838c8e4308fc390409b8036026a391c343031d026e02e809b00ed1abe02e86ae8e430d9c102471f8da202e2152c30705491c7600d809b00ad0dd61c583748e371b8405d436b86d6094238cc223031d1c5e06f80ae8d530944354818a8e2b00c40de432d865a02e2389c061005d1c46156825b04b11c3e15682588e1b0174017c02f00151c0e01a87028e170b5c198838187160e02384c1490d791c1e10086cf020d1c16354825086c30d8412846c184a21b040da4703803a002a36fc03700150cb619686df03191c06030835b8066002a0cdc1750335093e01780408433093c1ad82188dff03dc07546fd854e0a8a0c1c17303050d7e08c853886b70d7c1c8835a862f0e2c18b432187060c8237dc1490c151be6144829a8def0acc12c46f584be0962379c28904b11bc600785248daf1b5c18b46ef85021522376c26504b10c46188838b068d0c9e36b83268dd70d241a946e9801a003c240447f801e003423f431380960ca41c183128dcf003c2a5419382ea064a1b9c38906e51b9636880b686c70d8c12846e384c20b7a18cc37906310d0e1ae8342861b0c3419646e1865a063c36fc30d06891b76117802300ed0c2618480ba8db70cf40c746d9831e081419ec33d0daf0e2c1a8434987060d22048c177039e0612041c09101050d5e1ae835686cf0d9c12846d584a2080c1b3c36706ab0de41aa46d3835209c2368c251064e0e2c1b146cf86ae0d7419a46cd81de02ea365c11b0d7b094435e810a86130c9c184833102151b26083833106120c9c05c46c78236042a362c36704a11b0e35e82508d831a941a446bf821e094408486bd86ce0cce1bc83328d77071435b46b58d6a06e235cc25103ba0da40dc834d86ba0d3235bc1b70d6b0c2c1a446b3822e02ea358c6a7068d1abe00d800a8d5b00b400546ab84a2063c354c3630d4f0e2c19e430b86160d961b282508d4b0e0c1b246a387160c9a350c1dd031d) (ReplayFast.packedGroup 6 0x57c03a80a28dbf05dc36f47b581fa1ed2441c155012905660998158910304a401080c890ff0084038487d827a01c243dc2e7055a098c05f82dc90ef041c19886a7106d03ee0ae80fb02e121d606a80b08f0f1e1c0c146eb83f60a5a1aec35d0dd606da3c3c1f5030909c60d5878704e1085e0e781808423084410b485f81de185a195c32b066a1daa1d2c0150022005c1d241bd83de06f22f9c7910c8917be0bb85f28b6716cc2f747b7851a1eda409c2b7102520661318876900f0a3432347918502217a364c0b30d9202ba37bc1770ded1c1e08c88748e07005c2a74005800a0dea34ac27d0d291bf60bb87028d9f0ab440c438d8dfa0e340c54573850a1c1a100c2010ae50b5616a854a868b0d041a283330ae30c343c84105844a041216ac27d0a91080613e8570820b1b3c100835106b21a8c19b81050f3109de16a819d05c609da3b5c1190ed51d2606a8806820b043408287488d9f089436786c690f302c405980d3102121de09380f30195146e0ce88468a0b146c02e850486f7097c1bd42c7855a0b9c16342cb86660b2c08446d9844e08ec0ee86d88e0f08940ee87068d170a14143868a8daf1b5c100487580aa20c4364c10d019a1b22439c5a300ba17aa366c11b0d9921c6008842c80f301e403645f78b9601742fb469f850610da34ec64d0506191a34dc69b050e0a1434f469b8d3a0a0c34d486f86ae080a2edc1490cd1148e08e85da864f1d5c114832684d709f413542498a46017428841bd83ea09240de486d8b1a01742ec486b802e21a600883d684d70a9c13546f7851a1bda433c2810e61200617382da8fdb02c43fd811486f71e1406a80b106f602ba3cec10f10011d263f680b8827704ec3ce47318da204643df87950171176e2c581190bb517ce146873085970434165432f865e0da43a445878b0e017402f85f28b0f161c03085c690cb193c02f859a90c7167c2bdc05f0ca514362bd805f0a1921860a78114862b02640f083148ecb043c3df46af8d5e1d9210bc2170a8917c614085f0864b0c94085485f850a198a18ac0ef04fa0c5437e41a5834a1fa242ec1190d991dee0fa87f08d0b16b402f8684827304e417845b380c201742d945f589fe017c2a2452f89fa017c29745778ef615da2c4c5f500be162242dc5a100be195242cc59300be188a2f7c5ef00be160a2f8c27d0c8d15e62b7805f0a0d142e2bc805f0a1516162f8806100be1612240c0150901215608781088beb172402e85f48be3171402e85f08e33076c38c433d908e0cf440444ad895a0054009856a895b12b400b848e8427084c42a4857842a202242ac2110a990c9604283250669214e13f870884db0b8c13648518c4e09f4314451f868a0d640e145098a12017428f452180ba1482385c61504fa185a19dc33b0315113608e870a87bb113400b83dc8d53068c354484f84fa1942426c63704fa18e2425c227031d1b6e11386db101102960b080a4909308541c54847844e063201ec09300791fde11187f68fa7067411187d2808700f40fc8042908b0a143ae4725833e1c92416c30504fe20b2421c22305bd1b3e36782009083005c25c415982b205c220ac2e50829088608e87be84170884105482784fa0942392c1a1079906de11e81b68387063c0ed872503851ede12188270f6d0c9e1938200907f0a1c26f483d84760a1c36a483b8446045c17182de9047137c13f84d69027090c4114389850a0e221bbc27d06ed0b4e14182d280970a1402547e984fa1fa20e3c281038d200e0f68802826b04d4409482984b620a23edc25b0fb5066e145819a8fcb017c3f24825806220920e8c03103a11ede14687b6906b008441a47f784ca1fda3e9c2650fa5048601081208e871e241128742907308e4111820c8ddb05d4376471b83c603bc38d483784560632194c383065120d61318129019520ce09e8114906303a4057482f84a6072c0dfc18103de06fa416c36106d20b0a415c2250e8d0b5e18382d690530b9c13847db85ce09ca188c311036d1ade11d86b6852709fc1494759839e200c3ed438983ba060c0c2819d038a0e243ac41c1833e1d520cdc1cd0381012e0f080ef009506660cc81ef0335209e0f681c2904b073c0de4823851a0bea410c27d06c1207e12e81a904e9207606a82748dcb0a0c37247b184fa1ec240dc1a10d51206617382c885270c14149481785ce09da40ac137019104ee09d81330191015607480b280a7014c0008054902704cc05841b5850a06d2101c23f0405038e07380e302e1204607080e502e1203e0e6828b052d07c60f881fb0fe1203613186f69017008409280ca9013089c100480784be03220e8c1d101d201021bdc0c902ba04cc3ce4315862a0dea402c0d5027e02c2401c1ef0301200618282c28fff08ec10147fd816604ec05747f1804a1fc219dc33b061e1d923fdc0af02a602c23fcc0d5015d1fde012819a8feb0bc416e476f84861dba0dcc1e103710c463758204809706e4188804a8fe7035412f82768fe309940cb429b84a60a6c3f7c1f705310c7618e83448f6f090c0e0474b82ae024a16cc2d90ef90dc60e687b6828b051403f414d819e09b41b880b88297052c0b2814c8523076c0c5426b84d61d2c14847ed819a02c23f5c2150da90f3e00783ce8fd30d8c1b687648fcf0334136432d8446045c196437786ee)) (q (ReplayFast.packedGroup 6 0x22d235dc23d0d751c1614286288357205c0fd87da832f09740d581968d330a1414086988aaf003c2ab40ab8e0a02aa396c25b0e5904de0ee8734814f008c1178073026e01fc0b380a6828709740c9873f0436050c0fb877490c3152c189c1e10625217614086ba8e5b0b9c197872d05b9205e12d88168ee70a143b9483d8346222a0e1c25106ae0d0c11281c2905f003c211482183c622c23cdc19d0f35207e018882e903b0a1439d41b5838a06d240ac18101be07143d84761850a1d823fbc1a30f75051602f8144854b03bc152437f83ba0a141bf475d844a1d72064c02501911f3e0ee87cf041e0e2239bc01d0e6d1db63b682508fbb003c20646bb8d761b523e9c23b107a1aee10786bb03091f2e0ee869a8817003c20547a7856a04e219dc1a303ba0cea3c4c01f031d1d860ee86aa85970d543b082ca8a47148c3a6883c8da7046c2c44143903e050c36946f382e61bca0cbc01f032d1b96011822f033105860b081808d1f0d5c347468d83b61fda1a2c20f0fa90a4e1498305038a1e9a082c345020a1d4c3c443518046063a05bc1e301de02da06dc35101b605c415487da863b098c15a817904b2035434680b10ff61ccc08a4079845620dc18e80788bab097c06a85d4832f079c0cb451d804a0dea202c405001e1472352c0ef0d49071e0f081c68bb703bc372437d801e1442051c5df00220ffa039c0a300e50b8630a85db0bc906563d8837d0fd104e616d813905c10556011822f0329011608a815500891f1e018874a8f8307ec446476b8292042236ec05f0db9054e3d1815182a603aa07ec0b30ffa2182028c0fd02a100d601a801f00a207f40cb475f83aa060239fc1a703051c860a382fc8df7086c0bf46f988fa003c1d4457f904e078c3e54503892600341f644b78afe12da1f8c86b07e2003c28146d78c5e1bec2ef4475801a11d2237c3c7001a11ba068c0d101a605c2368c0d101a61fbc43c452b81821f4c295424f83aa093a055c22501551ade0cf889a8d5f0a1c1b542f984820be2136c22304d91a8611287208a3f089428f431381de0c4a037c22700dd1a3612980d705d6175613985c983f61fca2d6c1770fb9162e0d3821686ef1cfc036407d86ee01f22c4c6d10eed1026007840886ef050440a40c990421efc18781170196032407680cd0d5e0dda189c31310b90dd62c4805d00c21722151c375054515fe00783c68afb003c2124555819e1f1a06dc35101b603640b8453581aa1f02233c80305fd0a5623382948a470a1c35b446780ce148a1acc25f10390cbe156832e818b096c064887b01890d4608986ce83b3076407481f9830207ec14e418f84ba1b5a035c75f0301013e1a88317044e1a9c1ac8847005201ac04b818f03c61a840ce81db001a003c435853f009e12e410b8466809f0604001800703f2013a1acc00f06a21a9c113875106b20cdc35180030afa156c1bd876b0a69081e103821e852f16b408d85d4852b15fc08d858a83eb047c34641d78aaa003c21d417f82fe07ec0eb417f8df2075c14a817f01d20e920ebc289052e07d40eb818307491fbe08981708df31be414487ee8eaf03bc3ab48b7833a1fa2106c2b5041904ae0fe818081ff04ac0b880ff0fb51c6e010837a8dd708ac08f871a8daf06a436b40a58dd60602028c04f014a0142228c705106d084e4358450842308441098654916b079c00f8195834e06523acc28d0eb122ce0f78216916303bc1bb48af855e0a2417d48ad83c61b6a455c3ab00260f5a34fc69f08611eae13e87aa912700d43db474b807e1d2c020482981d2075c37c475f83ee20a2391c82703c61c8a36bc893032d1a3e423819d0d1e202234dc2870d35051600d873680eb01d40a282de84db09b416f422984521b5c3af48a9850e077c34d48a78852031e140842e817f032405880c7017e02ba40cc01d103121de08e88768e33098c069812301891a960f1838c81371a9438c809a914b046c38d43a5874a228e45183db001a120a451c013001e0eba400c01507470e8c007846683730a140dc4077812e088c03b47bd84c208b40cc415981c60a6a0a7c14f02b1064e0d4825d045a200c0c946f5800a1bd23ccc0310f6d0cbe12d88008277043c197879881830b943de40bf817e030409d480b84ca1f023f8c123024e20420b0c1ed0fe102a6405812502c221fa045c08b015202320a6c11b0299225e02d803e86bf1f44160416d82ca05b407a415b912e0d7c27e40a982b602a2450c6350c6e0a9c31c489f804a099406387c1016202bc09dc15d02750dc61b881ef111922760e781be91371c143c4444d889a1e821afc11d06bd22660a48436912f046408d8510912b1c0c31640a38146029a108c2110c46085429f4213842618aa3efc26503311d5e3ab831381320c4a09bc073026e01da141c2830fbd1cfe19883510e7d224e0f681ad835a0602399c21b0f0d1b860bc82b70de51a6e11d86b484f31ccc34d82810c9902de37080b684eb069c0e58180827f02bc058818103060a5413a827904b60b1409f82ee826f04dc03f4891851220322f9c22d0f4917c62f885f2867b083c19e46e385661b8a447c2b305bd0e3613e838c86f30a041bc4735850a1cd2446c1cd0301222e06787e8911306a40c1488781aa097c062414d85ca0532442c1e3031d057e07e80dc81f3032407c80ca8147) (q (ReplayFast.packedGroup 6 0x10b201ac03501471bc4207409f8eca13fa040c5eb0cea046438440358102035c01a87a9006a167c040803504ca1ccc13a86470cda1974335809f0f22222c15b86f2813f06e4066889e81031e0401ac0a301ae0204011801f006a050a040c023003e00d404087010b010206011801f0e020204051873304ea09c401a889f019a17ac2f181b90bd1023e04f808e8147090401a80a2810309940118197010200d40f482418f8a008a0f4c86b0b0502061328023032e02020f3c0cd116d065e00f81e6832b065c0114081806a008c00f808102871c042ee4081806a008c00f80810e0217aa040c081056e09ec3764081806a1b1419980a3048e098201ac03501020654064c2710b2e16442d185a502920c1c17c4081806a065413282b70102050c37987330be209942c8859b09fe16742d0810f0191020601a819507e100d60408265004607a401a419582aa065413282710046007c12e86750c96090435a81db05fd09760aa819501ae1ccc138825d0c1e1874309861904820b9435a868d05a509760aa81950e6609c408e87790d8a052419986730e7a154206bc023003e1ccc06b825c832b05540ca8283905e14f20cac143056e0994379889f019a21ec2f8811d0f7e043405980df0506003c2a381950a910a0e2178195085909c6142869c84c31c843d0422d860e1132011c02303c309d40aa41b1801e10f20d3c543021e1922011c0230852003c2a1419990d6113c00785628327155c21e4191801e15d20abc11b0505029e1778272811709c400780130769012e0d3875e8047022c011804b0775008e045804b10d6008c04582610dca17cc1f888170146029c0af83130f1d029e1168261004a0662045c08b075a022c01180a70616008c15b81550286022c0c9819103b2055c0078443088210441e28445062a10020abc1570a2d064e44f81610dda0fa42ac8733019a067413d844682af12d42af855b0a4e07843ab408b8046029c045809589fe003c1f6408b80460adc0aa81430326029c1f081b1023a0c941be8061048e069c3ad82fb04a60bfc000840301161b240ab809486fb0df400780130df20e9c18983b486fb09541388309850a1cc2138c489001a0f8a12ac25508f906c644f81610dda1ccc066819d04f60eca0c9c155004608bc0c881d903260f0c00784b28327064c00781b10be21cc420741918f4a1c4c0c8875e845f116c0aa41938a2a218429240238046012c0aac86b013309c4212404b84c208b439981930f4d008e04c8155102e02640aa8099004608bc3ef809902be0df419c83990dae012c2ef862d0c5e046c18443998132057c1be83390022108c00883ff113210d4397843686fb0ee4256828711461e4c240430d8e3e1e543df415f881e00442fd412d90d6104c00684988133026409683bf001e12ba096c30d013204b441f814306fa13940af83c486fb20fc39843258746004c00683bc825b0c3422d830d064a050c04c812d0782132426384c5001e04741cc4325861a0264192833506fa11b400984b486fb05840ce889f019a147439983e5050e0eca19ac3b707a10c961e0800d08d10c3604c881681832004237409981320304185c3ef001e1402184c2410d8e0c24192833500920d3418540c18132112406083f103b222040a1836b061a0df41fd85cb0aaa17421bec36b061a1b342cf40c1889202641f881430e6603041be83fa8183076444083eb113e0584066819d07ee03041fc800f0a1d0fae1f5800f09f9112604c850287b30fac0068490813302641ec844b001e15821ecc09908ca0f640a1848308921a1c06787730d11120e357830d0eed0f6604c83d90cf6004422443d988ca026408f83d9050611121ecc00f0e7d0eb637483ad00260f62232c28701320eec0a187330ab20fa4232889f02c203340ce84478182111c007855c88cb104421cc00f0a4d0fa6224800f0abd0eee4358439001e154a04cc0990362120c1dd83e903b209e439843e987d21c1c433846487d3004438388670d250eee24383bb00260fa2243c00d001e123a241c48301310ee62438459002a0ee2243c00d002212aa241c2870e6110861d580150849026604c83e487cf1084007853a87cb15440078436813302641f2814307ce116e0d3816087cf04b41f3841f001e14e21f3c287023a0e6400787330eca10721ccc1d90e6614c429982ed0a6e0c14172839887cb0a1c201851d113e058439980cd033a0ecc1f0c3b70772004c1f343b7801a003c24643b388b60f8400983b301820eda1f0c3e101820f9222dc00d001e122c0dc848688071be40098255801a0f5204cc09910d6116a04cc895023a026424183a510d6104c12a8402890700340078011090614a428c8255804a1c4a04cc0990292090419241b9823a14aa0afc4e3023e1622077c0b102be02ca025c679009608e437282550fc9012e07781b900960d1c04b86a30d661b723dac0b10f6a02ca3bbc11f0c261ddc211488b850a0a1c337488185020a1c2e7487b886a200e007854e88b7116c007856a83c312d40f0855a82ab200c0aa40a7845e017c3d280a684e3003c29f40d781ae0bb212ec25d04e1205e43584b68a6b097c29a480b84c62202052c28901491f6e007856481af0bbc3be80d710151b6e0f088b083cf079c17f43778712083c36d431986821a9c18c83768e7f00442a94735845e) (ReplayFast.packedGroup 6 0x27c120848103a20b7c018881f039e024410b81bf041e067412b80870656195431d826f0275021e048820f03a2043c0438251068606ea094c09f048212040e882df0586005c1b5833703fe05dc317862b021e1d9435f876b0232046c36b85b30b2618b41d9803302510b0e04f82410902074404282010122085c0d6820f033a0b0c332863b0cd6136c352865e85870b7c1b0836906d60cdc087808702120b0c17083a3060a15fc33742db802e07a6317862b0c4e07a43114241813e183430b848f048209e63ac81448483027c0e88615104e0d0c00b860b0376187404f81d10c2a1864305820107ea132a09dc13b05b506ee01881cf042e06fc0ce81bb0481080604281cf00b61f1a0fcc1790931069e00b862a813f027c0aa4145802e182a04fc48103b2027c30781a70a86051432085f10c9208540fc87650d7e1fac424835f022e046c0a3823904460b8c325888f0566094c1804145828a12040ec85f0828b120400f809f028a13440ec8645035a0fda0a2c14508d1027e240809f003e076414182790402151439886bb09fe0ce428a427989020764246809f003e120413c8339091109e6141848103b2127a04fc481013e076413c8201090a150213cc2ff090207642f8809f04bb04bc00783c2813f12040ec809f0dde14f42a0873104ba13fc0a28544813f20bc252809f090207642f88444813f12040ec882f094a17c413c81730942027c019800f058310ac35d83fe813f027c0828731061a1b142d085a3022e0dbc08782151092096c160822305c6223a250c48103b220bc25285f102e612840198489801e122421544a5905e12040ec8145093f003c24f44a18be2105e3988416893f229c24dc73107d909e6417849b0902076413c800f086e1f4c215449b8902051424081d904f21cc42d085a50b3a043c416820f0f0d126602f849180361ab2225c43f0fa6112a247c0130935123600788a68913122411e83fe87f70a4432943b187f60ec2245c0130951087e00984a6837706ec10f44898fd610ca12ec17304b90f7600984b880a302cc02880b083f31924326882d0c89074e0e980e303f1021e31f882d0c6d016600783dc80a7021c029402d805a204402c8170890b04bc259448382e615142a1825d8a96077412e812f07bf12cc35d83de859708fc165448188fe22aa135c19d04d50fee007800d09090cae31d8671020a195213fc27f0656179441e85e2865700cc195883d0b3509fe2cf80330bcd023601b824507f6054c44180fd011904a626b882303d21d94269811b048a04a426e41e984fe1f440f443df87be13fa0d4c1a900d50cae00785488633046411383190d1e0caa1efc0330a2908c6118832e87630ec400983de88fb1514007842a8767007c30f82b502520ecc1228620852f1e4c32541f5852e04640fa446f8c1618a426688a50c5911a630787310b2d077e31081dd0c5105f60ef86c102fa1f62232c7310b25117640880ae83e706742bf41d18f7207cc0e84015893e005430f444f8c4a133431388210c511136011851e8893127c0068426888b1cc40b986330c621aec22244478c6e18e426786db0c6911162f080330b29110e146889c887b00b40ea8896882f167c209c59b08031fdc1f641c983921da2081c10301b90c9e2228821088508a61148049064d0f3623b800d07990fee05980b10f6a014404643f98e9a1ffa1fbc6430c62208432343f58e4e176c1b780cd052702c4057810d01be0a4a0b1c0a102c50fbe156872c87d3007c1f2c42707c7003c2a043c18fee13ca1dec84f0ca509f6333827d0cd90a1e2148287086d0ee63e0880e876f128414284a484031bbc10043b580c21b7a1d9c1df0eda20e435a43a7908a20e435c43a389ae0c1426f407786460ccc03b421b84360242042c2451166209203bc355029208fc394810b00ee02121ccc0210e190e56066879a86fb21a429f437988461fdc30941d7803e075a16fc71d05bd016602c803c86ef1a6434a8696867b08f442e433b8e0a18820dbc1b7047a1d3a185c22704a20e2c1a1830a86531174007856e864b07741bc4315842a150a189c42f04fa10c2185c20f0a36060a184c68b0c1d0bfe007842685f3170c3fb83f485d7068c3aa426182ee0982151c2a306c509de1158277106d0b7e331827f0cdd058e09280f302c504a602f812880eb017c03a42d3839a029210fc21f03090a9615383948523033c19d41ad83aa06b2138c1a30fd1082610482de845b08ac11641958d9a0ca40ca426f84461d12130c28b0e1d08360d0857e825308c4106407584c60ad40108129046201d203bc11700ed0976113837684830a444124083829208fc04141e9842a1e720dcc2170122067419e419785ce0b720cac1e30549053600383708287068c2bf409f8e62166201ac69b0e721f0a011c3370ae1007e011803500be1cd400f809e827704e4175826f0fd900d6011801f0f7a00d2064c015092d027e0ba86ad0749020620b800f0a5900d60ca82830046007c38080350a96003c218403582aa09d401a809f04e2032409d8080819303242c0413b84e21e4a04fc03502aa09d40a1809f0b460c24325409f84ea046c09d85970b420a1404f413b84ea04ec1848642827709d43c982850c9210a409d819d029904ee0c18731041e0a14324813b0a85050e13a86fb0be21e4c43d40d7801e)))) (q (q (ReplayFast.packedGroup 6 0xdc41d2408f826621f2043c00d094501e602c800f05a9016e3a086d108b9016618980590d3e0b4c02c81d10841016621482850861014e09a812501c5010e3b5810f0a4901060098496807b00f40ec83a900260f5201ec1d9001e0952019c7e7016100b63ac83d8804700cc0f0802d010e00cc240803103a205dc011827b0e1600f402083bd089a2132020c27b0e2209f201ec033004612040e8879905bd008e0298793007a1c0c011403d804605ec0438043005a0874163402380a61204021802d007a06b4011403d80a6021c0198481007a00b4156825b05ce06ac06686cf015a0104364861f099a18a408b8843016d014e0198481008600f40e886150c1a184426580530c16185c106842280a7021c0198481099600b40488217041e067430b885f0e86078c1f7861a808700f40438033090200b405a82b1018e010c0298059051a090c18181470d961c0a02cc03d016a021c0198481005a010c06380590c7a18e431f8157099d01660638793007a014c05a80870066120401680430cda13740f1881b0869014e05a8087006612040168043018e086c0ff861f0c5a11bc26686290dd6065411188590ede18ba021c05902ca00c40d580530d9e02b40498042807b00f4141805b090200b40d6886b004700cc24080310c46187c316811b089a0894011828d070e18bc16b862880b7021c01682ad04b60b9c0d586cf015a1b2408b82dc807b021c240802d0066086c0fc803d00b61e4c39885a280b714f4305860d0b22108c0d0861b023e01e201ec05902d206ac3678137015a00f2029c231004e0ed201ec1650062014c02d803c80a70914030808e808300c40e7821703fa0102016c0530a8e06ec04380330902014c309802d0436041413a863480a721ac029409f813e1202029c03309020744029809f0eb2214204fc1d105bd014e019848100a600b404f858b084a1b4c316409f8066120402980cf0eb2085c04f819d0f2600b4019848103a2199c31e866d0d4a1372067c02d0f2618b204fc0530f26014c0198481005a027c0bb854f0c5a18f433a8657012203643628319041e12441aa820310e5027e01980870902086c0fc846480a700cc24081d10c16185410b805304ea067430b84cb0afe1832029c0330902162c2408033010e02440f288250472086c10781d10e161b5404f402d805a014c2a38033090209d40e883d7019e15242a581a50a7d014e01685470066120401681d10a92152c1eb883d0a8100b601981e101ae003c240803303a200b41e18431084e2084217402d801e00b400b803309021d64212402d810e00cc24080b501de037410881110226014c408802d00b6093a06ec48103f2003c240803303a20b7c24d80dd001e00cc24081d103d210ea06ec033090200c405a81030ffa02bc06e81010082073c1dd41038066120413c84810066031c04380b501de044440880530775027e019848103a2027c3404053855a00c440f81cf0122085c16281e5027610f402d81bd00a61c52063c087090200cc10d83ba8137052416540338066026c24081d906f9026e019854300660df40198549018e00cc04382810136007c081888906a21dd43c4820f038a06a42a284ff0966153c1148023069d040e04d828102e6031c01981030a8e0f5c2a580cf0ee61cc41ef4103803e151204dc09b0066150414080330905031e29e80338066003c214406b890207640aa4033806612040ec8210806712044178033001e007c063806b0672005c160842480d7031c24d4033890200cc0ec81028067053c019806b0be20a5a0a7c033036101ae0198631006601ac0cc413b82ba0b7209bc25b055a053c0cb406b810e04dc0d580cd00d60674173825b055a0cbc19682dc826f00cc31880330c86191c322883d0851040e019819881df0ab409d80ee8067055424081ad0065036632b83190b4501663bf881108ba02cc06c87ee8067040c0198058820700cc417848103b20ddc04d8445088d026e3998086806720bc0438481006602d40d3824101360a2402a883101d20a640888102813706ec00b85f10c4e18a40ef8623054e1aac1518593089e209c18680ed06860d3408b809b026e177a120c1a7090200cc120825790e21892120c145002e189c21282910c5106ee00b8624834f12040ec882f034e17c406b825d03b206ec18c81d902e6105c35d801b0e1a09fc1ff41bb8ca20fec21541058cc2041432741458dc203a414d403385fe0514019800f086e0f0c454842a806705140dd800f002e0a1c212842b02e60c641f68033058105162408087028a084600b857c83d3110419383c483770eec2408309001e112c0d3c087028b07543b8413b85d20b22094c1dd026e0d1c1a586a706aa062c3a987e2813f1a0c21f867d107a19fa043c09f010e04a413a837c8253021c04f8275025221ac3154129813e04a424081d1010e09d400f8211002e043c00f81e910a2188c1af876510920b8c168811704461b8c3164129810e027c247858b0289021e04f80870a8212040e885490a96209c1a1812903760df2094c087013e120401881290f6e1542094c0870a9a027c240854b06fa07442a4820107ea12ca043c09f048212040e880870eb204a410881a7051a005c42886230c3e1f543f586bf0c5a08e40a382b3060104a604f84810f32021e04f82410902074409482db0252) (q (ReplayFast.packedGroup 6 0x202c066883501da05541318009101a224437b800306f6029406e810f085e0cf4214410f81ce201c32282710c85039e09486e681bb00b413186f700060dec02e84050bc6179c056c7f707fd0296001837b005a017c432842b0ca2218c32081a303ba0e32016c3f1014a007c016859701ba1652052c0230b3202940ca802d000602b42de80810b820dec2dd80cf068616fc0b585b5044a1d441f940ad832a167405280030b1a168c1bd859b0b3e05ac40e8594814b029405685990a460ff40078512814b16441f5845b0b3e065409580ad00060dec15980e70b36098c09b84010b72141410a810f014a041441d81348257000c1bd8195005a05042da85bd0b7e04ac283857f0982004c02d84948283000c1bd859f08261652073c2f90b8a05bc2e340dd86fe167a056c02d0b2d022639980b6805b16440a0802d07e20224399814d03fe06640cb80ad066e0374030815b01ce008c2c7415b89f60a5439e40e78292214c073815a832f03741f8814d028202240ff8733005a066405b86850bae07d4429837481bb0fc404481ff0e66216c0a0808903fe03742d585d30a1a065c2c340dd805a02240a083f10e660534001837b05da07fc0cc80dd0b6216bc2d3830505ca0a9c3cb839c81bb05042d2802d011205041f88733029a03ec1c780ad066e07fc0cc8061060a16040a4885501ba0c1c28841998b9e16a42c2850b032e1732044c141011105be2db85c302d705840f3889e81d705bc0b580eb0ff905061f882750b2a0a344098007005a16640a085a2805b00b42c883f100c21ccc40981ff0b4a16842fa8581032f0524073402d80460fc40048089051a2034016408987e2140c01fc007042e00fc0de81ef011220920cac1d90a05064e01180a282fb04dc040413d86420c8c1a9834b027905ee011815e82ef1fec0ba415d905205741d24175803a02c407a8167022905b61598263024e1fd201ec02300790596097845e82bb07642404121845604820abc12f0101054e4028272829f1ea440981d706fe064a0a3c3790c1d04ae2dd81a307e5016e40c805a82131a9c072403f83aa04ac01f40b381660422008c01105d5050600881c2825f0044097413f8022088209ec011036d04ee0088450826f004435d40ab802202aa09ac01106bd04ce00886a08243004420a411f80221aaa08dc0110d510446008835c820b00443b2410380221efa080c0110da903f6008838a81f7004436240e980220d92073c0110d7d038e00881b281bb004417b40db80220a82063c0110d790306008881a816f14dc007841c8067083c0c1819d021a0aec01940b580220c2a059c0110d8502b6008836a814b031c3b1408d802205f201ac2ef0fe500160568035000a029201ac035011902b6435845b099901ce1328466800b061c0028073006a021440b826304c207643a080b701aa036c09380c480e701cc0ec881680e701cc07380c1039a20ac1f0407381660ec400883e10eba022a01ac3c3006a01cc40b81d90772038c0d1800d08e61eec0454073815a0ae401a80d5106201cc05a831d027e02c40ce810d01d203ec06e84be81f7003423640dd90ee0372074c3c5077e21dc1e840b581aa20c4060407381aa097c010807500e502b601a8187000a02b40ec80e906f600041b880b309a61c6c05a8761097d03a60ec83b9016f02cc05b84f507820f2a05bc0110fa602da056c0350182074407487f910d613b41e384e90fee13aa039c7e102421d240b680fb014d00d601a80a503e201cc44f80ad00aa0302056c0ad053901ce0f6877a806b029403983b903b2007c01a80e788ea0f2a01ac011004a09943628355016e00d4268407380220ae41448175101a01cc0f8836306da0a6407480c1079a039c26e4073804a099406a85350f0a1df40ae807281df00443eb87ae81cf05841ca889e81cb00441b140e3801a11da002c005014b029427381d908e200341e440a582f6205a002c00510d60292054c0110fa9029626980a5015213ba06ec00d08f502a60ec8334814b02a411280a501aa12dc1bd813f01621c6c000819d021a0dc406e88770f9e130206ec7cf09c102960088225014a13ac17583c6814b004411280a903b2037404280a505a622bc0e28239062202ca06ec011044a0d140c28183039a067406e838909e10376008825105ca1b141b18343070a0db40c487cd053e099a054c28909ea13e405484ed01b3004439d40b583b202d423c40a98022089435b87c909ee021415786f4800b0a2440682630dee05cc002878b02e606bc0f580d9078e13a405481dd072503660b981af03d61c941c981dd108103460088360819f004412840c780220d9a05bc48707a50236046808481670f7423940a98342068c275408d8e66205a042c3cf097901ce07a82a904e500de122803700c21ccc0cd80850119014602f81790e66002c028871303aa06040fe80b301ca02dc02f82b70f0e1ccc38980b110f21ecc054807304a6081c17d40b7822a059c3cf40b381661ff40224051856e1ccc01c824700a203f417e405185f60a240a9805105f901ce02f8072816b004c25d40938022070203cc0b10166039c0684059804617f2008c093002201e404980b700b1027e05a807e8127027c0498031074a0b4c03c409380f20744049807880230164008833a816f076400683b6816b04f40a080b08127) (ReplayFast.packedGroup 6 0x14c41980c3009a00aa031c1790006004406980450296058c0e9404581a6006c370807f017a0564050802a8063078c06040278046028c38d8011804e120400c801101aa1fe41bd87fb01c21fc444380c502e900460138019090201ac01882570e660042018c03100771ccc0aa403180d600640bc802707d21204024886b002200a640b8629084a050c313401182f20ad41318259009200c4147801103aa21e40c087a303fa03d438c88110089006643583e9090200ec04a807d0456047403980e50d4e0c5c0c6806d005204c4031823700320c7c03d4037823a097c06a80b1021a041c19886a7070200da03ec02710d605e41f484810092200c22c83d10062059203bc0eb015e02c43fd81510dfe05a43b34073827e025201bc11d04ed00c60188037039e06040fe874a80af1ccc18e8034808703c40798170804f008c3018057004e1ccc1dc80b7102600dc300872707ce17641998042804f04b402b801f0026009c100815e80af015c038c01f00b1015e011808100e2025407286a70836015c39582b5083d01c601186f080df020444983e6809300740244069833a04240c5406782e6002a01ac06701aa097c05381fb0069019e00b88050b91000e001835a80cb000c047402f800600ba02dc00300ed015e00183a6809f000c39b404b800621fa024c0030d5900fe00186fc805b000c105402b800601c2005c0030015005e069825f02a5004e00185ac8023059c0b6400980460202001c0230146000c108837d0007116c0014007801e151a001c3e50006005c02580068007012c004802d044e000c43580130056013c008869110ae1592008c02d0012089c008402b801221ac22b80fd042a0f6a009c283001200b408f8227019e0d5c102824d01fa092c1a18847046a0c6c15c886b002600ac3a8839f0742116410c811d007e01940364013801200b40678343108e004c0d1802a80270024016811f044e033c1ab8205049a03f41258343108e08d415c886b073e0e8410c804908a611540098723075e016c1e34049805600240168809041e05fc1138205030e000c43581af084a0024435802d001e012413182610ace15ac36c8562809300b400482270ea20d04199800f0346061c141886b03fe019c1198049022e042c1cd82f50ad501260168009044e0a0c43581a3001e0e5c08e85688057000c109800310d61f6a00bc009002e057a001c0030056063c0118069072201a4011878d001200b4011806900921d840404049804601a4201802b001206e4016402b80d205ea003c283005a046403980bb0172033c076802d0012089c141811910d6000c003834306360634425806f00da076c04b80490056015c1e340738d460392034c00306f5012e01680b50011005e05a802c8013008c23e83e90506028c004801700060dec06b4017801e005c034819f086a00b40908060802f01a40cf819d00060dec131804b01a6005c15a8061084a0ae417882090305005e08b8105002d01a60348263056a012c0668073002f005c0304073820a039408b86a706da09b40c64069805a04ec21a406188661ccc212404b800602fa004c00908fa018428a40098146012c23e83e9050600b4004854f04560484049806880bf04340814009801211f42a8854b07d2028c13185ef07ae1fdc2a140098a9611f41f480a305060184016800905e60524116804b0296153c13182b500be0962034c53f0e66153202fc3d7005a019c001807d06f6033c3fb80c70686150c08b8751051603e4034854905560a92025c00306f6151a020c0890bf500fe09f802d804600b402f8041007e1064007852e8083008c025803f090201040ec86008083008c01f8041009612042c58081067a01ca025c023007e057a020c073004600fc0208081047a012c43580910d721822048c073004600fc0be8041807e008c039852510d617ec0a6860110d617ec0038041088602443018607041e21bc4134073804600fc436404b80b200fe0aa803f009608bc22481d90c6d012e039804b007e18e2039c155000601ca025c09b02aa012c01f8427007e0f8a04dc03f02aa0294066809b033a058422440a5913e112204dc7e900060dec02ec4a3001a10b201fc02d00be055402e80a5007e120202ec0a502aa00b402f805d0136193432c823d0aa2217433481d90915026e016805f01520ca402e813300ba02a411f8101062a03ec325860f0c920ab404d40a981521f2c016805f021d02a6016857b00ba0554073843080bb00b402e8405005a017402f80a50bda05540548523080d02a6001837b0152003c28440a9805a017405285ed0152037401640a9834605540ee80ad031608ec19f834106920d541fc80e2814b0294054811102aa04a42148191022203640aa4129800e110c0a6847f000e0a340df81c500060dec21a842f085a089407e80e501a2083c1b68373030609ac2184111805a017c21580a902aa00b402f8007001e0ec42218578815300b4054805f02221e0c02f8462822300b402f80a9021f10ac056c7f7005a017c001837b08c215da054c02d00060dec02e80a9021e15cc05684090a1102b6054810f0ae600b402e80ac821f02a40528155025200b4001837b00ba17dc3fb840c815302940aa802d00ba02a409b87dd049102a60aa802d044a0374054811081bb0174205852081531d3405440a5805a))) (q (ReplayFast.packedGroup 5 0x21ea00fc0d50c5a0064405860b0c56164c28e83e5044e007c00e84cd03c6047a00fc749022e1ac429f401b881e1474216400b81aa0dec00587f88033035440580c50246049c43a811301fe1fe200ac4bf0e361352008c543026e1452005c0f702ed0026011800b00120fa401386170bf2108c3a4801d00ae132c018860a8017008c0058009004e10440048027004610e2005c009007600d418e85d5056a0b6401640098012007c00580150e66183445086370c7218d431d801101a20c3c01185fd00ea18f417280ef04ce03340ce8815015d0056005801f002a19dc00f87ac802b002c00f81790032006c02480148037002c03840198016007c2b6800b003e016400f84cf0c3e002431b80110042071c31880130029002e01180090016006c00c860100ea004430a401b8c0601d400886168033006400582b50e66008c00d812f0afe1c8c0ce8223030204e413181cb0101006e005819300ea0044265803f028d002e0048019019e0d34011800b02f2006c014866d09ba18143338049007e129c192864a8053002c00c80090036008c01486630c02135c01f837f0c8900a600580190036008c43581790052180c26c8049011500a6074838301a20c3c06783430e660a9c014803304ce00ac17281dd0c9200fc0424033854e06740d18181038a1ec406f80af019a1ebc030402b8f560622014c2a701a20da418780cf069a008c02084b105ca03bc13380cd033a0a4c0c081b500dd006e00d866d03c6046c21a401b8012006c33181e3023610ba00dc12f01a20da41878733003619ac32382e5102619bc18282bf00660af200dc0e90706034418781e30afe1c8c15380db033a0b3c0c08269038a033438b87b08033002c4358009005218a40678179004617ec024849d0012189c1a68325007e1882005c86b0c4a197400580090cb6008c2ff804f007e128c0e48642801721ac312865d09aa002432d857f025e0674321821700b9002600f800900b2002400c800b003e18fc306801b0bc203ec199876b021a015400a401b8012007c3068011004200640bc802f0029002600c801b001221ac008800b02f20e9402a8399021a1b5c0594009803600640158023001200e42fd801103f2008c0644039804612c404680230bf500ae01181d10259006e1dd8019803207641d640198e6600f40ec80110042019c1dc802b0072006404f804b013a01e43d180f50196030c06981588033045c092805f00f1002e021803d008605e4448800b0032053a005c04302f2204c01080510016011400d4043828a0e9200dc01b015e1fec05880530186010c02680648057004400d873300ce018c05780b10ff6) (q (ReplayFast.packedGroup 4 0xf9400280230962100c01181d9042e002c3004005801a001400383e5016a03ec240800f07da12fc08d81e30b3d003e0b980210732004c202860f00b61932006c00707ca001400680d90a9e192c3ac821e801b05cc13188910dee1914323842902861342002c00707ca05cc097813701d2003400284c30692135c1cc846b064a1362006c12f016a12fa001c04702e6003c00a8049000600441d583ff047a04f442e800c802b008c207400f801e008c0b98525009211fa008c3c3007e10a2006c42f02ba10dc211808307ad001e0c98173004a12042c5802f000e003c0084007885204dc1ff400180021894011800d07ca001c00d400d801a02d42cd400d804617fc0108173085a021c1cc80130bc604dc32140018002064a005c1f30c05000600080990e36167c06a889f016a0f92000c00b013203541bd889f0e3600741f28001006e20ac00a83ed015600342cb81cf0925000638d859101aa0dec00e80010e36097c44f83e5059a132c45680ab041e183c0c281cf06e201da005c0d5003e0dec44f871b003a0f940058591044e132c08488848017035444f83e506f6007438d800b002a168c0f18019002e01a40c0401781aa1fec05881f7002e0452005c0d50162043444f83e5044e1d1c0fb8359033a211c1a08333020e045c443800b0032) (ReplayFast.packedGroup 0 0x10d6002423e81550002001c1f28023000600142588157000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13376 : (runProg 6 (evenMask 217) (s13376,get4 s13376 0) p13376).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h68 h74 h82 h85 h89 h104 h114 h119 h126 h127
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u40 := (R u104 Z2030 104)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u104 Z2474 104) 112)
  have u110 := (R u112 (R u104 Z2478 104) 112)
  have u108 := (R u112 (R u104 Z2481 104) 112)
  have u128 := (R u112 (R u104 Z2484 104) 112)
  have u80 := (R u112 (R u104 Z2485 104) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s13376 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6782 u68 68) u89 89),(R (R Z7573 u21 21) u85 85)⟩,⟨Z618,(R u49 Z2687 49),(R (R Z6906 u74 74) u89 89),(R Z7713 u89 89)⟩,⟨(R u96 Z1244 96),(R Z3156 u126 126),(R (R Z7177 u74 74) u89 89),(R u96 Z1244 96)⟩,⟨(R (R Z1761 u66 66) u114 114),Z3852,(R (R Z7295 u21 21) u85 85),(R (R Z1761 u66 66) u114 114)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z2188 u74 74) u108 108) u110 110),(R Z6817 u68 68),(R (R Z7644 u21 21) u85 85)⟩,⟨Z767,(R Z2808 u51 51),(R (R Z6974 u21 21) u85 85),Z767⟩,⟨Z1394,Z3445,(R (R Z7198 u74 74) u119 119),Z1394⟩,⟨Z1822,(R Z5991 u68 68),(R (R Z7340 u21 21) u85 85),Z1822⟩⟩,⟨⟨(R Z296 u66 66),Z2315,(R (R Z6833 u68 68) u89 89),(R (R Z7660 u21 21) u85 85)⟩,⟨Z980,(R (R Z2970 u50 50) u57 57),Z7060,Z980⟩,⟨(R u96 Z1456 96),Z3647,(R (R (R Z7229 u21 21) u74 74) u85 85),(R u96 Z1456 96)⟩,⟨Z1922,(R Z6735 u68 68),Z7375,Z1922⟩⟩,⟨⟨(R u65 Z450 65),(R u113 Z2615 113),(R Z6863 u68 68),(R (R Z7676 u21 21) u85 85)⟩,⟨(R u82 Z1133 82),(R Z3051 u127 127),(R Z7120 u89 89),(R u82 Z1133 82)⟩,⟨(R u96 Z1606 96),Z3765,(R (R Z7247 u74 74) u89 89),(R u96 Z1606 96)⟩,⟨Z1993,(R (R Z6758 u68 68) u74 74),(R (R Z7425 u21 21) u85 85),Z1993⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2113,(R Z6787 u68 68),(R Z7593 u119 119)⟩,⟨Z651,(R u113 Z2712 113),(R (R Z6913 u74 74) u119 119),(R (R Z7728 u89 89) u119 119)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z3320,(R Z7182 u74 74),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R Z1787 u3 3) u33 33),Z3866,Z7304,(R (R Z1787 u3 3) u33 33)⟩⟩,⟨⟨(R u2 Z156 2),Z2205,(R (R (R Z6821 u21 21) u68 68) u85 85),(R (R (R Z7648 u21 21) u85 85) u119 119)⟩,⟨(R (R Z775 u80 80) u111 111),Z2879,(R (R Z6981 u21 21) u85 85),(R (R Z775 u80 80) u111 111)⟩,⟨Z1406,Z3501,(R Z7217 u74 74),Z1406⟩,⟨Z1847,(R Z6718 u68 68),(R Z7348 u89 89),Z1847⟩⟩,⟨⟨Z320,(R (R Z2344 u110 110) u111 111),(R (R Z6837 u68 68) u89 89),(R (R Z7664 u21 21) u85 85)⟩,⟨(R Z986 u81 81),(R (R Z2994 u114 114) u126 126),Z7106,(R Z986 u81 81)⟩,⟨Z1485,Z3665,(R (R (R Z7233 u21 21) u74 74) u85 85),Z1485⟩,⟨Z1934,(R Z6739 u68 68),Z7380,Z1934⟩⟩,⟨⟨Z522,(R (R Z2650 u50 50) u51 51),Z6888,(R (R Z7681 u21 21) u85 85)⟩,⟨(R u82 Z1140 82),Z3082,Z7129,(R u82 Z1140 82)⟩,⟨(R u96 Z1645 96),Z3773,(R Z7255 u74 74),(R u96 Z1645 96)⟩,⟨Z2016,(R (R Z6763 u68 68) u74 74),(R (R Z7431 u21 21) u85 85),Z2016⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z2144,(R (R Z6807 u68 68) u89 89),(R (R (R Z7636 u21 21) u85 85) u89 89)⟩,⟨Z676,(R Z2757 u50 50),Z6919,Z7756⟩,⟨(R u82 Z1348 82),Z3384,(R Z7186 u74 74),(R u82 Z1348 82)⟩,⟨Z1800,Z3875,(R (R (R Z7332 u21 21) u85 85) u89 89),Z1800⟩⟩,⟨⟨(R u65 Z227 65),Z2231,(R (R (R (R Z6825 u21 21) u68 68) u85 85) u119 119),(R (R Z7652 u21 21) u85 85)⟩,⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R u113 Z2927 113),(R Z7040 u74 74),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨(R u32 Z1425 32),Z3555,(R Z7221 u74 74),(R u32 Z1425 32)⟩,⟨Z1871,(R Z6724 u68 68),(R Z7352 u89 89),Z1871⟩⟩,⟨⟨Z349,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z6842 u68 68),(R (R Z7668 u21 21) u85 85)⟩,⟨(R u82 Z1016 82),Z3009,(R (R Z7110 u21 21) u85 85),(R u82 Z1016 82)⟩,⟨(R u96 Z1547 96),Z3699,(R (R (R Z7237 u21 21) u74 74) u85 85),(R u96 Z1547 96)⟩,⟨Z1960,(R Z6746 u68 68),(R Z7393 u119 119),Z1960⟩⟩,⟨⟨Z559,(R Z2675 u114 114),Z6892,(R (R Z7685 u21 21) u85 85)⟩,⟨Z1180,(R (R Z3104 u108 108) u128 128),Z7146,Z1180⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3800,(R Z7267 u74 74),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R u112 (R u104 Z2064 104) 112),(R Z6769 u68 68),Z7469,(R u112 (R u104 Z2064 104) 112)⟩⟩⟩,⟨⟨⟨(R (R u2 Z61 2) u18 18),Z2162,(R Z6811 u68 68),(R (R (R Z7640 u21 21) u85 85) u89 89)⟩,⟨Z735,(R (R Z2782 u114 114) u126 126),Z6961,(R Z7787 u119 119)⟩,⟨Z1374,Z3427,(R Z7192 u74 74),Z1374⟩,⟨Z1815,(R Z5705 u126 126),(R (R Z7336 u21 21) u85 85),Z1815⟩⟩,⟨⟨(R Z244 u85 85),Z2295,(R (R Z6829 u68 68) u89 89),(R (R (R Z7656 u21 21) u85 85) u119 119)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z2946,(R Z7045 u74 74),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1446 96),Z3613,(R Z7225 u74 74),(R u96 Z1446 96)⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z6729 u68 68),Z7367,(R (R Z1897 u5 5) u33 33)⟩⟩,⟨⟨Z382,(R (R u113 (R Z2521 u81 81) 113) u114 114),(R Z6846 u68 68),(R (R Z7672 u21 21) u85 85)⟩,⟨(R u82 Z1028 82),Z3035,(R (R (R Z7114 u21 21) u85 85) u119 119),(R u82 Z1028 82)⟩,⟨(R u96 Z1599 96),Z3706,(R (R Z7242 u74 74) u89 89),(R u96 Z1599 96)⟩,⟨Z1969,(R (R (R Z6753 u68 68) u74 74) u89 89),(R (R Z7411 u21 21) u85 85),Z1969⟩⟩,⟨⟨Z567,(R Z2680 u114 114),(R Z6897 u119 119),(R (R Z7693 u89 89) u119 119)⟩,⟨(R u96 Z1232 96),(R Z3131 u57 57),(R Z7168 u119 119),(R u96 Z1232 96)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z3823,(R Z7273 u74 74),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 (R u104 Z2071 104) 112),(R Z6776 u68 68),(R (R (R Z7567 u21 21) u85 85) u89 89),(R u112 (R u104 Z2071 104) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6783 u68 68),(R (R (R Z7574 u21 21) u85 85) u119 119)⟩,⟨(R (R Z643 u5 5) u9 9),(R u49 Z2692 49),(R Z6907 u74 74),(R (R Z7714 u89 89) u119 119)⟩,⟨(R u96 Z1245 96),(R Z3157 u127 127),(R Z7178 u74 74),(R u96 Z1245 96)⟩,⟨(R (R Z1762 u66 66) u114 114),Z3854,Z7297,(R (R Z1762 u66 66) u114 114)⟩⟩,⟨⟨(R u65 Z129 65),Z2189,(R (R (R (R Z6818 u21 21) u68 68) u85 85) u89 89),(R (R Z7645 u21 21) u85 85)⟩,⟨(R (R Z772 u80 80) u111 111),(R Z2810 u51 51),(R (R Z6976 u21 21) u85 85),(R (R Z772 u80 80) u111 111)⟩,⟨Z1395,Z3446,(R Z7200 u74 74),Z1395⟩,⟨Z1828,(R Z6713 u68 68),(R (R Z7341 u21 21) u85 85),Z1828⟩⟩,⟨⟨(R Z298 u66 66),Z2338,(R (R Z6834 u68 68) u89 89),(R (R Z7661 u21 21) u85 85)⟩,⟨(R Z983 u81 81),(R (R Z2971 u50 50) u57 57),(R (R Z7070 u21 21) u85 85),(R Z983 u81 81)⟩,⟨(R u96 Z1457 96),Z3649,(R (R (R Z7230 u21 21) u74 74) u85 85),(R u96 Z1457 96)⟩,⟨Z1923,(R (R (R Z6736 u21 21) u68 68) u85 85),Z7377,Z1923⟩⟩,⟨⟨(R u2 Z473 2),(R u113 Z2616 113),(R (R Z6865 u68 68) u119 119),(R (R (R Z7678 u21 21) u85 85) u119 119)⟩,⟨(R u82 Z1134 82),Z3052,(R Z7122 u89 89),(R u82 Z1134 82)⟩,⟨(R Z1624 u127 127),Z3767,(R Z7249 u74 74),(R Z1624 u127 127)⟩,⟨Z1996,(R (R (R Z6760 u68 68) u74 74) u119 119),(R (R Z7428 u21 21) u85 85),Z1996⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z2133,(R (R Z6789 u68 68) u119 119),(R (R (R Z7633 u21 21) u85 85) u89 89)⟩,⟨Z666,(R u113 Z2713 113),(R Z6914 u74 74),(R (R Z7729 u89 89) u119 119)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z3322,(R Z7183 u74 74),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z3868,Z7305,(R (R (R Z1788 u3 3) u33 33) u51 51)⟩⟩,⟨⟨Z161,Z2209,(R (R (R Z6822 u21 21) u68 68) u85 85),(R (R Z7649 u21 21) u85 85)⟩,⟨(R u48 (R u32 Z796 32) 48),(R (R Z2888 u119 119) u128 128),Z6999,(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1409 u89 89),Z3505,(R Z7218 u74 74),(R Z1409 u89 89)⟩,⟨(R u104 Z1850 104),(R (R (R Z6719 u21 21) u68 68) u85 85),(R (R Z7349 u89 89) u119 119),(R u104 Z1850 104)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R u48 Z2349 48),(R (R Z6838 u68 68) u89 89),(R (R Z7665 u21 21) u85 85)⟩,⟨(R Z988 u81 81),(R (R Z2997 u114 114) u126 126),(R (R (R Z7107 u21 21) u85 85) u89 89),(R Z988 u81 81)⟩,⟨(R (R Z1517 u85 85) u89 89),Z3666,(R (R (R (R Z7234 u21 21) u74 74) u85 85) u119 119),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u104 Z1951 104),(R Z6741 u68 68),Z7386,(R u104 Z1951 104)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R (R Z2651 u50 50) u51 51),(R (R Z6889 u21 21) u85 85),(R (R (R Z7682 u21 21) u85 85) u119 119)⟩,⟨(R Z1145 u85 85),Z3087,Z7131,(R Z1145 u85 85)⟩,⟨(R u96 Z1648 96),Z3774,(R Z7256 u74 74),(R u96 Z1648 96)⟩,⟨(R (R Z2029 u111 111) u119 119),(R Z6766 u68 68),(R (R Z7432 u21 21) u85 85),(R (R Z2029 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z2145,(R Z6808 u68 68),(R (R (R Z7637 u21 21) u85 85) u89 89)⟩,⟨(R (R (R Z720 u74 74) u80 80) u110 110),(R Z2759 u50 50),(R (R Z6920 u21 21) u85 85),Z7762⟩,⟨(R u82 Z1351 82),Z3385,(R Z7187 u74 74),(R u82 Z1351 82)⟩,⟨Z1812,Z4560,(R (R Z7333 u21 21) u85 85),Z1812⟩⟩,⟨⟨(R u65 Z231 65),(R Z2241 u111 111),(R (R (R Z6826 u21 21) u68 68) u85 85),(R (R Z7653 u21 21) u85 85)⟩,⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R u113 Z2930 113),(R (R (R Z7041 u21 21) u74 74) u85 85),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨(R u96 Z1440 96),Z3559,(R Z7222 u74 74),(R u96 Z1440 96)⟩,⟨(R Z1892 u33 33),(R Z6725 u68 68),Z7355,(R Z1892 u33 33)⟩⟩,⟨⟨Z350,(R u113 Z2511 113),(R Z6843 u68 68),(R (R (R Z7669 u21 21) u85 85) u119 119)⟩,⟨(R u82 Z1017 82),(R (R Z3020 u51 51) u57 57),(R (R Z7111 u21 21) u85 85),(R u82 Z1017 82)⟩,⟨(R u96 Z1556 96),Z3701,(R (R Z7238 u74 74) u89 89),(R u96 Z1556 96)⟩,⟨(R u104 Z1962 104),(R Z6747 u68 68),(R Z7394 u119 119),(R u104 Z1962 104)⟩⟩,⟨⟨Z560,(R Z2676 u114 114),Z6893,(R (R Z7686 u21 21) u85 85)⟩,⟨Z1191,Z3105,Z7152,Z1191⟩,⟨(R u113 (R u65 Z1695 65) 113),Z3810,(R (R Z7268 u74 74) u119 119),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 (R u104 Z2065 104) 112),(R Z6771 u68 68),(R Z7470 u119 119),(R u112 (R u104 Z2065 104) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2170,(R (R Z6814 u68 68) u119 119),(R (R (R Z7641 u21 21) u85 85) u89 89)⟩,⟨Z761,(R (R Z2785 u114 114) u126 126),(R (R (R Z6971 u21 21) u85 85) u89 89),(R Z7808 u119 119)⟩,⟨Z1375,Z3428,(R Z7193 u74 74),Z1375⟩,⟨Z1817,(R Z5778 u127 127),(R (R Z7337 u21 21) u85 85),Z1817⟩⟩,⟨⟨Z247,Z2312,(R (R Z6830 u68 68) u89 89),(R (R Z7657 u21 21) u85 85)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z2962,(R (R Z7049 u74 74) u119 119),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1450 96),Z3642,(R Z7226 u74 74),(R u96 Z1450 96)⟩,⟨Z1905,(R Z6730 u68 68),Z7371,Z1905⟩⟩,⟨⟨(R u104 Z383 104),(R u113 Z2603 113),(R Z6847 u68 68),(R (R Z7673 u21 21) u85 85)⟩,⟨(R u82 Z1030 82),(R Z3046 u127 127),(R (R Z7115 u21 21) u85 85),(R u82 Z1030 82)⟩,⟨(R u96 Z1601 96),Z3708,(R (R (R Z7244 u74 74) u89 89) u119 119),(R u96 Z1601 96)⟩,⟨Z1977,(R (R Z6754 u68 68) u74 74),Z7421,Z1977⟩⟩,⟨⟨Z591,Z2681,Z6899,(R Z7695 u89 89)⟩,⟨(R u96 Z1236 96),(R (R Z3152 u126 126) u127 127),(R Z7173 u74 74),(R u96 Z1236 96)⟩,⟨Z1712,Z3824,(R (R Z7274 u74 74) u119 119),Z1712⟩,⟨(R u112 (R u104 Z2073 104) 112),(R Z6777 u68 68),(R (R Z7568 u21 21) u85 85),(R u112 (R u104 Z2073 104) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6785 u68 68),(R (R Z7576 u21 21) u85 85)⟩,⟨(R (R Z644 u5 5) u9 9),(R u49 Z2693 49),(R Z6910 u74 74),(R Z7715 u89 89)⟩,⟨Z1255,Z3163,(R Z7179 u74 74),Z1255⟩,⟨(R (R Z1763 u66 66) u114 114),Z3855,Z7302,(R (R Z1763 u66 66) u114 114)⟩⟩,⟨⟨(R u65 Z130 65),Z2203,(R (R (R Z6819 u21 21) u68 68) u85 85),(R (R Z7646 u21 21) u85 85)⟩,⟨(R (R Z773 u80 80) u111 111),(R Z2813 u51 51),(R (R (R Z6978 u21 21) u85 85) u119 119),(R (R Z773 u80 80) u111 111)⟩,⟨Z1403,Z3447,(R (R (R Z7215 u21 21) u74 74) u85 85),Z1403⟩,⟨Z1834,(R (R Z6714 u68 68) u74 74),(R (R Z7342 u21 21) u85 85),Z1834⟩⟩,⟨⟨(R Z299 u66 66),Z2339,(R (R (R Z6835 u68 68) u89 89) u119 119),(R (R Z7662 u21 21) u85 85)⟩,⟨(R Z984 u81 81),Z2988,(R Z7096 u89 89),(R Z984 u81 81)⟩,⟨(R u96 Z1458 96),Z3651,(R (R (R Z7231 u21 21) u74 74) u85 85),(R u96 Z1458 96)⟩,⟨Z1924,(R (R Z6737 u68 68) u89 89),Z7378,Z1924⟩⟩,⟨⟨Z475,(R u113 Z2617 113),(R Z6877 u68 68),(R (R Z7679 u21 21) u85 85)⟩,⟨(R u82 Z1138 82),Z3054,(R Z7126 u89 89),(R u82 Z1138 82)⟩,⟨(R u96 Z1643 96),Z3769,(R Z7251 u74 74),(R u96 Z1643 96)⟩,⟨(R u104 Z2007 104),(R (R Z6761 u68 68) u74 74),(R (R Z7429 u21 21) u85 85),(R u104 Z2007 104)⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z2135,(R Z6791 u68 68),(R (R (R Z7634 u21 21) u85 85) u89 89)⟩,⟨Z669,(R u113 Z2724 113),(R Z6915 u74 74),(R Z7730 u89 89)⟩,⟨Z1307,Z3328,(R (R Z7184 u74 74) u119 119),Z1307⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z3869,(R (R Z7320 u21 21) u85 85),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩⟩,⟨⟨(R u65 Z221 65),Z2229,(R (R (R Z6823 u21 21) u68 68) u85 85),(R (R Z7650 u21 21) u85 85)⟩,⟨(R u82 Z920 82),(R u113 Z2921 113),Z7000,(R u82 Z920 82)⟩,⟨(R Z1410 u89 89),Z3506,(R Z7219 u74 74),(R Z1410 u89 89)⟩,⟨(R u104 Z1856 104),(R (R Z6720 u68 68) u89 89),(R Z7350 u89 89),(R u104 Z1856 104)⟩⟩,⟨⟨Z340,(R u48 Z2403 48),(R Z6839 u68 68),(R (R Z7666 u21 21) u85 85)⟩,⟨Z989,Z2999,(R (R Z7108 u21 21) u85 85),Z989⟩,⟨(R (R Z1518 u85 85) u89 89),Z3668,(R (R (R Z7235 u21 21) u74 74) u85 85),(R (R Z1518 u85 85) u89 89)⟩,⟨Z1956,(R Z6742 u68 68),Z7389,Z1956⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R Z2652 u50 50) u51 51),(R Z6890 u89 89),(R (R (R Z7683 u21 21) u85 85) u119 119)⟩,⟨Z1148,(R (R Z3099 u108 108) u128 128),(R Z7133 u119 119),Z1148⟩,⟨(R u96 Z1649 96),Z3793,(R (R Z7261 u74 74) u119 119),(R u96 Z1649 96)⟩,⟨(R u112 (R u104 Z2058 104) 112),(R (R (R Z6767 u21 21) u68 68) u85 85),(R (R Z7433 u21 21) u85 85),(R u112 (R u104 Z2058 104) 112)⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z2146,(R Z6809 u68 68),(R (R (R Z7638 u21 21) u85 85) u89 89)⟩,⟨(R (R (R Z723 u74 74) u80 80) u110 110),Z2776,Z6924,Z7771⟩,⟨(R (R Z1356 u74 74) u89 89),Z3388,(R (R (R Z7190 u21 21) u74 74) u85 85),(R (R Z1356 u74 74) u89 89)⟩,⟨Z1813,Z5008,(R (R Z7334 u21 21) u85 85),Z1813⟩⟩,⟨⟨(R u65 Z233 65),(R u48 Z2253 48),(R (R (R Z6827 u21 21) u68 68) u85 85),(R (R Z7654 u21 21) u85 85)⟩,⟨Z936,(R u113 Z2933 113),(R (R Z7042 u74 74) u89 89),Z936⟩,⟨(R u96 Z1444 96),Z3560,(R (R Z7223 u74 74) u119 119),(R u96 Z1444 96)⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z6727 u68 68) u119 119),Z7362,(R (R Z1894 u5 5) u33 33)⟩⟩,⟨⟨Z351,(R u113 Z2512 113),(R (R Z6844 u68 68) u119 119),(R (R Z7670 u21 21) u85 85)⟩,⟨(R u82 Z1019 82),(R (R Z3023 u51 51) u57 57),(R (R Z7112 u21 21) u85 85),(R u82 Z1019 82)⟩,⟨(R u96 Z1557 96),Z3703,(R (R Z7239 u74 74) u89 89),(R u96 Z1557 96)⟩,⟨(R u104 Z1963 104),(R (R Z6751 u68 68) u74 74),Z7395,(R u104 Z1963 104)⟩⟩,⟨⟨Z562,(R Z2677 u114 114),Z6894,(R (R Z7687 u21 21) u85 85)⟩,⟨(R (R Z1198 u85 85) u119 119),Z3121,(R Z7154 u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3820,(R Z7270 u74 74),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 (R u104 Z2067 104) 112),(R Z6772 u68 68),Z7471,(R u112 (R u104 Z2067 104) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z2184 u74 74) u108 108) u110 110),(R Z6815 u68 68),(R (R (R Z7642 u21 21) u85 85) u89 89)⟩,⟨Z762,(R (R Z2786 u114 114) u126 126),(R (R Z6972 u21 21) u85 85),Z7811⟩,⟨Z1376,Z3430,(R Z7194 u74 74),Z1376⟩,⟨Z1818,(R Z5869 u126 126),(R (R Z7338 u21 21) u85 85),Z1818⟩⟩,⟨⟨(R Z294 u66 66),Z2313,(R (R Z6831 u68 68) u89 89),(R (R Z7658 u21 21) u85 85)⟩,⟨Z971,(R (R Z2967 u50 50) u57 57),(R Z7050 u74 74),Z971⟩,⟨(R u96 Z1451 96),Z3644,(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),(R u96 Z1451 96)⟩,⟨Z1919,(R (R Z6731 u68 68) u74 74),Z7372,Z1919⟩⟩,⟨⟨(R u65 Z443 65),(R u113 Z2604 113),(R Z6856 u68 68),(R (R (R Z7674 u21 21) u85 85) u119 119)⟩,⟨(R Z1040 u68 68),(R Z3047 u127 127),(R (R Z7116 u21 21) u85 85),(R Z1040 u68 68)⟩,⟨(R u96 Z1603 96),Z3756,(R (R Z7245 u74 74) u89 89),(R u96 Z1603 96)⟩,⟨Z1989,(R (R Z6755 u68 68) u74 74),(R (R (R Z7423 u21 21) u85 85) u89 89),Z1989⟩⟩,⟨⟨(R (R (R Z612 u68 68) u74 74) u80 80),(R u49 Z2682 49),(R Z6904 u74 74),(R Z7698 u89 89)⟩,⟨(R u96 Z1238 96),(R (R Z3154 u126 126) u127 127),(R Z7175 u74 74),(R u96 Z1238 96)⟩,⟨(R u2 Z1725 2),Z3842,(R (R Z7279 u74 74) u119 119),(R u2 Z1725 2)⟩,⟨(R u112 (R u104 Z2074 104) 112),(R Z6778 u68 68),(R (R Z7569 u21 21) u85 85),(R u112 (R u104 Z2074 104) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2110,(R Z6786 u68 68),(R (R Z7577 u21 21) u85 85)⟩,⟨Z648,(R u49 Z2698 49),(R Z6911 u74 74),(R Z7721 u89 89)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z3222,(R Z7180 u74 74),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z1765,Z3857,(R Z7303 u119 119),Z1765⟩⟩,⟨⟨(R Z139 u68 68),Z2204,(R (R (R Z6820 u21 21) u68 68) u85 85),(R (R Z7647 u21 21) u85 85)⟩,⟨(R (R Z774 u80 80) u111 111),Z2841,(R (R Z6980 u21 21) u85 85),(R (R Z774 u80 80) u111 111)⟩,⟨Z1404,Z3500,(R (R Z7216 u74 74) u89 89),Z1404⟩,⟨(R u104 Z1845 104),(R Z6716 u68 68),(R Z7347 u89 89),(R u104 Z1845 104)⟩⟩,⟨⟨Z300,Z2340,(R (R Z6836 u68 68) u89 89),(R (R (R Z7663 u21 21) u85 85) u119 119)⟩,⟨(R Z985 u81 81),(R (R Z2993 u114 114) u126 126),Z7105,(R Z985 u81 81)⟩,⟨Z1466,Z3663,(R (R (R Z7232 u21 21) u74 74) u85 85),Z1466⟩,⟨Z1930,(R Z6738 u68 68),(R Z7379 u119 119),Z1930⟩⟩,⟨⟨Z512,(R (R Z2649 u50 50) u51 51),(R Z6884 u74 74),(R (R Z7680 u21 21) u85 85)⟩,⟨(R u82 Z1139 82),Z3080,Z7128,(R u82 Z1139 82)⟩,⟨(R u96 Z1644 96),Z3771,(R (R Z7253 u74 74) u119 119),(R u96 Z1644 96)⟩,⟨(R u104 Z2010 104),(R (R Z6762 u68 68) u74 74),(R (R (R Z7430 u21 21) u85 85) u119 119),(R u104 Z2010 104)⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z2136,(R (R (R Z6806 u21 21) u68 68) u85 85),(R (R (R Z7635 u21 21) u85 85) u89 89)⟩,⟨Z670,(R (R Z2731 u85 85) u119 119),(R Z6916 u74 74),(R Z7737 u119 119)⟩,⟨Z1317,Z3330,(R Z7185 u74 74),Z1317⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z3870,Z7331,(R (R (R Z1791 u3 3) u33 33) u51 51)⟩⟩,⟨⟨(R u65 Z225 65),Z2230,(R (R (R Z6824 u21 21) u68 68) u85 85),(R (R Z7651 u21 21) u85 85)⟩,⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R u113 Z2924 113),(R Z7037 u74 74),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1412 u89 89),Z3553,(R Z7220 u74 74),(R Z1412 u89 89)⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z6721 u68 68),(R Z7351 u89 89),(R (R Z1868 u68 68) u108 108)⟩⟩,⟨⟨Z348,(R u48 (R Z2471 u40 40) 48),(R Z6840 u68 68),(R (R Z7667 u21 21) u85 85)⟩,⟨Z999,Z3005,(R (R Z7109 u21 21) u85 85),Z999⟩,⟨(R u96 Z1546 96),Z3670,(R (R (R Z7236 u21 21) u74 74) u85 85),(R u96 Z1546 96)⟩,⟨Z1957,(R Z6745 u68 68),Z7391,Z1957⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z2674,Z6891,(R (R (R Z7684 u21 21) u85 85) u119 119)⟩,⟨Z1167,(R (R Z3101 u108 108) u128 128),Z7135,Z1167⟩,⟨(R u96 Z1652 96),Z3794,(R Z7265 u74 74),(R u96 Z1652 96)⟩,⟨(R u112 (R u104 Z2061 104) 112),(R (R Z6768 u68 68) u89 89),Z7446,(R u112 (R u104 Z2061 104) 112)⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z2156,(R Z6810 u68 68),(R (R (R (R Z7639 u21 21) u85 85) u89 89) u119 119)⟩,⟨Z724,(R (R Z2781 u114 114) u126 126),(R (R Z6959 u21 21) u85 85),(R Z7772 u119 119)⟩,⟨Z1360,Z3424,(R (R Z7191 u74 74) u89 89),Z1360⟩,⟨Z1814,Z5666,(R (R Z7335 u21 21) u85 85),Z1814⟩⟩,⟨⟨(R u65 Z238 65),(R u48 Z2260 48),(R (R (R Z6828 u21 21) u68 68) u85 85),(R (R Z7655 u21 21) u85 85)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u113 Z2936 113),(R Z7043 u74 74),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1445 96),Z3561,(R Z7224 u74 74),(R u96 Z1445 96)⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z6728 u68 68),Z7363,(R (R Z1896 u5 5) u33 33)⟩⟩,⟨⟨Z352,(R u113 Z2515 113),(R Z6845 u68 68),(R (R Z7671 u21 21) u85 85)⟩,⟨Z1024,(R (R Z3025 u51 51) u57 57),(R (R Z7113 u21 21) u85 85),Z1024⟩,⟨(R u96 Z1559 96),Z3704,(R (R Z7240 u74 74) u89 89),(R u96 Z1559 96)⟩,⟨(R u104 Z1966 104),(R (R (R (R Z6752 u21 21) u68 68) u74 74) u85 85),Z7396,(R u104 Z1966 104)⟩⟩,⟨⟨Z564,(R Z2678 u114 114),Z6895,(R Z7688 u89 89)⟩,⟨(R u96 Z1229 96),(R Z3127 u57 57),(R Z7159 u119 119),(R u96 Z1229 96)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z3821,(R Z7272 u74 74),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 (R u104 Z2070 104) 112),(R Z6773 u68 68),Z7477,(R u112 (R u104 Z2070 104) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z2185 u74 74) u108 108) u110 110),(R Z6816 u68 68),(R (R Z7643 u21 21) u85 85)⟩,⟨Z764,Z2795,(R (R Z6973 u21 21) u85 85),(R Z7845 u119 119)⟩,⟨Z1380,Z3433,(R Z7196 u74 74),Z1380⟩,⟨Z1821,(R Z5989 u68 68),(R (R (R Z7339 u21 21) u85 85) u119 119),Z1821⟩⟩,⟨⟨(R Z295 u66 66),Z2314,(R (R Z6832 u68 68) u89 89),(R (R Z7659 u21 21) u85 85)⟩,⟨Z979,(R (R Z2968 u50 50) u57 57),(R (R Z7056 u21 21) u85 85),Z979⟩,⟨(R u96 Z1452 96),Z3645,(R (R (R Z7228 u21 21) u74 74) u85 85),(R u96 Z1452 96)⟩,⟨Z1920,(R Z6732 u68 68),(R Z7373 u119 119),Z1920⟩⟩,⟨⟨(R u65 Z447 65),(R u113 Z2605 113),(R Z6861 u68 68),(R (R Z7675 u21 21) u85 85)⟩,⟨Z1095,Z3049,(R (R Z7117 u21 21) u85 85),Z1095⟩,⟨(R u96 Z1604 96),Z3759,(R (R Z7246 u74 74) u89 89),(R u96 Z1604 96)⟩,⟨Z1990,(R (R Z6757 u68 68) u74 74),(R (R Z7424 u21 21) u85 85),Z1990⟩⟩,⟨⟨(R (R (R (R Z617 u68 68) u74 74) u80 80) u108 108),(R u49 Z2686 49),(R (R (R Z6905 u21 21) u74 74) u85 85),(R Z7712 u89 89)⟩,⟨(R u96 Z1242 96),(R (R Z3155 u126 126) u127 127),(R (R (R Z7176 u21 21) u74 74) u85 85),(R u96 Z1242 96)⟩,⟨(R Z1759 u114 114),Z3847,Z7294,(R Z1759 u114 114)⟩,⟨Z2083,(R (R (R Z6781 u21 21) u68 68) u85 85),(R (R Z7572 u21 21) u85 85),Z2083⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13376 ok13376)
