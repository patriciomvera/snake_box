import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s41033 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 3539321) (lf 115459861659686) (lf 1204363)) (node (lf 3288719405) (lf 9371720694350722990108) (lf 3288719405) (lf 3288719405)) (node (lf 1062962225558880396) (lf 270356) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9445818463007429755056) (lf 10066509844) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 927837190414786698) (lf 837759151358033948) (lf 14093762642) (lf 927837190414786698)) (node (lf 3825655833) (lf 9372026945722454507560) (lf 3825655833) (lf 3825655833)) (node (lf 134704738771155) (lf 141303619682354) (lf 134704738771155) (lf 134704738771155)) (node (lf 1144052860663447770) (lf 1126007667169984532) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 14564139161) (lf 954858789453594670) (lf 9076861044835752968266) (lf 14564139161)) (node (lf 8523341855) (lf 9298276001523035996206) (lf 8523341855) (lf 8523341855)) (node (lf 67626072694811) (lf 1107962482066096140) (lf 67626072694811) (lf 67626072694811)) (node (lf 3211543) (lf 135249997512726) (lf 3211543) (lf 3211543))) (node (node (lf 1319071) (lf 1117005968225271886) (lf 1319071) (lf 1319071)) (node (lf 57729796874311) (lf 9150566958536455831630) (lf 57729796874311) (lf 57729796874311)) (node (lf 1621357445551554600) (lf 7453160223793056235534) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3260747) (lf 91266847391780) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13423018128) (lf 3441023) (lf 9076680881059448520742) (lf 13423018128)) (node (lf 16174686381) (lf 8855401011470265925660) (lf 16174686381) (lf 16174686381)) (node (lf 114363102445710) (lf 141297310908438) (lf 114363102445710) (lf 114363102445710)) (node (lf 138554908508340) (lf 294932) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 14026940557) (lf 878304192522305566) (lf 909834881834975282) (lf 14026940557)) (node (lf 16711622809) (lf 8855364991469339918380) (lf 16711622809) (lf 16711622809)) (node (lf 103366625961301253300994070) (lf 1157552660871446598) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 114852675792886373586534460) (lf 1098993765584617492) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 120407060603019) (lf 1080962877555081268) (lf 120407060603019) (lf 120407060603019)) (node (lf 1056825) (lf 7896134305132256542774) (lf 1056825) (lf 1056825)) (node (lf 6241820749) (lf 7231871351402665394188) (lf 6241820749) (lf 6241820749)) (node (lf 3473693) (lf 8707773012386257649686) (lf 3473693) (lf 3473693))) (node (node (lf 127005338443943) (lf 1135026963804553306) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564270277) (lf 9372026971011221946454) (lf 14564270277) (lf 14564270277)) (node (lf 7449960523) (lf 1107963581577854990) (lf 7449960523) (lf 7449960523)) (node (lf 3424599) (lf 108856349179940) (lf 3424599) (lf 3424599)))) (node (node (node (lf 42334217805837) (lf 954852740864573456) (lf 9224480013630762303526) (lf 42334217805837)) (node (lf 64324987412501) (lf 9371846796239801221150) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027448465) (lf 141298384551972) (lf 14027448465) (lf 14027448465)) (node (lf 1144050661371723958) (lf 1098969576328445972) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1237015) (lf 819747502097350696) (lf 1108013059601662002) (lf 1237015)) (node (lf 1548349) (lf 6863008546213539004462) (lf 1548349) (lf 1548349)) (node (lf 1108004270019068054) (lf 1157560358258262098) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 140204578889919) (lf 7305604289999667413014) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 85837127537679366701088780) (lf 900822190994817082) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 2105505) (lf 9150566947541339553850) (lf 2105505) (lf 2105505)) (node (lf 778333) (lf 1107962482066341900) (lf 778333) (lf 778333)) (node (lf 3391789) (lf 84669777608730) (lf 3391789) (lf 3391789))) (node (node (lf 12416524455) (lf 7527046280379342618640) (lf 12416524455) (lf 12416524455)) (node (lf 129206375243915) (lf 141303753916449) (lf 129206375243915) (lf 129206375243915)) (node (lf 139104396091565) (lf 129751902421006) (lf 139104396091565) (lf 139104396091565)) (node (lf 3228003) (lf 1126007667169984548) (lf 3228003) (lf 3228003)))) (node (node (node (lf 43432789811215) (lf 900809545872900120) (lf 134153572876356) (lf 43432789811215)) (node (lf 65424633159703) (lf 9150368779262130241576) (lf 65424633159703) (lf 65424633159703)) (node (lf 118211795902611) (lf 1157559255793827878) (lf 118211795902611) (lf 118211795902611)) (node (lf 9445854497302812229816) (lf 111055640870932) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 118209782145171) (lf 900814494413422636) (lf 1098986069003452484) (lf 118209782145171)) (node (lf 12685058205) (lf 8855355985369596788782) (lf 12685058205) (lf 12685058205)) (node (lf 16711885015) (lf 78074720927756) (lf 16711885015) (lf 16711885015)) (node (lf 3350935) (lf 7305658333195195957270) (lf 3350935) (lf 3350935))) (node (node (lf 86441664234464075638292494) (lf 1080973872671359048) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 47834058006599) (lf 9372081006510169096264) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925283) (lf 9529622542) (lf 1925283) (lf 1925283)) (node (lf 3473729) (lf 135250265948186) (lf 3473729) (lf 3473729))) (node (node (lf 129754989961356) (lf 9371720692151699734552) (lf 129754989961356) (lf 129754989961356)) (node (lf 100344237589254090412032012) (lf 78073982910478) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13503584176538449985582) (lf 8560181040999756775438) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3506545) (lf 1062977062656868388) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 106663500726410) (lf 3277179) (lf 134151559610406) (lf 106663500726410)) (node (lf 3288703017) (lf 9297969746852769595420) (lf 3288703017) (lf 3288703017)) (node (lf 43435743043599) (lf 107756703195156) (lf 43435743043599) (lf 43435743043599)) (node (lf 66528305913909) (lf 909809593067159572) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 44531361898509) (lf 954852741669879836) (lf 15570157672) (lf 44531361898509)) (node (lf 8120639541) (lf 9297942734051098345516) (lf 8120639541) (lf 8120639541)) (node (lf 118761551708356) (lf 1157536168062566468) (lf 118761551708356) (lf 118761551708356)) (node (lf 1135045110511911098) (lf 108859033698324) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 50029859676187) (lf 1116988376039227438) (lf 1062977062791118952) (lf 50029859676187)) (node (lf 17114325179) (lf 8855337974269622157364) (lf 17114325179) (lf 17114325179)) (node (lf 138003407855819) (lf 9076473701182937939980) (lf 138003407855819) (lf 138003407855819)) (node (lf 3375385) (lf 945838390623223830) (lf 3375385) (lf 3375385))) (node (node (lf 1368227) (lf 981901277938794580) (lf 1368227) (lf 1368227)) (node (lf 12101532535098593321028) (lf 9298239990318203011150) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 132506789159081) (lf 7305604285601620901902) (lf 132506789159081) (lf 132506789159081)) (node (lf 3457357) (lf 409636) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9597722763) (lf 734170311808974864) (lf 9076707902657212792870) (lf 9597722763)) (node (lf 8855234388183685070992) (lf 9298239962830412316700) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5436465225) (lf 1157560354231730198) (lf 5436465225) (lf 5436465225)) (node (lf 66528440148023) (lf 111055640756244) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10403111059) (lf 927831144039825438) (lf 909835981346619442) (lf 10403111059)) (node (lf 67624059232307) (lf 9371909854331165917228) (lf 67624059232307) (lf 67624059232307)) (node (lf 119311441748167) (lf 1157562556476244038) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153060609606975724) (lf 1099005860212703252) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 102815008776331) (lf 837769597188259894) (lf 102815008776331) (lf 102815008776331)) (node (lf 1564849) (lf 9372062982216054931510) (lf 1564849) (lf 1564849)) (node (lf 6241755165) (lf 107761535320076) (lf 6241755165) (lf 6241755165)) (node (lf 3440927) (lf 9002956946363166375958) (lf 3440927) (lf 3440927))) (node (node (lf 1035927981128999074) (lf 1135039060579942512) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8560262142083443769540) (lf 9298239996915272777818) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846250187) (lf 7305658328797149446158) (lf 16846250187) (lf 16846250187)) (node (lf 3391835) (lf 129749620244516) (lf 3391835) (lf 3391835)))) (node (node (node (lf 112711552835723) (lf 1116982327450206224) (lf 14093533234) (lf 112711552835723)) (node (lf 134153036562613) (lf 9371873817837565493278) (lf 134153036562613) (lf 134153036562613)) (node (lf 16174948553) (lf 107760797122596) (lf 16174948553) (lf 16174948553)) (node (lf 2039929) (lf 13153894420) (lf 2039929) (lf 2039929))) (node (node (lf 47832447049751) (lf 927833893154439208) (lf 135247849963570) (lf 47832447049751)) (node (lf 8389107771) (lf 7600896323561772761134) (lf 8389107771) (lf 8389107771)) (node (lf 5973401685) (lf 1157559260223012968) (lf 5973401685) (lf 5973401685)) (node (lf 140754603131070) (lf 10066624534) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 103914386186381) (lf 963872585778118714) (lf 103914386186381) (lf 103914386186381)) (node (lf 1663171) (lf 9372026955618059157562) (lf 1663171) (lf 1663171)) (node (lf 761937) (lf 9224254819355742208012) (lf 761937) (lf 761937)) (node (lf 3277107) (lf 747682203894595610) (lf 3277107) (lf 3277107))) (node (node (lf 15637881001) (lf 9371729694952907980816) (lf 15637881001) (lf 15637881001)) (node (lf 8634004080183119200394) (lf 1157509776025010188) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1135039063399415980) (lf 137448483930126) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3178857) (lf 108859033698340) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1216014783430770703) (lf 963859940656201752) (lf 115462009143366) (lf 1216014783430770703)) (node (lf 135802102669463) (lf 8043618178033072422952) (lf 135802102669463) (lf 135802102669463)) (node (lf 963886882651390098) (lf 2105394) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 69827377979483) (lf 7382384660) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 963870386017198226) (lf 963864889196724268) (lf 8707773038774536716358) (lf 963870386017198226)) (node (lf 16980091037) (lf 9298086850338686091310) (lf 16980091037) (lf 16980091037)) (node (lf 14564368537) (lf 639588120282644492) (lf 14564368537) (lf 14564368537)) (node (lf 3514795) (lf 9002758787979561713686) (lf 3514795) (lf 3514795))) (node (node (lf 87421577519247) (lf 927853684363739212) (lf 87421577519247) (lf 87421577519247)) (node (lf 179226167328839) (lf 8855401037858544992332) (lf 179226167328839) (lf 179226167328839)) (node (lf 15638257863) (lf 909805195020632078) (lf 15638257863) (lf 15638257863)) (node (lf 3178821) (lf 1107970178647736346) (lf 3178821) (lf 3178821))) (node (node (lf 61026184060967) (lf 9371927857734559154200) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323595) (lf 78073983025166) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129722499121) (lf 8560199055398266290190) (lf 62129722499121) (lf 62129722499121)) (node (lf 3309941) (lf 129749754937380) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 303125) (lf 3416479) (lf 891803990382493734) (lf 303125)) (node (lf 7583703081) (lf 9371783744745506291740) (lf 7583703081) (lf 7583703081)) (node (lf 100949364644900102929432590) (lf 141303082745876) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1675407238955171892) (lf 1098960780235292692) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 10035389090458612408332) (lf 1134996726765027356) (lf 135255768875116) (lf 10035389090458612408332)) (node (lf 12416639145) (lf 7822230229749414133804) (lf 12416639145) (lf 12416639145)) (node (lf 1761367) (lf 1062957271447273505) (lf 1761367) (lf 1761367)) (node (lf 68727732019293) (lf 1044946171204288532) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1270064576834273307) (lf 837768497676632116) (lf 1126029657402884204) (lf 1270064576834273307)) (node (lf 12819226783) (lf 9298113875234985246772) (lf 12819226783) (lf 12819226783)) (node (lf 137453652033738) (lf 76969169682444) (lf 137453652033738) (lf 137453652033738)) (node (lf 3490073) (lf 7305793441184017317910) (lf 3490073) (lf 3490073))) (node (node (lf 1315079681447624741) (lf 1144030864524427348) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 13490512069) (lf 9150548947436481200212) (lf 13490512069) (lf 13490512069)) (node (lf 1080992019110232232) (lf 747675606019506190) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3195219) (lf 14093533220) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13624270987) (lf 774708755769425936) (lf 9076843010646034153510) (lf 13624270987)) (node (lf 168229171806259) (lf 7527046288075924013086) (lf 168229171806259) (lf 168229171806259)) (node (lf 7583965261) (lf 1157532866709061658) (lf 7583965261) (lf 7583965261)) (node (lf 1684412239320891446) (lf 134148203511828) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1946361877) (lf 981874339568369694) (lf 1107994367903711282) (lf 1946361877)) (node (lf 11585104751533025091610) (lf 9150666019036560490540) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 119311441649815) (lf 111058056986657) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089087) (lf 134148204118036) (lf 2089087) (lf 2089087))) (node (node (lf 6862900449933387776138) (lf 927848737836482614) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1548465) (lf 9298077849736501100602) (lf 1548465) (lf 1548465)) (node (lf 8523604059) (lf 129751768203276) (lf 8523604059) (lf 8523604059)) (node (lf 3260709) (lf 1098960780236013590) (lf 3260709) (lf 3260709))) (node (node (lf 31338833174565) (lf 1135043458626453624) (lf 31338833174565) (lf 31338833174565)) (node (lf 1486237360290627659) (lf 9372081016405773746266) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 68727060930605) (lf 9076545759876487626766) (lf 68727060930605) (lf 68727060930605)) (node (lf 3408225) (lf 137447141163044) (lf 3408225) (lf 3408225)))) (node (node (node (lf 112711552966797) (lf 734173610880778264) (lf 16375513138) (lf 112711552966797)) (node (lf 1499191) (lf 9150666011339979096094) (lf 1499191) (lf 1499191)) (node (lf 1728595) (lf 141303619682340) (lf 1728595) (lf 1728595)) (node (lf 113643749955258445950812216) (lf 15570108436) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 87421443301523) (lf 1080956280485314600) (lf 7748524331441874059332) (lf 87421443301523)) (node (lf 4094009373) (lf 9297996778346138517550) (lf 4094009373) (lf 4094009373)) (node (lf 5973385289) (lf 1157559260491448428) (lf 5973385289) (lf 5973385289)) (node (lf 1056889) (lf 909809593067274262) (lf 1056889) (lf 1056889))) (node (node (lf 103364831715468) (lf 1135009371618508858) (lf 103364831715468) (lf 103364831715468)) (node (lf 5167980613) (lf 8855355999663247949896) (lf 5167980613) (lf 5167980613)) (node (lf 2105561) (lf 9076842996352382992396) (lf 2105561) (lf 2105561)) (node (lf 3359035) (lf 10335174682) (lf 3359035) (lf 3359035))) (node (node (lf 11068532865974057410572) (lf 9150666003643397701648) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 59928820162635) (lf 882794047046451212) (lf 59928820162635) (lf 59928820162635)) (node (lf 69826572574827) (lf 78072707956750) (lf 69826572574827) (lf 69826572574827)) (node (lf 3244399) (lf 1062960569982205988) (lf 3244399) (lf 3244399)))) (node (node (node (lf 113810124972175) (lf 1134996726496591896) (lf 115462277578826) (lf 113810124972175)) (node (lf 135801968320663) (lf 8855337967672552390696) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327135158341) (lf 17248698450) (lf 64327135158341) (lf 64327135158341)) (node (lf 13946297033705294348346) (lf 891820483057057812) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 48929945346069) (lf 1135001675037114412) (lf 1062958371093446726) (lf 48929945346069)) (node (lf 4228341807) (lf 9150548926545760272430) (lf 4228341807) (lf 4228341807)) (node (lf 9150562459341049888920) (lf 9395404812) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3244303) (lf 107762206408726) (lf 3244303) (lf 3244303))) (node (node (lf 720663361889681550) (lf 1080976071694614604) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 127008023109831) (lf 9150666036628746534988) (lf 127008023109831) (lf 127008023109831)) (node (lf 15503777959) (lf 1098956382188765198) (lf 15503777959) (lf 15503777959)) (node (lf 3293511) (lf 909811794506760218) (lf 3293511) (lf 3293511))) (node (node (lf 105015105872015) (lf 9372062965723380514840) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886871693) (lf 78073983516686) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057856721) (lf 8707908115977032499214) (lf 132507057856721) (lf 132507057856721)) (node (lf 3309943) (lf 135247849963556) (lf 3309943) (lf 3309943))))) (node (node (node (node (lf 13490135185) (lf 3539325) (lf 1098969576328544294) (lf 13490135185)) (node (lf 11879702673) (lf 9298077833243826683932) (lf 11879702673) (lf 11879702673)) (node (lf 113813078204559) (lf 141304022384660) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104664330421) (lf 10334978068) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 11879456911) (lf 783715955963707422) (lf 16778215534) (lf 11879456911)) (node (lf 12416622745) (lf 9371846803936382615596) (lf 12416622745) (lf 12416622745)) (node (lf 47834326425623) (lf 1157559257807093828) (lf 47834326425623) (lf 47834326425623)) (node (lf 114852675792889672658419804) (lf 1107996566926999572) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 120407194837147) (lf 954862087988478004) (lf 120407194837147) (lf 120407194837147)) (node (lf 516157) (lf 8043618185729653817398) (lf 516157) (lf 516157)) (node (lf 1126020317460381850) (lf 1098955282677268492) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3293467) (lf 9076680872263355498518) (lf 3293467) (lf 3293467))) (node (node (lf 161631296618535) (lf 1135024764781297750) (lf 161631296618535) (lf 161631296618535)) (node (lf 15638012103) (lf 9372081013107238862932) (lf 15638012103) (lf 15638012103)) (node (lf 7449976939) (lf 909805195020763150) (lf 7449976939) (lf 7449976939)) (node (lf 3342675) (lf 16375513124) (lf 3342675) (lf 3342675)))) (node (node (node (lf 24740957921293) (lf 837759150552727568) (lf 1107976775717994534) (lf 24740957921293)) (node (lf 33538661834789) (lf 7895990176750040891422) (lf 33538661834789) (lf 33538661834789)) (node (lf 7583965201) (lf 1157552657918656538) (lf 7583965201) (lf 7583965201)) (node (lf 136905775308983) (lf 882796790993436692) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 5704458261) (lf 1144003926154002462) (lf 1098993765584617522) (lf 5704458261)) (node (lf 137451705696443) (lf 9372080991117006307372) (lf 137451705696443) (lf 137451705696443)) (node (lf 135804116164759) (lf 1157562556744679498) (lf 135804116164759) (lf 135804116164759)) (node (lf 115457138711704186634747966) (lf 1126035154961088532) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1286173) (lf 1080963977066709046) (lf 1286173) (lf 1286173)) (node (lf 1515681) (lf 9371873833230728282170) (lf 1515681) (lf 1515681)) (node (lf 6376054815) (lf 137448349712396) (lf 6376054815) (lf 6376054815)) (node (lf 3309863) (lf 9224480004834669281302) (lf 3309863) (lf 3309863))) (node (node (lf 10920940896786848227366) (lf 9371630615761105649680) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 120410416455883) (lf 9372081032898448162936) (lf 120410416455883) (lf 120410416455883)) (node (lf 13429734148749316948012) (lf 108861181181966) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3514795) (lf 1062957271447273508) (lf 3514795) (lf 3514795)))) (node (node (node (lf 918828892453707914) (lf 810737553325326360) (lf 115461874925636) (lf 918828892453707914)) (node (lf 30239992635415) (lf 7379481348182792060968) (lf 30239992635415) (lf 30239992635415)) (node (lf 185823237144659) (lf 141298384650278) (lf 185823237144659) (lf 185823237144659)) (node (lf 136905775554777) (lf 16509747220) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 118208171548823) (lf 783720904101576748) (lf 9076743947946906239044) (lf 118208171548823)) (node (lf 12685107373) (lf 8855337970971087274030) (lf 12685107373) (lf 12685107373)) (node (lf 5973286937) (lf 1157560360539963508) (lf 5973286937) (lf 5973286937)) (node (lf 2105593) (lf 82470754353174) (lf 2105593) (lf 2105593))) (node (node (lf 34636696838159) (lf 927851485340483656) (lf 34636696838159) (lf 34636696838159)) (node (lf 112163609419970) (lf 8855401035659521736776) (lf 112163609419970) (lf 112163609419970)) (node (lf 1925351) (lf 1107962482066833420) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 115459056353306) (lf 3350935) (lf 3350935))) (node (node (lf 103365905588364) (lf 9372080975723843518480) (lf 103365905588364) (lf 103365905588364)) (node (lf 59928551710733) (lf 141296640311308) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129856700463) (lf 8707745986390446866446) (lf 62129856700463) (lf 62129856700463)) (node (lf 3408241) (lf 1126010965704917028) (lf 3408241) (lf 3408241)))) (node (node (node (lf 113811198697611) (lf 774708756574732316) (lf 134153975529546) (lf 113811198697611)) (node (lf 1107986675685179542) (lf 8855401018067335692328) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 64327135043605) (lf 17248977012) (lf 64327135043605) (lf 64327135043605)) (node (lf 139105067032763) (lf 1062957271447273492) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 10330573028833030774806) (lf 837765199141748782) (lf 9224480031222948347974) (lf 10330573028833030774806)) (node (lf 4228309023) (lf 9371927869829187059758) (lf 4228309023) (lf 4228309023)) (node (lf 51133398212635) (lf 1044912086343385100) (lf 51133398212635) (lf 51133398212635)) (node (lf 3440913) (lf 127553416003606) (lf 3440913) (lf 3440913))) (node (node (lf 270367) (lf 954876381639639118) (lf 270367) (lf 270367)) (node (lf 1035945575865442498) (lf 8855401038958056620110) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 66528037642281) (lf 6124994650483552600078) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490121) (lf 891803990382395428) (lf 3490121) (lf 3490121))) (node (node (lf 104465417232526) (lf 6862963500321660567580) (lf 104465417232526) (lf 104465417232526)) (node (lf 130305886822541) (lf 1157562552718147598) (lf 130305886822541) (lf 130305886822541)) (node (lf 1153054011597586640) (lf 1098956382189502478) (lf 1153054011597586640) (lf 1153054011597586640)) (node (lf 3424633) (lf 11140481062) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 1335435) (lf 3187075) (lf 127554489745446) (lf 1335435)) (node (lf 3288719401) (lf 7600842270470639566876) (lf 3288719401) (lf 3288719401)) (node (lf 1062963875027648652) (lf 1318932) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2007157) (lf 82466727706644) (lf 2007157) (lf 2007157))) (node (node (lf 927837191354310794) (lf 900809546141335580) (lf 134154512400466) (lf 927837191354310794)) (node (lf 8120639543) (lf 9372080988917983051816) (lf 8120639543) (lf 8120639543)) (node (lf 134704470319301) (lf 141303753916466) (lf 134704470319301) (lf 134704470319301)) (node (lf 1144052860663447738) (lf 909835981346619412) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 972878685320454294) (lf 963865988708352046) (lf 9224434997425697816650) (lf 972878685320454294)) (node (lf 12819325111) (lf 9372062977818008420398) (lf 12819325111) (lf 12819325111)) (node (lf 67626072629275) (lf 1125976880844013580) (lf 67626072629275) (lf 67626072629275)) (node (lf 3277079) (lf 137449020801046) (lf 3277079) (lf 3277079))) (node (node (lf 1319069) (lf 1135020366734786638) (lf 1319069) (lf 1319069)) (node (lf 57730333745223) (lf 9298140911126400680014) (lf 57730333745223) (lf 57730333745223)) (node (lf 1621361843598065704) (lf 675618016813301774) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3293515) (lf 1098969576328445988) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13423149200) (lf 3473791) (lf 7748524314949199642662) (lf 13423149200)) (node (lf 11879653521) (lf 8855419025868775440412) (lf 11879653521) (lf 11879653521)) (node (lf 113813011087502) (lf 1157540563022135318) (lf 113813011087502) (lf 113813011087502)) (node (lf 2023543) (lf 3355738132) (lf 2023543) (lf 2023543))) (node (node (lf 114910844559501) (lf 900809546275553310) (lf 945863679390810162) (lf 114910844559501)) (node (lf 9150418326558640242840) (lf 9371873825534146887724) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 103367511432038939215151126) (lf 1157554859894734918) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139105067245805) (lf 1126015363751493652) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 120409073885339) (lf 1116991674574110772) (lf 120409073885339) (lf 120409073885339)) (node (lf 96718788214909369626001440) (lf 8855364996966898057270) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369941) (lf 747674511339733004) (lf 8389369941) (lf 8389369941)) (node (lf 3490077) (lf 909809595483504662) (lf 3490077) (lf 3490077))) (node (node (lf 127005875314855) (lf 1144034163059310682) (lf 127005875314855) (lf 127005875314855)) (node (lf 15638012101) (lf 9298276023513268551766) (lf 15638012101) (lf 15638012101)) (node (lf 8255266891) (lf 1125977980355772430) (lf 8255266891) (lf 8255266891)) (node (lf 3490135) (lf 111055640870948) (lf 3490135) (lf 3490135)))) (node (node (node (lf 95117487743115) (lf 963859940119330832) (lf 13153894450) (lf 95117487743115)) (node (lf 64324987297813) (lf 8855355976573503766558) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027432137) (lf 294945) (lf 14027432137) (lf 14027432137)) (node (lf 1144050661371592886) (lf 1107976775717404692) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 30238650343447) (lf 837761900606865448) (lf 1126027458379579442) (lf 30238650343447)) (node (lf 4094124085) (lf 7600878309163263246382) (lf 4094124085) (lf 4094124085)) (node (lf 1108004270018969750) (lf 1157562557281550418) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 140754603163894) (lf 7453178242589612261398) (lf 140754603163894) (lf 140754603163894))) (node (node (lf 85837127663781805736280084) (lf 918836589504331834) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9445588753034933305504) (lf 9371927876426256826426) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778329) (lf 8707745985290935238668) (lf 778329) (lf 778329)) (node (lf 3457327) (lf 1098962979258662938) (lf 3457327) (lf 3457327))) (node (node (lf 128105521160359) (lf 8855211853688846254096) (lf 128105521160359) (lf 128105521160359)) (node (lf 120410416439435) (lf 141304022384673) (lf 120410416439435) (lf 120410416439435)) (node (lf 132507057627309) (lf 9530359822) (lf 132507057627309) (lf 132507057627309)) (node (lf 3260771) (lf 909835981346619428) (lf 3260771) (lf 3260771)))) (node (node (node (lf 43433863553039) (lf 918823944382414872) (lf 135253084520516) (lf 43433863553039)) (node (lf 93696104730989123407757334) (lf 7379517376979811090472) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 120410819158163) (lf 1157560355305472038) (lf 120410819158163) (lf 120410819158163)) (node (lf 9445854497302006923448) (lf 115454224252948) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 118209782210711) (lf 918828892922937388) (lf 1107993268392411204) (lf 118209782210711)) (node (lf 16980091061) (lf 7896134300734210031662) (lf 16980091061) (lf 16980091061)) (node (lf 14564384921) (lf 7305550241306580729868) (lf 14564384921) (lf 14564384921)) (node (lf 3416479) (lf 7748380190965030502422) (lf 3416479) (lf 3416479))) (node (node (lf 86441664369572614550798358) (lf 1117002669690388552) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1468220762757857351) (lf 8855365009061525962828) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1597603) (lf 78068681179150) (lf 1597603) (lf 1597603)) (node (lf 3506497) (lf 137449289236506) (lf 3506497) (lf 3506497))) (node (node (lf 1062952877965025420) (lf 7896026202248525037592) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 100344827939109294114947084) (lf 141296773922830) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1974385) (lf 891790798927478798) (lf 1974385) (lf 1974385)) (node (lf 3539313) (lf 127550731649060) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 172045) (lf 3342715) (lf 135251071254566) (lf 172045)) (node (lf 3288702993) (lf 9371756723147742019612) (lf 3288702993) (lf 3288702993)) (node (lf 61028197556239) (lf 115454224113684) (lf 61028197556239) (lf 61028197556239)) (node (lf 68727329169461) (lf 945838390622994452) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10035389081661512728588) (lf 963859940924637212) (lf 135255500439656) (lf 10035389081661512728588)) (node (lf 8120639529) (lf 9371729710346070769708) (lf 8120639529) (lf 8120639529)) (node (lf 134154915848402) (lf 945863679390810145) (lf 134154915848402) (lf 134154915848402)) (node (lf 1144052309766652090) (lf 1098987168514752532) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 50031738724379) (lf 1135002774548742190) (lf 9076861061328427384936) (lf 50031738724379)) (node (lf 12819292335) (lf 8855355988668131672116) (lf 12819292335) (lf 12819292335)) (node (lf 120410684874907) (lf 84671790792716) (lf 120410684874907) (lf 120410684874907)) (node (lf 3408153) (lf 1044917583901769750) (lf 3408153) (lf 3408153))) (node (node (lf 29140078370853) (lf 1080980469741125716) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912455614661) (lf 9372026966613175435342) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835670185) (lf 7453178238191565750286) (lf 136904835670185) (lf 136904835670185)) (node (lf 3490125) (lf 13153894436) (lf 3490125) (lf 3490125)))) (node (node (node (lf 10403029131) (lf 734172510832263184) (lf 9002956955159259398182) (lf 10403029131)) (node (lf 32439284441139) (lf 9372026939125384740892) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965263) (lf 1157562553255018518) (lf 7583965263) (lf 7583965263)) (node (lf 69826975031351) (lf 115454224138260) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14161207443) (lf 954852741804097566) (lf 1062958370958917682) (lf 14161207443)) (node (lf 34638576115739) (lf 8855419034664868462636) (lf 34638576115739) (lf 34638576115739)) (node (lf 135804250415315) (lf 1157540566511796298) (lf 135804250415315) (lf 135804250415315)) (node (lf 1153060609606975676) (lf 1108013059601661972) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 120407194820747) (lf 900819991971561526) (lf 120407194820747) (lf 120407194820747)) (node (lf 1564833) (lf 9372080996614564446262) (lf 1564833) (lf 1564833)) (node (lf 8389369885) (lf 108861046964236) (lf 8389369885) (lf 8389369885)) (node (lf 3473695) (lf 9076743922658138800150) (lf 3473695) (lf 3473695))) (node (node (lf 1035927981531652258) (lf 1144046257687216240) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1663051) (lf 9372026973210245202010) (lf 1663051) (lf 1663051)) (node (lf 137454793089226) (lf 7453232281387094294542) (lf 137454793089226) (lf 137454793089226)) (node (lf 3440987) (lf 7382384676) (lf 3440987) (lf 3440987)))) (node (node (node (lf 95118293082253) (lf 1134996725959720976) (lf 15570108466) (lf 95118293082253)) (node (lf 16376070325) (lf 9371900839435329765406) (lf 16376070325) (lf 16376070325)) (node (lf 14027399313) (lf 141300532297764) (lf 14027399313) (lf 14027399313)) (node (lf 66528440393833) (lf 13288128532) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1252030385236410391) (lf 954855490918711336) (lf 137447141654578) (lf 1252030385236410391)) (node (lf 4094074925) (lf 8043618181331607306286) (lf 4094074925) (lf 4094074925)) (node (lf 5973401673) (lf 1157560359734657128) (lf 5973401673) (lf 5973401673)) (node (lf 2105473) (lf 82466727821334) (lf 2105473) (lf 2105473))) (node (node (lf 87971467575436) (lf 981886984287633466) (lf 87971467575436) (lf 87971467575436)) (node (lf 1728707) (lf 9298276008120105762874) (lf 1728707) (lf 1728707)) (node (lf 729169) (lf 9076689873965052117004) (lf 729169) (lf 729169)) (node (lf 3309875) (lf 747682207921127450) (lf 3309875) (lf 3309875))) (node (node (lf 1044936280432255142) (lf 7600959357463881646096) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 8634058123378647646346) (lf 1157516373094875148) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1080994218401956012) (lf 891790796242960398) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3211625) (lf 1098987168514752548) (lf 3211625) (lf 3211625)))) (node (node (node (lf 96216999387275) (lf 981874339165716504) (lf 129755660517446) (lf 96216999387275)) (node (lf 105015642742935) (lf 9297996775047603634216) (lf 105015642742935) (lf 105015642742935)) (node (lf 981901281160872082) (lf 17248583748) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 69827377979451) (lf 134148203626516) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 963870386419859607) (lf 981879287706239020) (lf 8707809067571555745862) (lf 963870386419859607)) (node (lf 9298010295745849426076) (lf 9371873826633658515502) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16711885001) (lf 9076437672385918910476) (lf 16711885001) (lf 16711885001)) (node (lf 3547567) (lf 9076545764274534137878) (lf 3547567) (lf 3547567))) (node (node (lf 105014032031895) (lf 954875282128011340) (lf 105014032031895) (lf 105014032031895)) (node (lf 118211393167559) (lf 9298122895628379537484) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638257831) (lf 1044913185855012878) (lf 15638257831) (lf 15638257831)) (node (lf 3211591) (lf 7748515301152875118618) (lf 3211591) (lf 3211591))) (node (node (lf 61026049777679) (lf 9150666008041444212760) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724082829) (lf 1157536164438687758) (lf 114912724082829) (lf 114912724082829)) (node (lf 111225898279995991998988336) (lf 8707773007988211138574) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3211639) (lf 1099008059235991588) (lf 3211639) (lf 3211639))))) (node (node (node (node (lf 565269) (lf 3441021) (lf 1044926379994791974) (lf 565269)) (node (lf 7583703057) (lf 9371846795140289593372) (lf 7583703057) (lf 7583703057)) (node (lf 114912858300615) (lf 17247879188) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104933028053) (lf 1107967979624251412) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 9731956877) (lf 1144003926019784732) (lf 137454792163436) (lf 9731956877)) (node (lf 12416639129) (lf 8855247897879028072492) (lf 12416639129) (lf 12416639129)) (node (lf 48934106587207) (lf 1157554859760517188) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727732019261) (lf 1062960569982205972) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1270064576834289691) (lf 900818892459933748) (lf 9076897092324469669996) (lf 1270064576834289691)) (node (lf 17114325167) (lf 8855419039062914973748) (lf 17114325167) (lf 17114325167)) (node (lf 120410617757850) (lf 882782497342259212) (lf 120410617757850) (lf 120410617757850)) (node (lf 3522841) (lf 7748515298953851863062) (lf 3522841) (lf 3522841))) (node (node (lf 1368103) (lf 981902377450422358) (lf 1368103) (lf 1368103)) (node (lf 14027399367) (lf 9371927890719907987540) (lf 14027399367) (lf 14027399367)) (node (lf 1117020816129196200) (lf 9529753614) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3227987) (lf 15570108452) (lf 3227987) (lf 3227987)))) (node (node (node (lf 13624369291) (lf 783715955024183312) (lf 1062940778907402278) (lf 13624369291)) (node (lf 1482805) (lf 9371720695450234617886) (lf 1482805) (lf 1482805)) (node (lf 5436448785) (lf 891797397272313882) (lf 5436448785) (lf 5436448785)) (node (lf 1684415537855774774) (lf 137447141048340) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 29139004497941) (lf 1080953531370700830) (lf 1126008766681628722) (lf 29139004497941)) (node (lf 138001394393243) (lf 9298239971626505338924) (lf 138001394393243) (lf 138001394393243)) (node (lf 135804250415255) (lf 141300801060938) (lf 135804250415255) (lf 135804250415255)) (node (lf 69827243729007) (lf 135247849963540) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 8043492070650799079562) (lf 954863187500105782) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1548449) (lf 8043708259921224646714) (lf 1548449) (lf 1548449)) (node (lf 6376087583) (lf 9396142092) (lf 6376087583) (lf 6376087583)) (node (lf 3211559) (lf 1107967979624972310) (lf 3211559) (lf 3211559))) (node (node (lf 57727112241189) (lf 1144050655733727352) (lf 57727112241189) (lf 57727112241189)) (node (lf 1486246156383649867) (lf 9298276037806919712880) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 62129722466349) (lf 9224119712466432475150) (lf 62129722466349) (lf 62129722466349)) (node (lf 3440993) (lf 891820483057057828) (lf 3440993) (lf 3440993)))) (node (node (node (lf 774704907479523466) (lf 756694357796782104) (lf 16509747250) (lf 774704907479523466)) (node (lf 31339772796967) (lf 9372026940224896368670) (lf 31339772796967) (lf 31339772796967)) (node (lf 50033618231379) (lf 141304022384676) (lf 50033618231379) (lf 50033618231379)) (node (lf 113643749955258445145505848) (lf 15838576660) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 100615582834835) (lf 1116985077504344104) (lf 8707755023276515573828) (lf 100615582834835)) (node (lf 8389107757) (lf 9371783754641110941742) (lf 8389107757) (lf 8389107757)) (node (lf 8120901717) (lf 1157562559026380908) (lf 8120901717) (lf 8120901717)) (node (lf 1056881) (lf 945838390623109142) (lf 1056881) (lf 1056881))) (node (node (lf 1302559) (lf 1144016570873266234) (lf 1302559) (lf 1302559)) (node (lf 1459212463857270853) (lf 9298077857433082495048) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 2105553) (lf 1062926485256241164) (lf 2105553) (lf 2105553)) (node (lf 3391803) (lf 107762474844186) (lf 3391803) (lf 3391803))) (node (node (lf 90673421238059478307602444) (lf 9372026932528314974224) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928551710789) (lf 1157532865769537548) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129856929839) (lf 1098956382189010958) (lf 62129856929839) (lf 62129856929839)) (node (lf 3285391) (lf 111058056986660) (lf 3285391) (lf 3285391)))) (node (node (node (lf 113811198713999) (lf 1144003925751349272) (lf 127556905664586) (lf 113811198713999)) (node (lf 855785096552431766) (lf 9298059825442386935848) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 46734814781461) (lf 17248878696) (lf 46734814781461) (lf 46734814781461)) (node (lf 13946306040904549089338) (lf 909834881834975252) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 10330428900450345598996) (lf 1144008874291871788) (lf 9076861042636729712710) (lf 10330428900450345598996)) (node (lf 4228341791) (lf 9298122879135705120814) (lf 4228341791) (lf 4228341791)) (node (lf 1794139) (lf 76969169551372) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 108861718052886) (lf 3293455) (lf 3293455))) (node (node (lf 855771900802187414) (lf 1117004868713644108) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 963883583378350274) (lf 9372062994310682837068) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1108013067185733798) (lf 1107963581577723918) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3342663) (lf 11140382756) (lf 3342663) (lf 3342663))) (node (node (lf 855780697969049742) (lf 9372080980121890029592) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 130306155323589) (lf 141296774529038) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057856689) (lf 1044913186258354190) (lf 132507057856689) (lf 132507057856689)) (node (lf 3342711) (lf 137447141654564) (lf 3342711) (lf 3342711))))) (node (node (node (node (lf 13490266257) (lf 3359103) (lf 7748515307749944885286) (lf 13490266257)) (node (lf 16174686383) (lf 9371873816738053865500) (lf 16174686383) (lf 16174686383)) (node (lf 114363102478534) (lf 141297310793750) (lf 114363102478534) (lf 114363102478534)) (node (lf 138555110105300) (lf 909811792090447892) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 14026940559) (lf 810737553727979550) (lf 135256305746036) (lf 14026940559)) (node (lf 16711622837) (lf 7600977387255553949740) (lf 16711622837) (lf 16711622837)) (node (lf 65426781003799) (lf 1157560357318737988) (lf 65426781003799) (lf 65426781003799)) (node (lf 114852675792889672658419772) (lf 1044950569250865172) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 102814874558611) (lf 954870335466537012) (lf 102814874558611) (lf 102814874558611)) (node (lf 516145) (lf 9297996782744185028662) (lf 516145) (lf 516145)) (node (lf 6241869909) (lf 1107962482066227212) (lf 6241869909) (lf 6241869909)) (node (lf 3375389) (lf 9002902903167637831702) (lf 3375389) (lf 3375389))) (node (node (lf 161631833489447) (lf 1144031964036055126) (lf 161631833489447) (lf 161631833489447)) (node (lf 128107132035269) (lf 8855419057754612645974) (lf 128107132035269) (lf 128107132035269)) (node (lf 8255283307) (lf 1044913185855143950) (lf 8255283307) (lf 8255283307)) (node (lf 3391829) (lf 16509747236) (lf 3391829) (lf 3391829)))) (node (node (node (lf 42333143965709) (lf 900809545336029200) (lf 1125991174495911974) (lf 42333143965709)) (node (lf 64325524299827) (lf 6715425577628246376478) (lf 64325524299827) (lf 64325524299827)) (node (lf 14027448525) (lf 141297579835418) (lf 14027448525) (lf 14027448525)) (node (lf 140204310192311) (lf 891803990382395412) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 46732801155093) (lf 774711505823563816) (lf 1108000964973576242) (lf 46732801155093)) (node (lf 1126004373065261210) (lf 7600869301964008489006) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 135804116066455) (lf 1157552661676752978) (lf 135804116066455) (lf 135804116066455)) (node (lf 115457138711704186634616894) (lf 6125012669280108625942) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 15944730714125) (lf 1116992774085738550) (lf 15944730714125) (lf 15944730714125)) (node (lf 2105529) (lf 8855392020763685584954) (lf 2105529) (lf 2105529)) (node (lf 8523604047) (lf 891789696731332620) (lf 8523604047) (lf 8523604047)) (node (lf 3326247) (lf 10335059994) (lf 3326247) (lf 3326247))) (node (node (lf 10920940896786848227364) (lf 9371648630159615164432) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 113813212455051) (lf 141300398063649) (lf 113813212455051) (lf 113813212455051)) (node (lf 139104396091627) (lf 111060204470286) (lf 139104396091627) (lf 139104396091627)) (node (lf 3539297) (lf 107759522054180) (lf 3539297) (lf 3539297)))) (node (node (node (lf 918828892453732493) (lf 819744752580083736) (lf 127556503011396) (lf 918828892453732493)) (node (lf 65424633258023) (lf 7600842277067709333544) (lf 65424633258023) (lf 65424633258023)) (node (lf 185823505580115) (lf 1157532867514368038) (lf 185823505580115) (lf 185823505580115)) (node (lf 136905775456473) (lf 16778215444) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 118209782161559) (lf 810742501865848876) (lf 9224317900536851087428) (lf 118209782161559)) (node (lf 12685107357) (lf 9150485876150976970798) (lf 12685107357) (lf 12685107357)) (node (lf 8120901657) (lf 1157562559563251828) (lf 8120901657) (lf 8120901657)) (node (lf 2105585) (lf 1098960780235407382) (lf 2105585) (lf 2105585))) (node (node (lf 52228882882575) (lf 954873083104755784) (lf 52228882882575) (lf 52228882882575)) (node (lf 116561655931074) (lf 9150548940839411433544) (lf 116561655931074) (lf 116561655931074)) (node (lf 1892547) (lf 675618010907705358) (lf 1892547) (lf 1892547)) (node (lf 3375425) (lf 127553684439066) (lf 3375425) (lf 3375425))) (node (node (lf 129754989985965) (lf 9371648634557661675544) (lf 129754989985965) (lf 129754989985965)) (node (lf 44535388872717) (lf 1157560353560641548) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438324271) (lf 882783599672721422) (lf 69826438324271) (lf 69826438324271)) (node (lf 3441009) (lf 115456103563300) (lf 3441009) (lf 3441009)))) (node (node (node (lf 113811198828687) (lf 783715955829489692) (lf 135253487173706) (lf 113811198828687)) (node (lf 1107989974220062870) (lf 9150548923247225389096) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 102762974726248130400632852) (lf 17248993398) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204578791643) (lf 107759522054164) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 10330573028833030774804) (lf 900815593925050414) (lf 1044946171607187530) (lf 10330573028833030774804)) (node (lf 8523341879) (lf 9150666020136072118318) (lf 8523341879) (lf 8523341879)) (node (lf 52232909905995) (lf 1062926485121302540) (lf 52232909905995) (lf 52232909905995)) (node (lf 3457297) (lf 129752439291926) (lf 3457297) (lf 3457297))) (node (node (lf 270365) (lf 963883580894396494) (lf 270365) (lf 270365)) (node (lf 1646665) (lf 9150548944137946316878) (lf 1646665) (lf 1646665)) (node (lf 62129453998121) (lf 82472901722126) (lf 62129453998121) (lf 62129453998121)) (node (lf 3539273) (lf 909818389160312868) (lf 3539273) (lf 3539273))) (node (node (lf 855780697969049742) (lf 7527046286976412385308) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1062963875027697860) (lf 141297310679060) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1153054011597586608) (lf 1107963581578461198) (lf 1153054011597586608) (lf 1153054011597586608)) (node (lf 3449251) (lf 107763280150566) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 1335443) (lf 3219847) (lf 129753513033766) (lf 1335443)) (node (lf 3288719377) (lf 9371729701549977747484) (lf 3288719377) (lf 3288719377)) (node (lf 1695823) (lf 2105364) (lf 1695823) (lf 1695823)) (node (lf 68727597867093) (lf 882787994900283412) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1187857) (lf 918823944650850332) (lf 135254024044626) (lf 1187857)) (node (lf 3825639465) (lf 7527055302971760164908) (lf 3825639465) (lf 3825639465)) (node (lf 134704738771141) (lf 141304022384690) (lf 134704738771141) (lf 134704738771141)) (node (lf 1144052860663316666) (lf 945864778902454292) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1269787) (lf 981880387217866798) (lf 1108000964973805650) (lf 1269787)) (node (lf 12819325103) (lf 9372080992216517935150) (lf 12819325103) (lf 12819325103)) (node (lf 104576584825608357357961242) (lf 675616912335618060) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293463) (lf 882787994900512790) (lf 3293463) (lf 3293463))) (node (node (lf 1319065) (lf 1144027565989544014) (lf 1319065) (lf 1319065)) (node (lf 12101460473106039095364) (lf 9371927887421373104206) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 136905372803273) (lf 9076473702282449567758) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375437) (lf 1107976775717404708) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13423149208) (lf 3506559) (lf 9076689888258703278118) (lf 13423149208)) (node (lf 16174686377) (lf 9298140883638609985564) (lf 16174686377) (lf 16174686377)) (node (lf 1712209) (lf 1157552657650221078) (lf 1712209) (lf 1712209)) (node (lf 69827109511255) (lf 107756703219732) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14027202705) (lf 900827138461597726) (lf 1098986069003108402) (lf 14027202705)) (node (lf 1531963) (lf 9298113870836938735660) (lf 1531963) (lf 1531963)) (node (lf 103367511405016791359471638) (lf 141300532625478) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 139105067245757) (lf 1062977062656868372) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 102815008776339) (lf 1135006073083625524) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564861) (lf 9150666024534118629430) (lf 1564861) (lf 1564861)) (node (lf 6241820701) (lf 9076545758776975998988) (lf 6241820701) (lf 6241820701)) (node (lf 3359007) (lf 9076707893861119770646) (lf 3359007) (lf 3359007))) (node (node (lf 819750800968704162) (lf 1117024659922944112) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 15638077641) (lf 9372081014206750490710) (lf 15638077641) (lf 15638077641)) (node (lf 16846266603) (lf 91268994875406) (lf 16846266603) (lf 16846266603)) (node (lf 3539287) (lf 115454224252964) (lf 3539287) (lf 3539287)))) (node (node (node (lf 112709673787531) (lf 981874338628845584) (lf 13288128562) (lf 112709673787531)) (node (lf 12617973941) (lf 9298077834343338311710) (lf 12617973941) (lf 12617973941)) (node (lf 16174948557) (lf 1318948) (lf 16174948557) (lf 16174948557)) (node (lf 1117028512710705334) (lf 1125991174495322132) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 47830836387863) (lf 900812295390167080) (lf 1099008059235991602) (lf 47830836387863)) (node (lf 4094124077) (lf 7896026214343152943150) (lf 4094124077) (lf 4094124077)) (node (lf 1108003719927611542) (lf 1157554862176436328) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153061709118619838) (lf 9076491721079005593622) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 85837127663781805736280076) (lf 927843788759089210) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1614019) (lf 9150666026733141884986) (lf 1614019) (lf 1614019)) (node (lf 778321) (lf 882782500161093644) (lf 778321) (lf 778321)) (node (lf 3162419) (lf 1107970178647621658) (lf 3162419) (lf 3162419))) (node (node (lf 15637749927) (lf 9371720687753653223440) (lf 15637749927) (lf 15637749927)) (node (lf 8634058124478226456770) (lf 1157503178955145228) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 139104127393965) (lf 134149948997646) (lf 139104127393965) (lf 139104127393965)) (node (lf 3309923) (lf 945864778902454308) (lf 3309923) (lf 3309923)))) (node (node (node (lf 43433863667727) (lf 927831143637172248) (lf 137452107808836) (lf 43433863667727)) (node (lf 101717107859607) (lf 8855256902879259574312) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410953375891) (lf 1157562554328760358) (lf 120410953375891) (lf 120410953375891)) (node (lf 9445854496202495295672) (lf 127550328553492) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 819742003801809042) (lf 927836092177694764) (lf 9224480030123436720196) (lf 819742003801809042)) (node (lf 12684992669) (lf 8855364992568851546158) (lf 12684992669) (lf 12684992669)) (node (lf 14564368585) (lf 8559928838321111941132) (lf 14564368585) (lf 14564368585)) (node (lf 3449251) (lf 8707610882799672016918) (lf 3449251) (lf 3449251))) (node (node (lf 86441664369572614550798350) (lf 1135017068199903304) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 179225630408775) (lf 9298086866831360507980) (lf 179225630408775) (lf 179225630408775)) (node (lf 128658297077922) (lf 882783596853755918) (lf 128658297077922) (lf 128658297077922)) (node (lf 3522881) (lf 891797393312727066) (lf 3522881) (lf 3522881))) (node (node (lf 1433647) (lf 9298077831044803428376) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114897932) (lf 9530515470) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856946281) (lf 9076689875064563744782) (lf 62129856946281) (lf 62129856946281)) (node (lf 3178869) (lf 1108013059601661988) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 303117) (lf 3375485) (lf 137450094542886) (lf 303117)) (node (lf 7583703085) (lf 7896026204447548293148) (lf 7583703085) (lf 7583703085)) (node (lf 61028197523471) (lf 141301337702420) (lf 61028197523471) (lf 61028197523471)) (node (lf 1675407239156768820) (lf 1044917583901540372) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 82209907429036952849072140) (lf 1080953531236483100) (lf 137454523727976) (lf 82209907429036952849072140)) (node (lf 8120639513) (lf 6862999537914772619308) (lf 8120639513) (lf 8120639513)) (node (lf 134154714497220) (lf 1044942874347372612) (lf 134154714497220) (lf 134154714497220)) (node (lf 2072701) (lf 1107994367903711252) (lf 2072701) (lf 2072701))) (node (node (lf 50031738740763) (lf 1144009973803499566) (lf 1099005860212752488) (lf 50031738740763)) (node (lf 12819292319) (lf 9371864822732938641460) (lf 12819292319) (lf 12819292319)) (node (lf 138003407855771) (lf 747674506507878412) (lf 138003407855771) (lf 138003407855771)) (node (lf 3424537) (lf 1098960780235522070) (lf 3424537) (lf 3424537))) (node (node (lf 3020234789) (lf 1117009266760155220) (lf 3020234789) (lf 3020234789)) (node (lf 119310502125765) (lf 9372062995410194464846) (lf 119310502125765) (lf 119310502125765)) (node (lf 1117024664621465800) (lf 8559982882616152113166) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3359055) (lf 13288128548) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13624254603) (lf 734173610343907344) (lf 9076743931454231822374) (lf 13624254603)) (node (lf 168228903354419) (lf 9372062967922403770396) (lf 168228903354419) (lf 168228903354419)) (node (lf 5436465169) (lf 10335821850) (lf 5436465169) (lf 5436465169)) (node (lf 1684415537923154006) (lf 129749620129812) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 14161240211) (lf 954870333990141982) (lf 108859033698354) (lf 14161240211)) (node (lf 67623924949019) (lf 9298140892434703007788) (lf 67623924949019) (lf 67623924949019)) (node (lf 119311441748119) (lf 1157552661139882058) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153060609606910140) (lf 129749754937364) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 120409073901723) (lf 918834390481076278) (lf 120409073901723) (lf 120409073901723)) (node (lf 2105535) (lf 8855355991966666555450) (lf 2105535) (lf 2105535)) (node (lf 6376087639) (lf 111060070252556) (lf 6376087639) (lf 6376087639)) (node (lf 3490079) (lf 1044917584304865302) (lf 3490079) (lf 3490079))) (node (node (lf 1384489) (lf 1144046259834699888) (lf 1384489) (lf 1384489)) (node (lf 50033081294923) (lf 9298276025712291807322) (lf 50033081294923) (lf 50033081294923)) (node (lf 1941613) (lf 747675610851360782) (lf 1941613) (lf 1941613)) (node (lf 3318163) (lf 134148203626532) (lf 3318163) (lf 3318163)))) (node (node (node (lf 112710479126669) (lf 1144003925214478352) (lf 15838576690) (lf 112710479126669)) (node (lf 16376103093) (lf 8855419026968287068190) (lf 16376103093) (lf 16376103093)) (node (lf 16174948497) (lf 141302814277668) (lf 16174948497) (lf 16174948497)) (node (lf 66528305946681) (lf 13556596756) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1252047979033067543) (lf 963862690173468712) (lf 1108019656671526962) (lf 1252047979033067543)) (node (lf 4094074909) (lf 8855274920576303972398) (lf 4094074909) (lf 4094074909)) (node (lf 8120901719) (lf 1157562558757945448) (lf 8120901719) (lf 8120901719)) (node (lf 1056895) (lf 882787994900398102) (lf 1056895) (lf 1056895))) (node (node (lf 103364831715482) (lf 1080966176089964602) (lf 103364831715482) (lf 103364831715482)) (node (lf 1613893) (lf 9372062984415078187066) (lf 1613893) (lf 1613893)) (node (lf 106390194915959185433296928) (lf 8707809035685718540300) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3326259) (lf 9002758790178584969242) (lf 3326259) (lf 3326259))) (node (node (lf 1417261) (lf 8855364976076177129488) (lf 1417261) (lf 1417261)) (node (lf 8634058124478159274122) (lf 17248124940) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135037413930401964) (lf 909805195020877838) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3178861) (lf 1107994367903711268) (lf 3178861) (lf 3178861)))) (node (node (node (lf 113809185431691) (lf 1080953530968047640) (lf 13288456262) (lf 113809185431691)) (node (lf 135802505322663) (lf 9371783751342576058408) (lf 135802505322663) (lf 135802505322663)) (node (lf 981902380672499858) (lf 17248600134) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 68727731871803) (lf 135247849472020) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 963870386419851410) (lf 1080958479508570156) (lf 9076743949046417866822) (lf 963870386419851410)) (node (lf 1564735) (lf 9150539919346505515054) (lf 1564735) (lf 1564735)) (node (lf 14564270233) (lf 675616911396077580) (lf 14564270233) (lf 14564270233)) (node (lf 3383707) (lf 9224119716864478986262) (lf 3383707) (lf 3383707))) (node (node (lf 105014032031887) (lf 963882481382768716) (lf 105014032031887) (lf 105014032031887)) (node (lf 127007486189767) (lf 8855419052257054507084) (lf 127007486189767) (lf 127007486189767)) (node (lf 16577781959) (lf 1062927584632930318) (lf 16577781959) (lf 16577781959)) (node (lf 3227975) (lf 9076680874462378754074) (lf 3227975) (lf 3227975))) (node (node (lf 11142328850567662002190) (lf 9372026936926361485336) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 130305886871749) (lf 1157552657113350158) (lf 130305886871749) (lf 130305886871749)) (node (lf 111225898279995991730552880) (lf 909805197436993550) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3252619) (lf 1108015258624950308) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 565285) (lf 3473789) (lf 1062940778772709414) (lf 565285)) (node (lf 11879702701) (lf 7822338307344378200092) (lf 11879702701) (lf 11879702701)) (node (lf 114912858300559) (lf 134148203487252) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104933028021) (lf 1125982378402168852) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 97316511015053) (lf 756694358199435294) (lf 16375513198) (lf 97316511015053)) (node (lf 16711622839) (lf 7527109346167288709164) (lf 16711622839) (lf 16711622839)) (node (lf 48934106587159) (lf 141300398407748) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727329366109) (lf 111058056986644) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 87421711769747) (lf 918833290969448500) (lf 87421711769747) (lf 87421711769747)) (node (lf 17114325151) (lf 9372026952319524274228) (lf 17114325151) (lf 17114325151)) (node (lf 137453652033690) (lf 891789696731217932) (lf 137453652033690) (lf 137453652033690)) (node (lf 3244315) (lf 8560172038198548529174) (lf 3244315) (lf 3244315))) (node (node (lf 30239724216359) (lf 1080981569252753494) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107668906183) (lf 9372026969911710318676) (lf 128107668906183) (lf 128107668906183)) (node (lf 1117024664621220008) (lf 78068681310222) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3277139) (lf 15838576676) (lf 3277139) (lf 3277139)))) (node (node (node (lf 909811796654784651) (lf 810737552788455440) (lf 9224434977634488516646) (lf 909811796654784651)) (node (lf 31339638579237) (lf 7379481342685233922078) (lf 31339638579237) (lf 31339638579237)) (node (lf 7583965257) (lf 1157536165243994138) (lf 7583965257) (lf 7583965257)) (node (lf 140204444672215) (lf 11140382740) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 46731190542357) (lf 1116982328389730334) (lf 111058056986674) (lf 46731190542357)) (node (lf 138001528610971) (lf 9372026947921477763116) (lf 138001528610971) (lf 138001528610971)) (node (lf 135804116164807) (lf 1157559258209747018) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827243728991) (lf 1108019656671526932) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 8043618171440365453450) (lf 963870386754863158) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 2105533) (lf 8855364999165921312826) (lf 2105533) (lf 2105533)) (node (lf 6376054863) (lf 134149814779916) (lf 6376054863) (lf 6376054863)) (node (lf 3227943) (lf 1125982378402889750) (lf 3227943) (lf 3227943))) (node (node (lf 57727649128487) (lf 1144052854756982908) (lf 57727649128487) (lf 57727649128487)) (node (lf 1486246157188956235) (lf 9372063014101892137072) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 68726792233005) (lf 9529868302) (lf 68726792233005) (lf 68726792233005)) (node (lf 3473761) (lf 945863679390810148) (lf 3473761) (lf 3473761)))) (node (node (node (lf 918820095555379338) (lf 774708756306296856) (lf 108864805060676) (lf 918820095555379338)) (node (lf 65424767508519) (lf 9298275992726942973982) (lf 65424767508519) (lf 65424767508519)) (node (lf 1522266157846528083) (lf 11141390374) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 113643749955257345633878072) (lf 901140) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 118207768879251) (lf 1134999476013858856) (lf 9076689904751377694788) (lf 118207768879251)) (node (lf 8389107741) (lf 7600959373956556062766) (lf 8389107741) (lf 8389107741)) (node (lf 5973385241) (lf 141303619682414) (lf 5973385241) (lf 5973385241)) (node (lf 2105599) (lf 1044917583901655062) (lf 2105599) (lf 2105599))) (node (node (lf 17044242358287) (lf 918844286085726280) (lf 17044242358287) (lf 17044242358287)) (node (lf 117111747322053) (lf 8855365006862502707272) (lf 117111747322053) (lf 117111747322053)) (node (lf 140751985574048) (lf 9003074034455920082956) (lf 140751985574048) (lf 140751985574048)) (node (lf 3506491) (lf 108861986488346) (lf 3506491) (lf 3506491))) (node (node (lf 130304007577741) (lf 9298275985030361579536) (lf 130304007577741) (lf 130304007577741)) (node (lf 42336231399437) (lf 1157552656979132428) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574799) (lf 7305793436785970806798) (lf 69826572574799) (lf 69826572574799)) (node (lf 3309935) (lf 1098989367538040868) (lf 3309935) (lf 3309935)))) (node (node (node (lf 96217938911371) (lf 734173611149213724) (lf 129755928952906) (lf 96217938911371)) (node (lf 1107989974287311014) (lf 9371846801737359360040) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 64327135158293) (lf 17248911468) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204713140443) (lf 945863679390810132) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 10330573015638421454868) (lf 810743601377476654) (lf 1107994367904038982) (lf 10330573015638421454868)) (node (lf 8523341883) (lf 9371909855430677545006) (lf 8523341883) (lf 8523341883)) (node (lf 67626206978131) (lf 882782497342128140) (lf 67626206978131) (lf 67626206978131)) (node (lf 3375377) (lf 111060741341206) (lf 3375377) (lf 3375377))) (node (node (lf 855771900802187406) (lf 1135019267223158860) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1035941177416278210) (lf 9372081008709192351820) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1908841) (lf 5682272792713718054926) (lf 1908841) (lf 1908841)) (node (lf 3424585) (lf 91262820859940) (lf 3424585) (lf 3424585))) (node (node (lf 104465417232550) (lf 9371657643955939688476) (lf 104465417232550) (lf 104465417232550)) (node (lf 114912724033677) (lf 1098956383061966862) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057660081) (lf 9003056021156922195982) (lf 132507057660081) (lf 132507057660081)) (node (lf 3375481) (lf 1126034055449444388) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 13490266265) (lf 3383707) (lf 882796793812254758) (lf 13490266265)) (node (lf 11879686313) (lf 9298113862040845713436) (lf 11879686313) (lf 11879686313)) (node (lf 936862535504150670) (lf 1157516373765963798) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 138555110105268) (lf 945840589646282772) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 114910844559503) (lf 819744752982736926) (lf 137455463252086) (lf 114910844559503)) (node (lf 12416524441) (lf 8043699245025388494892) (lf 12416524441) (lf 12416524441)) (node (lf 52232641372183) (lf 1157562556342026308) (lf 52232641372183) (lf 52232641372183)) (node (lf 114852675792889672658288700) (lf 1062964968028782612) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 120407060603027) (lf 963869287243235380) (lf 120407060603027) (lf 120407060603027)) (node (lf 499761) (lf 8855337975369133785142) (lf 499761) (lf 499761)) (node (lf 6241869901) (lf 91268860657676) (lf 6241869901) (lf 6241869901)) (node (lf 3391773) (lf 9076689879462610255894) (lf 3391773) (lf 3391773))) (node (node (lf 161631833538599) (lf 1080983768276009050) (lf 161631833538599) (lf 161631833538599)) (node (lf 14027399365) (lf 9150666042126304673878) (lf 14027399365) (lf 14027399365)) (node (lf 7315742795) (lf 78072707842062) (lf 7315742795) (lf 7315742795)) (node (lf 3424597) (lf 16778215460) (lf 3424597) (lf 3424597)))) (node (node (node (lf 42334217707533) (lf 918823943845543952) (lf 9076897053841562697766) (lf 42334217707533)) (node (lf 29140480991253) (lf 9371783745845017919518) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027448521) (lf 1157560354500165658) (lf 14027448521) (lf 14027448521)) (node (lf 135805189939383) (lf 945847186716147732) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 46732801187861) (lf 783718705078321192) (lf 127550731649074) (lf 46732801187861)) (node (lf 137451571470490) (lf 7822230230848925761582) (lf 137451571470490) (lf 137451571470490)) (node (lf 1108004270019068102) (lf 141301337931858) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 115457138711704186097745982) (lf 84672461881366) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 51131384569877) (lf 1135007172595253302) (lf 51131384569877) (lf 51131384569877)) (node (lf 1450145) (lf 8855401027962940342330) (lf 1450145) (lf 1450145)) (node (lf 6375989279) (lf 909804095509250060) (lf 6375989279) (lf 6375989279)) (node (lf 3506473) (lf 882790193923653658) (lf 3506473) (lf 3506473))) (node (node (lf 11879653543) (lf 9371657637358869921808) (lf 11879653543) (lf 11879653543)) (node (lf 129207314784459) (lf 141300800765985) (lf 129207314784459) (lf 129207314784459)) (node (lf 139104127639757) (lf 115458251046926) (lf 139104127639757) (lf 139104127639757)) (node (lf 3162467) (lf 1098986069003108388) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1171471) (lf 837759151089598488) (lf 129755526299716) (lf 1171471)) (node (lf 65424633258007) (lf 7895990182247599030312) (lf 65424633258007) (lf 65424633258007)) (node (lf 185823505596499) (lf 1157552658723962918) (lf 185823505596499) (lf 185823505596499)) (node (lf 136905641238745) (lf 107756703334420) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 100615985488019) (lf 819749701120606252) (lf 8707908145663846449220) (lf 100615985488019)) (node (lf 16980091067) (lf 9371846805035894243374) (lf 16980091067) (lf 16980091067)) (node (lf 14564384981) (lf 1157562559697469558) (lf 14564384981) (lf 14564384981)) (node (lf 3252619) (lf 1107967979624366102) (lf 3252619) (lf 3252619))) (node (node (lf 52231030431767) (lf 963880282359513160) (lf 52231030431767) (lf 52231030431767)) (node (lf 116561924366530) (lf 9372026963314640552008) (lf 116561924366530) (lf 116561924366530)) (node (lf 1892515) (lf 78067741655054) (lf 1892515) (lf 1892515)) (node (lf 3408193) (lf 129752707727386) (lf 3408193) (lf 3408193))) (node (node (lf 129754184654988) (lf 9371657641756916432920) (lf 129754184654988) (lf 129754184654988)) (node (lf 59929625468997) (lf 141296773791758) (lf 59929625468997) (lf 59929625468997)) (node (lf 69826438094895) (lf 9076680867865308987406) (lf 69826438094895) (lf 69826438094895)) (node (lf 3457393) (lf 1098993765584617508) (lf 3457393) (lf 3457393)))) (node (node (node (lf 783713206245908618) (lf 810737553593761820) (lf 137452510462026) (lf 783713206245908618)) (node (lf 1515577) (lf 9298140890235679752232) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400518164) (lf 17249026170) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140204578660539) (lf 1098986069003108372) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 12416393367) (lf 918829992434565166) (lf 9076843030437243453514) (lf 12416393367)) (node (lf 4228243487) (lf 9298239972726016966702) (lf 4228243487) (lf 4228243487)) (node (lf 67626072694859) (lf 76973196083212) (lf 67626072694859) (lf 67626072694859)) (node (lf 3490065) (lf 10067230742) (lf 3490065) (lf 3490065))) (node (node (lf 270361) (lf 981897979403911246) (lf 270361) (lf 270361)) (node (lf 48933166964805) (lf 9371909873022863589454) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500509225) (lf 675618012786769934) (lf 66527500509225) (lf 66527500509225)) (node (lf 3195211) (lf 945847186716147748) (lf 3195211) (lf 3195211))) (node (node (lf 104465350049934) (lf 8855211860285916020764) (lf 104465350049934) (lf 104465350049934)) (node (lf 936861435992506508) (lf 141297579147284) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1153054011597390000) (lf 82465788182548) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 3473785) (lf 108862791794726) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 1597587) (lf 3244411) (lf 11140972582) (lf 1597587)) (node (lf 7583703087) (lf 7822230220953321111580) (lf 7583703087) (lf 7583703087)) (node (lf 61028197556295) (lf 17247387668) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727597867061) (lf 891795194289242132) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 26939175854093) (lf 927831143905607708) (lf 137453047332946) (lf 26939175854093)) (node (lf 3825639449) (lf 8855220876281263800364) (lf 3825639449) (lf 3825639449)) (node (lf 1098997070630109380) (lf 1157533969039278148) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9372081034554964132026) (lf 1044943972181000212) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 32437673631771) (lf 1080959579020197934) (lf 9076897078030818508882) (lf 32437673631771)) (node (lf 12819325087) (lf 9371765743541136310324) (lf 12819325087) (lf 12819325087)) (node (lf 104576584825608357357895706) (lf 82472767504396) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326231) (lf 891795194289471510) (lf 3326231) (lf 3326231))) (node (node (lf 1319057) (lf 963886879429279828) (lf 1319057) (lf 1319057)) (node (lf 12101532535098593321030) (lf 9150666037728258162766) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 136905372803241) (lf 84671925010446) (lf 136905372803241) (lf 136905372803241)) (node (lf 3391821) (lf 1125991174495322148) (lf 3391821) (lf 3391821)))) (node (node (node (lf 109962438312080) (lf 3539327) (lf 909818391576526886) (lf 109962438312080)) (node (lf 16174686353) (lf 9371927859933582409756) (lf 16174686353) (lf 16174686353)) (node (lf 5436465229) (lf 1157559254720086038) (lf 5436465229) (lf 5436465229)) (node (lf 69827109511223) (lf 108856349065236) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 7674638256168252850316) (lf 918823944785068062) (lf 1107993268392067122) (lf 7674638256168252850316)) (node (lf 33539064487963) (lf 9371900847131911159852) (lf 33539064487963) (lf 33539064487963)) (node (lf 103367511432038939215052822) (lf 1157560357452955718) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139105067180221) (lf 127550731649044) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 120407194820755) (lf 1144013272338382900) (lf 120407194820755) (lf 120407194820755)) (node (lf 1564857) (lf 9298276005921082507318) (lf 1564857) (lf 1564857)) (node (lf 8389369933) (lf 9395650572) (lf 8389369933) (lf 8389369933)) (node (lf 3408159) (lf 9224281846451064619030) (lf 3408159) (lf 3408159))) (node (node (lf 1035923583082487970) (lf 1135039058432458864) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 15638143177) (lf 9150666044325327929434) (lf 15638143177) (lf 15638143177)) (node (lf 15906726091) (lf 747675606824828942) (lf 15906726091) (lf 15906726091)) (node (lf 3359067) (lf 127550328553508) (lf 3359067) (lf 3359067)))) (node (node (node (lf 112710479093899) (lf 1080953530431176720) (lf 13556596786) (lf 112710479093899)) (node (lf 134153036562613) (lf 8855364983772758523934) (lf 134153036562613) (lf 134153036562613)) (node (lf 14027432081) (lf 2105380) (lf 14027432081) (lf 14027432081)) (node (lf 1144050110474928310) (lf 409620) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 47832447000599) (lf 918826693899681832) (lf 134148204118066) (lf 47832447000599)) (node (lf 4094124061) (lf 9150404811357684154414) (lf 4094124061) (lf 4094124061)) (node (lf 1777753) (lf 141302814326888) (lf 1777753) (lf 1777753)) (node (lf 140754603163838) (lf 747680004066017302) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 85837127663781805736230924) (lf 954865386523361338) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1630403) (lf 9298239979323086733370) (lf 1630403) (lf 1630403)) (node (lf 778273) (lf 9076680866765797359628) (lf 778273) (lf 778273)) (node (lf 3195187) (lf 1125984577425539098) (lf 3195187) (lf 3195187))) (node (node (lf 15637815465) (lf 7895990169053459496976) (lf 15637815465) (lf 15637815465)) (node (lf 8043708269824413548682) (lf 675616918576742412) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1135039063399416012) (lf 135249460641806) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3342691) (lf 1062958370958917668) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1216014782356914191) (lf 954852741401444376) (lf 111063962566726) (lf 1216014782356914191)) (node (lf 135802102669479) (lf 9150404808059149271080) (lf 135802102669479) (lf 135802102669479)) (node (lf 981902380739748034) (lf 1318962) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 2056315) (lf 129749620244500) (lf 2056315) (lf 2056315))) (node (node (lf 963857191877664914) (lf 954857689941966892) (lf 8560199086184591867974) (lf 963857191877664914)) (node (lf 16980091053) (lf 9150512897748741242926) (lf 16980091053) (lf 16980091053)) (node (lf 16711885013) (lf 8707502790911056789516) (lf 16711885013) (lf 16711885013)) (node (lf 3482023) (lf 747680008897871894) (lf 3482023) (lf 3482023))) (node (node (lf 86441664369572614550765582) (lf 1144024267454660680) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 179226167279687) (lf 9298113888429124780108) (lf 179226167279687) (lf 179226167279687)) (node (lf 16577798375) (lf 891790796242714638) (lf 16577798375) (lf 16577798375)) (node (lf 3547567) (lf 1098962979258777626) (lf 3547567) (lf 3547567))) (node (node (lf 26941189316623) (lf 9298122867041077215256) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724082885) (lf 17248141326) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129722695729) (lf 7748542316153569624078) (lf 62129722695729) (lf 62129722695729)) (node (lf 3277173) (lf 1126027458379579428) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 565261) (lf 3391869) (lf 882796790993535014) (lf 565261)) (node (lf 3288670225) (lf 9297996768450533867548) (lf 3288670225) (lf 3288670225)) (node (lf 100949364644900102929465358) (lf 141302814277652) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1675405039931916340) (lf 82470754238484) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 10035389090458612408334) (lf 1116982328255512604) (lf 15838593132) (lf 10035389090458612408334)) (node (lf 12416639157) (lf 7527082324569524437036) (lf 12416639157) (lf 12416639157)) (node (lf 134154915848388) (lf 1157552660737228868) (lf 134154915848388) (lf 134154915848388)) (node (lf 68727732084845) (lf 945866977925742612) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1270064574955225115) (lf 819754099167117364) (lf 1108013059601711208) (lf 1270064574955225115)) (node (lf 17114325175) (lf 8855392017465150701620) (lf 17114325175) (lf 17114325175)) (node (lf 138003407790235) (lf 9395535884) (lf 138003407790235) (lf 138003407790235)) (node (lf 3473689) (lf 1107967979624480790) (lf 3473689) (lf 3473689))) (node (node (lf 3557105701) (lf 1135023665269669972) (lf 3557105701) (lf 3557105701)) (node (lf 128106595147973) (lf 9372081009808703979598) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117024664621465768) (lf 693632415322816526) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3457359) (lf 13556596772) (lf 3457359) (lf 3457359)))) (node (node (node (lf 10403045515) (lf 756694357259911184) (lf 1044926380397887526) (lf 10403045515)) (node (lf 168229171789875) (lf 9372080982320913285148) (lf 168229171789875) (lf 168229171789875)) (node (lf 5436448841) (lf 17248239642) (lf 5436448841) (lf 5436448841)) (node (lf 1684415537923153974) (lf 7382269972) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 115459056910483) (lf 963859941058854942) (lf 1098987168514752562) (lf 115459056910483)) (node (lf 94905178124558541550665754) (lf 9371927868729675431980) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 135804250415303) (lf 1157554860163170378) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153060609204256956) (lf 1099008059235991572) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 120409073868947) (lf 927841589735833654) (lf 120409073868947) (lf 120409073868947)) (node (lf 1548473) (lf 9150503897146556252218) (lf 1548473) (lf 1548473)) (node (lf 6376087631) (lf 115458116829196) (lf 6376087631) (lf 6376087631)) (node (lf 3522847) (lf 9076843001849941131286) (lf 3522847) (lf 3522847))) (node (node (lf 26940786663461) (lf 1135043456478969976) (lf 26940786663461) (lf 26940786663461)) (node (lf 12175328519692063703115) (lf 9372063002007264231514) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 68727060930637) (lf 9002758783581515202574) (lf 68727060930637) (lf 68727060930637)) (node (lf 3375457) (lf 135247849472036) (lf 3375457) (lf 3375457)))) (node (node (node (lf 112711552868493) (lf 734172511369134104) (lf 901170) (lf 112711552868493)) (node (lf 134153036562613) (lf 9371927861033094037534) (lf 134153036562613) (lf 134153036562613)) (node (lf 8855378520966094717072) (lf 17247879204) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 113643749955258445950943320) (lf 14093533204) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1252047979033116695) (lf 981877088682983464) (lf 1126035154961088562) (lf 1252047979033116695)) (node (lf 8389107765) (lf 9150422825756193669166) (lf 8389107765) (lf 8389107765)) (node (lf 5973401625) (lf 141303082762348) (lf 5973401625) (lf 5973401625)) (node (lf 1056893) (lf 891795194289356822) (lf 1056893) (lf 1056893))) (node (node (lf 846764701413228684) (lf 1116994973108994106) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 46734412161093) (lf 9372080998813587701818) (lf 46734412161093) (lf 46734412161093)) (node (lf 1777873) (lf 1044912086746726412) (lf 1777873) (lf 1777873)) (node (lf 3359031) (lf 9076545766473557393434) (lf 3359031) (lf 3359031))) (node (node (lf 59926403915789) (lf 9371900831738748370960) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 141296639819788) (lf 1679437) (lf 1679437)) (node (lf 1135039063399170220) (lf 1044913185855258638) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3211631) (lf 1044946171204288548) (lf 3211631) (lf 3211631)))) (node (node (node (lf 96217938927759) (lf 1116982327987077144) (lf 137452242026566) (lf 96217938927759)) (node (lf 135802505322647) (lf 7896107275837910876200) (lf 135802505322647) (lf 135802505322647)) (node (lf 1744981) (lf 17248632906) (lf 1744981) (lf 1744981)) (node (lf 69827243499579) (lf 137447141163028) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1253401) (lf 1116987276527599660) (lf 1044943972583931974) (lf 1253401)) (node (lf 4228341815) (lf 8855401021365870575662) (lf 4228341815) (lf 4228341815)) (node (lf 16711884953) (lf 76968230027276) (lf 16711884953) (lf 16711884953)) (node (lf 3211535) (lf 10066739222) (lf 3211535) (lf 3211535))) (node (node (lf 105014031999119) (lf 981896879892283468) (lf 105014031999119) (lf 105014031999119)) (node (lf 127008023060679) (lf 9298140910026889052236) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781927) (lf 78072707710990) (lf 16577781927) (lf 16577781927)) (node (lf 3260743) (lf 9076689881661633511450) (lf 3260743) (lf 3260743))) (node (node (lf 97318524477583) (lf 9298275989428408090648) (lf 97318524477583) (lf 97318524477583)) (node (lf 112713566560397) (lf 1157554856136638478) (lf 112713566560397) (lf 112713566560397)) (node (lf 111225898279994892218925104) (lf 945833994456023054) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3277175) (lf 134148204118052) (lf 3277175) (lf 3277175))))) (node (node (node (node (lf 11342651537) (lf 3506557) (lf 91266847490086) (lf 11342651537)) (node (lf 11879702697) (lf 8855355975473992138780) (lf 11879702697) (lf 11879702697)) (node (lf 114912858267791) (lf 141303619682324) (lf 114912858267791) (lf 114912858267791)) (node (lf 136905641074869) (lf 84664811470868) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 114908697059469) (lf 774708756708950046) (lf 16509747310) (lf 114908697059469)) (node (lf 12416622761) (lf 7527172396562072010796) (lf 12416622761) (lf 12416622761)) (node (lf 65426781003847) (lf 1098986069003108385) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727329366077) (lf 1098989367538040852) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 102815008792731) (lf 927840490224205876) (lf 102815008792731) (lf 102815008792731)) (node (lf 9371806279240076607646) (lf 9372080995515052818484) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 137453651968154) (lf 1062926485121433612) (lf 137453651968154) (lf 137453651968154)) (node (lf 3277083) (lf 9002893895968383074326) (lf 3277083) (lf 3277083))) (node (node (lf 1324087980348211239) (lf 1117010366271782998) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 14564270279) (lf 9298276022413756923988) (lf 14564270279) (lf 14564270279)) (node (lf 1925227) (lf 882783596853886990) (lf 1925227) (lf 1925227)) (node (lf 3293523) (lf 901156) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1155085) (lf 819744752043212816) (lf 1098969576329035814) (lf 1155085)) (node (lf 64325255864371) (lf 7600842271570151194654) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436416017) (lf 1157540563290570778) (lf 5436416017) (lf 5436416017)) (node (lf 140204444672183) (lf 91262820859924) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 3556974613) (lf 1134996726899245086) (lf 1107996566926999602) (lf 3556974613)) (node (lf 104466222637210) (lf 9298276000423524368428) (lf 104466222637210) (lf 104466222637210)) (node (lf 118211661586583) (lf 1157560357721391178) (lf 118211661586583) (lf 118211661586583)) (node (lf 69827243728959) (lf 1126034055449444372) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 8043618172539877081226) (lf 981884785264377910) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1515697) (lf 9298086856935755857978) (lf 1515697) (lf 1515697)) (node (lf 8523604055) (lf 135249326424076) (lf 8523604055) (lf 8523604055)) (node (lf 3260711) (lf 9076897045045469675542) (lf 3260711) (lf 3260711))) (node (node (lf 57728185999399) (lf 1144052856904466556) (lf 57728185999399) (lf 57728185999399)) (node (lf 1486246157188972619) (lf 9372081028500401651824) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 13429788193594314408012) (lf 107761669537806) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3490145) (lf 1044942872669356068) (lf 3490145) (lf 3490145)))) (node (node (node (lf 918828891648401546) (lf 783715955561054232) (lf 111063828348996) (lf 918828891648401546)) (node (lf 34638307680295) (lf 9372080983420424912926) (lf 34638307680295) (lf 34638307680295)) (node (lf 1522266157846528083) (lf 17248337958) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 136905775554793) (lf 16375513108) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 100615985504407) (lf 1144006675268616232) (lf 8707773037675025088580) (lf 100615985504407)) (node (lf 12685107381) (lf 7896107279136445759534) (lf 12685107381) (lf 12685107381)) (node (lf 8120901705) (lf 141303753916526) (lf 8120901705) (lf 8120901705)) (node (lf 2105597) (lf 1062931982679572502) (lf 2105597) (lf 2105597))) (node (node (lf 52228882915351) (lf 918844288233209928) (lf 52228882915351) (lf 52228882915351)) (node (lf 954875284611965122) (lf 9371873840927309676616) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 2900074) (lf 9076861010750892507148) (lf 2900074) (lf 2900074)) (node (lf 3522875) (lf 111061009776666) (lf 3522875) (lf 3522875))) (node (node (lf 130304812884109) (lf 9372062961325334003728) (lf 130304812884109) (lf 130304812884109)) (node (lf 59929625469003) (lf 1157554856002420748) (lf 59929625469003) (lf 59929625469003)) (node (lf 69826572574767) (lf 7453367389375915655182) (lf 69826572574767) (lf 69826572574767)) (node (lf 3375473) (lf 1107996566926999588) (lf 3375473) (lf 3375473)))) (node (node (node (lf 113810124955787) (lf 756694358065217564) (lf 13556891722) (lf 113810124955787)) (node (lf 1107989974287310998) (lf 7896134297435675148328) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 64327672045589) (lf 2105454) (lf 64327672045589) (lf 64327672045589)) (node (lf 140204713140411) (lf 1044942872669356052) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 84628054252200188107210772) (lf 819750800632234030) (lf 9076897071433748742214) (lf 84628054252200188107210772)) (node (lf 4228309039) (lf 9298140893534214635566) (lf 4228309039) (lf 4228309039)) (node (lf 51133398278171) (lf 891789696731086860) (lf 51133398278171) (lf 51133398278171)) (node (lf 3408145) (lf 115458787917846) (lf 3408145) (lf 3408145))) (node (node (lf 855771900802154638) (lf 1144026466477916236) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1035945575462789314) (lf 8855392031758801862734) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 66528037642313) (lf 675618011847245838) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457353) (lf 882796790993436708) (lf 3457353) (lf 3457353))) (node (node (lf 96768768655502) (lf 9371702679952213475356) (lf 96768768655502) (lf 96768768655502)) (node (lf 130306155323533) (lf 1157559254183215118) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789224625) (lf 1062927584767868942) (lf 132506789224625) (lf 132506789224625)) (node (lf 3408249) (lf 1126035154961088548) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 11275534480) (lf 3408255) (lf 9002893904764476096550) (lf 11275534480)) (node (lf 11879686289) (lf 9371900838335818137628) (lf 11879686289) (lf 11879686289)) (node (lf 114363102478478) (lf 17248206870) (lf 114363102478478) (lf 114363102478478)) (node (lf 136355885252788) (lf 91262015537172) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 11879456909) (lf 837759151492251678) (lf 891820483057057842) (lf 11879456909)) (node (lf 16711622825) (lf 8855355984270085161004) (lf 16711622825) (lf 16711622825)) (node (lf 65426780905495) (lf 1157536168196784198) (lf 65426780905495) (lf 65426780905495)) (node (lf 114852675792889672121417788) (lf 115456103563284) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 102814874558603) (lf 981883685752750132) (lf 102814874558603) (lf 102814874558603)) (node (lf 499745) (lf 9150485880549023481910) (lf 499745) (lf 499745)) (node (lf 8389369947) (lf 747674507313201164) (lf 8389369947) (lf 8389369947)) (node (lf 3440925) (lf 8560199059796312801302) (lf 3440925) (lf 3440925))) (node (node (lf 100617059377319) (lf 1117012565295038554) (lf 100617059377319) (lf 100617059377319)) (node (lf 128107668906181) (lf 9298239994716249522262) (lf 128107668906181) (lf 128107668906181)) (node (lf 8255299691) (lf 1098956382188896270) (lf 8255299691) (lf 8255299691)) (node (lf 3359063) (lf 107756703334436) (lf 3359063) (lf 3359063)))) (node (node (node (lf 5167620109) (lf 927831143100301328) (lf 9224471006431507546150) (lf 5167620109)) (node (lf 64324987412517) (lf 7600959365160463040542) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948559) (lf 1157562553523453978) (lf 16174948559) (lf 16174948559)) (node (lf 1144050661371723990) (lf 91266847391764) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 5704687637) (lf 810740302842593320) (lf 1099005860212703282) (lf 5704687637)) (node (lf 137451705688218) (lf 9150395804158429397038) (lf 137451705688218) (lf 137451705688218)) (node (lf 972895731106496662) (lf 1098993765584617505) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 115457138711701987074490430) (lf 693636809342795798) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 85835946946058649289785356) (lf 1144014371850010678) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 2105521) (lf 8855419042361449857082) (lf 2105521) (lf 2105521)) (node (lf 8523603999) (lf 1098955282677383180) (lf 8523603999) (lf 8523603999)) (node (lf 3522857) (lf 891797393312612378) (lf 3522857) (lf 3522857))) (node (node (lf 128104984289447) (lf 9371702673355143708688) (lf 128104984289447) (lf 128104984289447)) (node (lf 120410282221707) (lf 141302814277665) (lf 120410282221707) (lf 120410282221707)) (node (lf 139104396091597) (lf 127552879132686) (lf 139104396091597) (lf 139104396091597)) (node (lf 3195235) (lf 1107993268392067108) (lf 3195235) (lf 3195235)))) (node (node (node (lf 25840603766799) (lf 878304192119652376) (lf 13154238532) (lf 25840603766799)) (node (lf 65425170161703) (lf 8855220874082240544808) (lf 65425170161703) (lf 65425170161703)) (node (lf 120410953392339) (lf 141298385141798) (lf 120410953392339) (lf 120410953392339)) (node (lf 9445854497302812360888) (lf 108856349179924) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 118208171532435) (lf 837764099630121004) (lf 9076843027138708570180) (lf 118208171532435)) (node (lf 12685058221) (lf 7600977388355065577518) (lf 12685058221) (lf 12685058221)) (node (lf 14564384969) (lf 639588115316588556) (lf 14564384969) (lf 14564384969)) (node (lf 3285391) (lf 91269531746326) (lf 3285391) (lf 3285391))) (node (node (lf 86440483642843358226989070) (lf 981894680869027912) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1630279) (lf 9298276015816687157320) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 747675606019375118) (lf 1925315) (lf 1925315)) (node (lf 3440961) (lf 10335666202) (lf 3440961) (lf 3440961))) (node (node (lf 1062952877965025420) (lf 8855211858086892765208) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 59928551661581) (lf 1157509776159227918) (lf 59928551661581) (lf 59928551661581)) (node (lf 13503521126143666798638) (lf 7748524301755060109326) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3482023) (lf 1108000964973576228) (lf 3482023) (lf 3482023)))) (node (node (node (lf 927828394321764490) (lf 819744752848519196) (lf 129756465823826) (lf 927828394321764490)) (node (lf 3825655861) (lf 9371927866530652176424) (lf 3825655861) (lf 3825655861)) (node (lf 119311307530437) (lf 141302814277682) (lf 119311307530437) (lf 119311307530437)) (node (lf 138004481663163) (lf 1107993268392067092) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 14563877015) (lf 927837191689322542) (lf 1062960570116702282) (lf 14563877015)) (node (lf 8523341871) (lf 9372026949020989390894) (lf 8523341871) (lf 8523341871)) (node (lf 50033349713947) (lf 1098955282677137420) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522833) (lf 134150485868566) (lf 3522833) (lf 3522833))) (node (node (lf 270353) (lf 1080977171206242382) (lf 270353) (lf 270353)) (node (lf 57729259987013) (lf 8855419053356566134862) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621361844068098088) (lf 7305586271203111387150) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3244363) (lf 1044926379994693668) (lf 3244363) (lf 3244363))) (node (node (lf 1450033) (lf 9297933718055750565916) (lf 1450033) (lf 1450033)) (node (lf 1062963875027697804) (lf 17247272980) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1153054011328954544) (lf 747680004065902612) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3506553) (lf 111061815083046) (lf 3506553) (lf 3506553)))))))
set_option maxRecDepth 524288 in
private def p41033 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49e636c86d524f14a0612e8b06a4ff1b6436a856d0c8149f60159220a4f71b6436a833b065a09cc13a856d24f312ec31f52718b1a072a8b4c6db0dae1b548b49271176d49de2be8a80a4eb326c1e98cb694eb15e453a52738db21b5c36a8bb90c522e92938c5b3157145a636d86d524e1318e641916918c549c62d785b5156945be303916ea4df0e8c1ac526d8db61b642b581c50b1d49ae12c8b068fb31bac37f4741a262155a0e9c20d0b620b4c0e985ef0fb21d02934c02b0299499e13a825b160d1ef63de8556a2af155c8ab83b2961b2c34932cb7318f2498e36c86d70c392dce19d833504892c3636c86d516e61b5c5ba833b066a180c303824f1619498638e88110e15497e37387dca4bb0cec19a925b8c06093a92cc6550712495e3fe87df0eed282e05d80b514151f6e3ba87fb0fb54956375873ea4a70cfc19a81daa4a311cc608524f81520022926c5e519a901260248008a497140c6555249842610e42f75247859e1a82922c2d50a56195435092438fee4906408880e8f37181426985230caa11ec3cd87f6a2bb0d5430d4b07866a0cec36c86d722ba2c1a91fc02b00112ca6085866d187d2c1e36a86d916521b5c595833b066a093c5838607247b314460b823d190148ee8e387f68ed3155c3b488030f7948e61a0833502a148de0568008a46b16842ab5233805e04da918c12f001148be8c1819ca35f1b5c36a86810a1a1b7239dc73b235e0d9a916c4b706f148ae0569229805e00224ffc6d50aa904a6183812902e927e64fc82c9058a27fa4fcc9f905a6283a913c6d1099a14b42a652258646194c911d1f10ebd0de61a38378a4430cb40ba521f823e046c004521d8056015a90dc2e12433060c0a651eb8a9a47ac23e52178d9a146c33792138a9a484c35d52158a9a4724909d1e30f5d48460c1811d0299483e185920ea3ff0a2436891fea41f085c0cf81fa9037206c40e880ca3ff0b0c33791fea41b060c16d83030685482e2348512a22f0cdc1939116a3fb13942454bd3868a10f48fe8555077213941ae4bd197a22f4c1a1520986aa0ff2300c6db0c01481e1dc841ca40b1d7419152038bca177a8fec43d23fa155251fc3b907fd28d651f806300c228d251fca3f00be2b52900c34506b547fe35d91e5a3ca0c8a8fec38d083947ee1a38008a3f316ac2b251f784b2390a8fac02b00a527c636686d113e147ce37587baa2f7067c1394701a2f61c028f8c6e50ff147be2a6871d10221ec28f6c8110e8147ae3d8879b90221e6a3dbc6e90f6e15328f4cfcd09323f7a3c5c7b90f15479e19191c923cb1d6c8f1c81d103547861dc8512a3bf13ac33147158fda1c528eec5a50b99476e2c58664a3b3087416f81d8a3af0b7c12351d585be08741a151d38b4a15928e8c40906c9319e6348c670685315662a8c570685473e18182b6a33b467438051cd8b423e5a601cc03180a0d0a377c6ef100a1df28e5c3450ac91e4e8cd87928de301a439a87ed0de11d4640e875087c30eb41f046bf8d9a14ec35f51c98d9a1afa8e3c8110e39471636985ed23870c8c3ee87df0ec11c0e12c87028dbf044c38b86df0f020eda381c0cb0e061b7c39b819a8fb320443ec51c18fda201a3cfc81d0f3d46fe3eb878d903a1e323e6c8030f9946f68c18198a3771efc2ab51b98db61b5c36a8b8f0bae2e228dbc1eb17cd46d61a0832d024e14540558172a3670cfc19681f4a35746ac1b247718f5a1dc21d8c6db0dae0edc1d8859d079e171c63a51a38db61b648d146e18dc21cea8d8c73b06d246be3708772a2db096c8b69166a35b1b6c36c858d0b1e0dec0d68365033246ae3b887ad0e7146a61bd837f06b2326a8d3c6db0db215ec2be8b24a34b467c1b451a38af615f45ce51a186d211748cfc76b233b20143c8519b8fda1dfa8ccc5990aad465e1a483ef06b946562e383f107da31ac0078bcca3270cec19a8248822304ec0884b238bba175c5915191892211728c7c22f231b45fc22d518b8f5a1e5a8c3d1870aad46262ab845b230f1f0c3cac7d30f2946161c7858ca307155c39988050f7d460622e823122ff1e5c3d6874aa2fb07ac0ce46dd8dba1b5c36a913b0d0545ee4028746a2f306cc0cd517799ae101c653517584b6454e2ab9153046145ce36c86d506760cb431f8641097209ca8b8c4070bca2d8a8b7c0bb182d45b60ce916ba23e1d1a8b4c2591851459e12d8230a2cb1f0c2ab5163a2b645868a98556a2bf1b6436b833b066a4576122861ca2b708fc11751598b3a451a8abd1250efd45561208557045e454e3e191518fa61d228a7c093005202028a6c3cf228d452e3158b02a29344e41db513d8aae101c3e28783076d2a2636d86d7227a2a223c1c7ad0f05451e1da9139a25a1dfa36ec6d70daa16942d4913b0d0a31d463785130b2e157c2ac91390f821b743bf84f318ee0ed41db83cf07a610142038c6b18da0d7422f8378a28b0da48a1d12f0ef9450636c86d5096a18fa89fc093010144f636d86d70b6616d457e4a89951216bc543513b866a0cb415b51398b2e155a89bc5610abe44d60148008a267155c1b491318f7e44be402876aa25b1b74895c7c10aad44a62af84b708d9449e2d985b5175144963f687c0a2470084890c09307fd447e4028732a23b101c1b4511b88ba31c288cc59918e9445e0c481f2a22b10d4108857b0bd9) (ReplayFast.packedGroup 6 0x2edc16a817b0db22ed436580d901b6294c583828305f20c8c36a86db010e2c54393817b01ba1b645da855306820cfc2a18a7513a6005c05381610b2a01746078bd50276057a53ac0dd0db61b54107820b1502476455a45438db61b5400c801d13a6083c54040878eba1c9c38586d70daa1b6c5db82d502f6037436c8bb50d96154c1a0833f05122dcc4f680870a86133426b8ba116ba4a6406c80db14a62c1c17c832302ce017405389d30db61b54107801d1501021e36a86db0db22ed43858b7313da0a2436b8bb70c0e1fdc37b817b135626b4365855106820cec328865524d202f40818b9522de0024043816113a649f453a8090a4fb037436d86d5086610dc5868b5d06aa2f7a53ac0dd0db61b5419f83350416076455a4161802e006453a408786820cec36a86db0db22ed43858b7313da1544934810305121b5c5db86070d961fdc328875d0e4e0b540bd80dd0aa60cfc09d80891742036406d8a53160e0be40af832300ba021c93e40898f621c9c36b86d50db62edc295817b01ba1b645da86cb0aa60d0419f8629160e035c52985390a9a058402e808924fb029c4e9516f8daa1b6436d916f176949a636a86d90db62ed436b8bb70c0e08cc9318c16a2df03540698ba10c522c1a5b9c28902f6136c05980f681bb1b5c36a86db176e1b645da803724d227b40be84db051a2dcc58a916f24fa45bc36a86db01ba294c93489ed02fa26ac4d68341066a0534082802b243e4a840048b49101a047417986ed17561c942998162a5431b5c36a86db176e1b645da8b73162a181c16789ab135a1b2c015921f00122d2408e8bab0a3e19b434e516f8dae1b5436d8bb70db22ed45b98b150c0e0374529926913da0a3426d8037135626b4365833b065a03040618b0704ee188c32887f70dc61c749528a2b254200ac00480ad0c3a45ba952c17d0a5602cc64052a186820cd40a6528782fa4a1a91dc6d90daa1902613c6d90dae120c30d475f815248fa3a7c32301f21d7c386c7fb0e19037661e86db0daa26ac4d6833b065a1d3c613827701ba0022613cc3d0daa1b6c4d589ad00121b5436d832d06821d3c613827102e6041431186d9176a49a44f6828d09b605f401b86d7176e1b2c50580ad145645bc29582d50c06051491d86508e9f309c36a86d90e9e15bc320516f8dae1b5436d8bb70db22ed42a8833b066a0924245916e8e9f2c1c61e86d50db626ac4d6874f001149f6515852b0166320493080f699071d7c191474f8daa1b6436d8bb50aa20d04196874f0c522e8406f84c1015a05ca61ec341005249f23a7c6d50db649a44f685510e9e02a40568c2909824a9a3a7c341065a1d3c0b94a0b86820cd408a814c8e9f030461381930daa1b6436d8bb524d227b414684db0dae2edc3658341066a0cb4505814d0c0628ac328852b05aa1fd43fb86ed0dc61d3c40782630d3a0bbc9554c278db61b544d589ad0db22ed461392a1001202a49528a5301ba037c5838ba10c8618a461e8c830dba44ec66e82ad16914a9636a86db184e49a44f680c10db22ed414684db02fa4a94371870b01f14a9636b86d50db62edc19a8c27135a26ac950800901520d040a68a2b05aa14ac93489ed1416180c055817d006e1b2c38e880f028a1a7408486670a2a2eaa950c6db0dae1b541a0833f065a00a401592a503e6488457f8a5300be274c0228043161a173c8b48c7494171b5c36a86db176e1b645da855106820cec19a80ab01520924245814d162a2e545058607182d309e36a86db24d227b44d589ad06760cd460f92a1254a002461382490db61b6436b86d50aa20cec19682730c362c1c0638ba108c212fc93f84c0984f1b6c36c86d70daa2c5430e86d70daa1b6c5db86d9176a181c61352a7818e2e828b7cb9522de2c52952c6d70daa1b6c5db8335065a00a4015802d0dba0aec28b8bf9169219b45d552a1983e1b5436d926913da0d0419d832d00ba05dc52980c304e62c1a94fc3990b19488e9118322a53705f407d80910e1a1fec37c5269a53249a436d86d50db22ed4068929b01aa034c0548a5314562e8458386430c524a9461e5269a532030401b86db0daa26ac4d68341066a0cb40048029005600b493492211456294c94f92a7160e036c5d0853925421b5c36a86db176e0b54295817b0d960cd419681450e361c8c37686e90e4a205c0b1869d05e64aae33392a985762d22953c6d70daa1b6c5db82d50a5605ec36582f9254e051438d87230dda1ba4392881702c61a7429986670a2e2eaa953c6d50db64a9619a832d25414a8e40e874ea543041c15b8b48a53f1b5436d86d7176e1b645da833b066a4a76301860704922c5294dc341066a4a64054814ca4d30d0419a9268a5330d0419d8551020547be8f7814497bf1b6c36a855306820cfc19a83fd077e00c401983bb1756029c0a792211716274c5158a5300c204245ef52978ffe4a563dc8710a527081c2f7527798d631b41bf8c72a4d700c40045247994232b42038cc699030b540a34c618c0e491a613cc8118c20cec1968c2704e649aa53ac6db0daa29d42bb927694eb1b6c36a8a7516b94a462a6808d0dce1ed2947d2890f5d4a3638687fb0f651b9e37386faa5171f5c944c81d0e494a1e07d9261028d1fae40287eaa50b0ab48a952838db21b5c36a863f0c8218742488251046645fe22c917f0459)) (q (ReplayFast.packedGroup 6 0x2e62545c42103f61b5c36a8b8f00ea2c142ec86d70daa2e3c582806317e52a063f08a758f721bf2536c21308720232529c4c3174926fe36b86d506760cb44df43e18a3a0f82527c3df08062dd251ecc0f0026323a516c28b051a2a0c00e89f2945710d42bb84d724b126fe13b89be9437303c6478473197526fe4df8b2a9423159c2b24a058aa6107a4fbc34707220d624dfc6d70daa49cc4df8ba493db4a0c237861a93af05f414684db01ee4a5c32a46a18a560b54350814313a7205c391c7b90e4527261c88024937f031c61446e38dc6289c508810d13e91b8e3718a3d02122d0a4d6cbd5187204ec607472f985e31f41568c68834b1b5c36a81a48dd71b5c36a85170b4a1a0a2a1c6eb0e5d022619a83410112053c36d86d70aa60cfc19680a70a8600d434383bf07760f040fc880f0b9231d2407c3350682053c03a86d70daa203c51785b11401203e1a092210aa60cfc05380750dae1b5440785b113b22c145c7803900c62f12407c0750daa2a8c5458a33155e17640848c3a8d0f1b6c36b8b0d0b9e45a4343475da38617ba374c39100451b9603a86d90daa2d342bc8a6c8dc7042c0838a4e88fb1b5450286d70daa2c1457c8b2915a5022600180750db61b6436b86d50aa60d0419f8335065a0224019802f014e054423e8b0d08621a1c93185cf23b2171c2ac85a5083e07e415c858f034e49ec58386410dc605fc10986e500762f2c5e7825b17b51b9603a86d90dae1b545168a2f142227dc50d8a0505060b2417785790bb24712371c0750db21b544eb89bf139215e40ca8c5c8d0f1b5419f833517ae077c34389bb00822712343c03b007a280223ec0330aa600bc36d86d707fe11f490486870a861722343c3470aa6156420f83748a870cfc19a81d888fb154c1fe80dd868e0e441ad40758db61b541a0833501ba01d40a88a2a87b70e4401041a58b4a1a1a058c6ed034901d636a86db07b62e5437489ed0dae2edc29582d500ea1b645da84db051a02c40ab40d1986a0f645e4407581a201d406086db0daa15441a0833b065a04140b98a53020e04245a48bab0a2e19fc23e43db81a201d406086d70daa1b6c5db82d50a561b645da86cb0aa20d0419d832d0c0a134c2a1810502e6294c0848bab0a2e144c33384510d3a204c372879d08f602d41ed45438daa1b6436d8bb50dae2edc03a80c105aa14ac2a8834106761b8a068c07501821b5c36a86db176e0b5429586d9176a15441a0833b01a204142a18b950dc70f6c094c4d302f60a3405a81288a87034436d86d50a862eac01980750eba142c28780c10db61b544d589ad0aa20d0419d91b50206122452989ed018603145838ba10dda12fc2b28391077a0d622a1c0d1006601d406086d50db626ac4d6855106820cb42a1852f0a6614b45c58a53174205dc20c9237097d150e36b86d50db62edc2a18b490cda1b8a2a1c5430e3920360ec85c88ebb1b6c36a89ab135a002238ec335065a0ae2376c33b065a09cc2b782768dc7034408283ab0dae1b5436d8bb705aa14ac36c8bb50d960cec19a85070f4e1bb4406929d0d39150e27986d70daa1b8a068c07501821b6c36b86d506820cb40b98a5301a22eac0848543187e1b8e2d486808a871b5c36a86db176e0cd419686670cda4aa20b0c52b02af05ec094c1430e3a1b8c38580fa81a301d406086d50db615441a0833b07b604a436a86db065a01d4060834102e6294c36b80c5174203440ab8b9508be14542d4868281a31b5436d812901a205845ca8157816a2ff2094c6d50db60cb403a80c1068205cc529833502ae041c5a48543172a1ba44f680b50252199c15d46e980ea030494c45438daa1b6c196807501820d040b98a53020e2d240688551067611f60b083db820627b20b0c6d50db60cb403a80c1068205cc52989ab135a154406280c317422c1c22f84c10c7a1592095c2d50a561a74921865082531b5c36a86db176e0b54295817b0db22ed4365860509a61a744078813102e1b8c37286e90e161ec43ce87230a9a11f464083db161a0ee45c5842d0852274c5ae801b00322a044f6828b01f5034619a832d0b520aea03ac6d70daa1b6c5db82d50a561b645da86cb06760cd403a86e3101e03442d68c610d42496c58a40d181ba2f3406886d50db6037419a833f03c62ad40e78c4681a31b5436d80750dc6203c36b8bb705aa14ac36c8bb50d963184350925d162902262d68553067e0cd401981df07fe45a45864087805e493a03ac6d50db605ec36c8bb50e1601d44f684db051a03e203ac55106820cec08187f701ba1b5436c86db176a1b2c2a18ba1099a01d44e98161002e0064540859505162f5460786530276022203ac6d50db21b6c5da85431742021c58a8a7500ea0a2c0688a8080eb1b5436d8087162a150c5d0875d02f61b5c36a86db176e0b5436587f714ea0c8c3d880d10676021436a86d90db62ed426689ab135a1b2c19a802300ea00248b782490c06194203ac6d50db21b6c5da84cd0dae2edc295817b01ba1b2c2a9807514a614e417e854d15fe10cc2168b0d17162f7c03c83bb0722107203ac6db0daa0d0406b8b0705de0bdc5a48aff00ea04a2068c3410daa1b6436d8bb5099a1ec437b86d7176e14ac0bd89ab135a1b2c00e8b5d086e1534913808f0a722eac02e8a5301a2488409580088a871b5436d875d0dae) (q (ReplayFast.packedGroup 6 0x7d463b8c6d18aa31ec52b8bcd150631bc018803317ce10848db86dd081a294a541c6db0aa60eac20383d508360ff45b18b0d0bae2b7a52bcc770daa154c0168029005631bc20f8be7236e1b742058a5395d61acc63e471381f60e1c0ddc1bb0e25293e36982110af617ba517c21f014d1f562d085df07661e0c3ea4a2d958e452c5784a2b85d21ab2392c43b240d0c760b28725103a1bd438d808d063a05124f9c4430aa917b636985ec93b3061406c8176937f112c05349b78c321aaa0a8c18302a126b616a869e8ff34a2438447e381b60a4c09e477b89be10f42aa473f8b0a161c011473b869e10bc1f247118a9a4a3c0b3438589a20d3c1c246ff82f60b4401c81468b2b08fc1218e5e8a97153494680f6827b138c081411d8b2a04f4014805d0dae1b544da89b700ea0d0419a8093001227642a5817f042610e40478a2f0dea053490f8a0b023a20740828b4f14ae2ec439282f30a6605922cac6d70daa48e4517854b8a96457c36b86d50aa20cec19a848f17321c4405e873e8a9704f436b86d5136e1b6c36c8553067e0cd42a58595005200c41d183590b1a0ffc2ac880c8b2b1b5c36a89b5136e165400446fb8e76066a2cac54b0746152c8af86d70daa26dc36d86d90682154419d835b0b1a122c2b38461015626fc08189f28a9704f402e915f0dae1b5436c8bb900ea0cec19a854b1732134c37f85770af22d84541801b003a16544ec89f302fe10e4047828d0df61f7c38780fb01761cfa37fc6d50dae152c5cc86d91772457c66486091569152e3bd854b027a01748af86d70daa1b645dc89b5136e01d42a885770af22d845418355003616545ba800913b210c40bf808f0dfe1d9c3dd848b08c2118c5d28bb10a3a489a2a5c13d00ba1b5c36a86d9177201d41a08335005200bc0a78a2f02f61f8c2bb857916c22a0c00d8595003a27644f98439051a136c04786fb0fbe1c3c2a580fa8fc71b5c36a813d00520cd41a0802f029e26b451741a58dd606923eec6db0db215a48c2473d83b20ff42e7413d827a1cf41cc873d027a457c36b86d50db22ee403a855106760cd4127877b162e15e45418391003a1c4424789f301762e6239ec6d70daa1b645dc807516c215dc39e877ba2be332462686d70daa0cec19a8a528e7b1b6409e86db0ad2163237ec56d228111de26d8439042605fc2bb809107121bfc0ddc7670ef504f636b86d50db22ee44da89b700ea0d042a88335065a06ec2bb857916c22a0c2ca801d003627cc4ec817d051a136c21c873d01224a6c37e86ff0df61ee43b387df0ec61eec38780f9018205dc52b80c5174a12fc09e8477029a1dde056923e88ef457c36b86d506760cd423b473f849e2c5a09ec6d70daa0cb41a080c102ee295c3658335178a05440ac815b145e0c8c09e854c8e7b00dc03a86d50dae1b645dc81bb0aee2d842bc8a83003a27cc2a58711a2be1b5c36a833b066a305c1278bff162e08fc603454ba2be1b5c36a834106760cd40a88477849e28bc0598b1683771b5c36a86d9177211dc51684770b2a06ec1d1854b0daa1b5c51589d902fe1cf43dc86fd011e02443bb87e30ece1cfc3ee87df0ffa1b645dc86cb0e222a0c00e89f309b61fe432a4777806e01d436b86d50d96154c2f685ef0eee16b45278c868e2306e40c987108e7b1b5436b8a2b13b211dc0dd85950db22ee439e871103260714541828b037128ae23b81bb0746457c36b86d50db22ee41a08553067e029c00d8019006e2a0c4f9828b09b62a2c5578b9914562ae40258a2f0ef20b3455ad193162d28ae36a86d716ea457c03a86db039a16cc2e78cd1192628ac6084aafa2be15442474a8b8dae1b5436c8bb909b600dc8af8551009e013455c8a2f05a22abc3bcc0b50a4a4a1a2a5d15f0dae1b5436c8bb900ea0d042a98551067e152c2a48439086227645ba80a700360064027804d006e2a0c4f98ab9145e0a2c1689287016a2aba0ddc4770b2a01d436b86d50d960d042a98551067e2fb41d48ca10eee06ec2f68439085610c44ec8b8f16ea029c1f7841c837711dc8af8cc90b2a1b5c36a86d917720cec19a87dd0fc61f7c3b3873f0ef227cc00e8a83051606ec529cc0f049e090c58b47798e1e1ff45df8ca10dae1b5436c8bb90d96154414684db0ca603e4311849f0182294a2cac0750dae1b5410882131506006c4ec4477a2be1b5c36a86d9177201d43658b61086a135c23b89f30b2a33245f68ca1181e28ac1c487790f721f843bb85ed222a084c541801713b11dde36b86d50aa610343bb4a2ba2be1b5c36a8551069a11e455745958daa1b5c23b89f30db21b6c2ca81c5002e2764388c553067e0cb4545447788ee030436b86d50db22ee45b084d700ea10d4365817d051a03e438887130f721d9c3ff877b0caa0e241a687f9a2be1b5c36a86d91772154419d8335049e123c58b8609173111de36a86d7253227cc5b084770dae1b5436c8bb9051a457c03a86cb0aa20cec19a824f162e1fe45158c17069a02ec55744778daa1b5c94c89f3065a0d040bb8a5716c2457c6288c1b08ee2f8a3fcc6d70daa0cb41a0817714ae090c5fd8bdd08ef056c23b477788422e3a23bc1790dae1b5436c8bb909ae01d42bb843522be1b2c2a8828d018a2e9426186230ca61fe43fe87ff0ff61f7c3dc87b30eee1c442a6838901f611dc1a68aaf891e) (ReplayFast.packedGroup 6 0x32b458ec5a30a060eda403c673225a201a53cc6d90daa154453c4a5f8db61b6452f4b1b98ca33345318b19990a0964615476d8eda2c162cf86b30fda1f442f04acf971a2b9c2eb8b86955f1b6c36a8aaf15c505360a68acb8daa156436b86810d0602242ae855b24621b7253cc6ed097e190a532c55109161b646638ca5197a304c66a8a6508ea192c5c84a65892e127c6114a478db629e2371c4890c3518f65168cca8763299460e8c6304ba31620a6c33f065a0ec45f3814d0ae207d4567414d867e0cb419d8335160a15bc0fa8c7d18ee167c36c86d518ce053432182510dda2b143979152829b0cd419682b9067e0cec2b78c550daa0d0431e8a49148e02a405580df185e14540a68acb0dc5291e19f833506760cb463382b918fa154460f84bf04b202b4232872f148d2b2e6388335065a0ae463e86db185e14543978501167e175c5654b0598ee31f42ac86db0dae0cfc19a8c7b0d6601d4582856b18e6179463a85c70b920fc40ec4b0598ee2c1463e4a7994f2468c5ac4a5d8db61b6452e4adb8af215ec56d4a5f95f6297c2be8ad8956b2ad46654a5d95e229742bc8aee962f119405586ed0c852b4e1dd86db0daa2cd42eb8b38959f02242ae855b0ab210641e68083236a0022566c6db0db21b545648ad3159e2b3456086270baa335a58ac49714cf461c22e4a638db61b6453191a7163a15e458f4a6598c6096c1308c2094c71b6c36c8a6514ce15dc531447da306066a1d8c5590db61b6436b86d50aa615441d88be718fa31bc63b8b150ad615c42b7847d18e631b463d84070d6601d45c685e50aee192c63a8b5718f2171c8ae83a8962b31dc63780890aa60cfc19d8335065a31540fa8b150ada31b420d84071536307c36d833f06760cd41968c670dda09645838b2315852c5663b8b0598f62be63598ae198f60cfc196833b066a31549338c6695bf15740044ad584b2454a563c6b30bc12b160548a48945b1b6436a8a2c95731b6c36c8ae715ca15dc56a4ab5998e309463f86b325012abe5be85d716f128b65168aaf0c4e18945624aaf8daa1b645168b070c522bd254dc16901052a2e3be85e10f9f20143e74a89a362067253dc57714f5295e66c8cc1184e326a3e3c7c70aad2926044855d0ab60022523c6d7160e2c643348b1a8e2f19bc336811c87630cfc19a832d0576145c1d88c7d18de30bc2818c77148e15c42b681f50e2e31ea523cc7718de1b5c36a855318da106c2038a3793962e143358b829407333c2038ca28e2f1acc38b43b18ab231f46378c2f0a0631dc1dd83b10eff1dfc3f687c118ee48d463749cb8dae1b545998b390cd22cda407c3d318611c5e36a811d15f219b4569447d8aa615c420d43bb8bba176403a41a58db61b545248a470bae28da044c5590db61b5c04483bb18ea171c1f683cf18de31dc2d081a517ce102c8ab41a58db61b5c2ac83bb18ea171c04483ed18de31dc2d089cb067e0cd41e78bcd0daa154c19d832d005e30bc23e8c570ae215bc636841b18f6101c1d987810fa61c5c40781a50d020a9427981111805203e6178c6f0daa31f428b85030d662e1223ec3350682272c017814f185e1b6c36b8559077631d42e3808907da31bc63b85a1079e1b642a9833f065a064c36e81f518fa0aec28b8503076a1df4402876b08fa1acc63d85670ada31cc636841b080e0d945bf8577170111f601786d500ea11f437185d900ee2e12343c5030b46451a1e1cb6f16da16c454e43bf8aae44c41b243bb867e272c19a85ad03be02242ac86d70daa0d0419d832d18ee0f0c018803317ce07e4617814f07761a1c1df8681101e31f43598c7b0ade15b462a8c6d081a280a343cbe7067e0d042a980a7066a16b40ef86db0d0e27dc636840d139a2a242eb8a8b23710eee018855b0aa60eec210836d06b10f0e63b833f066a16b40ef8bcd0ab6154c63783ff07b20d641e189cd06da106a4e6cb0d0db61b5c4e68b62878731dc1e1840718e61f7463649cd8baa2a6c2d88b64939702242a9833f06760cd4196802d005231bc5f38c77083e07e42058a5718ea27342f28c730ad6159c4e549cd987a1b6c36b8ae5148e2e2402f89cd008a010c5b18a8b8b6a2a8252bc5590db61b5c529c3f90b8d0226044802917ce00b46378a5318e631ac36d86d50aa6154419f832d18ee107c0fc840b14ae31b41d4837f15072b545ab85d716a9295e19f8029065a07e419d83350ae215b44e5cc5514ae31ea044ca5318e631ac2ac86db0dae154c19f833b066a0cb45e6808918de0ff41ea85c7161a31d40ef89cb0ae215b463b8c5503ea31ec2f28ae10d6646dc63e802f0db9272e6398c6b0db61b5c2a9855118da0ea41bf8b53152e16c45a843c38db61b5c2ac85c718ea2c3419f832d18ee179420385dd18da2b842b881f48113294c63986d90daa0d042a9833f06760cd419680310066029c5f3814f0786272c63b81f9081a31b42b8856d18aa31ec8db86dd18fa1acc58180890c9631e21e1c335068200cc0a7833f0aa600c405385590db61b5c36a83bb0786171c34081df18fa1a1c2a98c7708421acc51ac56d18f5272e6178be7068248846398c6b0aa6154419f832d18ee07e45018c570ae231b41d4837f146a272a501c34124420cd419691b70dba28dc50182bb020e2b22529cc6b0daa154c19f833b066a0cb42b4856b0ace)))) (q (q (ReplayFast.packedGroup 6 0x293a4dbc6d7136d28be36c91de94571b5c51549bf830e28ba0c2c187137d04f60c2813c94db05fc5364acd8da64922565c08924f10d661dd91b883070d141ac40a7830e029a0a5c1830295053e0c1814e959302248b943c986920f220bbc18102ed05ce0c081728bff1b6c2ff45fd8db617f22fdc6db0bf517e636d85f886bb0d141ae4469869611a2233c34b08cd2b1e369911486af0d141ab4377868e0dda1b9c34706e50dd61a3837488d70d2c235446d869611b21e2c34907890f361a483cc8207061408141a78312069a1e3c349078d0f2e1a483ca8d5f1b5c35746658db219920d4c189035106ae0c481aa8d931b5436446638db2198a330c6d90cc1197e36c865e958b02ac8944171830205c20bac18102e91b1e36a86c68d8b1b5436246c38daa1b0a356c6d70d591aae36b86aa8d531b5c3544ac3868a49ba3f1c1850fc52b06044923a8ecb0c8c2a691f30ec92abe7d18a9b8022398253dcfa50022398a53cc4ff076d29de1bd83648eb71d6c1914a7384b61cca537c3230ece1d92532c1b308f91f0e0b4807e8f7f00a404980568e9302a40b492328e67155c3df87c3100a1f4c39987490336298e0c7822c94bf168c2cd907494bb16648494a5b805e2a6a51ac49714691f462ab91250fa107f60f58ffc83ef07dc19481fc94930f4c8ac4a398b3e2b1a51bc59f081a44ca51ac4fd234128b624c91329397003462749c78db21b5403a8b8d0aee2d5a3cbca59080e2faa379d143076d1bb636b86d50d05190e4e587170dae1b5451b463d8d6601d22b9c6d70daa28e21b8d12f0e8d0dbe6258015190d0d0604491ac83f70ab48aa4191847e06420d1c0890db21b54320863f04a2124454441a18f5a1bca0a6c49f06d102c6280845c81130cfc19d8335065a156c2ae8089029a01741a080b10ae215b40fd836f04ea0ec400480ad15962cfc15b872f158102c61a080890aba156c91b8335065a2b2c15c8553029a01741b884210162068c0d0856f0e5e2b345698c7686e3053402e8553067e0cd419681f315960ae41b786ed08422cfc1b886d70daa2b245758ae9158619ac58c8c6486df0d040558a488163292419f832d029a01741b781f906821574058436f8682053402e833f06760cb40f9836f159615cc2b4856d14c62cfc13a863c8ae7053459f855300ba108419f832d03e60d04044855b0ab21b6c36b86d506760cd415c8573140a29645758ae915ca2b24321866b0ace337413a89c68ae70cd419682b9029a2cfc2a9805d08420cfc0f9872f0ae62b22321c64318b915ce0a6837198da103463b436f86de28d419f832d029a01740f98b3f0aea0d04044855b0ab2154c210857306e229641e68b1714910dbe19f832d029a01740f9833b0c4609d452d8b3f0f2e0dbc5164a5b8c4615d42b940b1815602c2523c57914e51dae32586308c87053452c83410ab246bc36c86d50ae632846638ccd195a174433483b70efa20143b5873306d245f424882510c85281628583cc938f2b0c36c86d515d6189c57347ef8fa61fba404c01518b511563e988088683053402e833f065a11542b8856d03f60d042488b3f14de11542b6857106760cb413a43718db61b6452d8ae70af22b921a0c14d00ba11542b8832d067e07ec2b680890aba156c2ac86d70daa154419a8b3f00120d044e383710982038405482b70d061cbc56649c7829a15c459f805d065a0cfc0fd8569140a271a1a0c341065a05d40548176940b053402e8571065a0cfc0fd86d5167e2bd436c8af10db62bbc2b685690ab21b5c502836d15ae15dc6638ccb0d663334340850f0db9115622a856f14c20cfc22a832d029a01740fc85510ade12f42a9842114ee291c0d18c77077610345168ca6948f15642ad8553029a017422a8421011215442b784bd067e0cb40fc8a7714b20f3436a86d714be1a0c28a83c90ad629e42ae86d914ba291c1dd83a906aa335c004861b0152299252fc14d08aa154c02e84210aa215bc25e833f065a07e453b8a5f14b129de2b7856b0db61b6436a8b7916fa2dec5578cd7198e189c2bc8b21034629da53ccca1081a331a22ac5590dae1b5419a832d08aa1a0c34082b7025e292222ac45514f22b1419a832d0572053459f805d067e07ec2a984210112156c2ac872f0a2a2b241e68a588f2f1b643cb4a6f945a31ea530ca6f18f5297e2ac86d70daa0cd419682b9056e28e62878680938f1b6c36c86d515c62bbc57a8af1147217540308cc7138e29742bb801b15ad296653d8b1b1949115622a8c7a8f2f297c56d8a610aee296222ac551097a053402e833f065a07cc59f8a6f145a09442a9814d00ba1084044855b0ab21b6c36c86d70daa2b8c5778af515e62bc42ea8c5f194a32f40ce84090e7232cc3d683cd0f2e13cc22a846f0c0a186c66a4b3f98ae07ac63b4a6f98e2125c6364a478db2291c5374a7b8816103464f4a478db2291c8d18a7a963710246594ab58b4244f2537ca4716b615e45374a638ada0cb419d82750ad20dbc25b83b11636298c55a4b399672492c61b4b398a0213f461a4a7f8db21b5403a8baf0af229fa59bc517015a144259ac6db0dae01d45d4866b167d2cce2cc9164962f1b6436a8b16965713cc22e47c18b3e1a3c8cc867123821f02541c6db0daa2a0a594d1ab03391db63b683688fdb1fb43e84b238b3e1acc4034b1f9872) (q (ReplayFast.packedGroup 6 0xee42884ca58cd204aa55ec6071579317e19f833b066a0cb48db8c54967f31f43598c7a950716848ab45d18ba2155a52cc6d90daa04745d786070c0a46341164797a3761f142c1436f8db21b6c0448a830b1a46543cb836f232a2a0c65291db18be0d045f985530836453a1a0ca5906810dbe54186db01121b642c6919506de1e5e1d1873c86832cfc1a0436f8db21b6c0448a830b1a46542a9841b229e0e8c8ef91b70f2e0dba8efd1db067e0cec19a832d18a9476e9368a829607465463747978682453c3cb4a83a32a2a0c6374a538db61b5c2b08a5310192a0e63b8a831573101c636480d8db61b5c19f83350ac22032541ca830b420efc63643e58f0e0f92541d1950aa6106c1bd8c6d080e2a0c55c8c72950731cc2a9919508360d64636840706f6168454189c70bae2c0c63e91d58cd24522581c6db12fe0d1404491d295f70eec36d86d90daa2bec2ea8b02995b32b464f837f19112a0e60985510aa60ea48ca841b1505470e6548c9d06fe3332609cc9515bb004c609473d8db61b5c2a9833f066a1cf256cc5a7005a0fc41e44a83a4ee1b6c36a8a8307762b642ea8adca32b1b6c36b85a7232947062d383c8a373029c1118024a36b086c2fe4a45948a041c50c51ad862205d261cc38d240116e62f28c390b7146ae28680ad08d5469e18591a3852609d28ccc4070765464e031808ea2f7096c0cd5173860e0ada8b7c50d015a11b26bec2611af945a615b868aa2bb0974118477786961dda8aac34b2455452e20891bf0bd9451612d822ca287192c3065141888a180289ec4711c8144ce2748102a26344ac2ab919b0ee23182896c7ef0e6d2d8624b8b60a253111c01151259bb6004c6b75115892e0d9a7bcc43f06e938ee8f286bc9c1b44ac2ab919b23160ecc22c840509220dca4d6c4ff2256155c8cd918b1359334624883789993089c0404701a256155c8cd8700998f101c0a64ca189e611b4248911c9937004474247018ee21c02647c683061e1b22643c68b0d020b743574c81838a0092632c2950cc1316e62d805498c702ac7064c6188121c0205fc571017d317600a80111ce92d960088e9a84f7119c2488b6484f309ec19382788e031c041b24c5b85ca076a62cc25d22a5315e2419200989f16442c68c4d853e1982625c0111c1d30fe0088e889877004471e40bf872202fa61cc7cd0f7930de241835c812b02540294c318ad6070c13281a8985705240984c29880e455a612c4450bf9308e21f85fc8f271e4c22d4c218d6218ca60ec5e50b01306e2b581c5034d06fe0df81a6982300546084c1788ea116258dc4ff163530460088e70981f09745d84bff874648025fec39906ed2fee7dd80131c5d2fb60088e3897d708640fa4be38ad20e3c1ba4bdf8882106a05fc375080a02fc1d947418e8244725eec40706c52f6e1c88376979f004c70f4bcb84c206725e4c72d0645097e396875484ab097c12a876496c31d045b08bc5a40211bc5714bbf8e820d9a5dcc3d322ad2ede90084dd0aa92ed6270866093af275c7bc4bb1847e08b25d5c27517530a4c0734ba586f611bc9004ba19e7a004c70b4b9989e60ed25cac45b17230f3c237835c971f0e441ba4b8d8c96183a571cae30aad2e2e204914507652e160c1835d06f62e0e23783671703467c22c4b7585662dd25bfc40522ad2df611680bb08b12dee120822c96eb0ad41a14b7385d205425b7c7f724821a725b2d20116c30dec1b34b5d892e126c7674b5b9f3e2d660098e2296af11c423a8e24969f3ef42398e3096933ecc0098e26935b26b41db8491080a0de2590c4ff06ea0ddc202849116370edc3c989ac963300447534b1785ce1aba57ac475048245fa579c37b15e310141ba4aef80560d140044aeb8c962b9e8dd87eb0c612b963db8824900b20147c04ae3a316116256dd14307651c061d9837b017f0f3c0c140b9817e02e4116870101992b5e1a3875e940b0f641d949d7802238ea4d6c4ff08b920762048368902317ac92f87b2900b004471f431d82f60c72389c4d90e25200e17a92168ff70bd48ff412b8d9e04aa3f3c6cf24891de626a87788253149409446a182f61a820e9c6cf03a51e6e367879a8fcb00cc50247df8da2275a1c2c42f07091cee290873a8fa71b3c4d647cb8da231823dcc6d325251eb614b91d48f470a448bd47678db2476a32ac6d10ca9194e36886528c9f1b44327414582f605120a1c17b028504fe0bd813e828305ec0a0414782f6051a35dc6cd0d751af636686bc8d731b3435c408b82fe022a328c6d10ca11a6e367869a812305fc048408d82fe02322f7c6d30bdd03ee0be80fa81eb05f407a40f782fa03da079c17d01e503e60be80f88d3b1b3c34e46998d9e1a6234fc6cf0d3d17ae36985ea8eaf1d9c3ab47598f721e8a396c7b90e591d363ac874c8e0f1d6438347198f5a1c62382c7ad0e091e3e3ef878e8f131f7c3c447438fbe1d0a3d0c7fb0f411e763fd879c8eeb1fec3ba47a990221ea23c3c8110f0d1d4e40887528f4f20743d347c98fa61f9a3e2c8050f951eee40187e48f6b200c3e445578f8a155a2a6c7bb0a991ece3da854c8f631ecc2a647af8f6215323b1c7af0a990c8e3b183228ec31d841914ad3868a44d20b1c17902c505960bc816482bf05e40af408f82fe023a0b3c17902cd29762cf8a5c8ae716a42b94a4f886a) (ReplayFast.packedGroup 6 0x1b8c2488457228e32aa371c07501121b6c36c86d51736189431f845b14ad1ade3338511184e1a4e8a38cb48d2301e436d86d90aa62e9c4d28b71166e145c1ff8aef07f50aee4d486ed00ea19ac33386db0db20aec38e8b44857726a437680750cd2199c19a832d0d22041428b82bb16691a461bd86ed079e26a44d881830b3601d4348853b0d2601d48ea8c888d2726c42ba837b0dda0f3c4d4818300ea1a4435a92750d1e1b6436b855107a632b465a86fd0dc51a464d8837b079e26a40c1880f1442135c21786910d961ebc35b91c70d2528865dd83d31779203e4078c348d27199c1bd86ed136201d44d486690d221a4c511868f0aea022436c86d714420f4c6568cb50c36294c1bb4a2180ea022436d86d90dae1b546448c9907b2186c0a28a530c7e2884312927494470f3c36d8a23030605141ef83d919111ade4d889a90d22135c365842f0ec64a243db83cf0d1e1bb403a86690cd6199c1bd86db0aa22be45978511166a060c08b9275149a1adc3128163173603042604b2f93521bb403a86690db60d2c0568b2f023e048c4ce8008965f0f3c4d889a90d1e1bb403a86690cd6199c1bd86db0db21b5c59a818324ea189459e8a530c362cec1a78c9895f31ffc333807901121b6c311865105122be42888123069625348fc4af98db60cec19a824516252b260bd82d1008247ba4e3c1630a8615324d4c6d70db61bb44d4462f840a18ba4d4c9a9134e2b224d8c07918e91bb6376837b0aee26c457c89c694070dec03c837f1671271e03c85a30cce154c2d58b2f1406106c8ea89c6965f168c04486d90daa0d1c57891d51366159257cc5770bca1a3c2d78af90cd619a466a8667066a0cb415c866700f21b642a98b2f16820fec613851095f3199c03c8553066a0cb458683fb19aa309c15c851115f12bc60448af0969b13f465e49b18aee26c259cc183192526c636c86d7136226bc564c66700f202248fc4a6b8f761ef2376c079195e17946594079a32a01e4637462f82ca023c06ac6e70e5502fe0d9819880f31bb4044862f06f602fc1bb8b3914d62b242a99195083e01cc03c8347001203540104b4b86760cb413b4b398dda02fc317837b1592154c8ca841f00e6154419d8b0382060082564c62f06f62b0604483749397072c01146ed98da1bb4317837b232a2b04923840706fe32540c183f913962f62560c6ed0c5e0dec93b8183079e2a0c63b4a7f81122e3a317c62f18e61bb605f833f065a49b40fa46eb8db21b6c044929e8dcb1e5422d462f8c5e1bac53f8b030dda02fc19f832d15922b0463e86e515ef067c0fa4ac98c5e1bac53f8b030dda4654044851106962bdc5644b0381121b6436b86d5066a0cb415282b9056e1a0431f864109e614342488251230231c253fc33f06760cd41968c6694fb062400446eb8c5e465405f80890db21b5419f8335065a15842d2864103f207d40cf82b918fa1b9428891550dd5294e22f85108ed31b6436b861b08de0224638928318d118be36c86d70daa29f431785a50ed21a0c340861b0c3a0a94279846f0466463c6344769960629f431787690b4231da3b4c5a501121b6c36b85c7079e1da41a28a530ac91da663c8c6b08e20d4e3b483528c5f18bc63e4a7d8c5e31f459c8c7094d3192c65a46e594d21b92535c33f065a06240fa46e58dca1c5c53f4a698db61b6436b8a690e2e19a45a38b4b0af229aa534c6d7166a2d042bc8a7d0cd629a25a0c6d90dae2eb43358b408c5f31ec317926496871f4451c4af98db21b545d78717169918be8ca8c6f0b462be432580bf22ca46ec3f787c50c5e160c12881ad01120cfc19681a903e92cfe59f8c7695f31acc63b480d97020da22b9c335065a1bb42b982b680d30554034436f8ee20d9205fc0bf0b4e0dbc1a380890db61b5c2b285c707e22032576c1eb03311cf6238845687772b2c139412f91a2235c2eb88bc817f1b5436b83bb0b4a1a0c3408b430a2604b405f873d00562be4576836f068e1b6c2a9812f0b8e1724027807d083e317c47f8c13921a17544834b4387762ce62d291ae95f30eec2d2836f068e022457bc1890ac904be097923e87770eec05f8c9d002a314a576c0bf18252b86049805287770eec63b4acda4821eba55ecacd150229b252cc58d18e5190e57686328777199c05f836f01120cec19a8643167e2b848af81ab18f21cf412383ba8c870cb419a833b067e319c637866705720dbc04486d90dae1b5437e927f0c7e14446388251092213f459a918108ba1e643a6822d0466190c52c861d18f1190e2eb8af687770d1c044855306760cb413a827703120eec91680ab226a107a1ddc11d0cce0cd419682b90db21b542a98551090e144455e83bb0c86107c3a4872f16722d0a05fc0bf04a231dc8f29264817f02240d58c77017e47cc3118af8a3e70dbc1a3808914a615942d28c7ca3cb02fc31191e4817f0dbc1a3808914a615942d2859706760cb48f98cb919ba49fc56582730aae1e0c05f51f398f60dbc1a3808914a615942cb86d90daa1bf431f849123e631ba57dc7dd18e52b3e57d86db0db21b5456751f3a2ca1e5463884fd08b947961b787dd18e60dbc1a3808914a615942d2859718fa476c63d51df8baa2bf28edc64b0d6646de3178aed8fde459255fd16104592af655f8abd15d92afe302860b157d2bde3358af6a31b))) (q (ReplayFast.packedGroup 6 0x2c3454f8ac1840e175c21c85ed1502023a404c809032646ca55cc0890db61b642c7801b0b190d06404819315660d046364809877e31cc93686db01121b642c68c41074620221a0c34117cd2ace1df8c72954309641164a97a43201523e1c02f0f851f463e892028dc701e43718cd2950f16c454843c38db61b5c1e14a71867e0cec19a832d14e20f645e883d314e301e464983d517ad29a62ea915694c347c43d84a53a2a208b2526c46f06a5291e90880089447047436d86d723be2ba2510c0750b5e0472505d18322f9280e9288c92939b00cc28583ca935300b400447d5805a0fbc1e447cd8b6616c4598473d879e1a4e2ce91568d2301e42a9833f066a077c1ff8bcd07b2273463b4631881631da22bccd70dfa32f21dfc9b118de01e42a9841b077e0ffc636833f066a01e40ef8c77080e1a4c4e643bf8aa6106c318845718de26c415d8691077e31b235bca0b15a50efe1e7833f065a1a4c1df840917e600a4049914f00fe01540fa818914161f521dfc59d077d1a4e03c86db0dae0cfc19a85e5080e26a2348c6db0d2231b48b88c768d2331b436d86d90dae31dc2f28407170e2e245aa860506aa2dda318c63118f1115e63789b10576154c03c83fb0aa215d41d4869300f20cfc19a84570d6d18c603c8c7518de0aec2ba80790aa6154419f83350c621a441fd8c6b07520f4c35bc1db152d1a4663686d90dae309c63887690c3629845c146318aea1b6436b85530aa218c41d48c270c360d543b484bd14c21a442d885b316d51a4604486db0db21b5c36a863f14c22e7c2da8b688c6331bc2ce82bb0c6206b434885810f8a46ea348c5e518ed18c636c86d70c6216c45238b5e8c63311c36d833b066a29c40c582451611115e36d86d716a216c45a943bb892e2b8a15dc3bb067e0cb415d8553083631dc56781f503f2062403c911906f615d436d86d908ae32bc6568c9f0bca48045c3846f0e7a45941b083ff0f2a11645ce8ad308c232aa22bcab900f21b6c36c8b870bca31d21ddcc7713620aec1bd85e50d220eec8dd87c50afe06b42a8833b18f6009456581028777022419f833b066a0cb42f28af1225646ec3f687c50fd60ddc901857f092207940d68631034e065462a438184ba2b9a15dc2bb06f601e404486d90dae1b5419d832d0aee15f422b84f307021f3435b83bb19a51ade3e683810aee115c2be82bb06f61a4435b8cb90112277c5bf83748d6f13cc04486d90dae1b5419d832d07771a1435b83bb0c811ade2ba8335065a0adc35b80890aa615445018ac1083e0ddc8aa84c094070d1c044855306ea021c20f49df879e27dc37149c383d646f2374c0930dd11f363e6837b0aea15dc2be86b707020d1c044837706ea115c26b82bb0aa6270c0d5802113be024c20f49df866a0cfc03c81db00ea14c436d86d70d96154c1ff89fd014e2acc54389df153e01b428f82ff02fa10bc00487b701c22d2c41286230d75270e3e6837b070202241ba8553004201cc20f47cd81121f340d48017066a0cfc03c81db07020d1c22b84f30aea15dc2be86b709ae0aec2a98a03020a288490f91f507fe270c4fecc75188e073c5e649c380ea14c436d86d70d962acc4e189fd153e147c0bf843705aa00ec8f74a218dae1b544074a03866a1b5c36a832d056e203e3428c7c8f9b0dec1c080890fc60dda372c335005200bc0a74381a2be15d41bd8551070249dc2dbc48b24010e0636c80890daa0e043e686410c7e1b5c22b84f30d02165c2db8685066a1b948d591ce8dcb0e0404486d50db218fc2308c6d0aa61f3436a86d708ae13cc1c086810836022436c863f0922165c2be857706f615d41bf8c6f00f21b6c36b833f066a203c37283ad13532e242da81db15411b9636d8b6303061b92407c6b700f2154c1e783ff07f62e2c61487d595a62fca3e6c3810aea15dc2be86b705760dec03c80890db21b542a98cd31972470c6548691068a48042378183079e0ffc3e685650c7e12442308b8b226e2fe23e6cca9198645948ab879506c211621c0c57700ea0aec1bd857500f20e0466991c319ba1a44900864b0c4a11bc8b28cdb0f2a309c22c8cc287031b5c22b84f30daa1a04636857700ea157c1c086250c96154c20d85750db6154493b8c6f18ee31e42038c27097a2de239ec37b030632b21c0c553083615dc03a84570a62135c15d86db0dae1b2c5e08cb7194e335c8bb838123522e241e7851f0faa1edc17f88250d751bb60a881308d6f1b6c19f833b0312072c46845b7892201e4657837b0aa6328c50183cf07fe2e2c5f780930fc6008222bc9b10aee0dec34884570f7a1f3435b85b688af1a441bd84570d6f0f3c0c186b68dcb101c64a46e399720f4c64e46b798de1a4e1e98c6a8d2316742cc8cb288af451c2bb837b00f2154c34883fb240211bc22b8cb5184e45943728caa88af11bc04486d90daa180c3258607196e18fc24886931956461c22b46938db60cec19a845f04922c4a348c57706f615d404486db0db21b5c5b6916503061e546568c8906ee12443488cab0dfa117c30d8a69196d1a4636c86d708ae1cf423786e285770dec36c86d70cce1bb403a89b10b3626a4334868f05761a4434986b7228e1b8e30d8cb48d6f1b6c2a9807907f62db403a80890db21b54529863f16d218948a38cb68d27480435b869322ca1e54237834d184e) (q (ReplayFast.packedGroup 6 0x30419681770aa20cec081839100f2154c891812482b3024c0104125868227dc08ac125022a0304196817302ee00bc15d80790dae154c2a8833b07f60564056815b0206306424486e313ca02d45b3415986820d1c03c86d700120124478805913f9049608a80c1065a05cc0bb802f05760d041a380790dae154c448812507f628640ae86e2824b045436d86d714520304196817302ee00bc02389b105760d0419d83350fba05640938125015a056c5128a0f190a11845e18ccd198614c431189ed0bce1fec1248a0882b31b5c44891fb0681045608a82d508ad0456060832d02e605dc01782bb02b2045223bc0790aa60ffc56983fa88af0304196817302ee00bc15d8115849e0304196817306760cd408a80ad02b6330c642846113da092422b4461990a330c060855106760cb413b84c119ba097424d8a0c88af15442458cdb0c0a181c503424f93620d041a380890db61b6436a833b065a0024024818904e619041d888dd0b6224e20f1c49b15c50576004815b8dae1b5409381250d090566060832d02e6056403c855307fe14ac08289b105760cfc19d833503c6056c34e88170e460514122926318de26c41ec8c51039e48f4547415b8db60cec19a86030c0e093c0ad8a930b6a2c2a0adc5af0b622a3a0acc52b027203041968173020a0aec01b81450e46205c34e86030c0a181c060832d02e605dc01789b1068201e404486db0aa60cec19a804900b20fec029807106ea0d541248a87161d012603c9252808f0304196811d2532011c0bb817300920b540ac404980f2154c4d883bf07fe01741fd834d006e01d408e85b105760d041a38c6f0dae1b54365815b00a2276c024869502fa136c0938125015a10e423b8a6d144e1a1431e87d9198613ec2a6415b8daa23cc35b8a0082b301e42a989b1077e0ffc082805d006e047403a82bb0682022409c852b028a1c8439186e7102e29b434e86030c0a0564027807119a211820acc6d50aa221344e787770915012644980491401011e03c855313620efc1ff803700ea04742d882bb0daa1b2c22b804702ba27744ed89e102f20b542958145009e1c8439191c713721b9c40b8213087229b434e815902b60c8c32687ae82bb011c22b80790aa626c41df83ff006e0fec03a811d0b620aec36a86cb02fa0a3426d815d0b0605640ad86430d2a0b5429581450e46471c19185e90f5d1a56500804f1375190e0ad84db02fa154c03c89b1077e0fec1a683ff006e047403a86d50d96084c21c84770c7a1ecc37380908c7b14ac2918a1306aa287a2c1c34d006e28cc4fa804f05aa14ac4de814508ee1c8c520881706aa1a743028a4a82bb011c22b80790aa626c41df83ff006e01d408e85b10daa057451989f5009e0b5429589bd028a29b41e1c6e70e41057626d828d02fa154c03c89b1077e0ffc01b8075023a0304637859d0d96030c0628b0708c2013c1e18213087229b437c86e723e20574321865082bb1a5c34a876102ba1eca1e1c4db051a154c03c89b1077e0ffc01b811d18de16741a086d513760b54295814516961c7c31186fd23e219441e1860515c511862a9807913620efc1ff803700ea04742d882bb06820d1c36a855111e6280455482d50a56051439087230dce205c536869d138a180c3028045154e0024230848a808f154c03c89b1077e0fec1a683ff006e01d408e85b106821b6436b86d5008e01440268a3313c22714062847715522a641b583550c362a8c03f8aa700c218145fb4457866a041490c855300f226c41df83fb00ea160c61384570c7a192c926463d8682154c03c89b1077e2bec1fd445786821bf4228855300f226c41df83fb0fba01d466585e508ad160e082811d0a2618f42c18605078631bc2a9807913620efc1fd859d0682022436a8b2109fe0d545c9463d98de26c4060859d068202242a8862309820de420283c309362c6a2c1c1050a26047415d8c6f0daa160c27f83c28b07289c4f4828d09b604aa1e1c3410aa601e44d883bf07f61f7403a89c119750efe5108b0c875f1b6c36b83af153a2ab42d78aaa875f073436d86d7224e0f0a15dc3410dd60aea1a9c5ed24be1ff215dc07918ea0d041d786fd077e0aec2288c6f0b461b6436b858306a6295c66c83d3149a186a1a9c3bf06a6179431e43538b060ebc1df82bb18de168c36c86d719aa309c30d8c9508de0f4c1a9458386820ebc37e83bf057631bc2d1868f18f6192c8dd91650f8a1f242c1914300f21b6436b833f066a076c623818b156d0ebe38e8cbb18de13f42d18cbb068231bc04483af23120f3c237835d14351c7603c871d199e1c7450143afa256466c8b2879510120eba501ca03147a32f24f6c0890db21b5c4f64a3d98de168c1a0808922ca44ac8c48795233611bc22e849106f210141d783cf07a60d7464a4a03969a31ba38ecc6f0e3a13f4638471d98e2199c2888a030bca1c7459a4a0398de168c1a08c6f0112459489591890f2a466c22e849106f210141d783cf08de01e41ae8a029383179465e4809880a46441bc43bf877e101451e8a7f06810efe03c8cc518de168c33386d7066a0cb41df83b3076e2c7c51083d909fa1c5c3348bd519761ddc15c8950877f466c63785a322550d061a08335067e01e40ed83bf18de022436d86d90aa601744048ab30b1a2ae41d183fb0f7e29c44fe8a851382) (ReplayFast.packedGroup 6 0x10ec20f4555853a03922a9c49716351546284846c89f7137c0ae43b788160eda23bc2db02464862232c38d0229118610e82d901a1115e2b8837487af11142ff40cf819e0da4383877287a3137408a43bf8a120f2a1d8c307025a05ca1d7c02901261efc02a836b85ca48621b1c63918c90d662708662868702ac25c846886830a7c3b3433f8166133c07b433b85de09fc90243358a5601042da814513a61a7a196c0d702050afe14486070ca10af6187863b0d890aee1f691c0849f137c27680e8849b13bc081424b9586123a124c4ef0cc907e62ae858e834b14241e5800108d5068e1fc8182833f3c242388f04805700ac5db419780562dd20aec02b13e5056e015877a824300ac5e9411d80561eb208dc02b24190456015855481a300ac1a14089857a0c9415f4079849a0cbc125407581fe0562015c02b00ea16a42b9407580f201d463a4077a3161fa203acc7718fa01dc068868f0cd201d41df85e501121b6c36c86d718f231cc30d858d06aa31ac00a8c4681a331f403b87170db61b5c19a832d023a03442eb82b9168d034608e8b3f01121b6c36c86d7067e0cb408a81f501a22bf420285e50236296208ac11d022a2cfa08dc0890daa1b6431f833f06760cd419681f518aa03440d1836b18d9045663e80770e2e166c04486db0db21b5c36a8335065a190412882b915a22d1c0cf85e50b1e454c63f40d186b2288a03bcc7d01121b6436a8335065a0ae4932868f023a2cfc31f86410f821cbc2488c7d0b3600ac3e385570dc21dc48c58077166a142c88d407784a2124408e80890db61b6419f833b066a0cb42f285d70baa31cc2c7858d035a0dec0cb836318aa31b40cf836b14450126202836480870fbc561402b82ba26c46378079067e0cd4024802b0006160c0ed846100b227f41d788e2805701240218341068e31bc00480d1005209241a083470112010c00480d1005e159419f833500f200a40ef86e5136201240158115245a2b1403b867f0bce30ba08ac34100860d1c00480d1005e0cfc19a80790052077c4d88049034a31ba068c02b01a20d0456b84fa81a30d04044802b0aa6107c916832d0dae1b5419a81208093154c03c83ff0086034423b80490052160c2308ae081e3235446885b1117503465f38c6f1362045463b4043808600aa023c475231100ae0158c1e80871b5c36a8335065a02ac0548120805726c415d8c6f00f2022436d86d90dae1b2c2a8833f06760cd4060802b008e28841e883d701a2115c2f48ba3176626bc2d98ab703be056c52a81790086093c1d887770982040c3118465092a13540788b97180e3034941848a808700ac2f486d90dae056c52a833f066a01e44d880470db62ecc2d98ab703be0cb40148043023607e44ea8bf300be2c020adc0c108ae1b5c36c802b0bd20cfc19a80791362011c36d8bb30b662adc0ef832d02e630f40ad824e8bd326c4023802b00f21b6c36c833f066a16bc2da81db1561125629f83012425115e22b804688cb1b6c36c86d713d616bc4f743b386021af2068c9b1008e2884068862b0c4600ac06086d90dae0cec19683b30b5e09dc59343b39362011c51080d10c56188c01580c10db61b6419d832d04ee2c92068c491008e0f3c4d883410766125406886fd13ee49d2068c0d119810ece15d849107660d0404483791362011c510853718de0f5c1ec83d100561b6436b86cb0aa61edc3d988250dce1aec18d830105fe107c02e808d08ca16bc580807313a9119636d86d914a201c44e843b39782034604486d90daa18fa023c04718de26c42ce80d10efe0eca1d8c6d70daa0cd4196812108ca17a208dc02b0aa60cfc196841f03f22b3a08ac40b0e7903462a9807907f60d041c88af0808f0d044fb802b0db61b645b889b1077e31bc2ce804714d23252023c9b100561b6c36c8b71077e31bc56e859d0baa2ee2015c115023600ac0ae804701a21b72127c341068e022436c86d70daa0cec196824f00120624139893d0c820ec2023c0c1008e046c31e4643a3761f1460e463d8aa20cec0818c6f136216741968c71180a18f4260827718f618943138a0d13c602d4571463d865a0cd419d833f18ce31c404486d90daa1da4320863f18f209442488af48c63478c35e43af87b22f320d2c513034a0eba2f4c6d70daa0cd419682b70d090346056850d026500ae08a811b00560574068802f09f7154c20f8be7136231bc318869081a30cfc19a807903be154c1ff89b10dae1b5489d868509e6034427d85e78db61b5c2f385e90f9a2cb22f4c6db0dae29142d88a43020e285a2f3ca9513f6041c51840d1936231bc068915889f701e42a983ff068231bc124c9f714e1069663884ff185d048615b85130d0900ae0158c76823f117c289402b80520cfc19681f90aa6107c0158115023e06945f38155185d047e637840b17cd046e19a82490236047c0909218823f1b5c36a83350d0a047c90c411b84920d041a386d70daa13ec3428583023600222c1c6d70daa1584340411b866a046c90c44fb86820d1c19a8a4708c31b5c36a8335065a15843418123056d09262a8833b0182040c15d8c1924720d0403c855304920fec02683da88af26c415d89df0681092615d8341002627dc64e415d857631f208ac0c105761b5c36a832d02e6045408b8119101d04962b08681025a1a0a08ac1150682))))) (q (q (q (ReplayFast.packedGroup 6 0x11ee3ce847a809301248a74bd58ee22d125e9c0131c312f46077837b00492f3e006801119e52f0e0068bc2979b2ef46894bc9802233c25dec00d17792f0e0088cf4968f00545a34bc18486431236bcb45233e1b5a5dfcd0f001e3e2a5dec00b1c492a4e1118a929777350c0098cfa9773343c0058e20974f11cc5d34bb788e611c47574bb3847a33fa5d7c23f047a395a5d6c7a70a0d2e9e2388e5695432a848b58ac88227044c38c874a974713942748158973f127c12e80ce97132e247cf4b9d9cfa00447de4b59802a2d625cdc015179d2e5e00a80131c612e4e28783cc971f0a3c1224b8b802a2e260088e5c970f166c9424b81970241725c1c0111f152e062cc905e959306cc5644b7f8126007a5bccdfd0152385a564c25903351dce3b9879915912dde12d86fa96eb41342cc904e96e33b640548f4096db09c40d44b6b847a2afa5b4c2ad0b36458a405c74d10152d8e0088e8296bf00447474b578126056454aca9500452d562ef8a57017d2d4e357868896a308640684b4f89320da25a6c499234a1b5a5a5c31102e52d1e0098dfc968b12641b34b43802a2d0a547ca8f1b2d2d0e0088d64968313742444b3f86f612445514b3d805a2c6c08a841307912cee110822700ad2ce628a83cc966f0b7c0ed47418b421d0259ac4dd091d2cc616b8246965f16746e04b2d8142015a593c6c90d052c961d28022963f0c0c0684b1b87d60452589c39300412c3e1938176961b0b6c90c4b0b84ba2afa584cdbb0b42370a583c9d502291556132855503512c062a7848e95fb07040d44afb9b16363c2038d8895f30a4c0814af580aa0b9402b4af1891e11a2574c31102ed2b9e2cc855695af2b5c6b8823d1ba52b7618986c695b7150c40041d783ae07540684ad7847e090c6b14ad189c600921dac4ff07692b3e8ce80cc8ed706cc130819b225a1daa565c23f22892b261b4840516560f32562c509077e26ee4dd83cc954308fc5504ab989760dda55bc5a31b911cc63e48730956713f42d191889563196c31f4aad847e3712307c2310ce60944358864680ef01dc30749fb82fa27ea4f9c5a113e51f462cc87d08e9f05f43a7475d82fe1d72408c17f1021283e0be8a0e849713a4125449582f21252321c5990c852aae2948ac88e2705f438948038a62200a526c2ef14991c760bf871c86b70d141ad433b85860cea232c38b08c9193632683c8950b10ec5424a69842629a2525c20714950cfe143833e866b0b4c19a46a18d9e1a821f0c42707c128ce26d8a32944310e45104a1b8ace286a50bc567142d1eb629587ac93c3169c4f049b9873e26e238bc4db0e2d1f7601887dc938300b44e0432d85260cb21dfc5a9077d06962d481a48fcb0d2c3f247d38a561f4a3d1c30b0f4528f61848a3c93cb0c344f24181806206023bdc5690ef52aa618a86c4954f0c540bb4aa38ae20dda1a0c4eb06810926150824886c713841b1424d8542093234ac3090d292a7e88a8a9d892e2e0254cc009004202a454ac29d02052a4e22080a6951f004c6ae4a8787da27da542c43d030529fe20681eb151129de194833704e529c629083e294d310e40468a811441296624f836694af1fb439a4a55842a07ca528c2070bd92936161827f0ec1292e2ec85ec948f37846f984071bd1291619b83310489098e07c826325461c22521c55914830f9c0c1843d079128f633e86c694670a34329474f89b60a343a74a318e1a03e23aec21308721d72514c02d079520661fc89f68eaf1d5c40c4a278b3e2d0a512c5d10bbd288e25a846c9443084c2f54811842610e440846338d6618ca50fc5a7005a0fc41e54a1b8cae163250bc6570b1d284e27e91468ef30a1c3bc4a0f851a136c9124a0d8b5215921d9c53f076528265b78654940f18d43644a038f6228063d084a293fb1b9c3b049fb81860a045e4816693eb125c60b49f3880e48041ae837b079e2b6c5ee49ef8dfa04520f0c1e11bf927b65ab8b4e93d715742ad922893d30dfc5df49e581c605ca4f1c485022927861f683ca93bf0ddc21e837893bb0b7c12240cb82aa032a4edc2e7042a07624eac3cb08760f324e8c5a50d461a224e7c43f0bfd27160ee88e286b74804221835a93830fbc1e349bd8b52321a4ddc43b08da0f4423549b988fe48024dbc5990f7926c62b391ca901f0bcc158825f02c920262b4838f0b211fee53b81828fd3167c8de45b98b3216e20c3c4890c4106060c381810fbb106403f47cd8cae18723e2c14302c64a2438d47c18e1a320a3dfc53f060205923d6c2d50d390f0e0a283c301191a5e22086968eff0a5c14781a88ef70e641ba41e19aba055470b41dd83ba0cc40f04769804a007c26f844b02291d9e2d091988e7b084c21c85ec8e5f017c17e81668e3b10cc29087b08e2f0a3432847078a02116a37ec4e509ba0dda375c30f0c761b22372c2e3136d1b8e0188419079119fe1a3867e8dbb160c7bc85fe8db7160c2ff844d00451b662b7856484d709ac0d546d78932116235bc6b70dae102c20690a88daf42d420490ac8dab0c540ba46cb8c0e3c3235ec6ad0c411ade6e88dcb080e373234bc21900e6029a34ac67d0d891a4618986c88d0b0c3c362435b822a137c26e835a8cff056c1e8835a8c9b0d740c184e5087a045231ec37509f60de22f4c68f0c21179e22d80771719160e22485fe8ae7) (q (ReplayFast.packedGroup 6 0x2e765ee8b9ca497101c58e446388c60d725edc56d096a2f6a924c5670c8d491e3fc815e940b16745025245881631162d08a7898071b244de433d8d461872195c32b0022311219cc3ed03050cce2bc87de86570ce4199833d0656300a921c38f240131f62b68c7ca47f10341b4523d853a04f291dd22b020548e6331835909ce11a22f0c40d0bc148de0d48217035548d62d28c8ea46306f40f781a6a457138c274846895f313a457c522986ba0ea26d4cdab1b5a101c6d4522782ea0c9490c5225864e488e1928244a4430c340748170a3cf14ec36682130baa479a90fc0e902e5485e33b8aa8a4270a64081481b8a6e19ac35d881b0d3948460c184888f530eb428e87af0f52141a1c3c361070d20061b08410837306e492a88008abf0d242af83450b92173422283fca41b0624139485f90ba217c004520985ca0762903c21d03b12d461858b50a3df111c1fe513d843e076265fc4530a0922b645688ab0011229645188a50011228644f88a1001126fe02589be992f01340a74c8ba4861952087c4ff021d3056363863e981711348f74c099812322c6058479197d302660a8c0908ea325a60ac47108e6305281dc2e10489310e17280d1043a087c00f4c0198020044621502b85c20542813c2fd02c92c7e1478b1e93a3144c4e84b77892e2dda80fc0a5038e0e9401349ef93de10827a5d03b1e96140c813501b8772145a71ece3d2036407c23a8e389c7b40ac89e8e3ca05711e4239902a8983131426084df06e948160b9807ca4070b0c8fc51ff889a17fa8fdc6291db947e6142875aa3eb0cc490c51f380e205c28f7c227014d29661168747225e29628f2c30b043603428efc5cb0b8e0b9c35551dd890611a24ddc55913760f2a8eac4dd160d472e2208374a38725d44e291c18b6225c28d9c30d04e946be4ea89fe971f187432282e1171d0a5614782950c3946a604482b9060e04ca8d2c2d70489468603c890ea33f244c48b8361123946760c491999ee6313e0088e348e631574627460d8e6218328cac0151ff546460068d1ca31f0fbc0c15187a0be07ac7fd517d920e23642d8890a98ff11c463f517783d6413a667c567199d27ee17c89fa90231b4c408475d8da61d7224ac6cd09292e7663a90748db3062436c4b97972e2e72562c5a915890d6e1ad835ca16b15bc85a4c758b3a31d2636c56d18d92ef60078bbc949710ac5254c73806631ca5c9c03317252ff62b48bfc957315b455c51718126008a56fc34900622b7a8b5c299048d457e1a39134941b0d2450641df843a0b9c0ef515985b20ada8a7c6a30d012b7e56f863ca22315ac888513b8026396289bc189225b0d24935512788320de2891c6a323b9446e1d38074a2331a8c2e44a9f86fe2a7a639c5a918e52e4e2d48b92a22307140d4510388e6392a865c75105611bee1bf81b30df53cfe79f80a91d9d431626e8644a16b09b40f881aaa0df11148374b4586f62d12851c59320df08942fe5035892e1162651d28902cd19c6237915108aa08bc6518670a067169c2fe4fbd89fe41f27bcd06f0b3e41b27a7c49909fa101c8d04a35880e28d27a2c6a30b8d3d0e2d085a321953d0619486c8901716848274673901619ca79ac5a121013c9e14882749e0b0c543644e9b804a008411181ca9c6316844d64e1b8d46188270bc25b22f937a62d08e549ba740342cf90069b9b40d42cf90329b9741c42d190869b2f41f42cf90769b1f363c2d185a12221363e881859f21fd1e4e27f87930769362e8c587069b130ab48494d138ada315266ec79f094d336e003800523a5336666c85a30b3e3c8a66ccf270b423cd2661cefd0b42330a66bd2230ca1335600a8c929953097465446e389121b8a669c23f157d3346156915c999f195c50d8593044a308a666c61b05c60912665cf4501523b72662c5a90799330e77a80a91ead330679d80a91d9132f62c58a2e997747240b38cb98a86209a371c6570c3d06060c084fb0dc532de32b863e996b122430f45e9848217a262ac64518aa18fa659c3090d9132be310861b05360d6259ec5a9167932b61ac861e99570ab48ba4ca99d8a09647a74ca38d1a328a653c2ad1f39328e1198620993f381c0558e848f7709047e547458e8a1eec5c6474f8da21d3a60bcc171db509961328afc993b40040558ede99333bf40559080992b3a7c0558e0e9927004c7104c8984c239b2643c65324ae0e1a642c241157d30760098e4e87ef0fdc08a4af395e630725aac59916a931fe23c8e4e97bb16745ee4c7d896a0de263dc417022908c62878a1e8227044c1184a999532008a63cc32903b531de2d0840b229131d62d0908e98e7143c1e54c718a024622637cde30bca3782636c4af18d70e5c1bb4c69861607ca1c0c64b09360e0231ec6e30832060431e4c67a306319612c917c98c70ab48374c5f8c8a315618786c698a712bc1bb4c519e0a02ac8514c47802a3812620c5130d152f360098bcc987b089c1128022986b0c1c0b94c2f80223812614ceef01523d42613ce630156380a40ec4090de620725aac5e516a9307e0088e7298333ed40558ecc982f02a47a14c0d9d9a02a479e4c078f121eca602ce010156393a5fcce05015639d25fbcdff015638f25f9cc631d352fbe70080a91c312f9e77880ab20b12f762cc907697b328cc5ebd29701f11e7674780ad1c35) (ReplayFast.packedGroup 6 0x286c354535b86620c9436386a70bf94d661798164a6af16fc2fe53558c4a1aea9a9c6130cc145062df914117fe100a9a8c05f040a023a9a7c0c325fb0a0407c44d389a64bf29a5c179085a01849a5534d88a614b4501534b8a7a1c429a4c1070a722aaa6efc30702ed37566b38dd508e611a46ef43c381ae05ca18dc31b06320f0a9a3c4ef054219829a2c62b0d754d0e21885ea900314d4400526f8c6a2ed2835c43924dd34ae7c6906b039e34aa959c28725654d062718114947f10ec51f4d43818a03e22e7c3cf0b6a0d3c2e783571a854cfe0f58dc893c30aec4f0812106714cf623f81148c9b0fbc326533b84c2127c066533989d64cde21e8114a64b0a7c1509325265204528fbc25d23ed443681b81b3221a08fc85e5037a06e08fc80b5335866e17fa999c58500494cc647f897f0bae2612997c56100060f344be93190d6d4cb60fa8080a6570b0c1678950a5174a2c0b35329803e112c012532792722af441b5325853e0a84991c4eb00494c8612d931f9e0e125c784531d9e1e3b7411f8f36a6372564225883ea547238c9518974a63324dc48f822b12954c5e166813ea62b135426c895aa62747fc2e35311820e3afa987c8bd03162362986c25904b6384a985c8e506c223a2984d309126a030c4575309818a031c44e53079106222c1b088869dc702ec05988889ce333547384ee19dc23bac24b8ee2a60b06548ce530391ba012c43f4a8d858e0b441668a8c9e4f06247934cb982c632e435d53018da608443ad52ff8a7214fc4cd52fd8c120a2432852fb8606468a882c499220949a6002800301120c1493452f9831207da97bd2df1db94ba600292e8a5eb15741bb84b118f54bce5228189244a07d2978c293061e09d2977c4dd095a46ac0b952ed926a0d844954dc7a33a000c47f808303d6371a975c21703e54ba627284df08d14b9e00a9062a5cb0fe41ae52e39f3639660088e58a34f00140c480e7234e03b2970cedd0022384a96fc0151e311c6638c8556a5bb10cc293808d0d3e490437b52db8312000c00b829d01fe072c08a821d0876015a96cc0bd0176213a96bc0030ac20fac1e4844100a94af695e88daa5ab26bc4c786091249333603c829919994b4e00280031296042445052d18aba110c222858ca59f335471251fb800a03a44c6898710ce24cc06391faa59b23444698577118948864c0836112c53fae91081749f530b7415c4e2d9f523fac1208e2ca597254c2ee88f8a5932aa418a84b902e53ed64b589ed93da3ed47ee84791c553d1e7d88ca71e8d418600181dd05b24182963c0111cad4b1600a8e48a587090c67952c18b5a073c1ec89c4a57f004472352bd91ce02f443c506180aa087c0ed4d55a08641941568f5298ff31fc82c84751c912e9e5d3906099f7000c1ae80591a86355423c8cfaa577135414686050fcd4ae610e92b785b2076285fc003002e0152754cea9047a090c85f4ea99d5208fc73252b589ae322a959c0bb01f5322e14487cb0c0e322a2e0c2e70b823abe11081da9cf310c42f74bb79cf22edc74e4bc19d5e08f45e04eaf9cce08fc75751a9800a000c8d452b1924a02f44c752af91ea02f448052ad831208540fa52ab85b20adc19481d8a55331a4482528fa51e3cea7decfbd210d4a9e7ab84fd1eb12b860018ae093a7274c3d652a5800a000c16b91a89a5334a41e98d2ca547250c4bb866b212634e40e78f9ca5430104698529f8366282294ec3230e46050a94dc9510b6a250a94cc951129e18144a3529391120d3c442528f9a16073c7ae528d91ce01044b55283807200ec47152818ac24a040ee447b8a5a114c264847b0f614a062e3822103b149fe038841ea4fb14bc93dc4270f5141d683a83d520b949e644885b5110949de0c48e111c820964735463d8312157437e88e71e2a138426f84e3096212bc477837510aa09e431e88dd0ed2008411181cb064e0a5c0bb88db0c3e225c30480bb0186384278ac55d18d518f620b81150aba1bf461c88e70ac218f40c4815b09c2138c25884af11c223bc42a827911ba1da40108159044601c41fe85ff112e238c47680c3069e15dc78a5275851615e43295273883e287c611526f8426023a936cbcb0de30554378526b82d2039a934c13305b60ae25bec59f141507063a3879116f906f60de81c101a1499e1749218a4cb10ec1cd8182a4c7060c21d802aa4bb145c236525b89062d4292cc18307ea00aa8e5c4dd0979363e27e914894bf297c6c7859d20f924c6497893100112c4e2ae839323962c4a92bc5a90c792d461ad8468833346c40cc495792aa255c2b2432b86562d428f2c32b23c9475619591d4a35f0cac8d74b0786562c1a4ddc32b13750f4619583d0963f0cac58f49ef865627ba621c32b18850fde19583f698f70cac63d4b3d86562cf2562c32b15892c6e1958b1a83af0cac0eb49e38656278a3b4c32b0ed113ee19584fa86b70cac1ad467f865619fa230c32b08c1119619584648c9b0cac326402b865600aa0cbc32b032d0576195815c82b70cac0ad4121865604824ffc32b13fd0476195811c822b0cac08a40d18656034292ac38b24a70f9c0c14c8186560f441b94af98442160a069d1111902034c57c4c2198421a2a1b6c32b072212dc1b9837706da480421d847f022949461a286d8a49f169436c436d86da060a926c66b0255))) (q (ReplayFast.packedGroup 6 0x5056666861ea8270c4c1828682a82306b4011540f8a7a46faa06c307025a05d257fc2f705f62bfaa05c5d900c635baa04c1950bb236b2a03c04f227910461b08410a80b0c0c13a514f862a020a70dd14f0d4616943418e1b1e82186c14d850f032e48040ea93faa8072234983888310f6221c2ec857b21dd50062688494a7ff054c24893090192216a9fec89310f632ec44353fb8a9e0ff29fcc53f145d1ebe367842f0a4e1ebc9208698a7db05fc26593eca7ef1a8c30d8e1b053627747a04cc98436332294bc49b04c224d27a0cf411c361a8c2d292970d053d0689185a50d461724222861b022a197432c8f40a1ab005486a4f419e8217fa94bc61b05ae0a6c122511d8a6a10a436793689467083421a85ee8de728cc26d929701ed09b620386f32239099e136826701a149b60f5926c8ce719cc8ae43c58b5214241e253f587da0ce4272835c99df2ecc120823f19dd1a1631b8684a7e70a648994f7797362fb65f68f7695ef085c1858af6a487142c01983c7082611ac1e8846c871f15a41c7858d09ce490a7eec6a307fd3ca62068aed03d61cd43f685de95f31a8c0c1912315f2171a5a5c07f1696020278bc00124b5381e7ee82411f4928767038a1d1c25382e7058e111e2e11cc7944e0b9622382c23c8f12a7e33b6c76582411bf94fbe41087a1094d2c4623a84711c0903ae07580e9015205d2552c79f0e112a465488aa505962c42548c2d3059e2a429f6c4370f5d4fae1b080611bc92d9e0d581ca943b125c70549e78d420b3405e89e7050e055a350c60b017a1a8250cc53727c5285650e8a150a46149450c4a15943a28542958b66943b1484293852914394fa615986829cd701bc8d64c7f82fe1eda1d4c613090d009e63f8e6b004e0d1c1a283a90bfe089c01153e7844e47fa63fc4eb09de31fa9f2c23d04863c329f1c6cd242918561718614a7c316fc1fd53df924e245c44d8cbb11e94f76987818b112e23cc4728cbb85fa32ea991c11509de4c8a9edc0b3016a2462013c027266b13bc08a4027804e062499292b30bfe089c00f52b3844a072a715c8970e5e20c22ddd30d1c05009e2dd80270bfd161626a92b2804f16147358e2b0542009a750c33102a128be2178521145d38ee3668e3a8b0b38ac99a85849cd708942ff42a189de0a84331429f853e072a715c56d0bfe17e411382250b7e38ac9ed86590c2648a401147898a4213443d987890e7531fe63f85fe9cc707ac6bd4e2b8bf217fc19b86a30cca13ac1248c7f844a009e1138026974f31fc5d390829a7f398c73584711cb934667158ea1047e398a5d9cd19176634fa9edc3310d5516ee2b285bb0bf118c636682f50c62480a603c42f18121cec2908c068b7b16f435653d98cf21ab230ac29b0c2a091a9ebc3010d75274e4e9937aa7ab4ce41e453d38a9e12fa9e8c44502294f3e20b838b06e54f3620387710f061fee3b383cf0ff54f2e1f38114a79316a43ea918f232e10f44f153c783d61f428a7c5a5229d4f1601889e3082a0aea9e1c64127830c243634b8d80622b12535ca6b17194efe016834900124ef42b0844107914ef602a836b00ad4eee5228b1ea77310f4225807ea76f480450d844513c54ed620a83c8a76703fc074410f82f605e40874d8f8b46363a85cc44713ed09ae0f8826a94b3097452c405b80b6173490e9266a14b111c2e5409580520252545c5010a0641c21dbc5a115160eda630c54f083907163b8878318c101ae0e2806a876f16841db4c2b81a2065c61547538ada12d423489df0dfa045219dc23d217211cc85242af858608ac19d8753055d4ec610482cb0645035604680d526b14ebe27684e90a9e48041fe5261860a118259ec6c70d92108420f84af16792c7e16b8b1e867f02cc166833f24c2050a9d6c6750c7d4eae21d8114a7532ff45ff877b09ba499408a53a7805a2b12862c4e7218932de2b38cb681a7034c72953758ada19fe1c8867e94fb0fbc4fb474584821d148a2467f86ea0ddc542867e81a700447ca406b8ad6069c1a283a317fe2b0c0698023088e29f4035804526e94e961fc8ac286e30c9419881f2829b05341b8915ca74711a42558114a74304dc9cfc13305b605429cec50b07ce11b4232802aa7372b641f88339150a0d749ccc4e502291e5e3258796a72f0a3c13a8325048d4e562b881a8a7274c941348644a723115c551843b0cfd4e3e1d28020a71b04cc6ef8134a7170cc419b8246a71312c4635538788121a4a8ead1d508d54e164ef89fea70714242355381862a05ca9aac53726a94d1629b9344a6ff035c0bb462f844a0a44068454980be0bf42a085490c5d18b631687ef16654df621b9350900310a4400454b82fa149405a854aa6cb18249b2528b80e22a9a0dcc579037249d265dc53f00ca177465d51bf9496019417e928aa29710ac8a544118856176452591bf08214dee29582d502894de605a852502814dde17c853d02cd4dd610c80a6a6e74c348fb8dfea6e30c4c362536f8b8e276c2e5536d8606118239ec2dd01a11be639e8a8120d50c8637c86e70e1a1ecc19080f8a6d70a7c06844318d9a175c2189214a06740cc1dc85cca6d305ec2958acd0fa5162611285890b0528be268834f23d516162c28a2ea6cf0ba464b439f873e48029b2c2890ca94d8e3098664a6c3117c908535f8cb604529aec6750d8a) (q (ReplayFast.packedGroup 6 0x226c17a853705d21aec06891e3028a225431782170446020c86e8899105a018c6e1414583fe1b3417a8c01240500fe002855d0c8e18fc992920d01ce030408d86790c46000c33381d3007e32e429b820f028a188c0c4866706024f5c0838825128a1cb465d816711f201740fb420f8cce188c0608cb90a6e074c00280e70006061c0a2c8a105ea1aec41186e711520624001801d00322254416807f085a083c0fb808f00c6226201fc623023619e42ae86470c7e4c9490680c10cce074c00280e709de22e433c8953020e0bcc163855d0c8e18fc992920d0182266c29c81630e4e471c0ae89770a5200fc0a241d383a6266c45c8953130a259c29c82f3020e0d842658163094e1e8439441d383a632e42a28941136a228a65cc8af129226d608381868a8b001400184cb0a8a228445482f506c24fbc35d45458996061c9eb8107104225143d08361094d046e2ae863f264a191c31180050ac2199c34186810606483406080e709de046c9d589b5184a05740e98cb90a8a25944cc88b71306132c1b093ef27ad32e643a888b03a64c1c44193d709964fba612c1232841074e2a081d28a8b26d42ae85610c7e001432393250d060c0c90680e709de046c9d586230cce14ac0ae8c2503a7151429b853b03a62572612c55d0c7e1584341864706060014992920d01ce13bc08d93ab02ba14ac16a817b136a1b3406086230cce2edc0c3830127ae207c41292410e5a1eb434f81670c06199408282b722b20cc402e85ad031215746348c2522fa164465d805f002e20fa5dbc8af1152337445149b58aba1584340863f000a191c99286830606483407384ef02364eac0608623133622e44da89850a7205e43678cb9056e0b6c5db4cdd89960d84214891299731b3c9d5898502462ede0ae81151126259c212852b09960d84489ccdd0ec5046e2ae86470c7e4c942b086830606483406086810c46199c3d7811b06620adc08281230682509c0c388f311260cd44da4341914e25dc0c3d2ff060232e208dc1870ac2157431f93250d061a0432383030f5e1734002920d01ce13bc31181890006199c08d8b1f03ea01641a090d321ba045499c84250882060ca008657090e28545db891325a6255a489d41d17822464492887d1226506446d541da2fa38b42eb88ec9c5b16cc2da89a697832f047164bb78ac217344c8897711e6224c49389b5017a16d45db54018312272a1a0c55d0c8e15843418303030e06240fa863f264a1a043d785cd000a483407384ef022a0d040e585fb21ba10f4998c441004543769988c13982617742ec89aa83a725ec45481d313090d061a1800501ce195c12541d3899612520c3c5610aba18fc99286830d02191c18187af0b9a001490680e709de0304001866703a60d040c3850d06860adc16d805921ba092c33250dd8ac21a0c2ae864706061a0428682b7066218fc0029325241a039c2778115068603043118189000632dc24181cb03ea0f74011807d2672204486e88991066018447f50dd891e017c03188a8902337dc67483df1bb5123e416884d19764c6a1eec0850882112c98d88a312ce32ec47d4187830e060c2ae863f0ac21a0c3238303264a483400280e709de0e0e1ce8114830f157431f85610d06191c1819325241a001407384ef07064eec0c343838aba18fc2b086830c8e0c0c992920d0d021ebc0e985cd000a039c27780030cca121c86e838305b60acc1ee859127aa144a1eec58b002e20421c1c4ef264a19942ae80d1284a04541d2859086834c942b0855d12ae229c471897525fe0b4ca11860306822cc4a0041d38aba18fc0028647264a15843418303241a039c27780c10d02188c33383dd0c060e0c0e9848f114e4bfca11448f8c0615843d785cd0006123c15b810502460164a0d941d283e509e44b88b7066a21d2247c37b05ae484431041d387ba0e0c65b86030ac2157431f93250d061a0432383030f5e1734002920d01ce13bc31181890006199c2868343022a0adc30b8477084a0cc416080590bf6072ca00941d2836507c44b88b7112a21d444d88b30082062c2bd81d287bb15741bd81830ac218fc99286830c8e0c0c002920d01ce13bc247855d0c7e001432393250ac21a0c181920d01ce13bc332837b03061a043d785cd0c46000c333846921ba164457b94250236016450a8017284e0f744b8843525a5509e7dd800d1a890f761a783dd13220bfc480542589de4c940e38664a1bb434c2fb8114a1a7000c2b0819718460f242894c9189a2132c4c343838aba18fc99285610d061a0432383030f5e48340608623196e0e0a3d7d15905b2048c94081d720c10e0e301855d06f60ddc0c185610d021a0c33391230f5e4bfca118c910996266447485b521a60e0c86e542392ee25d418083b3103e2094920872d0f5a058c442810528430b6c15b4c91a83e11dca0d47af86f6060c44b88b7115e22e445385b5099614dc64887aea83f10bc0bc92ff092a23cc4da85b50f5d50762ae837b06ee0df42658d2b11d1506e2938529112150064538977118e2454471817925fe0c0414282091c754b4e4b588a7280225da50cd2d30216041c45843dd885e0d3c4c388411156262c4c884cb02fe14e49eb8a1910460f7492f8a20a83301042e754178da61b444d2481192aa23844ad883b1146220c4ae89610a4a14e426485b31021) (ReplayFast.packedGroup 6 0x22bc00281890c3622d43028625030e084497d80ec842343340c4903d04f23cdc12c889c830f00140c480e710a209e49848f36807f00142378469115e132445c80270312000c333867911420bd401f88b50c4a4d5441091f10e1a134c44d818701ce214413c93090e2e0a34795847501ed061e2378ccc807f22e4002846f08d222bc01381890c2a226c01f862b113a09e407382a1030e41247c8823d1c9d061e24b846f17fa2ffc8819054807f185444d8005000619e4450846f08d222bc013803f01da22741158f0f21764c2424c88512162046e5fe82a0807f199c45c88af0a6e0014001867911420bd435d882324be209430a889b264a13243668027031209e413a80c1234e039c192832911324d1c27786a30656076c45482110bba22549ee8f96804f0014001855d0cce188c323863f264a046c30a803f004e22bc45c889b0a6e1b340c388ab0992092c33c88a105ea1aec41088250e1a0cac277858510a10cae9d58115114e1094220852118fe20b2125c4c9117214dc2b086670d1622c416e8303056e146c229920d020a14140608a010f55061e01f811b0aba18fc273861327564ce408a814583062c02013c03f0236157431f93250c8e188c2b180050cce009c185920d0182039c2778341065605149d58115050a092c4c8920b020a061a125c00501ce13bc992861304964d8a0a2c6230aba191c31f93250236009c002830b241a039c2778341065603042b086670d1611b416e82b7020a061c0a24341884a0452195c55d0c8e18fc99280270616483406081790236188c2b0866706561a2c16e82b723ca04140c3899b134626ac264851b0da64d32195c00508de11a42ae863f0c8e4c94013830b241a039c27780c125fe05e401f811b0c46199c33c93ab022a10fc1428513020a061c1a0899b12a626ac29084c905e61b4c4e34285831210540fb4027a5fe00fc2ae863f0236185499286470c4600140018667004e0c9416082e905ba483406080e709de4ce408a93ab06ee1094220807d08461544908841112a6249c449899105e6041c29280bd0f89009e97f811b0aba18fc99286470c4600140018667050a009c33c8303056e48340688105026603040ff8187121a235c17e862f0446058c4d5884d0e56017c21c86e7011a00dc5b94027850a157431f811b007e4bfc0bc8623000a000c2b086670d164ce41bb8027022a4eac212843f0882060c03e84230756154428783a907ba0cac2ba86570d5e16b42e5821d03b200dc21a93d7103e208c3c386e724be1254538890126a2210224ac9710f7223f221ac9ab12ce25dc4c886d30f110cae01f8115087e10949d5855d0c7e4ce499286470c460014333832b0182039c13780d1043a4b6c0a784111336254c4d588f312ee264444984c90da64d22208c1870822251c08388888823104424a8431899232444ae44118a4a148444243dda5fe05e446188d7119a22f446288cb11a2231c17984cb0a4210c2195c441264a062453b89ca804f157499c8377264a191c00281890ac2153c26384ef0cb6139c32c841b01ce009c23492010d5e0ee453b85ad0b96072c0ec88d7118a232c46380370d9a301a142c55d007e18fc99c81ad2662157431f81ad267204542778024828b2644309848a80a3171402881dc807f157431f811b0c2a4c943238623000a000c2b0866706f200fc34583cd05ba0c0c15b920d020a030407384ef022a0cac041814527be05e497f8187130a243435b82fd00ca058c944872d07ba235c14284110b8223cc9ee8be1276110461428985121a019417e90dd094e08e46ce43dd860603440ff936d0c5e23cc86e82cb17e215146ce41458006020c2b0855d0606483406080d1079a0de445888af117222a444d852d1132051435b82ff0bba22549b6862f0446225c459882d059605fc03191e7046a3672195c18900060cac03f81f6828b22a445c842503fe226417f85dd0d76208c373925f028a464c4164145844e0f7456388b2807f157431f811b0c2a191c31180050006199c33c803f05da0ca41858083028a228445788b91152226c44c85370d761774411925f042222541018c010c6108469928189039615d42c38a4b11650516992818925fe05140e585750b16161c86e821127ae2084411877524be104447f895912fe10d4528441183a6240c47d84cb08520e1a108d2ff133626144868967135601942084145a5fe05e430a814512a6261449388d7121a080c0328be524064a249ac8105020e499c449414582f21b349eb91e3028a074c1084545846a1d6a108c8f5117a26d41088209120e170446c41d380ca17746e14145928a245c46488ff0406480a01fc11b0cf2157431f8615264a191c31181890cce4834060803f028a05e497f81d30a8a1b3418093d7104a478c396816700ba07dc9fe93df05d203440ff89b51976251490188c8936b23e490188bc8a8b188c0018953130a249c44988d705e60b0c1748285094e17048f2890d01064f740328d92894f26140bc818913564c04944816700ba01940fb890c83a7051408d855d0c7e4c9432380030cce074c4c2889305d20344317821721ba2434041820f80ca370a0e9d2ff0aba191c992920d0182188c0c3830127ae0414412872d02ce0174907926727f905162ae863f0236185499286470c4600140018667114222bc45c88751152)))) (q (q (ReplayFast.packedGroup 6 0x6241a081f484bf07dc481403f915e009c2ae858306561b0490689350c8a097c01f4699813601f22bfd1771b690d060528189000607dc10b93b9004500fe777832b0b06009c360920d126a00fc4a488af045624741a081072076222a1a0c32b0b06009c360920d007e252449a822b123a00140018ebd207604c2195c18904f224d41a08997065615fc30bd19d04b63c022bfc341132e1f14195c18904f20caa12fc0c304bd0d060c48279126a160c01f8949115e009c00280030c2e15fc33a8993026e0d040868ca88aff19240c48279126a25244cc8699123a187411586070afd1a664cc88af031209e449a80c310d219244a4800500064fcc81d89870c3604c44458605020e32a47b346178b0600fc4a488af004e001400186990cea1d2c30b903b02624c4444546179332192430b891c8e97062413c8935129222bc00280030456247481d81311116041c2fb4699831209e449a8949115e00140018993026e0d0408685f79d76096c7624583915e00fc4a482f3064e0cdc1979325132e17dc4348583123a0a3c14b9309119a1a643a782c7058a222c47481d90d97012c00f46998312080c0fa89028b0717dc4349325132e1b4419b8327115e00fc4a482f303120b0c34c82790522188c46681f51206080c50785750af215f44ca858312b91a6611985f710d24c944cb803f1292009c2ae89352612191411583410cea266430bc61d0d9517de9928997007e252401381890aba0a4c14c89350c8a247411583410cea266430e86071e1a15fe80c826121990d064a488af000a06240018993026e04347b48ebf04c23d220c3d133130d00fe01f8027061219f44c986771332147c0c48667233a061c1a0899707ba24d453b827305222c7c13e8293119a247430e8869059e3e6426d929e87bb46742ae825104b20984322905286834c94906832ba612097e1268868830f467401f88af004e0c2433e8993030e19dc4cc855d0c06097c49a930904b209844348f5120a60acc322932509de09240688115074a071c2fb859084bf062413c8a770c6e2c7c4cb8607123900fe4578027061219f44c981870a6619dc4cc851f000a11b415280030cce3bdc7778ec91d7a04cc12f8603007d097e4cc81890aba3bfc12f893504f218dc5c7425f9dfe3b24777919d0aba094417c825b02c63c0477e87270c8a195c92086491df21a640d985e5136e1ed42bf4187820a042415b82db111502ce9f28e02807f08fc8ad891d0e962cc48c5932508b218144cb4027807e02cc4cd83010682207c97f8027000a0624333919d04b624d413c80c101ce0a4c125827512920c940c3891d0586097c08281072432222a0c3c1890526488c13a40b38682207c01f92ff004e00140c485610cce02cc13c80c1234e039c149824b04ea1a0c176832506520f741958617268e185435181db14022b1c0c388f911ea0b0c12f8105020e486443d41878182061c48888db058a097c0828107243221f20c3c0c1233a061c11c88df04be0414083921910f1061e11a86cd02f20b2c10081870eb607ac6514ac79f1a125c7c84a0181824bfc4a988f3124e0b2c12f8105020e48644494617800a039c1ee80c125fe26d430b824514a20b0c12f81052431097e0b1825f0561185e4da8005000604c430b81071126189444749b592a618944a746179eaa125c7ac432b8312009c059800504f2039c149827506520c94176856104961a0c8d38341007e05e4333916f08d248ac9a9832b0da218944a9890d0c2e18643518a5103b64864161828911e6224c100810721961d6a30bc027031202cc13c800514010cae013800508d202cc0c4827901ce0a4c2b0824b0d0648ac9a9811504ea0c9401f894f065626d4357432b800a45bc8ee9219111e041c08dcbd31ea502ce40f8341233a096c01f8027000a158407686310c5e4c9456384e70cc24d4c30b8683121e0cac5d4811b22de48ec58693ff10b621fc0598e009753125c24d8ef2958f0014234811b092e126c1958ef282373bdc24f93ff023641a23ddc7bb047a08fc74547bb8f76389a538cd191c0e08f468c4a51924e18944914a0181ce0a4c13a83250ac2092c34186af245604544dac00501ce48ac57889b3873a0fcc0c1481fa57e3e223e2cecb0f57004470146318c4a18a449f462f936618ac49d458583123c1c1309010865715741bb84eb06551516002850581fe039a253c1891afa369a24ad20107f50f762ae83dc886b266c4c884531345104612c919c87bb0ddc276832a8683009c9714187846a08e471d403f804e062433388af1172061c13c889d05f64d14410870d007e214498484cf25f900fe01388b9007e22ac0c38341115e062413c889d0c564fcc44d8f01115e062413c889d0c5609647c2823d26e50d06457818904f22274315905286571574108c9df0229061e01f88ab117222bc29b8027000a158433380c1234e03b4073889904a20a4c27482ff04961a0c345935309e622d431284cd26aa20848f887a10946414c22d87990e9a08b41448651047e3e6a01fc8b9115e009c00281890ac211bc2348187007e1a2c4588453042209e45d4824a842322bc002818901da227431590bb205a09647954187917222bc01380050ac21a0c45b8187264a092c076889d0c560844301860b1662226a108c46f04224694310424b831250120c3c8b708de) (q (ReplayFast.packedGroup 6 0x3b407382930e4e058c29c8319116a21d4453843f087a40ec45988a3113616bc2bb8c8a82c7186c00280ed01ce0a4c0608425000615840b181050a260f2421f8691063e280c00293bf0295280e442887d111a16bc5e0431f800a333407341638c360014001856102c640ec8eb81310b9a0164947887882c71c9c0b18179063e22d4455889b057e18145b747a1899a13244c643198a7214d445441638d9e1c9c2a687b10f6e150c8f8881702c622d415f889a82c7058c18c82f325321a72393c5230a4e25aa2c2c54f000a000c2ae85850a2604c45c7848a8b0b153c0018561148212222a2c0270cfa19d400280ed03120c3c073829304ea18dc06084a1033e00fc333845122de15441a185450b0a1c9c43a889102f214e444786d10a9e10940c484a30f3e1fd415f876310fa149c522888502ba111c96889ca8e4f000c2ae8b8f02962c0405083f52779161600184cd0996223c4b1844b08864ef40a54545818215744ef84250a8a161429c810705e6058c393872924821e8425184cd099626bc4b187ad0c060e74580458582f6109445a88b70da213342958a030a6a22a421d843f087a110421188a71166228c416805d0b5e15dc01d8abc8a8b05ec44f894f12a214e436884cd0a56280a250c027000a062431184a101da4bc407344a18c4615740cf89df007e009c002818904f21514228916f08da11a433e84a10afe127c5188b5d0b0a3d9444e8929020e21fa5aec25d113a24a443f81071ea928c690c832f2265128631184a1233a096c77746918ac210ec21f85c68943062413c8003113a24a4250892f0d22110447b883700fa1c4e02f8d7a894322741798189094235ec03287128943227429c800300ba4ee40b3892b0e52132c1b087a109411516311818904f215740cf89df007e1f7c2a28ba91ded1c4e03088f7106e0c4c10cc21903e515162ae819f13be00fc94b849f20d1067e01f8027000a06242ae854501da067c3898377022a13bc91584e90c8a48043ef8a01143a4a5c24f8fc5002a434250ec005245606243ef875509d248042778a311da6004450e4a319266125c2298f11126e11c433a861b1e3528062ae84ef0c8a0014915837709d248045008f0f1dba3cac78c8a1d199a11cc11e8918940313a49008a0121aa3f32500c4e92402001491584991fbe005486c47df9dc24b8c24d849f20451d5612d8261263d1c4e0cf861789da04520d8c1891dc24c84970419f804e15740d8819f06ee0e549c2419f8a8a06c43a8803f0afe001407687130fbe1c4c0d885450ea200fc2bf800501da185c3aa81b1033e15143a8803f0afe00140768f0f1e0e4c7c910855108351f7e3148f008e27151442d875512760a3401f84cf113a14e40cf892b0362009c3a885750afe00140768713125e1a4447b842105fa01740b38a310e511c4e146836108523b3c0088712833f1d54013854503621d442ba803f0afe001407686670e961f7c33a867d022a131c272839f033e216c49d8933127a24a414682c90a461fe63028a08833f186c0c48ee1158e28043fc819f08e2096c78c4ac79e1a096c79b47df807e15142bf81b10ea20014076874b0fbd28064c691fb0c524b7a3efc1891dc24b8498f825b0fbe24da3fccf2b04b63c223efc11509ca0e7c49984531da6005478947578312000c3ab47558a8a06c43a8803f0afe0014076875502291d5e0fa81f7043201fa3aac0050aba13ac273839f0cba0ddc2348a1d00f2382c48c93e527e11d462ae935f0c8906c60d89325022a1cbe27586f383123a6a0d8d19d0aba1514322803f0afe00140768f01036215742a28645007e15fc00280ed004e1cbc3a5874f263e096c44e885b1276230429c84cf051a350c00d87f90de51d3e2ae839727091d2e97481148e5f15140d8872f007e15fc00280ed03120094010822303960a5c3d5825b10b624ec495890f047a08fc3ef857723fe24e2397c55d0c8a00fc2bf800501da009c0c48edd1d963b5412d889d10b624ec4608539099e0a346a1864b0e123b6c94486f30446006c0e58377052e2d7430e8ed30cea11b2379c89d106e1cbc34888f6836315742a28645007e15fc00280ed035a007c01286f303623b747658ed504b624ec2bc8939044e1b6a0d8c00501da15fc2ae8645036606c47978f0b04b6227442d893b099e350c94a87ff0caa180c11f91a08de700142a280ed007e04540c4839725d23b822bfd3ff261221422a2c03f000a06242a2833704fa4c94148828f0526039c13c8623022a15fc97480248aff15742bf8699874e164a2bfc5ff0afe00941d084e50c3e1a645d388ab018a219a34cc61f1c1624644c6898b27e215e475445839132031442b457f912a214c0628ec910a622fc469857f259a139430f88cb27ca1824708457f9e1608f43794545804e0c3c002818904e6039c0f3c0ff022900fe01f81e70a8a04521a0c55d0b2611240fc41e7804e001401f80ed061e0cac48181e705620b0e2bf919c8563000c34c41e7804e001401f80ed061e0624073829304ea0cac4818637132e0304457855d0cce160c4a481e7020a041c4459267133240ec5c7834083cf467417e81e7123a0914170807905820b8c4458603056226643ab87ac83cf0bf4368817905120b0c15887550ea21cb43ad81e702bd160e4cb86772776266430e8341923a181c5d78f988657) (ReplayFast.packedGroup 6 0x16c411590aa83fb24b44b8894303fa245223dc8ed11d6238c47386d30a3a11ea27bc0050006485c33a81348943249448a88db066a21f2207c92f12fe251448b81fd8da606ee17782ae8373355c24b8d4c833f1b9c3c7925f011a103c1ec8a20827342c424c90ba807f220443e887f260e08ac8584027831200fc25081390372009c13c92e1049a15fa013c1b9264a04e42ae819f13be00fc01381890d8218dc0fe832b09ee06ec2c285cf842e07d22c2c441087a10ec21280030ac2199c158842313aa19d433e85c70b0a22cc45388b70b5e3bea2c2c5cf0d3e161438988f88b0b14e40bc8d7b00be23ec47e890b09960b242c2469f8e26241a2e7c53902f220f441d884b1072132c16488470b0b149c36985af159a1a7a0ddc757056206ec45488ff12fe1b4c10385850e2620fa2c2c92f11fe0bdc0bc808504464c6c06884cb002e0b04432934f05021f020ddc757056210942ae85850a86112c1118b6701a2005c2ba82c10b9e019447b88fb10ae132c1c381bb269d173e44e88991166214417b82070bb205f414091c48a87150c44c8063105916160c480030ac235fc6bc8d8306c2101c7318d8111f6110c1e4454380ca018441944f7827206e40cf824d26511276992818909390cae226932503120bcc39f92b283fb009c0dc86370d824c942ae819f13be00fc0c4857f06560ac427b801d002e07f424ec587256507f62a18899114620b445984cb03fa22a42ec836100c6378a0fec6d3040a05fc21280050312000c2b086670876108c45389d50cea19f445b88a10a4e16bc164869f102a205c373925f0f6e023c9a1849d03f9150e21280030ac205e429c80c911ee24e449588370da6132c02f937d0dea1b9c3c687b30a8624bc21d8423125a275429386751279150e2ec880089ef0ac421284f705e60c6406488f71272150c011892b0882132c2bd892f070e1f6c52545438312000c2b0844b087a110c41b892f0792017c2ec86f91b520c7e0d98d9c86332274982889885e711342248022837304e42ae819f004e0bcc18c831f027212842ae819f13be00fc013818904f215fc0dc829d003a005c2a180c9125620dc2c2843f27d624ba2c2c92b127615742c689390aee422a2a1c5430312157444e88b511460a0c2e7858d116615dc2c290308b9f10940c4843f256622a42ba84f986c2321a0dcc18904f20d0427b84f9113a22d414184cd25f222640ca8203037240c4459857d0892228a2c2c259218113e61a080c912761b2419486db127215e484543198272067c18c802689ef2304064889486330ac41898318863f04e42508f010272067c013855d05e71b0417943198312157436481f514ee1912179c645241a058e1488293265104e6250855d033e277c2a78425007e009c00281890ac2199c06080ed01ce0c3c14982750c6e04e423682f30d12058c8d286cf0c3a0c64458899f123e05e429c84cd057e1ffc3db85230916262218cc54f084a147c18c84f7099a132418f44f782f2147c29686cf0f624d348f8831f057e122c48c431f8916263218cc8b51136133416782bf0c0e2dba179c5610006275418786670cee0bcc2208423065601f2179c4f90006001409b856113aa10943ab808305e6113422485c100ae0c64458897d12be21144b788eb06c2018401e8ce28633000c0418319063e22d445388a3115220b4368851d02fe337218fc54309ee1b444a79221021a30ca179c3190006001409b856113aa109418f844b05e613344cf88b5129e24244c08973134a04341d685d91ee10bcea0b80030106001409b85851162252c4be899d108a24144b782f30bb201849a58def161214848c445858006020c27b88a7115222cc4168899075a15162ec80631bd90c7ea0b800301060c6400281370a86151418f84f7114e228c45488b3113214741d685d91962337227bc17909ee25144b4810d05e614744e344f782f213dc47c88fd021a1ea22a2c0030106267c45a890909ee260227cc56100062754212843b0886111422392d10eae13e42a1c4cd0996258a27cd4170006020c18c8005026e150c4cf88b509f226022a1c00301060c640028137063e150c45188a9116620b444c857706c2018c6f0454389f2251441f88ff12fe2564086805f0aee363227cc4f711f220cc086806115f513de0bc82fd00ca1c4457d84f909ee379a18fc8b112fa257c4ce831f1209058e2a784250ac21a244d089af234a14b436884cd0c3a058c21d8443088a1d5c43a4163916e05e44ba851d269a122c4c74139804e00140768189061e039c14982750c6e0304250819f084a00fc00185610cce19d433e85450b0a1e845188163027204c428983c9050a4b5c21f843d08821a440ee94170a8622dc4a88975269223c22a1c139142a150c29c88ab114e228c41688970076173a2a1c17b0a9a4da42a1917d1c5616d48e04a318f42153c212815d0876111422387570632505c43a8b8f02f22d74518898d148226025c7c8ab105a148c0bf8bb6946305e45ae8a31131629044bf4b5d92b623ec4ac883b0a460bf49a54a3182f215dc518890111fe29062918cdc946305e417e91bf12f220fc2918a0380be1c4243ac8b7135e25944c189a712160c7e2bb91be82c71e8400280ed01ce0a4c2128163116e263c44889af12ea05e429c852120761b443d8892523e2134a0b1c7a1000a))) (q (ReplayFast.packedGroup 6 0x277c3d489c7012e19dc32286150ac2000c33a89d5013a0e6c21180270daa041418a818903ee4c9417480d103fe001423686670452088c3d680eb081e0dac2d686af0cae124c41a919f11ea018c637436b8cce271c04b86770aba1ea43228615264a009c18a82e901a207fc2b080030cea27544ef809d08461b54082800508da06240fb932f0452088c20780eb0f5a0e6c2a7842506d615d43328f41092624748cf891908a643aa207c83f02fe103a249d201031207dc00286b70a5a08ac49a8837125623dc24989328a5b48040028839129223e44a089470927018c1b08dd48737108c4bf8939129a248411586b686d71b4c2f787d724be1e9c1cd836b12310e6e28d8431073605fc2a38cbf10850e6e207852f0f650dae4208947126605fc5264229a64a0c5417480d10452028c0a8409d8aba1ea43229325004e0c5404b82e901a20274933816902a209341b58387888600821b5c09d264a000c621805681d74c942a7861326c60ea4357926507360fcc2274097804e0c54075818d0daa0dac1c3809702950e1e001838700ae052a1c3c189000610ec0408385a3ea07d21b5c02706d606362b081190f4103ae2ae87a90c8a4c944e38623004e0c544ef854f0006199c07581ad070e1c8c0c692ad03ba00dc02a844b0882025c2c89403154e19940bd80c10c061ee44cc89a712ea260c4b286d3283614b20c6c0eb031a10f4220941085d70cd441e42d59c5a1cfa0c6c667004e271c2ae80eb0e46000c02c838713be15841e482d5089627e40c6882b10f2221c4488d2b007a0b4c69684090b0906362b08003079227e402c8335159a158400183c913f20cd402c82eb0b6a063468b42eb8ac2000c1e489f900b2199c1758830866b4a0c020883085ab199c01387a9138e157432280eb0e46000c02c8387035a4c944ef854f089e16442498a410cca0b5429586030d3a204c40a877524be1ee404d86d5020a45bc4cf9211251a0cd44b887d311c50cd619a930b07091f4e02085b1149e25523dcc9d3020a026c36a4723835a050a1c3c1ad0ac2171c0a1c443225103ae2ae87a90c8a4c944e38027062a15840a180eb0b8e1724221844708c2008a075c5610006050c33e89d50aba1ea43229325138e188c013831513be199c075843b0886111c51880810daa2a9c0828197018207fc1c380530e43087401143878aba277c21281dd14821c4c0bd84930d9e14ac1c388e911ca2384296c53519b90e1e6958039070e34b2249c1dd1442260a1c3c03926f61c8439186e7102e02343e984090b6225fa075c00508da15744ef84250006418402c80eb070e20f44b8896d12ea22144b789c50da616c4941852d1a5635342499368870f000c02c80eb0ac22754002846d0aba277c1c38845084601743dc88791122082c716803d05a64b72422c00300b203ac2b089d5089e1eb44648877119e0eb49418d2c8f5b4c9400281890006162c0e5801d042e03a43d840eb862a15744ef844b0882026c45d8aa7002e03aa1c3c847109620ac42288310b5e0104696833509fe35320a1c55d0f5219144e3802713be000c2b086670286112c21e844327aa171c02a89f9070e0bae2b085c703ba1eb443c88871a5638b401e82ea8f5b15842e381dd25061eb4566c8f1130634ac71682ea8f5b15842e381dd03121eb402e81f70daa041419a88e500c623624fcc5610b8e000c02a81dd107a25c44b48975110a27142d892831a560bae69684071aa5050e2b08689138e15744ef80270006199c0a1843b08821a4402a81dd05d601744fc883d12e225d444289c50b624a0c69849f9800601540ee8387159a21e44fc8891007a1612566c1dd0f734a0c3d688f11c5a34c23d6c1dd25060b542c288ed0b5e34c22c2c20b1c5a4b721c3c1dd108e212c41588310b5e4a82175c6d50a1e108a0a1c7a9138e188c01383150286111c04d8aa701d6030400b88d1119a231c46488c510ee1b4c29a941b02f633720a1c55d13be009c18a89c71462000c04086d5020a009c001855d13be0c543d489c71462020436a916f0c8a4c942a784250312199c011858501a2072c16085750cae01e424582eb0f5a050c2d681dd006e1ee438f87210eea1b9c5258843107e20ec2658386949702441098205120d1ee609f937b25611eb64158887111a21ec03185d90df1050e00180810286269c425898312164ac4a0541438d9e1f4c2958815102e490492f872302864abc3dc8995108e25fc52589608b0b008c992855d13be153c001856103fe071c10e8a450cca172402985850c0605fc2078a210d9e29044e9852b0f5a00e492088e911c2292e29a93ec948321e49838d2a946306242b081f503ee4ab410b80950b9222ea510c99911e21a7c4b249c78f52009c2ae89c7065619124e3c003089a10fc18a87db01024dfc43a49a18aba4e4a4cfc5610aba23844ab8883066a25924a8c22505e522ee46688bb11921a7c4624875889a20b622480208fb7062410d81f48f830c540c48003066e09a40fa87b181022a9a3d4cf05004d1e8608b86888f1b0a74010473f91da16bc47841b98372238447288d92616018c6dc41b98306158400183c90aba34ac0dc895706c225a20dcc03d1a5206e2389c843106220fc41d869f86c234aa0d8c0c703610d4e1a986548b0b15842e48843106e211c425883f107220ec418883506c2) (q (ReplayFast.packedGroup 6 0x1a0c340809b28190cb601380510a8e4c942a7855d065a15d43318647061a483406b884b0f4210f4379484b9096009c028854f0a8e4c9419685750cca15743318647061a483406b89df03124d8c35280d1133e05a463981f7084623aa4cfc051004e158c00280030ac205d48b9868b276a482a4aac7ad24cd23ae00190dd010205d499487ad043a014c1758d329097009c028854f0a8e4c9419685750aba198c323830d241a035c22186f28f43062400185610d061a04096940d22e6020419881f4870b158440987a122310cb601380510a8e4c942ae854f0ac20cb41c287a10b921a8c35386610cca191c186920d01ae407c06847a18ac217143418681060e04b48ac4385865a110c21d80510a8e4c942ae80030f420e1402987b3108a4ab42c890dd211121162b08461043a1a0c17380d08f670c9463c43858876014401380030f5a0e140409226870b009c02887ad03120c441c247a1865a110c01387b3004e15744ef8051065a10ec22187a103ba1c4c0018081108a00e452087ad029e0c940ba4845a1ba23cc47488ed11ca238446c853704264c2c031914a8f43008c2c28545a1ba34ca196c02700a2151c992854f0aba199c2a286470cc6198440987a103ba20541758d330aba277c0ee82eb065a34ac212881721ba10f4698882b13562654423896112e224e457f888d0d9a14dc0bf84cb268a14a4572482b8b6625dc2eb88fc902f0624001856103ee189402e83c91a5a101c41f897f12d216cc55e432d8aba191c47988e911da23743158d590e7e175431288e485d70bac19688e2902b15843d6814f0d4a0b6c34147a18006157402b805505ca1eb40ed8329043a08540ba8591087a02022a2c547264a009c186920d01ae15143d048138ac23d123d0c02700a2151c18687a1255a4c942a780030ac2113c04081750f5a01540ee85c70d461f5e1d286648f73221c41f803b12d11eb62b08119022e1a2a3d0c547264a009c186920d00a2158c0028189000615842e587a107921eb4040816903ea0cc48e786830d161abc309920a8f5b158400187a10792113c2e5805700a206240fb90dd074a43ec8848fe32582353a3d0c0270a8e4c94186920d01ae1512312c1890f59151e02880270aba18fc2a3862f0b9e000c2b08625212e1e8486e8311255a16140fc87b908860f2402b85cb073a1f5c7f28d5121fa4b0488547d78ac2172c001805721221794423897111da00f469447d3930215e44bf47b9804e01442ae863f0a8e18bc2e78625212e1e8486e87b38b0a008a3d0c55d0c7e18bc21d843d0f411eb603d81f68f53175c47d47a18b9e157431f8f9b03064b9a39fc8f311da175c46c462f83120c348d145cf8b9e18bc4cb4723a1923fc487a8eb30e4308f48cf462588821a7c86e8017089615742c686250c63025c84446258aba163431f86248a8f1574028863f004e151c225858d0c624ca2312c8d711a623349668625221d1a7e0c4831117d518c6002855d0b6a088c2c280e916ce026c58745478aba014431f8027000a4ca42da80e900420e942c2854702ee0c9c1948b668b9f18c44cd8627126916d61868f268b0b062418885ce812f025c4d2857b12c5025e2bc857d12c1014601383150f52271c0288637012e4e0436a83c313424ca40c4855d15ee151c225822324e1151e00180810a8b10f4010447b887a058e2208020812f014401383150312025c0b4816304e5028e43488610d3e215204bc097004e1ea40288315154e4dfc4d08c43012e009c0c682e9062a1ea455389a101a245bc02886370a9e11ec051921d07ee0fd43578245196911ee04b802707ab2dcc0c640978f52014431b89c70aba025c1d2858c8377001400183d4812f06ec04b80510f52009c18a836b0876110c3e0920d01ae00821eac6750cee04d21b5c39d030506ee04b87a900a218dc4e38027062a15744ef854f0312000c2b08667037610f422187c10792483406b932915ee072c0408331043a1b542e5810522de0cd49c586af094227e416a8bc0866b291465a432d85d60cd443c42ef9bd637641ea8ce68377025c02880270a9e0cb4010409da41a035c3794097938e1ea402886370aba112c2c680270a9e0cb499482910de5014601380050006025c33a867700a204d436a809b004e0c540028003012e19d433b8051026a1b54236855d0f52191430a9325138e199c04e81bb255a0b9c04080d1087a1c820ddc5610006275415780eb0876221c41f897f128a24bc4be891702f6082c369810b03750abe47688dd10f2237c41888db11d61b4c10982ef02f6042c15740eb8ac2172c0018053000a04d494782eb1a5a349c69784ff263102760138315000a000c04b86750cee014409a86d50ac22754236855d0f52191430a9325138e277c2a784250312101404081f5255a085c198809501d6008c1d284430cca3d04301809d1a560dac175c47b00720baa23dc82b007a22121b5cd2d080e34ca114c0131a8902764748879257a05ec23d40518ac2000c04b867513aa0014236855d0f52191430a8677264a271c013831513be062433382e901a207fc04e81f70daa108c082932f07361b4c114821f01d6103c35b805106d614b40bf81fd24fa0eb42a2890309922402296c837045620e2249c52f02fe02440fe86f5075a14745d6436b923a20d448a8919099205fc93e42298aba) (ReplayFast.packedGroup 6 0x234c46688cf118e288446446cb809a007a0b0c33f00a203cc4d08a31022a04ac1d0916f020a000c02c84e50f82131c2d6932504fa22442df8ba71522263c3e5816111110cfe02880f3134228c401393250546045409583a109ca04141978337031215842ae8151067e1f0436583fd0b9a06ec31f827902d206141758cef19e51b2e8b784e50f82346428786cb119a232c22988ce8d9713943e08a4111ce062c967433f9246216446d891910fa0b44094412b9462014408a84e501e60cbc19b81d925ca0cbc19b855d03b228c40288027264a2684151811509ca131c8b7827d0312199c19f82790c4618fc51f8ba7131a1b2c0c6898f1112181c09546cb8d9606ea527ceb1218e293611e8fee9483062471e89ed03660e9c7544a3f89ca279a19fca3100a24c944d0811509ca45bc19f889113cf2e9c48c489183f22e9c465898d131615e47548f92867f009c060832f066e076401b8a3100a2045427284c7020a03cc2d685c10b86063450a87cb067e261c48e89e711151f2e42c8867109e1a84438433fa64a09f407c870b2482471c19f887d26f2246219fc33f111e1f2c4484a3193420092510c5350da249ea504c6450d9126868b780f3264a0c9c013800505220a5c07489a10a8e1eb42e786a313be47f4246818302ee16fc3c6807100de0d024efc00501d2157432289c713be21bc42c886710b618243e0927693bf277c49d890f1266182405d8eb493bf06240638eeb0b764c749ed887c938f00140748997126a261c48e860925b249da4d0c2910aba4c9432283270d9121d60d8893b121e24cc30480bb1d16384424f8eb48ff30014074855d0c8a0624434886f10b2219c42d87df0c1218a487b910709322b1a2d8cf1d263a467a27bc93b126e24b4368927d125d0cce2ae837903121f7c3aa80c71e3a3b7478787210b7506e6368927c81e703cc197802703721abc0c69218837303cc1938027000a06e414883330f5a487a199d325052e187c002829101d20cbc0288027154e0454272826982b205420dcc0f3065e4c9419380270aba06e4147864524321b243d641b9a64a187c0128051273103ce197932500a2009c0dc84f7051e045443a826909ee0a3c0dc833700a2009c33389a11846045401284e5065e1abc263833703b64c9413e80f311b6248c43e88bf124a246449082d10af21fe2079d325065e1abc19b81db04fa2f0407887c1003e01c494580a70daa030401b81050b6203cc38591c7262e223c44688910c0e0cca2d8c86d10aa16c443849a1804e13dc1479325064e18740dd899f82e62684364426989ee0a3c0dc932500a209a430f88eb90960452134c027065e09a48b984f70ac21abc2a393811342323a3fcc5250ff114ae992827d1112263c4c6852b0c0e28223e0d2d91dc6219a134c4f7051e06e4197833703b64c9402880270aba199c082916f1726045426388eb0c7e09a43e08aa7037617f430e9417133e271c48e88db122e21f449089250a6a10ac2d89368938f2f0416a8093004a0e841ff84e51f69267e89081f90c3a12845e08ea905aa25cc4b88579118d23ae19386c900a2009c99284f7022a0a3c0dc832f10eb151c357884b0c3d13de0dc8051022a13dc425c4e5004913de00280e9064e009c0bb887500de487c425805103724c94151855d0c8a0cdc03c861b09ee173c2fe90dd11773fc40088eb290eb009c1938005109603a40bb83370312000c996484b837200140748327004e05dc2fdc071003d06e60138051000a06e42fd829101d20c9c04981768cc306249f886611eea4a5c7d24661a7e206245388661252e387a3d0c189123a243c3aa87de8cc3062470393f104824a5c7c145fb8aba4c941488645052e0cdc19380a70392006c03780710c021b241a0c55d06ee19142e790dd0e4506e60028297052203a42ae93250c8a0cbc19b81db00a2009c0018053068206e49928327147e100c1ff86c9137a278c30f434180060cbc19b81db00a60c9c028802706820ffc5c9817286831574001832f066e076c02993250c8a009c0dcc2eb0372077e2e792e28373199c9c0810509ee128430e809d99de2ecc9618d1080a302742268449004202744a881df088a11240c1844d087e01442ae89df0a9e009c0c48003068217ec3d085c10d5e015c19282e90e260bac0fa808126fe05d4323916f0cc2121c0dc85cf12ba25b44c3834f1a8d1e8604e844d087e014419680268bf7027421f844d00a2009c1968341013a25440ef844d088a014401380030b821a942fd8057102917ee222844d1d5e0bac00180570ac210fc1e485e30aba277c0c480d1061a0c443238081173a17ec17981ad0b0e173c84b8d251a963ca4675434183be0274224844d088a10fc028855d13be009c0c48003066e0cbc9928293053a076c31f85cf0682015c45d85470d5e20541758d1b1a4a06cc6a84547865e0c9c2b086830d0204b415b41df813a077c2a3829d05e5151e04e85f103124acc179432d8ac21a0c18387a083bf21d404ec0510aba277c2a78027000a15842a3832d0896111c220869f030643744258615013a164400b8223013602847f5916f0f5a0ea405185cb0d4e0762051c56100060f240c181df14822fec05193db1d5a3a549608cfc8147028c432409d80a2009c2a3832d08964c942ae854f0cc6191c186809c90970144013832d0ac2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3cc0c4855d0c7e1b041398644817b014408a84e909de333430f920101e6009c0c4833f017a1f7c50083dd143a04aa05ec61f132e24d44458987123a02f4112c60924ed040604a8051022a03cc01381890aba1eb40c680a3062a040427784ed09d209141bb861f0d5e09a411243dd8f42198413092971a32090c19d893284d305a420e823102a1040601387ad012a09a41ee874f02010f76028811504d213ac01387ad062a03cc2154385933e1f7a0bdc17f02f509a601380a3012a15741bb8269020105ee0be882882030144210409580a204540798027031204040b6816904e605ec27784eb012a1b243a886f281470ba40c6409580a204540bd84eb09ce48042778189004e04040b680f302d209cc5c9855d06f2000c3d68647024a185404a833105ce1a94353865f07f60164012858703ea4374051409580a2045427584e7240203cc2b080d1036202549fd83850d46172c2f9865e870b13ac27786af05a3197437941b18006087c10a808082f70624013810102da03cc0b48273172645bc0828051022a131c333817b05a21fe43d6838501a2025409286a31fba06c44cb888b133625ec47489a112d90e162b086a527d10b462ae8189004e04040b680f302d209cc32286c902f6009c080816d01e6000c1ee8385255a44fc0ee417b8aba0624013810102da03cc0b482730c8a0de48b787f90b9e05ec8eb82d107ba4ab486e90f5220a3cca1eec5610b8208840cb868285a3157432285cf126a24741ee931c82f70624013810102da03cc0b482730ff2173c3d68051022a131c3338a09132e24d4445899b12f623a4368828302f60bec29d82d10d76208441391f114de194c0ff820d0aea28c42fc899494131fe4013810102da03cc0018561141228c45638cc90b952b1e08080270ff21eb4079816d141228c404a938b031205a413985cf0aba2e4c02881150ac24ebc4ef84e5158e0ec45388680958f157408080f3004e05b451887ad00a204545c98095275e15843418a718b7e1862518c561032e0344510c6a70d05282601387f90f5a0624080816d01e605a41398b9322de041402881150cce06c457083fe836315741bc81890c8a1f7c2e784c7000601644e388f105d601bc0d888ef111e01044b941b1800601642ae837903121f7c47884c70da20a0c0d888e510f2236447188f30a7605ec17b85dd084e14a490a41b18aba0de46958a09260e13b40d8884e941305ec168804112d223f44bb853b05ee17741008e3a938f24ec497893f10fe237449689a18da214ec2138aaa933f1d54478cd0904b23502448c201253921d612c81388ff303cc080802702da10ae2ae818902d208961398a0883a3157432287f910ea271a080c051022a009c0808aa701fe009c0808aa7062a2e4c0828051022a131c07980050312199c07482750c4618dc0fb8225085601e430188910aea291412289dd0bfa0b049ad82e10b5a4fdc89189e327f600dc4c4864f0fee49048f6869b11e2242c10081d0931326bc4e9888e9123014452285fe8c5f07ac8ce442b844a01e4002802702022a9c074818901e60c5413a8637044a0144215861b03760ba4122442b83120c5413a8637022a15742728618844b062408080f3004e0c540028aa701d209d431b8b930aba014408a8003044a187c19e89e30c3a1a9427283fb03762dcc0688b3b0c3108960c4810101e6009c18a8005154e03a413a81f70c6e188c0608b930aba0de48b78051022a131c11284e50c5e10ac3a589791202262c35b85d9149e08fc1208e2e8e971d2c4c088650c1202ec72b474b8d6e29c43dd86cb149e11d4397c23f1c5d1b2e206840715ae3662215d417123a248c42c8919122e2484146817d0a6a10ac2a5887d0232247c28d934c8c5f162400f83a727cd0896002802702022a9c074818901e60c5413a86370aba089430cc58d0de503c645f80f1178108968b78005004e040455380e9031203cc18a82750c6e014408a84f1091a009411292b30bfa4e94053802082031574028811501e6040431f84ef0bf7196c39741b98f824f6c42c41018202009c3d68051022a03cc2b0833f0a8e05dc6ef82ed064a0ca418886830bf606e43178619048d18be028811509ca139c8b783410bfa0cf42df8183091906e608a8245037213ac30f89de837315741bc811509e21c8c0dc90dc8bf7131c27684e9140225744c3888b133625ec481817b0a4a10a429d85dd27c5151e00293b2867f06248d94101804e1eb48b78051022a03cc0c485610c46040409686832366045409586230aba0de4002818901d2173c0bb861509ce0c443d087c1067e437471f8e0f252e3a7a19fc11509d606e624e80248257188c277862f0b9d04063118005000604d49c6824b01d213bc2e740f381e60144080811481e70c9c01380050256487c1488025264a03cc0958027064e00141979173243e0a3c19e829102ea014408a8337031215843a584e5243206e42a3868b0742144c19f91e10b7e07d451f90dd0f82395219fc0030ac217ec1e441b98256009c193899e82c3248c42c892512324aec43e412b81e60144518812b27324fda095c079146245bc028811509ca0e844f380f3067e08c402889a11462009c992811502560e8427284c722de0414001866702c20464365805724fe2244433898d12d625e44c4817d037122462638c091482) (ReplayFast.packedGroup 6 0x9c26f8115088611240ad80f30ac21574320832d0362172c14483310d5e187c22f8cb5071612f20d8c02702b60cb40bd810101b20b9c0ec821d0ed105ee01385610006137c08a8443089201540d885c712aa000c01384df022a110c02b81b103aa11242b085c70b5a0154172803707ca08a408080d9084a056c0798667062a19dc33a80d1054605ec0ba8585010105ee18a80d902f6158400183c9031204140b48a550d9212ec997839b07c607f420783ad07c10f8e103821310650f860fe840f0a3a14bc21583e28363000c01384df022a110c02b805505ca00dc1f28229020203640bd844902b603cc33387b303b607fc0d88175020a1eb408c8117031a1b240fe840f162e12e425d8cb5265e0d3429783ad0a3a0f84215c5070f4e1e121f2c1010ac2000c013815b09be045422183c908920f9402a805705ca10ac3d981db036205d450387ac88574c9401385611026075c5da926f060e05ac25c8c4087cb4c9401384df022a110c22483e510261f5a1f2d325004e04042b0800302b6137c08a8443079211240c4855d03ba0f94198842b065a1abc40a82eb1a6643740fb816922e61a2c28984b9245a198c2ba84a5102e34aa252c8e511da1754479442b87ca0ca4503802687cb009c14483c3862a281a144c1dd004e137c08a84430892056c07c832d21ba34cc17587ad05d2053a114c0270ac208a49928615048a0c9416b8a070d050a1e26f81150ed20e940e542298452009c001815b050e4bcc0404287a44a05d2114c10102d205ac082802701b21584001815b09be045422183c9089210940c4866700f22914301881303e62cdc02b902b05d60a1c092861b131208a4364828d09b6188c25c84bb0ca22d044fc87f7069a0b54a0d83e4850f06ec2a241b98f8206e443e41018006009c080815b065205dc0408585066e04f43b4422990e2274c4274101804e137c08a84430892056c001856101f202040b88aa702ee377c3d690dd064a1a2c02a850d03b24f4c175838b045233f207cc189062207d2079c02701c60624186827305260256148876880a3000c2238053080100fe2ae841706e9009e0288115098e03cc01380050aba199c01f80c10202188c04a84510aa211b4234922b25d2120423f84e70dfa01e431f93ad083619f40e880f9132e248c91082338f760a1c85740f980f203e44cc891d12920afc16486070fee490434d869d0b5a149c1fd896c81f30a3403c82330512467c07c8aa509490a26303896513060d843dd82878b2a3e82119c7170fea1fdc3cf9241094a128c8cf85410a6a4cac34e898283a301e4434886f10b2218443888650c0e0d843dd90ae812b009c0e88315012a15740798051022a00fc0808005085619141e186d50c46131c2b1828710d221bc144823310c2008437980710aea219421484f8846721bc119805d09ca219c30f84d30c121ff452786e709e22bdc2c4885710da1764432807120d620a2278c4e510ce08cc30f885307422902143c233004e0c5404a855d0cce03cc0288115007e0404002842b0c8a0f0c36a805d0c46030426382870b0e13c430f85f3074e0e8400f80f901324a5436d8ba70ffe262c4c69275119517ce2c48287098e062400d83a701f2072c385870f252a0cc410e91c70dce1ffc90c87c10be6134c4c5906b108117ce4c6888f109223bc29286fe8b0f0a1c18a855d022a0404002842b0c8a0f0c36a86230182131c2728025004201d437981c701f201c40a585750b1a034494a85fd26b61ffc2d686530bf1158e01381d1062a02542ae80f300a2045401f8101000a10ac32283c30c46030426385630b0e13942f9892310b20a3407c92950ffe194c2ba86f28be7014408a84e5004e0c5404a855d0cce03cc01f8101000a10ac32283c30daa188c06084c7048a01e452282c105c20b8c3018025031215740e585750b1a00842fe80710b5a17e432785f30fee21c4920869a8bf3265c4c08963111e44744d745f38c9e0a345eb458784d224622b1c46f01e600140138051022a025401f810103a210ac13483150aba19141e184f10c3e0e8451f442b862a13bc31b921e83a3009c0798051022a00fc080855d0c8e18fc06b85fa8257196c3794101800a0cfc9d9403f804e014408a8095186a15849c0868302e60c94194830d0d160404002803f0aa207448f991e1025615743238955000601540ec834185d634da095d3810256173c275802083a315749c08173061a191c188832902e20454001856116960f249b3935721ba425c2e786150aba191c09585cf0f4213ac27392010f8204ee66a8e7a807f04042ae8027012a4e040b9830d0c8e158461a868b06220c943418051022a131c0798563000a000c289841b24164ba4240847f09ce091c35792190b9e0d04391803f0b8216fc02c81d107ba04ec7d78015214d04ee09d919c87bb24bc47b85dd127d04ee0c49373027623c20e8c1891d8a3da465489c6820315840138095270230d4345817100a204542b180050aba1bf492b920a817b05a42104095804e02f40b48051012a10840288f15022902f602881150aba31ac0808051022a03cc05e84ed09d613940e8826980f20914352861a83a30624079802704d205b4139916f0c3e074205ec027020209a404a8071017a0082134c09500a20014001841d0a1e4e3205ec10122de014408a84ef017a)) (q (ReplayFast.packedGroup 6 0x2bea0bac56100060f2404c807d004e05d433a86c90c760c641cd932f033e06ec124c5430c5e23fa0ddc56100060f240dd87d30f7233920ddc5d915f6042443d419f800601f407985431b8505d604c800300fa43740798543224903ae21281dd102615842e382e703b24e2c10e81ff01324dbc00184a500fa009c0c48667013e008c0ad90dd01d61da41d2824901e604fe2a18df3024b0c7c6d640f38312245c3e9910d1fc503ae86e8895105e232445e88d7118e234429f83b300ca067c411409f8132001400186770cea04da04cc0270ac203ac04c813f18160634223809f0147077425285c6813f158400180a301d6009c04c813f031a111c1e4855d08960dd42a78c0b013e199c2e58175020a143408c84bf01b203cc0dd83c3094103ce0758099004e027c051813f02ea06342a7855d08960dd428684bf02d6086460584bd01b204642b08003088e0f240c180f3024a43743208d330c2a0ea40dc8bfb1d2a4b0475641758ac2000c0c684470792302c0b88e6b02ea1b5408f80d9064a0c9c86e814b048a10aa09fc0eb0a0e028c04f809901e6009c001855d09ba138427184df24020dd41f2850d023213c40b584b3027e01643b4811d03721b2429541418e164a548e387ff028221f44479365111103d650a81b90f9603d438591c70f0e050444188850e762222295c1ad01d6026410c809f0a1a028c0c48125108a17040e490dd1c7e3acc7538e7b1d1239a474f837f16ed04fe2ae802701e6026405184e1013e0f9428684f1006e03ac027813e89e313045538640827f027c1f28119004e138c26e84df2402028c5c9854f07f64fdc03c81b90b5a143408284e1098e030427893e10f9603d438591c7027d13c6075809907ca05ac10c80270966137c26e920101462e4c2a783fb013e046427185610b923c1427843e5804e137c27184e10a9e028c04c809f281a000c2b0855d02e205d436a84ad064e0ca4341851307921bcc9ab858c814702640758027088204540518171055f12c421040a381d60264220809f0a1e107a04fc09f004e03ac04c80a30882063408a82af0ac21eb4026928b145212c4630409f804e03ac04c80a30882063404f83e5022a138c3b484e109ba0abc0028003271a04d425882dd032e107414b8a1f0c3e1aba1f2c02701d6028c2208115055e049418a83e5251513e64ad898b152224644c685770a55063608a84e309f1028e1578105013203ac0138005000615842ae8667079a028c0c681250d124e3418a80d90a5e04542258447089a0dd42e38f05140e418425c84a18b1a1da437982970c3a12849088bc10e960b544b5452f81320abc0518125062a009c0028003031a0f949c6413f854606e430d8ba7152204fc444448788e60eea051c2af090e06ec0518151004e121c0758099154e3c14259850781420452243c56101d61a2c2438115014203ac04c83070432113486e844b088e060c5de8d32890f03ac04c85610d160c1c10c802713b2153c24384f9814e088c3b4421983120862243c2af0f5a026401385610d160c1c4ec84dd09be153c0158ddf096613842638003079a041407981890cce13c402c84870ed2170408e90dd037239a4759825b1c7d13c601384dd09be153c9f083fb1c36437403c842b83723952157c0990ac205d436a83070d150a2612c8e0b123208ac4a34099804e0abc27184df02b2009c15784dd09c210ac30d8099062a4bbc26f854f0056138c03c828909e206e427bce21174e2ebc48c44f1854606e472344a585ce44f2243c85b02fa13da215c099004e0abc18a828903764e041f2c4b30d91026607580710aba009c15784df06ea153c01584e309c2137403780f3092206243208769012602642c690dd0de60cbc14b815103723a9c7598e691c7e38bc7448e7b04b61bea04cc0eb0132024c01382af09c601c42b084df0a9e00ac27084dd098e124400280030bfe17f42ba85ad27ee01e414481b907ca47bc8a09383079a1a0c0b084f3054a34647238ba710ce22244c7898d0c0e1f9c140918087cb009c15784e30ed203ac2b0854f013217fc0e485fd07ca1a0c34085cd060e1eba1f2c0eb00e2009c15784dd013201bc2ae854f0bfa4fdc27187690bfe072403c8093051206e427080f30c82062435380d102de0f941ee93731c8d0f96717800d19f90abe075809b022903ae01380eb055e03641f0d23d0045022e0458abd0dee25844c589710f0e1cea1eac835157a2482196c63509850a1e26e8286855f03ac01042a38c3601e2143c45f023e494c2434229887e11141e441b19c3e005471c417b804e158435193f72246172426e93d08203096412d8bd881d7009c00280030ac2137c08a84490886040406c817b03620a8c07581350452172c95c876884530404075816902d60414114802701b20a8c0bd83e50ac2000c0ad84df022a110c1e484490cce077417582871a6643740dd86c90c3a128425c84bb0e9633bc24586b712f10a1e08080eb02d24be2075c2a3036205ec01384df022a1124114810101b21584001815b08860f240798667050e45cc344868b0daa02044ed82af01d612e4782428783120cc41978286854705ec144c3d5029506c60bd83e50452009c08080d90ac2137c08a8443089206c433a85c70c3a0a2408c814a8513077417581fd037233c20fec45f23f906c60bd83e50452) (q (ReplayFast.packedGroup 6 0x51e2708114827715d4075809f0126028402781830096087c0e68027031215742e0811509ba138427182a30c3e06e42c981c925f217f42d681d702c2051c21084a9096212bc967827915ae04ec0ba862f26e634fc4804147804e03ac04f80a1022a138c26e84e100960a8c0b081b9098e024c0278037039a02640028189000615842ae83750792051c9b683090c820394700817523ee08d635b82c311fd05d649d93031266216c95d893c828f0a8c0dc861f142a4cac0c18175028e389472e823f1cf905d643088830ef2256a0a3d293028e1c6c38f928923e205d4455890112f2251c032853d020e4d620bac34f02e907e64648065112905d69b28972827f25842ec895881e700546ed409f804e05d404f4097812e4b3204fc09900060a2c09f809f03ca18bc03e8d92813f04fc01381f90b82027c2ae80f302b60b9c2c8821d03b616b408a843b084a06b4202857501d600dc2488189059e07dc63d8f8d032306648ce413f8516009c0fc85c1013e1574079815b0b1a0b9c2c8821d03b61a8c1b1932524de03ac0eb82ed0b5a000c08a843b00aa109430a8649035a49642ba868d006e073404c8189032204fc15a82cf24c207dc02e83d5264e08d411582390a5a1d744a642cf920e20cc47e83e31cf22a0452542b580060794317807d1b8906462b082b503221a2a15ac027080a026424881890cf20c5c0f281f718f60ad40cc9044856b062400a900e8517009c0fc85c1013e1574079815b0b1a0b9c2c8821d03b61a8c1b1932524de16b40758003022a10ec02a81d70c2a06b42028575006e02642488189051601741588c7b07aa07947cb9037056a066485642b5847e4252145c099031207dc18b8191856a2c3209fc23f0c1a0642079c09f0aea07e417385c101320624001807f03ee06ec07990dd1b5a374409f87b303b62c5c19b821d142e09d46fd825b106e1be449c413f81320624001807f03ee06ec0fc85c101e643746e88d9d013e15d407580370b5a1a8c6fc823f00f20f52079c09f03f21704013855d022a03cc227858d0b8a1ecc50340f3822a0e9404fc1f905ce170407580370132009c002818900061574333809f043a072c14881db064e4c943c6829d052e16b435185c506f6056c072807f15b229540dd80f30c8219dc33a8115084a0e4c1cd8507265e0f8c534813f0bb2124c44c810d11f104fe4548945021a103a079c491031203cc36490dc81e737cc6ce8dad1bf2360c3b58dfa813f07e417385c101d6009c1678319064e1ecc351866523ae0a2c04c80270312000c03f81f70046027c86e813f01e50c66013802309f60b3c27b81150ac2000c1e480eb255a07e42e082e70046007c04f90dd06f6026403e8037004e06243338425073a0e4c24785270fc62c0418c881303b60cdc09e80c107661bd45258833263620dc0ca85431b51149e00191ab2779141e41a931b0a5a1ada247c0230726109486e837b003e4f4c25e87e30182188c18c83b30dea292c24788328767478c94483b3127e26142a19376813f000c04f811508862a5a27bc28b004d10e62bd87a912cd0fde1d986b9116a189c44e42cf83f20b9c2e080eb006e20bc1fb8215059e076a1fbc8d10872084c04c88950cce22f402f808d0dea478c94483f70cee19d446188cf0a66043481343f7825e0ecc46b42cf83f21704468882f013222540758037004e062400185ad0d460b3c45e92ad03ee0c9c02e807f0cca2af40ad92cc859f2344417805f14d21764464828b82b6008a0fcc0eb000604540fc84451676112402a82e503b617c4145878d0db50a2e0fc80eb00060454222805505ca062459d81db0be2072c36d41f9822a03ac01383f70f6607e4278828b264a281c4228022851706249688023043a1e340e541f981d60fdc3d98115084a00dc04c80270006199c02a82e503b607fc19b821d042a0924503903b03f109262b08681184a1a0a0fcc507000601f40fc861d0492149c14584f712e624542bc852a8517505c45989a5108e24844d3817905fa0a2c04682cf13f913de30e84f7124a248c2d785791be113de2958579109213dc4d7452b9b9e366c11f8df48a4f23d4483890b106613dc47e42498c3a150c07982490c5e056c47a8907121623f448488fb012e149c2d792b481e707e4011815b01e5141e44a882f117a235446388d1117e017c27bc2cf0b5e4b721fbc56107ee171a278c4fb004d129621d84a188420c7e257811485bf00ac1fe40eb85be1284075815d063e008c0ee80eb0b8a170c01381890ac2157414e92b9043a1a0c0ec81cb064a281c2c6431f863e03aa250c0eb05be0f960ae8021063f111c08a42df83ba03ac2e180270aba138427184df0b1a08863798021065e44f2075c1dd004e158407585c104424a0495b9209064a0cbc16f8683255a0c7c226811507a2138c1ae93f703721b241e1c4ab075313dc723431f8ac21a0c3448099004e000c03e831f07921a4408a8421095e1b2218fc0990006001409880270a261b2425584b9022a04f441641bb8a8622a441f805f11fd03ae0ee85610b8e129401380eb022a05d627184df004103ae0ee88130ac2171c17381d92716087419b832926de12940759159029e05d20cfc89f1072017c47c41758a9e0264001807d004e1584011839302b60e741d283c90cca05d444a882f1192230c43b8061020e) (ReplayFast.packedGroup 6 0x2cc40cb8223044e075c1048dc51b2608fc4908917121e502445f420991b2226447f88f711ea22f4483817905f214f413f82cb26024a240b241d79b2a0b0c98788f4823f027c5c980030132020c013855d0376047c11a80eb06e9047e04c804f023e08ac0eb411f8132013c0dd809f0096047c44c88ff11f20be414181ff04d2087c13e827f166203c20ffc04b11b207fc104820d032e22f448381c923fd0a0e04c88ff03762e4c013855d081a102c075837520cd09a646c82cb03ad087e04c88990a7a05e401386671c76243465986770cfa18d4075890b120a242447d86cf0a3e10a426b8764823f0264027809f009618bc17b811f043e225c1008269260a2252134c04b0132225c0dd86670446065c13e9325053a0a5c45a885101e21b440be84db05961d6c64191e323e20fdc45c8cb30cee188c15f88b6843f18bc04c804f0376027c025806511ca087c4bf8269032e4c9414193251302001400d80170392256407288650aee030c796428383121574464858f032a1f4c81742698c5e06ec0c4822327162324078819503163e0210fc099000a06242ae844d044e17fc0cb93250392164c4648019032a039443280c31dcd047e141889e813f000c04c8083004e157404f811f043e06ec027844d044e302c07581150bfa17fc56c837509ba138411a8593039209a4078822b113e23e4141c0651289087e00180990106364c0bac0111ac1047e04f80030132020c025811f02ea0adc15a8dc3043e0a0c47f892f0456467448b8195052e232215bc0030132020c6da42b5813e047c0ba80030132020c0258dc3043e0a0c454892f0456361c48b8107048e0b844434283a82e0ad445989a511da24e448381790a7a0be414182c504020c8c8ce872d04b2059a15ac5d911ee08ac145c07911e9087e4a688f90bb225120bac0030132020c013932524de058686e8dc2823f027c04c80270aba06ec0758161023e4c94270926f0cca0c5c2c8822301a1047e0b0855d004e027c04c81bb01d60dd402780030106012c0c485610b1a047c11181cb002e0a5c07881750d5e172c9b38447014e0f4456c87c1046a08ac3dd89450d9639520bac099004e012c04f81bb01d6058408f82230aba16340c481cb052e03c4002801701ca0c9c1ba804f0006020c24885610cce1724344868309e61b240ba821f088e028414383c9029e0e6c11a8b9d0f822f042f287bb103a3a5210fc11500560f4426384ab2432467427c87c1051234fa0bac55d01d60dd40ba802b07a2486475487c1259d05d622380a1029e05d208fc55d0b1a013c04b811f03af01e407841618aba009c04f8099037603ac1ba804b0ac20c94198832f02c20b8c17085c90d06281c2c68b67012e05d4223818595a204520bac00300b2422431788d911fe10346954161865e1574013809f013206ec075804f009600142b080f102c213849378665022a1a0c86e868b0b220a1c174801701ca05d20b0c32f066215742c68b67012e047e08f81458c5e422208fc8f9261e08ac7d3409f80060264041804b004e15842ae809f023e058486e85cb061219dc50382b706620cbc16b82db00b205140c2858d16ce025c6df80f10c5e45f49878fe0828b000c02c8083028905860018083161a0164605814583760bac670411f813e047c00180990106009c00281890aba051408a84dd09c2138c26f920101ca0dd41fd823502c20f74320821f056e0c9c598921903ad087e0c482d705b6075e0dc937282c316b42ae802709be0dd426e920109c613840258561061232cc33b82b70956172419882d705b617fc0dc85751ce20584365874b12f105162ae84470886111486e8309140e0adc968802306620cbc5b3411f8132009c00280030ac2157456283c9079a19f409d93d121b9027e00180990106009c00285610aba027c08f8ac5079a19f409d8115088e06ec6e1413b89c2138c32080e50981047e04f813b0006026404180271b8606ec223811f022a0b7c26e84e3009a1384151842a823f000c041855d06ea08d46e181bb1f2e0b7435782b7064e0ca459880f1023e068c053411f847e005487040f191ea245c032889a813f04ec00180990106012c2b080f1023e1abc2e58b0d00b2302c04f411f80060264041813b0ac20f2407882b7064e2cc4184804b004e1a04289811f161a0014001855d00b205d469980e509720bac00b8bb5181616440eb40f1809602640138005000615842ae8331065e0b7416b82db0b9a016469982eb014e302c2a7814502ea039400b859101e219943184175827a10aa09dc04b013205d419882db09e204ea0bac0270132012c15b832909be48640ae813b8006020c02c8185013f06ec1758ce88097009c04f804b01d7137c2258114809f2274497806511ed012e075809f009e087c0138183014204ec0ba828b0de60094197829703b6012c19e8b3480970a2c09d86f3013e087c19781db01d6013c2b093130aba0a2c012813b0de60a44075809f0096013c0c180a102ea06240138491000a026407282970372073413e8115098e0ad430f9277059a190425784ab043e0cbc0ed8093222e19d433b8421143e08d41448f76859b4dcc7368e651c46380c3b58e36856b00dc981892d10b6243c29482cd250d0a2e075809f01424d0401341d7812e42220bac147004d04ee075809f0142009c2ae813b0b1a)))) (q (q (ReplayFast.packedGroup 6 0x11040c188fd1066015c2d9803d17750ece08a8899000615842ae84050792110c2238375106606ec25f80c1004241ac3f186f511ee4a249bb433d809600fc46c80390132157408a817b05620cf42258447089a110447e890711fe0dd42d983a986c60ea4878840b21d10ea6206840921fd0cf6158855d067a15cc22188ff070f06ec1ba83639b72370c2038dba867b20cc46c800300ae23f41b5833b807a06466948bba807f06b401c804b0132009c2488189000615842ae81f7042e07d419283272826072c3518115277200fc04d807f080a308c66793ab0b1a015c9a9861502a20bac0c88d2b257a33da191c01117990c6646d88550176239a169c17902fa2142029c05325aa1814491428783120c14975424980f20ea20fec46b098107b636786d1135d014e30592d48083236416588f48073010401c82930522014a02dc9170bba23d2029c769004d010601380390dd60104128804b092206242b0805306520cc453b827501b612cc25c811500b60a940f686af04921a04279848b0372393c8c08e4683db15842fa809f070e172a02dc1890072009c3758053065209d453b84b3022a036c198804b0ac21a0c357809f004213ec22485ca80a7014c2b0803901a20c0c34186af0d160c2c020802706c6012c04c86670fc607f490c8151020a143c28682870b96016c22691ff07a2024c20f877b046a07b43a587bb120225e445586cb059e01946b742cf848229320f6c0f103d90a1e0c4855d09f616fc02682258b1a272a0fec7e306c60014001855d026207f411284fb14e107f60fe828707a108963f1818903720d741128115059e0f0c13c42cf895a0ea2166c53f02cd08962b0800300b2027c11240538072009c04c80050312000c2b08325241a09d406d84b30972045416682dd05d21a2c0988513059e014a166c18900720c9413a8027241a12cc08a84b901b6158434086830566144c16682cf888e0e1a166c189007209d4013920d0966045406d80030ac2014e1e4815b02c5010601381890ac24e2c1479397163e091c31d82e30d0500e602580030072014c020805700b21104166841f18e6009c90c9267064a2cf412442cd804e00e4025800300a6010402b8441022a138c0ad8158856b090c19d428b91ce2404455893310ce26344c882cb04020be431386d1141d09a600280e51136243c48c88590186382a0ffc18900e607da020c027009600e402981ff00821a5c175815b0306158403c8225166a06e4271811504d210fc14289190b9633ec694891484d333bc5d982431a2108961758cf0808307fc013803902b6014c0258099000a09a408a84dd09c2138c0728079037233c40c18e4905164a34112834f00822382112c079122a24b4112897285174a4c44142698ac2110421f82b105d6172c699821f11b2241c47e85b317820a2a10fc62f19c107fe10f80530072012c01381890ac21574134843f0b960ad40e382cd03fe07d2166c027043e00e40ad855d0ac2012c02982690882008414e843f056a153c3988099000601f409e80270976108c639814a857f073c84742b7912e017c41842b5843e009c01c815b0aba1584025805304d21104010829d03123a840e5428391f624242bb890684fb2364419803d11f909a60ad811509c2138c01082230d2e09a45b3832f02a109a62c685fd16e6173210fc0270072056c106c0230ed211049a041ff864a1abca0941d7822a12bc20d4053804e00e40ad8099000a000c21d802b00a6075c0a583fd07724e820ebc053004e00e421d811509c6056c0b2c04d0041014e013803902b610ec08a800509c6047c26e8079037200ac001805307fa2b141d44053804e10ec08a84e102b6012c001805302ca0c9c04980270ae612941dc83f118050596111843b031215740e580930b1a15cc93985fd26ae40ca08fc4e30ed100e60258099004e00140c480030ac2157401c81f70eae01fc1928327060a0c4ca0982470d161abc075809f022a00ac1e8813b158a143490c811f012647ba08fc11509c606e400280e50aba138432080eb0312391c9b9889d125e243c49f892b126624ec49681790a7a1b343048a2e813f11348524039809602640018083013e041408f81d703fe236444c88ff11ee20cc0bc82f90a7a10b410581650e564a24373808d007221ec106821f11ea0b2c13f875b17ea2fa411f8be083ff047c04f8b930132012c33381ff054a000c04182691b2507fe00180831b2608241618105000a04c40ff81ed043e03942088d7a83db244448b889b03da236a10fc2e122d5075e08f809f1726041400180990106012c01380050aba199c0eb813709e603ac1ba82351b2615740758375161206240ff821f1b5245246d5421f81d6001412c8d7b01ca138c08a844703062d0a0ffc89d11ba24bc49481ed8a7a0b1440741d780060264041809f1726047c08282a50566075c13e932503fe07b48b58d93043e09a66e2800301060b0c5849162843f000c04c8083041b0014072889911ee215c0618d7a83ff000c04c8083023e364c0eb9325023e027c00180990106012c10488d9113223fc47b81ff12124c3c165853d0da20a744fd885684132ab416141ed8132012c47a89171136243c46d892302f20be429e82010da2409c39592890e861d6c169892503da19dc2ee892683af047c04f810500060264041804b0312) (q (ReplayFast.packedGroup 6 0x48ac256864f9fd6039a324d04d1b123d7210ace4f00223e420edc21503ea0c940ed463b855a08ba31bc415022917d66dd81eb1ffd0d5e1ab85f48c6340040f58dbc8c5b1134040460d805a27821abc47f071a0d5a305c1db15ea077214dc5fb0cc60cbc14d86bc8bf7187c2fd861a8c131acc3394605a08a318c7aa45fb85c61ab22fcc48308cd17de03880208b7b32bc2de832f05c632b21c5c4a9279617dc1c581828bef12a408a45f5a4aa04522e1c0ad0b8517ce1c59200830316a492a8181067603721e2d3cb078a4cdc0c145ed87d204522efc0312769177624193f686df2b9c206836e8b8700cc28589ba8b8333b40068dfc86470c8c5de8cf08487090c703415f99c2057c6c9415d82ba0dd22d9c3ed27ea0d749e2848a8b5f1e5c59f8aea86a715dc26b83528b2b08749b545899fc63f945138fe68b0f127c4f44579802233da2b1c503100d0f7e2b383de8a9700cc0568ac4897707ac25d454581b205ca182c3050e79150e00b80e48a830d244d445338c9646da297caa90a2204da295cc931f160004521851f1771149e0058d0e89f713ec713451fa32e4e648c745139c3e002c68644f189e20452287ccd51f1514361c684a906ed13ee0058d1489f332146ae44f78022393a278c38d18a5136e0d989c289ab004475144bf936e2afc3da8251035606a40f281ad15e61f4225ec0111d3112ee3788c64892b08a401144938b3a29e2247c7cf0bbd10e60088e7e88630f3c3c9442d80223a02207c0111c9110062c9906f0b190ff6851858c87f7461c6db43f788de4fdc5d343df8cae317c65b43d5983a41621e9cd0b1a4e0ab469c43c38baa1afa1dcc27101d90ede2b8867e876713542a5432182fa0c82131c28104c50b26164881a8493123412442098412364a11ac42304690cd619a85f6875302b4921426d8b4209b21c3c40b076d0d8e23a8744867b168c509433b8832320219ac0c11951014e2378052860302b49ce42cd86020b3218ec46f08610c6e186937e85fb02a493542ef85f64d12165c2dd27b10afe18d831c856f02a4073422983ba087462d41ffa76e060a0fcc1271381047e11e8d9c807f111c24a403983fe0082013c039004e00fc27084dd0c361a9430f811f02f70a5c122414385a62144430886713e221cc9fc8862825f0a04146893a823f009c08f803e8133445c122404b92d2229c030883c807f00fc013804b02b601469988114809704bc028803f0072012c04c811502f6050c00181f9013601fa0fcc56100060f240c4855d03ee236447f88fd120e16cc1c383a8825f00fc179811480a3014408a4097848a187a028c0030132079404b808300a200fc01c804b02f6050c001856107922cb41b5808c812f01440f2803f0072012c04c8027000a000c2ae815b022a05ec1588441087e10ec02b8591030636fc0468097158a08a420984bd0c6a370c21c812e80a3081c317803f0072012c04c8003022a05ec02884410876015c15b82bf1a6501468ce82070c5e07942ae81bb03f2112c22681b30b22422201fc03f03ca02640138491000a000c2b0811505620cd40288ac5160e13cc1658dc30ba6299c6de42cb807218bc103800d002a34cc9e4905e840f18bc7cb4051813200fc0f28115056200e4025817b004e000c028815b088210ec02b8183011a0adc3178d33057e3e5a046cd93011a087c0af88e305de0f641ef8dd682bf073c6e04051866a026401f81e5022a0ac401c804b02f6009c001805106f603ac22181bb00ae364c046821f0bb2239498d803d12d102366fb8ded258234ca028c335013200fc0f28115056200e4025817b004e12442ae8375067601441d485b306c607940dd8065088e229a028c027092202640258039007e04540bd83350676079402881bb0c5e111c4b485b3211d014601384910132012c01c803f022a05ec19a833b03ca0ac4028844712d216cc6e04051813200fc0f28115056222a417e855d06ea009c01c804b02f60cd4248833b0596081c2f18425089e20fc0288401006e023437a8a7525121f840af833d12b2081c2f181e50aba15d42c68a1b146617b432485d70c5a371a19ec959000a1e346df80210aee48f44c084b92471057e0c484bd097e286c060878d02be072c08291f4859715741ba82070da6178c0f28115056206240c1920118ae111c8e581bb143630043c683630042072c454883f20d61f8c52282fd0dce24bc48b827f05961d8219dc55d06ea2e740f282b1112e238447280650bb237b46fb8de30676111c418833d1bb6480462b846f15c637ba19ec37f0df10cee0c188e307a6376a19ac099007e079408a82b10072012c0bd80270006157419a833d0766162421f844d03060dd40dd80571b260cec47182ef1022087c9608dba86770d8c4b4833b107d0ece0f282b1000622cc47689710766056c220818300ae0cec42343b38aba25fc0328363070f0e4c1ba433d83ca0ac42ae8573088a110c223838712fd0cd601c804b02f6045401f8099004e00140c480030aba2b1411484452756110c22383e7116625fc1ba84bd097e188c50d80c119761e344d581cb0c6a0cd2114c1e50562000c2b083c902b6110421f818300ae22cc476884712e2017c01e821f102100fe01c804b0132009c00280030ac200fc19e8ac5022a05ec1d98229120d0ece08a800311b20ecc47f815b2756) (ReplayFast.packedGroup 6 0x1a2c01386792036060c6aa896d06a225721f2c81f004e3d641569086833f0014001819f10bd074e03183e50236074c21045f58aba191499293390255160e984857f10d10f96002803b1fd60abc08d8063004e02240c480030aba104c1bb89ef022a4ce461c8d130d8609e42e783e50b06217c9848f008b0706240fb82af00761b6c365862f0b050abe01d80050c9e018c0ad803b02c6018c157811488f746c40cd419f92920314450411b80c6107c01d847b00c500ee08d86d502e203642ae831b0c8e46b401d881f233a361c7b0825b0dd623da08dc03b00c6067c97c8d871e76046c21e843b030617b600a8f528237009c7b1919d0112000c2b081cd023646bc7af81eb0ced046e27484ed2402046a0cfc0270112018c2fa92f90076361c0cf84410bd917d6031803b004e17b421e843b03062f4c6aa4299802a364a01dc06300760a6433a86bd0bda009c044894b087a10ec4af818312de0d446aa45ed8aba045420e84e309da0dda14cc03b004e074c14c811509d213b490085d999aa355214cc03b03a607348ce8027011206244a581f711f20a64280933f21310a660c486312101074e01380030ac214544ea403b80c6207c0138089000a48ac08a843f087a10ec0c181d309e6145c1428299129a23e401d85d9040e364a2ecc23d0bb239542cf85d7100d0a6640f80270532329a01dc063050a10ec2208027011220e44a1891111f2486c44092d70076087c6994299804e0faa0e9c063000a48ac08a843b004e0224001856113aa11ac0e98a190bea17b431a86e524360a644ee8691110221e493c86488c6b244444d810d123d17d640f80270112329c7ce8f8f0a06252a2f6c81f004e022411e85d9055a252c2818e4c8bb3009c72d43ad847a396a04cc18906e202620b2c23d1c31018e0b28063103e009c1d685ed055a41f42ec8dc88bdb0eb40b280631b0e3d5c2ecc40b0d950fae00a8d5482cb05941d6c063103e009c97c88ff0d9618bc107c6cf1b9105962b08003079a059410781cc866b207c002855d0c8e03b436d8335082224d219ac499093e4212107c56100060f240318027031215741f5844507d2110c1ba860503ee083c0ee806311b21b2c206815e841f077403186cb081a17640af88ec80c705940138089000615844a2820f07920f3497c88f9066a07341f583e900c61a5a0e6c027000a1454915811480c707342ae8379000615841e483eb088e0fa422180630e250cd69a084e30bda0fac22381dd1072237c031c06302bd083e33a80050006009c0448335114225140b2855d12961b9c271820f057a045497c88f900ca1b0c3638635064e0ca42fa83ad12864b44223844316ce008a2fac1890bea37b2107c027011200140018335114206240fb820e8dcf009c044800508da1b0219ac027011219d44a581650d7e074e002817101b211b20b2c027011205940e986e725f20cd44a292cb0cea252c84c90770a063d7a19ac165066a1b2a373c027000a1b540738519857a039219ac81f004e467428c82ad20fa372499f83348a333d5c6c3862f066b102c47f420f804e02244a288f92596083a0e9c165004e022400280030a32074c42f83350cea252a19ac0050006009c04481711142251419a88f900ca37246c385031b750cd627980050006009c0448171114206241b886b91252030c373881f000a062476183351aea10245118ec08dcf286490c888083a714640b88165103e009c00281d309e61b6c37386b9233a0964497889d021a3d5c6c38f63081219bc302893f14464dc235cc1890d711b9e36d800509e611b40b8881f004e467412c86e7055a19bc6c3804f057a2434375c62f1ebd1b9e36d881f233a09642798171004e00140c4907d1b923d8c027810d04f222a451184090c091b6e40f80271d7a0ab478141d382e205940e98d7b0cea25f445892f900ca24120e9c165004e145c0e946cf855a361a365c81f004e3d7c15690988b07160c48146b994ee31a20e9c51902e2009c002818908da25f443588b1018624dc53b82bd18d2268c0e989048a3305940b880270a32022435c86c192961afe01386bd254e3d8a35eca8b004e3ef235cc0270a32207c35c82ad20fa421c7818dc909fe055445846b9a33a009c28c881f03123d647b18ebd1eae361c27e825912fa22c449b806514ee4aa20b2c027000615840b28b388cbf335481043e599aa37720b2c56100060f241f292e90a9e009c0028165090211a4270861f0c36291417186ad048a2b6414b80a7004505962ae92e906ea009c32f86730c0a207c002818900f20594234919f09ce08ac0f082790c7e0c3c13986af852200920f0d2ed125d059603c856100060f3432f817125d20f2422f84ab03c206e40b2814a83c3062413c8079103e4dcc44e890f175e0782339c55d25d20dd42b08003079a207c0138089000a06244a0885f128a1abc03c867312220d844a4845f0956251c13c80bb26e624a2357c54f103e009c04480050312120423493a3128e138413c861b1252499c9b986a7816a220234ec0030652089c902469b8ac2177c161469783ba237a346c8fd12020d3c47d468b887a4e62341c8ff12060d8447d467d862a1b1a33cc005000615848ea846c8cef2434482866f11f119d601385168ce701e401380890c0a08cc488466387f20eba330c0030ac2193232fc0050ca3))) (q (ReplayFast.packedGroup 6 0x17da067c03b011e045403180270aba030434e80f7080a033c30286dd072a2ff4271802100e200aa07bd19d103e096406080630076000c041938102e61b2c18683dc819f467440f8259018200ec047811500c6001400180cf092212641f2922b25d2074c04180f71261074e01d80c1012a009c0c4855d18aa09e42fb8582819f467440f8259019e054c015419f84b211ea015c063004e00ec0478003022a025403e819f09be00ac2ec419f804e15740cf8c550d85067e08a8063000a06242ae863f033e48ac07386db039b09e42c1419f8aba18fc0138227022a018c002818923fe2ff430283350a0a09e204ac49d00764c8c047c003087e18b2044c063004e00140c484e709c213bc32d86c317fa11a4073860504f20cd2031c03b004e022400280030aba018c4a48095011e25141bc819f0d86254c0e680c5010624a4076862b1dba3ccc78e85d5080e0d8400a894d1e4a250478c8449057646d20e6c0270112067c361895300c625240e689b50c564c9419f8928839b067c01386c3011e02244a2803b039a05bc84b8953259617543ed894c839b067c01386c30112023c4a280951e6605cc18892ca833f188c04780630076157408d86470c7e031407b80d7033e39ac57b801e833f009c044803b011e046c4a980631292251429a805d000623e404092cb05fe4724411878f10022504225813d89d6045208dc02700061b1c56e914e811f018c01d80270aba023c08d8c550c8e2b7436383150562045427785f48237009c04480631292023c49486c312a618ac97141098da208fc11c8cd6811f018c01d810900e20c3407b80d7011e3c9c00f408f804e022403189490006001408480f701ae217c267803b00f623e418686c712a60bfc29b80711072081404a805d0aba188c62a9339128210dc04786f50642478c3cf86bb0946114427a811a8213009c0448063007600142ae813d02ce3154992920d01ce13bc31b810882cf00140c48bab04f104f6013808900c625240028003114214e404a803b00ba06241768325064e0ca4187830b02ce23e415892890e5a209409e827901ce0734236894b01fe00ec31b86be827b254c36689490a7205e4013855d0c4631548e485d7129a273c24e8cb71186091c355820312224cac8fc4095804e02240318005012a042633a925d0d8103de0c482790aba4e04186863f264a09ca062c00301ee020a04ac0270006158404a80c5167103de1858756818b03040c480270112207c8ce8259125209e4031803b0aba18dc62a932509de4834186819e812b03040c480270112207c8ce8259125209e4031803b000a157423480950c6e139c62a4095800a11b401d80030ac20f245a58447022a073433940638076025408a809b004e0224062806311f200ec0018b4b00fe161406c8768818b025408a8425004e022403188f915ba254c366803b00ba0014001863702b6110421f843b0c4a145c4a08839129a250c450894b02fe084c28e853f018a217407b929114da135c37a894f25124c9416680c1027903de4a181890ac200dc01e936f03b6237a062c17f09b215343ec906a812b009c044806311f2138c26f8039004e0224001800509c6217c03188f915ba254c04a892905f6098c270855d0c821374260846b0ce6145a04ac0270112018c47c830b0129018e01d805d004e02240028189000615840f28063057a27944a98083056201f4450819502b6131c27184dd09c2217c4a3894f051a025419280c504f2030497a84ad059a106c28a872907961c3464b86a701ed0316031803b03ca000c4f28083032a02541938325004e022400284e310be13844a7828d09ba251c4508179057a254c17f86cd00fa0ac42b084ab03ae14541e5894b192e501c28d888111be091408480b5151a224204ac4e30312031404a8272818b138c2598f270ed1018e0f2803b004e0224062885d09c6018c0ca8545022a0c540e9419585620452031c0270112031442e892903ca00ec40f800304b2065403188c301b2005c03e40c5804e022449482f703ca00ec40f800501de0abc072816f0d8e254c1318115018a074c28b825b12964b8c25c86be84c7030440f80270112131c25884b3095a137427084df0a2a0d6c4a789411296189c131831f05023db4872850121b10c7e7b790f90a0243b2140c28106fe0402157c027011224a440f841100c5074e013808912a6079401d8189018a145c4a58f4b2596175c4a2843f1299031600185610bbe1054223808080c7207c01380631e063b242cf91631dfe074c062820f802a3bc20e9c0271e063af40448ef70a02046e28a894a818b001492d406398963b6201dc027011200140c4800300760abc0b8820f10be22840318929018607dc0e94063841e009c04482af0d7223e40c4827900c603140ad89410236000c2b084a50796060c4a1851508be0fec1a78946841f0abc36d80c50922046c031881f004e06248ce8259041e07dc36581eb14fe23dc302827908260c7a107c81f004e083a0e9c8f91af618bc77e40c5823600ec0318027011200147f581d30cf211a480d868b030603144a1819f12820abc1a88ef0818b046c031800503a611a434580270cf2406c0c1803b1fd6000c6aa8631018a229c1a888a4818b009c031811b0cf2406c0c18d55055e1b6c01d80c510c60d444304631800a046c03181d308d2) (q (ReplayFast.packedGroup 6 0xa4490685f702b2055a047c18900c609e431c8a7700760092031c20d0176018c0f2801f004e0014001855d0296023c24e81150c82138c36385f702b24f0c0abc3250dd9052e0a5855d02ae045427084e30c31055e0a5854f08822c0a0a7c0f70489042e0a480d08177042c08a84e30296018c0f280270bee055c05d86c3062d02ee192811509c61bcc2ba81590612091408a84dd09c61384263805d003e041401380050006187c0a886ab026606e40a784510a160b7c0a1812f01f602ec38480c325121efc49f415782160454271802502961bcc0e3857502b217dc26e84e1098e017400f8027000a000c36280d1058205cc16b82dd05b604cc0dc814f08a2142c16f8a1502ae050e43380530285055e00f8105025e02ec0ab80c310fd05ce085811509c617dc00f80052466053c073850b083502ee0028003116a226c45688b701761e6a0a7c027000a15842628adf0a21052e00f800500060c9c19793250112041c085811509c6046e2fb81590dd9041e013855d020d042e2a784170985041e363864081d74c3464485ba80e70224181920c80c701cc47d805d003e041407585f710ae226426c80c300c623da061c2f90186491c9a740eb89c6045422083e081cf12a463d4089804e0222039c07307c20082044c327065e0ae2031c18914ee09e431c803b0c46009c15e805d003e04142fb802500421e8c14881cb08820f444848857121a22642ba9315051a1efc56d8652807706242ae84e30526045404d843f044900ae0b18114803f009c40f803b00c6467401581e50112101403980e70db60964075801f09222a243028c7b0203138c010401f81d6467440f806301ce1b6c12c803b00560224039807b080a079401380050aba0ddc3028a8909320f9492e84690c6e13a400f87a30b0503ae8ce881f00c6039c36d8259005600ec044807b080a0794013818906f6056c594860518f64ce42768d130399039e015803b011201ec20281e5233a018c013800501d60dec0ad80ed01ce09442768b2918f61812075c03b00560224039840503ca4674031802725ea1814075849128220662075c03b0056022403d802715ba00142ae80ed01ce469c31f84ef022a2bdc99840cf8022396a04ac0111c31022601580630076009c001855d0236025410d87db01f20c94185807f089a47fc08a8089019e164c1ca80eb25d20cd430240cfa33a018c01d881f000a005c07280930db6053c12c858310fe216c49d889d09ba0b1c0838129126502560158063007600140c480030aba033c062875700fe0c9c19480950396005c072809b00361b6c08a858d09c2160a04ac03b0236018c04a86ca819f00ec08d80630d9600ac2c28095819e46742ae8173036602542c7859109d60e9408a40cf91a2235c2ea88c8812b018c40f80271eb60ab4846402b80c600ec01580950d96046c86e409580c600ec01380050ac2042c04a8515120a1afc0678adf0c09033e01d810b012a009c28a89050d7e18dc263817300c60f94202802b233a207c06789031512066427184e104a606cc42b81011211033e013855d0922114c24b890109ca139c2c6828318aa422a04ac06302160f9406780270aba1b2c2eb85d30296145404a843d2672045462a84e50d8610d204ac173004e018c04a83ea82e7018c40f802700b5025603180270aba0ddc30283e5080a48042378b4d0db6060c21d9201004e001408a89e309d201e404a80e70cfa249a0a5c4050922018c1f2803b004e00142b091bb0aae44bc8c5845d0d7e2b7c1b486048217101406780630076009c002810b0c0a052c33a925d08d6124426e8369032a44bc96486cb02e6174c8dd417386d21dc406785d11219052e03180270216181420280cf005600ec2ae86370cf24ba480d81831aaa052c34688fb08be1204273837f00f2163462a85891d5223d20a5c06300761b2c20a8637233a207c01380050312175c0a58469274612b436186db04f2096449f414b807619e431b80270aba117c24084e700f2025462a86c3124d033e01580630076009c0e980cf029618dc33c92e9203625844b881831aaa0d3c4c5848100f20254490414b80c6009c0e980cf02161814202802b120e00ec002867524ba11ac24884dd06d2065489792c90d9626ac2ed91ba821700ec01380050ac22b7c63d84a924b9033e01580630076009c00285610216181456f8675019d042e8ce802b120e018c1f281d30d9607a40b98c0105e200ec40f8027000615842ae8515133a1afc31b83cb021626ac363867d0d860c94187807d1166325c8628939021a2234900898b04a630b41638525253a11cc6aa410b80c6009c3378f471ec6042c00a888d1aaa463c0a541d38056018c01d897f0d96046c60941738056018c1f2881f004e15740ad8995092e05cc156816f213905ce0ad80270aba3d840b7d33918a9033e35f899c812b018c40f8027175e016e6538f3a8057018c015855d00b6000c01d8081044e020c06786db011e045404a811b23fe18fc34c80050b6a005c074405b800600ec0158081044e018c06786db010605bc0478115012a207c013855d09be137425989e515521b2c8ff83dd0b2608ac02d829701a203de17182a280b7016c493402b805600ec03180cf0db6023c04a80f7022a03fc013855d18aa00ec038800501d216d400f40f78076023c08a84e309be) (ReplayFast.packedGroup 6 0x72a00ec00f02b61ac400e93390b9d0076007815b003a233401c855d0d62191c21e80510c2e01f2028c993003e009c0028003026a4a948d4891d05b20b744748999031619a47fb401d8072003c0ad855d0d62191c028808f0b9e007403e408fa64a32f203ec9930aba1ac43238935004e062403e89490cde433c82082591e7101f62ae86b10c8e007c08b802a80a310f400f8027000a062400181352352022419881cb074e045201cc00f02b615743588647126a10f40c49339022a173c27684e510d2261c01c888b016a39b49868e42807315743588647003e0464015c5831e01003e00f8105031200ac01c808f00a2005c0ab800f00fa4ae40b9818301922574421899b12da23a4219803d030a04b409188af11164bfc29482bf00ba017c12f4185853a005c421896d007a1b34219817f000615841e589931a5214c43c4818681934ae42ae8647002e0ddc0028189030a24fc4bb8967109a23cc21784cb007a032423683848193007c082812d024622e4449853901922f1c5554185a5721574323829d002e0ddc00f8189032a18ac0c2812305d623c46924185800a11b40c241958a6e1b340c1801f020a000c2b0892b106e24b446e84cb085e05fc01e8aab10fe06540918789079634a20b9c05100720a740b9418583121f7c31588751e0101f601c8051053a01f40b9c10302ae00e40288017011e00ac0138005098e13bc91584e90b9e46346668a0112ba210c4cd8997130e24744c9843702fe1b34269851b0a62298203ec00f0072014414e80170aba00ac1bb801f0006158485f921d022e048c930807d07963184081400f82ae00e4028829d002e023c015801f004e06240018173001e2bd490e8245043a08a40819133049a187c0e585ad098e173c3558575140226644cb891d0e4e322a0b9c1570072014400b808f0056009c002843b022a131c277922b09d2173c8c69201199a28044c9861f12ba210c4cd8949130e302421b8802801f023c015855d02ae191c01c8051002e0ddc002818302e60614237846903320734007883b106e0d3c3159062839b06243ef893f12ce1d541a790a704b23c62007c31d031215743238377000a11bc23487df039a24ac315800f03a7096478041cd8a6e1b3438e877508661574323834f039a173c83141cd854215d41c441998312023c015855d02ae191c1bb800508de11a43ef831d0072014400b80270ac2255c496883d128625dc21b862b02fe200c500896f022a144414288fd1e02096434d41858072014414e808f030a44cc4c8418582ae00e4028829d030a06568998932830b05cc01581570072014414e862b1402040a007c62b214e003c6a04173811e00ac2ae81570c8e00e4028829d002e24d44cd8949030e210c4ae843712da060c00f810500060c74290834f02e623a410e822923b2076490482e70b5a247444586a1133105ce366817f004e062401e820b058a351c6908d490d6a09520abc039011e15740158189028709e4126863e80a300ac01c808f00a2050600281890aba13bc91584e90b2618fc90082790b9e2804466899712ba261c666857d0c3e24747f282b51d55023e01c802b02360c3c04784ef004e157405d408f80a200e40158027011e27fc27786c7004e157418780bb8c8a1b0a047c039053a153c08140398072023c184811a811f00e4039802b0aba191c0c480bb004a008411181cb0882023c1bb81150282377c20e8a930b06052c33085cf25ed050601c80730056157432381890176009401082230396023c0ac85f70b06052c085c5cf1dba00346844039831202ec01280210446072c220808f0056007c0138005000615842ae81150282050c13c803901a2042c2fb81370262463462182e9029617341fe414b8312050c13c858309ce197490080790295042e111818902ee2a4c0f9810a8287157455840398282008422081890aba00ac1bb801f04f200e40a1414b84d2382c98e8987126618ac4c84143862e05b421041418042110408a802b004e046c18785f50d85046e01386c6817700ac01280fb0aba0ddc05d842081f711043c640bb81120cbc00f80050006046a047c005005611b400f850b0aba0ddc5ef802080c715743238aa70b0500ae0158185266200ae91e802a807715842e582d5238500ae015808f09ba1384263854f00c600ec931801f020a009c00280030aba02ec3798021007215d42c6818d006e1b0c0a1817705da0c94122861f0d56055c9c681b90296016450a8eaf028216b407d87ca82af07b430f801f000a04644df846b04920c645d38901132226344338933152208043138a0e8287009c04784e101761bcc361803b0a9e00840c68037038e15d401c84dd00c6498c002810b02ae0c94122861f0d56050c23b89bf08d609a41458053172d050e26e84e1098e007c0828027000a000c09981b9029628540a1814101f704bc07d4157803e009c002800301a2118416d813300b2052e39284a92319042e00f8005000604c418b810a8177018c01d832702ee0cbc01384dd09c20a5c30f86ab0006001400f80890262054488b83370a9e498c2b08021039226fc02685cd0c021084254863d04d22f048be82d525360b0c115892c811f153c01d84af0841018e01d81890aba09e453b86390522072c2c6843f094100ee00f80050312000c031827914ee18e4039803b011e))))) (q (q (q (ReplayFast.packedGroup 6 0x3b42e7808f005504ae0138fa8823f007c0138005000604cc09b82e90571025e04b81148213129c12e8d7a80ab003c0018083121e0f74027805481eb2434484862711ed036e11e890e812f03d406d8027064a1aac3568329064e00f4007801f000a000c2ae80970dfa139426e86e509020adc0848ad90a2204dc18283030612020c11a90c50b06173c76e8f1d0e42384a084c0db01ea007c04b84dd056e0c941948327007a003c00280030aba0544098830506060c2404190c50b06173c05381bb1b09025e01383250d560c9c01e809681eb0c3401e831501ea03ee2e7855d0c824b8a07ac027064a1aac193803d07a2025a06dc027064a1aac01e808f022902f60dd8160811f13a4a0a407b801e03c47cb823d1ca9017e00f8027000a000c184852e80ab047c6b7403d807a4c9408a84eb09de0b4201ec615264a003c00f8027000a062400185610d561aa4192833105d20b7409a811509d6138427784e708d248040dc8511079216fc72386f30cb61b140fa90dd13ce1cbc758400f80be015401e807b264a003c00f8005022a138415b80e9011704ac19f405f80aa00f40b14055a67201ea01ec07b09de003c00f8027000a000c2b080fb01b2045421f843b088200f402a813100be1a442e582dd011d017e001800f01f6036400f8005007a04cc098807b09de045421d844120c20b2c1758003022a10ec2208055087e498c07a403d80f613bc07d8115088210ec21f800f01b2007c00280030ac2042409b805f02920b9417482e100764d842e586211a622f0401e405f80f613bc08a84410876000c02f8151092a015a02fc07b264a09140a8856100f613bc07d8115087e10ec2e580bd0b5a003c06c81090882109406d9263264a062401b81d50046072c2ba805f1076210441e88350a5a0d3c821405f804e05fc02f8add0116084c2f7810195020242045c98b1356258445989710d9a14fc3c4405f81160404459805f120d042603d84ef01f60454220843b087e109400780d924c64c94060801f004e000c2b082db0246091415c8b0724d20bb418482b108462ae425b8bb506b215d45a081510c4200dc35685ad0202262c4d58961133a22cc483884709a2146c366853102f2280a07dc07b09de0454007807b09de4c9400f8027000a0624001843f087611040c1802301f604245158229243a40ac0a8803b064a0cc414f8d31007a2f0431087cd091209d4236811901d900f641a88db007a2452084c0fb0882008c21d8183087e1094007807b09de030400f8105004e00142b085ad0d22172c05e82e916e6185423486ab0b2a00dc96d86e305da05ac2ba91a701da0c3c6008101132a26ac4b088b3120e211c26586cd0a6e017c2a4871082030f8c2f787e114ea1e2c048883b10821cec41e40fb8882008c21d843f0006158402a80fb0d22172c173920681f7003c001843b088201540118183087e01ec00f8027000a06240ee82eb01ea1ab4192833105ba0a7c098813502d24d741b88d331a62087c39f882b120d03d60ee803b1775032601d8d30817b10ec21f807b004e1584348861323bd01ee08480fb0202089c06484c70a9e01ec00780c1003e041401380050aba00949c480bd065e0a4414b81c901ca03a4300816909ba06342d68c610c3e00dc1f88a1f0d56046407a40bd8192003c2ae93890a9e007c05e814e80a7014c0388918829f003c03d8025035a03242ae9389080a007c00282b701ca124493184dd096612b41288f27064a091430f919d13ce11ec1194101819201ec08080c90a9e01ec007801f0aba0ddc08482fd0841042606480ff001d03ee03d80fb0192003c07f802481f7157403d858d0192153c007801f000a03fc9c486f3052202f407240c980f60454220802100460a74007855d00f6007c0648115087e163422080210876036406b864502d6009c36385cf00464b6c0c48109039608741a040c980f6032408a844101f6008a064c07b003e0014001855d019204c408a843f08821634011810980f6003c0c481cb0de60cc496d8150819301ec01381890aba045421f84410b1a008c0e580b586520cc415c408fa56e0ca415c407b887a04540078005049e139403d828f029d01ee0ad8005001e093c00f84ed05fa0adc0b5808f004e157403d808918aa092a047c0270312157456e91170c7e09d203dc4e50c3e003c00f815b09da0adc0b58005049e009c2ae86c70c7e0cfc19786ab00a30074028807180a64b54303898c80a3187c01cce5720a208f47cc401d923a244448c88f514a2249c492805305e2148c164400f804e06242ae800f02b600740b78278803b003c0ad855d003a4ce4322401d801e056c013801d007213ac36185ce80734cdc007401d801e10f408a800f25d20e9c1cb92e1003a06243ef803923d206cc8454039801e10f408a800f02b60144460808f016a173c970893f003a24ec266818909da4ba401c885b0afe05f4097817700ba01c403d883711ee081417f83a7072e1f7c8f481390212243c11682970e8e4acc88f893922f22b0205ac43d004e27fc01c86c480a30074007843d02b6009c0288aa9022a02d497092e9072e02ee0c488750fbd02d62e7862b011e235a028c01d001e10f40ad802726720454276857f25c2173c31486c511a600e60c48327065200e200ec00f02b6009c2ae801d13364ce405d4039874e) (q (ReplayFast.packedGroup 6 0x196477f4055803a051c007855d06f206240fb8329064a000c002801f02620074992802b001e158402a81bb137e029c02682450792173411a85fd21ba01ea02ac3291b86003c00e90dd093a4ccc2ff404f803a00f4027801d00a20154727860300f200ac4928051123211c4030868f001e000c5d38e5306ba0aec1e7833d1c99018699280271d0248042758bff0cc901560278e21047e391a027c603003a01e401e804f10ce02dc48c404f803a180c01e805100f211e423a8243003a013c028c005028e11a2027c01d022a003c2ae84eb09c20dd4900919f21a100f62738114803b00ac0c4804f003a0c3401e827305220a3c08a80511096014a028c61d1cae00447cc403d804e013c00e830d0aba038c60a801f009e045400e80e302d200ac0138aa90b6a0cfc97c8089051e212c028401d809e00ac007801f000a000c2b0801d02d203a408a84dd096612c430d807925f2014c01e8119079a08d404b909a807b186c03c8060803b013c015801f0aba007408c8115007a187402a90c500c3014c0dc8e5680ab00f4027801d022a007c08c83b10056009c554805507a206e403040558c3a003c2ae83790b9e277c27281d100e20174063899713322474303909a807b013c00e8115098e007c08c83b10056009c2ae80790546180c4f1848107a21bf48628aa90b9e00f497b919d004e02ec12c89491332266c33590ce807b216c49d893d127e24a443f812f24990076015801f004e0014001801d00f2186c08a84e5007a4a9409a403d823e40ea00ec04f003a0c44015800f003e009c002855d022a041c554803d01d60de423685cf022e01f402a92e109ca02ec09c91e901b6018200ec02b0c3a013c2ae801d022a02cc075c4c70c3a003c01380050aba2aa401e837908da173c4ef91fd03a2015409789971332266c445891d1326181c652401d809e00ac30e855d022a0074059c645218a12ac029835b0071007600f8117001e009c002855d155200f41bc846d0b9e01f402a92e109ca04e48f4801d047a018202ac00f0aba0de430e81d106660172027c02b003e009c00280030aba013c099813724d2022416d903b0572187418483030c820394971800f0006020c0c480f505860154084825b01e2081c3179036807301e401c89e6809f00ac02783d10c360d6c03c8053172d025e8ce807904b600e448740618aba190430d8079004e4674075893b127a24a449f890f0c0e19ac75b404f803e157415b804f00c2160c322810b0aba191400f8027000a000c34a81310d8e0c940a84061803e00140c480030aba025a027c02b009e007c15b855d000a0624001806100e609e453b81310c7e052418793990d5e0342030c02b009e007c15b800f0aba0de400280030b061914030813101121a542e781151e3a384c7878edd09ca08f48d2919e80c3157432285830056013c00f82b7001e0de4013814900c24e643638327048a1874779800f031207848cf93f101664f949b94071801e15741bc85b080c315743228583003e0adc2e78f00809f007c15b8027000a157430d846900f2013c03885830c8a018407b85cf0a223cac98e8f37232e2c4448c40f7803e048c03c800f004e001400185610a5e4dc41e491970106013413481bb15ae4fc2038c61b00f20014234800f003e009c0c480030ac21574039827914ee04c431f8149061e144406883c9232e013403f91170376279c0388ad71b3d013e00f82b7000a0624001855d009e025e0398279026218fc0a8830f065e09ca027c01f056e009c2ae85830c8a01840a88325009d01862ae864500f2007c00280030262277c34a85ce809f3c0436285ce807b003c002855d09ba07f2015c097023600f42ae804f0c8203ec015806106b6045426f801f09c603dc0b492f901824b8c0c480f505860fec094825b233904a60078027125e216c49d893f126624ac1ee8429025e1b4429d83b3069e21fc49682e9145617142df86ab11ba24e4301820106a503de2ae800f06b6190400f8005098211ac08c812b025203dc01241298aba190400f8105004e187c0dc86ab01d60b0442d893b126604a443f412b8312009407b81b9036103de07b817a823f0a5c01240fb807a157402780c38c82077a03ec07d13350186027803d07a203ea02ec00f0aba0de448781e11d1a42c411e8fcc809f00ac04b803d00ba0a4414988eb009d01760c4855d04ea4834071863e809f009c197828f0c3e1aaa015c097025600f400f8027000a0624001813105d21aac08a802b07a2187c027828f04ea12cc906404f804e000c002801f025604c417486ab00560d6c27184df0922131c00785610aba04ec3f2811f009e030c02e89810c4e261202ec18900c2017403281f701e9030e45a86271171018600f810500c2030c4374061803e041431380c310e5013e16980270006001400f812b02620ba435586031456003c082892f10b624ec494893f113a24cc495853b025e1b44214804f26b21ca494491f10ec61954290857702c1013e44e800f125e0174030804f043220da08fc00501ca157432080270006007c095813105d21aac169800f0c0628ac08f84f302ae053c497885b127624a449f8933125614ec368871705ea10a43fa87ff0f6e478c29083c302c324b42df893882af062432f414f8aba003c1ba81d3216242dc13690c8805700142ae863f02ce) (ReplayFast.packedGroup 6 0x3c00e803f003e000c2b083a5002e113422282f30be200841e48ac3035a08a4077921d00b218bc0464017801e00fc3bd801d074a00642a780270ac215742c8858d00ba111c00b805301421b0c1968685009e018c04f8d7b0c5e014202ec03f003a0e942ae8591035a1634007877b03ca00642a78027004203bc02c90dd0c5e36e436186c7065a195c192916b0412467a02cc00f03ca00646e181bb02a63bf48ce8703058500fe01f8055803a0624224844d05e6008414e92b2807f006400e854f007e110c223804d952a008201fc1e5003a003c01380030ac20f2402c804d007e112c05086f303060884193832f0112027c36386ad21ba015202cc00f003a062402c844f073a0fec14c8015040d01660f2800f00322a9c86e801d02ee0c942b080270142013c04f86ad0076423a01fc01d009a112c0c1803e809b003c0f2801d0312113c0dd839d1b2600ae00a83fa80330074015844d003220b2015c01d009a00ac050804e8057003c015805d21ba013400e80a100b101760268019001e00140c481f70d3e03140724059803a0064994801d009a158404f80190056014c001800f088e0f242258183004e062411181cb065e02243568055a54634cc01d907480a7003c2b0801d088e157422581890b1a026c05081f721ba013c04f8051804e423c01d861514561aa4309842a809f00742238561014501360158019003a003c00f81890f8607dc86e804d271e00e60108003001e158400e844307920dec212818926522c4c01c811d043a08a40e585ad065e022414881d90736141c01b8213020217aa026c00f0312007c3e181f70056437400c801d004e15840108443243a172c69982eb145600ec0068fe8807300740c4832706524e3c0e5402b804e1b1c18a8019003e009c0028519056d006601c800f000600ac00e8019088e01fc2a7855d02ba111422180c1031207dc0dd804d16360fa40ee815f11ca225c46c88e111da503c1fd837f1b71013600e8019088e00ac007800300fe06240fb81bb007211140264039803a006422184470046003c001802b00fe007c0138005240226cc1f383f503ba4e84288845f18ae03b403c920f0376364c0af8ad711b5006600e836b005603f401c8003001e15841e4801d031200fc9dc801903ee06ec026cd93009a4374079404d8056007c013800500061b0c36393c104de04dc07684b90a2100fe001800f0ac20f2400e844f0136005c2ae8591001e062401f83fb009a25fc4ac88c90af605146df404d807e15742c8800f06ea00f402688c5112a0dfc0328db8809b06242ae800f06ea0134451813f00ca0492026c37f0af636e403288b2807f06240fb855d0b22003c1ba88ff120e23ec45e857b007b291c01e90fb081243ba01ec40d0816439a01cc003001e15841e4801d003e062422482f3089a060c959807f0be207dc11481bb243a00fa015c00f0aba03641bc801f02d6035c0b4801d031203f408d8647005607cc06880390b9e0a8419583a521ba00f40268de31ba2096c0f0404d801e15741bc804d187e3f22026c00f03c21a0c12d9176807b06244024039801e15741bc801d004e06240018561117643742f1844905e6113422281ad25660f2457a8ac30be2297c01e862f00721a0c812403d83ba000c0078561079215741bc8de5011a1a0a01cc1dd0c5e3ca469588d880571574323801d001e06244a881f721ba009415085cf1175009600e80a5038e2c9200ec01d03ce00e4007855d007a0de4012801d003e009c00280030ac20934322804f00a22a9c08a86c5245613a4276808f00560c94184805f199a1e8409883c90466054402681e1233a06ec12d84a680a300f42ae8039003a0934061402b807a157401c801d049a1914015818909d213b40478ccd00a601c402e903d04b24332027c03d0aba00e400e824d0c8a00940158027000a445c04c8103226648ec30e84ed00a64dc40a092010b9e0a1c8ce805d0512433201cc03d003a06242ae80390286079c00e4039803a0a4c0c48038807f057c04688d8807b4d0400e4025803a4d0400e9335003a06242ae80250c8a18fc1498039861e079c1394025801e007c0018025007205b40414039804a0c2c18981de804b007401281df05260cfc0b34025804e1b1200ec02b001e007c0c48561003a4c940278039004a127402a81cb0b161dec01e8159256e04542e484e109ce19741cf865b05fa01445988403049600ec5e087a1222500f600e8147004a00740c49325007201540e5858b007a003c00e8025093a00e41438189264a01540e5804f003e0c24183830321ba0adc2c181150cba3cc201ec03900aa007499280250042029c007849d0ac20a1c015801f004e000c15c846105b6172402c8061025a0f3401e803e80c3003c00f800500060adc0998073147a160c86e8efc80ab009c05a4025804a04f400e4039809e007402a8115000a4c9427584e109ce1bcc23692010cba00e202ac01d264a051c02a811509d60184045854680c3015400e811509d60184574806f0041018600e804f00aa007c08c811509ce13ac992800f004e1bcc012865d0cb6127403c8aa9037243747584055803a051c00f82b7264a015401381150d8e13ac273805102961bca02ac01f00060014098800f064a015403f809302a1015600f801d028e0adc027802700aa0c3c08a85830d86))) (q (ReplayFast.packedGroup 6 0x2ebc529413f9c920db472541398022005408d810500ea04e4724413d881612ea09dce1720f504e656189b90696002408a83f5006904de9d480f2826b102c936412b8b3a024203ed3a915862ffc09583cf08de01f42cb8792823705d410a811b025904ce20684ba825f0044726412d802201d4726412b89fe00345618bff079e11bc3c9845b0b3a04ac6a593a521e504ae3cc874d0f22447c8bd818f228904a62ce8732824b0e642b48b20824700447254121802a417a08dc11b023f004472a411da0da34cc40c905e823713fc92281eb081616843be8783070e1f3c51240fd88e6393207bc9f701ee037207dc01520ad03de237843081eb16844e140e39596244a03ac0f500ea03f49d3852b0105001628485a900020efc1e6800508ce056c900407581ea3e44071811900ea31cc1f7850e81c7046403a80fb18e60fbc5c98405005a16a407180151de2410c24c8259033e03dc3b940fb823201d463983ef172603ec20c810b99aa415207dc11900ea042c63983ef046200546db904301f62e048c1410b823201d4071c34900c501d608c80750b52042c0718cd501ca3cf2071c1190b52038c03a8ba1021704642d4811b01ca0464085811b80ea17b208cc0e91771045e66a8c0c821b004470041098152002206ac0d5137903ee7788c6520bd03e60068d3a80eb041408480fd00ea11441a480af00f501d607a8451021203f407c810d020a0d2466a83af00ea03ec07f8fb707e20dec5bf8fb9035a190c7dd410d821203f42d480e48213042407e810b8b52038a084c0f50a1d041e23793f713d9040e2378bfe8203337c0058d5c81fb03d45dc40fb80f6446c05740f9805a16a431b8b1b079103de3a68a6281eb03a42d480f30faa2a1428f40f380224b12078c14d021a2e7a076c40d278d03ae0088e50800b0f9c1f6850901d6000400240eb87a21542074c00d1791039e20c818108ca0dca072c3ef0bbe147a071c3ef0faa28a4090818281b700342bc40d9802e060a06bc3ed15850356364832506122d4a064c00d1a5d031e00a8bc2818b003469940c387f22be205ec5a1011502962d080a4817709745b540b583d628e2059c4070b421c02052c4070aae45243b88ca08147101c406846f13e5028612e8cd2813f08f452c409983de06fa04bc4970e8100fe25c803e812302448c4409589fa2acc048c46f229a0d72047c4071b1d0236900848516ad022e2038a2c81130dec5e240878cb616da001c00322bd020e0018a0c8103000c54c407d800626c203dc003226901ce001877680e3000c8aa406f80062bba032c003010d018e001875e80c3000c56940098006002202fc0030ac9017619e8b91156501664049185071e313201cc0951e75009e013803880af000c1a291d280ab2c1439a4025804a0dda020c04127ed006600c91511761014e9c8818280a30fe45c2404f8006474a025cbd515cd010623783ba807f000c2b7834b015609c423686470aca19ec28b403d8006284201dc48301b900e661b850d27560de2013c4a9090617cc08a402581ce0dd2011c0032259007e0018540803b07ac3f440198b3a459200bc3a10705003e27484e50041001620183ff090611fc2d491af1379000e00e80030886111c01080190a9e2a52001c023000a007400780270312000c2b0801703ee026c03f831101f24ab419880570b961ab40644017804a008c0028017003200742a78425001e000c483803b106602041f1809114ea1f8401e801f007217ac08185ad066e014a00fc017120e0f8c419800f11fe001400e8425003e041401390dd007e4f0444c81bb11f214f406a403d803a008c007844f073a000c00b88fd0ac20f2400280570b96064201dc00f002e23fc0118907004a000c2b083c9000a00742ae844b0142026c027809f06ea34cc69885e5007900960118003001e15841e48005002e00740c483a51586113c050809b009e027c69881f71a5223f2011c003001e15841e48005002e0074224844d05e601542f88051030608a447e80570321001600b801d006e008c0128005089a17c402881dd04f9009600e8023004a003c00184470076020407c807e807706240fb801d00460e942238021088a00942ba8037002e00642a7800f004e241c01d82ed064a076490988f50082012c86e803f0d8606ec50d8ad71b25012e00b883302fe0f8c00e8425001e1be48e281bb04fe0c6c47b403b801e00742228447002e20cc4838019004e05dc36381bb21ba1be2011c019003a003c0138189000601540028443088e0084011829d03960ca410b808102ee1b1c05e4005807600dc00b801d0312158400288fd26de012c04d81f6809700dc0ee800f003e009c00182eb145625d4025807f022e04644a1896f0cda424a025c9c5002e23f400c800f15d2012c0af403b806e005c00c801d001e009c0c480030ac20f3c1e4803b009e077422785c726de0e4c1738081046a07641948a7702ee1b1c47b81bb21ba3bf412c8dac80770f3c0028003001e15841e4801d0b9600ec227839d20e900ee2b083cf0b960014001800f07920074225818320e9001601b8019003a007c0138005000616b40ee803b0d5a28ac16e832505d604c404d817680a7000c3054051803a1134007801f0312000c0fb87db02da01fa01fc019001e000c3d890dc802f0074007800303ca005c04d8080802f) (q (ReplayFast.packedGroup 6 0x140c1db8c77202d028e5c58b5a813b062404e817901463e1c7fb857104ba009c7fa8c851c65028e5dc818b1fe201cc63b8503007102760c48011013a3ae41d5800d0022340c1c881a314be0edc051409d802200342d1809d03160e44039803902aa0ab428186df080a102c22b9038831709740898073007102762d18d0100764ea406e846f19fe02745358cf8831306240bc818b1f82004c719418b977e01cc01c8155055a140c08986df04ba102c7f84189802a004474080150b46031c039803902aa0ab428181130dbe097420590e2822705541568112830f10e47df4185801a351a089c503022501161a3839113ee0f6c0048447008a46e20c0cecb06da3e7a0bfc2cf1c5d05f62d1906482f716842d1909882ef43048618177217905e62d085a31fe505de20581eb144d05ce27c8d9e82df358c2058e6882bb15c40d581a704a206b42d7414b8a062c74156878122a211543074133a07a334481f412d88fe0f12095c56d09e104a618083a8818715bc5b640b98b4a2be2051c25d157e08f4722409b8a061822046c25d170d01662b88be30ae6107c21f8c3700b101b6007806d06e501f612d8abf22a62bac299847d047608dc17a8537036a38ea010c021003201d47c740218032388466a808d001604a404d82150aea0064051825b06c6008401c80a901723b646828c1700fa030c6bb8ed7022f102c9e340b9893602da051c00b0252026c10a8019014613fc01c80a926ea3fc46658d1b0b42096406e839102ba282c6d040a3801604ac9ba89f71a360fe47f6409b8032085404d80a31c4e2de40a68e2e8147006410a809b0146335408b8fb3029a3eea051c0a31e7e02cc5b840a389fe04ac0518f970296101c3be8781225e1e541b28ba508b5028e2ba84fb1f923f1c2d080c3008e3f2a04dc21519aa04a400c809b1c4e389471784990145026e12c80b70932026a05bc0b922fe116405b8ace825300647c4409b80323e3203eccd500fa023600c8f8a80fb001c000801926ea03741c8807d0072332c1b18c17090a020404d89e280fb0064010d1cd01ed006603a801900220234748808d0022003495f807d003200845b2834b025a2d94008800d002a02b45f98e7719f209641d783f902510236099816d257e01f40108011180a02ac008800d002a2a847248cf11cae005c046416d80fa13da096c07b19f1024625b93cf267901f604892bf025a006412c807d036600446f4847c80fb2c6412c807c82d72ad408f4091825a04cc048816780222fba048c01109fe33547248de9012105869ba905281df13fc04840898ada017a025c4990112012a061c5a50185024e017806680fb16843994019812603cc008800d002a01f495f812d026603bc00c908081df00440068cf1080e03ba0afc2590e65024e0798011001a01f409681330042057c01c80a9012633c20afc011029a395203ec133004201f401c80a901e64ea40068011012633da0aecba316ad01f6099802100fa02ac07993a913720034008815f19ed01f609692bf00fa05741ea807d80fa33540b081638b42417a0b0c12520a9024e0498bff0746003c5ab415f87462d5a0aed3a91935056e20387fa82b3202c5b04157802a39ea0a9c015213d00961cc802482a301ec67a414f801a34f2012c569004905263408cb30d1105164e892ab223104e667e80611cf504ce010811b802a003400880f4821301ec68340f59c920184678406f874607fa010c17500ea0084008812f1ca206cc07a8e54804303a403a8021007201bc05680150022042473a879d27522b0c9d28e85079e4e1c74e41098152005400881091c924ea40978e4b0812380412c8499169e067c3b7818f14a5042672e8e6127522b0c9d28e5f079e4e1c73340ef80222b0c9d283cf0d26394a065c00d1a5902168a88b3280df008401c8011001a03cc0378cf080d30d140844067868a0022010c075027201a408d84510156021403380150022032c01081451aca050439c85dd186e120c3b887831ada0f3c13d859d173100860088015081200845f9813d1d4d032e00881431c1204cc74a40858272046c055806900ea021400a8011019603bc6b28d6700760502077c451180a04f47538aa11d1239ec01d8eb0819738247418e911ce62a8401d8e96810b04e408d845100d201d4033c0111cc2358c7328c270366052473440218366053c12c815515921ce43b881a10e0a474403380cb06f602140778020829f2fe464a85a115da071439c414d89fe2ad2094c1291d49052620581eb0de22bb2034c13900ea046c22880ab029a052400a800d002201a400c814f1ac100662288e7b19fa32545ff93a504b2120c75680191d61053e09e8c0480d30d7c5c486b71ac6380c73483a3030607ac1e780690dde1d9a0a4c14d0272046c0558451002a00440a7815102a604f40a441539cf64ea474441519c0a4ea464f414f97124ea472f414d8272046c0558075029a00446b48e091d2a04cc730414d802a004474193a91ce5052e2038c448293359c9d48d64828f26cc99e8b50828b356c6b18ac91ad5050e0088d688273004409c8d60828335c46b58aa11ab504e6096811b257e04e40a0814308120d7c00880150696002403a81931c923c5c72a81f7084601e45d781eb1575050e0088e590ea6392a0a0c0150022096c1a580091ca239248bc8f170e6e) (ReplayFast.packedGroup 6 0x1940548391004a48044fb804508de0f3c07f85b713c626cc63a8e0c804f014c013810100f216840718cd9013a05e2029c0250429003e0078080804f040402d839103060f3c900846f00a6009c70640798722060c900846f00f101361c88485009a111c09e4079879e383202dc101004a0edc800405580aa016c8234055820e026c02d809100f24dd41c8805520f62e744d9920113c64ea408740558722480423787c715c61d3424893cf20f645144f1805480f3026c9ba810701364ea41c8809100b601e49008089173a26cc4f1810fa0e639341b1907880f3016c08387c70dc201e46dd41078136016c0a5409b8136016c82b409b8026016c726409180b60094838405b8122026c02d40f79f2a0064849409b876e026c07b80e78b4205ec071c0191f2d026e01380f681230094824805b07224dd433f8559004a42040128183079e024434390868123009402985a12002060c1e7802522ca451c8ab91510fde13cc842840522ce096c1b98491028101f62058a8280b701f402d8b5880fb410c02dccd500b601f404881250b4205f480e80191f75024603e8025012226b42b68bed09fe00941af91892256155c8a491470a421c548c58405084e043c22e8491099214d41b9837b01ce026c0718fbf22ea0ab40838fc081cf45948a88c8d1f6e437c0088acb23d5038e264809b1f7231247dd8fbf0a9a190c8ba81b7036a0aac1538a6e813713248dd911f0f7a1ed48b29151002206cc56485810da6038c8f540918b4205f480e816d1f7501f62b88e3120bd01b62b889ac80b700947c8801520b2009602d8024804f16848034025804e009405584b708d202441a3800915e20e5c036405b804e009405584b708d2120408a8c7b07260dca012c027004a31f46368c7a80771a3c1209142804b00ec0128026807700ec777813f1ff2414c0808117208e202c13080271c8e11f400581ad0dd2349a01dc02700e204ac080805b022e425c7af9077007642640bd8caa80774224600834d06be199c01d90951caa01f4005811d1739016e08081170256039c099809b00b6057204dc1551d79016e099805b20e642347ad82ad0135016e099825b18b211f40d9805a81cf04ac080801900763e6c01380e704b6050c77a8eff0b4205ba0a1c019004e039c0a1412b827e401c09f8edf020204fc013900b04ba00ec804812b01ce057c7ff416f990a3802095c12b2019050e7c785a10285057e2d08c851c6905767b0909d04b24a120aac1331dea3bbc7808f03055a1acc2b1414384ba1f1c55f874d175e38845bd8f98826716846cb412b8b3e400c80591db201104a68b6906281130d1c2cb808920f50156726824120f1009e080811700aa009c0a18d98804f040408b802700aa3e3a013c101004e045e92a8391267a4802013c101004e2f6c02a84bc804f04049d480550202009c1b68019022e3c8c78f8cd909b5045e00c9077022e41f2013c1010252009c099838b0256057c7c24133820201545ed8fd6804f04a4080802707160d5c1f7815f0a25009e094810100aa3e8c7bd813306da4ea47e78571004e3f547ec8fa31da209747e986b30b3e14ca099c571020201549d480571f9e009c7148fd11fa63f54120813282530404094815507160d5c1f7815f02ba04ae92a812a82bb003469241558252040402a8bdb027e40a2099c599097d04a6080815502520e2c1ab83cf07de0fb40ae815f02e205cc9d4862302de04ca0b9c00d1a4504ce0b991510266404c68f9015039e16e2099c1331dda3aec7728b691dd105ce5998dcd22c905c61c5925501564cf4234416f8906315c1c6829a8267188c60781331e99057e2328aa282bb00142a84155820201540a5c3b71ffd05061528c20827708f431d41358022301208bc26116f901e609d907680e716ac02f405580aa12d42b68c6d04210156080814100aa04041b6834d00e6380c008818080e7040402a83b700e600e403c80111eea36547d781351f5501e66b18e6d1cd238dc0b7926c80ab04040a08055020201e41b693a907220edc0d1814b002235dc76c8ed51dae045c763414b9bfa00646ff4079820201e40a0c36d0722037423f804d21720db409ec0a7066e088c89989c880f30154080836d027e09e401d839100e601e40d18171007204f412c825d23ee00447c2413d827a2cbc0a0801902e505066af80111b2104f60aa8a3b0282006409e817e8283050400882411f05050670f823f1c8104fe1db810081432d1c0504113a276061a080ccd500b102866178ecc80b3103c7c54055868e01542b684b517b61d4c1bc805f080a165c056803900b22e240a5842d1f81016600a801316b2052c719405580aa0d7c1b68cd5170604fa02ac0551af6015402c803b27520edc050810100e600e455b81131b2a368c6cf81fb1ab9044e00881411ac504069d4803b020200440a08bce814336cc6d88d911b4e36bc2d180a080b301545478b4300ab01543e28ec9002238540088e13002217040398039055a140c5918e0e80ab0164089815d1f563ec47d7840b03d601545e5415d82262e2c08980111cda3d0c13093a914ca05da089c09d02f2044c6338ff282270964089803900e62ee204ec17b02bd01661d5809d1e86028c0c48f751f563ec47d7857100b2102c0138fa7144e3eb40f2815c831302740088e6f013a028c5e780730072)))) (q (q (ReplayFast.packedGroup 6 0x54a02bc4ff156a413a027c02f0076013c0498152809f00bc00d9137155e2e74827904d080e2b9c51687831dde28140928d26807700b47d0402f805e0214608806101b500be89b801b005a025c03b802f007200ec2b7805709fe013a01dc03909fe02c401d8ab5212e422484a823f0bce11d472a403b803600e405893f708de0264030803a816313fc035804f956a0482017c0970036013c2b7805700ee00b40178011188e02f40ab402f8ade48c4058802f02d2049400480e1026102c62b782b3032e099c57e404f80ee025c016801b009e024c1fb80998132058c2d09097153e422204cc3bb25cd013e00d8093183607c488880b10ad6013c04c82770efe0fdc2468baf1235026604c856b0b4a30c4135819701a21b2451040b18d4616942b58099016206ac0d481f10386065c59340b18d460a540cb923480ef025c0169137003601dc2b7805701f501de04b802d226e41ec07d801b01620184035803b20e641e4325823f018e01dc81a40c788ea3932058c09301f5025e016913700362e7404b80b1007204bc27f8ab5211e29248a3905f07b2018469940b1973a024c07d8557231602c4090808b8116083a058c56f04e205a41dc923709222cac06f4097a26e2e740168097007202c483d83bb0196018407e9056816313fc58a8ab5212d025e89b8b9d005a006c04980b1018e0494090808b012e3c02092c07b0ab648c4017816904ca09ac61540c78126031a058c0930161037e0b480df0e9103869048b730abd037e2aa8196810b00cc7e4406d80663f6a00dc01b0429012e042813a803733540258125024e006c01c80ff00da415a03fc0331f75006e093807f0096106422b8571224e02bc07080df272a006c3ee41278096011403f804b0ae21064893845709be045400093b90886049c1e34125876e012a08bce4d0022014a025c04b01e6012c66a802d1f650436054810c8097045c0258053025e03fc04a411d88de2d149004117819e014a05bc499016d043e06d80528097014c079810f00a601fc2d980e5232e045c2cb846f01a6033c0258c711ea9012e2cb804b18e23d7a025c04b231200442808bee822f463c8cb84e50916463c8cb84e50002278c31b81f92771044600680111a05043e0748052820f00b47e240ff82f6365a03fc07f00460112076c0331f2d01fe03f80e382463e3203fd13701c601fc01c802d1b9613540088e8f1d3e44e492540e380fe44dc01c802d01c614040b5812e81c741f40a69098818700440068d00816341ec726848720ad01fe016802f00fe019c62e407fa26e00b401780e300fe019c07d8015001a004405081391e9e3a0203fd0b5005e05a413880c3037a150c03f841b0876144457a80b081c744dc016802f00ce03ec00a800d0022044c09c8a351d01035e24791ba813315ac04c40b5a11e166c84c40b182d200bc9cf8748814f00940294079815601e2002cb8d0b52039400240338a1e00cc029804500ea0edc7b9409d87da02e2019c02d006601a60128f8c80673e24029804500663e74287859f14fa1c647108f910a020ab40888d0e806700cc79d4053805a3e32019c02d00660eac0298f8c806700b401980691f1a003c08040699f1a143c026c39101ba495419d4033808a3f0a007c03306924954034839114fa48040c1800f009a029c2db822309d22722048c0a1093e044a044c503156901561a580ab00a9005e24180172401021e27085fa805b00b4080407d9c2e295c044405580620022016cf97005a015203cc4b908d901560598f8e807716949fb80b9028a0d5461e83d6805b3e5c0168055007501be1f6812d034900ee01685a700763e4403792511f3501be24b83ed00f1016e8cb846f0e0d011e1f7913708c6060c8cb89c109ca18da016cf950b323e241a28e2117720fbc0168f99279230dc8c791971f3a3e441bd846f0dae3b240318c711e7500b61f7802d0b32090459987c9008e3e441df8f9d0d1e016c3084047808e01f42798f9d0b5228a201dcf7300de3e247cb807500ca035c01d406f9f2a3e247b98f9700ea019401d8f9d1c4202747cc80b1012201bc04340919f123dcc7cb807500ca00ec7108f9d1f2a02747cc80b11f2202440378f9a8123096c24b80910c66364c3f887f30fd61dc438286e103820da40ce933b080a079452d8ec88163120c8cb8526813b1a3c1208b33157e1f2412c825b0c2201f47648f9b08de0d0c7c8403b9c4200ec9cd8526807700ec7c88e211f2601d47ce8f9522ca03b43ca87c91b2601f47cc80230096330465385010ce21c1a03ec4750bd100ee71080751f3a00ec2d383ed00fa27347cc81fb1e7500ee7108f9300ea3e747ca91650f9200ec7cc8483232e2ee201dc03b0d1e09046428f9b0c22096423783431d91021e7b98e211e763e6c7c88075092e3e740588791225e002c88a8d0f06f6463a037c56707462b0c03780870801026e0198068812310340f5876c8113103405a4081800216cc4f0407d87da30da03cc33906ba0dec2378a9d06cd01967ce859f1f2d016e237919680ab0fb44d9933d06b9009e1d58026808b0114823805380b6014c1c8920108de011402a8065101630a40f1816080b7014c33f839103060f3c022805b13d6413c03e8db480cb0114012904880b7011402a8f5080a7028c022c0271f1e04bc013c10100aa014c0138039068e) (q (ReplayFast.packedGroup 6 0x8f405b405780ae035c0128451193a001477940d7800e3b7a02bc0570f56035c08680ae81af01d422880ad013a1d3475e8c0502763c0a06ac451000d034e04f813a818f031c7ff40b1893202c2068c0cf1ffd00be01785e0819f00bc89840cb805e035a063c02f01dd03160178a64817b00bc0e240bb805e2b5205cc02f070102de0178abe816b00bc8b140b1805e2b8a052c02f22c90286017912a809f00bc027406f805e334a031c06f00c5027e0179160813b00bc3e3407b80de01ea04cc02f14e5025e017847c811f00bc8de4087805e48ba037c06f06960d141ea406f868e01bc0298087068a0d1c00c801520aa4194047905e80df0d240378f8e810f0d2c00383451eed01be1a2834901f501ae01791ba80cb00bc2ab40598156194202ac0151d0100be02a802f00ea00647c780e700a900be03280ff00b201ac0174065802a019202ac055027e00140714055a00e374c2d085991ffe40145cd8ffb150e01bc1f68ac300a9012608c808701ce44c401b8451069a03b40088d6101ea012412c8c04810f085404a80ed01ce021a019c07f00664ea47f14095803203b2049c2a9047208ba005c00b1a39021e0088086812300540164049a37611f4897911f035a06748b881e506f60122046ccd51c91022e92a89e301b9021e04a8e5a810b096405b408389720f7a01ec34b007901362d4864c801f01340074077800e3df2002c00500a1001e003805080e700cc7c0405f94fa011202bc0331db10146028802d02ea04040288057002237a48984057825e03cc02880e90c1a0fbc0c1837b0022034c1b78e5480ab26cc19c93f507da02748fe922880a301440428cd5076e01fa028c12319aa0edc2074047806638ba002c00500834afc016403f801a00b2002c005007e00b40288047020215bc0418cdb0081011e002803f0ade020c0234051823600b2023c12f005900fe01f802d008e014400380ad0072004472a80891c990146067802c808f0404003802d008e03a201fc03f000e0d2c03d802d004603fc1918007069601ec049925b00720ab48b1800d1a69009e02a8026807f00b4003834b00f60442013c071007d0016003802501c600140168027171600440598e68804f001c013802d000a02b401c80ab00a2005400881130142024473d826d080e03c2028c007015a014433180b3018901461d58041973a00442ab93cd1ca9009e0138007069601ec01dc025021d00c600a8184804f0014003834b00f6009c062802c804f0294003401b804a048a002c027000a00ec0034005800e006c28480050081006e00d806b1716001c89b806b0036169c1a5803100bd010650f8322806315ac08980ab004a11440208f790062167c64c905f211239541bf809e80630eb40184041815602b422887c700821d3402b80511ea501ae1f680d880634194781908d06fe2962013c007004e00c401dc025022d00c63018007006216a428480d48063001c012913700624afc01d4031804a014c056823f005e1f1c3a680111cb618ec70c4027804e001c01292c7005a3f2a013c007004a009c018807300d62a6c0038025004e00c40358b63000e0094013803100d6005400380270062009403580ab00ee435c8808e931e42120c900823d06f6296203bc007004a009c018806b015641ec5ee8e4d01763bd2039c073004e00c400a8c1f24b6001a039c0270062001c012806b805a3f0a018c0070b5214242a58031077e33149d5848108ce052427086a50c3e091419386c922d10146055802508a2010402b80511ea9015e09d82ad22ba3012028cf5b0b0e3af2020ce5b01763c0a017ca5d0169009e00d8015000e009c017856b20ae120c020846908ce02b428b40418906021c14d402f804e001c1a58072804f001c2288031004e170c00b8d551ea64174821906520be418c0468b2317ce13cc4dd4027800e0164035834b0906017c61b83bd0b7a17e200dc0a7000f001c017801b004e028a00dc0ed0036001c2b8925701f600be1db8007808229ec020802f020e326c003801b00a215bc9278083210241fc8388ae70ee21e0c00a815b20b1014600d9081210a015c8388f3500ee0144841823f161604d2028d07f0036336c2b5801500a2416203bd07115ce1dc4663813480af16a462e80e5019101469fb80b9090a0fcc08a4041805e3354003801b008241148218057249e01448298159208d015e827904516ea015c823814d208a2dd48278057208e02f4614405799aa410c00385a90db22d84829405199aa0204821404180a600bc03b812319aa001c00d804120be415c20385a100a2493c83185531ea602a41fb8b4d1de1014666a90570b42101c82e808b225602a48cd84930071010600d809900a2001c9278041002237a47264041820a44ac2ab919b2316015c83d8e4d008227d415289d120f1014601c80970152330c24c805101d102665ce912b0aae466c8c5809700ae04ba04bc04f02cd01de080801b00a616a407280e880af0ed427f8b9480831f1c8b1874d045e08f474c80411d2d013e24c855715c61dc408e402f805e041c62e802f020e0184064402f805e013c01d8153005e013c01d806101f1013e017803b171600bc027805700360d14927880b012600e427f814d162a432202bc02f007644dc00a90a100c2053a027c02f007644dc557804f0072015c0068d3b00c2) (ReplayFast.packedGroup 5 0x4024007808b0089004e0058013007211440038c4f1efd003e026804b1ffa002e00780110016014a007c0470042000412c8096801700e422880010182002c00780ae808f00e422880010182002c057804b0026011c0d9800f1d0d002e0058021000209640098cd5009e031473b404fa59e002e010800b047a143a005c00b0041012e02680550072012c7bb401380ae00e4000804f00ae4ea4009804d13ad015e0098033809a3dda009c0130066023202ac0210002096402a819b00ca06b400080390932008412c87710e0a0d9c5e880cc80ab447c035403380aa004c010800104b215d406b8cd500663eca009c0ed0042000400981032752392c00080b1007101560108039010a0002010c03900020084051904b2752013c822404d81aa00e2007c00f00890086010803908a2001c7fc404b809e0002010c03919aa0004010804f2085008601c845100423354025804d2166427c02e90a8809b0114025ccd51f12411402d90428073207c01c802500a60134000825901ae00e402f8017009a006400080570096015202fc057009a0064000825900de02ec1568eb680af01340008259007202b40b280b6809b00e40538039004a313c002812280970ab405d403994f6393c000803904b2035c036403980ee001c61d401384b2035a005c00104b202da000c00b0002015c05480ab0072004c7b54039809a002c0008057015633546288bf91832006411e809f21b5002e026800100ae02ac824803902ce002a01cc00b007201d402b80ab0102000402b80ab1c9e326483f804b210d002e02b80ab0016000408340398016000402b80ab0072041a026c0b30002327201cc039000202cc0088bf68073000402b80a9015600e45af80190016004400080570156327c75180891d3d002e0228057000202ac53e80c900d90006000804d016601ca000c04d00160004059805f232101360058001009a29f4076807f01324dd4061407f8002013400580ed00b729f45e7404d808a0002005c00119aa410c022805719aa002c05480751aaa01fc04e874d045e08f4724400b81663dda000c0d900b602cc0008fff09fe038c66a800b156a4072005c0d900b602cc06380018166016c06c8e3500ae02ac66a8ffb0102401466a8ffb0002002c0269197200e40342378d8b15cd016e07692bf00b603b400c80d9014a3934069907c814b03b466a840f0092038a02dc0e3005a01d406c8cd500b6392482180d320c9016e03a800d014a1e540088e5b00b633c206cc057015238640088cc08027004c70e40b380ae02ac003405799aa3bc40598057008a3bca04fc09f0c7502ce05980571de902ce0598efc81af))) (q (ReplayFast.packedGroup 4 0xbc00a8011001a011a017c017001601c4013c00d00320f4c05a8d34804700cc013802f00f213cc55a80231ffd00be08f802c803f024400f402183d61034032809d0142021c04780cb0ee21d343f6825b04ae094c0d786d3247e0d94017837d0a6e128c3d2875914de209404982ee803f00b4002803b0042369401a80d1003e464201ac0051eee008601d8033005a001400c803507f600e402c8d55025212e40418020807300ec01a803300c60c8a01ac02d003200cc04c8039006a026c061803d000216aa01cc0990032007c9d285ab007a0044032907b017a35ca01ac03901322b0c01a83c1007a030a01dc013023100ce01980050076006c019802500a234540058b48807700dc01d40338066466412c803f00d20094025403f806600fc8cc404b81ae392a01fc04b005900ce77e80251de6001476f80951e0600b41a5809d01421b843f6803f006635ec731807d16fa28dc05f802f1e0209442488ef90d62492201fc025007e3bca025c259016e063c04b40018002051a023c00102a1011600080f480730004033403380020422011c0010045000e00080028043000457840098002002200fc001003d004e000807a801f025499f400b80c200060058033001e4dd4000804d0016402a000c00b009a3ddc005804d0026008401c80010172) (q (ReplayFast.packedGroup 3 0x36ea005c0f3000a000c07180cf0022010c7264009801603ca002c0110002001c62780f3069a00dc00c8e5b1ca206cc00280451ac1000e0008007189e006400181370022396c7288d610366001600e8e5480030004006801f00810006006802d0012001408f8013189e06cc00a80951b92003c000840d16a9005600e81748027004c074400981d600b2000c0f700120004012810a801300b400480011715002600a8001002e001400481b30056023a00bc01f001200cc06084512112300482d80211b7d005600280012329003600d80ec801301c4016800d069600240148015002e009a00ac099006100361a58023005a) (ReplayFast.packedGroup 0 0xed023200040798007189e000c0718005001600246da80490086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41033 : (runProg 6 (evenMask 217) (s41033,get4 s41033 0) p41033).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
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
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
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
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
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
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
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
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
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
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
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
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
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
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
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
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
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
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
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
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h67 h68 h74 h82 h85 h89 h110 h111 h114 h119 h121
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u68 Z141 68)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s41033 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z3864,(R (R Z7571 u21 21) u85 85),(R u65 Z28 65)⟩,⟨(R u32 Z1203 32),Z5101,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z1975 u110 110),(R (R (R Z6185 u21 21) u74 74) u85 85),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2892,(R (R (R Z7176 u21 21) u74 74) u85 85),Z2892,Z2892⟩⟩,⟨⟨(R Z349 u67 67),Z4146,(R (R (R Z7669 u21 21) u85 85) u119 119),(R Z349 u67 67)⟩,⟨(R u32 Z1419 32),Z5414,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2165,(R Z6524 u89 89),Z2165,Z2165⟩,⟨(R Z3152 u121 121),(R Z7256 u74 74),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R u68 Z611 68),Z4394,Z7810,(R u68 Z611 68)⟩,⟨(R u32 Z1582 32),Z5584,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2314,(R Z6915 u74 74),Z2314,Z2314⟩,⟨Z3424,(R (R Z7341 u21 21) u85 85),Z3424,Z3424⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4638,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1824,Z5829,Z1824,Z1824⟩,⟨(R (R Z2651 u50 50) u51 51),Z7060,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3666,(R (R Z7497 u82 82) u119 119),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z3883,Z7595,(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨(R u96 Z1242 96),Z5179,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2028 u111 111) u119 119),(R Z6252 u89 89),(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R (R (R Z7203 u21 21) u74 74) u82 82) u85 85),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨(R u68 Z392 68),Z4212,(R Z7689 u89 89),(R u68 Z392 68)⟩,⟨(R u96 Z1458 96),Z5484,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2211,Z6580,Z2211,Z2211⟩,⟨Z3184,(R Z7275 u74 74),Z3184,Z3184⟩⟩,⟨⟨Z653,Z4454,Z653,Z653⟩,⟨(R u32 Z1638 32),Z5681,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2359 48),Z6961,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3455,Z7372,Z3455,Z3455⟩⟩,⟨⟨Z969,Z4702,Z969,Z969⟩,⟨(R u68 Z1859 68),Z5859,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u49 Z2693 49),(R Z7093 u82 82),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3719,(R (R Z7513 u82 82) u89 89),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z267,Z4022,Z7632,Z267⟩,⟨Z1317,Z5276,Z1317,Z1317⟩,⟨(R u112 Z2065 112),(R Z6352 u82 82),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3047 u121 121),(R Z7224 u74 74),(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z512,Z4266,(R Z7721 u89 89),Z512⟩,⟨Z1519,Z5521,Z1519,Z1519⟩,⟨(R Z2238 u111 111),Z6648,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3250,Z7298,Z3250,Z3250⟩⟩,⟨⟨Z693,Z4514,Z693,Z693⟩,⟨(R u96 Z1657 96),Z5744,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2456 48),(R Z6990 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3528,(R (R Z7407 u82 82) u119 119),Z3528,Z3528⟩⟩,⟨⟨(R u68 Z1023 68),Z4804,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z1907,Z5946,Z1907,Z1907⟩,⟨Z2775,(R (R Z7113 u21 21) u85 85),Z2775,Z2775⟩,⟨Z3769,(R Z7530 u82 82),Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z309,Z4082,(R (R Z7649 u21 21) u85 85),Z309⟩,⟨Z1380,Z5337,Z1380,Z1380⟩,⟨Z2113,Z6440,Z2113,Z2113⟩,⟨Z3101,(R (R Z7240 u74 74) u89 89),Z3101,Z3101⟩⟩,⟨⟨Z554,Z4330,(R Z7763 u119 119),Z554⟩,⟨(R u96 Z1557 96),Z5555,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2274 112),(R (R Z6889 u21 21) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3328,Z7323,Z3328,Z3328⟩⟩,⟨⟨Z746,Z4574,Z746,Z746⟩,⟨Z1770,Z5788,Z1770,Z1770⟩,⟨(R u113 Z2517 113),(R (R (R Z7041 u21 21) u74 74) u85 85),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3617,(R (R Z7432 u21 21) u85 85),Z3617,Z3617⟩⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z4965,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z1946,(R Z6115 u82 82),Z1946,Z1946⟩,⟨(R Z2813 u51 51),Z7139,(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3831,(R Z7552 u82 82),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3870,(R (R Z7575 u21 21) u85 85),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u32 Z1212 32),Z5125,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1990,(R Z6193 u74 74),Z1990,Z1990⟩,⟨Z2962,(R Z7180 u74 74),Z2962,Z2962⟩⟩,⟨⟨Z357,Z4162,(R (R (R Z7674 u21 21) u85 85) u119 119),Z357⟩,⟨(R u32 Z1426 32),Z5429,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R Z2184 u74 74) u110 110),Z6540,(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨(R Z3156 u121 121),(R (R Z7261 u74 74) u119 119),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z622,Z4410,(R Z7833 u119 119),Z622⟩,⟨(R u96 Z1602 96),Z5613,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2338,Z6930,Z2338,Z2338⟩,⟨Z3432,(R Z7346 u89 89),Z3432,Z3432⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4654,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1844 u4 4),Z5833,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2673,Z7073,Z2673,Z2673⟩,⟨Z3675,(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3974,Z7610,(R u65 Z221 65)⟩,⟨Z1250,Z5188,Z1250,Z1250⟩,⟨(R u48 Z2035 48),Z6288,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3009,(R (R Z7207 u74 74) u82 82),Z3009,Z3009⟩⟩,⟨⟨(R u65 Z443 65),Z4222,(R Z7697 u89 89),(R u65 Z443 65)⟩,⟨Z1473,Z5498,Z1473,Z1473⟩,⟨Z2217,Z6600,Z2217,Z2217⟩,⟨(R Z3205 u110 110),(R Z7280 u74 74),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z658,Z4470,Z658,Z658⟩,⟨(R u96 Z1645 96),Z5706,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2363 48),(R (R Z6972 u21 21) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3463,Z7380,Z3463,Z3463⟩⟩,⟨⟨(R Z986 u67 67),Z4716,(R Z986 u67 67),(R Z986 u67 67)⟩,⟨Z1865,Z5864,Z1865,Z1865⟩,⟨(R u113 Z2724 113),Z7098,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3735,(R (R Z7517 u82 82) u89 89),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z283,Z4038,(R (R (R Z7636 u21 21) u85 85) u89 89),Z283⟩,⟨(R (R Z1356 u74 74) u89 89),Z5291,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 Z2073 112),(R Z6363 u82 82),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3052,(R (R (R Z7228 u21 21) u74 74) u85 85),Z3052,Z3052⟩⟩,⟨⟨Z531,Z4282,(R (R Z7728 u89 89) u119 119),Z531⟩,⟨(R u32 Z1523 32),Z5534,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2243 48),Z6664,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3262 u111 111) u119 119),(R (R (R Z7308 u21 21) u82 82) u85 85),(R (R Z3262 u111 111) u119 119),(R (R Z3262 u111 111) u119 119)⟩⟩,⟨⟨Z705,Z4530,Z705,Z705⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5749,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2462 48),Z7000,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3559,(R Z7412 u89 89),Z3559,Z3559⟩⟩,⟨⟨(R u68 Z1035 68),Z4825,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z1920,Z6044,Z1920,Z1920⟩,⟨(R Z2782 u114 114),(R (R Z7117 u21 21) u85 85),(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3793,(R (R Z7535 u82 82) u119 119),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4098,(R (R Z7653 u21 21) u85 85),(R (R Z326 u3 3) u5 5)⟩,⟨Z1396,Z5368,Z1396,Z1396⟩,⟨(R Z2133 u121 121),(R (R (R Z6452 u21 21) u85 85) u89 89),(R Z2133 u121 121),(R Z2133 u121 121)⟩,⟨Z3108,(R (R (R Z7244 u74 74) u89 89) u119 119),Z3108,Z3108⟩⟩,⟨⟨(R Z562 u67 67),Z4346,Z7771,(R Z562 u67 67)⟩,⟨(R u96 Z1561 96),Z5564,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2281 112),(R Z6897 u119 119),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3337,Z7329,Z3337,Z3337⟩⟩,⟨⟨Z761,Z4590,Z761,Z761⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5803,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2604 113),(R Z7045 u74 74),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3632,(R Z7442 u89 89),Z3632,Z3632⟩⟩,⟨⟨Z1155,Z5050,Z1155,Z1155⟩,⟨Z1953,(R Z6127 u89 89),Z1953,Z1953⟩,⟨Z2856,Z7146,Z2856,Z2856⟩,⟨Z3848,(R (R Z7557 u82 82) u119 119),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z3875,(R Z7579 u89 89),(R u2 (R u1 Z43 1) 2)⟩,⟨(R u32 Z1219 32),Z5147,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2002,(R Z6216 u74 74),Z2002,Z2002⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7185 u74 74),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z379 u4 4),Z4182,(R (R Z7680 u21 21) u85 85),(R Z379 u4 4)⟩,⟨(R u96 Z1444 96),Z5436,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2189,Z6549,Z2189,Z2189⟩,⟨Z3166,(R Z7266 u74 74),Z3166,Z3166⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4426,(R Z7845 u119 119),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1606 96),Z5636,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R (R Z2342 u110 110) u111 111),(R (R Z6948 u82 82) u89 89),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3437,Z7353,Z3437,Z3437⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4670,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u68 Z1848 68),Z5840,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2677 u114 114),(R Z7082 u82 82),(R Z2677 u114 114),(R Z2677 u114 114)⟩,⟨Z3699,(R (R (R Z7505 u21 21) u82 82) u85 85),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3990,Z7621,(R u65 Z233 65)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5213,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2044 48),Z6312,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7212 u74 74) u82 82),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u2 Z470 2),Z4234,(R Z7703 u89 89),(R u2 Z470 2)⟩,⟨(R Z1490 u21 21),Z5503,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2224,(R Z6613 u119 119),Z2224,Z2224⟩,⟨Z3211,(R (R Z7287 u74 74) u119 119),Z3211,Z3211⟩⟩,⟨⟨Z665,Z4484,Z665,Z665⟩,⟨(R u96 Z1649 96),Z5723,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2404 48),(R (R Z6977 u21 21) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3493,(R Z7392 u119 119),Z3493,Z3493⟩⟩,⟨⟨Z991,Z4724,Z991,Z991⟩,⟨(R (R Z1893 u5 5) u33 33),Z5868,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2749,Z7105,Z2749,Z2749⟩,⟨Z3759,(R (R Z7521 u82 82) u89 89),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z293,Z4054,(R (R (R Z7640 u21 21) u85 85) u89 89),Z293⟩,⟨Z1360,Z5307,Z1360,Z1360⟩,⟨Z2083,(R Z6392 u82 82),Z2083,Z2083⟩,⟨Z3075,(R (R (R Z7232 u21 21) u74 74) u85 85),Z3075,Z3075⟩⟩,⟨⟨Z539,Z4298,Z7734,Z539⟩,⟨(R u32 Z1533 32),Z5540,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2253 48),Z6680,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7312 u82 82),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4546,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R u2 Z1725 2),Z5757,(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u112 Z2482 112),Z7025,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3589,(R (R (R Z7423 u21 21) u85 85) u89 89),Z3589,Z3589⟩⟩,⟨⟨(R Z1119 u21 21),Z4898,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1927,Z6062,Z1927,Z1927⟩,⟨Z2789,(R (R Z7124 u89 89) u119 119),Z2789,Z2789⟩,⟨Z3821,(R Z7541 u82 82),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z335,Z4114,(R (R Z7660 u21 21) u85 85),Z335⟩,⟨Z1406,Z5378,Z1406,Z1406⟩,⟨Z2144,(R (R Z6468 u21 21) u85 85),Z2144,Z2144⟩,⟨(R Z3130 u57 57),(R Z7248 u74 74),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z569,Z4362,(R Z7787 u119 119),Z569⟩,⟨(R u32 Z1574 32),Z5574,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2292,(R (R (R Z6905 u21 21) u74 74) u85 85),Z2292,Z2292⟩,⟨Z3385,(R (R Z7333 u21 21) u85 85),Z3385,Z3385⟩⟩,⟨⟨(R Z772 u111 111),Z4606,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1808,Z5811,Z1808,Z1808⟩,⟨(R u113 Z2617 113),(R Z7050 u74 74),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3649,(R Z7464 u119 119),Z3649,Z3649⟩⟩,⟨⟨Z1191,Z5055,Z1191,Z1191⟩,⟨Z1960,(R Z6155 u119 119),Z1960,Z1960⟩,⟨Z2878,Z7158,Z2878,Z2878⟩,⟨Z3856,(R (R Z7562 u82 82) u119 119),Z3856,Z3856⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z3879,(R Z7585 u89 89),(R u68 Z185 68)⟩,⟨(R u96 Z1235 96),Z5163,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2016,(R Z6232 u74 74),Z2016,Z2016⟩,⟨Z2991,(R (R (R Z7190 u21 21) u74 74) u85 85),Z2991,Z2991⟩⟩,⟨⟨(R u68 Z385 68),Z4198,(R (R (R Z7684 u21 21) u85 85) u119 119),(R u68 Z385 68)⟩,⟨(R u96 Z1451 96),Z5472,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2204,Z6560,Z2204,Z2204⟩,⟨Z3179,(R Z7270 u74 74),Z3179,Z3179⟩⟩,⟨⟨Z648,Z4442,Z648,Z648⟩,⟨(R u32 Z1627 32),Z5658,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R Z2346 u110 110),(R Z6956 u82 82),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3447,Z7360,Z3447,Z3447⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4686,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u68 Z1854 68),Z5852,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u49 Z2682 49),(R Z7087 u82 82),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3706,(R (R (R Z7509 u21 21) u82 82) u85 85),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z261,Z4006,(R Z7628 u119 119),Z261⟩,⟨Z1312,Z5229,Z1312,Z1312⟩,⟨(R u48 Z2050 48),Z6328,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3035,(R Z7217 u74 74),Z3035,Z3035⟩⟩,⟨⟨(R u2 Z474 2),Z4250,(R Z7715 u89 89),(R u2 Z474 2)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5508,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2231,Z6628,Z2231,Z2231⟩,⟨Z3233,(R Z7292 u74 74),Z3233,Z3233⟩⟩,⟨⟨Z671,Z4498,Z671,Z671⟩,⟨(R u96 Z1653 96),Z5731,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2408 48),(R (R Z6981 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3505,Z7397,Z3505,Z3505⟩⟩,⟨⟨(R Z1014 u4 4),Z4750,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1899,Z5872,Z1899,Z1899⟩,⟨(R Z2757 u50 50),(R (R Z7109 u21 21) u85 85),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3763,(R Z7526 u82 82),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4070,(R (R Z7645 u21 21) u85 85),(R Z298 u66 66)⟩,⟨Z1374,Z5330,Z1374,Z1374⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6408 u89 89),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3081,(R (R (R Z7236 u21 21) u74 74) u85 85),Z3081,Z3081⟩⟩,⟨⟨Z545,Z4314,Z7752,Z545⟩,⟨(R u96 Z1547 96),Z5547,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2260 48),Z6704,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7316 u82 82) u119 119),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z741,Z4558,Z741,Z741⟩,⟨(R (R Z1761 u66 66) u114 114),Z5775,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u113 Z2511 113),(R Z7032 u119 119),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3613,(R (R Z7427 u21 21) u85 85),Z3613,Z3613⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4903,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1934,(R Z6088 u119 119),Z1934,Z1934⟩,⟨Z2797,Z7132,Z2797,Z2797⟩,⟨Z3827,(R Z7545 u82 82),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z342,Z4130,(R (R Z7664 u21 21) u85 85),Z342⟩,⟨(R Z1410 u89 89),Z5404,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2156,(R (R Z6484 u21 21) u85 85),Z2156,Z2156⟩,⟨Z3141,(R Z7252 u74 74),Z3141,Z3141⟩⟩,⟨⟨(R Z590 u4 4),Z4378,Z7796,(R Z590 u4 4)⟩,⟨(R u32 Z1578 32),Z5580,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2304,(R Z6911 u74 74),Z2304,Z2304⟩,⟨Z3394,(R (R Z7337 u21 21) u85 85),Z3394,Z3394⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4622,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1817 u67 67),Z5824,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2646,Z7055,Z2646,Z2646⟩,⟨Z3658,(R Z7492 u82 82),Z3658,Z3658⟩⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z5091,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1969,Z6168,Z1969,Z1969⟩,⟨(R Z2887 u119 119),(R Z7167 u119 119),(R Z2887 u119 119),(R Z2887 u119 119)⟩,⟨Z3860,(R (R (R Z7567 u21 21) u85 85) u89 89),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3866,(R (R Z7572 u21 21) u85 85),(R u65 Z29 65)⟩,⟨(R u32 Z1206 32),Z5107,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z1976 u110 110),(R (R (R Z6186 u21 21) u74 74) u85 85),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2946,(R (R Z7177 u74 74) u89 89),Z2946,Z2946⟩⟩,⟨⟨(R Z352 u67 67),Z4150,(R (R Z7670 u21 21) u85 85),(R Z352 u67 67)⟩,⟨(R u32 Z1420 32),Z5417,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2170,(R Z6528 u89 89),Z2170,Z2170⟩,⟨(R Z3153 u121 121),(R Z7257 u74 74),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R Z614 u74 74),Z4398,Z7811,(R Z614 u74 74)⟩,⟨(R u96 Z1599 96),Z5585,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2315,(R Z6916 u74 74),Z2315,Z2315⟩,⟨Z3427,(R (R Z7342 u21 21) u85 85),Z3427,Z3427⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4642,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1826,Z5830,Z1826,Z1826⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7064 u119 119),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3668,(R Z7498 u82 82),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z3884,Z7598,(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨(R u96 Z1244 96),Z5183,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2029 u111 111) u119 119),Z6268,(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨Z2999,(R (R (R Z7204 u74 74) u82 82) u89 89),Z2999,Z2999⟩⟩,⟨⟨Z395,Z4214,(R Z7690 u89 89),Z395⟩,⟨Z1463,Z5487,Z1463,Z1463⟩,⟨Z2212,Z6584,Z2212,Z2212⟩,⟨Z3189,(R Z7277 u74 74),Z3189,Z3189⟩⟩,⟨⟨Z654,Z4458,Z654,Z654⟩,⟨(R u32 Z1642 32),Z5683,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2360 48),(R Z6967 u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3456,(R Z7373 u119 119),Z3456,Z3456⟩⟩,⟨⟨Z971,Z4706,Z971,Z971⟩,⟨(R u68 Z1860 68),Z5860,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u49 Z2698 49),(R Z7094 u82 82),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3722,(R (R Z7514 u82 82) u89 89),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z276,Z4026,(R (R (R Z7633 u21 21) u85 85) u89 89),Z276⟩,⟨Z1327,Z5281,Z1327,Z1327⟩,⟨(R u112 Z2067 112),(R (R (R Z6353 u21 21) u82 82) u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3048 u121 121),(R Z7225 u74 74),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z518,Z4270,(R Z7722 u89 89),Z518⟩,⟨(R u32 Z1520 32),Z5524,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2240 u111 111),Z6652,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R (R Z3258 u111 111) u119 119),Z7299,(R (R Z3258 u111 111) u119 119),(R (R Z3258 u111 111) u119 119)⟩⟩,⟨⟨Z694,Z4518,Z694,Z694⟩,⟨(R u96 Z1658 96),Z5746,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2457 48),Z6996,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3540,(R Z7408 u82 82),Z3540,Z3540⟩⟩,⟨⟨Z1024,Z4809,Z1024,Z1024⟩,⟨Z1912,Z5950,Z1912,Z1912⟩,⟨Z2776,(R (R (R Z7114 u21 21) u85 85) u119 119),Z2776,Z2776⟩,⟨Z3771,(R Z7531 u82 82),Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z310,Z4086,(R (R Z7650 u21 21) u85 85),Z310⟩,⟨Z1385,Z5353,Z1385,Z1385⟩,⟨Z2116,Z6444,Z2116,Z2116⟩,⟨Z3103,(R (R Z7241 u74 74) u89 89),Z3103,Z3103⟩⟩,⟨⟨Z557,Z4334,(R Z7764 u119 119),Z557⟩,⟨(R u96 Z1558 96),Z5560,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2275 112),Z6892,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3331,Z7325,Z3331,Z3331⟩⟩,⟨⟨Z747,Z4578,Z747,Z747⟩,⟨(R (R Z1787 u3 3) u33 33),Z5792,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u113 Z2520 113),(R (R Z7042 u74 74) u89 89),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3618,(R (R Z7433 u21 21) u85 85),Z3618,Z3618⟩⟩,⟨⟨(R Z1147 u82 82),Z4996,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z1948,(R Z6116 u82 82),Z1948,Z1948⟩,⟨Z2840,(R Z7141 u119 119),Z2840,Z2840⟩,⟨Z3832,(R (R Z7553 u82 82) u119 119),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z3872,(R (R Z7576 u21 21) u85 85),(R u2 (R u1 Z40 1) 2)⟩,⟨(R u32 Z1215 32),Z5126,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1993,(R Z6205 u74 74),Z1993,Z1993⟩,⟨Z2965,(R Z7181 u74 74),Z2965,Z2965⟩⟩,⟨⟨(R Z375 u4 4),Z4166,(R (R Z7676 u21 21) u85 85),(R Z375 u4 4)⟩,⟨(R u32 Z1431 32),Z5430,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R Z2185 u74 74) u110 110),Z6541,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨(R Z3157 u121 121),(R Z7262 u74 74),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z628,Z4414,Z7835,Z628⟩,⟨(R u96 Z1603 96),Z5621,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2339,(R (R Z6934 u21 21) u85 85),Z2339,Z2339⟩,⟨Z3433,(R Z7347 u89 89),Z3433,Z3433⟩⟩,⟨⟨Z894,Z4658,Z894,Z894⟩,⟨Z1845,Z5834,Z1845,Z1845⟩,⟨Z2674,Z7074,Z2674,Z2674⟩,⟨Z3677,(R (R (R Z7502 u21 21) u82 82) u85 85),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3978,Z7615,(R u65 Z225 65)⟩,⟨Z1255,Z5189,Z1255,Z1255⟩,⟨(R u48 Z2038 48),Z6292,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3018,(R (R Z7208 u74 74) u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z447 65),Z4226,(R Z7700 u89 89),(R u65 Z447 65)⟩,⟨Z1478,Z5499,Z1478,Z1478⟩,⟨Z2218,Z6604,Z2218,Z2218⟩,⟨(R Z3207 u110 110),(R Z7281 u74 74),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z659,Z4474,Z659,Z659⟩,⟨(R u96 Z1646 96),Z5707,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2364 48),(R (R Z6973 u21 21) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3464,Z7381,Z3464,Z3464⟩⟩,⟨⟨(R Z988 u67 67),Z4718,(R Z988 u67 67),(R Z988 u67 67)⟩,⟨Z1871,Z5865,Z1871,Z1871⟩,⟨(R (R Z2731 u85 85) u119 119),Z7099,(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,⟨Z3737,(R (R (R Z7518 u82 82) u89 89) u119 119),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z287,Z4042,(R (R (R Z7637 u21 21) u85 85) u89 89),Z287⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z5297,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2074 112),(R Z6368 u82 82),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3054,(R (R (R Z7229 u21 21) u74 74) u85 85),Z3054,Z3054⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4286,(R (R Z7729 u89 89) u119 119),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1530 32),Z5537,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2247 48),Z6668,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3264,(R (R Z7309 u82 82) u89 89),Z3264,Z3264⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4534,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5750,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2465 48),Z7007,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3560,(R Z7419 u119 119),Z3560,Z3560⟩⟩,⟨⟨(R Z1037 u82 82),Z4860,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1922,Z6052,Z1922,Z1922⟩,⟨(R Z2783 u114 114),(R Z7119 u89 89),(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3794,(R Z7536 u82 82),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z329,Z4102,(R (R Z7655 u21 21) u85 85),Z329⟩,⟨Z1403,Z5371,Z1403,Z1403⟩,⟨(R Z2134 u121 121),(R (R Z6456 u21 21) u85 85),(R Z2134 u121 121),(R Z2134 u121 121)⟩,⟨Z3109,(R (R Z7245 u74 74) u89 89),Z3109,Z3109⟩⟩,⟨⟨(R Z563 u67 67),Z4350,Z7777,(R Z563 u67 67)⟩,⟨Z1570,Z5565,Z1570,Z1570⟩,⟨(R u112 Z2285 112),Z6899,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3339,Z7330,Z3339,Z3339⟩⟩,⟨⟨Z762,Z4594,Z762,Z762⟩,⟨Z1796,Z5805,Z1796,Z1796⟩,⟨(R u113 Z2605 113),(R Z7047 u74 74),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3644,Z7446,Z3644,Z3644⟩⟩,⟨⟨Z1167,Z5051,Z1167,Z1167⟩,⟨Z1954,Z6140,Z1954,Z1954⟩,⟨Z2864,Z7147,Z2864,Z2864⟩,⟨Z3852,(R Z7558 u82 82),Z3852,Z3852⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z3876,(R Z7582 u89 89),(R u2 (R u1 Z44 1) 2)⟩,⟨(R u32 Z1221 32),Z5156,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2004,(R (R Z6220 u74 74) u119 119),Z2004,Z2004⟩,⟨Z2984,(R Z7186 u74 74),Z2984,Z2984⟩⟩,⟨⟨(R u68 Z380 68),Z4186,(R (R Z7681 u21 21) u85 85),(R u68 Z380 68)⟩,⟨(R u96 Z1445 96),Z5439,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2191,Z6552,Z2191,Z2191⟩,⟨Z3167,(R Z7267 u74 74),Z3167,Z3167⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4430,Z7846,(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1607 96),Z5643,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R (R Z2343 u110 110) u111 111),(R Z6949 u82 82),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3439,Z7355,Z3439,Z3439⟩⟩,⟨⟨Z936,Z4674,Z936,Z936⟩,⟨(R u68 Z1851 68),Z5846,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2678 u114 114),(R (R (R Z7083 u21 21) u82 82) u85 85),(R Z2678 u114 114),(R Z2678 u114 114)⟩,⟨Z3701,(R (R (R Z7506 u21 21) u82 82) u85 85),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3994,(R Z7623 u119 119),(R u65 Z238 65)⟩,⟨Z1307,Z5221,Z1307,Z1307⟩,⟨(R u48 Z2045 48),Z6315,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7214 u74 74) u82 82),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z471,Z4238,(R Z7704 u89 89),Z471⟩,⟨Z1502,Z5504,Z1502,Z1502⟩,⟨Z2225,(R Z6616 u119 119),Z2225,Z2225⟩,⟨Z3222,(R (R Z7288 u74 74) u119 119),Z3222,Z3222⟩⟩,⟨⟨Z666,Z4486,Z666,Z666⟩,⟨(R u96 Z1650 96),Z5727,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2405 48),(R (R (R Z6978 u21 21) u85 85) u119 119),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3500,(R Z7393 u119 119),Z3500,Z3500⟩⟩,⟨⟨Z993,Z4726,Z993,Z993⟩,⟨(R (R Z1894 u5 5) u33 33),Z5869,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2750,Z7106,Z2750,Z2750⟩,⟨Z3760,(R Z7522 u82 82),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4058,(R (R (R Z7641 u21 21) u85 85) u89 89),(R Z294 u66 66)⟩,⟨Z1362,Z5309,Z1362,Z1362⟩,⟨Z2084,(R Z6400 u82 82),Z2084,Z2084⟩,⟨Z3077,(R (R (R Z7233 u21 21) u74 74) u85 85),Z3077,Z3077⟩⟩,⟨⟨Z541,Z4302,Z7736,Z541⟩,⟨(R u32 Z1534 32),Z5541,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2254 48),Z6688,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7313 u82 82),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z724,Z4550,Z724,Z724⟩,⟨(R (R Z1733 u33 33) u50 50),Z5759,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2484 112),(R Z7027 u119 119),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3591,(R (R Z7424 u21 21) u85 85),Z3591,Z3591⟩⟩,⟨⟨Z1121,Z4900,Z1121,Z1121⟩,⟨Z1930,Z6064,Z1930,Z1930⟩,⟨Z2791,(R Z7125 u89 89),Z2791,Z2791⟩,⟨Z3823,(R (R Z7542 u82 82) u119 119),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z336,Z4118,(R (R Z7661 u21 21) u85 85),Z336⟩,⟨(R Z1407 u89 89),Z5380,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2145,(R (R Z6472 u21 21) u85 85),Z2145,Z2145⟩,⟨(R Z3131 u57 57),(R Z7249 u74 74),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R Z586 u4 4),Z4366,Z7789,(R Z586 u4 4)⟩,⟨(R u32 Z1575 32),Z5575,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2295,(R (R Z6906 u74 74) u89 89),Z2295,Z2295⟩,⟨Z3388,(R (R Z7334 u21 21) u85 85),Z3388,Z3388⟩⟩,⟨⟨(R Z773 u111 111),Z4610,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R Z1813 u67 67),Z5815,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R Z2626 u119 119),(R Z7051 u74 74),(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3651,(R (R (R Z7489 u21 21) u82 82) u85 85),Z3651,Z3651⟩⟩,⟨⟨(R Z1195 u85 85),Z5056,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1962,(R Z6156 u119 119),Z1962,Z1962⟩,⟨Z2879,(R Z7159 u119 119),Z2879,Z2879⟩,⟨Z3857,(R (R Z7563 u82 82) u119 119),Z3857,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z3880,Z7590,(R u68 Z186 68)⟩,⟨(R u96 Z1236 96),Z5171,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2024 u111 111) u119 119),(R Z6240 u82 82),(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z7194 u74 74),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨(R u68 Z386 68),Z4202,(R (R Z7685 u21 21) u85 85),(R u68 Z386 68)⟩,⟨(R u96 Z1452 96),Z5473,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2205,Z6564,Z2205,Z2205⟩,⟨Z3180,(R Z7272 u74 74),Z3180,Z3180⟩⟩,⟨⟨Z650,Z4444,Z650,Z650⟩,⟨(R u32 Z1629 32),Z5661,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2349 48),(R Z6957 u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3451,Z7367,Z3451,Z3451⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4690,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1856,Z5853,Z1856,Z1856⟩,⟨(R u49 Z2686 49),(R Z7089 u82 82),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3708,(R (R (R Z7510 u21 21) u82 82) u85 85),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z262,Z4010,(R Z7629 u119 119),Z262⟩,⟨Z1314,Z5235,Z1314,Z1314⟩,⟨(R u112 Z2058 112),(R Z6336 u119 119),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3044,(R Z7218 u74 74),Z3044,Z3044⟩⟩,⟨⟨Z475,Z4254,(R Z7716 u89 89),Z475⟩,⟨(R Z1516 u85 85),Z5513,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2235,Z6632,Z2235,Z2235⟩,⟨Z3234,Z7294,Z3234,Z3234⟩⟩,⟨⟨Z676,Z4502,Z676,Z676⟩,⟨(R u96 Z1654 96),Z5734,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2409 48),(R Z6983 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3506,(R (R (R Z7399 u21 21) u82 82) u85 85),Z3506,Z3506⟩⟩,⟨⟨(R Z1015 u4 4),Z4767,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1901,Z5914,Z1901,Z1901⟩,⟨Z2762,(R (R Z7110 u21 21) u85 85),Z2762,Z2762⟩,⟨Z3764,(R (R Z7527 u82 82) u119 119),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4074,(R (R Z7646 u21 21) u85 85),(R Z299 u66 66)⟩,⟨Z1375,Z5332,Z1375,Z1375⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6412,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3086,(R (R (R Z7237 u21 21) u74 74) u85 85),Z3086,Z3086⟩⟩,⟨⟨Z548,Z4318,Z7753,Z548⟩,⟨(R u96 Z1548 96),Z5548,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2261 48),Z6708,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7317 u82 82),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z742,Z4562,Z742,Z742⟩,⟨(R (R Z1762 u66 66) u114 114),Z5776,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u113 Z2513 113),(R Z7037 u74 74),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3614,(R (R Z7428 u21 21) u85 85),Z3614,Z3614⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z4920,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1937,Z6096,Z1937,Z1937⟩,⟨Z2802,(R Z7133 u119 119),Z2802,Z2802⟩,⟨Z3828,(R (R Z7548 u82 82) u119 119),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z346,Z4134,(R (R Z7665 u21 21) u85 85),Z346⟩,⟨(R Z1412 u89 89),Z5405,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2159,(R (R Z6488 u21 21) u85 85),Z2159,Z2159⟩,⟨Z3145,(R (R Z7253 u74 74) u119 119),Z3145,Z3145⟩⟩,⟨⟨(R Z591 u4 4),Z4382,(R Z7804 u119 119),(R Z591 u4 4)⟩,⟨(R u32 Z1579 32),Z5581,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2306,(R Z6912 u74 74),Z2306,Z2306⟩,⟨Z3395,(R (R Z7338 u21 21) u85 85),Z3395,Z3395⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4626,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1818,Z5825,Z1818,Z1818⟩,⟨Z2647,(R (R Z7056 u21 21) u85 85),Z2647,Z2647⟩,⟨Z3660,(R Z7493 u82 82),Z3660,Z3660⟩⟩,⟨⟨(R Z1199 u119 119),Z5093,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R Z1971 u110 110),(R Z6172 u74 74),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R Z2888 u119 119),(R Z7168 u119 119),(R Z2888 u119 119),(R Z2888 u119 119)⟩,⟨Z3861,(R (R Z7568 u21 21) u85 85),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3868,(R (R Z7573 u21 21) u85 85),(R u65 Z31 65)⟩,⟨(R u32 Z1209 32),Z5114,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1977,(R (R (R Z6188 u21 21) u74 74) u85 85),Z1977,Z1977⟩,⟨Z2958,(R Z7178 u74 74),Z2958,Z2958⟩⟩,⟨⟨Z353,Z4154,(R (R Z7671 u21 21) u85 85),Z353⟩,⟨(R u32 Z1424 32),Z5422,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2176,(R Z6532 u89 89),Z2176,Z2176⟩,⟨(R Z3154 u121 121),(R Z7258 u74 74),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z618,Z4402,(R Z7828 u119 119),Z618⟩,⟨(R u96 Z1600 96),Z5586,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2318,(R Z6918 u82 82),Z2318,Z2318⟩,⟨Z3428,(R Z7343 u89 89),Z3428,Z3428⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4646,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1840 u4 4),Z5831,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨Z2671,Z7066,Z2671,Z2671⟩,⟨Z3671,(R Z7499 u82 82),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z3885,Z7603,(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R u96 Z1245 96),Z5185,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2030,Z6272,Z2030,Z2030⟩,⟨Z3005,(R (R Z7205 u74 74) u82 82),Z3005,Z3005⟩⟩,⟨⟨(R u68 Z398 68),Z4216,(R Z7694 u89 89),(R u68 Z398 68)⟩,⟨Z1466,Z5492,Z1466,Z1466⟩,⟨Z2213,(R Z6588 u119 119),Z2213,Z2213⟩,⟨Z3191,(R Z7278 u74 74),Z3191,Z3191⟩⟩,⟨⟨Z656,Z4462,Z656,Z656⟩,⟨(R u96 Z1643 96),Z5702,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2361 48),Z6969,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3460,Z7375,Z3460,Z3460⟩⟩,⟨⟨(R Z983 u67 67),Z4710,(R Z983 u67 67),(R Z983 u67 67)⟩,⟨(R u68 Z1863 68),Z5862,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u113 Z2712 113),(R (R Z7095 u21 21) u85 85),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3724,(R (R Z7515 u82 82) u89 89),Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z277,Z4030,(R (R (R Z7634 u21 21) u85 85) u89 89),Z277⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z5283,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2070 112),(R (R (R Z6354 u21 21) u82 82) u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3049 u121 121),(R Z7226 u74 74),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z519,Z4274,(R Z7724 u89 89),Z519⟩,⟨(R u32 Z1521 32),Z5526,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2241 u111 111),Z6656,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3259 u119 119),Z7305,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z695,Z4522,Z695,Z695⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5747,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2458 48),(R Z6997 u119 119),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3553,(R Z7409 u82 82),Z3553,Z3553⟩⟩,⟨⟨(R u68 Z1025 68),Z4812,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1918,Z6032,Z1918,Z1918⟩,⟨Z2780,(R (R Z7115 u21 21) u85 85),Z2780,Z2780⟩,⟨Z3773,(R Z7532 u82 82),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z320,Z4090,(R (R Z7651 u21 21) u85 85),Z320⟩,⟨Z1394,Z5359,Z1394,Z1394⟩,⟨Z2122,Z6448,Z2122,Z2122⟩,⟨Z3104,(R (R Z7242 u74 74) u89 89),Z3104,Z3104⟩⟩,⟨⟨(R Z559 u67 67),Z4338,Z7768,(R Z559 u67 67)⟩,⟨(R u96 Z1559 96),Z5562,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2279 112),Z6895,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3333,Z7327,Z3333,Z3333⟩⟩,⟨⟨Z748,Z4582,Z748,Z748⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5794,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u121 121),(R Z7043 u74 74),(R (R (R u113 Z2521 113) u114 114) u121 121),(R (R (R u113 Z2521 113) u114 114) u121 121)⟩,⟨Z3619,(R Z7435 u89 89),Z3619,Z3619⟩⟩,⟨⟨Z1148,Z5027,Z1148,Z1148⟩,⟨Z1950,(R (R Z6123 u21 21) u85 85),Z1950,Z1950⟩,⟨Z2841,Z7143,Z2841,Z2841⟩,⟨Z3842,(R Z7555 u82 82),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z3873,(R (R Z7577 u21 21) u85 85),(R u2 (R u1 Z41 1) 2)⟩,⟨(R u32 Z1216 32),Z5132,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1996,(R Z6208 u74 74),Z1996,Z1996⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7182 u74 74),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z377,Z4174,(R (R Z7677 u21 21) u85 85),Z377⟩,⟨(R u32 Z1432 32),Z5432,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2187 u74 74) u110 110),Z6547,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3158,(R Z7263 u74 74),Z3158,Z3158⟩⟩,⟨⟨Z634,Z4418,(R Z7837 u119 119),Z634⟩,⟨(R u96 Z1604 96),Z5624,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2340,(R Z6946 u82 82),Z2340,Z2340⟩,⟨Z3434,(R Z7350 u89 89),Z3434,Z3434⟩⟩,⟨⟨(R u2 Z895 2),Z4662,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨Z1846,Z5836,Z1846,Z1846⟩,⟨(R Z2675 u114 114),Z7076,(R Z2675 u114 114),(R Z2675 u114 114)⟩,⟨Z3680,(R (R (R Z7503 u21 21) u82 82) u85 85),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3982,Z7616,(R u65 Z227 65)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5191,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2039 48),(R (R Z6303 u21 21) u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7210 u74 74) u82 82),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u65 Z450 65),Z4228,(R (R Z7701 u89 89) u119 119),(R u65 Z450 65)⟩,⟨Z1485,Z5501,Z1485,Z1485⟩,⟨Z2219,Z6608,Z2219,Z2219⟩,⟨(R Z3208 u110 110),(R (R Z7283 u74 74) u119 119),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z660,Z4478,Z660,Z660⟩,⟨(R u96 Z1647 96),Z5721,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2402 48),(R (R Z6974 u21 21) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3465,(R Z7384 u119 119),Z3465,Z3465⟩⟩,⟨⟨Z989,Z4720,Z989,Z989⟩,⟨Z1873,Z5866,Z1873,Z1873⟩,⟨Z2734,(R Z7103 u119 119),Z2734,Z2734⟩,⟨Z3756,(R (R Z7519 u82 82) u89 89),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z288,Z4046,(R (R (R Z7638 u21 21) u85 85) u89 89),Z288⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z5303,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2076 112),(R Z6380 u82 82),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3068,(R (R (R Z7230 u21 21) u74 74) u85 85),Z3068,Z3068⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4290,(R Z7730 u89 89),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1531 32),Z5538,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2248 48),Z6672,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7310 u82 82),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4538,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨Z1712,Z5751,Z1712,Z1712⟩,⟨(R u48 Z2471 48),Z7017,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3561,Z7420,Z3561,Z3561⟩⟩,⟨⟨Z1095,Z4879,Z1095,Z1095⟩,⟨Z1923,(R (R Z6056 u21 21) u85 85),Z1923,Z1923⟩,⟨(R Z2785 u114 114),(R Z7120 u89 89),(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3810,(R Z7537 u82 82),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z330,Z4106,(R (R (R Z7656 u21 21) u85 85) u119 119),Z330⟩,⟨Z1404,Z5372,Z1404,Z1404⟩,⟨(R Z2135 u121 121),(R (R Z6460 u21 21) u85 85),(R Z2135 u121 121),(R Z2135 u121 121)⟩,⟨Z3115,(R (R Z7246 u74 74) u89 89),Z3115,Z3115⟩⟩,⟨⟨(R Z564 u67 67),Z4354,Z7780,(R Z564 u67 67)⟩,⟨Z1572,Z5569,Z1572,Z1572⟩,⟨(R u112 Z2286 112),(R Z6901 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3341,Z7331,Z3341,Z3341⟩⟩,⟨⟨Z764,Z4598,Z764,Z764⟩,⟨Z1797,Z5807,Z1797,Z1797⟩,⟨(R u113 Z2615 113),(R Z7048 u74 74),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3645,Z7451,Z3645,Z3645⟩⟩,⟨⟨(R Z1172 u21 21),Z5053,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1956,Z6148,Z1956,Z1956⟩,⟨Z2865,(R Z7148 u119 119),Z2865,Z2865⟩,⟨Z3854,(R Z7559 u82 82),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z3877,(R Z7583 u89 89),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u96 Z1229 96),Z5158,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2007,(R Z6221 u74 74),Z2007,Z2007⟩,⟨Z2985,(R Z7187 u74 74),Z2985,Z2985⟩⟩,⟨⟨Z382,Z4190,(R (R (R Z7682 u21 21) u85 85) u119 119),Z382⟩,⟨(R u96 Z1446 96),Z5455,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2193,(R Z6556 u119 119),Z2193,Z2193⟩,⟨Z3175,(R (R Z7268 u74 74) u119 119),Z3175,Z3175⟩⟩,⟨⟨Z645,Z4434,Z645,Z645⟩,⟨(R u96 Z1608 96),Z5649,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z6950 u82 82),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3445,Z7356,Z3445,Z3445⟩⟩,⟨⟨Z941,Z4678,Z941,Z941⟩,⟨Z1852,Z5849,Z1852,Z1852⟩,⟨(R Z2680 u114 114),(R (R Z7084 u82 82) u89 89),(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3703,(R (R (R Z7507 u21 21) u82 82) u85 85),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3998,Z7626,(R Z244 u85 85)⟩,⟨Z1309,Z5225,Z1309,Z1309⟩,⟨(R u48 Z2047 48),Z6320,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3031,(R (R (R Z7215 u21 21) u74 74) u85 85),Z3031,Z3031⟩⟩,⟨⟨Z472,Z4242,(R (R Z7708 u89 89) u119 119),Z472⟩,⟨Z1508,Z5505,Z1508,Z1508⟩,⟨Z2229,Z6620,Z2229,Z2229⟩,⟨Z3223,(R Z7290 u74 74),Z3223,Z3223⟩⟩,⟨⟨Z669,Z4490,Z669,Z669⟩,⟨(R u96 Z1651 96),Z5728,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2406 48),(R (R Z6979 u21 21) u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3501,(R Z7394 u119 119),Z3501,Z3501⟩⟩,⟨⟨Z996,Z4730,Z996,Z996⟩,⟨(R (R Z1896 u5 5) u33 33),Z5870,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2754,(R (R (R Z7107 u21 21) u85 85) u89 89),Z2754,Z2754⟩,⟨Z3761,(R Z7524 u82 82),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4062,(R (R Z7643 u21 21) u85 85),(R Z295 u66 66)⟩,⟨Z1369,Z5310,Z1369,Z1369⟩,⟨(R (R Z2104 u33 33) u57 57),(R (R Z6402 u21 21) u85 85),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z3078,(R (R (R (R Z7234 u21 21) u74 74) u85 85) u119 119),Z3078,Z3078⟩⟩,⟨⟨Z542,Z4306,Z7739,Z542⟩,⟨(R u32 Z1535 32),Z5543,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2255 48),(R Z6692 u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7314 u82 82),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z735,Z4554,Z735,Z735⟩,⟨Z1749,Z5764,Z1749,Z1749⟩,⟨(R u112 (R (R Z2487 u110 110) u111 111) 112),Z7028,(R u112 (R (R Z2487 u110 110) u111 111) 112),(R u112 (R (R Z2487 u110 110) u111 111) 112)⟩,⟨Z3595,(R (R Z7425 u21 21) u85 85),Z3595,Z3595⟩⟩,⟨⟨Z1137,Z4901,Z1137,Z1137⟩,⟨Z1931,Z6080,Z1931,Z1931⟩,⟨Z2795,Z7128,Z2795,Z2795⟩,⟨Z3824,(R Z7543 u82 82),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z340,Z4122,(R (R Z7662 u21 21) u85 85),Z340⟩,⟨(R Z1408 u89 89),Z5381,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2146,(R (R Z6476 u21 21) u85 85),Z2146,Z2146⟩,⟨Z3134,(R Z7250 u74 74),Z3134,Z3134⟩⟩,⟨⟨(R Z587 u4 4),Z4370,(R Z7792 u119 119),(R Z587 u4 4)⟩,⟨(R u32 Z1576 32),Z5576,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2301,(R Z6907 u74 74),Z2301,Z2301⟩,⟨Z3392,(R (R Z7335 u21 21) u85 85),Z3392,Z3392⟩⟩,⟨⟨(R Z774 u111 111),Z4614,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R Z1814 u67 67),Z5816,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2628,Z7053,Z2628,Z2628⟩,⟨Z3654,(R (R Z7490 u82 82) u89 89),Z3654,Z3654⟩⟩,⟨⟨(R (R Z1196 u85 85) u119 119),Z5072,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z1963,Z6159,Z1963,Z1963⟩,⟨Z2882,Z7160,Z2882,Z2882⟩,⟨Z3858,(R Z7565 u82 82),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z3881,(R Z7593 u119 119),(R u68 Z187 68)⟩,⟨(R u96 Z1238 96),Z5176,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2025 u111 111),Z6244,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z7195 u74 74),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z389,Z4206,(R (R Z7687 u21 21) u85 85),Z389⟩,⟨(R u96 Z1456 96),Z5476,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2207,Z6568,Z2207,Z2207⟩,⟨Z3181,(R Z7273 u74 74),Z3181,Z3181⟩⟩,⟨⟨Z651,Z4446,Z651,Z651⟩,⟨(R u32 Z1633 32),Z5668,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2350 48),(R (R Z6959 u21 21) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3452,Z7368,Z3452,Z3452⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4694,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u68 Z1857 68),Z5857,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u49 Z2687 49),(R (R Z7091 u82 82) u119 119),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3710,(R (R (R Z7511 u21 21) u82 82) u85 85),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z263,Z4014,Z7630,Z263⟩,⟨Z1315,Z5267,Z1315,Z1315⟩,⟨(R u112 Z2061 112),Z6344,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3045,(R Z7220 u74 74),Z3045,Z3045⟩⟩,⟨⟨Z478,Z4258,(R (R Z7719 u89 89) u119 119),Z478⟩,⟨(R (R Z1517 u85 85) u89 89),Z5514,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R Z2236 u111 111),(R Z6640 u119 119),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3235,(R (R Z7295 u21 21) u85 85),Z3235,Z3235⟩⟩,⟨⟨Z690,Z4506,Z690,Z690⟩,⟨(R u96 Z1655 96),Z5739,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2410 48),(R Z6984 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3514,(R Z7401 u82 82),Z3514,Z3514⟩⟩,⟨⟨(R u68 Z1021 68),Z4783,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1905,Z5922,Z1905,Z1905⟩,⟨Z2768,(R (R Z7111 u21 21) u85 85),Z2768,Z2768⟩,⟨Z3765,(R Z7528 u82 82),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z300,Z4078,(R (R Z7647 u21 21) u85 85),Z300⟩,⟨Z1376,Z5334,Z1376,Z1376⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6428,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3092,(R (R Z7238 u74 74) u89 89),Z3092,Z3092⟩⟩,⟨⟨Z550,Z4322,Z7754,Z550⟩,⟨(R u96 Z1549 96),Z5550,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2269 112),Z6712,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3322,(R Z7318 u82 82),Z3322,Z3322⟩⟩,⟨⟨Z743,Z4566,Z743,Z743⟩,⟨(R (R Z1763 u66 66) u114 114),Z5785,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u113 Z2514 113),(R (R Z7039 u74 74) u82 82),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3615,(R (R Z7429 u21 21) u85 85),Z3615,Z3615⟩⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z4936,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z1941,(R Z6104 u74 74),Z1941,Z1941⟩,⟨Z2807,Z7135,Z2807,Z2807⟩,⟨Z3829,(R Z7549 u82 82),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z347 u67 67),Z4138,(R (R Z7666 u21 21) u85 85),(R Z347 u67 67)⟩,⟨Z1413,Z5410,Z1413,Z1413⟩,⟨Z2162,(R (R Z6492 u21 21) u85 85),Z2162,Z2162⟩,⟨Z3147,(R Z7254 u74 74),Z3147,Z3147⟩⟩,⟨⟨(R u68 Z599 68),Z4386,Z7806,(R u68 Z599 68)⟩,⟨(R u32 Z1580 32),Z5582,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2312,(R (R Z6913 u74 74) u119 119),Z2312,Z2312⟩,⟨Z3397,(R (R (R Z7339 u21 21) u85 85) u119 119),Z3397,Z3397⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4630,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1820,Z5827,Z1820,Z1820⟩,⟨Z2648,(R Z7057 u89 89),Z2648,Z2648⟩,⟨Z3663,(R Z7494 u82 82),Z3663,Z3663⟩⟩,⟨⟨(R (R Z1200 u85 85) u119 119),Z5098,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R Z1972 u110 110),(R Z6176 u74 74),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2890 u119 119),(R (R Z7174 u74 74) u82 82),(R Z2890 u119 119),(R Z2890 u119 119)⟩,⟨Z3862,(R (R Z7569 u21 21) u85 85),Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3869,(R (R (R Z7574 u21 21) u85 85) u119 119),(R u65 Z32 65)⟩,⟨(R u32 Z1210 32),Z5120,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1989,(R (R Z6192 u74 74) u89 89),Z1989,Z1989⟩,⟨Z2959,(R Z7179 u74 74),Z2959,Z2959⟩⟩,⟨⟨Z356,Z4158,(R (R Z7672 u21 21) u85 85),Z356⟩,⟨(R u32 Z1425 32),Z5427,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2183 u110 110),Z6536,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3155,(R Z7259 u74 74),Z3155,Z3155⟩⟩,⟨⟨Z621,Z4406,Z7830,Z621⟩,⟨(R u96 Z1601 96),Z5597,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2319,(R (R Z6920 u21 21) u85 85),Z2319,Z2319⟩,⟨Z3430,(R Z7344 u89 89),Z3430,Z3430⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4650,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1843 u4 4),Z5832,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2672,(R (R Z7070 u21 21) u85 85),Z2672,Z2672⟩,⟨Z3672,(R Z7500 u82 82),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z3886,(R Z7608 u119 119),(R u68 (R Z193 u66 66) 68)⟩,⟨(R u96 Z1247 96),Z5186,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2032 48),Z6284,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3006,(R (R Z7206 u74 74) u82 82),Z3006,Z3006⟩⟩,⟨⟨Z403,Z4218,(R Z7695 u89 89),Z403⟩,⟨Z1472,Z5493,Z1472,Z1472⟩,⟨Z2214,Z6596,Z2214,Z2214⟩,⟨Z3193,(R (R Z7279 u74 74) u119 119),Z3193,Z3193⟩⟩,⟨⟨Z657,Z4466,Z657,Z657⟩,⟨(R u96 Z1644 96),Z5705,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2362 48),(R (R (R Z6971 u21 21) u85 85) u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3462,Z7376,Z3462,Z3462⟩⟩,⟨⟨(R Z985 u67 67),Z4714,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨(R u68 Z1864 68),Z5863,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u113 Z2713 113),(R Z7096 u89 89),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3733,(R (R Z7516 u82 82) u89 89),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z282,Z4034,(R (R (R Z7635 u21 21) u85 85) u89 89),Z282⟩,⟨(R (R Z1355 u82 82) u89 89),Z5288,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u112 Z2071 112),(R (R (R Z6356 u21 21) u82 82) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3051 u121 121),(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z522,Z4278,(R (R Z7727 u89 89) u119 119),Z522⟩,⟨(R u32 Z1522 32),Z5529,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2242,(R Z6660 u119 119),Z2242,Z2242⟩,⟨(R (R Z3261 u111 111) u119 119),(R Z7307 u82 82),(R (R Z3261 u111 111) u119 119),(R (R Z3261 u111 111) u119 119)⟩⟩,⟨⟨Z697,Z4526,Z697,Z697⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5748,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2460 48),Z6999,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3555,(R Z7410 u82 82),Z3555,Z3555⟩⟩,⟨⟨(R u68 Z1034 68),Z4820,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z1919,Z6039,Z1919,Z1919⟩,⟨(R Z2781 u114 114),(R (R Z7116 u21 21) u85 85),(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3774,(R Z7534 u82 82),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z4094,(R (R Z7652 u21 21) u85 85),(R (R Z322 u3 3) u5 5)⟩,⟨Z1395,Z5360,Z1395,Z1395⟩,⟨(R Z2130 u121 121),(R (R (R Z6450 u21 21) u85 85) u89 89),(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3105,(R (R Z7243 u74 74) u89 89),Z3105,Z3105⟩⟩,⟨⟨(R Z560 u67 67),Z4342,Z7770,(R Z560 u67 67)⟩,⟨(R u96 Z1560 96),Z5563,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2280 112),Z6896,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3335,(R Z7328 u119 119),Z3335,Z3335⟩⟩,⟨⟨Z749,Z4586,Z749,Z749⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5800,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2603 113),(R Z7044 u74 74),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3620,(R Z7441 u89 89),Z3620,Z3620⟩⟩,⟨⟨Z1154,Z5045,Z1154,Z1154⟩,⟨Z1951,(R (R Z6124 u21 21) u85 85),Z1951,Z1951⟩,⟨Z2853,Z7145,Z2853,Z2853⟩,⟨Z3847,(R Z7556 u82 82),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z3874,(R Z7578 u89 89),(R u2 (R u1 Z42 1) 2)⟩,⟨(R u32 Z1218 32),Z5146,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2001,(R Z6212 u74 74),Z2001,Z2001⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7184 u74 74) u119 119),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z378 u4 4),Z4178,(R (R (R Z7678 u21 21) u85 85) u119 119),(R Z378 u4 4)⟩,⟨(R u96 Z1440 96),Z5434,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R Z2188 u74 74) u110 110),Z6548,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3163,(R Z7265 u74 74),Z3163,Z3163⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4422,(R Z7838 u119 119),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1605 96),Z5634,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2341,(R (R (R Z6947 u21 21) u82 82) u85 85),Z2341,Z2341⟩,⟨Z3436,(R Z7351 u89 89),Z3436,Z3436⟩⟩,⟨⟨(R u2 Z897 2),Z4666,(R u2 Z897 2),(R u2 Z897 2)⟩,⟨Z1847,Z5837,Z1847,Z1847⟩,⟨(R Z2676 u114 114),(R Z7078 u119 119),(R Z2676 u114 114),(R Z2676 u114 114)⟩,⟨Z3684,(R (R (R Z7504 u21 21) u82 82) u85 85),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3986,(R Z7619 u119 119),(R u65 Z231 65)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5192,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2041 48),(R (R Z6304 u21 21) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R (R Z7211 u74 74) u82 82) u119 119),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4230,(R Z7702 u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1489,Z5502,Z1489,Z1489⟩,⟨Z2223,Z6612,Z2223,Z2223⟩,⟨(R Z3210 u110 110),(R Z7284 u74 74),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z663,Z4482,Z663,Z663⟩,⟨(R u96 Z1648 96),Z5722,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2403 48),(R (R Z6975 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3467,Z7386,Z3467,Z3467⟩⟩,⟨⟨Z990,Z4722,Z990,Z990⟩,⟨(R Z1892 u33 33),Z5867,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2748,Z7104,Z2748,Z2748⟩,⟨Z3758,(R (R Z7520 u82 82) u89 89),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z289,Z4050,(R (R (R (R Z7639 u21 21) u85 85) u89 89) u119 119),Z289⟩,⟨(R (R Z1359 u74 74) u82 82),Z5306,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2079,(R (R Z6388 u82 82) u119 119),Z2079,Z2079⟩,⟨Z3073,(R (R (R Z7231 u21 21) u74 74) u85 85),Z3073,Z3073⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4294,(R Z7732 u89 89),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1532 32),Z5539,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2249 48),(R Z6676 u119 119),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7311 u82 82),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z721 u110 110),Z4542,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1723,Z5752,Z1723,Z1723⟩,⟨(R u112 Z2481 112),(R Z7023 u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3572,Z7421,Z3572,Z3572⟩⟩,⟨⟨Z1114,Z4888,Z1114,Z1114⟩,⟨Z1924,(R Z6060 u89 89),Z1924,Z1924⟩,⟨(R Z2786 u114 114),(R Z7122 u89 89),(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3820,(R Z7540 u82 82),Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z334,Z4110,(R (R Z7659 u21 21) u85 85),Z334⟩,⟨Z1405,Z5376,Z1405,Z1405⟩,⟨Z2136,(R (R Z6464 u21 21) u85 85),Z2136,Z2136⟩,⟨Z3121,(R (R Z7247 u74 74) u89 89),Z3121,Z3121⟩⟩,⟨⟨Z565,Z4358,(R Z7783 u119 119),Z565⟩,⟨(R u32 Z1573 32),Z5573,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2287 112),(R (R Z6903 u74 74) u82 82),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3384,(R (R (R Z7332 u21 21) u85 85) u89 89),Z3384,Z3384⟩⟩,⟨⟨Z767,Z4602,Z767,Z767⟩,⟨Z1799,Z5809,Z1799,Z1799⟩,⟨(R u113 Z2616 113),(R (R Z7049 u74 74) u119 119),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3647,Z7459,Z3647,Z3647⟩⟩,⟨⟨Z1180,Z5054,Z1180,Z1180⟩,⟨Z1957,Z6152,Z1957,Z1957⟩,⟨Z2866,(R Z7154 u119 119),Z2866,Z2866⟩,⟨Z3855,(R (R Z7561 u82 82) u119 119),Z3855,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z3878,(R (R Z7584 u89 89) u119 119),(R u68 Z184 68)⟩,⟨(R u96 Z1232 96),Z5161,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2010,(R Z6224 u74 74),Z2010,Z2010⟩,⟨Z2988,(R (R Z7188 u74 74) u82 82),Z2988,Z2988⟩⟩,⟨⟨Z383,Z4194,(R (R (R Z7683 u21 21) u85 85) u119 119),Z383⟩,⟨(R u96 Z1450 96),Z5464,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2203,Z6557,Z2203,Z2203⟩,⟨Z3176,(R Z7269 u74 74),Z3176,Z3176⟩⟩,⟨⟨Z647,Z4438,Z647,Z647⟩,⟨Z1624,Z5652,Z1624,Z1624⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z6954 u82 82),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3446,Z7359,Z3446,Z3446⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4682,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u68 Z1853 68),Z5850,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2681,(R Z7085 u82 82),Z2681,Z2681⟩,⟨Z3704,(R (R (R (R Z7508 u21 21) u82 82) u85 85) u119 119),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z247,Z4002,(R Z7627 u119 119),Z247⟩,⟨Z1311,Z5227,Z1311,Z1311⟩,⟨(R u48 Z2048 48),Z6324,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3032,(R (R Z7216 u74 74) u89 89),Z3032,Z3032⟩⟩,⟨⟨(R u2 Z473 2),Z4246,(R Z7710 u89 89),(R u2 Z473 2)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5506,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2230,Z6624,Z2230,Z2230⟩,⟨Z3224,(R Z7291 u74 74),Z3224,Z3224⟩⟩,⟨⟨Z670,Z4494,Z670,Z670⟩,⟨(R u96 Z1652 96),Z5730,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2407 48),(R (R Z6980 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3503,Z7395,Z3503,Z3503⟩⟩,⟨⟨Z998,Z4732,Z998,Z998⟩,⟨(R (R Z1897 u5 5) u33 33),Z5871,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R Z2755 u50 50),(R (R Z7108 u21 21) u85 85),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3762,(R Z7525 u82 82),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4066,(R (R Z7644 u21 21) u85 85),(R Z296 u66 66)⟩,⟨Z1371,Z5312,Z1371,Z1371⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6404 u21 21) u85 85),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3080,(R (R (R Z7235 u21 21) u74 74) u85 85),Z3080,Z3080⟩⟩,⟨⟨Z544,Z4310,Z7743,Z544⟩,⟨(R u96 Z1546 96),Z5545,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2259 48),(R Z6696 u119 119),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7315 u82 82),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z737,Z4556,Z737,Z737⟩,⟨(R Z1759 u114 114),Z5767,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z7029,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3596,(R (R Z7426 u21 21) u85 85),Z3596,Z3596⟩⟩,⟨⟨Z1141,Z4902,Z1141,Z1141⟩,⟨Z1932,Z6084,Z1932,Z1932⟩,⟨Z2796,Z7129,Z2796,Z2796⟩,⟨Z3826,(R Z7544 u82 82),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z341,Z4126,(R (R (R Z7663 u21 21) u85 85) u119 119),Z341⟩,⟨(R Z1409 u89 89),Z5391,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2155,(R (R (R Z6480 u21 21) u85 85) u119 119),Z2155,Z2155⟩,⟨Z3135,(R Z7251 u74 74),Z3135,Z3135⟩⟩,⟨⟨Z588,Z4374,Z7794,Z588⟩,⟨(R u32 Z1577 32),Z5579,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2302,(R Z6908 u74 74),Z2302,Z2302⟩,⟨Z3393,(R (R Z7336 u21 21) u85 85),Z3393,Z3393⟩⟩,⟨⟨(R Z775 u111 111),Z4618,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R Z1815 u67 67),Z5819,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2645,(R Z7054 u82 82),Z2645,Z2645⟩,⟨Z3656,(R Z7491 u82 82),Z3656,Z3656⟩⟩,⟨⟨(R (R Z1197 u85 85) u119 119),Z5087,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z1966,Z6160,Z1966,Z1966⟩,⟨Z2885,(R Z7163 u119 119),Z2885,Z2885⟩,⟨Z3859,(R Z7566 u82 82),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z3882,Z7594,(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨(R u96 Z1241 96),Z5177,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2027 u111 111) u119 119),(R (R Z6248 u21 21) u85 85),(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R Z7202 u74 74) u82 82),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨(R u68 Z391 68),Z4210,(R Z7688 u89 89),(R u68 Z391 68)⟩,⟨(R u96 Z1457 96),Z5477,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2209,Z6572,Z2209,Z2209⟩,⟨Z3182,(R (R Z7274 u74 74) u119 119),Z3182,Z3182⟩⟩,⟨⟨Z652,Z4450,Z652,Z652⟩,⟨(R u32 Z1634 32),Z5669,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2351 48),(R Z6960 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3454,Z7371,Z3454,Z3454⟩⟩,⟨⟨Z967,Z4698,Z967,Z967⟩,⟨Z1858,Z5858,Z1858,Z1858⟩,⟨(R u49 Z2692 49),(R Z7092 u82 82),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3716,(R (R Z7512 u82 82) u89 89),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u2 Z265 2),Z4018,Z7631,(R u2 Z265 2)⟩,⟨Z1316,Z5269,Z1316,Z1316⟩,⟨(R u112 Z2064 112),Z6348,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3046 u121 121),(R (R Z7223 u74 74) u119 119),(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R u2 Z479 2),Z4262,(R Z7720 u89 89),(R u2 Z479 2)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5518,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R Z2237 u111 111),Z6641,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3236,(R Z7296 u89 89),Z3236,Z3236⟩⟩,⟨⟨Z692,Z4510,Z692,Z692⟩,⟨(R u96 Z1656 96),Z5743,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2411 48),(R Z6989 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3515,(R Z7402 u82 82),Z3515,Z3515⟩⟩,⟨⟨Z1022,Z4798,Z1022,Z1022⟩,⟨Z1906,Z5930,Z1906,Z1906⟩,⟨Z2774,(R (R Z7112 u21 21) u85 85),Z2774,Z2774⟩,⟨Z3767,(R Z7529 u82 82),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z308,Z4080,(R (R (R Z7648 u21 21) u85 85) u119 119),Z308⟩,⟨Z1378,Z5336,Z1378,Z1378⟩,⟨Z2110,(R Z6436 u119 119),Z2110,Z2110⟩,⟨Z3100,(R (R Z7239 u74 74) u89 89),Z3100,Z3100⟩⟩,⟨⟨Z551,Z4326,Z7757,Z551⟩,⟨(R u96 Z1556 96),Z5551,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2273 112),(R Z6887 u82 82),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3324,(R (R Z7320 u21 21) u85 85),Z3324,Z3324⟩⟩,⟨⟨Z745,Z4570,Z745,Z745⟩,⟨Z1765,Z5786,Z1765,Z1765⟩,⟨(R u113 Z2516 113),(R Z7040 u74 74),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3616,(R (R (R Z7430 u21 21) u85 85) u119 119),Z3616,Z3616⟩⟩,⟨⟨(R Z1145 u85 85),Z4962,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1943,Z6112,Z1943,Z1943⟩,⟨(R Z2810 u51 51),Z7138,(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3830,(R Z7550 u82 82),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z348 u67 67),Z4142,(R (R Z7668 u21 21) u85 85),(R Z348 u67 67)⟩,⟨(R u32 Z1414 32),Z5411,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2164,(R Z6512 u89 89),Z2164,Z2164⟩,⟨Z3151,(R Z7255 u74 74),Z3151,Z3151⟩⟩,⟨⟨(R u68 Z600 68),Z4390,(R Z7808 u119 119),(R u68 Z600 68)⟩,⟨(R u32 Z1581 32),Z5583,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2313,(R Z6914 u74 74),Z2313,Z2313⟩,⟨Z3399,(R (R Z7340 u21 21) u85 85),Z3399,Z3399⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4634,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1821,Z5828,Z1821,Z1821⟩,⟨(R (R Z2650 u50 50) u51 51),Z7059,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3665,(R Z7495 u82 82),Z3665,Z3665⟩⟩,⟨⟨Z1201,Z5100,Z1201,Z1201⟩,⟨(R Z1974 u110 110),(R (R Z6180 u74 74) u82 82),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2891 u119 119),(R Z7175 u74 74),(R Z2891 u119 119),(R Z2891 u119 119)⟩,⟨Z3863,(R (R Z7570 u21 21) u85 85),Z3863,Z3863⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41033 ok41033)
