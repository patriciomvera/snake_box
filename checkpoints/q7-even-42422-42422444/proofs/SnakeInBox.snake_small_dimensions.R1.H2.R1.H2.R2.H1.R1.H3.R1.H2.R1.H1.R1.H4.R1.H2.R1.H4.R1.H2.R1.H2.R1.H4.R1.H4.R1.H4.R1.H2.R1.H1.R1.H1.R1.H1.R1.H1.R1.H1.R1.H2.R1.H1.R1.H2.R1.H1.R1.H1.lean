import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s36489 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3441023) (lf 9002920943954426413126) (lf 286731)) (node (lf 128104984289417) (lf 7896026202248525037592) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912858300559) (lf 15570313320) (lf 114912858300559) (lf 114912858300559)) (node (lf 136905641107641) (lf 15838576660) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 927837190414786698) (lf 1143997876692082712) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1482805) (lf 7896044219945569435678) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 7305550239107557474312) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105593) (lf 82471291338774) (lf 2105593) (lf 2105593))) (node (node (lf 7969822190145161576584) (lf 837764093187670060) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 138001528610971) (lf 8043708259921224646714) (lf 138001528610971) (lf 138001528610971)) (node (lf 14967038159) (lf 9224263824355973709832) (lf 14967038159) (lf 14967038159)) (node (lf 3490079) (lf 9224434971037418749978) (lf 3490079) (lf 3490079))) (node (node (lf 8191210140627843104918) (lf 1117005968225271886) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 2105535) (lf 1062938032275816462) (lf 2105535) (lf 2105535)) (node (lf 16175177901) (lf 84671925010446) (lf 16175177901) (lf 16175177901)) (node (lf 3227987) (lf 945847189132427302) (lf 3227987) (lf 3227987)))) (node (node (node (lf 92369178460297) (lf 774698303698001936) (lf 1062960570653573194) (lf 92369178460297)) (node (lf 103915460010125) (lf 9371657643955939688476) (lf 103915460010125) (lf 103915460010125)) (node (lf 7583965263) (lf 127554154201138) (lf 7583965263) (lf 7583965263)) (node (lf 140204713140459) (lf 1098989367538040852) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 114908697043081) (lf 963856087936163868) (lf 114908697043081) (lf 114908697043081)) (node (lf 1098981675520925860) (lf 8855211866882985787432) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 2040025) (lf 1125974681820758024) (lf 2040025) (lf 2040025)) (node (lf 3514795) (lf 945838393039405078) (lf 3514795) (lf 3514795))) (node (node (lf 120407194837147) (lf 963865988708352046) (lf 120407194837147) (lf 120407194837147)) (node (lf 8389107757) (lf 9150666042126304673878) (lf 8389107757) (lf 8389107757)) (node (lf 1826977) (lf 6124994649384040972300) (lf 1826977) (lf 1826977)) (node (lf 3391789) (lf 11006820388) (lf 3391789) (lf 3391789))) (node (node (lf 1351843) (lf 1135039055815114819) (lf 1351843) (lf 1351843)) (node (lf 47834058006599) (lf 10805493780) (lf 47834058006599) (lf 47834058006599)) (node (lf 139653681889454) (lf 891790796242960398) (lf 139653681889454) (lf 139653681889454)) (node (lf 3162467) (lf 129755660517446) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13624270987) (lf 981874338628845584) (lf 13624270987) (lf 13624270987)) (node (lf 11879702671) (lf 8855274910680699322396) (lf 11879702671) (lf 11879702671)) (node (lf 14698602707) (lf 1157540566511796298) (lf 14698602707) (lf 14698602707)) (node (lf 68727732084845) (lf 7453223278585886048278) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1237015) (lf 819744752982736926) (lf 1237015) (lf 1237015)) (node (lf 104465954168982) (lf 9371756731943835041836) (lf 104465954168982) (lf 104465954168982)) (node (lf 122610245066955) (lf 693629117324804104) (lf 122610245066955) (lf 122610245066955)) (node (lf 3408145) (lf 7748380193164053757978) (lf 3408145) (lf 3408145))) (node (node (lf 51129237069845) (lf 100066497462326) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228341791) (lf 141296371138568) (lf 4228341791) (lf 4228341791)) (node (lf 66528037642281) (lf 9002758782482003574796) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506491) (lf 909817292601770020) (lf 3506491) (lf 3506491))) (node (node (lf 1324083581899038754) (lf 8043492064049366286352) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 58829979639883) (lf 891797397272313882) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007157) (lf 738672804676943892) (lf 2007157) (lf 2007157)) (node (lf 3482023) (lf 134155988795496) (lf 3482023) (lf 3482023)))) (node (node (node (lf 43432789811215) (lf 819744752580083736) (lf 43432789811215) (lf 43432789811215)) (node (lf 7583703057) (lf 6862963501421172195358) (lf 7583703057) (lf 7583703057)) (node (lf 65427317907539) (lf 1157562559026380908) (lf 65427317907539) (lf 65427317907539)) (node (lf 2089087) (lf 9224119716864478986262) (lf 2089087) (lf 2089087))) (node (node (lf 118209782210711) (lf 837761900606865448) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639129) (lf 8043618181331607306286) (lf 12416639129) (lf 12416639129)) (node (lf 8389369885) (lf 108860778528776) (lf 8389369885) (lf 8389369885)) (node (lf 3424537) (lf 1098962979258777626) (lf 3424537) (lf 3424537))) (node (node (lf 52228882915343) (lf 1135009371618508858) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325167) (lf 909815644810723340) (lf 17114325167) (lf 17114325167)) (node (lf 1941739) (lf 9002920912068589207564) (lf 1941739) (lf 1941739)) (node (lf 3408201) (lf 127554489745446) (lf 3408201) (lf 3408201))) (node (node (lf 57727649128457) (lf 6715317487938654404632) (lf 57727649128457) (lf 57727649128457)) (node (lf 14027415693) (lf 141298384650278) (lf 14027415693) (lf 14027415693)) (node (lf 69827109511255) (lf 84670314397716) (lf 69827109511255) (lf 69827109511255)) (node (lf 3473785) (lf 1044946171204288562) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1335443) (lf 94568939282476) (lf 9224317901636362715206) (lf 1335443)) (node (lf 8560081976655523119240) (lf 7896134288639582126104) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13893198023) (lf 17248911468) (lf 13893198023) (lf 13893198023)) (node (lf 1153058410180837560) (lf 108856349179924) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 9346855575561) (lf 774708756574732316) (lf 9346855575561) (lf 9346855575561)) (node (lf 29140480991253) (lf 9297996769550045495326) (lf 29140480991253) (lf 29140480991253)) (node (lf 999917878962176150) (lf 639585921796259848) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3219847) (lf 8560181045397803286550) (lf 3219847) (lf 3219847))) (node (node (lf 32437673631771) (lf 981879282807103532) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126004373065261210) (lf 9371927876426256826426) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14966972575) (lf 9002920909869565952008) (lf 14966972575) (lf 14966972575)) (node (lf 3227941) (lf 91270471270436) (lf 3227941) (lf 3227941))) (node (node (lf 270367) (lf 981902377450422358) (lf 270367) (lf 270367)) (node (lf 2105533) (lf 1157562552718147598) (lf 2105533) (lf 2105533)) (node (lf 16175161519) (lf 693632415859687438) (lf 16175161519) (lf 16175161519)) (node (lf 3359063) (lf 1125991174495977510) (lf 3359063) (lf 3359063)))) (node (node (node (lf 92369178460297) (lf 810737552788455440) (lf 92369178460297) (lf 92369178460297)) (node (lf 846773498580074636) (lf 6862963500321660567580) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7583965201) (lf 17247944754) (lf 7583965201) (lf 7583965201)) (node (lf 139105067163867) (lf 1099008059235991572) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 7674638256168252850316) (lf 1080949679992627228) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 65424767508503) (lf 9298239969427482083368) (lf 65424767508503) (lf 65424767508503)) (node (lf 51133398278171) (lf 675614714251886600) (lf 51133398278171) (lf 51133398278171)) (node (lf 3211529) (lf 1098960780370280470) (lf 3211529) (lf 3211529))) (node (node (lf 120407194820755) (lf 819754092724666420) (lf 120407194820755) (lf 120407194820755)) (node (lf 12685107357) (lf 9298276025712291807322) (lf 12685107357) (lf 12685107357)) (node (lf 2105553) (lf 7453160222693544607756) (lf 2105553) (lf 2105553)) (node (lf 3457327) (lf 1044925280483164196) (lf 3457327) (lf 3457327))) (node (node (lf 10773132750418941878306) (lf 1135043453861691459) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 14362984647) (lf 10067386390) (lf 14362984647) (lf 14362984647)) (node (lf 111225898279994892218925104) (lf 78073244827662) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3309923) (lf 115462277578826) (lf 3309923) (lf 3309923)))) (node (node (node (lf 24740957888523) (lf 1116982327450206224) (lf 24740957888523) (lf 24740957888523)) (node (lf 12819226767) (lf 981870486714122268) (lf 12819226767) (lf 12819226767)) (node (lf 14698569875) (lf 111061479899210) (lf 14698569875) (lf 14698569875)) (node (lf 114852675792889672658419772) (lf 9002749780780306956310) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 47832447049751) (lf 927831144039825438) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655861) (lf 9297996777246626889772) (lf 3825655861) (lf 3825655861)) (node (lf 122610245001371) (lf 738665109035188232) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522833) (lf 108861986488346) (lf 3522833) (lf 3522833))) (node (node (lf 85837127663781805736280076) (lf 1080963977066709046) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8523341879) (lf 909815644542287880) (lf 8523341879) (lf 8523341879)) (node (lf 1621357445551554600) (lf 115458116829196) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3408193) (lf 9002956954059747770404) (lf 3408193) (lf 3408193))) (node (node (lf 819750800968704162) (lf 774698305577123856) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 12175328519692063694914) (lf 88521021767706) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 204517216788532) (lf 891795194289242132) (lf 204517216788532) (lf 204517216788532)) (node (lf 3277173) (lf 15838658668) (lf 3277173) (lf 3277173)))) (node (node (node (lf 9961448981879765196810) (lf 83567716098072) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 16174686383) (lf 783713201413275678) (lf 16174686383) (lf 16174686383)) (node (lf 65427317907527) (lf 6051162634893771505672) (lf 65427317907527) (lf 65427317907527)) (node (lf 14093889002893308837950) (lf 115458787917846) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 963870386419859607) (lf 963862690173468712) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16711622837) (lf 9372026949020989390894) (lf 16711622837) (lf 16711622837)) (node (lf 8523604059) (lf 129751499767816) (lf 8523604059) (lf 8523604059)) (node (lf 3244315) (lf 7748524308352129875994) (lf 3244315) (lf 3244315))) (node (node (lf 86441664369572614550798358) (lf 117658683621448) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 516153) (lf 1062938032141598732) (lf 516153) (lf 516153)) (node (lf 1925323) (lf 891790796242714638) (lf 1925323) (lf 1925323)) (node (lf 3162443) (lf 137450094542886) (lf 3162443) (lf 3162443))) (node (node (lf 97318121824421) (lf 6641539518842936737816) (lf 97318121824421) (lf 97318121824421)) (node (lf 1941713) (lf 2105394) (lf 1941713) (lf 1941713)) (node (lf 1684415537923154006) (lf 891802890870751252) (lf 1684415537923154006) (lf 1684415537923154006)) (node (lf 3219847) (lf 1098993765584617522) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 40133852274697) (lf 684626312694005776) (lf 8560235117180634153034) (lf 40133852274697)) (node (lf 1417261) (lf 6641539521041959993372) (lf 1417261) (lf 1417261)) (node (lf 13893197967) (lf 966689) (lf 13893197967) (lf 13893197967)) (node (lf 69827377979483) (lf 909835981346619412) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 82209907356971112272592904) (lf 810737553593761820) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 93091568025198314593337380) (lf 7896134291938117009438) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8120901719) (lf 747672307484491784) (lf 8120901719) (lf 8120901719)) (node (lf 3285391) (lf 9224263832052555104278) (lf 3285391) (lf 3285391))) (node (node (lf 32437673615371) (lf 1144008874291871788) (lf 32437673615371) (lf 32437673615371)) (node (lf 4094124085) (lf 1080977167783411784) (lf 4094124085) (lf 4094124085)) (node (lf 778321) (lf 1044909888260341768) (lf 778321) (lf 778321)) (node (lf 3162407) (lf 747687706016137252) (lf 3162407) (lf 3162407))) (node (node (lf 1319071) (lf 1144031964036055126) (lf 1319071) (lf 1319071)) (node (lf 1450145) (lf 10804936724) (lf 1450145) (lf 1450145)) (node (lf 17114685647) (lf 108861181181966) (lf 17114685647) (lf 17114685647)) (node (lf 3318163) (lf 15570108466) (lf 3318163) (lf 3318163)))) (node (node (node (lf 5033271307) (lf 79169669324816) (lf 5033271307) (lf 5033271307)) (node (lf 1062952877763625100) (lf 8043564128240474112028) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1974481) (lf 1157536168196784198) (lf 1974481) (lf 1974481)) (node (lf 138004481663163) (lf 693636809342795798) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 14161207443) (lf 1144003926019784732) (lf 14161207443) (lf 14161207443)) (node (lf 65424633258023) (lf 6715425585324827770924) (lf 65424633258023) (lf 65424633258023)) (node (lf 52232909840411) (lf 8707538817509052563464) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178765) (lf 7453223280784909303834) (lf 3178765) (lf 3178765))) (node (node (lf 8043492070650799079562) (lf 927840490224205876) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16980091061) (lf 9372081028500401651824) (lf 16980091061) (lf 16980091061)) (node (lf 876579) (lf 84671790792716) (lf 876579) (lf 876579)) (node (lf 3277107) (lf 7748524313849688014884) (lf 3277107) (lf 3277107))) (node (node (lf 99517413531813) (lf 8043465042451602014224) (lf 99517413531813) (lf 99517413531813)) (node (lf 48933166964745) (lf 909815645481811990) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175145169) (lf 891790799464349710) (lf 16175145169) (lf 16175145169)) (node (lf 3342697) (lf 13556957258) (lf 3342697) (lf 3342697)))) (node (node (node (lf 95118293082253) (lf 1134986279256612880) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719401) (lf 8855419025868775440412) (lf 3288719401) (lf 3288719401)) (node (lf 1777875) (lf 1157554860700041298) (lf 1777875) (lf 1777875)) (node (lf 139105067245805) (lf 747680004871340054) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 87421443301523) (lf 1080953531370700830) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825639465) (lf 1080958476085690412) (lf 3825639465) (lf 3825639465)) (node (lf 138003407790235) (lf 9002749773083725561864) (lf 138003407790235) (lf 138003407790235)) (node (lf 3326229) (lf 129752707727386) (lf 3326229) (lf 3326229))) (node (node (lf 103364831715482) (lf 102265520717882) (lf 103364831715482) (lf 103364831715482)) (node (lf 12819325111) (lf 1098966828892192776) (lf 12819325111) (lf 12819325111)) (node (lf 136355549880488) (lf 9396207628) (lf 136355549880488) (lf 136355549880488)) (node (lf 3522881) (lf 9003074047650059616292) (lf 3522881) (lf 3522881))) (node (node (lf 1384489) (lf 9150359758868735950864) (lf 1384489) (lf 1384489)) (node (lf 99740291233317385788735498) (lf 17248321572) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980549875) (lf 1098960780235292692) (lf 16980549875) (lf 16980549875)) (node (lf 3252619) (lf 16778215542) (lf 3252619) (lf 3252619)))) (node (node (node (lf 87420906365067) (lf 981874339165716504) (lf 87420906365067) (lf 87420906365067)) (node (lf 11879653521) (lf 7896017198347805163550) (lf 11879653521) (lf 11879653521)) (node (lf 103366625961301253300994070) (lf 8559919828922833928200) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153061709118423230) (lf 10067296278) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 84628054252200188107210772) (lf 1116985077504344104) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9150418326558640242840) (lf 9372026952319524274228) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 6376054815) (lf 891787497708077064) (lf 6376054815) (lf 6376054815)) (node (lf 3391773) (lf 9224263834251578359834) (lf 3391773) (lf 3391773))) (node (node (lf 105014032031895) (lf 136350381572168) (lf 105014032031895) (lf 105014032031895)) (node (lf 466993) (lf 725164211931660302) (lf 466993) (lf 466993)) (node (lf 68727060930605) (lf 82472901722126) (lf 68727060930605) (lf 68727060930605)) (node (lf 3293515) (lf 1062940778772709414) (lf 3293515) (lf 3293515))) (node (node (lf 97318121824393) (lf 8043492068447412797464) (lf 97318121824393) (lf 97318121824393)) (node (lf 129756332376204) (lf 13556596769) (lf 129756332376204) (lf 129756332376204)) (node (lf 66528440393833) (lf 945847186716147732) (lf 66528440393833) (lf 66528440393833)) (node (lf 3416479) (lf 1126027458379579442) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1188989885655154697) (lf 734173610343907344) (lf 9003056054142271029322) (lf 1188989885655154697)) (node (lf 90673421238059478307602444) (lf 8043492070646436053020) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14966972559) (lf 16778272890) (lf 14966972559) (lf 14966972559)) (node (lf 69827243630651) (lf 108859570569236) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 79724190736521) (lf 837755297094647836) (lf 79724190736521) (lf 79724190736521)) (node (lf 1098981675520925860) (lf 9298140884738121613342) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8120901657) (lf 945830694041583624) (lf 8120901657) (lf 8120901657)) (node (lf 3350935) (lf 9002920917566147346454) (lf 3350935) (lf 3350935))) (node (node (lf 10404224882845128286218) (lf 837765199141748782) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4094074925) (lf 1144046255204073544) (lf 4094074925) (lf 4094074925)) (node (lf 106390194915959185433296928) (lf 747674506507747340) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3326247) (lf 115459727441956) (lf 3326247) (lf 3326247))) (node (node (lf 1335331) (lf 1117024659922944112) (lf 1335331) (lf 1335331)) (node (lf 581699) (lf 141301337702420) (lf 581699) (lf 581699)) (node (lf 139654084772046) (lf 129751902421006) (lf 139654084772046) (lf 139654084772046)) (node (lf 3473761) (lf 16778215474) (lf 3473761) (lf 3473761)))) (node (node (node (lf 9597722763) (lf 927831143100301328) (lf 9597722763) (lf 9597722763)) (node (lf 1360121175547961358) (lf 8043600157037493141532) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 1522266157846519874) (lf 1157554859894734918) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 9372081034554964132026) (lf 6125057705276382412822) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1243022086335823893) (lf 783713199668355102) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 101717107859607) (lf 7896017206044386557996) (lf 101717107859607) (lf 101717107859607)) (node (lf 67626072629275) (lf 693629112761401352) (lf 67626072629275) (lf 67626072629275)) (node (lf 3162383) (lf 91269800181786) (lf 3162383) (lf 3162383))) (node (node (lf 8043618172539877081226) (lf 1116991674574110772) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9298010295745849426076) (lf 137449759055994) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1990819) (lf 8707601870102859120652) (lf 1990819) (lf 1990819)) (node (lf 3359031) (lf 7748542328248197529636) (lf 3359031) (lf 3359031))) (node (node (lf 98967590576290) (lf 6862900443329807499280) (lf 98967590576290) (lf 98967590576290)) (node (lf 12101532535098123534344) (lf 10335035418) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16846332147) (lf 9002920913168100835342) (lf 16846332147) (lf 16846332147)) (node (lf 3375473) (lf 134154512400466) (lf 3375473) (lf 3375473)))) (node (node (node (lf 774704907479523466) (lf 756694357796782104) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3288702993) (lf 9372026939125384740892) (lf 3288702993) (lf 3288702993)) (node (lf 16376332498) (lf 1157559260491448428) (lf 16376332498) (lf 16376332498)) (node (lf 1153060609606975724) (lf 8560036930209727168534) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 118208171548823) (lf 774711505823563816) (lf 118208171548823) (lf 118208171548823)) (node (lf 8120639529) (lf 9298140892434703007788) (lf 8120639529) (lf 8120639529)) (node (lf 1126021967331803290) (lf 8560036922513145774088) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3293463) (lf 891797393312727066) (lf 3293463) (lf 3293463))) (node (node (lf 17044242358287) (lf 981886979388497978) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819292335) (lf 9395511308) (lf 12819292335) (lf 12819292335)) (node (lf 1925227) (lf 9002902897670079692812) (lf 1925227) (lf 1925227)) (node (lf 3227975) (lf 11140481062) (lf 3227975) (lf 3227975))) (node (node (lf 57727112241189) (lf 8043618164838932889616) (lf 57727112241189) (lf 57727112241189)) (node (lf 14698504331) (lf 1098968479837356068) (lf 14698504331) (lf 14698504331)) (node (lf 139104933028021) (lf 945840589646282772) (lf 139104933028021) (lf 139104933028021)) (node (lf 3375481) (lf 1062958370958917682) (lf 3375481) (lf 3375481)))) (node (node (node (lf 113811198713999) (lf 1116976278525206552) (lf 113811198713999) (lf 113811198713999)) (node (lf 32439284441139) (lf 7896026205547059920926) (lf 32439284441139) (lf 32439284441139)) (node (lf 119311441748119) (lf 6051171642093026263048) (lf 119311441748119) (lf 119311441748119)) (node (lf 1056889) (lf 945838390623223830) (lf 1056889) (lf 1056889))) (node (node (lf 119309428007063) (lf 1144006675268616232) (lf 119309428007063) (lf 119309428007063)) (node (lf 11585104751533025091634) (lf 9150548930943806783542) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14967070935) (lf 1098953083654127624) (lf 14967070935) (lf 14967070935)) (node (lf 3359007) (lf 9003056027753991962650) (lf 3359007) (lf 3359007))) (node (node (lf 122608365592731) (lf 139648916504648) (lf 122608365592731) (lf 122608365592731)) (node (lf 1564861) (lf 891801246435426318) (lf 1564861) (lf 1564861)) (node (lf 16980484331) (lf 8559964868217642598414) (lf 16980484331) (lf 16980484331)) (node (lf 3457359) (lf 891803993603883046) (lf 3457359) (lf 3457359))) (node (node (lf 128104447402121) (lf 8043555118842196099096) (lf 128104447402121) (lf 128104447402121)) (node (lf 52232104501263) (lf 14093533217) (lf 52232104501263) (lf 52232104501263)) (node (lf 113643749955258445145505848) (lf 13288128532) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 3539325) (lf 137447141720114) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 141841429446666) (lf 3473791) (lf 909835984299442246) (lf 141841429446666)) (node (lf 128105521160329) (lf 9150404799263056248856) (lf 128105521160329) (lf 128105521160329)) (node (lf 14027448519) (lf 17248878696) (lf 14027448519) (lf 14027448519)) (node (lf 136904835801273) (lf 16375513108) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 927837191354318991) (lf 734173611149213724) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 31339638579237) (lf 8043618172535514284062) (lf 31339638579237) (lf 31339638579237)) (node (lf 122609976533143) (lf 7748272096877392019464) (lf 122609976533143) (lf 122609976533143)) (node (lf 2105585) (lf 1125982378402398230) (lf 2105585) (lf 2105585))) (node (node (lf 972878685320454280) (lf 94568939323436) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 104466222637210) (lf 8855419042361449857082) (lf 104466222637210) (lf 104466222637210)) (node (lf 17114587351) (lf 7748542312855034740744) (lf 17114587351) (lf 17114587351)) (node (lf 3522847) (lf 1098962979393536026) (lf 3522847) (lf 3522847))) (node (node (lf 8191210140627843104910) (lf 1135020366734786638) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1548473) (lf 1098966829294845966) (lf 1548473) (lf 1548473)) (node (lf 16980484269) (lf 7305604285601620901902) (lf 16980484269) (lf 16980484269)) (node (lf 3277139) (lf 9224317884044176670758) (lf 3277139) (lf 3277139)))) (node (node (node (lf 10201727113) (lf 774708755769425936) (lf 1126010965705277514) (lf 10201727113)) (node (lf 130304812884133) (lf 6862945485923151052828) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436465169) (lf 141303082745906) (lf 5436465169) (lf 5436465169)) (node (lf 140204713140443) (lf 111058593857556) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 114910844559497) (lf 981874339434151964) (lf 114910844559497) (lf 114910844559497)) (node (lf 1499191) (lf 8043618178033072422952) (lf 1499191) (lf 1499191)) (node (lf 1777817) (lf 6051207670890045292552) (lf 1777817) (lf 1777817)) (node (lf 3547567) (lf 8707908120375079010326) (lf 3547567) (lf 3547567))) (node (node (lf 102814874558611) (lf 981880387217866798) (lf 102814874558611) (lf 102814874558611)) (node (lf 8389107741) (lf 9372026971011221946454) (lf 8389107741) (lf 8389107741)) (node (lf 1777873) (lf 82472767504396) (lf 1777873) (lf 1777873)) (node (lf 3457325) (lf 137449960325156) (lf 3457325) (lf 3457325))) (node (node (lf 1368227) (lf 1144046257687216240) (lf 1368227) (lf 1368227)) (node (lf 1468216364308684866) (lf 137449758998548) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1974385) (lf 945833992576712718) (lf 1974385) (lf 1974385)) (node (lf 3195235) (lf 134153707094086) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13624369291) (lf 981863889644314640) (lf 13624369291) (lf 13624369291)) (node (lf 105015105872015) (lf 9150422815860589019164) (lf 105015105872015) (lf 105015105872015)) (node (lf 16309215443) (lf 1044946175029739594) (lf 16309215443) (lf 16309215443)) (node (lf 68727329366109) (lf 7748371183765775745046) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 30238650343447) (lf 837759151492251678) (lf 30238650343447) (lf 30238650343447)) (node (lf 101167352037526) (lf 837764093523214380) (lf 101167352037526) (lf 101167352037526)) (node (lf 138003676356819) (lf 9224065665972369047560) (lf 138003676356819) (lf 138003676356819)) (node (lf 3440913) (lf 747682208457998362) (lf 3440913) (lf 3440913))) (node (node (lf 33537051025421) (lf 927841589735833654) (lf 33537051025421) (lf 33537051025421)) (node (lf 8523341883) (lf 10805641224) (lf 8523341883) (lf 8523341883)) (node (lf 62129453998121) (lf 9395650572) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522875) (lf 9224281854147646013476) (lf 3522875) (lf 3522875))) (node (node (lf 1324087979945549858) (lf 8855193839290336739344) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 50033081278475) (lf 909815645750247450) (lf 50033081278475) (lf 50033081278475)) (node (lf 68727597867061) (lf 747680004065902612) (lf 68727597867061) (lf 68727597867061)) (node (lf 3506545) (lf 15570223208) (lf 3506545) (lf 3506545)))) (node (node (node (lf 43433863553039) (lf 819738699561877528) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879702701) (lf 7895981169550786134046) (lf 11879702701) (lf 11879702701)) (node (lf 65426781003847) (lf 141303619698804) (lf 65426781003847) (lf 65426781003847)) (node (lf 14093889002893577470046) (lf 10066739222) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 819742003801809042) (lf 92369916067880) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 16711622839) (lf 9297996778346138517550) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 111059801817096) (lf 1826911) (lf 1826911)) (node (lf 3473689) (lf 84670314594330) (lf 3473689) (lf 3473689))) (node (node (lf 52231030431771) (lf 1135009369000796218) (lf 52231030431771) (lf 52231030431771)) (node (lf 17114325151) (lf 945844441829752844) (lf 17114325151) (lf 17114325151)) (node (lf 16846266603) (lf 909804098462236684) (lf 16846266603) (lf 16846266603)) (node (lf 3424585) (lf 129753513033766) (lf 3424585) (lf 3424585))) (node (node (lf 89464347826477860678582308) (lf 6862891440528599253016) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1941707) (lf 1157554857747251238) (lf 1941707) (lf 1941707)) (node (lf 69827109511223) (lf 1125984577425457172) (lf 69827109511223) (lf 69827109511223)) (node (lf 3506553) (lf 111058593857586) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 10872832138) (lf 98966985793588) (lf 8707908146763358076998) (lf 10872832138)) (node (lf 8560118005452542083208) (lf 9372026936926361485336) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 113813078204559) (lf 16375881844) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153058409375531192) (lf 115454224252948) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 26939175854093) (lf 774704902311346204) (lf 26939175854093) (lf 26939175854093)) (node (lf 64324987412517) (lf 9371783745845017919518) (lf 64324987412517) (lf 64324987412517)) (node (lf 999917878962077846) (lf 675614712372822024) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3227907) (lf 8707754997987748134934) (lf 3227907) (lf 3227907))) (node (node (lf 50029859676187) (lf 1080958479508570156) (lf 50029859676187) (lf 50029859676187)) (node (lf 137451571470490) (lf 9298239979323086733370) (lf 137451571470490) (lf 137451571470490)) (node (lf 17114587295) (lf 909801899438981128) (lf 17114587295) (lf 17114587295)) (node (lf 3260709) (lf 747687701452734500) (lf 3260709) (lf 3260709))) (node (node (lf 270365) (lf 1080981569252753494) (lf 270365) (lf 270365)) (node (lf 1515697) (lf 270356) (lf 1515697) (lf 1515697)) (node (lf 17114734799) (lf 90169483231246) (lf 17114734799) (lf 17114734799)) (node (lf 3424599) (lf 13288128562) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1138699) (lf 819744752043212816) (lf 1138699) (lf 1138699)) (node (lf 1062952877965025444) (lf 8043555121041219354652) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1712335) (lf 909835981346619425) (lf 1712335) (lf 1712335)) (node (lf 140204578857179) (lf 137447141720084) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 7674638256168252850312) (lf 1116982328255512604) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 34638307680295) (lf 9372026945722454507560) (lf 34638307680295) (lf 34638307680295)) (node (lf 67626206978123) (lf 7305586267904576503816) (lf 67626206978123) (lf 67626206978123)) (node (lf 3227913) (lf 1125982378402955286) (lf 3227913) (lf 3227913))) (node (node (lf 120407194820747) (lf 837768497676632116) (lf 120407194820747) (lf 120407194820747)) (node (lf 16980091067) (lf 9372063002007264231514) (lf 16980091067) (lf 16980091067)) (node (lf 1712289) (lf 8707538819708075819020) (lf 1712289) (lf 1712289)) (node (lf 3506479) (lf 1062939679261081636) (lf 3506479) (lf 3506479))) (node (node (lf 1315075283132653602) (lf 1144050655733727352) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 1687751) (lf 17248206870) (lf 1687751) (lf 1687751)) (node (lf 16175177961) (lf 1125977980355887118) (lf 16175177961) (lf 16175177961)) (node (lf 3342691) (lf 127556905664586) (lf 3342691) (lf 3342691)))) (node (node (node (lf 24740957921293) (lf 1116971880478695440) (lf 24740957921293) (lf 24740957921293)) (node (lf 855780697969049742) (lf 8043708243428550230044) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16309182611) (lf 141300801126474) (lf 16309182611) (lf 16309182611)) (node (lf 114852675792889672658288700) (lf 738672810179985430) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1252030385236410391) (lf 927828389891956766) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 3825655849) (lf 9371783753541599313964) (lf 3825655849) (lf 3825655849)) (node (lf 138003407855819) (lf 7305649318299359805448) (lf 138003407855819) (lf 138003407855819)) (node (lf 3178773) (lf 111061009776666) (lf 3178773) (lf 3178773))) (node (node (lf 85837127663781805736230924) (lf 1116992774085738550) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4228243487) (lf 945844441561317384) (lf 4228243487) (lf 4228243487)) (node (lf 1621361843598065704) (lf 127552744914956) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3440961) (lf 945846089620799524) (lf 3440961) (lf 3440961))) (node (node (lf 95668787273890) (lf 7895981161854204739600) (lf 95668787273890) (lf 95668787273890)) (node (lf 12175256455500754599946) (lf 141297579900954) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 204517485223988) (lf 909809593067159572) (lf 204517485223988) (lf 204517485223988)) (node (lf 3309941) (lf 137454792163436) (lf 3309941) (lf 3309941)))) (node (node (node (lf 9961593097067841052682) (lf 927831143637172248) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 11879686313) (lf 8043564129339985739806) (lf 11879686313) (lf 11879686313)) (node (lf 65427317907479) (lf 6124949611188743929864) (lf 65427317907479) (lf 65427317907479)) (node (lf 17114816735) (lf 127553416003606) (lf 17114816735) (lf 17114816735))) (node (node (lf 963870386419851410) (lf 981877088682983464) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12416524441) (lf 7896026217641687826484) (lf 12416524441) (lf 12416524441)) (node (lf 6376087583) (lf 134149546344456) (lf 6376087583) (lf 6376087583)) (node (lf 3277083) (lf 8560181047596826542106) (lf 3277083) (lf 3277083))) (node (node (lf 86441664369572614550798350) (lf 119857706909768) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 516145) (lf 88520082243596) (lf 516145) (lf 516145)) (node (lf 16846250187) (lf 909805195020632078) (lf 16846250187) (lf 16846250187)) (node (lf 3195211) (lf 891803990382493734) (lf 3195211) (lf 3195211))) (node (node (lf 101716168335525) (lf 6862900447727854010392) (lf 101716168335525) (lf 101716168335525)) (node (lf 1712269) (lf 13288128545) (lf 1712269) (lf 1712269)) (node (lf 1684412239320891446) (lf 945846087204503572) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 3342715) (lf 115456640434226) (lf 3342715) (lf 3342715))))) (node (node (node (node (lf 40134926016521) (lf 734172510832263184) (lf 9002956974950468698186) (lf 40134926016521)) (node (lf 59926403915789) (lf 6862900449926877265948) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966972615) (lf 1319030) (lf 14966972615) (lf 14966972615)) (node (lf 69827377979451) (lf 945864778902454292) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 82209907429036952849072140) (lf 819744752848519196) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 134702591025317) (lf 8043708244528061857822) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973401625) (lf 9126969352) (lf 5973401625) (lf 5973401625)) (node (lf 3293443) (lf 7748542320551616135190) (lf 3293443) (lf 3293443))) (node (node (lf 50029859659787) (lf 1144008871808360492) (lf 50029859659787) (lf 50029859659787)) (node (lf 4094124077) (lf 1135026961187029064) (lf 4094124077) (lf 4094124077)) (node (lf 761945) (lf 6051171644292049518604) (lf 761945) (lf 761945)) (node (lf 3211559) (lf 11006263332) (lf 3211559) (lf 3211559))) (node (node (lf 1319069) (lf 1080983764853276707) (lf 1319069) (lf 1319069)) (node (lf 2105521) (lf 108862456250388) (lf 2105521) (lf 2105521)) (node (lf 17114685615) (lf 111060204470286) (lf 17114685615) (lf 17114685615)) (node (lf 3375457) (lf 15838576690) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1812062219) (lf 89619861930000) (lf 1812062219) (lf 1812062219)) (node (lf 8707709976289488437388) (lf 6862999529118679597084) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712273) (lf 945864784204152902) (lf 1712273) (lf 1712273)) (node (lf 9372081034555501134042) (lf 7305604289999667413014) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 14161240211) (lf 756694358199435294) (lf 14161240211) (lf 14161240211)) (node (lf 65424633258007) (lf 6862999537914772619308) (lf 65424633258007) (lf 65424633258007)) (node (lf 67626072694859) (lf 9002686722688942260232) (lf 67626072694859) (lf 67626072694859)) (node (lf 3244301) (lf 7748371185964799000602) (lf 3244301) (lf 3244301))) (node (node (lf 8043618172539944263826) (lf 963869287243235380) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 12684992669) (lf 9372081032898448162936) (lf 12684992669) (lf 12684992669)) (node (lf 194620672196642) (lf 693631311784656908) (lf 194620672196642) (lf 194620672196642)) (node (lf 3309875) (lf 8560181053094384680996) (lf 3309875) (lf 3309875))) (node (node (lf 810742502202319010) (lf 5829873768000938803216) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 57729259986953) (lf 1157552657650221078) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175145137) (lf 9224263827654508593166) (lf 16175145137) (lf 16175145137)) (node (lf 3178861) (lf 137452510462026) (lf 3178861) (lf 3178861)))) (node (node (node (lf 10537279629) (lf 1144003925214478352) (lf 10537279629) (lf 10537279629)) (node (lf 3288719377) (lf 9150566931048665137180) (lf 3288719377) (lf 3288719377)) (node (lf 16443449555) (lf 115459526410322) (lf 16443449555) (lf 16443449555)) (node (lf 139105067245757) (lf 7305658333195195957270) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 100615582834835) (lf 1116982328389730334) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825639449) (lf 1116987273641525292) (lf 3825639449) (lf 3825639449)) (node (lf 1126021967331868874) (lf 738665113598590984) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3162391) (lf 134150754304026) (lf 3162391) (lf 3162391))) (node (node (lf 846764701413228684) (lf 927843788759089210) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12819325103) (lf 1157559253780561928) (lf 12819325103) (lf 12819325103)) (node (lf 16108036264) (lf 137448349712396) (lf 16108036264) (lf 16108036264)) (node (lf 3547567) (lf 1062939679932645412) (lf 3547567) (lf 3547567))) (node (node (lf 26940786663461) (lf 783705504831881232) (lf 26940786663461) (lf 26940786663461)) (node (lf 14698537163) (lf 90170758414372) (lf 14698537163) (lf 14698537163)) (node (lf 139104664576181) (lf 82471291109396) (lf 139104664576181) (lf 139104664576181)) (node (lf 3277175) (lf 909835981346619442) (lf 3277175) (lf 3277175)))) (node (node (node (lf 96216999387275) (lf 981868287690825752) (lf 96216999387275) (lf 96216999387275)) (node (lf 16174686377) (lf 8043591150937750011934) (lf 16174686377) (lf 16174686377)) (node (lf 103367511432038939215151126) (lf 8707493781512778776584) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105473) (lf 137449020801046) (lf 2105473) (lf 2105473))) (node (node (lf 84628054252200188107210760) (lf 1116985074618228776) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1531963) (lf 8043618185729653817398) (lf 1531963) (lf 1531963)) (node (lf 8523604047) (lf 909801896485994504) (lf 8523604047) (lf 8523604047)) (node (lf 3440925) (lf 8707809043382299934746) (lf 3440925) (lf 3440925))) (node (node (lf 122606218076311) (lf 136347495497795) (lf 122606218076311) (lf 122606218076311)) (node (lf 1056825) (lf 9529729038) (lf 1056825) (lf 1056825)) (node (lf 1639378441600868458) (lf 675618012786769934) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3342667) (lf 91267384360998) (lf 3342667) (lf 3342667))) (node (node (lf 128104984289447) (lf 6715371531134182948888) (lf 128104984289447) (lf 128104984289447)) (node (lf 1695823) (lf 13557309514) (lf 1695823) (lf 1695823)) (node (lf 66528440393817) (lf 1044926379994693652) (lf 66528440393817) (lf 66528440393817)) (node (lf 3441021) (lf 1099008059235991602) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1188989886728896521) (lf 711647910458277904) (lf 1044946172144058442) (lf 1188989886728896521)) (node (lf 97318390243469) (lf 8855148809891132719132) (lf 97318390243469) (lf 97318390243469)) (node (lf 8191291231262545068174) (lf 17249026170) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69827243499579) (lf 945866977925742612) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 97316511015053) (lf 89620667236380) (lf 97316511015053) (lf 97316511015053)) (node (lf 134153036562613) (lf 9371927861033094037534) (lf 134153036562613) (lf 134153036562613)) (node (lf 1777879) (lf 1044909887320129544) (lf 1777879) (lf 1777879)) (node (lf 3416479) (lf 909809596020375574) (lf 3416479) (lf 3416479))) (node (node (lf 10404368998033204142090) (lf 95668450951214) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4094074909) (lf 1144052852273938504) (lf 4094074909) (lf 4094074909)) (node (lf 1827033) (lf 9395404812) (lf 1827033) (lf 1827033)) (node (lf 3424553) (lf 127554355527716) (lf 3424553) (lf 3424553))) (node (node (lf 303139) (lf 1117024657037197379) (lf 303139) (lf 303139)) (node (lf 614467) (lf 141302814277652) (lf 614467) (lf 614467)) (node (lf 139654084772014) (lf 134149948997646) (lf 139654084772014) (lf 139654084772014)) (node (lf 3490145) (lf 111063962566726) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10403029131) (lf 927820693310562320) (lf 10403029131) (lf 10403029131)) (node (lf 11142112670088899641358) (lf 837755297430192156) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 185823237136450) (lf 108859570569249) (lf 185823237136450) (lf 185823237136450)) (node (lf 9298289549712696230074) (lf 90170020102166) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 151734483877909) (lf 783715955963707422) (lf 151734483877909) (lf 151734483877909)) (node (lf 105015642742935) (lf 8043591158634331406380) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608357357961242) (lf 7453178234893030866952) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211535) (lf 747682203894595610) (lf 3211535) (lf 3211535))) (node (node (lf 1286173) (lf 1135006073083625524) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 630578723279699976) (lf 1564735) (lf 1564735)) (node (lf 16242262178) (lf 91268860657676) (lf 16242262178) (lf 16242262178)) (node (lf 3359035) (lf 8560199067492894195748) (lf 3359035) (lf 3359035))) (node (node (lf 1368103) (lf 711647910793822224) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877768) (lf 10805788698) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443662547) (lf 9224281842053018107918) (lf 16443662547) (lf 16443662547)) (node (lf 3408241) (lf 14093828178) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1171471) (lf 774708756306296856) (lf 1171471) (lf 1171471)) (node (lf 7583703085) (lf 6862945487022662680606) (lf 7583703085) (lf 7583703085)) (node (lf 1761367) (lf 129753177571436) (lf 1761367) (lf 1761367)) (node (lf 1153060609606975676) (lf 8707610882799672016918) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 118209782161559) (lf 783718705078321192) (lf 118209782161559) (lf 118209782161559)) (node (lf 8120639513) (lf 9150666019036560490540) (lf 8120639513) (lf 8120639513)) (node (lf 1126020317460381850) (lf 9002758780282980319240) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326231) (lf 945840589646479386) (lf 3326231) (lf 3326231))) (node (node (lf 34636696870935) (lf 1080966176089964602) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819292319) (lf 10805673996) (lf 12819292319) (lf 12819292319)) (node (lf 8255283307) (lf 9224263826554996965388) (lf 8255283307) (lf 8255283307)) (node (lf 3260743) (lf 108862791794726) (lf 3260743) (lf 3260743))) (node (node (lf 26940786663433) (lf 927820693310603280) (lf 26940786663433) (lf 26940786663433)) (node (lf 1053962173398212746) (lf 90170758971428) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16712114357) (lf 1044919782924828692) (lf 16712114357) (lf 16712114357)) (node (lf 3408249) (lf 1098987168514752562) (lf 3408249) (lf 3408249)))) (node (node (node (lf 113811198828687) (lf 1134996726496591896) (lf 113811198828687) (lf 113811198828687)) (node (lf 1378131176279400482) (lf 8043600158137004769310) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 119311441649815) (lf 6124958618387998687240) (lf 119311441649815) (lf 119311441649815)) (node (lf 1056881) (lf 1044917583901769750) (lf 1056881) (lf 1056881))) (node (node (lf 828750302635278472) (lf 810742501865848876) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 94905178124558541550665754) (lf 9372026953419035902006) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14967070927) (lf 74774709944328) (lf 14967070927) (lf 14967070927)) (node (lf 3408159) (lf 1044919783864991770) (lf 3408159) (lf 3408159))) (node (node (lf 122606218043535) (lf 963883580894396494) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564857) (lf 909815644944941070) (lf 1564857) (lf 1564857)) (node (lf 139104127639725) (lf 8707538820807587446798) (lf 139104127639725) (lf 139104127639725)) (node (lf 3490127) (lf 7748542329347709157414) (lf 3490127) (lf 3490127))) (node (node (lf 97318121808009) (lf 7600842268271616311320) (lf 97318121808009) (lf 97318121808009)) (node (lf 12322848423588720623630) (lf 14094180434) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 113643749955257345633878072) (lf 13556596756) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (node (lf 3359103) (lf 7748542346939895201862) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 1204363) (lf 3506559) (lf 9224281872839343685702) (lf 1204363)) (node (lf 6789194545579406164104) (lf 9371765728147973521432) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114912858267791) (lf 15838576673) (lf 114912858267791) (lf 114912858267791)) (node (lf 1153058410180968664) (lf 966676) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 927837191354310794) (lf 711654507528044572) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 33538661834789) (lf 8855274911780210950174) (lf 33538661834789) (lf 33538661834789)) (node (lf 999917878962176198) (lf 8559928836122088685576) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3162371) (lf 7453376400973216923670) (lf 3162371) (lf 3162371))) (node (node (lf 1269787) (lf 927836092177694764) (lf 1269787) (lf 1269787)) (node (lf 137451705696443) (lf 9150566947541339553850) (lf 137451705696443) (lf 137451705696443)) (node (lf 14967038111) (lf 8560199052099731406856) (lf 14967038111) (lf 14967038111)) (node (lf 3178789) (lf 9224470999834437779482) (lf 3178789) (lf 3178789))) (node (node (lf 8191210140627843072142) (lf 1135020364117164099) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1548465) (lf 88520216461326) (lf 1548465) (lf 1548465)) (node (lf 1135039063399415980) (lf 8559982882616152113166) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3293523) (lf 1044926380934758438) (lf 3293523) (lf 3293523)))) (node (node (node (lf 11275468937) (lf 783705503086960656) (lf 1126027458379694184) (lf 11275468937)) (node (lf 130303739076749) (lf 8043537106642709839900) (lf 130303739076749) (lf 130303739076749)) (node (lf 7583965257) (lf 134151224066098) (lf 7583965257) (lf 7583965257)) (node (lf 140204713140411) (lf 1126010965704917012) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 6493974569610265067656) (lf 981870486714081308) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 31339772796967) (lf 963862685005971496) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711884953) (lf 6124994647185017716744) (lf 16711884953) (lf 16711884953)) (node (lf 3383707) (lf 1044917584841736214) (lf 3383707) (lf 3383707))) (node (node (lf 120407060603027) (lf 1144009973803499566) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685107381) (lf 9150666044325327929434) (lf 12685107381) (lf 12685107381)) (node (lf 2105561) (lf 675616913275142156) (lf 2105561) (lf 2105561)) (node (lf 3506477) (lf 891802890870865956) (lf 3506477) (lf 3506477))) (node (node (lf 1351717) (lf 1135043453861691427) (lf 1351717) (lf 1351717)) (node (lf 1468220762355195970) (lf 1157516373765963798) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 13577380161132188794928) (lf 1044913185855258638) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3228003) (lf 13288521798) (lf 3228003) (lf 3228003)))) (node (node (node (lf 1155085) (lf 1080953530431176720) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 9297996768450533867548) (lf 12819226791) (lf 12819226791)) (node (lf 14430134419) (lf 1098989370558283850) (lf 14430134419) (lf 14430134419)) (node (lf 68727329366077) (lf 8560027923010472411158) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 47830836387863) (lf 89620801454110) (lf 47830836387863) (lf 47830836387863)) (node (lf 104465886920854) (lf 8043618180232095678508) (lf 104465886920854) (lf 104465886920854)) (node (lf 122610245066907) (lf 6125057697579801018376) (lf 122610245066907) (lf 122610245066907)) (node (lf 3457297) (lf 9224119719063502241818) (lf 3457297) (lf 3457297))) (node (node (lf 51129237069837) (lf 963870386754863158) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228309039) (lf 17248092168) (lf 4228309039) (lf 4228309039)) (node (lf 66527500509225) (lf 108861046964236) (lf 66527500509225) (lf 66527500509225)) (node (lf 3350935) (lf 8560235096289913225252) (lf 3350935) (lf 3350935))) (node (node (lf 1324087980348203042) (lf 6641602564839673528336) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 58829174300683) (lf 1157552657918656538) (lf 58829174300683) (lf 58829174300683)) (node (lf 204517485248629) (lf 10066509844) (lf 204517485248629) (lf 204517485248629)) (node (lf 3539313) (lf 137454523727976) (lf 3539313) (lf 3539313)))) (node (node (node (lf 25840603750411) (lf 837759151089598488) (lf 25840603750411) (lf 25840603750411)) (node (lf 11879702697) (lf 8043555122140730982430) (lf 11879702697) (lf 11879702697)) (node (lf 47834326425623) (lf 141304022384758) (lf 47834326425623) (lf 47834326425623)) (node (lf 115457138711704186634616894) (lf 108861718052886) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 963857191877664914) (lf 92363809120296) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12416622761) (lf 9371783754641110941742) (lf 12416622761) (lf 12416622761)) (node (lf 6376087639) (lf 115457848393736) (lf 6376087639) (lf 6376087639)) (node (lf 3490073) (lf 1125984577425653786) (lf 3490073) (lf 3490073))) (node (node (lf 86440483642843358226989070) (lf 1144016570873266234) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 9371806279240076607646) (lf 1157540562351046668) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15906726091) (lf 9529622542) (lf 15906726091) (lf 15906726091)) (node (lf 3457353) (lf 134151559610406) (lf 3457353) (lf 3457353))) (node (node (lf 89464347826477860678582280) (lf 8043483061248158040088) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1663117) (lf 141298385207334) (lf 1663117) (lf 1663117)) (node (lf 66528440148023) (lf 747687700647411732) (lf 66528440148023) (lf 66528440148023)) (node (lf 3539321) (lf 1126010965704917042) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1122313) (lf 684626310546522128) (lf 1044943973120802886) (lf 1122313)) (node (lf 8560118009301034123400) (lf 6346391615862070296604) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14966972619) (lf 16375619700) (lf 14966972619) (lf 14966972619)) (node (lf 9445854496202495295672) (lf 129749620244500) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 44531361898509) (lf 783715955829489692) (lf 44531361898509) (lf 44531361898509)) (node (lf 64324987412501) (lf 927828389891997726) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777753) (lf 693629111150739464) (lf 1777753) (lf 1777753)) (node (lf 3252619) (lf 9002902903167637831702) (lf 3252619) (lf 3252619))) (node (node (lf 32437539397643) (lf 1116987276527599660) (lf 32437539397643) (lf 32437539397643)) (node (lf 137451705688218) (lf 9372026955618059157562) (lf 137451705688218) (lf 137451705688218)) (node (lf 9371950412022486253726) (lf 9224281838754483224584) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3309861) (lf 7748380198661611896868) (lf 3309861) (lf 3309861))) (node (node (lf 270361) (lf 1117010366271782998) (lf 270361) (lf 270361)) (node (lf 1515681) (lf 1318932) (lf 1515681) (lf 1515681)) (node (lf 17114734767) (lf 91268994875406) (lf 17114734767) (lf 17114734767)) (node (lf 3359067) (lf 13556596786) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1006739467) (lf 837759150552727568) (lf 1006739467) (lf 1006739467)) (node (lf 1062946280693858444) (lf 9297933718055750565916) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16174948559) (lf 909835987185123398) (lf 16174948559) (lf 16174948559)) (node (lf 140204578660539) (lf 6125012669280108625942) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 7674638256168252833928) (lf 1116978477548462108) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 65425170161715) (lf 9298275998224501112872) (lf 65425170161715) (lf 65425170161715)) (node (lf 67626206978075) (lf 7453160220494521352200) (lf 67626206978075) (lf 67626206978075)) (node (lf 3293449) (lf 90170288537626) (lf 3293449) (lf 3293449))) (node (node (lf 120409073901723) (lf 837768491234181172) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685058221) (lf 9298276037806919712880) (lf 12685058221) (lf 12685058221)) (node (lf 1153043564894748832) (lf 9002686724887965515788) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3162419) (lf 90167872733220) (lf 3162419) (lf 3162419))) (node (node (lf 1315079681179164706) (lf 7600743184681767469072) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 1753287) (lf 88520752775190) (lf 1753287) (lf 1753287)) (node (lf 16175177937) (lf 7453376396575170412558) (lf 16175177937) (lf 16175177937)) (node (lf 3211625) (lf 129755928952906) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1206988890464952330) (lf 1134986279256350736) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 1450033) (lf 9298122869240100470812) (lf 1450033) (lf 1450033)) (node (lf 133605361344659) (lf 1157562556744679498) (lf 133605361344659) (lf 133605361344659)) (node (lf 114852675792889672121417788) (lf 9224110709665224228886) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1252047979033067543) (lf 963859941058854942) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 3825655833) (lf 963864884029227052) (lf 3825655833) (lf 3825655833)) (node (lf 120410684874907) (lf 7748371176069194350600) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277077) (lf 115459056353306) (lf 3277077) (lf 3277077))) (node (node (lf 103914386186381) (lf 1135007172595253302) (lf 103914386186381) (lf 103914386186381)) (node (lf 8523341871) (lf 1157540562082611208) (lf 8523341871) (lf 8523341871)) (node (lf 136905372803241) (lf 129751768203276) (lf 136905372803241) (lf 136905372803241)) (node (lf 3473729) (lf 9224317882944665042980) (lf 3473729) (lf 3473729))) (node (node (lf 100066833784994) (lf 8043555114444149587984) (lf 100066833784994) (lf 100066833784994)) (node (lf 12175328513094792527882) (lf 11007172644) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16712114419) (lf 945838390622994452) (lf 16712114419) (lf 16712114419)) (node (lf 3342709) (lf 16375529588) (lf 3342709) (lf 3342709)))) (node (node (node (lf 9961593105863934074890) (lf 927825091357073432) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 11879686289) (lf 6715425577628246376478) (lf 11879686289) (lf 11879686289)) (node (lf 65426780905495) (lf 76974940848136) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114816703) (lf 129752439291926) (lf 17114816703) (lf 17114816703))) (node (node (lf 1253401) (lf 1080956280485314600) (lf 1253401) (lf 1253401)) (node (lf 16711622825) (lf 9297978767246163886132) (lf 16711622825) (lf 16711622825)) (node (lf 6376054863) (lf 9127772168) (lf 6376054863) (lf 6376054863)) (node (lf 3293467) (lf 8707755000186771390490) (lf 3293467) (lf 3293467))) (node (node (lf 86441664369572614550765582) (lf 131952334995528) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 499769) (lf 1125988426924900364) (lf 499769) (lf 499769)) (node (lf 1941613) (lf 945833992576466958) (lf 1941613) (lf 1941613)) (node (lf 3244363) (lf 945847186716246054) (lf 3244363) (lf 3244363))) (node (node (lf 92919941079177) (lf 7600770210677578252312) (lf 92919941079177) (lf 92919941079177)) (node (lf 15906513037) (lf 13288874054) (lf 15906513037) (lf 15906513037)) (node (lf 1684415537855774774) (lf 1062939679260966932) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 3375485) (lf 1126015363751493682) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 40134926082057) (lf 702640711203520528) (lf 945866980341727306) (lf 40134926082057)) (node (lf 11068316686594672459788) (lf 711654507863588892) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 122609439662223) (lf 2105462) (lf 122609439662223) (lf 122609439662223)) (node (lf 68727732002875) (lf 1044943972181000212) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 82209907429036952849072136) (lf 819740898585133084) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 134702859460773) (lf 8855419026968287068190) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120901705) (lf 74770146295816) (lf 8120901705) (lf 8120901705)) (node (lf 3318163) (lf 8560199059796312801302) (lf 3318163) (lf 3318163))) (node (node (lf 50031738740763) (lf 810743601377476654) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124061) (lf 1144034160575987784) (lf 4094124061) (lf 4094124061)) (node (lf 761937) (lf 78074720927756) (lf 761937) (lf 761937)) (node (lf 3260711) (lf 108862657576996) (lf 3260711) (lf 3260711))) (node (node (lf 1319065) (lf 1080983768276009050) (lf 1319065) (lf 1319065)) (node (lf 2105505) (lf 111061479538708) (lf 2105505) (lf 2105505)) (node (lf 15772278959) (lf 115458251046926) (lf 15772278959) (lf 15772278959)) (node (lf 3408225) (lf 16375513138) (lf 3408225) (lf 3408225)))) (node (node (node (lf 5033287691) (lf 79169669586960) (lf 5033287691) (lf 5033287691)) (node (lf 1433647) (lf 8043591149838238384156) (lf 1433647) (lf 1433647)) (node (lf 16174948497) (lf 1157540566243360838) (lf 16174948497) (lf 16174948497)) (node (lf 9372081034555501134010) (lf 8707556839604143472662) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 115459056910483) (lf 774708756708950046) (lf 115459056910483) (lf 115459056910483)) (node (lf 65424633159703) (lf 810742495758942252) (lf 65424633159703) (lf 65424633159703)) (node (lf 50033349713947) (lf 675614718815289352) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293453) (lf 738675009203240986) (lf 3293453) (lf 3293453))) (node (node (lf 8043618172539944263818) (lf 981883685752750132) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16980091053) (lf 88520216551438) (lf 16980091053) (lf 16980091053)) (node (lf 1990891) (lf 9002704739286475030540) (lf 1990891) (lf 1990891)) (node (lf 3326259) (lf 9002902910864219226148) (lf 3326259) (lf 3326259))) (node (node (lf 94569275629730) (lf 6862891436130552741904) (lf 94569275629730) (lf 94569275629730)) (node (lf 12101532535098593321030) (lf 88520753332246) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 16174948529) (lf 7748542316153569624078) (lf 16174948529) (lf 16174948529)) (node (lf 3244397) (lf 127557442535506) (lf 3244397) (lf 3244397)))) (node (node (node (lf 11611021453) (lf 734172511369134104) (lf 11611021453) (lf 11611021453)) (node (lf 7583703087) (lf 9298140883638609985564) (lf 7583703087) (lf 7583703087)) (node (lf 2007251) (lf 141301337997394) (lf 2007251) (lf 2007251)) (node (lf 139105067180221) (lf 7453232285785140805654) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 118207768879251) (lf 1134993975838007326) (lf 118207768879251) (lf 118207768879251)) (node (lf 8120639541) (lf 8043708252224643252268) (lf 8120639541) (lf 8120639541)) (node (lf 999919527894007962) (lf 91268592222216) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211543) (lf 10335731738) (lf 3211543) (lf 3211543))) (node (node (lf 103364831715468) (lf 963872585778118714) (lf 103364831715468) (lf 103364831715468)) (node (lf 12819325087) (lf 88519813808136) (lf 12819325087) (lf 12819325087)) (node (lf 16644907176) (lf 909804095509250060) (lf 16644907176) (lf 16644907176)) (node (lf 3162439) (lf 9224434976534976888868) (lf 3162439) (lf 3162439))) (node (node (lf 31338833174565) (lf 7600878292670588829712) (lf 31338833174565) (lf 31338833174565)) (node (lf 13893197963) (lf 141298250432548) (lf 13893197963) (lf 13893197963)) (node (lf 16443662517) (lf 10334978068) (lf 16443662517) (lf 16443662517)) (node (lf 3309943) (lf 945864778902454322) (lf 3309943) (lf 3309943)))) (node (node (node (lf 96217938927759) (lf 1080953530968047640) (lf 96217938927759) (lf 96217938927759)) (node (lf 16174686353) (lf 6863008537417445982238) (lf 16174686353) (lf 16174686353)) (node (lf 103367511432038939215052822) (lf 639585915219591176) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1056895) (lf 891795194289471510) (lf 1056895) (lf 1056895))) (node (node (lf 84628054252200188107194376) (lf 1134999476013858856) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 67624193450011) (lf 1144014369366540342) (lf 67624193450011) (lf 67624193450011)) (node (lf 6375989279) (lf 945830694041829384) (lf 6375989279) (lf 6375989279)) (node (lf 3490077) (lf 945840592062660634) (lf 3490077) (lf 3490077))) (node (node (lf 105014032031887) (lf 138549404860488) (lf 105014032031887) (lf 105014032031887)) (node (lf 1056817) (lf 10805690382) (lf 1056817) (lf 1056817)) (node (lf 1639371844329750572) (lf 7305586271203111387150) (lf 1639371844329750572) (lf 1639371844329750572)) (node (lf 3359055) (lf 7453376409769309945894) (lf 3359055) (lf 3359055))) (node (node (lf 101716168335497) (lf 756688305114120216) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535523106831) (lf 13557047370) (lf 44535523106831) (lf 44535523106831)) (node (lf 66528440393785) (lf 91267384262676) (lf 66528440393785) (lf 66528440393785)) (node (lf 3473789) (lf 1126029657402867762) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1188989886728962057) (lf 756683904920084496) (lf 9224416983027188301898) (lf 1188989886728962057)) (node (lf 130304007577765) (lf 9150296715071022415900) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712209) (lf 108862456250418) (lf 1712209) (lf 1712209)) (node (lf 13946297033705294348346) (lf 1044946171204288532) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 114908697059465) (lf 927831143905607708) (lf 114908697059465) (lf 114908697059465)) (node (lf 134152768102564) (lf 9372026940224896368670) (lf 134152768102564) (lf 134152768102564)) (node (lf 16711885015) (lf 1098953083653881864) (lf 16711885015) (lf 16711885015)) (node (lf 3449251) (lf 9224281846451064619030) (lf 3449251) (lf 3449251))) (node (node (lf 10404369013426366930954) (lf 927837185984806947) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 8389107765) (lf 9372026966613175435342) (lf 8389107765) (lf 8389107765)) (node (lf 1827025) (lf 891789696731086860) (lf 1827025) (lf 1827025)) (node (lf 3457321) (lf 129753378816036) (lf 3457321) (lf 3457321))) (node (node (lf 319523) (lf 1135039055815114787) (lf 319523) (lf 319523)) (node (lf 680003) (lf 129753177489428) (lf 680003) (lf 680003)) (node (lf 131957100495022) (lf 9530425358) (lf 131957100495022) (lf 131957100495022)) (node (lf 3514795) (lf 115462009143366) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13624254603) (lf 963859940119330832) (lf 13624254603) (lf 13624254603)) (node (lf 97318524477583) (lf 7600896313666168111132) (lf 97318524477583) (lf 97318524477583)) (node (lf 185823505571906) (lf 108862456643654) (lf 185823505571906) (lf 185823505571906)) (node (lf 9372076526007534436538) (lf 738672805616582678) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 151736094490645) (lf 783713201077731358) (lf 151736094490645) (lf 151736094490645)) (node (lf 855785096552431766) (lf 8855247897879028072492) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 104576584825608357357895706) (lf 8559982879317617229832) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3244303) (lf 7305658335394219212826) (lf 3244303) (lf 3244303))) (node (node (lf 15944730714125) (lf 1144013272338382900) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228341815) (lf 1157502079175065608) (lf 4228341815) (lf 4228341815)) (node (lf 1908841) (lf 7453232280287582666764) (lf 1908841) (lf 1908841)) (node (lf 3391803) (lf 8707773020082839044132) (lf 3391803) (lf 3391803))) (node (node (lf 30239724216359) (lf 7600770206279531741200) (lf 30239724216359) (lf 30239724216359)) (node (lf 12101532535098593320968) (lf 17248239642) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 16846315731) (lf 1044913186795225102) (lf 16846315731) (lf 16846315731)) (node (lf 3441009) (lf 137453047332946) (lf 3441009) (lf 3441009)))) (node (node (node (lf 43431850270731) (lf 783715955561054232) (lf 43431850270731) (lf 43431850270731)) (node (lf 3288670225) (lf 8043537107742221467678) (lf 3288670225) (lf 3288670225)) (node (lf 48934106587159) (lf 141303082827884) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153060609606910140) (lf 9002758787979561713686) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 100615985488019) (lf 810740302842593320) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416639157) (lf 9372026947921477763116) (lf 12416639157) (lf 12416639157)) (node (lf 8389369947) (lf 747672312853348360) (lf 8389369947) (lf 8389369947)) (node (lf 3375385) (lf 1044919782925025306) (lf 3375385) (lf 3375385))) (node (node (lf 52228882915351) (lf 1116994973108994106) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114325175) (lf 17248124940) (lf 17114325175) (lf 17114325175)) (node (lf 7315742795) (lf 7748542315054057996300) (lf 7315742795) (lf 7315742795)) (node (lf 3293511) (lf 111061815083046) (lf 3293511) (lf 3293511))) (node (node (lf 57727112241161) (lf 9372026932528314974224) (lf 57727112241161) (lf 57727112241161)) (node (lf 1712331) (lf 11141390374) (lf 1712331) (lf 1712331)) (node (lf 16980549813) (lf 1062934181702746132) (lf 16980549813) (lf 16980549813)) (node (lf 3424633) (lf 108859570569266) (lf 3424633) (lf 3424633)))) (node (node (node (lf 783713206245908618) (lf 1134990677303123992) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1378133375302656034) (lf 837756396941819934) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 122609976631495) (lf 78074452492296) (lf 122609976631495) (lf 122609976631495)) (node (lf 2105599) (lf 1062931982679687190) (lf 2105599) (lf 2105599))) (node (node (lf 972865490711134344) (lf 819749701120606252) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 11585104751533025091610) (lf 9372062982216054931510) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 17114587355) (lf 7453376393276635529224) (lf 17114587355) (lf 17114587355)) (node (lf 3440927) (lf 9224416956638909235226) (lf 3440927) (lf 3440927))) (node (node (lf 7010483411371519295630) (lf 981897979403911246) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1564849) (lf 945844441963970574) (lf 1564849) (lf 1564849)) (node (lf 16980517101) (lf 675618017350172686) (lf 16980517101) (lf 16980517101)) (node (lf 3162451) (lf 909818392113397798) (lf 3162451) (lf 3162451))) (node (node (lf 128104984289445) (lf 6715425574329711493144) (lf 128104984289445) (lf 128104984289445)) (node (lf 12322848423588720590862) (lf 17248698450) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 136905641238745) (lf 14093533204) (lf 136905641238745) (lf 136905641238745)) (node (lf 3383707) (lf 8560199086184591867974) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 1335435) (lf 3539327) (lf 8560235114981610897478) (lf 1335435)) (node (lf 8560118009301034123428) (lf 8043618169236979400728) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027448463) (lf 15839010924) (lf 14027448463) (lf 14027448463)) (node (lf 1153058410180968632) (lf 16778215444) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1187857) (lf 756694358065217564) (lf 1187857) (lf 1187857)) (node (lf 64325524299827) (lf 9150422816960100646942) (lf 64325524299827) (lf 64325524299827)) (node (lf 8191327264458147414166) (lf 9002650693891923230728) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3195139) (lf 7748524306153106620438) (lf 3195139) (lf 3195139))) (node (node (lf 17044376608779) (lf 963864889196724268) (lf 17044376608779) (lf 17044376608779)) (node (lf 1126004373065261210) (lf 9298140900131284402234) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 17114587343) (lf 8707773004689676255240) (lf 17114587343) (lf 17114587343)) (node (lf 3195173) (lf 1125984577426210842) (lf 3195173) (lf 3195173))) (node (node (lf 1318945) (lf 1144027565989544014) (lf 1318945) (lf 1318945)) (node (lf 1548449) (lf 1125988427059118094) (lf 1548449) (lf 1548449)) (node (lf 17114734827) (lf 9002704740385986658318) (lf 17114734827) (lf 17114734827)) (node (lf 3342675) (lf 1098969576463302694) (lf 3342675) (lf 3342675)))) (node (node (node (lf 11275534473) (lf 783715955024183312) (lf 1126029657402949740) (lf 11275534473)) (node (lf 130304812884109) (lf 6641602571436743295004) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436416017) (lf 141303619682354) (lf 5436416017) (lf 5436416017)) (node (lf 139105067229403) (lf 1098993765584617492) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 7674566190327676371080) (lf 1080953531236483100) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 65424767508531) (lf 1144006672785145896) (lf 65424767508531) (lf 65424767508531)) (node (lf 1794139) (lf 82472499068936) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 1062931983351250966) (lf 3178761) (lf 3178761))) (node (node (lf 102814874558603) (lf 819754099167117364) (lf 102814874558603) (lf 102814874558603)) (node (lf 12685107373) (lf 9372026973210245202010) (lf 12685107373) (lf 12685107373)) (node (lf 1777825) (lf 7305586270103599759372) (lf 1777825) (lf 1777825)) (node (lf 3359023) (lf 945846087204618276) (lf 3359023) (lf 3359023))) (node (node (lf 29140078370853) (lf 1135043456478969976) (lf 29140078370853) (lf 29140078370853)) (node (lf 1468220762757849154) (lf 10805755926) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 13577380161131920359472) (lf 1098956382189010958) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3260771) (lf 137452242026566) (lf 3260771) (lf 3260771)))) (node (node (node (lf 15944059559947) (lf 1080943082922860560) (lf 15944059559947) (lf 15944059559947)) (node (lf 11745419407) (lf 9371783744745506291740) (lf 11745419407) (lf 11745419407)) (node (lf 16309248211) (lf 1157559258209747018) (lf 16309248211) (lf 16309248211)) (node (lf 114852675792889672658419804) (lf 8707601875600417259542) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 47832447000599) (lf 927828389891694622) (lf 47832447000599) (lf 47832447000599)) (node (lf 1515577) (lf 8855274919476792344620) (lf 1515577) (lf 1515577)) (node (lf 138003676356811) (lf 90169080578056) (lf 138003676356811) (lf 138003676356811)) (node (lf 3490065) (lf 10335174682) (lf 3490065) (lf 3490065))) (node (node (lf 85837127663781805736280084) (lf 981884785264377910) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228309023) (lf 88519813251080) (lf 4228309023) (lf 4228309023)) (node (lf 1621361844068098088) (lf 111060070252556) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3375425) (lf 8707809048879858073636) (lf 3375425) (lf 3375425))) (node (node (lf 100617059377319) (lf 6862963493724590800912) (lf 100617059377319) (lf 100617059377319)) (node (lf 58829979607051) (lf 1062938033081122842) (lf 58829979607051) (lf 58829979607051)) (node (lf 1675407239156768820) (lf 82466727706644) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3178869) (lf 134156257230956) (lf 3178869) (lf 3178869)))) (node (node (node (lf 43433863667727) (lf 89620398800920) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879702673) (lf 6862972508620426952734) (lf 11879702673) (lf 11879702673)) (node (lf 65426781003799) (lf 630578715964833800) (lf 65426781003799) (lf 65426781003799)) (node (lf 14093889002893577273406) (lf 111060741341206) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 963870386017198226) (lf 927833893154439208) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12416622745) (lf 927837185985019950) (lf 12416622745) (lf 12416622745)) (node (lf 6376087631) (lf 127552476479496) (lf 6376087631) (lf 6376087631)) (node (lf 3522841) (lf 7453376403172240179226) (lf 3522841) (lf 3522841))) (node (node (lf 86441664234464075638292494) (lf 113260637044808) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 516157) (lf 1157552656979132428) (lf 516157) (lf 516157)) (node (lf 2056427) (lf 78068681179150) (lf 2056427) (lf 2056427)) (node (lf 3539273) (lf 11141038118) (lf 3539273) (lf 3539273))) (node (node (lf 89464347826477860678565896) (lf 6420178589958019465240) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 15906463885) (lf 1318962) (lf 15906463885) (lf 15906463885)) (node (lf 69826975031351) (lf 11006148628) (lf 69826975031351) (lf 69826975031351)) (node (lf 3187075) (lf 1062964968028782642) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 22541666230281) (lf 734170311808974864) (lf 9224434995226674561094) (lf 22541666230281)) (node (lf 8560118009301034107016) (lf 6420178592157042720796) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 122609439694991) (lf 17248977012) (lf 122609439694991) (lf 122609439694991)) (node (lf 2056315) (lf 7919255572) (lf 2056315) (lf 2056315))) (node (node (lf 44531361882121) (lf 783712101566103580) (lf 44531361882121) (lf 44531361882121)) (node (lf 64324987297813) (lf 981871586225750046) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973401673) (lf 738665108095533064) (lf 5973401673) (lf 5973401673)) (node (lf 3260675) (lf 891795197510860822) (lf 3260675) (lf 3260675))) (node (node (lf 50031738724379) (lf 1135001672419401772) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548349) (lf 9372062984415078187066) (lf 1548349) (lf 1548349)) (node (lf 778333) (lf 9003056017858387312648) (lf 778333) (lf 778333)) (node (lf 3326245) (lf 9002758795676143108132) (lf 3326245) (lf 3326245))) (node (node (lf 270353) (lf 1135024764781297750) (lf 270353) (lf 270353)) (node (lf 2105529) (lf 2105364) (lf 2105529) (lf 2105529)) (node (lf 16174932143) (lf 9529868302) (lf 16174932143) (lf 16174932143)) (node (lf 3391835) (lf 14093533234) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1812045835) (lf 837748700024881168) (lf 1812045835) (lf 1812045835)) (node (lf 1062952877965025420) (lf 6862972507520915324956) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14027448465) (lf 909835985037639750) (lf 14027448465) (lf 14027448465)) (node (lf 138005018534075) (lf 84672461881366) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 10403111059) (lf 1134992876326379548) (lf 10403111059) (lf 10403111059)) (node (lf 30239992635415) (lf 6641611587432091074604) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232909905947) (lf 8559964864919107715080) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326217) (lf 738675004639838234) (lf 3326217) (lf 3326217))) (node (node (lf 6862900449933387776138) (lf 98966985834548) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12685058205) (lf 9372063014101892137072) (lf 12685058205) (lf 12685058205)) (node (lf 876611) (lf 6051225687487578062860) (lf 876611) (lf 876611)) (node (lf 3195187) (lf 7453376408669798318116) (lf 3195187) (lf 3195187))) (node (node (lf 1315079681447600162) (lf 7895891089861657165840) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 14362984647) (lf 141297310908438) (lf 14362984647) (lf 14362984647)) (node (lf 16175177905) (lf 8560181040999756775438) (lf 16175177905) (lf 16175177905)) (node (lf 3309929) (lf 134153975529546) (lf 3309929) (lf 3309929)))) (node (node (node (lf 9731940491) (lf 1134996725959720976) (lf 9731940491) (lf 9731940491)) (node (lf 3288719405) (lf 9371909845535072895004) (lf 3288719405) (lf 3288719405)) (node (lf 1089990970954113170) (lf 1062964971585765458) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 114852675792886373586534460) (lf 91269531746326) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1252047979033116695) (lf 981874339568369694) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8120639543) (lf 981879282807144492) (lf 8120639543) (lf 8120639543)) (node (lf 138003407855771) (lf 8560027915313891016712) (lf 138003407855771) (lf 138003407855771)) (node (lf 3293461) (lf 127553684439066) (lf 3293461) (lf 3293461))) (node (node (lf 87971467575436) (lf 1144014371850010678) (lf 87971467575436) (lf 87971467575436)) (node (lf 8523341855) (lf 1157552656710696968) (lf 8523341855) (lf 8523341855)) (node (lf 16644964585) (lf 134149814779916) (lf 16644964585) (lf 16644964585)) (node (lf 3506497) (lf 1044925281423130660) (lf 3506497) (lf 3506497))) (node (node (lf 100067236438178) (lf 8855211853688846254096) (lf 100067236438178) (lf 100067236438178)) (node (lf 12175328519691862294538) (lf 11006910500) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 136905641320629) (lf 1062931982679457812) (lf 136905641320629) (lf 136905641320629)) (node (lf 3211639) (lf 137455329034356) (lf 3211639) (lf 3211639)))) (node (node (node (lf 9961593105864873598986) (lf 963859940656201752) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16174686381) (lf 6862999530218191224862) (lf 16174686381) (lf 16174686381)) (node (lf 103367511432038939215151174) (lf 630578717978099720) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114587327) (lf 134150485868566) (lf 17114587327) (lf 17114587327))) (node (node (lf 13745439023113) (lf 1080956277062393896) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622809) (lf 8043618184630142189620) (lf 16711622809) (lf 16711622809)) (node (lf 8523604055) (lf 137448081276936) (lf 8523604055) (lf 8523604055)) (node (lf 3375389) (lf 9002902905366661087258) (lf 3375389) (lf 3375389))) (node (node (lf 87421577519247) (lf 131948912115779) (lf 87421577519247) (lf 87421577519247)) (node (lf 499761) (lf 88520215658510) (lf 499761) (lf 499761)) (node (lf 68727060930667) (lf 1098956382188765198) (lf 68727060930667) (lf 68727060930667)) (node (lf 3260747) (lf 1044926379994791974) (lf 3260747) (lf 3260747))) (node (node (lf 128104447402149) (lf 7895918115857467949080) (lf 128104447402149) (lf 128104447402149)) (node (lf 1941645) (lf 17248600134) (lf 1941645) (lf 1941645)) (node (lf 2039929) (lf 11140382740) (lf 2039929) (lf 2039929)) (node (lf 3391869) (lf 127551268519986) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1188972293469110281) (lf 711647908310794256) (lf 8707908148962381332554) (lf 1188972293469110281)) (node (lf 11068532865974057410572) (lf 7600770212876601507868) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 13893165199) (lf 16778535034) (lf 13893165199) (lf 13893165199)) (node (lf 68727731871803) (lf 1098987168514752532) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 82209907429036952849055752) (lf 837759151358033948) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 103366442524836) (lf 9150566932148176764958) (lf 103366442524836) (lf 103366442524836)) (node (lf 5973286937) (lf 909801896485748744) (lf 5973286937) (lf 5973286937)) (node (lf 3326211) (lf 8707773012386257649686) (lf 3326211) (lf 3326211))) (node (node (lf 50031738707979) (lf 819750800632234030) (lf 50031738707979) (lf 50031738707979)) (node (lf 8389107771) (lf 1135039055815114824) (lf 8389107771) (lf 8389107771)) (node (lf 1056849) (lf 675616911396077580) (lf 1056849) (lf 1056849)) (node (lf 3309863) (lf 111061680865316) (lf 3309863) (lf 3309863))) (node (node (lf 1319057) (lf 1144034163059310682) (lf 1319057) (lf 1319057)) (node (lf 9445588753034933305504) (lf 115459526115348) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114456239) (lf 127552879132686) (lf 17114456239) (lf 17114456239)) (node (lf 3440993) (lf 966706) (lf 3440993) (lf 3440993)))) (node (node (node (lf 5033385995) (lf 927820693310300176) (lf 5033385995) (lf 5033385995)) (node (lf 34637770711055) (lf 6863008536317934354460) (lf 34637770711055) (lf 34637770711055)) (node (lf 1728595) (lf 1062958374515998790) (lf 1728595) (lf 1728595)) (node (lf 9372081034555501002938) (lf 693636813906198550) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 29139004497941) (lf 774706001822973982) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123407757334) (lf 7600869300864496861228) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 67626072694811) (lf 84671522357256) (lf 67626072694811) (lf 67626072694811)) (node (lf 3326221) (lf 9224110711864247484442) (lf 3326221) (lf 3326221))) (node (node (lf 8043618171440365453450) (lf 1080962877555081268) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16980091037) (lf 134151224172660) (lf 16980091037) (lf 16980091037)) (node (lf 1925283) (lf 90169349013516) (lf 1925283) (lf 1925283)) (node (lf 3391797) (lf 891802894092255268) (lf 3391797) (lf 3391797))) (node (node (lf 98967322140834) (lf 8043483056850111528976) (lf 98967322140834) (lf 98967322140834)) (node (lf 12101460473106039095304) (lf 141297311465494) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 9445818463007429755056) (lf 8707773007988211138574) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3285391) (lf 129756465823826) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11611119757) (lf 734173610880778264) (lf 11611119757) (lf 11611119757)) (node (lf 3288703017) (lf 9371927859933582409756) (lf 3288703017) (lf 3288703017)) (node (lf 2007257) (lf 127551268519969) (lf 2007257) (lf 2007257)) (node (lf 139104664527037) (lf 7748380190965030502422) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 100615985504407) (lf 1144003926154002462) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825541145) (lf 8855419034664868462636) (lf 3825541145) (lf 3825541145)) (node (lf 1126021967331868826) (lf 747672308289945608) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3277079) (lf 137449289236506) (lf 3277079) (lf 3277079))) (node (node (lf 1302559) (lf 981886984287633466) (lf 1302559) (lf 1302559)) (node (lf 17114325179) (lf 1125988426656464904) (lf 17114325179) (lf 17114325179)) (node (lf 136355549880488) (lf 7453376395475658784780) (lf 136355549880488) (lf 136355549880488)) (node (lf 3211591) (lf 1125990074984349732) (lf 3211591) (lf 3211591))) (node (node (lf 22542605918217) (lf 7896026197850478526480) (lf 22542605918217) (lf 22542605918217)) (node (lf 15772377291) (lf 945846092506480676) (lf 15772377291) (lf 15772377291)) (node (lf 16980582645) (lf 84665750994964) (lf 16980582645) (lf 16980582645)) (node (lf 3342711) (lf 1044943972181000242) (lf 3342711) (lf 3342711)))) (node (node (node (lf 113810124972175) (lf 1116982327987077144) (lf 113810124972175) (lf 113810124972175)) (node (lf 8855234388183685070992) (lf 7600878300367170224158) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 119311441748167) (lf 5534662808028219293704) (lf 119311441748167) (lf 119311441748167)) (node (lf 1056893) (lf 909809593067388950) (lf 1056893) (lf 1056893))) (node (node (lf 119307280507017) (lf 1134999473396146216) (lf 119307280507017) (lf 119307280507017)) (node (lf 67623924949019) (lf 7896134305132256542774) (lf 67623924949019) (lf 67623924949019)) (node (lf 8523603999) (lf 1044909887320375304) (lf 8523603999) (lf 8523603999)) (node (lf 3522845) (lf 9224317877447106904090) (lf 3522845) (lf 3522845))) (node (node (lf 122606218076303) (lf 138546787188803) (lf 122606218076303) (lf 122606218076303)) (node (lf 96718788214909369626001440) (lf 17248141326) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1639378441399517228) (lf 7748308128972945932302) (lf 1639378441399517228) (lf 1639378441399517228)) (node (lf 3440975) (lf 7748524314949199642662) (lf 3440975) (lf 3440975))) (node (node (lf 128105521160359) (lf 6641602569237720039448) (lf 128105521160359) (lf 128105521160359)) (node (lf 43435743043599) (lf 17248632906) (lf 43435743043599) (lf 43435743043599)) (node (lf 113643749955258445950812216) (lf 409620) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 3506557) (lf 134148338384946) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 92919001391241) (lf 756694357259911184) (lf 9003074068540780544074) (lf 92919001391241)) (node (lf 130304007577741) (lf 9297870667660967264284) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465225) (lf 141301337702450) (lf 5436465225) (lf 5436465225)) (node (lf 140204713140467) (lf 1062960569982205972) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 114910844559503) (lf 963859940924637212) (lf 114910844559503) (lf 114910844559503)) (node (lf 134153036538020) (lf 6641602578033813061672) (lf 134153036538020) (lf 134153036538020)) (node (lf 14564384921) (lf 74774709698568) (lf 14564384921) (lf 14564384921)) (node (lf 3482023) (lf 8707809041183276679190) (lf 3482023) (lf 3482023))) (node (node (lf 102815008792731) (lf 927837191689322542) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094009373) (lf 8855419057754612645974) (lf 4094009373) (lf 4094009373)) (node (lf 2105567) (lf 909804095509004300) (lf 2105567) (lf 2105567)) (node (lf 3522857) (lf 134151425392676) (lf 3522857) (lf 3522857))) (node (node (lf 417827) (lf 1135039058432458864) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 141303619682324) (lf 1630279) (lf 1630279)) (node (lf 139654084542638) (lf 137448483930126) (lf 139654084542638) (lf 139654084542638)) (node (lf 3539297) (lf 127556637229126) (lf 3539297) (lf 3539297)))) (node (node (node (lf 10403045515) (lf 963849490866397200) (lf 10403045515) (lf 10403045515)) (node (lf 11879702695) (lf 8043618171436002656284) (lf 11879702695) (lf 11879702695)) (node (lf 1522266157846519874) (lf 945866983227408458) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 2072701) (lf 7305649325995941199894) (lf 2072701) (lf 2072701))) (node (node (lf 151736094523413) (lf 810737553727979550) (lf 151736094523413) (lf 151736094523413)) (node (lf 104465954168998) (lf 9150395803058917769260) (lf 104465954168998) (lf 104465954168998)) (node (lf 104576584816600607743361050) (lf 9002704737087451774984) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3375377) (lf 7453232287984164061210) (lf 3375377) (lf 3375377))) (node (node (lf 33537051025429) (lf 837769597188259894) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228341807) (lf 725157614459142152) (lf 4228341807) (lf 4228341807)) (node (lf 66528037642313) (lf 8707610877302113878028) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473723) (lf 9002920925262728740900) (lf 3473723) (lf 3473723))) (node (node (lf 10846928735012546469922) (lf 7895918111459421437968) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1663051) (lf 891801247240732698) (lf 1663051) (lf 1663051)) (node (lf 137455330025682) (lf 9224434964440348983310) (lf 137455330025682) (lf 137455330025682)) (node (lf 3457393) (lf 129757942218856) (lf 3457393) (lf 3457393)))) (node (node (node (lf 25840603766799) (lf 810737553325326360) (lf 25840603766799) (lf 25840603766799)) (node (lf 7583703081) (lf 6641602572536254922782) (lf 7583703081) (lf 7583703081)) (node (lf 52232641470535) (lf 1126029660020228204) (lf 52232641470535) (lf 52232641470535)) (node (lf 1153060609204256956) (lf 747680009434742806) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 118208171532435) (lf 819747502097350696) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416639145) (lf 9298276000423524368428) (lf 12416639145) (lf 12416639145)) (node (lf 6241869853) (lf 9127215112) (lf 6241869853) (lf 6241869853)) (node (lf 3408153) (lf 1062934181702942746) (lf 3408153) (lf 3408153))) (node (node (lf 34636696870927) (lf 1116994970222878778) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819226783) (lf 891801246301208588) (lf 12819226783) (lf 12819226783)) (node (lf 8255266891) (lf 8560199054298754662412) (lf 8255266891) (lf 8255266891)) (node (lf 3342663) (lf 115459861659686) (lf 3342663) (lf 3342663))) (node (node (lf 57727112224777) (lf 5829873772398985314328) (lf 57727112224777) (lf 57727112224777)) (node (lf 15906513099) (lf 17248337958) (lf 15906513099) (lf 15906513099)) (node (lf 1135043461982863540) (lf 1098962979258581012) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 3449251) (lf 945866977925742642) (lf 3449251) (lf 3449251)))) (node (node (node (lf 927828394321764490) (lf 1144003925751349272) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1378133375436873762) (lf 7600896314765679738910) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 122609976631447) (lf 639585917232857096) (lf 122609976631447) (lf 122609976631447)) (node (lf 2105597) (lf 1098960780235522070) (lf 2105597) (lf 2105597))) (node (node (lf 972878685320454294) (lf 837764099630121004) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 138001394393243) (lf 981886979388538938) (lf 138001394393243) (lf 138001394393243)) (node (lf 14967070879) (lf 8560181037701221892104) (lf 14967070879) (lf 14967070879)) (node (lf 3473695) (lf 9003074042152501477402) (lf 3473695) (lf 3473695))) (node (node (lf 8191075032088930599054) (lf 1080977171206242382) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1564833) (lf 1044923633766301710) (lf 1564833) (lf 1564833)) (node (lf 139104396091565) (lf 6051225688587089690638) (lf 139104396091565) (lf 139104396091565)) (node (lf 3195219) (lf 9224281855247157641254) (lf 3195219) (lf 3195219))) (node (node (lf 128104447385737) (lf 7896017195049270280216) (lf 128104447385737) (lf 128104447385737)) (node (lf 14027448523) (lf 15570575464) (lf 14027448523) (lf 14027448523)) (node (lf 136905641238713) (lf 15570108436) (lf 136905641238713) (lf 136905641238713)) (node (lf 3408255) (lf 8707773038774536716358) (lf 3408255) (lf 3408255)))))))
set_option maxRecDepth 524288 in
private def p36489 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe0401c803b007a1cc418484d9171244f65868617164d44ee5d5867d0d061a84505851f072a0e3c1c0805b030a2a7406182bd15e943868708376a26f1a6c3908214a267063407a809722331b843ef86c28d4344c435080d58d0619f43408b2f01a244cc06a80d3015e2a7452c8b2315ea179489e8bca8d4344c406080450d0619f44d1839507120e040058039007600f488c812714b22a7489b913f15ea036c59184f1227619fc33e868316620c8c270818b0ce60e241c081490dde1bd435286a10df21fdc0b4864b068245063078309161944fe33f867d0d062cc419184e1031619cc28f8347227e052437786f50d4a1a8437c87f702d2192c275860f09b22c9a89fc67d0d0644f61c48381227704241818b0ca2731ff439c51378cfa1a0c33f8b310d022cbc1c78389226b17042e1829b15e144ce1ca8389226202bc0a85119872a0e2488c5131872a0e3c29280fea25f062c08584eb2197432c0a4512d8fc61b963ce86e4a257010400551298d0619f4123859aa23f0d1c1bb414b8646052a87fc5c321fd2a9e341867d154e14fc88f4aa78d0619f45538b18a24f1464362c6e10fbe1e5a34fc69f0d8944963fe86f8a2471cbc3e7c7e90f9d2f560cd819f17a944860f681b698a300ec093427b833a09ea61ccc3918a2118c62e511f8a8a2aaa0dbc1a1036d2a9e2a08aa6a23b1794591505f8a3217ec34e8796969f1a0c34085570cfa2cbc5058aab1632151400a8b4e97cb30a482f8be4a2371a8c36451198076054288bc2c115e9445615590928f431e8429951138de21fc436f47bf8d3e1efa888c38f0712443e2e082a0a21b0e4c1c4822aa21702cc00551098fc21d963e08764a20f0694150471f8d461c7a882c1b10455440e057800aa203098421485a8a1ff0c7432750fd864613842fd864f21f71f6c87cc7f10fdd43de2dd853a95fb06c41504afb8d461b9a57ac67d0d022bf43418afb15ea153c87ac53f180543ce3f387a0a1e30e241c08731060d420e1cd803507991e0e1828138887f10fc347c0030f061edc34746a78fce1a9a38cc71921060e92877c0b3007e002a876c28f035d43ae33e85070a5943a62a6860ca1cf137c27290dea1a3433c8684a2da1ce0c5c1898a2ca1cf28a41908a44a1cb19e424884e50a31438e2488679059e0d142f283770bf2438634e874aa1bf432c0a541278702147c0c14123824e048c00550dd865e436e0c98150826b064c09a50d983260ca41a88396a0570e2c1bd902a93cf018c03089e6a1af16e429d50d584c608ba09ac4fb0a5904ce09a80050265434e28f8521072d16de34185b695cf0f4c20d49fb93da017c4fd4a8d8e920dda534ca8d00c601845344a8d951a017c57350d1839e081285fd0bf06ed433e0d081a3040937d61578df4a19b00ec02c50658d461e7a3eec1c705791b5683286d48d3b1a743ee50cb8a321bc43f88794a1931fc439050c78326015c0a9479b8d421e6c28c50c59e6e11947a550c38a36106a860c2c90bce0ddc84c90bf8e8e1fee3fe87faa17b0f4c26a50bb8fd21b5285ccf4d096a3d0a85bc7810dd31f4437450b584d60cb40d88228a16706540808525072d42c60d890af865a0a6207dc19501f505f60c8817ca15b158c29d50ab848a19b42d050a997d22f9c1cb50a78cda166a5efcbdd17be0e5a852c351060541ce83986d4a147157470050a1971a2e3c1cb4101832a040284fc76d0f01425e19190968d7b1f4435e46698cea13bc334473b8ffa1cea84ec5670a75426e33a84f30cd1426633a8668a12f19dc270837702961d2484ac7f10de1424e33d85a721230ddc3df87c10e991e263fe87888eeb1ff43ba47b38fce1eca847c71303811e8e3d18532a11b1c5436bc7b70dad422e28f8395070204a426b80b103014226294839507260154054475d8f221d72843d0570e212c86341868116411a6634c8718a10b1c641d390838d321d7a838c39d20ed1aee3f486ba8e63159c341867d0b320e042b3867f0cfa0e243989070a1031a0c340854ea0d71d743c887168e630f4c83546918e621a4483fc68f000541ae1c085670cfe19f428f838920d6135283cc39d20f12c862a18545164141ae2de906aa0fb159c83dc6830cfa166283cc46320ef0e9c21f90758eae41ce3f4877e8edb1f443b65071860618e2342c685000541760ce905c8e1f1a64387443d873a10f2837c38f07120a6a824c003209206ba365c7e70d950476017813d02391e163c887848f4f14cc21e87a720db1edc3c147138a661c4c3f487a2a0d70c0c31a5069873a10fc13f90678f0a1e4439950658fd21cba831c19d05624146299905104fd418609e80be8d1340d4397427b84f61cbc34487130385417e1578bb6a0bb0ac413f505b8f4e14ca82cc72d20af1f9c3825055851609f2358c7e70d61414e146853304fa41463d3904f8f6e1cc281dd03b07a11dc63c887708d1b0f3c3b6868d0d171a2c001503ba0761db2826d03d0ed5412e1cd8532a083410438946958a661ea4349c6950d26000a824c7050fce1a12823c039001541161d390438eae410634486878d0e000a81fc7a3207b1fa43ab503b8d1a40e63d28532a06f120422750358fd21c4a618c399073630c2819c19d17bd40c660181d917a107160ce81c4a05f067c13d4439873a10e2816c393070240ae0d1824aa053109412f85430b4d) (ReplayFast.packedGroup 6 0xc8c2708681165e19cc1c78389011a1a6c3f780d101aa15b487f864f221e2bc206ac0df16ba035433e868301be0e241c980d104662b741098bd081ab19f434180d1011a1a6c3f7867f16620c8c2708681165e19cc87f864f22222bc2068c1a5011a1a6c3f787370e4219fc33e868316620c8c27080df13461a04597867307260e240a580d102a22bc42e182d521fe02dc32582910ada282c06a800b042a00fc0b3822f15b90856307867d0d060e241c08307161a0bdc5de40d5872a0e3c29280d501fd034606880df0d0619f44d18681165e14a41ca8393154e155c5d98b67027a00945e280a903c300fc8814151834a023434d87ef0e4219fc33e868316620c8c27089a30ce606c456e816720de1704325815100161154307867f0cfa1a0c598851f07120e041828b0d0c2e2c9c26b80af1755059e33f867d0d062cc419180df0a520e541c980a913ba012c12c821482a319fc33e868316620c8c27080df0ce614a428f8389070200fc02083f10ada1614326856309b20c2489e414b87260e3c1c48381214103460a5867d0d060e541c785250206282c05b8af10a520e4c06f80ad13ba2c645a780d10362012c56e414b8cfa1a0c58c867d0d0614a41c9839501be02b44ee8525071e040c5a080111415034633e86830a520e4c1ca80df015a2774292838f167a00440818a0a811b19f4341818b01be1a045978529072a0e4c36f808d1416126416d80f3001a02b44ee8011163102362928395071e03fc3ed80df0cfa1a043418b2f0ce614a41ca839303c22c8c24880d113ba02b40a8801f1556155c16c8b67173617e409e808c81a319f4341814b15e20784591816701a1049e043802481a30e541c785250206003433e86810d062cbc24887950d8219fc59884e10316268c3398b19084e1464872809509e22c9c02d8a9d01a2049c095800a83c319f434187490cfe2cc4191818b0d022cbc33980d901b62a7457a82cf068e0ddc33e868302962bc437d818b01be1a0459785290a4a0e541c9838f0206059c4ee801f015205442ab805b17362d9c09e816482cf037c341867d04ba096455590b515b9052e33e86830d022cbc0a584951631052e33e86830d022cbc36f812514160b5433f8b310b860a043ed86c1031619cc2928395071e17ec081800d029605444ee81e102ce025a0f0c6830cfa109c58c4167801a037c341867d07260e241c0825904a62b745748b190452109c890809100b6092a0a8c01f154d052e1ca838f0cfa1a0c3408b2f0dbe04945058525029603fc16a867f1662170c33987db0bee1d2437d83230316037c2948393027a023459180d901b62a7457a834702ca0ddc02d808b02a102363ca86fb0cfe19f43418b3109c2062c06f8681165e19cc29483950726179457a80d7153a13c428c816700b602340a8c0a913b9052e33e86810d062cbc16a867f1662170c33987db0bee17ec36f812514162e7c33f8681072a0e3c2928103001a1e543b0867d0d062cc4270818b165e19cc28f845517322c64553801f13ba109c28c83b708c20e7c2428b22824b0b540c58499016e03c206fc67f0cfa1a0c5988681165e01143508a0b031a126416d81e115e230a40a58c290cfa1a0c06f8a9d0d42282c0c689a3072a0e240a881050076048c628800b161a1fb409283410d4a2c9c37c84eb02d1314633f867d0d062cc43408b2f03c22bc42e1831d134619cc01d812300162c340928b2709ba185c3254c298cfa1a0c06f8a9d0d42282c1c7838101822ede061911683c307845db471d8f821c725dbc6a1004e2d3a0f0c67d0d06037c54e86a1141601141ca838f07120a5c14d81a50362170456e81e115ea030c22a8bb701c602bc0a88a5907ca44fa5dbc67d0d021a0c59785250a3e2edc244911c83c319fc33e868316620c8406f8a9d03c21a0459786a114160b6c0c680450ce6071c574834b049e0ddc89b8748979702bc5c4c03b00151d2e1bb80f30e961b863ef86e08e7314a41ca839300f202aa06fc7390d0619f44d1838f0702037c16080dd0015037e57a87390cfa1a0c4d180df0015052e52c84e1016e052c88980f096a71d2c1bb46f196a603bc5cf40df8cfa1a043418b2f0a4a147c1ca83810de2179459180df091202cc0c04739872a00e462846f18cfa1a0c3508a0b0a4a147c37880af01662edc24491428de3147c1ca8381030203040f081bb0cfa1a043418b2f0d42282c16d84990cfe2cc4339839507120e048a381510b8229642fb84e106461f643ed86a50d361ce43f782b70c960cf48a041e18d0619f44d18681165e44ec5c4800b015e078454e80dd01be2bd459185e5179630a439890f118ca0bdc58641e18cfe19f43418b31071244ec4d18b89001602bc1ca815114b20c8c3508a0b228e17040608681165e0b6c24c818d0ce60e4c1c783810de21a6c36f87490fb603cc2fd800d0a7a083415f8aab15ea078488f46f18cfe19f43418b31071244ec4d18b89001602bc1ca815114b20c8c27086a11416451c2e080b1031a0114339851f0de21fbc0a4864b0216183c26b8b2697131a0c33e839507260e0401c803b1712092c0938ae9153a017c02789dca28f14940588458a27719f434186a11416268c5d5913b1712002c341867d0a4a147c1c78381057a2bd40638b23228b11142445143818e2c8a5c4c67f0cfa1a0c598851f0712)) (q (ReplayFast.packedGroup 6 0xf422d2c67b0b491d0e3a987428def1d4c37b47458f3a1dea380c79d0e01000e3a280028e6b1d1439a46db8e8a1b6a368c7450da11ade3a286b68d5f1d1435746ed8f221bb236cc7910db11b3e3c886ce8d6b1e4435a46ad8f221ab23bcc7c10ef11ca63e087288e471f04391478b8fbe1e2a3b1c7df0ec51e3e3f8878e8e7b1fc439e47a98f6e1f22375c7b70dd51b363db86cc8f3f1f443da46b38fa21aca3ccc7e90f591aa63f486a88f2f1f9c3e345338f5214ca28cc79f0a311e563cc85188f271e5c28c474f8f2a14623a6c7930a310dde3a783768d2f1d341bb40038d2e000a21dc39d087505a60c4816882d706240b541658312059204ac18f01292ebe0cf905484fb067c13e41c3833a070a0dfc19d037d07060ce81c0874f0e641d3416d831205b24eec42513b91e3627d878c8ecf19fc3b346df832a1b7a25fc18f097d1bc626f86f0974b19ec8804b9f833643b25cdc2e5216102b60cb80ac814f065c05340a5832e0292055c197015502a60cb80a8829f064c0a741538326054a0c2c191030906060c88180973319ec8144103832a040a07ec19501f903fe0ca80fe8397068c0e5465f8cfe197a306c6810c1907360d181cc839f068c0e741c983460722305c6810c15182634086088c0f1a0430346058d0218120dac1a1036906ce0d081b2837306840dc417f832205fa0c1c191030519c633e86708cbb19fc32e465b8cfe196a32cc67f0cb11fbe0cb87ee8e0706543814b678666431a38dc7df0e351d461bb851920ca1d423a3c74706ed2d3e1bb87530ea12d3620b83ae9667157c2ad8fac8ffb0e642318b328e4f1ff43934b41a07a1c1a59ec19f20d12cce25990768747410c1d14a7988da0e9a4ebca7900c2275a598c5f10bd52cbe26683da965b19fc33e84cb0c652c9e1cc83a7164717ac58ec75b0fa71edc3e941af833606ba58dcc1516332ff42318bee84ff067c13f47578fd21d5c58bc39907451c1629990f30e092c3628f84d90166134a584c399210a071257bc19f20a12bd611c87010f3a1caa573cae7174a2f941598be0954f1a0c340867f154d27d607789f495e302bc0b780ea95d30e6482246158c2a18642354ae797ca0ac415a8bae95bb1c4c0e14ad988da0acc57b4aab84221612554cc6308aa31523d5c7ab0a652a9e5968aa90a8a2c5a54ecbe318ba0ac46114a598c36185c2354a57958a184c56c47a58f4a412a523c19d211d2886030806314d5276e299903f07451b9e53489da8d4703d41dd86a30dcd282e0088259009644ca2e8c5d10a75277633d825f0a8616a23f7c43504ea02aa3c6c42b15cd169e33d85a68ecf177432d47498cfe0ba42ec860882ab064c0aa473784da08ba390c3230c991c6689286dc8e07036c17086de8df314741f846f58ac21682378c18b062a043c0a346ef85160a3c70446c585b6126428c86c501e11b7e24f80fe8d9314a41f846c78e32070a235d08108d5079e16c81e68d4b1b24351c7530ecd1a863e1869b8f3a1b1a25fc2610852024a235c67d0cfe1a04599846b0119121e01d910a88d743d458d43b7890203921cac18d05b61264078912d0bf50a463fb81678f3a1bd2047c08f14ae291c08a8a20811f023c545810b161105465de8c1b05ee2fa20a5c6a30e05037e84885a8811f043c0848a9a811b1a0c33e83950712037c046815514b1023633e86810d062cbc1c9838107120e3c04680c1029642cc5058529072a037c05689dd0cfe2cc404781510b862bc458c8b4f00222cf40258afd15b90546047867d0d060e4c1c08389071e0234060814b21661bc4505408f8a52037c0a883f10ada19f43408683165e0e4c1c08389071e0234060814b2166282c16d8499072a02b44ee867f16620c8c270818b0ce6149428f85c108aa193c3f7869b0f2a1f6c2fb84891646119c2358b65169a023c28c414b82a20234060867f0cfa1a0c598832309c2037c3408b2f0ce614a4292851f02ce282c24c82db029617041f8856d08aa193c3f7869b0fb617dc2448b2308ce11b41d68c34829719fc33e868316621384191800d0296059c5058681165e126416d8215016e41bc5784215831608520a5c08d01821a0c33e85250a3e0e541c78381020a060454e810b02962c9a10ac0f52226051a0a8c2910d0619f40a88b270086023410a86830cfa0eda10ac4d101821a0c33e8525072a0e3c1c0908b01fe085454e43b79346002a0a8c6830cfa05442728b23011a0304292851f09ce2c741c0839509d62a740c2840b090e10dc33f8b3109c20a4408283bf0a22016c03b89dd00f62ba412983b70d4a1e3425f860f094e02cc021813b026e0e2418243b7811a030433f867d0d062cc419184e103160e4c1c7838907021afc3778095028e003407790b31415054633f867d0d062cc40a88b0d0c2e0eda0a8c15108c112f6114858488c30e241c08304876f0a4408283bf0cfe19f43418b31064613843408b2f0ce60e3c1c484bd0f1a1a943f691350c950546253808d018219fc33e86830a4a147c1ca838f070215ac31985bd0582122457a8b23018e0542148c08d01821a0c33e851f072a0e3c1c08181153a059c10acbb71415059e04680c12261052e0a5815181fe282a0a5c67d0d060e0428f808d01820e540c08a9d0a4a031459180d588821222068c32309c2192c87d85f6811b19fc33e86831662) (q (ReplayFast.packedGroup 6 0x1a0433f851f0b8a134c59484b317f9171633f8681134a157c1cd84550f421e5c2e28c0e8e63302425ec3e317ee1cc41d583f3082e2ddc01a84bd1836157c8f087a4897b46a439883ab082e40b42b08393071e0e241c0853b0b7a42a45fe819f09792ab60ec81c0954f1a0433f8aa70a8614fc55647318e622d148f24c6383da06d25a2c3e30a52147c20d856122511cc61cd90810e6246a411a8393071e0e241c0824b2066479403c8c0317de2f7c1f783b316ba2d14018802503a241040e04be9851e06b258cc1a30a752c568dc827c8e6346c48f18b1517d214c425ed1e50ac610dc1cd91a90d0619fc25e858507de2d740188c6316321cc2631c38907260fbc1148b5d042246a41c0824b16ee42246318b4523cf07b40124b1987e6305411a8393071e0e241c08247082e07845ef8bef16322b9c5844be987de2d740188be9033e1e941f991e4a10f07640d5908703812c5658a8c1aa3c72c548f18c1aa3cb1a0c33e91a6a3c72ff42b185bd0cfa19fc31a8389070218cc26783028d1b0e6c346516b83a245aa623c5610a7531061ce839b1882115462351df8be2311a595c6810cfe2ca43098b04961f1a0433e8b2b14b22c3a58ac3e317ee157c1cd91a90d0619f42b0859907e62c541238b77006a477c8f0c19f17d1477e1f18bf70abe1e9258ac3f307260e041259033082e14cc8ea8bee962719fc33e8aff162a184c58951dda35e16928edd0b5074d4766341867d07260e0412584110b312cb62de8b2ca3af1a0c33e84090b3147563ae8b16a3a71c340d551d180661a4a8e7c0dd030147360d0853aa39743e43a751c9833e14ca8e3d081180547162598438a3870f4c26951c18c2203428dfc2af15ed41660169058a37b00b463151bb8ff642628dcd06708791c1e3839035038546de3cc854aa36b41040e151b3879a1d5e3ab876aa3630f8c5fb46af8d5e1d7a25ec3ef097946be3df8802897b1a0c33f83930712068429b84bca35b07b40e551ab8ef2200a8d4c6830cfa15842cd51a78ac216628d2c2e30c15468e1338bcb01510dc60c787950f261a7c370809506e203d28d0c0a9014e09c4013519f8652054a8cec333045d466e1af81828a8f17c42a3519986b2465e17082bea32b021403f82670159464e3c28438a323118c1d346b78d6e1dca8c7d0f91519463609d8136a3170a8c0e651898562070a8c3c3550605461615a81c2a307098c0da5181899e02cc89f517f870a0e2c14d517d84d608ba8bdc2b304fd2d961968263072d1d163a2837696c72d945b18396a14f159c12290a6a2f317c42a551778b72177431d41bf856206fa8bac2b1205d45ce2f885c6a2e309cc8b7c4310b6d45b625180fea2d70a040db51698562459e0e181d1226f44dc0db5165886600928b1c2110369458623183a4a2bf10b41d5515d83de072a85fd0bf0ccd456e233843aa2b3167413a8080a163119c858515788b60eb28aac63d0c66454e195865ea2a30b8c304514f88060eaa162c3f707990b0e162837b0585453615a846d0bd535ce15a82b11ae5452e1588ca8a293154c2a782ed0c11451e1018608a28707646385141898614b289fc5bd089d026e04d8058a27b1d741d341f783ee44ee15c81cca26f0a0481747a5879a1db43d251358eba0e92898c56721ad07ce11f81f3039544be09881930a5918e615990fa8c6f18e429a8636a23f075c0d5511d87361a4a88bc70106ed2cbe59787d4a2271a7440051118e021d02887c49b0a59442e2a9854f05da440e24e8608a203129c21c50ff8e7a2a3287ec28b035d43ee145902ea1eb0afc879c2e101c943c62f58545038517a62f585e90cea0d245f18666a1db026401250e987660e92873c1d10369439615181d1039906ce0f681b2a1bf2cbc29950c787ee0f3482683a6a1830e9485ad075087542ce07780cd0dae41fa858c2b32051428634990978e6640ba847c1cf039605d4180c2df05810bfe17f830085270a4c0f581b6a1170a34817430186020e5a30fc61f0a75421619b8154a0df19ac2cc47db8fb643e43255069847e41960f481caa0b30224026505587ee2ba2829c46308ce38fa828c42d04e616da825c1df035541163c2870ca07f091c0e54c5185123142814c28d1c1310ec833902e98cb168c2ce4c6381121a2c359804c98ab0a2c628d02f20b206ba61ac7a318531f3c2f54c238ace27ea5f2c327045d2f8e3cd880497c30acc5984bc58e521a5a5dec5f10b912ede1ce8002976706845e54b2f8f0a10ea505d03d074927ee0d090d68dab40bc36a80cc93cf19842f447f1896a10e23f4c3f7074d1f9e2d287bf0f291f7e1a490c08d47125c35147dd8316437a3e8c18b21cd1f260cf90528f8f109c50540d18cee0342362c18d0d891f0633b90fc8f6f137c89747b593ce27ea3d6c18b212d1e760218b2e872b19e41ca47218cee1c823c8c67921fd1dee34090e88ea70b7c3ee45fb8cf217ea2fcc6790bf105260c58148828f062c0a346658cea1992333c6750ccd198e33a86628123063c04845f78cf217da324c6770c9106ae0cd81aa874b0e641d241ad833606b20d4c19b0351025e0c780968127063c04945a98cf616a207ac18d01e903c60c680f081e70634079464b8cee192a327c6770c9d191e33b86468c9b19dc32643cd87360f321e7c39b079d0f2e1cd83ca87930e6c1e443d18736) (ReplayFast.packedGroup 6 0x19fc33e86370606010c1ed83f3165a2ff460a839388c6476a0a8c08d024615ac5968bfd0b8a2c6c5f7907d07e641c2046cc150246198c29a907b23ae2fbc1cc8c1b011a29641f9815117fa2c6c83b41518cc614d409191d717de41ec1cc87311836023430a8a5907e61a0433f85bb181e47840a886410f461334235903d165217841d3408d87120e041828c1b0726023409186630a6a1a0c83d867f161618441e98b0287271a0c340854f0726048c331853520f60fcc8eb8c1b097a1cc42ad8c0317a22fbc0cd83990f461e8481e9057162e150c1f28b5d03550e4e25e8c090726084409186630a6a41ec29c852503720f542ea800b089611621c9c123097a19fc1c9838907021e341f2822f060a2b2252bc05500491e365658c1b0c22048c331853520f610448eb8c1b097a19fc1c9838907021e341f2822f060a295a565c1230cfa12f41c98389070211ac2b883e5045e0c145654ae595422a62571c10b14892b7e01686928eaf2b8c572861115c1198e33181230d0619f429d81a30ead198e2b481228b8b048c2b491d68a5307b40e6420f83a206da091caf90246083a28fc8f511da15c446c420f8a5212f41f885c5041e14e456f4123824619fc33e851f07120e0405880af1625048e0918baa89130d3c333438f89120eb2091c12318360304331838f0b8a149428f83ad228a2b7a1c7c00700120e3a56fcb89163d0e3e33f838f07022b7c00581a3057a2b9c4a64b218ff6199a530c0b3099e04c2506ca0d14ca043c5304b1f8b8a19fc33e851f07120e0410785bd16270c0c26a8636961b02640114af98246306a56fc7310d060e3c1c0800b15be068c15e8ae711fa15c44a44adf897a002c0d0910c824742040914add8b4e26963df87e088c3067456e4123897a30240918b0d08c1048e601812317ee157c1cd86810cfe190460a85f1134a1e8c82d87990f52152c8b981d1050206dc25e86810cfe0e4c1c4822b17a2069c56f44619806048c307851f09a62fdc5fe84b308c22c4a553c5a70d4202522e2c5c5238d1b1e0ce846d056a1b1a550cb070212295254ec6bb00d91a9635283ba8e0b066c38281ac951712d421e4a47806e0f424edc69d0f25270e82d87b3a09e40ba3d2c54303551dbe02080848ed3014c03e4757a3b2166a364c611151519ce32287508b8b048c6188bf70e6217145f786730aba1b245bb873987ee1d5c84146c98cfa1a0c2cc85670b3e08d42ae853d048e40cc1c9838f07120e0460d8bdf0c8240e4523879f03a240c48b185768ce72fbc5fb87310aba30c409183f3236600044ed4663897a1b222e2cc0f02462fbc22a8bfd163643020dfca0b0efd048e341867d0a52147c09185c518622d142b3859b0b3208d420d912917ee12f434085250a3e0e3c1c086630b7a06fc2428c39057e2a7457c46638d0219fc33e85250a3e0e241c086330c6a0c0c26784851636263429d41bf8aba40cc292851f07260e3c1c483810b7a1e8c2429035163642a460a8bdf164206fa2e2c5c51836159c83d84170e620e4c1c7838907022fdc8548b77073615740cf8533006a4472107c5671632083a2b9c2b31869048e0918b1f0b8a306c107c3ab0d0619f41c98381082e159c125859a82472c7c29f808d0ae613a424a85450b8a14f425e86830ce60e4c1c783890756048c3b4820f04562a9c0e58aa109ba0c8439c89c3031e109c3a7879b21f2201432585f10cc51da658f83ab0ae6129c29e853f0a8a1ecc2e28b8f0b2a14ec3b4876f164a313461187a48ed312f43b48c60964b0e6c29f808d0cfe19f460d863718460bcc5924bd5882e0eaa5c7c5c50d0619f45c741238b8a1a0c33e8123171f166c2b38c1a8247048c29e853f0a8a1ecc58f83ad075615cc25385c50a52149428f8393004601e40548c272346121c2444123963e0eb45c78bd5039a007c1c48393097a08ac2b984a70a7a14fc2a287b30b8a14a46138c1f024643341f84b5d98122f441098b5c983f19fc33e8c1e984f0e2433f867d07020c0c60fc63718352f5658f870307592e3e4ce81ed0e0607325a2c5c518352c7e2e28c1b186215cc253853f011a19fc33e863705e62c7c2dc87690ede2c9660a85f10bc62bdc6134b1f8cfe15cc253867d0ace18ca554c7d90ff619924cec1ed004d264e0aa812e8f671a0c1c9838f0342068c10388ec8ae715cc3984769897a16e462c85f118b915ce29f86830cfe1dbc2b987690edf15745fb47698a7e2fdc1cd87690f56416c3d086d120da1ecc2ba8321132613843b7499397ee0e6c29f808d092a19cc3b4868d0f56416c29980370da241b43b883c909e62aa43b7c43d17fa11546078b8f0b8602fa3b4c38f0712067c00083cf0ed21dbc3d9906d0aea10f41088bd5183e06e422a829a8f4b477c62545c58c1e171404687310ab61e94308864113262672554c18b0d1a0f24018841f2195264e5928c0f18821a0c4c9905b20da1154554845b08722ff2554c08d0d062c7c2f0843d15512c96307851f09a62c3622a8c0e933b12f434186810a52147c5928999161a13645c483f08ae726844ce8572965705a40a585188f4b19fc34185c5133a2684398855b0ae71e843d985728b8b171425e8c090a7e19043d28611181e183c1c48381060a183c28f8b2b161f115426947a58c1e147c1c48381181e115418284d3161d17165fb853f0c1e)))) (q (q (ReplayFast.packedGroup 6 0x86c110829e8003410400081cb184e460c043406f86621d9a000c0712082000403781cf03662d945f741b3875e16742cf85670cf901be820824500dd00068208071184e06cc0f481ef0002457c2db4001833e309c82081b300e231842d181d103de3e442a487af0ee20eac1f98000836741040e58269010f41040e581cd06b2309c0cf8c590d5606da038cc27208201c44068087048646b2043c087184e01c482081ed188220dc0e64087984e4104038880d010e06cc11e91ac8367309c820807103da20340d98243039506ce613904100e207b4406819f215206cc1178099103a0082043cc2720823104038406fa082021c0e3806e800300040cf853107c6313241bcc27033e021c0da81b7043a1aae16e90a8810f4104613819f03d207ac8544071833e337c820880d1f16309c5b286b9048e41a40e5915d03a207ac7c883b3106e1ebc2a4854b0b4601c47c985610b3a166c1f9835d162e312c14f4071833e309c820880d048e45747c886b90ada01c4565859d0a0e0d747cb86710be227ec7ca4071833e3e2c6139041101a091c8ae8f910766066400085310ace15a47cc8f8d00e20fcc58b87590eda414456483d100163b1c2598c5c80e3067c2b48f8d0ace3e647c58c2720822034123915d1f220ecc0e581d10d72167c5fe808700361aac353876d20a21d54042807107494146000819f0a6200fc76384b9079d01c61ae880d033e3e2c0cc80710a16002c06e8e630302119462ec0b31f1d2ff635c835d048e020c48ec50b0ce120de613819f1f164104406824722ba3e441d981cb03a21ae400085310eba1ab43b88bfd162e0e9400d8041007e0fcc0438f8d1d8e020c41b91710b3a0f3c2b384b91f3120de1ad8199033e158437a853b180619c47cb85bd08c63e3a40bc49d0c0920368208c2716ca2094613880d033e363c7c5904119be205c0da81ef1f220ecc41b83e51f1920de2988738902f067c6c78055033e337c0cf9041184e088410d891d2152091445c8e63039e0a8c1ad88171f2e0fcc62e883698c71a9c00d4c5d833e3172604c46508752476613904103d606dc82088c785ba0732406c19f1f16363c6a18c2720822d94412880d20d20292412c1ed18c646b40db8245104a023245cc2bb039d20de2368c08906307341ac82dd011920368208c27033e20348f38cde901b4104613819f001a022441883b31f2207bc5e885d5101920964ce881d85c20732294c3630a16060a0d9c1b305ba14a2406c089101a20c400a881c902f209446388b9102d209648e882500ce20da48ec05f11722472820c19f033a3d6281dc4fd0c5a19c2816c6370c7a16e432f4c398b32168413485b6986b13e41cb4c31886602b245cc06300c222e22e5c6410b952136259843c904306e417281b480df01bc1f98385184e067c0ce8f591882337c8168d8f104208846a180a5011220c40cf8c27033a3d646208cdf07563e2c1d98f9103de3162410c19f184e06747ac8c4119be01bc1f98c391f2230d40cf8c27033a3d64620902d1b1e40ec7c99041065e0cc461c8f9100de0fcc1c2905118b20744410808700b200f47c683f7186120860cf8cdf00361ab43d7854907d602ac4108571109941460cf8d8f19be350c0528089106141060dc8c26a07701bc0cf902d1b1e0fcc1d58f8b07ee40ce1f18f8ca063022400d502d833e067435c8f58988307b462c46b9848e073a037c19f033a3d640e6819f184e318462086b91a86088403746b9833e309c0ce8f5903da337c0e88235048e363c04486b880df31840cf8c2703720cbc0378df698c3067c0ce8f59184e07bc7c881ed19be2d941d98f8b07562fbe1d6842b15f101be0cf8c27033a3d640f68cdf03a2000429881cf046a091c6c786b9010e02246a18059000a00f47c683cd0ed61aa435d801d00de055c5f74c5d81de37da62cc1b5065a06da625cc27044600040cf85310eb21db462585850aca31361e68f8c9897309c1118331037131060cf819d039e3d620e4c1d1039130e60f781cc986b0ecc618c3ab1f151c8e391873e984f066c0cf8f128d730004036801b0d4e1ae260fc3b3183703bc00e4b258be22c942a54c1589f614042274c0f899644fa604c3a716172c2c0664c038a12142c2d04bfd8eba1ab458b801b07e6021c0404bf784d60c9c14f4bef833e03b407780e31cc52f460f78554975707bc0da4b8f887a2dde368878696cb067c5f34b5d832e06540f68020968b11948384b2d860a04ba504c1970322065450489af00c227ba363c3990d8d2ca62c283310cb52c963ae87ae963f14c42978686963714140bf4b13819e0e9c585c6db0ebd2be624d8ae78a020c2a565c59b0b4241440e54ac98abe12e41e84a8d873640ea52cc19d055e46d23c6c59900f2166a33fc5710cfd1cc624e860a81ab126c06a4683867a0b24546468181ae03fa33fc25b0b4919f628186148cc7020c040850501c20d6c01f81808c2b0d7433845d5894a0bbc08145c584ea02b2296c4a501fd149632e8567097b435c32f446b8ba60cc429d85670cb9112e1b0859887ab16ac2ce408d811a2d921cbc08d221d0e26046912e870302348a042ff811a0bfa09ac08d02690c3604690d886170234296429f811a0e5a14ec30b06f20c320a8c29f07060a72091c0430605023604685c517dd0236091808d0ad6054425383890702) (ReplayFast.packedGroup 6 0x108c1298b010b1e2b82549c19713b2064454181870b1a162c5708b0104a613d42118750891313dc24447db8fb617ea321c3870a4905760ca8589140e18fc582849905b612f40c98a3f032e27640c88a83030e0e1c1c882610852058c550865f02ba050418d831f027e050c5778ac52266003c8828aa282bb255c0c88a8303260d3c321808e8283057421482610ea20ddc0a081450d361b9425f815901e10576130815c82c7098424c82db06462a4c0aec16302c205741bb869b0dca4792549c32309c210a4130849905b61d4428c815f02b6446c25f813d0d8918fe25e8589032a281c293838d0c7e0b4c5778a498bb6182225ec58912ae0644541837103260e1c33a86771672023c5508621097918fe2c48a55149218fc0ca8a07032628fc0cb89d9030e0ddc5108afe94ab255c0c88a8303260d3c1a3808f23de2bca524c1930b1228fc0c88a83070e0c6c1918aef23ee2a82510c6e50d36125c613463f832e276412e82611546478458145898322276c31f81090b12125c547471d8a4e14841c6837f0d87468c3044589832218fc08488cf032e270418a89db06e20e340c38193070e162452e800f04ba0b5c8fc808f14422a5433d842914920cf453d91ef152e150438e9133012e02dc3618a730d3a1c6c2fd81e70b82441a38ec2d704ba003c0c88193070e0e44022804b027a283407a82330dc6069438e81e694930b5c12e800f06ee292434d8a549443065c0c889c1030e162c2c68a93010629ac2118a21067e2cd48ec51f993b60b5c0cb81910212270412e800f062a061c33a834314922d3c1bb813d100e1a6c04b85110ccd16260c8863f0212276c1b88589059a0b6c1698a7b152e29cc8f091f5152947de2ec865ea3eb0644084819713820c54293838d0e92182c8a889f1153214f42e0864b0fea47ce3df8770a3df149c290837f234645422c4c63f021206442c4833f067a29ac53d91eb838e0e341bf82be94a7190c32f45898c7e04245298197032227041b8818703260e1c8f5825304c229ac54a85890b1e16345478a93011e40b421384f30cba199c4f88be2a3d718fc0848a53032e06444e0831513b6061c5a983770dc21a6c5478c278022109c5abc0f514ab04f404b4a53832219ec33c8a9523c22a5a524c00f04ba309c07a463f832618fc52a8193070e197432f88a32261190e290837f234518fe0c8819314320d040cb89b713b618fc18b8b5714a60b6c24c86430c6e292429e91eb04a60984518858d14a147ae24c82db0cee064c1c68187070e2d3c3f285fb0b82170c14d8a3494930b6c0c98197136e061c29583910b6e294413084292126064c1c8852b0b6e294429f8a488c8719dc0c98197136e064450c83710a42061c295839106fe317c338808f09ee190c29e85b714a2098485f46438322064c50c84f70cee065c4db818723d629441308429169e1d443f286430bf547ae0c88193143213dc33b8197136e061c3338801100a201c34e8b4f0bf6094c3218a310f36163c2118a4a96af18fc4ed91eb0c6e0dc40c98197136e47bc5ab91f1802229228f7c197032a008a8f6c029001e2d5a8f5c63f0a4e14841c6837f0ce218242b385b90c750dc6290837f0c1e19c41b851e9832e06444dc82611509290e0c88193150e042c5214ae38322064c57151e7832e06444dc842908462a142c58a7e93c706440c9819513c6042c4f551e5897e04f407851e394a6042454b49f18212138454c49db8322064c0ca89f1021227923abc67905b612644ed85f886e30e1c307865d032e06440c381930a560e440ca808f0cea471c8d98a8313b22c1c51f8a0709ee13848f1826104ba094c5818aa30eae16dc2a6858f160a2bfc58084990022109c030879506e21a7c09e8090a3c7064c51f83870c1e197458384e10646064454184f7069e0654503819713b219d40c391e315fe109c24b8750a3c7064454184f7032a281c0cb89d90cea149c1c6818705ae0b6c5518b0523c22c0c214860b0a7a169c57f87c3092e1e6a8f0c52b0722477e2a685b6a3b302548ebc69f0d2d445e06182cd222e05b28e3c1910326186c3098ae4a36706440c9861115c72b8c54451b188c610ea08dc6e9023546b62518102a35304840a951a3a26219c28c1c0e10a0a06028b9c48f09da14628b1c0270155455617485db0c19451613680aca28300cc001512f88ae0c2a894c19d0005447625180fca2330cb414b511188560f6a887c5630b72194431d479d821e09f229ac0b30f3a133429a844ea21b15ac8aa50d988562be489f50cb8ad20f6a3d3c39d0f4d43061a082fd222205aa854c213035542261c6819106fe0654548c2bf01c527b60c8819513da031c5485081a1022d6a5dac46308ca2ed2840c02d16e941f623282af205141ee23282af167941de0e88554a0a3065c0c8807ea083065c0c88c61881601fa626c02f07ca2d6a625cbf3006a2dd2596c0b314c22cb21dbc191032a02c41db4c4196b600c45f94c278dc22d4a5fec4f7069e05aa5f7c3230c951a46348827e918f0b9446349af844a06e241bc4b70871173e2a882e90b9e0a6a118c9bf018626ba116c22d070a08c2406c2dd036d1dc613084290b4d1d9e16d849901e6446404a46ab80be0d2c0b6459f85be09940e3820c8a630b6c2fb42218a16061210ec4b70879086e24d83ac810f088c10e829e80e3)) (q (ReplayFast.packedGroup 6 0x65c4ec8195140e044c1b6836f063e050c18d813f06462b145778b070afe2c0c2e9800f03522a8c2e08b9a8ba7065c4ec8429032a281c089856d0a4e025c899869b09321f0c32285a90a7a45520d4cac5022615ec577819713b20654503895712b22d940078aa30d2606c438681a90a76174c5ec40df84c210a406f47e78afa46ca323c1170fda044c88785c10ada06440c986c9011e175c0c8819314260d3c2758ae3236613743f386468fdb044c88785c1022e15b40c88193021e0454364808f0c3613a41a185d7143e0c5c32487e796421fb23edc191032629440848a948e3b149c1c6860b0b56044a364c52106fe19c2322c1170c8a2c12361c1170322064c57246898a4e1162339c6890385192e83086cb0d0919160c8819323c5190e08b819103262bcc53a810b146d1886158893e8beb158c30f45f38afa16622c9c5970c6d16462b085ab0b3515be20890ca8a4b09842d2446b84c210a43f343bd80222b0a1b8c1ff0369057e11a807c82bb057430b8613153505763648a82822f06440c981331775044e0c8819302662eec293838d032e06440c38193070e06541b8815d0226045408789df1366057c50d867b04c210a41de8117011e17cc1a1865d0cce287c3ff88030ff6137418b90f90f7e1d3432585a70932170429e860d1439045e0ae8113022a043c1de81930322057c50d811706e211ac290837f0ce2159c0c98197032226cc214867b110622145b28187070e1a4c86b865f143e137418b85330e9e15bc87c864c88d7064c0c8819513be220c24c871d14390ef60c9815d0226043c08a819111060e1c1de83170622287c508846b0cbd0ef6089815d022a043c0c8819309d2023c2738a170b2e283c19f819513be220c38e8a1d05b6065c4d9815f143610a41308187212608ce29f8a1482bf0574089810f022a06440c9815f09d2139c047858b142d057e0ae8113022a043c119815f0322064c441852b072216dc3218a1f09ba19dc29e8197136606544ef81870f261d8c50a8011077908ce0c881950326277c24b8a1482bf044c0c8815d022a043c0c981971366109c50a411382ba0dc40cb8191030e064c1c389e30226284c4dc88c30c42057c52182db046614442148423150a29fc2c5858f0a4a023c5338ae3069a094c19190be846705744f1815f1486126416d86210322064c0898a1309be065c4dc8371030e08cc04784e90f361464402911b15f6199c1b58588846718840ae89e302be290c24c81910326044c50984df030e08cc28c8afb22360b6c0cb89b90b22163453382530b1116460c881130c4205744f1815f148612640c98a1309be061c119851915f6446c16d8197137247a42c444b195f6446c5ab423382ba057c52181910226230c290837f09ca12c42738a8114fe162c54282330b2217d42c986708beb06442048a7d0a7e310a2c9c5270a420e1c24285bd152618ea119c113032205742738a7f0b1614f408991e903222a140ae89e302be290c24c82db0326284c26f88c3032e26e41b886430ee22b8c3e187bb06461a6c87c87db0e4217042e1857114de08cc506415f8c42064408988c302ba064c2c985f502be13a438e808e8c43064408988c303260e1c33a8677011e294c54445f58322044c0ae89e3092e29f22c9c191032e26e42138a7c82bf05740c881930226284c26f81971372278c0c3879b0a321fdc88d8afb02be2a148f08a5b14fa097416b8c2682bf05740c881930226284c26f81971372278c1b88527071a0e1c2d1826102be170432f860d15c61c842b88a0d046629bc1698589984e29f2119c191032e26e41c683870466011404b800f054206c452d4233870e0e4411981b10aa5057e0c8819314260e1c5f78a890bae197a089c1970326057408589b50b12290421482610322044c047867502be13ac4f183710a4e0e340c383870cce200c40287bf0b4e14f42f9865d15c613743cd84991486164c30645f3870e159c81645938b821ffc87c819309ba192c18e85db146516260c881930226023c33a815f032e057408589b5112e13ac4f183710a560e440ca85b70a7a190c3338ae30c6e2004402880709ba317c34e8589148647848f68a228b13065c0c989b5030e0b6c24c85fb0f3619142118b4f147a094c2c78a2e8227057c0cb819302ba042c4da889709d60dc4293838d0322061c0898a410b1a162c2c38643145e28f40418a9715c6094c02f842317022e1c33b9131170a18245c18a430be617d4339411382be064c0ae810b112e149c290838d06fe162408986c31485044e0cb8193021626d4517805f0852098433d8899022613ac4f18b65030e12642c9879b0e9a1cac3e191250476169c3558541018646d22c9c193070e137452285930cb916262c4815c8b27188454b45898326042c44b84eb13c6164c54b85890e3a290a2c4c4990b112a5e0c98897070e13745228a938ba2197a2c4c197032626d421482610cf6061c3cd87c30b4e12f629f8a3a82bf065c0c9815d021626d444b89e303220dac1a7815f02b60d2c1a3808f145e28dc2c691ef1482290c2148767001e47ac511415d8322064c2c48a8302ba2c0c25e863f869e0d2c047858d15c112f60c98589147e0644541895702ba2c0c3218aa1064613840ca8a070c7e2c1424c82db097a065c4ec8371030e2a4c04784f70cce2014403879b169e) (q (ReplayFast.packedGroup 6 0x158c31e85bd0d1108661c3860f0cb646ca0b1c011084e0586258851882bb041c0c881931426137c0a1811713c60b6c24c867902ba06440c98a13032e26e40c391e70a32446c57d858882bb064408b810713c6050c089856d0a22139c53f858b150a06440c98a13032e26e416d85250f86288453e4143820e045c0a1810b0322043c543819513d6044c0c9815d221e1b242eb808f2366176c53780b71745057608b81070286043c0c8810b150e149c1c686088287041c08b81430322064c52181151439050e0838527071a191c3044107820e050c0c98197136e09645158113022e28fc13085810fb505160ac8161224e03ca0a1c1910326041c50c819513ca065c4db8a3f1146045c089838d070e05740a1815904320db41898311145628d42bd81450c8a12640b180f3001e28940d885d10541058e0c981070286064450c8197136e017c51880611496165c51f8117011e058c0b0834116421b7210cc1910326045c083815d028628640cb89b700be28c40308a4b0b2e023c33a8159147e0d040ca89e50a4e0e340c3821905ae191417ac5d70c110b5e24c82db0e9508660c98107032e26dc0ca91f113c9058e0c981070322286408b8a3f022222945b281628287064c0838a3f022e064450c8111114a2d940a181638c1e1b2404786190d29050e0ca8193020e27940cb89b723e205740a18193020e28fc0c88a190682065c4db81130a4e0e340c380950d360864322860902c61d248878a3516720c441bb42198326065c08389b70286064450c819513ca0e341bf87670182030c1608a3882c706540c9810713ca0b4c0a28a3482bb050c0c98107032e26dc0ae821902c6025210cc195032627940cb91f1136d058e0b18193020e28fc36183170cee064450c8341032a2794089856d0a4e0e340c386c10d3643e41bb864905b61704304864482bb041c0c981911432065c4db80611496017c518811702ba023c0b18143147e044c2b6858f091247743ed415d832606440838a19032e26dc16b8a4b02ba017c2cb8a3082bb041c0c986c302ba06442878a3f062e19dc0a18a19068206544f28197136e228c0c3821885af064c08386c302ba06442878a3f062e19dc0a18a19068206544f28197136e228c0c380610433445c51c91ef0c8a0b6c34b869f23e202520aec6c302ba058e307852106fe06440c981170d86041c51f86130ce2023a0aec193020e28fc18b8677032228641a0819513ca044c2b68527071a061c32687f9169e0b6c1698645149228d20a1c193020e28fc0c88a19068206544f28197136e045c089856d0a4e061c28b85150852108c3ed8a4b0b0215f43618a2d028619343fc8b4f05ae0b3416d8a25147219142a691a48287045c0c881930c2605062c5808e820f045c08381090322065c4e089db02ba058c0a18369022615b417a821913e21b0c39081410fed086608b810713b604240ae8163028606440c9833f14d60cf453d819713820c54089856d0afa1f6c10c85831419174e2148524843310a402582170e4a432434d87bb012e16a4006800f0a7a167c52e41638322045c0838109022619ec33b87db0afa2a620aec1970322045c08381091382094c1308a6b0fb616340cb8191022e041c08489c104c21f6c089819304b228342bf86c30c6e057460b41438322045c0838109119e276c0c98143059a0b6c1698a7b0c8a29cc8f7808f028a471c38e91f50fb5051629387488287065c0c88117020e04244e0831513b6061c1bb814194422a3a083c11702260e340cb8191030e064c1bf81951506281c4ec81070432174c32286790932058c88786c9011e0d3c27b81411606050c580858f15c2094c02f8697222e1ca4321823b03760afa0a1c187022e0644541819713b2065450385d30c8a19e424c8219020e064c0898163221e1b24047834f02822c0c27b81430ada108c030814504b22b142bf86c309c21e6c3fb864e828b1a5c3a8869f028a024a0b1c195140e174c32284990cf20864083819713b206445418957022e044c0c38193070e18fc581816302822c1c1a7865b0bea023a31fc1911506045c0c9863f0ba6191433c82190286041c089856d030e1dec5a787f90afa1b0c270864e8ef7065c4ec811304b2160456245d38432050c083819713b206545038117022615b4293838d030e29542e98b370c1a14f406f8b030ef62a8c014800f16a1174e08b8a550432050c083819713b2065450381911506044c2b681870326443c364808f0cea1c74581826102822d3c28987f90c9e175c5834219832a281c16d82d30c8a2bbc2ed8195140e0b6c32282cd0c86149c8a8414382260e1c2e08143160e196c2b189570a4e11640d4c5bd0a75050e0d486450b862bbc0ca8a0705b6065c4ec8143158a012c12c85c1020e045c089856d071a0e1c15081a504322bfc5108724835317040cb89d902862b1412c81a9160619dc0838195140e045c293838d030e29543bd8aa315fe0b5c5108376828717040cb89d90a4e0e341c381430d86174c12e826115462c0c3bd86450b862bf457745d382861b0c08981a90b022c0a0d4c4e10cee041c0cb89d9032a281c0c88a8312ae045c089856d0a4e0e340c3819302c610a4322860d14aa14f45d287c50f7e2d3c166864323de2bfc047849709ee1e520a1c583022504fe3df85a4820f045c0c88a83020e) (ReplayFast.packedGroup 6 0x1fe63fc8d6f0512369a3d9c1ad044f1ecc385421f844e087c14f47a98f521722401c70f0e6a1fca3fcc28b051e359a3fbc28b0fe51fd638687330fe706b40e8918b205d1fb60fc80268fcf118c32747df88f60eb23edc70d03591f1e01b8002881310241d74791851645d23bdc40907551d5e1d383f322020f6a3a9d0bb01991d2e3b983ce8e9314b43d547258abe367a390c7210abe156c6db47219b7615746df471d8966157c3d346c985ee12dc59e46c589ae023a361c2f7096e2c52360cd9f0ab63662351c26904950b1601a82c48d07063488b4681833e270a2b9c19f0ae5193e1ce90de8c9b19d43ef443f833e10fa323c03520a90e2601d83888c8b06343514141867a0502089c2cb0225056e0c7815a8c8706343ab463f883e45ca31bc19f228118c65ae88248beb0c4434145c583361a4a2c4c035218d15ee24b87c68a6319e4362416184c20582083c327020d14b61cc91288a4b0b7c4064517805a2c7a28ac39914f1037e24c80de841713845f7420984160e2c1044511893214c226ec04118c112f6058903687ab15841ea44b185c21a0206ac4f901a912b601b8ac888d71384390436f86b21d4a1b6c35b23050dae020904086d30d8c48e422186c608821b3c49d22a10c5e21a85c4862b0bbc29642d786ae40ea15bd16108c642d2119c00b004602bc10cc2eb01fd071e21780a8830f16ac2a8416386fa0e2c15e41618852024c350852482bb11b41d24145892a14fc2fc414384c6092a0a0c31105921a5a09fc26506b2071c125411787160e1414b4113869a124c06385e7037a03cc15b91390db9041e318830481bf0b6c2fc408f8322064c089856d022e041c09f810f022a037c04781430282143c28884e7142e051450f83170c9a1fd43df8193032e06444d9858b0a4a286a0a2c1910326045c06f808f020e04fc08a810f0226220c2fa86c88287183c36441418322064c08b80df011e050c083813f021e065408a89df0932065c4d98679022615b40c3814506ce0cfc507815d0282287c32687f70f3610a42c68a1a8283044c0a18679022e041c09f810f022a06440ca819313be12640a280df011e05741b5818702821e543df81410ada06440c9816282bb06440c98883070e137450f85790bea174432d41458322064c08b8143020e04fc0878195022a277c24c8197136619e4089856d028a1f140ae8a0d062609640b0851509ba287c0b1c57d0b4a286a0b0c7f90ada06440c381930a3219340a08a1e82bb064c0cb81911366061c0ae85190852160450d415d8322064c0ae41458286045c083813f021e06440ca8193022a277c16d8197136619e4089818702b628340a2815d89ba160c50f4145822e064c0c88107027e04540c381430cf2043c0cb89b3032a277c16d815b141a1264089856d028a287c2bf846b1435056e1898259169d05160a18117020e04fc0878191032a064c08a89df05b6065c4d986790226061c18b8b4f04c2051206fc143022e041c09f810f032206540c9811513be0b6c24c8197136619e4089856d030e186c274834301be287c26e83170c9a1fdc3fc879b169e10a40a2c25905ae286a06fc13f0686041c0a18117021e06440ca8193022a277c16d8197136619e4089856d030e15f42c18a1b141a0c4c11980de8283064c0cb8191136610a42be8a1a827f050c33c8107022e044c2b681970322061c0c989e309320b6c09f85c1221e050408584df13721b2404784e9028a0044213816302b61e6c1b782590fee193c506857f15c5051608381170282042c0a2415b8322065c4dc8187150a47a42148160828b064453e4141822e041c4f18197032626d40ad81910326045c089813f221e1b240478107142613ac0cb89b50286278c16d84990cf2061c0a0815d1482051412c8581145105160c9818713c6065c4da8191142613ac0ae8a41069e05143f3831482bb098421481448283045c089813f221e041c2568c16827f041c08b815d0216278c10c8113022e041c0ae810b0326065c4da8141148210a4130814313c60b6c24c856d06d20564079813f0dc50da60cb8193136a10a413080950d361f0c25e8ba48433065c0c989b502b7004451d4141832e064c083811702ba042c4da84eb0286278c16d84990cf2044c0c8818706da0504511815b0f361fdc1b48a2904b215f410c8ae3145a18443a8808f06961634517436986da064c2b6838d070e15fc571879115fa28ca10cc36d0ada064c2c0857d145a1934571415b820e045c0ae810b0326065c4da814313c60b6c33c81130322108c51e85811452162c12c808f069e086418a41418226045c083810b06da065c0c989b509d6050c4f182db093219e40c8818706d2108c51e857d15c6056c308814082b7042c0c98197136a061c4f184eb06da0da42be8ae30b0228b4007825d0ada0c54326815b0fe61b84079436d89ba15f45714369801e09740a2c1450a32446c04a4315832615b40c385150b0215f45168ae3169e1fe4326415d8322065c4dc81170226064c0ae91e904b20b5e2c08a0c82bb041c0c881931426137c0cb89b90286045c4f182db0cf2044c2b6818702ba023c10c82d70852108c5428a7f0b0215f42c78a0d15c6299c18f864d069a463a16bc117020e06440c9808f043213a450984df0286278c24c8679022615b40c383870f361fdc3908ae30cb6))))) (q (q (q (ReplayFast.packedGroup 6 0x3da23cfc4fd089d15d62ba81a303423c247b28f5905162f7429c80090f3e202c1d689331eb647ec8ff8f5f08c63d9a405c1a303423c247ac8f6505161e7c405857517ba06640038537072e140427c893107b624d47ae83c387820f0a8ffc44f08a213ec18551fd85ca0ba42aa51fb925e24c41d089328f3f06840a84575834647dc7b083e9034615d41ee8f5c8aeb068c7b18199073615743d590390e1e1e7c0d18f6303423c241f58d3b045a15d48fcc213120547de29191f58b6245228afd15f0a9d47c609784ff026d47be0d1800aa3cb479468d4d1d9ad200b468e51ed805a34da8f5c0431d592c0e81782891ac9066e0cd8b028d070d1c341464d89de19325dbc3990d2510fe1ce843e833b06745db51e98346121a50ac035142929760218a5ca3cf00b46cd51e3a3c61eca8f2c02d1ac9478e1448df8a3c313241ed427b837209ec0da51dd8b72158c58c51d98ca218ca8e8c1a3173f15ac86b47eba1761dfc21c419f833e2e7a30ec27d0fd618728e3c1a3225546d674680af1ddd46ce74480af1dd5468e2d5854ea317118c790518381da03a28b9c69922d1449e2319126a14340d485081c0a2cf11948b383c5078e2d128b3c19f15d20f0421f4a5d8ad6297282fc67920bd445e88b8f14a24f449c21d877f0f0e40d439a820f22e9455639d82fc9d233bc40578e90a2a30abc8b3513984fe083e1408279041d449e23189fd20b9448e76480af1cc9446e0db81b903d601c288bc63119c144260bd807ea20f156c7d05105896a3eca880cfa70abe3e6a86fc4b7200943262318836a18f00c469850b78abe39ca85ac5ab0aa542860e8855297472e8c845427b8502074413d50759ce202bc76a506785be0afa82ac55f1c0d410e013802304e2081a820c2b308ce382281dc009226140de2b190d6a05b42dc08e4ff3805a348a7bfce6b015e3b3a7a6c23507a93cd607780cc9de70bdc10e906720b93abe26a808e96ef2ddc21d4e9f9e72157c7a64e35806e00cc6da4e319f52157c7de4e0f96663f2a348c19f0d2136ee17b8fca8d8b067c6dd430786fe0e1c18386c49bbf12d47bf4ddd83a2296a6e8d0e10bed36fe72782b31ecd309e1598c26844f089c52d4dbb90061eaa6dbc03302b241fc36b80ce9b4f15ac1ed4c8b991602bc6464d7f9c9e02bc75c4d759d5a35be0578e3a98c3052c4034831a2ba07bc0db88310369172e14685ca841f083c0e1408d918e0232389c19f0e2631826b3c0351b293186157868122d6070a528c19d14a1317e2ae8fb2984f38dc1578ec297df0bdc79141a98ad606a25ecc28d1e692e8e396879717792e7e15790a097370c9414d4b87856a383a348c2af0d212e0e2fc910907752d96146868096af0fb41854b5181de02f259cc0371f192cde1c180fe948b077c52d46b58d6a06ba20ac19b0d262912202c415080a0c2a119c23300492cd638b81c2965f15746fd4b2788ce0acc5978b3096471e143ea4b1f8496167258ac35904952c1e0028b4d048e1ae420b836d01092c1617b8fa69607084c8de440b88160eaa580cf27016238f257fce7f01623fa257ec35503012a5654a80b3016238c2579ce0b0162371a50ec465073214cc3ae8785143a10e41e1c3c30d292bbe6e280b11bf92bae73380af1d9528e651c8dc495cf39bc0588fb895cb041405a45c78cee19e42e34ae381be44b40794ae1816637aa54dca9b016602c471a410d821a09f2564c7850fe92a3e5478dd495870e648218a1a8d6b1ad43864aa3851237ea533c15914cd2a86591815c95373a7c0578ef2953303b40134a97842639b254ace79015e3b6a540ca811bed28d651a81d90e22415c52d4a9381663ae2547c0b31bf92a260168d7e950f37dc1478f948aeb084c2ba4a85851e3fca325c02f03360a3c3254a839cc602bc7634a8184262e7a347c19f07321a3a53fca1b20ea302253ec6cb0e59071e13881c694f709bc2db4a79842643f253ac28b0fe929ce5cc8a7183ca1c7c3e24a6f85160a24701406b8d7601aa536c5f108da0acc5934a6b8e6609f2383c70714b5299e23680ce94bb13441ed4a5b851206b252ac1d714a71c1c0d64a5180661a52525ced70ab63b42093c1d1024d29261cc91d0948b0a243fa4a43863e052251ac1d9146929060e782df039528fe1cc9140947b026402c4a3b87e6287251cc0af1ba928de0e89188946b0abc0e14a339ba202bc6ef4a318ebe1e1c3ab4a2b94563aba517cddd015e373a516c0ed017928ae0578e3c94533ca40ee8f0a944b07645f44a2385121a023f5c7350fd528860ef87db8b8a1f6a50fc70f17d1086604c8b0d043200923d2c267053d15d63d28574943b11941d3468f8d1e30223e3c4b50f8e1e1c21c4a1b88ca0e9250cc02501f5285e27d84d8942b00dc6c04a1387b613e426b4a118e4a364a507c193032e01624f1c32f065a278c1c2832f065a02ac02c47099b2615746cc4577835e15dc3cf8708940f2d0458b49ffa2ea27f6833843a93e3448c59849eb8ebe0e924f4c32b0605278e219805893bf0f841854301839e0c040e549db83f207324e0c351138115ce2f8857293b30ca486d49c387b6444457349c186a6073a4dcc35d0b4126de1af85a0936b0e846ba49b395d629b406289fc92b313fc0bf4883910629c406189fe923b0b8407f48838192031c4f4482586be0612406c2670155) (ReplayFast.packedGroup 6 0x304290839f0916065c0ca89ed14ee2b645aa8bc900762dac04489ad018627520d8c399167e2e14159846d20fe2dba014c02903622f72014c029000a42220d8cba70b2a46f41c78b3500520e340cb8391032a06c40db8023041906c60cb8195050206c401087390056067a39cc195183a2d1c6108b91076607744fa4595a37a00a4002838f034214841c3852b07220dfc2ca814308360f54117803b248a492c84e4595805246f41c38391007e00e49228eaf0c5e08ba014c197032200a439c807d20a216541f98235071e0e341c3839106fe06543da89bd249a038c07282a308b62f7c5848bec8e731ce45ee47b5a48a2cb492b4739871e2fb401481970322064c1c3837f00fa01fc2ca87390f6a023c5dac13106051ed629087b5248a13544dec5bd249d1ed60c88193025e2e9c59682f3094e2fec83d8be68e730e341c38029032e064403e807f0b2a493c91d83f3046a46f492b89fb053606dc0e881c10e2e1d741d38bb517f500a61c785210a56106c1bf8143237a0e340cb8191070e0e440ca8bf317be2fb45ba83f70f6a26f44d69253044a301c2ae87390b12420c22d80c50ed62e9c81a80e90546070c0e8801500522d0a3dac191070e0e440ca87b5239a065c0ca8225180e157439c801100462d0a929c3870722473611785610b0216721c7c38f248a3abc5d9c5bd0ace493a317c5bd24a10e3e1bf925300b6050c8de8521070e0e441c78b2d007608bc2b091cd0b7a19c42c0859a871f18bc00285210a4e42241c7462fa37a149c290862f17660e3a317d1bd0a4e14841c38391045e18bc057838ea4af14841c3837f060a134c0475253a4a62dd492ac1970322105c03f4eaf8a420e1c1bf8eaea4a700fc5ba462f8a4206440c9813109a618bc9284b2d8322064c1c3837f165949462b191cca4930014290803b2491493e8e691bca49b14841c3837f015e3aba53bc15913db06444f68a76a497491429085bd2493135491e5247840a154a922c52109b226ea921c39d073630fa8dec3870722450611583ef04513abe1818eae966b0e641cd8c2c8003000459a4adf80022b7a75bc0011d6d066600081988fcf00043f3474980021d2238ec0010e3936de0008db6943b000450e50b380024502824c001209129260008a48947f000451f4ac380022b0a5dbc001176d1f1e00087c68d2b000434a46478002191a3d3c0010f4d2a360008a8c8c9f0004327468d80021a3283fc00121651a1e00086868d0b0004342468b80021a2a82dc00120fd1eae00087aaa073000482d47a180021e82574c001207114ce00085328f4700043d140038002000a534c00115d1274e00091bc8dcf065c0c886e69377023c1c3837f06091a4e00086928dcf29a437389d300ce26ea373c19703221b9a920c1970322091c03e523f894e0bcc047462f8a4206440c984d509a618bc097523d8a4e14840c883870a560dfc0478389060548ee1c3837f0166113491cc303011d48de3178b18a46b09ac106523386d203aa918c2eb0dbd42e62e18fcc83f707ec85c8028a45f073413281cea45b128c48e522b84e202b2914c37b06f20a5a0bfc35b01ce05fa913c0e70301437e3128368a0130b9c07f46a5892a004c2a286a501293ba67748ee721be3fea774d227201212e47745227896a12cc778522587420eea1fec3a107f946be2d391af0ccd00f601e800aa447047c0a941e583ca1c7e38f87e4a443068c15e521f90ca002a3d2c3590f4948761368228a437231400552199186002a90bc43300a60fc2906c435241948560d38eb0a33b0cbc14b4b3595be2cd2878c26b233942e613681b4a0cb14a42d04f83865e0552762c34b02d51b1e0ee83b30d8d3ade1ce8692847b08f48324b8f971e4182759c6510ac6443c31a84fd09a926ce3e79035207a118c15890f122c122e612288b89107220c4d9479d8f3a10f2758cec51d6e3acc2598eb09d8b42e425c84b71e713afe8628e4a9bbf377c7c18ec109723dea6efcddf096e12cc75f4ddf9bbe3b12909c3d309b11fae3f580cea4231cf417c47c18b861f02907c31105a21d1a906c27501514826817872f207a05728bbc35904d20a7a837c41320dd15d608180e28747126c4e1419987660e8a09dcdbf0a4614742ba8455085604ec1d58484827745dc0d18f590aea11547af8def0276129c21e87870e6a40bc151877d0d9602f40768009033136fe8bb813b094e15d40d18bdd001230d490484ff08aa37bc7af843d0efa1b2c05e80ed01ca36fa904c57503462f7489743c3885e0eaa0ccc0e71b7d04ee0d18bdd0a7200240cc813b089e3d7c1ce8f671b7e48247ae920d2422483c185842b075a3d6c2318989078625ea908c1a324123d7409d85390012113c7af8dbf1eb2001c29b80eb01ca0b8415f835d06a204e431e8eb91ed212d417b8956a41f068c284817b075e36347ad83f708c625ea904c0070a6e0f6c88881a317ba4824906c4570ae9482e1ad82bea4131034185517783463d640d091771e11481e88890eb07b536fe0d18e4f1eb23d9c1618dbf08ce2512902c29d060a0d540985203864a0a5a09dc1a31eb20684784813b22ef0a246f7413b83463d649018f5f08b615d400480070a6e37bc21d877d0f0e1b2c39a80bf04fa04ec17981371d720bdc0878f6922ee24d2901c4550ae94806281863ca3ff054449a480b85ee)) (q (ReplayFast.packedGroup 6 0x26b44dd4231887e2f9a112c1930056065c112871900b1089684081910056065c03f841101aa065c0c98b551881048e06a80b3168e2e5c0778b4a82330f945aa4107820e455c5f6410797da041c1f2836b21021ed45d880d4820f046406a81910326041c1c6803f1882298492a8c33087e3072083c1191896041c0918c4b0f6a2e5a091c0d5168e133c5ca808f17220e6c5d082f30d261ccc8bd41078052046406a8197032a048c1cd9243004602cc2678106824706540cb8023168e312c5a18be720fe0acc6094107968e041c11241198232048c5f9422581aa149c29081970322064c2958195071227944d889f900962d82091cc4b0736000c3b98ba68233495c39c80d58232491460980d517da2d1c5dd83e502320e1c1bf839908da31343498309011e129c1f18123044a046460b422582320e1c32e8693044a1bac5ce42258a420dfc08c86710a4e089406a848b032604f43ac8a4f0c262932091cb6d0dd62da208ccbbb046204640918041168e065c1f28bad03222f340c38a6907e601fa08cc19304620f945d68527044a148406a848b168e06442c48159060e046415489d711090aa629382250a420354245823107ca2eb42c4830713d604665a3815907ca0efc1cc8a3f08da04643c38a69036236dc1f982a905420f8c1c8813d08762d8a1c8c191032e26fc0ca89ef070e0e442bd822f14c50c1e11883e5175a035461e8399060d16265a3823107ca2eb429382250a4203542458b79170a0e64236905b14d241b41f982a108762df2150c56b181e132c00283da8463035459a82a107de0e342c4823116f62e0401b855d0d2908c62c480d5166a42cc3b98231189230f462d83f70aba420a118cb4701aa2cd42c480330d0e42ec3498733023242cc3b9875f0a4214ac20d8527044a122c1188c2d186e15741e7810f22f63072118cb47032e06440ca8a6708da05741188647141200440118b488b1303545a38bc9177e2f0c5e38b7108da15742c4438d807200a4507430796d62e145d0813d02310a8606a82250f8e0e3429384550b7a1484245837f16be0b041c6838705422d1c0c88195167e0c1c4414b5f8a562d7c1f84bcd81aa2fb23e3cbad01aa2cd45a38bcd187a30cc5df8c2d08ce1f1a5d6cbad17752f365a3818701aa2cd482d906d08762fea4f5c0d5177e27ac08c8b7881ab0e1c1bf9239044a03541d64b63871a0e1c1c8837f187e0f945b14bb3905606f44134bb196ba2fea5d6c02f16b52e9e1e7855f182d2e4e22d8a688dd7156c2994119968e416c375811882371194534411982b2046491f811a80db12cc0364b8d88ce1ed25bfcc3316ba2efa08dc15902361a2a5aec0b316b92dbe38787aa96bf49449224b5d8322064c266804302612d5601490cc968f08945d3471987ca00a20b2c71902c92cfe112838d03220e1c0ca82a1175a30945e98b91051e220a596c28b0f652c6681a87a295b300c42ae83cc94ef0fcc5344a4788ca28c2505c02f0d252816353868494070e6400149f588b61ed21d2c1c520d60e924f6c399137a07024f5cbbf13af2e4c09e8b5e93ab019c53449bd8d261c5a4d6c4a70f6b0e743da4863a07a1e8a3dac3b708711d6608e86e90d15048e1c3837f0996023c181812316591d2e14490608e7300fc59646e78d26425a091c38706fe048a2b3ca0b0e5d089e1448226844b08940588191032a159c22080e48acf0894058838d03220e1c1bf8195011e0c142de80e30ace0afa0d8c3990361159e2b38b188d13116c323459587ee1fa482683ca871f075c3ed430794de2f32112c307015e1a240048224860f42240d1868922620e3a112c30704490ede0018786871f08940c88193070e0dfc92b8305008604ba183d0d70ad63aba112c521060d06c600189ea80db000c3a54029a37a06840368029036243bc92241b1976600a6014806d1d5e00fc920418788ca11b46294107969203bc5ca406da37a06840368187020e02c4005410780521ed40c8819306fe4934757812f0262041c91b418780da1ed48de8567184626f45d38be718262fec60590b1171901b6014838d06fe01b40c382c1039d061e0368be7032a064400280e508b600a407182a3237a45745ae838707222dd45a18bff071e2fb41db924924ae2fec11791dd181640a45c6406d800a06440ca818700da038a0c3c1b1174d01b68de806d0e5e2f9c151813f226d01b60368391036200140148527071a06441c381950f9e08946168bb118920edc07180e52492495c151813f08b608bc8ee8c450c122cc40c38c42844b01b40d891bd00522d74108839b17da2dd45d38b43076e49244e98b5a80db06c45d380050322065407180e50546304c22d8235189646f40148b5d0b2a1dac5ba8bf3000a0fdc3f487590d7a01b45a1808916b6089401d923d180e2eec253855d148d16565ae903d0f9e17ac2f78595167e0e941d98bd116fd16565ae87e9074a2d241d98bd118850e3e290852b073e0ecc20d86e683630e341bf80c105822f9c6098c4b237a00a45ae8195056606c422d838f16922e54077886320fd0e3e22d839b171a41fc5a141b1a37a00a45ae8c4b03622fb41598b5d0a4e0e340ca81cf075e07342cb81ef0c160e3c5c680ef16850e3e5018a010bc228120d8c0c10a4e14840cb81910a560e7c20d848b03620e3c1fb8c49056611b44eb438f8a4e) (q (ReplayFast.packedGroup 6 0x13e427f8fbb0b4228345a28e708ed704ec51d81a11e4215747e489ed0ed2129c2af8fd10a6e299c0cb85ad0b32167431182350b0a0e241088d51210e00c47e183cb21421daa533cf9703423c842918a6294cb09941254a6383420dac5378151126128ee4f687690abe3f447cb813b077e002427d8a3b073e298c4f5852308360dac25184511f9a38147dd84d520fa275c7384a63873e13ec22d83a70ebe29842428197099e101c76a8a3f1b39298629182a894771da427d8fa5075a100c15449ed87e627b41d58fa493db0f141f98769094e15747e4855f1fa23e5c1cd83bf07ee36744f68fbb22ce10fc738845b137213fc0b784d493db0684790813b0a6e1a1c81a8451053e16b42ce8235038227b421981d1004a33b2501c16f13711da65018fbb1476293c7d28769078a3e5c4b583a1087d17ce29c85370be618ca527c21b149b0eb41d58501147b100c0cb4a3b94063eec2ae8fc90abe3f441e087691f4a28ec8a7821b032d28ee29c85370cd641bc2be86329407157c7e88009227e126c22d8a0307820f1c51d8a691f4928ee7cb813b034612044fc82c31ce2065c15784031285283e1578946940706847908f970342115453791fe8ed33e5c1cc8009000e459c7388a03006200d401b83c71aa2367476a907102de116c50687690261280e50183990d26416c38686cd1f2e06847908e050512296c05e81d1002a03b40138cec94072c5c3af855d1f92280c01883ef1aa126e600481a30a6e03940758a0d05c226e415f4a0d8012068c072919901d52826253813693fb0e6c34a49f98a72002423e83af09f6113a4f6c1d713d927be0d081a3041203dc4f5c42b032d01560d0858100aa08b24f2c009000e255c085921893bf10c42a749d191da23c429f88e2939f09ac867498193020e844b8417f82fe060a4e6c32b0609272e7958f51051a37b23f1c009000e068475887e3026d0c9e0d08327045127262c0822c8aff0cd40d0857f04de08aa4e3c9c705122a124e3ce0d051638a23f1c009000e48123eecb1512451f462d7859c89cb13947564793a20a3ef23b1cecb09663b32378c00714790a46148820a8dc700240038325240919160d0919c89cb34c41098ed088d3003407943bd860a487a1ddc36b02a1045e0d0811686e7336468882b119ed085616c85410bf1051e246851b0a46063422d8215016e2aec5598ab5157a139408784a10cf614643c98abf0dee2bec34e876305b614fc0a48145008a051c079846d07750856246852308d20854006837315ae273c33d80ab015a01143ee84f109da299403b8ad486e700342468523031a13941b987d10a32011437b80ad0de20ef44e343738cf6128456d4215891a063432284e50dc6146433d8373158e043c10a46e38dee2bec37880f505a62aca322c48d0a3606345628abb159e2b5c169867b042a03d408281090dc62bec506869f0c7e060c56a805b00ee2734298c261012911a6246818d0cf20b6c29880f50dca1b843f1879309ca2b3c56b853f028a11a432245318cf217bc22d848d0a36148c0068147008a1f743e884f109da29944e78ad500ee02aa0a3c18d001a02b44e589c9139e137c27289d10cf21d3c84a8147016e2ad400889c4828f14c406080c5028e04140c08a0c93a32b4c00889d0939f2b3c00889cc9393273c56884291391273e0088425139d272e56680111395276e17380fa811f039407584a3011d275e0b780e49387002429d49bf82620ca418249bb855e071484680ce93631dfc21d49ad88c627f2442d01f05163cf2418c1f103ea06523f6c33721b51f1e3e38cc919a20a3464747c78f8e33e41478c948f8f0a2c1448c9c8f4b343c667828b19ed1d66280873988560aa238cca17089d16562de90ac8b130fac154456f89361212295c4b31519149e5998c5f1c1d14864a1800a87870f0c01144dd8382023683583a6805300a4046440580521e921e6c02922ed0e8e01483a2872f00a490343918052270a1c6c02922350e260148b56870f00a44184381805210121bfc02913bd087e014821e86d700a48974071805201c2043c029010d0c2e01490d8861300a45fb4307805230d217fc02915f10aa60148396853f00a41c0423180520bfa112c02921d5065e014830a832b00a414f40d393b61fb4069922c832701042b741918cea0d245a9418780aa4512091c1b50b02154a08cc03f02ee4652083c4b50d190356072808f85c2040a014c0d50326065c08c80d50052010c5f980d5005200fc1128b4707361a4c3998b750246157c60b8c130322023c25384cf020e061c2ca4191968e0bcc8bd8be682470354014803f16ea08941cd80030ee60f341f983f707562fb2014c029044a0e64349873302460bcc183412380522d1c0918465044a023c2538230824703540c88193024629845fd4123824600a4112839900061dcc4dd84a7174e2fca091c0d516ba2fec0148b47044a0e64001875f01aa11941548a3b14b900a60838123044a03540c88193094e04c405992430d261ccc09982f3168e00a45f3917b04fa0a040dc8bdb05122e82091c0d50322064c08384a7026202cc5ad8225020a065c0ca83e306122dfc627802309ba2d2c0918b7d0112204434389d303361aa41088bd721ce005a184c39d0322064c06a8107094e04cc17982250d261ccc183cb4717ce45ec60942a9844a) (ReplayFast.packedGroup 6 0x39c25abc42f16ab207c5a3c01111c517fe17682ef06e62cd40898a630c020b8c2ff8b47032d17fe42c88df0012142428080e3150a23a42f38cb486e7044c53185ff0c020bb417182ef168e0dca5a9c289199d2d2e15982af19b90dce00481970a1214040718b4b10c2215c43780c906e52d2e0cb85010a122a141b98ad7159f068c0d08b4b195d0dce0d181a1159e0dcc5a5cca303b23292567c1a3034228a45678e391693077c72c4acf83ae2b3a59ac11314c617fc30082ed05c60bbc59a8b470a7200240d18197044a13ec284850110fe253c071844f150a26442098a0912f200543f182b119692d1e2158112966b23e42158224959f07741588f4e945328a40eb81df1edd044e0d082ef07060e2c59a81132282216a4dcc01310cd044e1778b350226203c176885905d2217c171886114c617fc0d181a1034e0eac433801313722b3a5a1c947126a09e44ab47e383421f8a59ac11314c617fc0d082ed05d20b8c1d58455168625044718ad502760dcc59a81d919912d0e5a180150022207a5a1c3ab0276337c59ac1a1167e26c459a828911be076464d49b19996334c6678ccd08c626cc4d84b3f8342249c46e8373056207646694b3585120ac464f437383460dca599c1d919211f8e3f18cc896330bdc6774afb91ce238c1d088e895ab003c00a8832822711540894ad18a0618ca3f1c1a30fc52b3e0d08cc91e4a0ecc79449b999a60ac466247e399ae076467b41878342331a089ca630bfe180429c8009000e14dc17682e905c60bbc1c1838b06f610cc0c38197015a02ac02987e315a20ebc0738acf09fe142c03a817707b60c0c31e89b9022602dc56a8921123e246c4918af987423ba256ac13b15aa2b5c0de8adb158e371a56dc2af0562374a56bc8df002a250256acc8d192a327c64c8ef31941044e49388dd125e245400a8112959f298c30084330bfe0dec1c582ef05c602b456883af0012039c1c182e905da061c02987e3032e001c29b8a85159e13f43358397026226e4569893523f63ba2569c0b71b892b3e2198537159d2b460cb85370a062b3e1f78c388fc7065c29c8009000e14dc42f885910b6069c56785050a0613e41ed813110e20c0c31e87e2959f21ac430800903420ebc073886f10ce0e8479b8e3f05663c92566c50509092b1e46f80c711d12b1648283a1120d2a16542894501862332542c0c5018e2302533c89b113e0e8444e4a6385da0bbc0134a3b80f240aa4dfc1a111be26fc90a89468227068c0de8ddf132e21c408989889413394c72f84631cad276e42c81bd10b926fe47e8051112526e64448891110e228c0d387e292d7068c833476982d2318433246f989e213dc4c8450d83420a5a1e8c009000e0a741a989be82bf1a8c2cc408f87a20fcc7cb81a11e4204ec0038e05011e14347d28769006200d401b8d511b3a3b5404c90ed03a21c1c15786f91ce2116c0b7815f09b91be615182af15e239c2286c769075a023c1e88031006a35446ce84cf161a48c4876408f811e367401a8768811f0f443b480371daa130c004816f0832101c154808e899f0eb423d8380898733b40d08f211f2e3814144813b03460b0c73882af01de249c4ed886087a30eac7d284cf07ee00d45c983ab1f4a133c1fb86f9006a016c28680090a6e26e44b580e714760f448cd906487a33e5c0d08f2109860e6c00480071c0a0a244988003052e1dcc197832514120f4251dcf9703423c841738931141f0a24702496b8df20684790813b03460d6c06b82bf05be239c0138a3a8df33e5c09d81a312d5133e7cb813b0346001c6ce86f900fe283c26789b912d70b0c73882af1285133e267823502760eac7d281a11e42116c4b584dd013a28ee0eb8cec941f367426782350a1a0eac507896b83423c847cb83ab1f4a14340d0836b055229bc0a891fa8df33674286896b1476065c15484510df128ee1d584cf046a1434507c52302763e940d08f2107d60fa42188d51045a3f241098903210e0e847e18907229227b622a848492d70684790896b07d60fa46a8822d1f92084c482496b8a1a3e5c0d08a631e41133e2868f9703423c8400385370b421674042808106d219b421a896b099e298a4b5c50d0551133e28681971f2e130c1cd80090df244fc26784a308a6489c7028fcd05462d9237ccf970276068c37c8769006e3b540b782c31ce20abc4a24769898627f237ccfbb0a1a0eac7d283bf07421194738816f09aa3b5425a896a8a1b0eac7d280070a6e1da41fb8d9d0a1a08d460180848a1b1da41d58fa507ee28ec6ce813b1f2e14e400486f9089e14347dd815702f639c423289ba8df31da41d58fa507ee367409d81a11e420efc29b85030b3227b40e08aad03a2075c7e18ced0b5643b437c49ed89860e6c58c450d9f2e04ec0d189b90a1a0b0c73889ed141d28ee1d58fa51f2e04ec0d184f909fe26e41618e71055e1dae4a283a112811da61d58fa50a6e1da44be89ed0ed616824f6c539001219ac2818fd1089e12cc7dd476b846a1da44be84e31f2e04ec29b8599130e09a43b5845b0a0a2c2446482ab055e4264738880508fe1c047dd84b502d11dae29c80090346113c4bd850d1f760d7c232824b02f639c23b4c1a30a6e13f427c84ff0b4225ec50688c9058639c40648942898714dc2af8fd10ed2129c4f68a3b07563e943b584c30cd6)))) (q (q (ReplayFast.packedGroup 6 0x178484d88050e0205a406080c9018a2ac448e89f68de71784332416782d2449433c818b02ce1d3424a8ab482cf107c55a408b95660d04084818907060c3c1c2816902d6030402d80ff01f60c5436f8523091a2afc55c8ab50cf20324558808b138a007c0548a9f008a0b642a281490de6059c37b869d06ee18fc2fc8251156e178455785971581022e33c805b15660d040848189061e017c2138aaf0e9e42540a4808b0ea20b6409f8a9e934702a44e2499780be094c04a492581860b34079491b86aa0612475c50b0301220e01283e507de485a177c4a505de1822431c5e70cc90ff627683fc8a6310a429848539e2a3e841098d448ff703140794135885604d2331c4170cc62d32014c1cb039a06dc0da835900511ede2d591a68c0711440cb45ff8732218c8b043fb856a11b406642e3885e48aa0c8c02f1511044e17682e905c60bbc004853902260fec0c886030a3a146c27d85090a0e140438d844f0f6e2da42ff8a8510ae032443745ff83421fec429800f10be21fc2ff886e90a70684429883d0bfe20a23fdc00d03420e2c51d80ab07021fec0eb81bd1c9624942f389208ff7068c0d08a091c72394472e828b12651ede301811305c6064428082ef0e36142417682e9004e068c0d087b70c9a2d8c4418ca48f6f06844308927150a23aa301c2ed05c60bbc301886115ae0ba41718603124e0bbc08981a105da2d6a301c19107f6044c17682e905de12840cb841d085e10b40138553063a2cd441489370c06150c497460384ba068c66c8aa7037a245218ecad5063918061598df4877b068c5a587e283230fec00481a305c60bbc3008191077a180c53187e30f6e065c24e8b4b01ce2b3a3dbc3bd0226146c302460385de0bb401382e305d2249c0c88b56877b0644300811303420bb417482e305de180c0cb871b077a009c32687ad8f8e249a326c64d229632d2341c25f04ae242a1dec1910226068c0d082ed05d20b8c17783bd124e009c5b143bd877a1804301819703220bb417182ef0716009c341471b8012038c28280e68d0700240d180ab19ae2d2c652817b01c50ef63008603032e06441fd81130346001c0d082ed05d20b8c1778021077a335c5b1892716e22d2c815910919490ef617782ed004218043018197032214e400480070a6e0b8c1c1837b077a01fc282850b02f605dc27f83af06060f6c227863d194e19344a18941128a2be44a3464d83462d2c15a8cfa877b0fec171902b17660b8c1fd902b077a0bbc17680210322044c0d082e90c9a249c48b8063190e31e41458c7e8c9b06843e38b70877b250c0de891e83c7276c43041918c020fec17784a1032e06440f1831d9372203a0f1c6010942065c0c88ad507f506461c58601001a02ac5ba83fb0012068c003853703420bb417182ef058e0e0c1bd81910b46078c430886b08420c7442b81890b32193433583bc8c9b097c13c833d062228a429e9092863b142c4d141e38716180400680ab0322168c5b083fb04be02b45ba81130a7200240d180070a6e068417682e3058e0e0c1bd818d063a142c0bb84ff00ea0c0c1ed844f0c7a196c0f186830e36262432689968e37377c0eb8eb08d0701144a78917129a26fc1a680b70f590c762d18b6107f6097c33d851b09c6016c02281130a720024003853705da0b8c163838306f6166433584fd0cb60c141ed844f0c0a04e429e81e3063a250c4a288c1128e26fc21084930f6d0c760c6867b0012001c34188c92432108419e909283c70c4418e89608323146c089860509c60e2c300800d0156016c5ba83fb0226068417682e305de0b1c1c1837b0a7a246c430886b10ea2de443f86750692268c42b81890b56197c115887b10b60c740d3825703221d1c38d87fb224a078c84d82b502d9268e29c80090346001c29b850502ee13fc03a830307b6113c43889db0c7a377a48dc38b0c0200340558b7507f6044c17682e305de063400a89a315ae246c06380c312d21414462491b96f225e41a486750756138c29c80090346001c5bd8085123614140bd84ff037a25a42278a0896f7016c004800703420b1c1c1838b00ea16ac90d865f045605b44ba8903224a0c7412b874696f3001c285858d0109268e29c8009034606844a48b61075e039c4c580c706e6179c4d184fd089e28240eb82b11c792dd61fd82e905de217c00a892e96e320a449881a3000e245404081bd00c631ea553d02b00b62a9a5b6c5b10aa52dae435801512cd2da656b886096c7335c66d828b19892d7629b85b10b310fee176811307f60bbc1748b5d11b92d8629b8b5f8a0616625aec1a116b7009c3e34b5782262cd60d087c691d7328c654828b19651de629b859887f70fec300c4a1022647d430243fb89420ba417688dd05de216417188df022614e400481a30342065c30083fb075e039c4748ac706e6179c47c84fd089e2824255c2b1091339d42318e7887f71284089860505da0bbc17182e911ba18040cb84e310b2237c282850309f222cc47c88eb01860d1c47186751166239c006818d092e004420f8553103e1fbc02d816d0dfe449438087790e9a201424484ab07f5180642c88df001206840cb82250a12140447c80e3150a23a42ffc5e706e73a04725828b1d51044e00482ed05c60bbc3008113166a0dcc46f88590bfe2d5c0cb85090a02038c54288e90bce) (ReplayFast.packedGroup 6 0x297e25b84b91f51289e29190c283f300d45db407383f201ca503c26304560f9c11449f789fe466a035c02d011201ac34349dd82ae116c07542fb862209e42fa873d05f5276e12b831906ed26fe16680c701e126e627d89ea934732dc76483b31d9d23ae3ac83aa90c714044f543b7876e10ea289c4b5087a00dc1ce83b681a740bc53e8b5080e7072c0698025086647bc039804f0a2520361bc838504951f660dc828116a11e6e26683e507ba010c22881970f12141428485348f1304e4098832902a91d4603c880c8cc70994102837b04950c5e2f891b70f4506ce20b8663062e06ca3a6c2dd057e0de414c468d8abe12e4346474384e2029237bc3b3140e412a379c78b10011b7e3ac83ac8d431abc00e42e380fa0b8c04246578262246c09b46438b3a18fe27385988c4f157c7e745c98b92187e3cb87a08c0f0d8c475460189de1bca2e8c4ef10c516a6117925104510ff620f83fc8b0f01dc11041e58a82079410a457993ba004c2a18a70864713a41a485e30cca444c2fc414989c20c8c0a4451980220b3424b80f28a27099c054450f95b618046e144e786c219c2258c037005e351a237c037005e347a223c1d7084b0ac438343a98a9e154c176910307590c261a8830886eb0cac0ca4335884e125c00882d3016e44ca0b5c7710d4214c20b3c18b09c2472c235414b85aa17ea0a3c0351519022e19a83310116051c2188abc828f0cd419881471576022c2158ab709ce2ad421989c5066e289c26f867b083a062c0a58abf092a14fc3cd87c30ee1052e045852307060bd20a3c08b066a0cc41958ab3028e2afc0a5860f0c462b041a1841d086610ac4e28ab5156e098429f84f3235d052e19a8331028e2afc045851d083a0de4219842b138a2ad455b8261092a14fc0b386590ada0f7c2d484d30f7210dc220878915720e84276846f0bc2052a0b3c08b0a3a2c3c19a833111f60f5c2e8414b8ce22b020a3c08b06620cd447d85d7028e196428e83df0af2134c223853a828f0cd419888fb0c4d022e19883350706022c55f814589420bd2045c33506560cc4559814715820d0c19b8a270116137c55d83071572143c1c285130bc2297c27f8197094627dc0a28abd0afa45bc0a5853d0c1e2aa406f414585b62ad455c85e115660d0c0a291bb0fb1052e2be836b0cb1051e19a8331066e289c04584df15760de427e89b88117022c0cb83350662052c560808b06f226e40a3414b866a0cc40a58abd01162ad40cb84a1157e14fc19a8331156a052c55e842501160aa40cb8ab9094613bc2f0864313ed051e19a8331156a052c55e842501160cdc513832b061e0e141bc82a91572128c0a389f682970cd4198814b1582022c1c2837902ce16dc32a867082cf0cd419888fb0b0e16342c583d50ba2187c32c414b866a0cc40a58abf01160cac55983850686065c2be85b70a7a0aa42518ab913ee13bc2f090992226037a0a5c383070a052c04581670bfa065a0b3c383094218220a5c5b70cae181a045c331066a0cac5598337144e1d4428d84e3156a062c187808b138a059c52f83410296201c0b583750a32107c55b822509f62b0436f8aba86eb0cc419a832b15660cdc51387510a362ad433a8ac1044a13f42818ab702662ae41d083a9178105ae28d833506620e0c24a82f5157d052e18783850dee052c0a48475008a016c05441678ea2062c0b5408b86620cd41958ab3066e289c3a88ab503160e0c18784271346022c4fb849702ce297c0b5c4ff0a1614242828abb15822adc55c861b0cea0d0c31f874305f9059e28d84e30682059c0308ab7044a14045608ab90cea0314595416782d61bfc892869f0e9a0dd404a408b866e0cd41988a2706562acc55a83831346109c271818b070a12c452f808b137e1bfc0b3869f157e14c404a8abd04ba15f48ef8a9e8963146c27184ff0a1614142588abb15822ae4558861b0cea0d0c2478be310c526fe213851b09c6062c030808b156e4494112850115822ae433a848f0e99268e28d800d0022040c4fb491d900a199a3a8c109021e297c27f8aba88eb0d040b54167866a0cc455a830f0a260cd4195833115660cdc51381090df642540a48045029611d40b38ab70cf2062c1c284950a32109c21289c5157a02a42be862988220fc2289c335066211d40b38ab706562acc1a08337144e042447d83850a26137c55d84fb07a60c1c0cb8ab9094627dc55a80c505b605a437e86e10ff6003400889c5015a013c005844909a6189e31486270a7511d619a832b06622acc1a08337144e0424219843108562ad44e28abd156e14fc030816b23e61bfa0b3c47502cd1b7e30d866688eb0cc419a84751572126c3a8416786620cd423a8ab906562acc1a08337144e042433c8383060e0aa455d85031582247424c89f70dbe03040b3491d866a0cac1988ab30c360d0419b8a2702120c3c1c2891d0ccd11d619a832b06622acc1a08337144e042433c818b0706268c0a584750c7e2ad223ac38306620cd419b8a2706562acc084834113461bf43c5849106f2137c55d87510a36128c4fb8ab5018a0e8423a85e1158226e631186708ea30cd41988337144e137c55d8751032d268e0b480c1018a45b44fb491d83161ffc40290950e021e6c0a4816b0846011402d89a28ea30cd4195833115660d0419b8a27021213e427e8ab91582)) (q (ReplayFast.packedGroup 6 0x2242141c0c105060a1447f8bc3020a042486d88888507062412782829223068478a84631e3122c606086f912ca244449e83191786041408490db116126fe1d680c10df2283c53b850d137e0c445e1810521b529de5078009000e04bc4ea8109116217844554a0f92ca17844ae49d59d92118c76649aba2aa1d1a48ec0090a720bd40d182c301ca0b8429b85830c6a128c31e829f057e0de422a88cd87d2197a17ac065022204ec15882d50a72002429b80eb0ffe1da408984a10c120bd42ed8635124e0eb446b88cd230245b44ec8bad10c22b4c44948d788c6119c73248cd9cd211b41d68f9c8e9b1d34144828b1c2d1d365ec8de88e83068457c8b7703420a2457c4065822200240d181a100ca1d0423188cd01d60394170858311ae24743a689ab1e4e3fa4705828f137f24f42f089389357002408880650e82233407581a3123a039417082bf06f214dc29c85830c6a197c31e84a307d20a7a48ec11100ca1d0423184551f1d235e29b85390c6a129417a48cd88da398a3ffc5e10bca253a3b4c9ab0bce252a032c0650e830eb47c542f9834639d415a8f6a80cb0b544c8834f02221be429c80090a6e183c0328c0f119a1da40608a0d01d6039449082e10b0618d431e8955094e0be4483857f0b350be618982f91f1e1d0483c870117611da64c881a3058625142f1898d02261ffc3b448cd8346233416189450bc612844c648cd8012235a032c99102220b540048065119a235e25180e4919b068c16189450bc62634252886f0fff030c731473d806a3e32032c065141a398c0d18065141a0b0c4a2873d20560b54061876981fe21ba032c73d05aa24846c7806505aa2754490473d8e7a016c16a8991069e1be43078b3917fa1c0448e473d800e1cf453b80848e7b04440d18a0d0586251409d82b51cc504460888f968df710d42cc45d1873a3adc8e44473811e3a6a148c2af0275044616a86f90012183c2e888cd022203ac4a78945127e0d3c14887ff0e7a39c45d68b85124e0c44300815905f9044629b8539119a18f425386350ba20b5400481a30c1e0b0c06080e505c2128c15f82f5075a0cec239808f1f4a3ec41cc8c0f1f7610f43c3873504fe044400144738df21da40b4899112ca26ac37d86fd09221cf43c58473087a1e1c39a902f06220bf2466c009119a2ee407548cd8ba20b540d181a1058625147388bad170a249c5078f208c0300240478d9d1f62303c2058fbb08ca3e92141c283050a2c3a2e8c2d500120a8c0758e710346068406180c9055e21bc7888b85179224ca16ac1a30342183c46688d705aa0b0c46083490bce174440086e10c022f1c5e68857150a124c16689bf01e6397c72581d7051222cc45f82e524052f3646b82d5178e23340d182c31182179c5c288bf1ce223340d182c31182179c0d082af1e222f26144850e978f23340d182c31182179c7cb4601919a235c0d182d5058623042f385390012001c29b8635243218045428857170a22fc13c8f968c030024003921903460b0c46081a11d0209e445f85dd02a10b5646b88cd09de14e400485370c1e030450680eb01ca22ec15182e109460d342c186350c7a0bd425388d30bc2124430088010d3a1e2c2398f97034210f43c38735205e0b542fb828b1e412ee6879858383462ee202bc58300ae08b25e1c1690df61cf417e47698df20d3c3b449cb8342271c4e54bc1880e065a4f2c9e5021e04244674bbf8cf619e44cc4b11884e10a42118b10977718ec27e863497730d4415f4bb398e204f465e416789da059a5b1c4ed21f22d8a5d8c06702d92eb60ab845b150a03244304b63831e123c5b14ba789f2065a5bcc467056a2512590cb2116f2379a5d0c4fb21792e767478e9b07ee35f2379c5e70de619a20b3c41f02cd2e5e2368f9c972b0c9485240df81be1264078d12d01e12e4e89a89c09723128c0114b8b896e40b410e4b8585ce45b2083c037020d29ce2a18a7297030ecc8ea89c096b314742b48b5881f70bac07d4b0b88da03bc1d98b0b02b92dfe0ff812283330e640cc4b7d87321a525bdc21320b12de60eb81df1be52dde7a4828d1e4d2dd67248e3d051a3702334c5e70cd12dce03b818496e3146c8e14b63884e1d3a5b0c3a100c236c25adc289051e39fa2ecc3310bb12d662068c3896af1284089860a966b09cc1034b3395b6371a595c53718712c8664d8b33191d2c3e33a90be95f337ac713828b1c1519a61a486688de71bcc2394ad784f2350a1a1c67506862c8490745d985d2176414c4291869e19920a4c29102912b5627c8588958312748d14a1f851e2ef40ec8a1f0f992afe01889fc957b0f740cb460588a2181255dc5b90ac647624e0c3990a65231e19289c1245e231a55cc47d032d187e30f8bbc889b113429d48c7918e06523cdc0b30f352ade21882a8956b11f42c44ab39552293c5f54aa987322a845fc818d03162e2c05d86cd0d9e416c5548b59005a00bc0188b7317722fc4266819295530e641f783e5180a2fc42ae853295432aa45504ab18abe14aa554caa917d6118c6084aaf8946065a51ec41314792aa61d6845b15432e2c0c6818b16ee02ea3a8c55f07ee14aa38fc42f0ea1079e2a2849502961c7c0f34a9f8db61f5a546cce30aba33a2544c4f909b129f61228acb06ba073a538c2b32411298e2f8846d05662a8204dc0390135) (q (ReplayFast.packedGroup 6 0x69c7a284631e65099e2f28fc284bf2efc00480650442039c0d181a1128a26344c582cf04be23a4104820704d6007c1268265120e045c4b4883d124224cc29f818f0ee20d1418c909084bf0b3c4c5841d0a6e150412f85a704ce1674490842f037a25a441e801314e5099e3dd90f90f8a019429483630346092c0a18267120e20f4298895502b70cf40ad453180ca183c312811f131e227c2b8846a855b148c30581a300ca0d8c15f83ad083a068402d8407013e081c0ca830f104e163403a8531128a2634474898b107a0b3c37c854111a2063c1564531977e10740d181a11176234c4a5899910920b2c12f818f0a622314156d09302d60ab451448c58a8625c2298c8c50276063c12f82cb034207640ee8f2d0a62247615591d6918b068c0d088c491a710744cb88d3128624744bf499785b2068c41588450bca150412f8c571f0a44547f748d3883a234c4a0896d123b179446848d384ba0e8435248d1834606842a088c59f0a3d3c0eb816a9177237c47888e70bca238c4e883a1201922c64c688e9131620f44df8541001a05aa413c407000e14dc04084350b39027e20380070482027c040450d80ca0304110805b2302068c1b182bf03420e1410386ab0a1a251240cc1a1055e3cb40ec8fee8d5703040d189b50c5a180234bcfdd08ca3faa316c0c103422de423684891e62401c0ec88de85f3262c41e898f0ee2227c3dd90f904150bbe0d181a10aa6081418a802280cb068c17782f90c5a01941618e71062a215a238c4711176018c40c447180ce018441343ed8226068c0d0854d1669079621a802481470e840318c8080cb2474458862d05f21aac1d6852305de01940d182c310ae028c1758101001a007c0f280c9128220ac1f6842d16c2250a1f6c9411296153c4a4853f1f85079623881a31182234c46282cf03ca153c468853f07da3e120f2c41d034606842168b35119214f41d08b828147068c1618555122229dc00680a31182234c24881e5117606f47c285451189079616781a306c2092c2c6824d11a215040f283ed855e3fba051c00d034603244a5849107da028c48b83610496165c2c6826712862524415854100c205aa051c00d0d2e0c3c33681950146009234bc25106960b6433c8189083a1a5c5a7869f0fca265c10a882b086a25221f6c1a107160e0c17383ec94ef068c16189110aaa148c0d0810107160e0c173902b14ee03241f6c92707da23f40d38f2087db14e40d085a907da08aa53bc1a30342230445d83bd037a3c440ef8f84923b22c417c82ef00b61802488c8df019222ca458c62d05f239c23c5c00700fa10bc042462d80ca002448844718922123c4b842f980ca00240d182f9116203aa17cc6ab075a0bbc032800903460b0c48e8437230244fc316847110ae11b43c58a7705f23b64460893f0212224a53bc2b3118224fc44981091d911e2e86d838322d911c6238813b0562398a238c1a30586001c460893f08e2250c2cb842f122e20ac03e805f1ae111c64608341034611c46b8806714ed11c646084f100b605b44a086fd091e0e843c58470923b068c16183ad05de26d448e8af991ae39a253bc061122e20ac1b08a0984ce092a48ec3ad14120bba355c6ab09462472504cb79172d26d650489b51ef211947c049b588ce11b47bb448985620ad4244491d936a019236ec1a3095728242558e708d570eb448e82ef10ae00240758af90dba2be448e82ef10ae002407582d514ee1aac2a78065123a0bbc42b800901d639d42c5898095f324744308a7712960bbc4a086ab0aaa153c0e880650a7a215c00480eb15f2162c4a14af983420e8473a8e3f165a089c1ca4ad39cfe0ac47544acf9d420ac473c4a7780ca12844dac66b032d1aae5ab86aa8ff7068c0d090428d570bbc48e8857001203ac0d181a114ee1aac10488df11e21b762f28e708d5704ec48e82ef10ae00240758e71123a29dc35582ef10ae002407580650a72068c0d083ad004e008c138820705ca1b7473a8e7b08c639e489f86230bbe39fc50f8dc68dbb001c15888c110c2252c4a0892705120a2c1ca853f129216342c58917010a250c03389b48d57003429c82ef10ae00240758065034606847258e3d1c8a0ac446088611296237c278849305b61fec2f886dd1c9244943558271040e0eb417290530bbe390c311913e8d5723040d1800710561aac48b83610b2e099403f824a94ef24741778857001203ac0e88027137f068c5678a77137d215e5d68a8510ad247600481a3123a0b8407282c294ef075c5a449bf834606845678e3903ba391248ec06506ba24560d182be85df019400482ef122303ac0d188b186ba43d2446ce2d056238da37cc25104be24842c6898a8bb30ad47fb450d8a1a04ea177c13b05de0bd44a2850d855e0cee15a8f9685eb068c16142ef83460bbc161894485df398c16ac13b05070ac4738411196b6371a032c2d5050626441a7811100ca1be400481a30c1e04ec15889450586030407282e10b060afc4aa837905de24cc1888bc3020a042486d889e85df068c17082bf06f21432141c11100ca0b5437c85390012068c29b81a10c1e0bd416180c1141a03941708583057e18d419d837906fa0eb448e89bf05de1764328822b116224441418919122a0c445e181050212436c446428381820a0c49588fb06262f0c082810921b6) (ReplayFast.packedGroup 6 0xb7c5bc8f8e8cf7068c0d08b750cf63c2c5bc8f268cf706845ba81a30e8219ec5bc8de48d4b068c49989270cff12244da467b834606845bb8b75051a2de47874653871614dc05680a9040601d403b85b70b39192629b859c8c5b002416f80e703420e0c1c5822b06f60244032800700b218b42848629030918b600381a107060e2c115805906f60244032853707e20f6c52e84c70301024621880908c4b31ac8a18c688beb0e0c1bd85390a6e18d4319812d0605024604885f48c471fb4090c5390a6e048408f863c8beb14dc2d8c42b0b31169e0d1835b232d14c629887691319169614491fa8a631ffc4c885e3128913b61ad896a89c31384462899889c315042a2896c81bf0b6c06f43218012001c190441d958a240a190c6230c4a04da17dc00f0ecd0bbe44488fb016e216a02bc1a100ad0b6629c853702420bba156c1a3034234fc69c81d718e50986411801110b5054e0d181a104e2007c102414b8a8a339a048c43100ca0d8c048838b034614dc27080910226054c4cc82ad07060e2c29c81a10296243411585a90ada01140b0414b8122044c0a98999055a01941b182610296277c3b8897105f22e644e8415385b20ab4048806506c609840a587c30d361ee43ba8113083a14dc21589df0b3a40ac02d815305f20bec47442f983460684276415387060e2c0d0825d0126025402280130452240a0a5c7c30d361ee43ba82ad00ca0d8c130814b0122044c1c183ad083a14e400481a30a6e068410882590856277c2ce902b00b6024c04a80450096003410482f90b0a188c2278389064205bc0a988870026226a1c4c969002623a2190c1a305860684104816b05f7239c1fe88e285f3019429c85370342197c4298a6702a646a4177c11f0c750b6615682d913161dc429f896885b30ab403283630a3a09840a5809107060e2c291853903420bbc16c890b0ee214fc48142ef8706107412c82ef0ee2174c33f853f0ada197c4ba42ef822610740d18537034210ac4ef859d12fe25b481583a100b61a9427688ec855b024403283630a3a09840a583830716148c29c81a10c1e20f4156882305b308ac1c485a8855b044c42488450706107429b825b055a213c32f856d0b4a10ac3dc859d107220cc3ba902b00b60ff2156c1a10ae20c8433f87bb21f219242e181511051098621a82ac829710c40a54187834220f4411883910660e84429414b8b82024408982c707060e2c1d6841d0a7200240d082d90c461944227822b029620f442288491046124412d815b0a82207c16f82eb1056039c40780c70db9056e56e85fa8297024416c86510c46019486f81130b82153c0d0809107060e2c11580090a72113c089806506c60eb430782ef02960b7417382e501ce009c110805b0415052e30781a107060e2c11582ef031e002429c844f02262efc16383ad02960bec248818702b625244ad890b126e1794188833d04b237420adc2ef058e044c17d8491177e107413085310bca17dc3f087e50f7e169c29f82f911f6056c49542f984c2063c17c88ff06220cf45a742f985f22542298c1a30342237c276c2eb0046082217dcbbf129626644ae890d05f224e20c3c1a105f625244ad890b126e09e42f281a71e59052e0d08383071608ac16f82e1004e052c476890b126e21d40d3800f030d052e0d182c301820b8416f81a107060e2c1158113058e098427682fb127224340d3814a85f712442a082fb0bf513b6089838b083a068c29b88f110b22d1c3b384e18856016c58f414b85be0b840138113029621645a381868297068c0d0814b10ee003c3f189b11989052e248854102960bee4d2877085df063c0898bbf083a06844c6898b12aa241c130831305de24cc17c894505be0b84474802710de15040d3800f199d0be61898261031e0cf413c92110be90bbe089898d058e0b74172894511d20cf42a0909285b30244089851d00ca0d8c1d685390012177c16e82e705ca039c01392270aaa08848c0805b0286082c4a288b111d221bc00783bc84170024073816b11e2237c42c85e5018e39c20b5c1a3136a26fc3168819129623444a441438012039c41e882b103e203c06389be812301941b181a30c1e0afc0a185b1055a47dc2e082d90a52016c203809f032a194c29e83ad083a068c0d08553040a00341058b67029e0cbc194804505de05ac048898b12fe25b435f877507f90bbe29b8585107a20ac422884f107220b4419882310520e842b882791fb1082e17c82ef108a204c4278839106619ec0c584e1041613b424791ca85df05ac453899f12fe25b4270820b0cee2d8a16cc06502860d8c2d882ad034614dc21589df0b3a154c132824b02de0bba156c537085e0a6403a859c84bf0cf417d4143834601941b182bf0a4600240d082ad0442039c0a18435166a00940814143834601941b182bf055a14a48c085230c160eb420e825f0532050c4a48999108a0b3c2f282d90b2e092c4bf826511da25b424883a1002615145c142d98a6e08520a1c2990a46182c29b8143042a21240d18597049609944788971130200942a1801319fd0a660d18537085e28242ce41438a46182c0d185370342050c2a089d1040e099e13282148287068c15f853704ce20ac3b887bd0d3a050c10ac42b0b39050e24881a30342092c406814304ca23f446f82d9042a17ec2e08299124e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19e4167818b069213cc18f86651002201c34e8b4f0bf2093429e825b1655026e18c806500aa028c0ba809b06ee096e29c85370462065432a86348137019402a812103460c640ba80a302de0af402d8a5d075e460404883f101361bc486785550d56096a02ac1a102a2015219cc2af0d2d096e1d78af91ce1015602a831900ca068c051816f06ee14dc0d0859d00ea096c2a782071431096e18c806502ea068c051816f057a14dc2ce807506ee065402d83af230206842a782070a1a096c458405580ca028c18c817506e60b641bb8231032a0ce4003858d00aa02021bbc0070a6e09048ac43738a6e0c8419b81950cbe09043e84319812202b40cb84a303460c64051806506c600241108345857e039a18cc065012202b40cb80a303ce09d40c282ad86be1afa13ac0090417128c07341e78346482a0adc4a1032d02b6051809100ca14e400385370a1213fc28587bb07b618cc1aa832b0606047c86985370b32001c13a857f00b215f41f840a3815a028c1c5837b012201940d18537094619ec0cb40ad81460e0c1bd809100ca461c3dd819701f20602051c11307060e2c1bd809100ca00240ad80a3230e1eec91382dd05be050c01383ef015a034407ac31d103e2d1c42c40d18aaa06843e3893911ba052c49740a38226056c00480d101ce0b74048806502e60e2c07a816f22c60dec0d1824b0aaa009c1d681e704160ab442c88e911c6239c46d881f0022028a156c14303420c7415687c71272151449742ad875a068467f87a523f5082e032858b0afa17d20f3c38b06f6068c12585370b3a059e1f1841a81a3068c16180d082c3155401381a110b2237447189d1103e00443d241438a7219442ef40d181220194156850b032e1234110811301ea15540139181020a056c2b6838b0342183c17881510b82194416c814303ce059c056804501a2221c0a488f481a3044c16381a303422c844df83bd145203bc159887710aa034443d414382b6068407a811305e205443288065055a088429c805b0aaa009c8c0856d07060e2c29b85870b16050c2c285a9008a05844c5816b11d9059e4a58941128a224c4a1894d0cf2059a0f3c11300b6155401383ad000e02040a1858d04162c4447486f903ce262c1c48aa6855b044c07a815b00ca068c0d085f50ca20b0c0a882f081eb46040ad811306f6019400482df01ce03d42fa865108b2146c0c2857d0a9e0be403b80750c91093e2088a5c81eb019408982df0012039c1108b4d00b60b940ad82c70706068c0d091a304120be4586807700ea487407a886f10ee219c42d885f10d6218442e86790bca0e841fe8319068a093c61d874481eb06841c1811300ca142c16f815b23460be400480e70442068c1048b0d243a01d403b800d0122065c2468b4d00b60b948c08105058e183c07a84891282250c1d083fd0eee1b84079860111ae3e72115ce8f06e647ea07ac18d001a0b9416f8113058e0e0c4c689451266241c490867906320d14127837704be1b944aa80f5244602dc44f415b86f601940048007055a056c210850b0b1a162c11582df01ce489c1108a5d242e0202244c3af034626d40d08489018e3a3c7258e810b4a2cca210c0650c4617d2115c09102260e2c3a0815b855a0e0c032815b0cbe0b6486d415b855a0e0c1bd80650012056c16f822b0242461c3dd92268457044c00482df01ce0e0c03281a3034208840aa854f161a08220adc5c1055a06841c1838b04560244032800902b60b7407390db2302048408f850b0442065c5a6848d0842216446f88e9158e1b72210c113177e0b1c341816b131a21bc4a28955120e079c2fd818d06260cf4870416b8012039c110805b169a154412d8587004205ac0a1425b80b62d342a885370b3a01d4010820b0285079e4c685411315056e08985510b8206841c1838b0456147c013825b09c21a0c08982c703ce10840ad85fb131625b44bf88750fc2005420f876524491086248849512d1079e1d7898d12e221dc4c0801519fd056e0ad8967126224145b581a703cd056e163842102b5096e08982c710b2239c46c88f111da2744210825b0932056a28fc09100ca14241b542ad8706024403287670a120ab42fa836b0cbd0ab63b386a505ba18b404880650c520e0c32f8509032e12340d0838b0456044c01385550b6e147c3ba82ad063a1f1a3bac07722c5147e08982c711e2237444388f513a2147c3e04629812201943b385090d4a0b740d08383071608ac089837b0a72001c2ef8321030601dc02c86288ecf0e0c04880650ece461c3ba836b0f7714e429b84ff0a1618f23bac06507061d9c35282dd0c5a06841c5822b0226024432f85f50a521d0429b81a10b3a01d401082ad13961f1c18e851e855b001c02c88fb1122237449b893b1052012c2b882ac8ed3068c0d087c701de2c823b3c09100ca044c352862d07160dec0d18537058605bc125859d0e8315542db46bf8a6e1682352c38307160dec0328539034614dc352862d02260bc40d080910775194e29884c28c5b0dec032800905be039c31686530a122dca329c383071601941bd8539034614dc32986a589fe142c31e83030cf705dc1258c028ca70ebc0d0806501220024172862d0ca60b7c073837b244e06148c08a5d01320dac26186a5139619ec35f874d0e820a2459787e68d7f0b7c33d81110276) (ReplayFast.packedGroup 6 0x5865da8142829313dc0b6414380aa14e429b84f92401050606882a8825b23044a18067122d048627089d081bf01fc20c8bc081a3015429c853709f22b4205bc1a30342153c104816101ea0522056c471119220e402f891e8147230c416805f1231027e24d80548123068c504406580aa1414530806500aa1414219819680cb015403280d92462015424f802501f901960488065065e068486d81510bba0b6204dc54f05f10196048809b066e015428282a9119a0154048809f0a0a026c154812106c6047c03285d7020a0cdc011818d03460684307843113be2efc10482f1032a0934051831d16421f8c270816b167e3362051c8df11ba097c470409f81221fb404dc09105b2015429c8537029e276456a863a8123024402a85050b11024e24c80f08123026c048802300aa14140d181a10936065c04983e904ee044c923860c81270154282809b0122024c10880230346068405b8277022608142a98730813701542828ab68123024402a8505000e0df40c1809b04d2020421682a8813702441c280550a0a0df40c180930422026c13b849d013e065a04dc0550a6e02dc05185848127024402a8505015a024c1be81830e72026a056c0910046240c444826101a202b446c89030342054464985db0aaa24342a28bb281a30bbc64940b780aa14dc3288097956e1612049c0930046015429c81a30a6e068411680970b520c9c1c18655040a18ec05b910301a20c745aa40b780aa050c24e830716da182a049c0910046063403280550a0a14e40d181a10c1e2184433880f10aa024c42d822d0ada025c42f82c9063602dc2d4832707061954432820510f60cf442c867708d609748c740b7849a09ac131826f10b2078c2bc8874812f068419681170451024e433880f084e2154011818d0096024c0568859063a0b2c04b40ad8346068417281170409024e40788550096096443384270046063442f80ad063a216405b90cf06f60e0c0898183230e21dc02d88650cf2024c34f8140816f0e148c38ad710c902460488055093a044c8818a4d08aa2b3204bcb3b012d02b60d08cdf18d20a2463340918046019429c81a3034209d4056831f00b20824139838305ca14f42d48355012225c44338941113620cc497804b016e37dc06f8d188123019413a80ad063e008c02c82e503460684104853d0a7209cc1c185a906aa024443b884911560ddc49c82590669024603280230c1e041413a80ad063e016416382e503460684104853d0a7209cc1c185a906aa0ef40c68679092a0e54210880f0692217c12c825f10ca04b4438832310fe0c8404885c310f510860088813105202dc6fb813b01bf0abc15880de877b21844158893124e02dc2bd43958276337c24a8679031a0e244078855084e025a1c4c2af05622b8a1aac0230346068447e890d12060bbc47d885b04c2323c6488c9505160abc1ca431f804606340d088f111be238c42c881f110e19e416d8011084e025c4e488d8812f068c18f82590096025c635891d18dd02b613a80230342074418e8555015a0d541bb8545113620cc02589c912050dde0d088491156012c4e4890c86e7252c2a2894086ab008c0e88555063a339a13ac02300ca153c13b856d04ea068c01181a10a9e082446f88e310b2207c4e888ed00222e9466c8cf70f860abc372851884ef068c01181a10a9e0824116827711c6216446c881f13a2221c008804b18e109de2a7802304eb0c740a4c4e119cd02b60d181a10c49028e46682a8812321ec0a4885480cb01540d180e10585015603280a303ce015404880ad032e09dc13a83458a6e181c4db818084ef09dc02a80ad00ca14e429b834506aa18d431d8529082213521aac0650146079c02a8091015a065c00483550946489a1a2c05500ca0d141aa89e8868b019405181e704ee015404880ad032e019429c80090a6e128c0738607174218f213bc055012202b40cb80a300ca14e400485370946114c25081e701ce489c3038afd06f214c431a865f23461fec261426d8e9a3f6c3778f2484b706840a8886f10ee217c433887b10d6170c1d0874d1fb503c616d80f10a2105ae0d08b530fc501660d181a1219e0824139854e80af0ecc471405580ca015402c805705b101560328055075a09dc04880ad032e1284136837300f601dc05181e700b2460429c81a104b60c842c5816b2232177a0b5c023139e15540d090af02c205ac4df886f0ed224ca12dc53704b6166a136c0a300ca00240d181710689016604880ad032e128c004806500b205c405181a3068901661d6826d00aa01941b98077012202b40cb84a100b10dce02a80ad01220024003841b09a2195a02cc06500b2028c0f3853104ee008c261434990aa216c025880e80b30244032826d00aa001c29b83210442161c02c824f0b1616141f84277812202b4557426d812202b40cb84a304d906360c7818c84db01940908363014609b40ca8055012202b40cb834900ee008c0d181a10942162c2a7820904ed06360c6880e8693028c032800904420c660f380e684ef01dc03d827680ab0244056819709420152136c33705b1026e003826d04c6020202ac091015a0dac051853700aa026c2cc825b8a7214dc2bf826f046218d204dc1a300ca0c640ba80a302de0af402a8531024202440568197091a183c04d898d128a227c4c8897b120e)) (q (ReplayFast.packedGroup 6 0x19ec0ff8f2f04260a3c2bb447d87320e6c67e8fff200a4004320911d0cb21a5c70840a18ce60e6c1cc85890d561a940508f2f08fa11fc23c86a288fb0e641cd900303a23a141cd83991c223f4c1598226814311dc240847d032e028491880228d4b162435581ff0d4a19ca355c67307360e6455a8cfc8d4b2ad434f46a387d6065a350c1a10346082234fc67308aa19ee1cc839b1ffa400c1da8fff0ade401440b867b20011a362f889a88b1319cc2b783b507360e6434690051ffe162423f8e112462115474280ef0cb24004320887c8d2f03bc43e468d956a19ca341c6d91e6919ee32085f10cb226a2339c39b07320e744758ffa8adf0e741cd856f0cdb197c7d445418a82266c4b9854311e515062a088e50a7e23ba2a0c5450a8225ba31ec1591196206c03188bc85d30ba4881456f8ef612542de856f0c760ed41cd83990c7a44347cd466587323e6a31ec495099618f22b7c5030ade197e2de8055213906a602a81a88caf04540858901233e222a31ec39907363e6a31dc055226118d602a8b9e8c5b015486b456583b210921c8c56507be2e9c1c8459580aa16521dac3b509360fa40cb8501075514461cd839d1f510ed61da8495873214421dac3e307d20ed41cc839b09360e7422d8455032e18b423f8495223917ae33e836901c50ed61da849b06450ed61da839907360e7422d862d08fe3a1422a8e1101de33f424acfd307320e6c70890011d0a0acc14684951ffa01cc5bf82c302a224a224ac9f121150ed61cc839b1c220e641cd849b073a116c1da85ef07d2065c316847f1d0a12541598fd2892b033454f85ea876b21e422a844110e60e6c1cc9001185630bc1ce845b07d20aa417f886909c6140c316847f10da125444085f11d0a107c2f183b5019a1d9436987950d96137c05d46338b76311a316d01508fa400a23dc47b032d0a7e2de8197053e11fc22746298aba27f2312c2f71c0d188e21c90731e6918761098d488c1b3edc2ad8fbc8c0f13f45ac46018982065a2fdc3df032d17d661c84e70ce216741be916e81a334540688d8a8be700140ca89e3071912ee0f481eb03290b6e0f481eb071a0a540ca418b8316137c3a7878f021613ac25d40f385b603ca2eec4630fd1176e2af87aa835b06b42dacb4121d10ede1cd83b68b6300ac5db45af83b20ad452945a98abe351a2d2c46313821e1441b459388c6097a2c6c3f70ff90dd62318a3086a7127c5d3410186a60dd200fc2eb003e04020b4c4f502d1125e24b8493154915fe01f80848afb19542c2457b881e065a2bcc55d05ee190425c861c8aeb10340cb401d940a00722a8cbe9208a10ea28fc2eb1039146628c8fed09723f7a28cc4b5096e3f921dec02f077914461ce8f9c882b0e6c01a841488e30ac423844e183b2138452d450d87e6078a279cb6f14b513be2ae810689c3171438644d5806e27f2248c2b103b211c633990fa88d70ac452a4421873615743d544078f3a02fa1dec2132091022e0458592876f00d4349439580aa40da1bbc5df094246921b3c50902fd0d5600280e686930d6c8e7433589d2199a193cd311a860bdc6a9432387d2065a190c2ff075506b60ef81ac86130c24446431f89de1bca18ec0370d190c6e16889da8233147408c43098182309a0a4c34f02910c0e5b889b885e302bc4eb42ef89f6484a16cc2df06110b365508bf885932aa45f5429987321d2213bc0af01c9099e1d981dd0d4243a212fc39d076d085624e819683c7001412380848307084c88f406d873a156c018806c82c30d7c1ac80e282871fec0a0c58f0a9d027e16682db1295015604f8054816f22d44828061104501960d1818280ab015443180b700ca01540d180070a6e078c2188197174e140c0a1816102820e4455d8353242e09a406f824a83c702dc02a853704c20eac4f6418386a61a8a0a0c5010a061682068c2131b3102de02a8537016e027c0c180d10a0605040cb82730429050604f80b700ca050402a4183816e099404f806500aa03440a0c5030cda060c0cb40d180aa02dc0a0809f00ca14dc12f827701a209842be865e8283027c05b838303c614dc0cb81410b6a099a13bc0070a6e065c13a82c904c7068c1314275880e1bec06f426386a629920b0c0550a6e14040f1826302c1097e0a180b700ca01540cb82d906f20e140c1c52312d600240a082eb01c6097a0a0c1a3034247dc10340b78342054402a8183070a02dc13a85af0cbe050213ac0b700aa14dc15482618a022d7a05bc18307160df405b80650012147429181e50aea09820c1c0550306127c13a83790706078c0cb81e50205069e47e81a7124d079601281e5013a0a6213ac0550306127c29b8277032a19b417781970a0209d2177c66d0a6e0b641a982c98b3610b42d04277830609dc02a849f149a019429c8009000e14dc1bd82c9032e121446684410c760fac3c4830285b314e429b86350cbe16b42d842c988fe116213bc055093e293413b837b091603440b09085110644720b0c06500aa002400384f902c109de02a853704c20654280850304eb050c131c3530b41060e05b800900ca038c0c1426180aa097e526848a83c70344195814283070154004849b08b22934220830b0916140c06881430be6454a05bc05506ce068c381802709361164161847f032e10cc21880b682d7068c526847b0585) (q (ReplayFast.packedGroup 6 0x1c1ed8055053a25444a9845307ae0e842208954864f015414e8327079e06841f283e3045a23fc7898f930426350a1cdc22d11fd0c9e23e81a3076a0f4c1ec832709fe12041cd8a0d058614c47cb439b8736123c1d78055053a107c02a8083092a184c21a898e892b26441d08978891f044c0a2448187b214dc1da85a087b30154177847c87a711f402a84f90882135a1dac47d00aa13f426b844108fa13f4193c05508fa135c1d68083076a0f3c0d083d307b217ec1bf8481061e0c9c116821315890f6602a83ad01060684229815107b247ea240c055034217ec1bf830f064e08b48fc447d879e0e8c247840908fa12044c48f8f08c63e5a240c3cf07460e6c2408ec6891f0f3c247877b08f9123e29b8007079e0f6c22d83a307e60e6c763848120e23e3a240c4b71f1d11f61e783a30736015414e8ed901063f5425b8956874714e400480070a6e0e8c227444d8826020a221c055142d10d602a829d12c225d41d08082883f254c4c3861313050f6654383b4879f0e6c02a829d076a0f3c7c683d9086a107c4ab4435896612e476d441f876a0f3c7c683d90736157c20f8ec716723e3c4fa81a31eb201541d682990105107e25984b91d990f661cd80550a7200240d08455089e37dc0a883d9150e24d430d8617127a24ec281865907d2180a1ecc39b00aa0a744ab892b09720a3c77043cf80aa136c26c89f908aa0f5c1e78f8c87af06840a88055053a020c136892a879f0e6c2af81a31d8e3d6459c8298876b0684789439d8012128c23c817f01c90e6e02a8f988733141c30a432d86d21682190c1a30c650c3e7c98dbb1da10a86009869485370f3c84f884c84df0a2c2bc425982e6065a0a7c21318a1043e1ff857481ab0bdc13e40a1880215ea040c4350101013e28d8458809703540754013829e0964009804b0736043c050804f07d610c42198553004a11546dc8d61102e406468480890641096608780a104b1043e1d6810e84b31704025839b076a15bc02782590862154c40b85410d4909662e0810f090211dc0258ab90cb210c42198553004a205c88e86968027004c215814f0832180a009c013029f012c2884013821e004c1d7410f8736012c3324013821e11e423f8197021e120405083b500960e6c1cc8433004a33f422a8012821f012c1cd8399021e0eac742410f875602842b783b50096115423e9165009d004e1cc839b0ade40140508fff20021964320885112ee004c47b404b84de110c1d7826f0886125429a83e5029e012c15083e30732096422a829d0cb21144087818b045a06dc135822f0706020c304829a8107020c7c5429b873222644b1892d12be170c7778d59027a385a087c3991212222c480890f021e185c7784259892a0f5c12c80090899062e8bf818a84b30f641f283e30a5d062e196822e809715a41f283e3088609bc24a82a104220e6442981b907ba14d4228860108aa15c4410829b061e0de48bf8659053a2af4271814f036a0e741ed80410152182429f854d22e214f45e8880d057e300c025883b107e20d442888151086206c247841f0cee185c0c5404b831e096402588a1115a223c87188948a9b153c2a685568ae30e646a2454d8a7e012c2a645578732214419088470ae2402a2a6c399115e22a445285710c2e403a29fc899009620ba221c40d088514be1cc800b0342214c1168808888b01dc011444388860e741cc8abd08a23e72069c2af01a5110e13783ac8643211c41a853f10950ba60dc8821173509be1ee804e81072c14764404f8936013c04183e50d3e2ae42884083809e126c0cb85050a060bfc18380a10ade0ed41cc83f1064209bc22a879b08fe1964302844318b206d486a8a7b0e6e020c2a08daf1d1218f4775426f86421252027c2ff0756126c0cb850505fe0c1c050856f076a0e6c1ce839904de0f947fd90051ffe1154222847f0a9a19648008e8521da19046d6898511aa01840ac88511dce485c027813084df126c0cb8307076a0e741cc83f11f3a141428180a10ade0ed422a879b0cb2110c62c81b5036e08bc174826f0aad110e1cc822d10a6242445b890f1226195c3088ef08143028428082a90856028624d80a10a5e0f745d385692196001c221853a8a5f02843bd8494878709ac5f240a1893614bc1e180a10ce615bc1da84550a9a0e041d5454d87360e6423e8e848a5f19cc1cd83990a5d0f0e24d83c28a5f12047cd43c381420f0c04e8673157214ba04ec09d004514be1cd83990a5e028458683c38ce6127c1e1923108fe1a8a1e1c2eb093e040c339839b07320f0c297c52f1aad0f0e2409230814319cc33d847709022ae491883c30cf619cc23b8ab9090248c41da856f08aa1964050839b0e861aac2c486dd0d1a1b9436980ef0a9a205c35288790be2408c32090208dcb21f400889768d1b1a342a6d10b0a9a457a346c39b0ade34341da8d070c82342c40b868d1a091b761cd885110221b4c0778d0d0c82341a369ce970c823a72355c39b1b7234246b086ab011220422c4c39b1c3e389468f8c971ad619042c446ab9d3234240778e208d4b407480b864120311a5e1cd887d135221444bb89a1002214fc682467b87360e640508d571b5a0ed47ff856f200a19cc22a90010cb219042978cfd0e86162604488508a5f0e6c1cc83b51ffe15bc802867308aa40043208e110a5e) (ReplayFast.packedGroup 6 0x5f202fc055053a0184221805f12ae03640488d81083a028c033842f0559017e00980d900c2110c04883f3064e015429c8009034204ec08582ad085e017c38c845b1d963ab476b81870abe28540cf83d7097a020c89e89c080bf01842218d81083a233c491805f1081042e0308055089a01840338ecd07e6476c231808f1d95042620e892281b3018402a80090346203481580d90212289c0418169055a1404033810b089604fc2028025009505a621580608213104c20182ac81b3018421582ad00ce1102048c32700c2015414e810902b2110c04883d912ae0bdc21582ad0a12279445190dd02d20362156c1970836127c1d6415980c204240ac817d894615d20acc055000e14dc28e84d72221042603084a300ce27aa06cc92b117e045449a4091864e015414e81a117de3c8c78b84b912ad019e29c800918290186193805503420184048815900ce2fbc17b80d902fa2324084889d21ba24c40b4c2891c0d019e0ac81690122019c02a82ad09b610744be42ad80aa3b5c0d08ead064e0a7429c8009030e24c40378b85083e11fc3cf4187851237520acc06100aa05640418091064e061c6c083f71d95061e02a82f71f660fdc6cf415982d202444fc83af0a0a120c0ac416981220184193805502d2061c17b8fb31b3e0fdc1d58b04830f05a4048806100aa360476583f70756020a0b4c055012213644be841d00aa024426c80d912fa018419385390012113c76b80550012001c30d8617130e260c33e806f0a4209e449840d992fa02440308067022a107406c88c8812314dc00383db00c2019c02a809106a62abc1d784c109fa13fc04180c502170c9c00480eb07ae029c1488944814f11942368fba812314dc02a851d086218fc324406180ce015414e80070a6e06844a9810b07b6018448c80a702d22abc1f083df01220e6a0b4c10b000e14dc1ed806109fa1682048c211075e06841f0843307be02440c340a7800e06841a9849f07220f84219822d105a23fc048c06301a1018629b800702160f6c02a829d12a6019c0d181a1101a281c47f80610b32029c218835280c300240038055053a27dc90c81a109fa0d8404884a3105a0dfc2fd806101a1029e02a829d12aa0024003853702160f6c4fb9219064e029c49f80eb01920b52085c055053a254c0048007055a486408584d909020eb427e895512ca05a4053893f01d603242f38b9c82d3042c02a84d909fa1afa085c067063e042c2818169093e065c29b84310b3905a6281805509cd042e033831f093e015414e895712a6002400382ad243213d44b286bf069e40ac053893f028a2014380810b01fd051602a829d12ae199c84c86110bc625840a2895c821703040d1880d069e015414e8169021611f218fc055053a002429c844f08690ab602a829d02fa255c033841d01b314e400482ad01b2113a033c53700ce04b40af85a082fb015427f84d882bf00240d1853702c2057a096c055001214a4072867d01c503162d080a7834614dc406902b079a1662033c0a700aa0a74004800702fa10dc156812d243e254c90c848f12ae136424084fd12aa25940628493063e24640338d70863f112c18f893e891f00240038055053a0ab490c8953091e24640338d9f1b0212e46c9448f894e015414e82ad03462034225893f091e0c9c0d18308891f279423ed0db112d0e7602a8e671c5e12e4739412d82fa0ab4053832700aa0e741eb812d089604ec1578943118204547658d811dae0fdc30d8083129e27e4273444b834611f2096c3d7001214e4253844f055a0c9c02a853702760abc22582f71b0204b433e85a088970f5c193813b055e0ab402a81a31b3e0b0c09643d7864e015471782f71ce50e760be82ad014e0e746b883d7090225f446780611082112c0338922889714dc247844b0121123e81581a3101a0c9c02a829d034209a41e6824b24522d0a240c05515110f5e6b8817d086e029c02a85390012068c29b844f075e136404184fd0d7e20348158599079a0f5c1fb8e6687af0024003897b0a42261c4358493063d0e760be82ad014e0c9c02a81a30a6e0e7426c851d09fa13e46df83d7079d11f60b18b14873b05f415680550a7200240d18537089e21c446780c3128e058c33e839c855b14e400489591636113a0bec0a702b214a4156817c82b3015426d829d02b210d2220c055053a136c21ac957083b01541ec87631dad0f6652f80550f25056602a84db064e0f6417b8fb31f7a39cc6cf84b502b2233a1ecc13b00aa136c19381a31d9a3b5c7178ecb1b0212cc157897d119e251c03381630fb90f5e0b1839d962a168205bc5311ce1029e02a80070a6e0e741ed84d70a3a029c05b802304e20f9405443cf950a0abc42b8a00816f029c02a80070a6e0e741ed84d709fa068c0d086630b41029e02a80070a6e0e741ed84d70a3a009c05b83e5014d02de0138055000e14dc1ce8a1300120f6c26b84ff01ca0ebc0d080f5079e15542a9811307c60f9411680b701a2107464040b7834208b41d781a3015a02dc40683cd10a604ec32683d2879f01540038537073a0f6c26b83e30a6e001c30383da873b14dc00383db09820e7455e43b581ea31da1cec4530756015429b800707b613041ce83b501060c9c0d181a102a20f3c8fd827905860f4e3b58942879f14dc00383db098229821dac3ab0a6e)))) (q (q (ReplayFast.packedGroup 6 0x253c4a383410c36045423a8701100a0cd206cc055013a04ec02f83270012001c29b817b01d611fc27c8a1300c20ac406c409d812203cc04a813b03b20c9c0408235155a1c4482b8a5b001e0154312813b01e6025404881d9013a020402f8249001e01541d588e30106268c57d81e50551032601080f500eb003c193805500e90276079808100be0924120813b001e0c9c00481a30342081c16f82eb013a489c07380c8813b0aa40d1808100be090407981a1040e0bac04e86a081e7020402f824900aa03cc0cb867116b903ce079808100be092409d800f064e015400483ab010625ac24d83d3055e082c1eb40f381e6044c2aa40f381e604245b681968213020402f82490012068c2aa849d094a0afc91340f38102017c12481a316da065c15f80810276003c1938555093a129450680c9879e0f5a04ac00f064e015476782f71f89020629b80810b3a0254079805f00aa106420884d70211025600780f302b20fcc064805f00b6015419f8255082e1064208808309ae024411c841d0e561c9c5a290710d361c043dc845f02da233c03b884108521dc42e98095097e084c37b4091801e0c9c02a81a1012103ce02f80550a720024033816b0249032602a80f30192058402a80f30192019c02f85390012049638c849b1781032604080c901e7020432440c980be015420c841109ae10744ca409197de3ab2040c00700be020404280550a6e0cb2040c0c9001e03cc1eb805f010202440cb8411082e0bfc00780550106017c03b83f30a72002438c81590946002407384ed004203d4007832700aa2c6465d8cc30ffa3302079c05f0122003c02a812507e603cc20b8082824b030402f8007068a0212079c13b064e0abc0608091001e015429c8009000e03cc22d846502b2113c26c812505ea1482092c41100bd03ce09d8327055e2c4c0ab80c980be020404882a9032e003c00481a3094603941eb82c302d1024602f80070122106404240918a6e300a040c007085a020203acb19196d003e02f832700aa0a7429c80090a6e0684007836912ca01d448c8c03104e16841a68197082201dc2468443105a255c0c78253019224fc1b681e712aa1c64163811305ba3ac44ae8a0f012224aa064c055053a003c1b489650a6e01d42d0805f0822110c4ab84e9123201dc4168253031e300c4138197091a0d342cd8675064e068c0d0813b05620a940de909911c2200440383ed04e61a745a7895d0bf217dc29e8287040e0b944954075801e017c1938055053a14e400481a306be01d406082c3030224fc28284ff055e25545a6844f136901d602a829d001e017c03d895300ea20b4211805b0012001c06485a703ce13b490f811311c2257412e82fa8193015414e800f00be01ec4a9836912ca016c49f80c901e6065c4a88a6112aa19a48d583fc81e70154007836900be01ec29b84310b31032602a829d001e0da44b2805f000e141427f817b12aa432c2f38472801f0c9c02a829d0a7200240d180072432003c4b280f30b2e139c1b0850309fa0eb44aa808f141a113c865893f136a0324158847281e7015414e800f12ca0024003921900be0c9c48c808500fa1e2c20884190b16089422186150ce2256c2468957127e0dec1be825509d60a4402a829d127e24641a5805f00b60c9c0048007034205b437e86ff0dc21ca411d82a5037a23840a990d108d2487a007c009000e015414e805f034619840968145127e0b0c00780850f1610640cb80f312aa03942528a0e81e7017c20c82a8801f00240038055053a486402f805b034604b40a2893f058603040a486fd0dc21c041a78675031206841ac8a0d04820afc4b580db0706044c16e88e1243e2574495849901e60c6c092800f11fe225c416805104510516004800700aa0a7490c834f09ee198402f805b064e14dc15985e70bc605244aa895d0e021274089880504ea065c27c8144825b00240038055053a48641a784f700be016c19381a321322014380814901820b0c148893e812319e414582851ba1023e00481a321ea0b0a030c08f1f61017e096809100c21034048806100be05ae02a816185de0e8a0acc32700aa3b3417b8fbc80bf015426b81610012017c0bf8159064e0a740d182c302d20f5c4ab893f12aa0c244da8acf056212dc7554169950a215c4374161881202420acc05f00c200240b5812d8eb20182046c08d0385024602f8091025a14748cd816100c2017c096842f012204ec28e919b064e112c0ac816908b60f3a0b0d02b0012068c0b08a9082d30184048812d080610bc11a805f07e60c9c02a829d08960564157893f1612020a096c06105fe04ec02a80610122017c193829d001204b428480e508960f3c1eb862108e504b603083ad0835024602f80610012024409d812d02d205ae1b380e482d3140423d841a825b02440308443064e04b415781690a02106c0cb847702d603620b4c05500c204b419382af088614e400481a30e3210741618946825b01842218055053a0f5c1ce895681b310744a3409180c2017c19380550a3a148c21780d9012204b451e861502b2122c1e7813a82b3008c02a829d0012001c1eb8ca70243487c4a880111059042e07a80a28123018429b809081b3018421685370a52166a051c12119cd017e030853700be1424294919b02b20ab4048c42d0b35017e030805f07fe) (ReplayFast.packedGroup 6 0xf4c65540a38022003c003817700fd027600780550012001c32d8337065604bc09b805989fe056a008c75900b2044c04e8011001e09dc0048318813b1d6402c84a50856065c079809d065200440078009000e05cc27d8130813b00440078055001205cc07980eb06a20c1202cc0a300b2004404e87df004e036c00780f102de289c1f281c681e30044007875904ed027606d809d00b2004400787ef09360bc206dc759013a016424680110182003c00480a3004609dc07382a30b1613b40f380f505ba03662aa8ce70342337c66380d903b204ea06cc8e911e2216446e88f9044e0a2c2f080f08147128c02c409d80b2128c04e80590022015400480a301b2127c2f540d98146016428d801100aa002430a923281470164008800f0146128c3ac82f0814701640088537014603dc06c40a38022016405180c90a9e14dc3fd80d98e3e166a064c523071603e48b140a38a9e016400880550012068c29b81a1041203dc01187fb14760b7c07183690b350166008800f00b205cc4f5409d8a9e008c350810a80b3003c004800700b2015c09781350271016604e80f3032e10b4217854f00b2009408180a280b3004402c89ef0ff50276431809c81870df41c28304813b0044004858301d5025602a8325060901e60d18339136901d64c4894500aa068c03a89550c363fe47c482af1d5501d6007811f00a705a473840118022014c17580ff09460042033c2af1ce1014e00884a301fa00442518025085e065c079805701fd004603380110a0e0d5c02f401180ce06840d18075012a00441388205001e0024003807909f61424098832900a62c340aa405380f2142427d8007001e0024098801100ea014c0e3409b8a6211ca03cc06700f21d64008842f032e027448d809a813b019c03c87590346025403a81a1002209c41028445013705a425080b680cf068c04a807503420044138820500ce026c16180c9018603cc13881a3030a071c125809c8193026c008842f01e6068c04a8075034209c410382050eb20eb400782c30192050c2a7836502ea106c1f2920c8193004421780f302b5026e0088067001e015400480070b0e0c0c09c405f80aa19c2008c09500ea008c867837d00aa0e1418281a302c609cc12686a10a7a017c03387590136045c008409b80460024003809b0102048413c813b1f1e3e5c5bc8e628137063448b894110c224fc4158949084e0b4c19f8311212500460118927125e217c41480110101025603a875902260b7c02a837b00ae03cc3388531012a080c261409581361d6402b80f300ea02541c58067075a068c0d082090b6e059c061c0f3001e01540048007088a030a04dc11300ae03cc03a837b0a9e0be451d80da812b044c04a406780ea036408a8067012b10b4217809a80cf14e43ac8075022a0b7c17280c90012113c00784cd00ce0eb40d0841b032e114c04a80810f59025602b8383001e00240038094822b036400487590a72113c00784cd00ce01d41d681a300b21fec011854f085e106c222858b058605a405b40c98192036621580d8819301d400686a10eb201642a782df0b16194a03ac2f500e9030e09c841109a501d6061805b004e1d640078105019210bc03b8169022a26fc42c88df1166125c03a875911d2238c1d681a3024a179447880d90cfd049675283b31d1d04563ac80c3019201dc0b4842f004e0eb40d1855502822da406c84ab021323a4437801512d10366033815a8193030c013875901ea03242aa8553028210b400781a102ee0492064c0f5004e020406488de8187009c06c80f50212112c2c785530102030c6734109804e036407a8759021210b417a81150aaa04b40a0c169194d04b60d08509024b065c2fe808102a21eb208ac2f5021210b401380d901ea1d64673811502d2020428488df02b60dca08ac0f5004e329a084c02701b2154c05181090226146c3054109804e036407a855319ce015429b859b0c2a020406140d980aa14dc217871f01561fbc1be8385060a0364079c00f0012001c27d85090271036e02a853701b319c42cd40a381ea009c2aa80a281930684673813b03b2331a04ec00f0012001c09783650139030e4a088df0a862522048c555012202060d1864d0102335a04ec14d032902562228b0d132502464a0894b0296237a040c1a30c9a2d2c652407b95b62e1c599407980ae0d449104075868e030c0b2892480bf068c0d086a104ca0504089820480af01541bd83830609003e02a81a3064e017c007813b010208d402b83f300f202441eb82af00f6116c58480830702127c161802310562504430801100e901ee09d8327001e02441eb82af00be020402b807900f60fcc11a80550a7200241d68083161211940ac87190142128c064836f02d1024602f808100ae01e41f98091046a04ec0078055099e020c04a845b09ba07440eb802500e9025602f808100ae01ec50640578102003c02a81a30756020c06c835900ae03cc04e80db12d60afc013811300ea15541d98094813b020402f809d00ae05ec50640f380be036404e805702f60a8c00780550756020c040823502760e9422d8a0c80af020406c8359001e01541d58083012204ec910836f02260b84013855500ea02540eb805681b304ec00780550756020c04e84e3010208d402f805b064e03641eb82af07a6116c28184f91376)) (q (ReplayFast.packedGroup 6 0x1c28e801100aa14dc3214007801e002402c80510096014c00380eb01ee0962003c01f00b2015c1108aaf0a362cdc003405780a2014c02c83150a62015c030819680af128c02c4007801e0154004800701f213f43c14053802214dc029801f0189014e02c82e10096003c00481a3000e0d7415e80f701ae065c27e813902620194186404b80a2016400780090946065c88e817300950146004800f00b2127c0cb8505000e13e409c80110a6e140c02a83d10b41007e02c8011001e01540048007003e127c0cb850509f215fc1e88138803f0164008800f003e12940cb81770afe283418a401f8022003c0038051003e05d4042401f80a20d641b0801e80a3015c02c8051003e0b840f3808e803f14c400f4051801e0154004800706d219c427e8138803f014c0078af100c6016400f8b85131a14e42ef8094803f003c578805700220ebc02c8009000e0684251819701e201d40bb80a308e601448048139003e13144888079034e4312031c011075e260c4c78975129a269c1d085e501fd015e031805722da0162031c0111406003a02cc06f00b2018c1f6807f00f6056a03fc05900de018c00883ed0a6e098c2ce406580aa030a031c06f02b6009c008805900de044c28d85830c161c6c2a9807f00ca1fbc07a8081128620ac48b806318f901fe02c806f0226160c38d80f1004e00441d5800f00aa068c0bb857f07a20244262816901b611cc084867f16d101ee008800f00aa001c29b817700fe15fc1e884fd0f19016603d802700de016403d84a10226002400780070272065c305817702f204dc1008023032a0534054407b80de044c03d83ed219e0994008864880f70024007800700b204e4008806f0226015403d819702e605e40bb850b0a0a48841d7809b0fde03d4040894f128e24fc1e9861b1a01026e008877880f71284037405980de01640378091022600440078009000e14dc09782770136488404e84fd0b4216641f68269004e065403d814d0231026e0078011013609242bf409d82b601ba04dc37d001e01bc0488277002214dc04d835d06c205a42ce83ed22c6009c05683b481370df4007806f012209dc0088537013a0d6403d8598812313e410a407b80de0fb40b49163004e03d406d406f834601bc161800f012205bc008805500f501be0488011001e0154037816f00f70da40af86be80df01ec048806f00a601541b483070a72177c00883af0a62096c04d80d9018e26344c78095a17224ca03dc09100de13fc0d083ba80df024400780550012001c0d0809f02a201ec0cb84530936086c1b485311ce201bc371813680df14c4037864500f20b948fe894b1282009c5b488df0a8a344203dc00f02f2142c04a807a813f024402985390012177c04f851b0a0a113c22c409f8122014c29c80550012065c1b4849b013e113c29880ab00dd027e24685390bbe004402a800906d2126c1d7844f0a62096c055809f131a263c4c8889f126626242e191c080a306841998051243902ae00883af0a72177c12d848901b1024600780550012001c048813102720f44194830506ae027600886be81230c1c0078277013a0bd4048800f00aa002400382d709fa04bc338837902a90276007827703460b0c007827700220ebc0048007034205a404e812f00ae0b5c2988e8f1ba63a047258289240647ea04ec53902d2014c007827700220ebc02a81a1029a024427e867106f60a5c2ef8e650022068c0d083d323f62dd40888b5b0a1d026e00883af034208aa048c169001e09dc05b407b83460b0c004800f000e04e428280f280eb003c004800723e1017e8838fa680a70244029805f0a1613f404d406f80ea2642029c0c900a6003c00480fd00de05cc55780e680df032404e805301fa14c473880c9013a014c07e853100220ebc02a806f012202ac0d181a100c2040406c80ff23f601ec7b98f1105163e1a03dc1a100f60abc7fb828f1e59040600883af0012065c22984a301ce036407f91fb1f2e00441d781a30342143c13c82891d7e255207fc1a31d1e3de41578fdc81b300441d781a1124e0f4c70c8fdd05123cda064c0530122027400781a30546245416f82e105ba03f416180c102e605bc0cb848d004e032407a80d881fb141415440538122027407e81970552002404780eb0a62128c02940fd8122026c04e84f9011e03ce2988060815701544e6409b801e01540048007026204e419b83048123027407980910156065c04d80f9801e002400384fd06ae04e204dc37d06f60de400780090346001c04d8351027213e413b82c28137015432e8011001e0024003809b09f204e408086f480c303c4030409b8e3603c40b4809a8157024402a83790cb619741be837b0022003c00480070a36114c05583e709a604e408083570d7d02ae0798091001e126c13b837906fa0dec04e80110012001c0aa812f02020d441ab808502d214c405480ad1af902461ad809d06c602ac298809100aa0de432e800f02ea03cc1be802301520f9c03040ab801e05e41544091801e0d6c04e817102ea03cc1be837b015606840d1820501ea0242079c00f01e605e455740f380aa0de432e837b0022003c00480070946065c8b680f3027213e427e80eb06b21bd2079c37b00aa0de432e837d002204041ab86f4813b175c04e40f18022003c003853723c1036e00883ab0102) (q (ReplayFast.packedGroup 6 0xab631d8fa2853f0f9414f81271a6e00bc156429f853e0f941698127058e049c156c2ad1e410b4e09382cf8ef63c52163c02f0066344a15fc9c10f0a1d742318756853f102c14f42ad8a5a050214fc1271e290a460e8870d14b637f2143c0991721023615a846d0119095631d8286824f0f94093418382ae03a2093c127030609546a484cb0325095612a8127030601046a1856b1aa20dd41588735205e0a2468d4183830600bc14880091f1e3eec14ec289052f0ac40be4291801237f20c1c12704aa00bc08f86cd0ad60104296837503063e5a133c3e31f91060e3a58e0482db1e148d841418f0e46c2093c12704ee363c0638d9d0e660ac4581412784aa049c13b816d1a8631b46a881d7028209e20b6c255024e15ac0b6870d0e2e1ccc03185b907c6099c7c9818319bd099e13381d7030646247e4426799da1e44675412784ee0f8c09382671a9200262de800884cf0f8c14885bd0b723e3c7db82671f7100261ee83e309960a5c0028008824f049c2c98d50824f05b429681210e1a1e1c35991b11f92084c854812700990a5e2658455181e0aa4281910c852315ac03142879f1e3eec3c88fb884ab1dec12a42798e2e462213bc02f00663452139c56b0c5a3e8a12ac3e507c6214c139856b0c5a3e8c12a8f8a8347068c21e427582be3642139c02f1a8909a65278f9c84cf0a2c0c44265862626aa12dc0b101b50966058829e828f12cc0a340ad88c6191a025c0ad00963b2c75680c304b502de8c989c0815b012c76580b7149e3b547568259015a3b1a12ccead072a10dc4ea8ec71baa3b4c81490e50aa102b6056825884570a2c02b40f58b6a412a05bcecd1d96012c75680b708aa02b411540b7816e03d2131c28b04bb05043fa40f1956204441f9878501e20eba12dcec704b309346ea425585160552129c1190e1e045c82787f6849b0a2403042498aba090601a82a084770a2c119c3b70fe908ae08c870f022e413c76987f71d8d08a61f9801e844b30a4085422183f2270210dc2b302f908561448154840f00ac15042038f32042a100c70f0231079e81e810a83cb031c53541e18d5e306a0e3c3c114d1069e01a8750834741b408f41a1851240ba0cfc21302a9004e00985da8337004c30f401d80260072003c00721ed063e00984e0831b004c3ed418980260ef20c2c01314410606009857280d7004c035417f80260c5a0bec0130dcd05e600986ea82ef004c5054001802600020b6c01315bd05ae009916682d3004c0cf4167802646fa0b2c0072255058e009869082c3004c389415f802629420adc013033505660098b6482ab004c82441538026192a0a6c0130c6d052e00382328293004c52c4145800e121a0a1c00721dd050600985c48277004c8944135800e2e22097c00703c104b60098686824b004c342412180261a2a08fc01320b5046600987aa822f004c81c411580261e82089c01315d1044600985328217004c3d140038026000a084c01313a503ce0038bca81d7004c3e440db800e411a005c0070015027e0098af68103004c831404b9d72004c765809f01023c1c75a855f1dc6012c0758efa80973c1c7718ecb0abe012c77a80c589661e9a025c0130a7a3c1c765855f08aa3c0c14580c51bc2012c3d58b65059e1b4405e84990711031600981d70e09020604f8ead018a020476540d988c6382206bd06d01e50206527871d1dca3bc415884630102378a062cead013e031406b8ecb01b2004c3d187ab206a1c3c39a80db0562070c0ec8ddb21163be206dcedd1dc228946eb40d7813e035c75640c581ae3b2c06d855f0189036e0098ee51e0a0ac46f1870716ca074485a80da81af004c76584551dee3b6c2af80d68207118c4d9877f238903f623187b48157001c623409f9daa3ab4055863b013d02ae0558ed481f3004c1c740ab9d5a3b2c07e80f9149e18ec08180ab0aba003c82787910fce3b62055ceed1dbe118c05541039dde3bfc231855d0c9d03e621b8395149e03e41f781090562040c238828b03a23824820808508c638ca081ceef020634d2084c3ef149e3b6469981038062164a07fd0b5228e468a07cc0f9020632fa07cc1d701f211c41f780fe81f303e47704103997211c4080c1d1216903e665b80f91d8d03fe0098ee1197e34d40eb8031137a462207ec65f1d9903e6145846a81eb001c85640f3875a03c622d91c481d707643d5870f14b6378206dc55f0aba3c0206cc55f1dfa3b940ec84251bc5035e1588a231bb103260188bb6818f004c34940c580261eac39a8ec705623b4c763908b1ba9030e2af8ed6816f16f476640ad8aba3b42055c28b13fd027e04f8ed281470764032409f9d8e1244767409d83ae019204dc28d174502560438b29037102461d985fe811f11941578e08810b009c07b845880a7119402940818512382203fcb2522c101ee23183b3164a43a203cc28f17d21544529870b0bca1ea203ac467056a3cd4846918480df004c15886e70d260a0438b8a37036d01462f7805080cb004c2304063800e14ea030c0130d89016600981d709e5005614582b308da18e453887b30e5e00543a9405780261a0202ac6190bd9014e077826680a340d483b81c28097004c2e4403d81de0fea00fd1a30f6e17bc4f34011800e00f2007c0130aba40e2004c5bd07e21154228856b072e4432003c0070862) (ReplayFast.packedGroup 6 0x6ec06082af01de447416189f280eb014403a8a2b0a262c0203ac1dd00a2074c03a8f2c83a7014479341c181de005a05bc3091f1d021623180b680f3293c7094051810a01e40e08051024e074c12a804b016602bc12a8a8f1cd20abc38381d103ae33948768d49006208da12ac037046f031c399865f04a9074e152808500f20704028805b024e144c02580af046e0b3455085130c1e28e45d482ef03a508de289860f046e0b3483a4239978a08e210cc28704310a960e08a4f024e0b5402580b31f3a0704527812705aa012c05780b3010a01e40288e651bf20a9414482ab03a205a401890ed1a890b5632f831700f1021616a80790382049c04283150182197c5724319806e2df218acc5d0095021654a8af305da041431d812520ae2bfc1478be901f2074432f8cf5010a02d2184c0b11cc50be67ea80b11ce90b5603c829d05aa119460491db0c9e1e1c1e2800285ab0a7403c81c115060bb429682d485db00dc541429d949e3e2a03cc1271f620bb418c81c100a2049c17c8fa9016201e414e42fb94de015a176c12705da3ec217cc04b01663ea203cc2b11bf6399c144870702d20744017807885db049c18c82ed15460bfa14ec29d1f190bbe1948e70859b05ac50e42ab9f3a399467081d7054b0abc0e187170f0a456c7d2429d9bf6338c144846b1f6109f60188d22838307040288265807e002a0e9c289022a045c02b9057209e0aac1528a5b035e09f40e98264850b129c55d41c18cbe0704093804b1f5200dc17c41c1824e012c28981c1024e012c0288127050a049c17d4285805e036c6a341e183c2286a0e0c051024e012c18c84b5006e2f547c580fd1f2d01e68768d4680a3049c166804b00f2070402880af1b1e35946b88a351b2d01460e08127059a012c03c80af016601446d18d6d1b6a35dc1448d6702d101460e08d8f149e01446c841c1824e0b34025807903820a14057829d006a3eac6fd8a351ccd0a761668127009601e40e0829d050b02bc7c683b70e2e0bba0e0c127059a012c03c81c101660a1401a8fa8850b02cc17c41c1824e0b3402580790382293c1424303805a351a14ec32d05390bbe7c881d90605070609382cd03820bbc1764285815e3e2c7c68e6303ab1194323407983aa0c2414281d500f2014432f8d94844b16f418a4051824e0b346c98d9d0c1e08dc19484630562042c028822486530f1c1e2907884f3031c13c428583aa293c6c842378562031c14b87170e660a148c481c520ba074c19f82fd04721ca439f41d583aa049c166804b00f20ca40e0866d076e191c399845b230209520e0c2371f6200d41db852d0e2e10847e4863b038108de231816d0562183c38b87330faa46240e2917520ba17b40e98237050a19d417e8ab3065507560ea8079065b0b3401a83b70e2e1ccc19680351f8607640c6828b0c763f32196c60f05620a5c8c4905d038a0a140e981d9046e0bf45598c0106571cec907432983aa01e4177c035059a0edc38b873305de0c9e5278fa485df183c158829723121e4482e81c5050a074c11b82fd15661cec31d8c0d241d075603c8127059a012c0ea802d024e04d46a341d585de075210bc313042e1c8c17e41d5818e1ccc3078155031a40bc13e81d503a60aac18982fd17e22fd487f40799b1e01e4194431f864e3e3203cc31f00f23e447c78f9708aa3e5450f8df680f30c7c7c881d91f2e0e547ca80791bed0c7e6c7831f06530c64193c0350c523e4a18fc319024e197c18f8f8f1b1e18ec7cb85dd0ebe1a640e0431f9f160e542d583a886371e5c08a41e783ce177218cc1271f190b563c38a8a859b197c09382d506320b342898d9486330b346c942ff935a45d2166c2cd05fe0fdc019800305eb1dcc17a42cd859a3ea216ac12705aa0c5e52785131f390b5616a8a4f1b590b5601980c70006049439987870d96293c7fd8fd305aa384218ac0ab0e110c2e1f4825988a20962184cd8f1b2e35942b28d9c860b1d7487443039f2e4614731429d825a40d414e81d92312063c711429d9c3a0a7480d42fb9bf60a747d842ed949e3e6a0e0c39f216a468c0e882ed0c120bec0e042ff9c6a0be217dca271e990be608f904f04a90bd625a83ca85c30a8c4ee42cd8c1e0b347c68fb114921f5439987170066118c07e84af05c10bc62ac806285df0a2c31d8fae85cb16e475942e18562462482e91750bda074c1a142df851e2e3a16ac289080d049e0d48126853f1f4c00f4127824e0a7c78c42cf98c60492093c3e505aa049c52e84d1059e0a7c200840f05be35241f18fb7025e084c73482af18aa0dac7dc42df853e0b7c09342d587ca0a7c09384d114ba0b3c6ca8d49005a0b547ce8bb70e66095216fc4d114ba0b3c7c742d38b7a132c058844f08f211fc55e42cf81660c2a093c127053e06a4766429f87ca0b3c127829e859f0b4c69b82d3059e0a7c6c5802d14ba0fcc8c58a68859f0b4c167429f853e3ab4169c2d3049e0a7c1f18dd51d8e139462882b11da90b4e16982df05c229741f983931aa10b8614f8d3105bf0b4c16f8a5d07e60b8401683931b390b8652e83f3053e29a42318465008641d400542df85a60a7c6c0802d00061e1c8d88ed485af010c16e42d3853e0b5c16983e314ba010c36f885305ba39941578c5505590b76057800a85af1dec7c542d58dbe2972169c77b1d91))))) (q (q (q (ReplayFast.packedGroup 6 0x214c10a8df8844f00b4100421f8b56429c2b181f703e6065410f857c840302241674139851a2ef206dc29d07a6036c5278d91040236441f280091f3a3e9481d8fa30516200c3c3813922b6448a06dc3d301b6293c6c882019bf210547cd41398066098a06dc77b1b2200446a2802d23a2098c7d1409f805a3522009c0130cbe0472009c013149e3e2c09c83bf023a036c059804b002600dc04f40db8026293c06d8f8a82df15842cd83990b39036e009813901b60b6404fc3bf049a2df2009d03f03a21ae4151801302720efc08e816f0096027c190822720aa0bea04fc527044e189404f401382720efc35c82a302de012c5f7827f0e6a004c791416f8286047209cc1290d7240fc15181d107da3c5a094c129238d04c60978e62823b2f5409c8f8f0262047481d903f03a21ae4151813904023c6209cc131023a04e47c5903f03a240ec7898f951f2e118c2a88df6827304c481f81d10d720a8c0b7811d20761ae41518385207e074435c82a3207604e21c2cf1f1e42118c8148de686ef1f9c7cb4349873637ea172c5630b7219445dd836a84131194327413182623e3c0988f19207e074435c82a3023a18ec100cb2d1f7104c68e3813104023e2c17286b90546091c132804b1f1a3e547cb84b508c6082421c86610efe16443e78b311f210b961ca811c85b300c46a142018262471c7c68f931e2615747c9903f03a2036c1008d42826304c481f81d10d720a8c0b7d1e31e2904c68e3816f02620e14132811d00961ae481f82d9048e1ae4151903f03a200dc25a834908c6082421c86610f021bd43b683f307950b662b185b905ca194416c8b950b0a16ac1bb438582de471c7d88dfb051209c656491b0826305bc8e38131023904e653787b2826304c402582710271082623182090bd90d265968fcc84e300dc25a84d50aba03f47e441398262012c81f81d10d720a8c06d863b09623adc3d9870d051622148548d4e826304e41a4903f03a21ae41518227048e290401f807d04e204c425390a3010a38121a4c139207e1ae40e882a3044e091c520803f0d7240fc03e82710262129c2bf83f320f2388a0b7d1c702de0d2408e8f1b1e2e1ae41518f2108c6099402584b50fe22cf43bf82f30f9e0b945988f1e8273091c09c4349848e0f541f981e387263c820b7d1c71e2e3c742ae87e71e4101062638040827305bc847407f9f2e01fc7ca411d823a3e3c08e8139069238c41c241399e3204765ea83f10d7240fc15181d1023a478c7c5411d87e20d2408e813903c6093428c87a683c7047409c86b90546078c25b82f7237209fa0f1c6b91f660ffc7e84139a07e074435c82a3009604e41d18f9882731ae4151903f03a20fb42af84b307c2119409c91c502ae1e040f1876d07e60f221f0c0af207e074435c82a307c10fc678a811d06921ae41518f2307e23c4c8c586c887e31ae4151804b015e3c5c71d84b30272055c2868b4481b30a2415980d886930474094c2470d72064c20885690ede04a4601834880ff0ecc0ef807e849b0b547c6411d97aa09347ce824d1f4e471c7cd84b31bf23c547c582650096020c1a387330dda047406d8d44849b09948e3824d1c62012c26a8fa8849b09948e383f100961ae4151840107fa38147e8855f049a3e5a200cfb11f66118c3648f8c87ff118c3f887870e6a0a8c1ff855f0b490ffe70381a11f310ff625a803701f90fc61328ead1e423c8c35c846305461b2478943ed9bf6089c7c643e19cc6089c6e243df87662e4a1ecc4650c450f5e70082131a350c362918458827311943f5413182720c3409843d3949e3c521e8c3ad1a6d0f3e17b817714d50f360588164878b00b42e842c78542064616381911a5d07760ee8f0c875f00b41d743bd805a2eda1ddc4b501f90ed623183a8875f022454e812c8143118c5344041808202846d343ad85ee2e2a1d5c55b1e390ea61d981b0874b29bc31d8e068747089c703439d82ae01a21cdc0311a350e5e2af8cee872300c4636438f9bfa0e26144825c840308048544385849a37f21c0c8030f990dfe146819a800300048b5817c86e715747c9436f8e6a45ca1b6c55d1f6d0d9e2ae8f6286cb3ec40188d5086c700c469d411382261ba408e436184263c221afc0310c510bbe1778faa86570cac78b435d8c4e3eba1adc13b02310d6601782a086af156c0b04353805a34c21a8c02d1a750d3e5978e1e869b031c386873315461fca1a3c28901a90d16827811686870a2401982f703c90d0653a8fae867f0ac419cc06522d6015a19bc1b7246a06e2168c29722d646220a4c14903a206dc140816884a306dc87881b88473094419f831105a208e219ac52705410cce2af8fd0865b15742af8f548657157c79143178aba157c81343158aba157c7fa4309806200d468a4023a342008a177c55f1f890b562af8f988557157c7b442a58b7602aa143c037218d01460d2805084ab09346b2420996461fc203ac05100ea074e0938f1680eb08dc03a8a4f03ba014412a81d3006e35d20e9c12d13660144790407580a2077403a81d3041101d60ee807500a2082401880c1043234da104c05104123c8212ac0511e2908de0288f1283a700d46c5407580ea01446f3407580ea074a104c46704bd074e0288cc680eb01d429e81bb0412014409381d303ba144c6b7804a83bb014478c41d383ba) (ReplayFast.packedGroup 6 0x3f2026c0db009a0f8c1818fa9000605041c48e22809b013406d8015014a3ea404f82d701422edc14840a5814a0c0c1a640fd9f5e18ec19a40a580860b5c2b480a103a202940168d1b1a460a242328803146102961c48bb707ae474a050c0270a3e45b2026c0db009a01fc5db87330e1a000c3f982891bfa05041f18e2280ff00cc1f1804a809b036c00e8bb70e1a1ccc1c487f307ae06ac0e881cd0546375413f82f70749007613b8352802b00546c780db002a0074026807f06423e3c31d82d507ee00d405083f7028d02860508ff880ff007422a80db009a007400a80fd0c76337c7c7831507ee00d403f852b1fe901fe0ea83f7042a398c05781351a85013600e8455002a40cc00a804d1f1a3e3c2b480fd0086036c00a82bf1f2d0136026801500c33e642ad8f92809b007400a91d11f19007600e804d002a036c16a8220803b013400e80fd01b61a248c0404d802a03f4026801c80bb3e547c98a811a8501363cd8f8c803b036c00a801d009a01747f6855f0441017602680db003a005407e805d0b7e02aa02ec3f719be075473180af026a3e4c10a8d42809b00547c7804d01b6007400a8cdf00fe158c06d83f7006a046c7cb8f911cc617741f785ab117207dc3aa8d4303e60654358865515564162026c0151f1e005406d801d008b3e4c7cb855d03cd007600a9033002a3e4c026801d002a3e3400a80db008a3e547c8805d07ca0224109822d03e605446fb80a5051e2712022cf990ab60114150405d87ca350a026c01519bd007600a80fd01b6337c7c78f931f1a29741f983e51f2e350c8c8802d0112084c3aa86b10099005600e801500ba16ec178825480bb036c07e8015003a017431d87250542365418482cd0391017600e8d65002a007402e80631b25017614485b900c2364c1f186c0803b005422a80db002a00741df83b70c760d0c01a812d207a177419982a0803b036c02e81551f5200743f38fb0803b036c02e8155002a3ea46718fb30a4e007401683ef0b5100762e08bb7025a00743ea903d1f563ec423182292321055607e80db02aa056c01681df042f0f946a4404582221d74356804483bf010c2b482bf005a0f946a8415b81b603f415081558086055401683e502b506367e8855b1f91056e6a9855b07c635320aac38f000615641ba8fd10ab6099a02ec63b002901160ef83b30036017458b401d825a40f45db87af0e1a007200ac045002a056c0a2cd9b1b26094c2af82251b3d011606d804501fa00540a2828b006a04141cf8221076e05540c6817d0abe1ccc16482570596191c5d7845b06260cf48c083a2828b036c022801502b6197c1db835d1381011600a815b01b6011417e802d1a8e051407e404582b63eba00ac0151b2a03f400a815b1b36364c0228263006234540e4c0f31ae1011600a80db02b60b346c9401584ba01140e4828b01fa041400a8035076e05540c6817d04821ccc12b855f0aba2ebc19e8216802b03f412e80f30392056c06d8ce31cce00547d8425d8392036c0ad80fd04ba0a2c082839f070a00d41db8155031a05f4399825705962ebc19e8313059209042af83a3983226aa1c2cd47005a0bf65db8a7484bb183c1458105073e09746a38fa91f620b3e016859284bb00d41db8155031a05f439987cb04ae0b2c5d78313067a0b2417e873b0b8e1d1a0e4c0db02b63ee47d780ad1f99056e07e879b03920f8c6cc80db01fa0e140ad83e30392366c14586c11b3e19041f280d10aed07261f181c905160b3c12e83e51a990976016825c859f072407e838507ca036c145819f02b6354c1678d1a83930f8c7e381c907ca353a0e4c02d042629bc0aa415b808615ac1f183e502b6366c6ca80d1051606bc38783751b39056e1f183e502b63edc6a48fb90c3a416414586b482b70f8c1f28a5d07e60e8c145815b1a9a00b41d7817d031a08d415181c882b7010c1f183e507460a2c2b5815b1aa2200c1ba43a39a9e056c7e3438587c60f946758c7d19d231b4145819f805a067a07ec0fd070a3b1a1ccc02d1a650e1607e8d8f01fa0e1406d83991f1e0e067c68a3f0ee60e0432f8f98873300cc51f87870b262a2c7f1438581fa0e147c780db1492197c7cc83e302f23e4a1c2c0db147e06163c391b11f2d03f607e8d8101fa06146c98a15023e413c1318d9b0c7635941a38d9e830b061422a818501fa036c6ca82a78c76367c15383e31b310a9e2ad85a51b39061607e8d9b05160f8c6cc818907ca345207ec18501b603f415343439c622702153c04b029a1dcc019863b054e0e041c48e06854f3ecc1a18dfa830b036c07e83a3009503f607e8455030a03f406d83a3012716ec031c56900c5007652283b303be45841d9854b003a2b0c04940fd81b60e1407e8dd505120f8c1f284e506a605520c2ced304c60f941a940fd87460e640a6878701fa0a241d290c91c0903f61cf82c90b8229243998033030a05f406a80fd23a23f4207ec14d0fae1d7c019919108c603f48b082a707f20fd425483b120be17a21d1ca490e661c3453787f2873337f41a191d11f790e1665b80330712324a17ac3f7147e0bd21c0c3f70959036e1e98a4f1f16293c06d8d9085b311547d1421595b21adc5bd40db81b6293c10a910104823e6a167c2890702172a10ac215149e036c6fc83e71f4e0a248838060842b293c6a2802d07c6)) (q (ReplayFast.packedGroup 6 0x3752187c77b1bf10c26703855f1bf50c166a48fbd1f1e0f3c766427f861e3b446a68b8b1f95032669180c91ccd083e6ca8d8f04fe3672010c1b518b21cdc0104169806203240b4820f02c50c0e01982a085fb293c74742f583ce0a82178c06d1d95085618b821485c33efc2ad8fc4859b33bc2ad8ce885973f3c2ad8fc6858f0cfc7d842a782c2348a14dcad3055e1762107c717041d0a467f98d7080e301c40da42879f5615747df427f86de0dd213bc16104cd09c67d0855d1f35099e7ce8f9b020e098e764812f1cc9010628d804084bb0524738425783c63e3a12ad1271d99094e0e8822684933f7c2c98fe2848308cc2ae801d0477449c7e442339f52449c7d8422d9b2a449c6ce41f583ea3ea2114c59b0b4210c420d4225805e0a6210fc3d50a0e164210ad0230ab64082109c2030a9101360268d8e83f308846cf41f7820e3b5a0facd47078a364a0f9cfa11f963edc7d681a71b3107c625882871d95079e18483031b25078e73182091f15077e0dc81dd836e09441e18136837b15b42ad8061037a3e9a0e9c7170e6645420e4c1611cd106f6293860d19de0f946a9802d0002047c0a4906d01b6036600b843a806700cc06c41aba1460d3a0c1c3631eb9055e00a8662806700cc1a9411d80d63c32009c013002901ae08e80148037362c00d83d280d312cc14d401b803601a40d5801503b901a600a8f090036074c1fb81e2803706ac78c81c907ca3c4c8f683e3030a174200bc45b0546049435381210d7a022400b83a1003600640de80ed030601a200bc2a3005a04943538089075e01ac0de81572306005a0eac7851811072678b83f7006a2ac479141ab87a606ac2b48007002a3c2479081ab1e260f948f681c88357005478981ab1e11072678f8de7051a0a5a0d5cf1708aa3c8478f8de70562422c0fc873283332704236830482b7293c71f411b943a0ca45c683c10235051e150814586663ec20a0c5692196181c1ee85f4826b38042ad8e0681b739cc2ad8e6c80e70e5c671401580e600547894073802a01cc6c5407f88da159c8bd4073802a01cc03f832b0356036a03fc073002a01fc1f283e30f360614163407f802a01cc1f2814480e704d406d801500e618ec0a0865f07c6051c03f82dd0056056a0a3c14707ee3c8478f8f1b14da38ea0a3cf391e7e3cec7a08b271c8101fe0a083e301b6005432f807f0096051c17a8f18828f3ce42c98f408283197c0a08147002a3c620c8c1551e2d050606d801507ca05040adcf210b263c6209ac13507de06440ad801501b606640d5c2211e2d04d60c8813501b600540e481ab064202c478b803507ee0edc0968733207a379c6638d371e3e01ac1d382e1211507260c880db002a3c5c1fb8035025a40f471d85151e4106ae0c880db002a3c5c01a8f1d02421db40528d3683330cb47a1855b1e7906461f281350f3600540c8815b07c60a840c2c3ab1e45056e32f813482ab157478e4135826a05540ad83e501b6005479c8e9f0441056e0aa813501b600541f2815b01e63c5c0258a1505e9056e78b803507ee2ac472680350d1d055609a801501b6055466683e51e720fdc01a83b7025a066481e8f451e9614544e08e430aba087c7a34155826a0f941f7814781b600540aa8f410492051a0aac4630c8e3c5a0a3c0151ea505168f680151e32000c06d80150ad2379c69b8f23075a47ac1ba8f20826b04d40a0c01523d904d600a8f1901b600542c98f2081fb35342ad8d5281a311942318e9a814b0fdc56c401d86da3ea200ac01d002a363a00ec01501b600741f180a50cbe093402640a5802a00741f1873d0116036a026c2211f19007600a831f002a007406d879b009a0f9402ec2a1005a350a026c0611f1e0f9431d81850e1e017200ec01501b600740268381009502861b98f8c809b0f8c00a801d01b60f9432f80610099007600a80db003a01fc045cf8f008b000c0c2401d802a036c00e863b00c201140258b390115011631d806107ca013200ec01501b6007402240938c523f9a022cf8f008a3e3200ec0151f1e0f9400e8eb70e1a0172045c22102223adc7ef404d82220a845248398802b013400a80db01160efc04991e90612197c5088b7c8127022c1df804d002a036c02580930c760c84390831881270054026808b077e0512045c015009a022c0498d928117022c1f181448117028432f86c0809b005406d808b009a0c8432f8035176e1c3439987f70c4e0882026c23305120132045c0db002a022c19083e3014a47a41818bb7068102960258a490681022e00a80db011603f402591e906062edc052408b87ca1e6c049801d0cbe2edc001870d0e661fcc3fb8119138e156c7e740158116365400a808b04a9005606d801501161c9431d8d9b1b3a0a2c13840a184a6366a045c01501b6022c1df82211c6218ec11d8fb881170edc38680350e661fcc1c483f715620e92026c03521460a8200ac135009a364c00a807305ae0f8c1f2856901a2028453e81d103ea07c441881ab0e1e022c3608118811718ec2688a5d04621fe40458300826b013409a83e51b2504d60268d95009a364c6c0827701b62edc153870d0e661fdc6cd40d984ee3602026c0db009a05040a38135020a0f945758dfb01b23ec20a0c04d07de01340a080da828f0f947d4414187ca012c07eca490066029638687330fee) (q (ReplayFast.packedGroup 6 0x3f4017806f0319008e020800105e2008c0178168804700040368017008201bc76a811f0d9a14b43c38e051f7604f421e80bb094e03b40c983dd004501060108017004a01b40008d45008200241f1805e80833e7c6fc8f9d00823e94158809b04e50106764808317163e9a010c06d00020084020829900660f34153802f02c238ba012cb7f004901060368021001200046a28ec9010600bc0b18e65079a09d2010c06d0002005c065856b07c603640158033001602d41ee8041157a03dc5c882a9004207440328111054603a403b83db094e1e9c6a481771d99036614c8d4506b23b22065c001019603640b4802f05e103660008299019737e46a28ec91f3a020c7d384b7022501b600081f1029201b409b806f019605fc7d8855d1f91032e0f8806f046614b43c38ed515163eea036c00103e20a646fc806d05b205641588fa480db3b247cd81071f390006078800105ae029403680cb01b205240e987851812027e04f8d9481b30b5c148806f1ce101b61f180d900da074c3c28c09049e1832036c24f00d90366127805e800303c409b80010482011c0378fb10c523f22000c0f1026e03640f3814900de00040bfce7106160512000c13701b2079c03781491ce204dc06c81e70a5a1e1c03780af05e208b47d881450002191c151845b050a082c22c40d9820a050c132812f01b205240379074826f35147cd803100de3e92065cd451b22399401680ca81e303c416b80fb8232058434c873522d239c2078c11901e2079c00140f182c204640a18267025e14b406cc27d03a61e146048d4900623ea2065c2af000100960ff837118b21cdc012406d85ae0f8c06d404783e2050c0f34017802e337c00b8047192601b422a800919d6338c1468391052e33b2036ca4f19ca33848938cec808f005c636804700da0e440178ce3196e02961f1845501660292036c0c70e2e0b446764047802e31b4023806d07221dec671406d802e31b40238ce5192633bc0a48ca7075a32dc16b807301e2338a023cce5192633bc67083ad196e011c0168c7d025e0754653404799ca33846778149194e04bc63e81a719c60f8c67481bd0ba1005e5278047002e01b40048d431f163e3c022802d005e363c1278ec680db005c0238f8d1a863e2c0188f970b26197c7c7401780da011c00b80fb001215ac06582f101b200ac01681f481b30bc400180c70f0e1c5c39982d11c0a09747d28fbb1b3a036484540fb80da011c00b81a901f60bc401781371bfa37e48938e04826f06a40658137049e05a612a8ed4826f0a34069826281973e8c7e691271f71005e06581e70292031c38b873305a2005c89c817c802f079c7d88e711f4a354400b8d9c819701b406580fb818e1c5c16880fb1f9a3814063828d0e2e0b4409286cb1daa41846a840fb818e1c5c168812f04b9005e00b8646814b010c26681df03163e0c174813680bb0ecc0bf404780da011c7cc8df71a8602941f180611f2605e4150805d0d9e05dc0158d8f1d8e04bc73181e30fb23e3c0c584cd01660772052c24d03ed011e03680a502d20f8c02381db01f647941f181c1005a03f40ac82b11aa1070636081590562367207dd1e71a9d011e03681bb01820abc13d818b036e09440e880fb22fa070c1bc83830e2e1c5415e86ad209e011c8458e0706ae3802023ce031a9e03bc0e0804713c1076e0ed827f1a3600bc152427f84fe036c141815884ff0a341e6812f060a09fc1898d53005e3b5a189c55b0636172a0edcfcf1c060c4c6a74169814a01b40f380cb896207c402d812f02d209f41a482af211603bc39790bb206a3cd406581c5038613c41a581db15ea3b1213ec27d1ccd05a67378fa31a9e05a47d743139cde05940978ae7075a3b4a052c0c70e2e02941f182d11fa2031c38b82d102f23f22152c3131b89095e2ea91a2847704bc76a406d949e01b20a3cf99109a3e32052c06f028d01b6152806d014a18d4107cd431f260d7c7c640a580da0a940308d43014a00b40178d8f1d8e1154097825683ef2afc7c640a580c20a82036c2a500da18d405241f5841e3642052c455014a079c0f88317025e0e6c0188d451a920c5469140a588aa07d403780a51f763ec42778ed4814b000c3b9806f08aa07d47d8825d1aa23e94052812f045907d67db823b1f4101b622a806d03ee07d4178cd451a92449c6a841f585e200bc7648ecd224e07d2178c02d05e20c7c89383191b210c7e18f81d51f490c7e0168d9d025e39c2178cdfd1f3a36540978e6903a603bc36c83fb1f7507de152806f031a0a820facfd11c0a0eb476a406d88aa01b40f381f1062e04bc1cd80311aa635146a48d2309660abc1ec406d854a0524001806f0f0e1dcc0f9806d1aa635244268d4680db149c18f832303ee04bc0fa82c51b2a01b46cf41f78a4e0bc47d981f71f790bc61788e05075a3eea178c2f11d990c8e7398e6700da39a218fcfa71f3a01b47cd41f38a4e07cc7db8fad1cda04bc0838ed086330f740c984c906d507560ea81d2854b0c646a182a506323e2c7c78045006240ca18cc39506310a1622b845506463eec335828508790c6618c8d45063e0f8c0f881e7025e348c0e987851812050c6a4431f80de354218cc2a5063e00c418c431f854201bc1f1814486330f8c18bcfa903ce07c47cd8dfb025e399c18ac2af08ca1a0c0e94313825e) (ReplayFast.packedGroup 6 0x31f41fb839319d9037e29282bb010d03662938a8d0c62197c03540ab8156009206ac63100d5032e31880128157004c3188ce2804b33540128f5f01963d74155855d0b7a02ac7b140cb804a3d7c1f18f630ab606a47b44025949e3d6c01280c59ed20aac2ad8f5d07c63d8a012c63b1eca00947ae855d1ec63d640468f611ece46c47b3877d0f2e04e46f7408da346128407f40258c763d942ac83e51a7602340b283e30326104412789c307ba129c3158eb9187200946f782df1e1102366c683e506a20232042c293010e06d40dc829509750106149823f048a021c020819480db018c1f281ef175602040db8c5900da08ba040c1ef024501660358f088073007c1df80590072016400f822100ea0efc00082a1006e012c0a180f308aa35c415782fa80b301d400f811520ae02046fe82a100b2296c0188d6719ca07448768d488103007c1df80810542287401581f105ba09f2040c01f020e00d400f871d1dae00ec50e82dd1ce501d601a801f00023c8c03a8f19096602147904075806a0004791801f022e413c00d83bf1bce115478f828d01aa050c0254053837e471201ac0510002007c01a8bcf073e0b2400d805b1e420ac4040805700ca042c81a8239038900d63078034803f157c00f8035949e013200fc001006a01441df8191003e00d402880010b2a3c6200fc03500a20004062807500a6007c7904075806a014421b8074818b0144000815481870ca423181c7087d02ee10f86710b2100d6527855f009a157c05d8035006e0ccc1948d9f0186050c7de40bb8176031409290570abe0efc0008f57042a063c52d8101204903162af8e2a8177157c0008f23052e0efc144830880eb000400d8f2108c6040c4d98f230efe01d43f882651d5902961278eb88133157c3f34093881a010c26490ca811b164c7b3408380023c52029c00100a23c6a026c0011e2a01447d340478f62152201cc0470541007e23191b123b61dfc1f987cf003d005e2d5856115820984242400f88da4614046871507e60a7a004c4490325000600b83e500020f8c00b40018002293c00b80090c6a003c0308f8b06ee3e3a00bc01707de013200bc0171bf6005c7008a4f009a00e400780171bf2005c6fe855d002e041c0b082a501b1013600080399bee005e527801707de00e47cd804d00a600e41194053809a00e405482c6809b00e47c64041852a06e201cc0390c76002201cc0390082440408883b71b2100e60208039001211548808276808300e400b800f00820fbc29381f9009a069c116404d9ace0a82020c00f0072005c1f780bb008204bc14c803702d1010601c801707de02ec06540399f1600e400b804106e207fc52b4041801e01047cc8d8f034e3e3a020c00f00822ce47638f9919be3e3c09784b31cc60cec1ec4041801e000c3c381471f1d00e600b824d001e0fbc020803916723b1c7c780f303c500e60018773058a00e46d180c51b5501060208b39006a3e4466f8ec71b1e3e3c02981308083000c3c38147012500e601c809900162e440208099172200e40a54041816a00e41f5819702f6037a00bc01700023e3200bc0011f16005c02080310b2600047cb40418002350a00bc0011f1e003e22a8009949e003c00483e50001002600783e50012005c007804d1a863e3c7c58045008200bc763404d8012003c6a18f8f07c63e647c9806102f2078c0bb82d71d8d002600783e5001e00240078d43014a0f8c763806106b1005e00783e5002d01061278a5d07ba0104087403d96723b1a007c08307de003c7c68dfb009a00f452780ba807b00f47d7404d810601341f780a98cbe149a026c00f1f1a3ebc6fd803d82b20ac47d840219ce639bc1898e6c801f293c041800f07de0084026803d017602a47ce8d91023200d40ce40d982c208846ca8d71020e03cc6c040a98106003c1f78021009a00f405d80cb022e046411086cd1b2a366c083819d0f4e0a340758d810056129c05f82f3015e4632026c1ab1bf208846b2403d801e020c1f7803d04e2364401a835a807b197c007802101060fbc2938117044203648278d9f1b3603cc14680d51b01008604183ef1f160284026400f81060fbc00790a31bee37e40b080211b8a096c6fe400f801e00f4054808307de02ec13b40a981060fbc007803d017602a4065c1c9224e058473840a98672046409782b1027600dc76a403d8cbe032a007c08307de3e2c0078f8f0142078c083812f1d8d003e041803904b6398c00780a90015003e04183ef19be3e4c00786d70079032e065808307de149c074816104ce0ce41518117209e046434c9169053207cc01b80f11da604bc73740f181060fbc29380f10c9e0c4c22d8ed715e239ca078c08307de149c11d81c881d3020c12d80d981060fbc29380fa8197020c1f78f931f32003c836884d01963e3a01ec03d1f2d032e0a1831d1d8d02ee1208270815302c410c408b871645fc19b40838002293c7c68d431f1600c40458001002e020c0128f90810702ec0008a4f1f163e346a180311f2a020c1858e630a5a1f5c0548f96817700047c68d4300620b5452782991f1502a62f8914c81070004107407d9daa00bc6a840779f62164c7cd406f896a2e3a036c5b303fa173a020cb91094607ec054402382ea01f2010c221020e08241528d648003293c000806d0042008c00483e31496)))) (q (q (ReplayFast.packedGroup 6 0x3600383e900c60964527800d008a011c6ea8df91bfa00dc1dd8e04808f011400383e900c6096452783ef006600347658e111c3611bc2c98e22808b001c1f4806304b2293c1f78033001a01140f880771f5101160308045070e001c1f4806304b2293c1f78033001a156400e8029044619540e881b90b0a0a042d181f100b2011c6a2806f1f39011e023811f1f6a41b454540599daa3b342c98ec8808b016400383e900c6096452783ef001a01b41b18045023e41b45458f5e80db001c1f4806304b2293c1f78033001a3b2c7bd8d3d1eea00bc2c98f7c80c3016400383e900c609645278033001a012c030803700d63d6c7b383bb1ebd016602c806380660c2400f80630002001c1f78033001a07c419580f905120932031c0c50026293c00383ef006600342ac83871172007401480850706074404a85a303e2440402382ee80c3004c7ae405980a2005e0008033002e3c4a022cebd1d86164c760401da0d222e40ca82b90039010e2cf82e2807736146c18d8700f6362200ec8b90976073200bc32b00e6004c784400d801a005c097801a802f005c00e8073006600340098f5d149e3d9c7ad80c30057197c7af401d8066005c006801f0026007418484470289005e019800d049a3c4c02880131eb1003616e8a4f0002010c0228def003a00ec0038f59001a0a0414681b7037209ac1f4823105ca3d92006c001008601147ac801f003a00ac003800d02fa0a8c02c830b04ae005c1aa40598002010c0228f59003e00ac0f282f302fa0a8c00e803b000e02bc00691ad01c604ac0b8910f010e022c10681b4808b00fc021802b0076001c057801f001a1564014805905460aec09f80df097606e41408331065e0c942c285ad00c2293c02291ad0c5e03941b48173045101160be8f8f008a3e2a023c01f0766000c023406181c20c1c0994059805200ec00380af0ab201641aa80e302e605c404384bb03720cc404b40598076007c00691ac807700ec0f5913a80770b7401d8821042200fc00080591b19017e17382eb036d016669d8109003d00ce1f18006803b0aac7ae40199fe2111c81240118766094a003c01d0ef6001c00880631eb5004600380330022006400f4033800e007401283e51a76197c7af8f670b260d4401780a51b19001e003801d025201b400a402d870e01aa003c01d000e00cc01285590ef63e7c7ad8129002a27ec7d1802d1f4a0c3c7c581390f2e0492016c77b004a3d6c0948d91005a0f946a24033803a1dec02f4007803e00cc1708007002200660008185026a0634223806080233da42ad8f62800f004406d855900b2183400382cb003e0634078806080230164306801d02521b0400f83b30162004407e802d0112145c1d482270d521aec22d81d10032072c0768235073a039202cc01f003a04a41f280fd0d8200b41d48463031900ce00e80250136028402c80a7013601ac00f83b3003a0f9416b80331a923b34094802f005236540e882008067007400f83e5076604a4014803303a20ed46a882271b39029e00f83b3013600740128f5f056e3d9a04dc05905a6007202cc0590352007202cc01d004a007c04d801300b23d8c7b08e4f1ebe3d6423280f5035a0d84145863507ca350204dc01d004a026c050cf611f6a04a46cb83e51f860b3c6a5409b8136029c73484631ce1026e00f83b30ab227ec04d8f8f1cd23ee45318fba8137007400f90e9207a009404d8e4f025235c428b83e51a45026e00f83b314fd007604d8013013602ac384903f03de0a1c0508559013602ac3848247207e07bc5658fb10cc2007c5ea82710d720a8c1d980a9003a118c8b08b1d0bd9028604d80ab0e122f5413885270aba3f2405080c30cbe007204dc09b06ce026c7ae40ab81b202aa038c29305b601c206cc0d901d2351c02d80150142007c2ac8fb101e607bc7d580f71cce03c47d78a7d05b503de00f80e900b6005406c8d4701e607bc7d583b303d207ac0e88fb1001a22e416d85f31f5e45e43d785b1001503ce7d880a1003e15641c381cd14fa3eac07982b900e103ce73382c101e20a4c7d740f18766298a074c55d0a4e197c00e8fc9015a02aa06cc52701b202842ae865f003a3f2406180aa81b300b4293865f003a3ec42c980ab949e09c204dc527000201440c840258002049a00fc025003e01cc012801f000208da039c0510002049c01a8f1680c7441c026401f804a01cc0318e310612293c880801f00020cac2af8f8d05120bfc7d8406380e600942ac877b07c61834031809b00860b5c06d80ab220e291c34c9185031902ae3bd85591f4e291c34c91851fa1026e1f18a4b013600bc1f280fc8137018c1f1818d04f20182031c00107c606140e881d905c2018c2aa84a10b9a1162039c0250002026c039852706560c240a28455011a0bbc2b2824c803f3ecc00f824c8137009404d855b000215641f1800707ca380478e8fc71a9a1e6c0a98a4a8137009400085591e460f8c0038e0705960a3c1f280fd1f9606240cf8ed702861b02012c025013604a400a863101b202ac16640d981d2036432f8ce481b3026c3bd80e919c203641f28c7d18da0b3c67640e9804a0364318801481b3026c094802481570f8c04dc02501560364065807319be004c04d8a4f19c1026e0408ce701d2324c04d863b19d5026e151809b19d903a63178ce50d72) (q (ReplayFast.packedGroup 6 0x32c2010c3e50ef600142b6802100c2004c1c381291cca01dc69680971b3501de1ee863b028210341b5406181c600843bd80611d0239d473f845500da39e2030ce4f00f6115405a810520ea01ec22a856d07ca1dec15880611a4e38fc0a78dc880c3021c387806107ca05b46e680771c8501ee010856d07ca3924040807a80430394071856d0b82030c072802100ce415c1f280e7056202440538dc081cf348471c836121f9008672f8001004a392c040802081cb0f943bd81290522005c73240c38ef639d406183e51a4a1dec73a8e8102da05dc54a40e38002393a070c28900ad026e405809a8117004c72d4021816a04140108a388103009421b80b3010e1cd47178aef068e39ca03dc0870e1e02d40828077145e28cc53c8d1680ef0a240d78a971a45017e045834680b71aa403b40558a263d72027c14d010d00ae1bd838b049602ea011c0011e2500660118013009e0064015404f809e006601180510031013e0118013009e01b47b3404f8046004c2ca8f5e807f0acc04840238cbe008c000807a8047293c318863b01020f8c2b1830d009e0aa4011801f083642ac02a8281007e016c0be82a300b63e94082821b01c203448d9805f1d1103860828e8d236a017a02dcfdb1fba03447eb403f8c760c3401183ef0ac60f8c027841b215601547c1801f002a0aa4318808100b60a8c0e7803f015e017a01fc631104a00a446381d10266129c00181a30ee60294071803f07664042011c631047a04bc123830107de30c4011405b8c76013c1868563002a007c20d90ab00aa0a0406c817d00b500fe01f8d0919e6340c0708cac81c7038c06c806d1a05038e06c8d0a81c303841b2800c81c32c9c23382b32052326a01fc0670d4e40c46b08d5f1ac635546948b271ab9008e01f8243004501ee1f183ef00f5031623680c481bf1b6c0434007800e0dfa034c00700d1036e00382be81b3001c11040a3800e028a04ec00701390346003819a819f001c2d240c5800e0602061c007138102ae00381668153001c0af40a7800e056202bc00700ad029600382c48143001c08b409b800e03aa04bc3bd00c1025600382088123001c115408b800e0d12043c00702310216017800c80f7001c0c182a080cb001c032406f800e066202fc0e700be46b202ec00705e9007e1f781e6802b293c6c88007010e005404581ef03a218c42b0801f1b7a32241d9807a803f001c00f806f002a022c0f78d9b010e07ac0e886310ac2017464289c1010a1e142d191b1012a166c2ce8c830cde10ac301405d800e007c6cd808b03a2017400a808b03de365a042c0070406151a00fc321002a022c0f781d1149e18c404288b91b2e35c463e8d951b22007c6b2407b97020fcc632807a810f005404581eb048a021c0dc8015011607ac1228087097607bc0e88a4f0c6215841408331052a16142d180071b360fbc1f181e70122066c6ce40919b5e321409687991b2e0ecc2a4408b80520052044c007060501ee003821280df197c6ca8a4f00dd01de003810a80df001c03780150c62020403b8da91b4a024463f4077802a01bc318863b1b3600540408d9d1b2e001c23183df06fe31d2037c007002a02046d08daf0c7636c46cd837f1ad101b600387e680cf001c08a4063800e081a030c0070221013602684551b3501660038224809b197c6cf80071b1e0bdc0758d64808f0acc36a401f8766078200bc00716f9003e00384d4801b0a84003c01f002e0efc003800d149e1654880400d801a007c134400d801e007c0068033949e3992007c01f002e0efc0078033003e293c1564033949e4402007c01f001e119c193400f802e003c019877f08720f1c096400f801e10dc035800701023e447e182b3205237fa019c7cf003e293c7d28be11f15003e007801f0057293c7ad401f8056004c0158033000e18bc0408017001a18ec00f8e631cd2030c738401f802e007c08d816b1f2d007e00f8f8f1f6a3ee40788fba806700cc0158047002e0efc003801f1c620c843138145049a004c0788062808f005c00690b68067005c00690b7002e05ac16a80168057005c00782ab0056003c00b800d1c9e046c7b34017949e011c0198ecb002e4404126806100ce013403f8144809b0bdc7d94017800e16540038017072a00cc02c8081008e003400f83ef03e2016c0268ffb1d26405480980f12021016e1248fd2809b00cc02381f1000e005c02c808100b63e6c006801f009a0ecc74a90412035016e02c8017000e0a040dc80550b02429a02ac1b70372088c25d4047806601847cd8fb100b2005c003801f008e0ecc0408faa808f01543078047020a05743ad87d30dae11b402c80071f1a29c4159807f0502033c2f68311135e13dc0f3805b21810156880824d00c2019c0a2846d02ba0acc03f875b0fa601547d9406780b2005c003801f0766018e04082ee80c3003473340598026005a023c033000e011c2ca8007002e003400f9101049a0c84009814501020d7417780f11ccd011e01980471f51013600680d10361011e019800d1f36034412f4017801e00cc7ae400f801e005c02880330611003e000800f00660cac00cc0731e25003e007801f03ae0034383844700cd003e0038a4f1f16007c0eb8051001a00cc023855f1d063fe4363800f0031011e0068007003e39dc7f186c7001e3f82022c04d1eb5) (ReplayFast.packedGroup 6 0x9401380290056004400983871f86032c0098387000e11b467380ef008e0a3422a8fc08023004c00b801119da001c062845519d5005e009802f0502005a017c007036e07440174017800e03bc00b80870da21cd408680b8805700a4001800f0042009c0098025000e02cc01981b7050200dc01c802b010e1b445a840398066004c0db828101663b54003846d1532011a01bc013070e001c77d846d008e03b4077899d197900ce0098387000e02cc0f68033197a3bec077846d008e0a3422a8ef88067004c0f681d1000e02cc015802f80b6307a015ccc1018a115465f4029800602cc6ea80250006003c010802700520bdc0098387000e18c46ff8c93076601fc70240298cbe381a013cdef004a000c0078021004e00a45494027952611540d4809b1ec90096001800f00423d640098631000e009466f806f1f2d009600983871f2100865278f8b149e37e45278f5b1e2a11545278fa3051a293c22a8fa3070e3e7c0688fa4801f003c0d28012801f00946f7400585ee02aa001c0050006003c7b680011e4d003e0018027000a003c7af4003800a00847c78007055e03840018078804f001c06080b5000a37c40008ae080073e3c6fe8007004e0abc07080031e31009e001811d000a00860108df0800700140008df100063db2002ca4f000a3e72008c007018244845c2899c800b01ac0dd8f8f1bfa000e001801105463d7c35c81cf00820914038805d070e001403b40119ebe18c41c380071f6a33945858fba800700441518f5f20d218c435c81cd039e07ac12285f3010e027c0014011814e3ee2007c001004a3c64008828d000202cc00d8009009611540078f3e804b0084006801508aa06940098f65000e00fc7b3400d804200940d28027002602cc0068f711d760f8c014cf5d006e005a006cf9308aa001c060800d00ce415c0148be905360192014c0b3034a075c0ec802907c632e401b8cf2805311541f1808d009600dc7f0402788aa293c0d280071fb209b40098f6b1fba0ad42d7809d1fae02346784025834a004c7ac81a50026009401380b3007a0032013c00901520132012c56d034a11540a880b3000e03040258ebb1dc200941478ee50cb20b0c7718641056a2bb2010cf8f002a06940358f5e803b0abc0704019945a009a00ac2890023001c1578056800f005400880af01623b3400a8011016237f400a801101623e3c0038001002a00440588f19000e02848278015002202c402883471f79001e00880b1002a001c7af4015949e0054003801900aa001c00a801907ca021469d40158032007400a85131f19005600a801d003e014400c80211bf6017c7d940218072005200fc0011e2e01d4789401d80020064012801d1bce3c4c79183e507a1007600a8019004a028400e906d043a3e6200ec02500b2021c050873520da00741a383e51aa5007610e8e068033005400880af003200047638dd51aea0a2417f90748033001c6bf4015a246001c00a8f151f16001c0228df905121b0a00ac0011eb5001e00880b1015e00547668007002202bc00a80b11f1e021c0a68b071b29001e00a8007002202c47ce4015800e293c00a812900323e2c0278d908033293c0039122802b293c0039123149e001c2898f9a800f004400383e5015e04a40444007800e005400c800f1f65006600880b100323ea400a80cf1f6200660078015802202c403580af1d9618c400880af196e0044058806b070e3dfc00880af0162001c76b83b31d9a014c2319074800f004400a8011000e006400e8fb100da006200ec3e50ad602bc00280db00fa003200cc0110162001c0578ecd001a00bc10b8fa8800f00440588007015e003c7664007800e144c83a4007803202b400880b100d60e1c057903b0a2600746458cbd000e32fa00ec0b100d6007462c81d111720e7c1c380af000a00ec4d686b905460374817804305020e3200cc0b700da3e5a00ac0b101a900467318015003202cc22a8a4f086e00447278e6715ce37147328e2f014e036415186b90099005600a8e6d0032004405980010096398c22a84371cce2b9c0398e3b04de39ca00cc0110032398c73380390065006673480111cce00547368e630032393c738806b070e39ac2778a39000e18ec73740199cd200447338e73002a39b473884ef0132448c06b80a0802b00640198015002600a4010801b003e00ac04690b5040a055c1be80ba805311545728e630052293c891402988aa008401480611af900a600a801308aa00440148e551cc2395c2c68e5e80530044014406180420044036800d1ace3a4a00fc0111cce03646c68d791afa35cc05140158042004400f80e3002a293c73281210eda0294733402180220084030801907de038c35c8247054605bc2c081b9050201a48178e6280d3032439940198032197c05a4061804200047278e65048e1ae431883ef0365008601080131c9e018452780b5003204140088e851d0e3a441f780690062349a030c437149e115417e82f902b63a3415880908043004c7278e3b00420032014c0391ccd0086008802900420bb473b40298022372c01b82a4804300447338289002200dc02580b31cd20bfc738401187c6004401083e50ef63a9c73e8e8b1a56022c723800d1b9e00bc14482ff1535004601083e50ef600041f18e5b1d1634ac1c381290c623a8c0148d7b0022))) (q (ReplayFast.packedGroup 4 0x60028011001200345278001002a3cca008c011000a001c157806480230024006801103b2293c70a4011800200245278de8801f037c066400d8006001c04a8a4f001e00347ad400f801e0014003801d0021003e5278003001e001c53f80828023293c0048df8801f000c21b8007018202d45278005055e0004004800f07ba0044817826d01260daa008c0030012293c00783e50e661e14063843d094e00440c98d1c802300040078003000a1ccc3c2843d094e004c003843b08ba10dc06080b50012031c3678105055e14f414480d3017e0ee426f8761212a004462840138326006a008c0491485003e0038009149e00141578001001e384479781a105121ccc39680d30d9e415c67e8ddd0031003e0048a4f1bf2293c0038003001e02540028035149e000478a8005000e0abc00181a105121ccc0be8785006221346ad400f800a00d4000800f1e2a001400382af000606841448733076e034c3678785017a21340768d01161a36ca007c003000a001c0478289003d0036001843700590026003809500050016001829d012a001a001c00f0006008c0068df68007003c0008003000a006c0048005001e00045278f1500ea3c5a002c00f000e0abc070800f00a2001c00880051c0d00460078007055e000c059818700ad003e001800f0042) (q (ReplayFast.packedGroup 1 0x140038001001a445c6fc80ef1f4a119c159800e800300240018437034a01ac0008f5a801b00040048f5a800300440038005000228d40048a4f0105) (ReplayFast.packedGroup 0 0xc6002c52780030012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36489 : (runProg 6 (evenMask 217) (s36489,get4 s36489 0) p36489).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6483 := (m.poolC false [20, 57] [63] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h66 h67 h74 h85 h89 h98 h100 h110 h114 h115 h119 h123
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u102 := (R (R (R u98 (R (R Z1761 u66 66) u97 97) 98) u100 100) u114 114)
  have u106 := (R (R (R u98 (R (R Z1762 u66 66) u97 97) 98) u100 100) u114 114)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have good : Claims4 f s36489 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3883,Z7773,(R u1 Z13 1)⟩,⟨Z1034,Z4996,Z1034,Z1034⟩,⟨Z2007,(R (R Z6471 u21 21) u85 85),Z2007,Z2007⟩,⟨Z3094,(R (R (R Z7233 u21 21) u74 74) u85 85),Z3094,Z3094⟩⟩,⟨⟨(R Z349 u67 67),Z4119,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1307,Z5262,Z1307,Z1307⟩,⟨Z2230,Z6739,Z2230,Z2230⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7351 u89 89) u123 123),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z616,Z4327,Z616,Z616⟩,⟨Z1508,Z5727,Z1508,Z1508⟩,⟨(R u112 Z2432 112),Z6855,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3465,Z7482,Z3465,Z3465⟩⟩,⟨⟨Z773,Z4638,Z773,Z773⟩,⟨(R u96 Z1647 96),Z6150,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u102 Z2776 102),(R (R Z7070 u21 21) u85 85),(R u102 Z2776 102),(R u102 Z2776 102)⟩,⟨Z3701,(R Z7616 u123 123),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3989,(R Z7810 u123 123),(R (R Z188 u66 66) u67 67)⟩,⟨Z1138,Z5072,Z1138,Z1138⟩,⟨(R u48 Z2038 48),(R Z6510 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3133,(R Z7269 u74 74),Z3133,Z3133⟩⟩,⟨⟨Z392,Z4167,Z392,Z392⟩,⟨(R Z1359 u74 74),Z5323,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 (R u106 Z2280 106) 112),(R Z6763 u74 74),(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨Z3337,(R Z7381 u123 123),Z3337,Z3337⟩⟩,⟨⟨Z648,Z4398,Z648,Z648⟩,⟨(R u32 Z1534 32),Z5857,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2476 112),Z6919,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3528,(R (R (R Z7510 u21 21) u85 85) u123 123),Z3528,Z3528⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4715,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1770,(R (R Z6226 u74 74) u123 123),Z1770,Z1770⟩,⟨(R u119 (R Z2839 u115 115) 119),(R Z7119 u89 89),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩,⟨Z3765,(R (R Z7655 u21 21) u85 85),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4030,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u119 Z1184 119),Z5144,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u106 Z2110 106),Z6604,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3163,Z7312,Z3163,Z3163⟩⟩,⟨⟨Z512,Z4206,Z512,Z512⟩,⟨(R (R Z1409 u89 89) u123 123),Z5442,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨Z2332,(R Z6791 u123 123),Z2332,Z2332⟩,⟨Z3393,Z7416,Z3393,Z3393⟩⟩,⟨⟨Z678,(R Z4474 u100 100),Z678,Z678⟩,⟨(R u32 Z1575 32),(R Z5964 u74 74),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2646,Z6968,Z2646,Z2646⟩,⟨Z3595,(R Z7544 u123 123),Z3595,Z3595⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4779,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1885,Z6315,Z1885,Z1885⟩,⟨Z2946,(R Z7174 u74 74),Z2946,Z2946⟩,⟨Z3830,(R (R Z7675 u21 21) u85 85),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z309,Z4074,Z309,Z309⟩,⟨(R u32 Z1221 32),Z5211,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2201,Z6688,Z2201,Z2201⟩,⟨Z3211,Z7331,Z3211,Z3211⟩⟩,⟨⟨Z557,Z4270,Z557,Z557⟩,⟨(R u96 Z1445 96),Z5537,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2364 48),(R (R Z6820 u21 21) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3434,(R Z7441 u89 89),Z3434,Z3434⟩⟩,⟨⟨Z739,Z4546,Z739,Z739⟩,⟨(R u96 Z1607 96),Z6070,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u119 (R u113 Z2708 113) 119),Z7013,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,⟨Z3653,(R (R Z7572 u21 21) u85 85),Z3653,Z3653⟩⟩,⟨⟨Z1008,Z4909,Z1008,Z1008⟩,⟨(R u102 Z1954 102),(R Z6408 u89 89),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z3005,(R (R Z7200 u74 74) u123 123),Z3005,Z3005⟩,⟨Z3862,(R Z7706 u89 89),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3915,Z7781,(R u65 Z31 65)⟩,⟨Z1038,Z5030,Z1038,Z1038⟩,⟨(R u119 Z2015 119),(R (R Z6476 u21 21) u85 85),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R Z3101 u123 123),(R (R Z7239 u74 74) u89 89),(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨Z354,Z4130,Z354,Z354⟩,⟨Z1315,Z5266,Z1315,Z1315⟩,⟨(R Z2238 u123 123),(R Z6746 u123 123),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3320,Z7364,Z3320,Z3320⟩⟩,⟨⟨Z621,Z4351,Z621,Z621⟩,⟨(R Z1516 u85 85),Z5746,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2436 112),Z6860,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3491,(R (R Z7489 u21 21) u85 85),Z3491,Z3491⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4674,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1651 96),Z6168,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u119 Z2817 119),(R Z7080 u123 123),(R u119 Z2817 119),(R u119 Z2817 119)⟩,⟨Z3716,(R Z7632 u123 123),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),Z3998,(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,⟨(R Z1142 u85 85),Z5091,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u48 Z2050 48),(R (R Z6528 u89 89) u123 123),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3139,(R Z7284 u74 74),Z3139,Z3139⟩⟩,⟨⟨Z403,Z4175,Z403,Z403⟩,⟨Z1370,Z5413,Z1370,Z1370⟩,⟨Z2302,(R Z6768 u89 89),Z2302,Z2302⟩,⟨Z3352,(R Z7395 u123 123),Z3352,Z3352⟩⟩,⟨⟨Z657,Z4423,Z657,Z657⟩,⟨(R u96 Z1548 96),Z5866,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2484 112),Z6924,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3540,(R Z7516 u89 89),Z3540,Z3540⟩⟩,⟨⟨(R Z905 u50 50),Z4723,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R (R (R Z1812 u97 97) u100 100) u115 115),(R (R Z6247 u21 21) u85 85),(R (R (R Z1812 u97 97) u100 100) u115 115),(R (R (R Z1812 u97 97) u100 100) u115 115)⟩,⟨Z2866,(R (R Z7126 u89 89) u123 123),Z2866,Z2866⟩,⟨Z3773,(R (R Z7660 u21 21) u85 85),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z255,Z4038,Z255,Z255⟩,⟨(R u119 Z1194 119),(R Z5152 u100 100),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u106 Z2116 106),(R Z6622 u123 123),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3180,Z7317,Z3180,Z3180⟩⟩,⟨⟨Z531,Z4222,Z531,Z531⟩,⟨(R u32 Z1414 32),Z5462,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2336,(R Z6795 u89 89),Z2336,Z2336⟩,⟨Z3399,(R (R Z7425 u21 21) u85 85),Z3399,Z3399⟩⟩,⟨⟨Z695,Z4498,Z695,Z695⟩,⟨(R u32 Z1579 32),Z5998,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6975 u21 21) u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3615,Z7549,Z3615,Z3615⟩⟩,⟨⟨(R Z984 u115 115),(R Z4803 u100 100),(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R Z1892 u38 38),(R Z6342 u123 123),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R (R Z2970 u42 42) u50 50) u57 57),(R Z7179 u74 74),(R (R (R Z2970 u42 42) u50 50) u57 57),(R (R (R Z2970 u42 42) u50 50) u57 57)⟩,⟨Z3847,(R (R (R Z7680 u21 21) u85 85) u123 123),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R Z321 u3 3),(R Z4083 u100 100),(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u96 Z1236 96),(R Z5225 u100 100),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2206,Z6717,Z2206,Z2206⟩,⟨(R Z3236 u55 55),(R (R Z7336 u21 21) u85 85),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R Z563 u67 67),Z4290,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1452 96),Z5583,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2404 48),(R (R Z6824 u21 21) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3445,Z7454,Z3445,Z3445⟩⟩,⟨⟨Z747,(R Z4566 u100 100),Z747,Z747⟩,⟨(R u32 Z1628 32),Z6082,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z7044 u74 74),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,⟨Z3661,(R (R Z7577 u21 21) u85 85),Z3661,Z3661⟩⟩,⟨⟨Z1016,Z4924,Z1016,Z1016⟩,⟨(R u102 (R u98 Z1962 98) 102),(R (R (R Z6452 u21 21) u85 85) u89 89),(R u102 (R u98 Z1962 98) 102),(R u102 (R u98 Z1962 98) 102)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7206 u74 74),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,⟨Z3868,(R Z7715 u89 89),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3975,Z7797,Z159⟩,⟨Z1095,Z5060,Z1095,Z1095⟩,⟨(R u119 Z2019 119),(R (R (R Z6485 u21 21) u85 85) u123 123),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z3108,(R Z7257 u74 74),Z3108,Z3108⟩⟩,⟨⟨Z375,Z4138,Z375,Z375⟩,⟨Z1329,Z5286,Z1329,Z1329⟩,⟨(R u48 Z2248 48),(R Z6751 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3324,Z7369,Z3324,Z3324⟩⟩,⟨⟨Z632,Z4366,Z632,Z632⟩,⟨(R u32 Z1520 32),(R Z5764 u100 100),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2458 48),(R Z6872 u123 123),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3498,(R Z7499 u123 123),Z3498,Z3498⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4690,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1655 96),(R (R Z6190 u74 74) u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u119 Z2827 119),(R (R Z7109 u21 21) u85 85),(R u119 Z2827 119),(R u119 Z2827 119)⟩,⟨Z3756,(R (R (R Z7637 u21 21) u85 85) u89 89),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4009 u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1146 u85 85),Z5110,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u112 (R u102 Z2070 102) 112),Z6572,(R u112 (R u102 Z2070 102) 112),(R u112 (R u102 Z2070 102) 112)⟩,⟨Z3151,(R Z7296 u89 89),Z3151,Z3151⟩⟩,⟨⟨(R u65 Z447 65),Z4186,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1375,Z5431,Z1375,Z1375⟩,⟨Z2310,Z6774,Z2310,Z2310⟩,⟨Z3372,Z7403,Z3372,Z3372⟩⟩,⟨⟨Z666,Z4438,Z666,Z666⟩,⟨(R u96 Z1558 96),Z5871,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u49 Z2501 49),(R (R Z6934 u21 21) u85 85),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3559,Z7532,Z3559,Z3559⟩⟩,⟨⟨Z920,Z4746,Z920,Z920⟩,⟨Z1827,Z6262,Z1827,Z1827⟩,⟨(R u119 Z2872 119),(R Z7143 u123 123),(R u119 Z2872 119),(R u119 Z2872 119)⟩,⟨Z3800,(R (R (R Z7665 u21 21) u85 85) u123 123),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z287,Z4043,Z287,Z287⟩,⟨(R u32 Z1206 32),Z5183,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u106 (R u98 Z2164 98) 106),Z6636,(R u106 (R u98 Z2164 98) 106),(R u106 (R u98 Z2164 98) 106)⟩,⟨Z3189,(R Z7321 u89 89),Z3189,Z3189⟩⟩,⟨⟨Z539,Z4238,Z539,Z539⟩,⟨(R u32 Z1424 32),(R Z5469 u100 100),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2341,Z6803,Z2341,Z2341⟩,⟨Z3420,(R (R Z7429 u21 21) u85 85),Z3420,Z3420⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),(R Z4514 u100 100),(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R u96 Z1599 96),Z6018,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R (R Z6980 u21 21) u85 85) u123 123),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3619,Z7558,Z3619,Z3619⟩⟩,⟨⟨Z989,Z4810,Z989,Z989⟩,⟨Z1897,(R (R Z6356 u21 21) u85 85),Z1897,Z1897⟩,⟨(R u106 Z2978 106),(R Z7185 u74 74),(R u106 Z2978 106),(R u106 Z2978 106)⟩,⟨Z3854,(R (R (R Z7687 u21 21) u85 85) u123 123),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z328,Z4102,Z328,Z328⟩,⟨(R u96 Z1244 96),Z5241,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2211,Z6725,Z2211,Z2211⟩,⟨(R Z3260 u123 123),(R (R (R Z7341 u21 21) u85 85) u123 123),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z588,Z4302,Z588,Z588⟩,⟨Z1463,Z5649,Z1463,Z1463⟩,⟨(R u48 Z2408 48),(R Z6830 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3452,Z7460,Z3452,Z3452⟩⟩,⟨⟨Z762,(R Z4578 u100 100),Z762,Z762⟩,⟨(R u32 Z1636 32),Z6110,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2749,(R (R Z7056 u21 21) u85 85),Z2749,Z2749⟩,⟨Z3668,(R Z7583 u89 89),Z3668,Z3668⟩⟩,⟨⟨Z1021,Z4932,Z1021,Z1021⟩,⟨(R (R u102 Z1974 102) u110 110),(R (R Z6461 u21 21) u85 85),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z3054,(R Z7220 u74 74),Z3054,Z3054⟩,⟨Z3875,(R Z7722 u89 89),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3982,Z7805,(R (R Z163 u2 2) u3 3)⟩,⟨Z1121,Z5068,Z1121,Z1121⟩,⟨(R u119 Z2023 119),(R (R Z6491 u21 21) u85 85),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z3120,(R (R Z7263 u74 74) u123 123),Z3120,Z3120⟩⟩,⟨⟨Z380,Z4147,Z380,Z380⟩,⟨(R Z1355 u89 89),Z5305,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2261 48),(R Z6757 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3328,Z7374,Z3328,Z3328⟩⟩,⟨⟨(R Z639 u9 9),Z4378,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1530 32),(R Z5785 u100 100),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2471 48),(R Z6904 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3506,(R (R Z7505 u21 21) u85 85),Z3506,Z3506⟩⟩,⟨⟨Z830,Z4710,Z830,Z830⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6208 u74 74),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u119 (R Z2834 u115 115) 119),(R (R Z7113 u21 21) u85 85),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩,⟨Z3761,(R (R (R Z7642 u21 21) u85 85) u89 89),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4018,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1172 u21 21) u55 55),Z5133,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R (R Z2105 u9 9) u42 42),Z6584,(R (R Z2105 u9 9) u42 42),(R (R Z2105 u9 9) u42 42)⟩,⟨Z3155,Z7307,Z3155,Z3155⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4197,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1394,Z5437,Z1394,Z1394⟩,⟨Z2315,(R Z6782 u89 89),Z2315,Z2315⟩,⟨Z3382,(R (R Z7411 u21 21) u85 85),Z3382,Z3382⟩⟩,⟨⟨Z670,Z4458,Z670,Z670⟩,⟨Z1570,Z5951,Z1570,Z1570⟩,⟨(R u113 Z2519 113),Z6954,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3572,Z7539,Z3572,Z3572⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4773,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R Z1842 u34 34),(R (R Z6301 u21 21) u85 85),(R Z1842 u34 34),(R Z1842 u34 34)⟩,⟨(R u113 Z2924 113),Z7149,(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3826,(R (R Z7670 u21 21) u85 85),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4058,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1215 32),Z5189,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u110 110),Z6680,(R (R u106 (R Z2185 u74 74) 106) u110 110),(R (R u106 (R Z2185 u74 74) 106) u110 110)⟩,⟨(R Z3205 u110 110),Z7326,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z545,Z4254,Z545,Z545⟩,⟨(R u32 Z1431 32),Z5501,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2345 u110 110),Z6812,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3428,(R Z7435 u89 89),Z3428,Z3428⟩⟩,⟨⟨Z735,Z4535,Z735,Z735⟩,⟨(R u96 Z1603 96),(R (R Z6053 u21 21) u85 85),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2681,Z7006,Z2681,Z2681⟩,⟨Z3645,(R (R (R Z7567 u21 21) u85 85) u89 89),Z3645,Z3645⟩⟩,⟨⟨Z993,Z4854,Z993,Z993⟩,⟨(R u102 Z1906 102),Z6390,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2985,(R Z7195 u74 74),Z2985,Z2985⟩,⟨Z3858,(R Z7700 u89 89),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z336,Z4111,Z336,Z336⟩,⟨Z1255,Z5252,Z1255,Z1255⟩,⟨Z2219,Z6734,Z2219,Z2219⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7346 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z601,Z4310,Z601,Z601⟩,⟨(R Z1488 u21 21),Z5695,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u112 Z2428 112),(R Z6836 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3460,Z7476,Z3460,Z3460⟩⟩,⟨⟨Z766,(R Z4586 u100 100),Z766,Z766⟩,⟨(R u96 Z1643 96),Z6134,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u102 Z2768 102),Z7062,(R u102 Z2768 102),(R u102 Z2768 102)⟩,⟨Z3684,(R Z7603 u123 123),Z3684,Z3684⟩⟩,⟨⟨Z1025,Z4961,Z1025,Z1025⟩,⟨Z1995,(R (R Z6465 u21 21) u85 85),Z1995,Z1995⟩,⟨Z3077,(R (R (R Z7229 u21 21) u74 74) u85 85),Z3077,Z3077⟩,⟨Z3879,(R (R Z7732 u89 89) u123 123),Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3884,(R Z7774 u123 123),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z1035,Z4999,Z1035,Z1035⟩,⟨(R u119 Z2009 119),(R (R Z6472 u21 21) u85 85),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z3098,(R (R (R Z7235 u21 21) u74 74) u85 85),Z3098,Z3098⟩⟩,⟨⟨(R Z351 u67 67),Z4122,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1309,Z5263,Z1309,Z1309⟩,⟨Z2233,Z6741,Z2233,Z2233⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7352 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z617 u74 74),(R Z4330 u100 100),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5743,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2433 112),Z6856,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3467,(R Z7486 u123 123),Z3467,Z3467⟩⟩,⟨⟨Z774,Z4642,Z774,Z774⟩,⟨(R u96 Z1648 96),Z6158,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u102 Z2780 102),Z7073,(R u102 Z2780 102),(R u102 Z2780 102)⟩,⟨Z3703,Z7617,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z3990,(R Z7817 u123 123),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨Z1139,Z5077,Z1139,Z1139⟩,⟨(R u48 Z2039 48),(R Z6516 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3134,(R (R Z7270 u74 74) u123 123),Z3134,Z3134⟩⟩,⟨⟨Z398,Z4170,Z398,Z398⟩,⟨Z1360,Z5368,Z1360,Z1360⟩,⟨(R u112 (R u106 Z2281 106) 112),Z6765,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨Z3339,Z7383,Z3339,Z3339⟩⟩,⟨⟨Z650,Z4402,Z650,Z650⟩,⟨(R u32 Z1535 32),Z5859,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2481 112),(R (R Z6920 u21 21) u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3531,(R (R Z7511 u21 21) u85 85),Z3531,Z3531⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4718,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1788 u3 3) u51 51),(R Z6230 u74 74),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z2840,(R Z7121 u89 89),Z2840,Z2840⟩,⟨Z3767,(R (R Z7657 u21 21) u85 85),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4031,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1191,Z5145,Z1191,Z1191⟩,⟨(R u106 Z2112 106),Z6606,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3175,Z7313,Z3175,Z3175⟩⟩,⟨⟨Z518,Z4210,Z518,Z518⟩,⟨(R (R Z1410 u89 89) u123 123),(R Z5454 u100 100),(R (R Z1410 u89 89) u123 123),(R (R Z1410 u89 89) u123 123)⟩,⟨Z2333,Z6792,Z2333,Z2333⟩,⟨Z3394,(R Z7421 u123 123),Z3394,Z3394⟩⟩,⟨⟨Z679,Z4482,Z679,Z679⟩,⟨(R u32 Z1576 32),(R (R Z5982 u21 21) u85 85),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2647,(R (R (R Z6971 u21 21) u85 85) u89 89),Z2647,Z2647⟩,⟨Z3596,Z7545,Z3596,Z3596⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4795,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1886,Z6318,Z1886,Z1886⟩,⟨Z2959,(R Z7175 u74 74),Z2959,Z2959⟩,⟨Z3831,(R (R (R Z7676 u21 21) u85 85) u123 123),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z310,Z4075,Z310,Z310⟩,⟨(R u96 Z1229 96),Z5216,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2203,(R Z6704 u123 123),Z2203,Z2203⟩,⟨(R Z3232 u55 55),(R (R (R Z7332 u21 21) u85 85) u89 89),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨(R Z559 u67 67),(R Z4274 u100 100),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1446 96),Z5540,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2401,(R (R Z6821 u21 21) u85 85),Z2401,Z2401⟩,⟨Z3436,(R (R Z7442 u89 89) u123 123),Z3436,Z3436⟩⟩,⟨⟨Z740,Z4547,Z740,Z740⟩,⟨(R u96 Z1608 96),Z6074,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2712 113),(R Z7014 u123 123),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3654,(R (R Z7573 u21 21) u85 85),Z3654,Z3654⟩⟩,⟨⟨Z1011,Z4910,Z1011,Z1011⟩,⟨(R u102 (R u98 Z1956 98) 102),Z6432,(R u102 (R u98 Z1956 98) 102),(R u102 (R u98 Z1956 98) 102)⟩,⟨Z3006,(R Z7201 u74 74),Z3006,Z3006⟩,⟨Z3863,(R (R Z7710 u89 89) u123 123),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),Z3923,Z7782,(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97)⟩,⟨Z1039,Z5053,Z1039,Z1039⟩,⟨Z2016,(R (R Z6482 u21 21) u85 85),Z2016,Z2016⟩,⟨(R Z3103 u123 123),(R (R Z7241 u74 74) u89 89),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z356,Z4131,Z356,Z356⟩,⟨Z1316,Z5267,Z1316,Z1316⟩,⟨(R Z2240 u123 123),(R Z6748 u74 74),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3321,Z7365,Z3321,Z3321⟩⟩,⟨⟨Z622,Z4354,Z622,Z622⟩,⟨(R (R Z1517 u85 85) u89 89),Z5748,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2437 112),(R Z6861 u123 123),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3493,(R Z7490 u89 89),Z3493,Z3493⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4678,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1652 96),(R (R (R Z6185 u21 21) u74 74) u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u119 Z2821 119),(R (R Z7083 u21 21) u85 85),(R u119 Z2821 119),(R u119 Z2821 119)⟩,⟨Z3719,(R (R (R Z7634 u21 21) u85 85) u89 89),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z194,Z4002,Z194,Z194⟩,⟨(R Z1143 u85 85),Z5097,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u112 (R u102 Z2058 102) 112),Z6569,(R u112 (R u102 Z2058 102) 112),(R u112 (R u102 Z2058 102) 112)⟩,⟨Z3143,(R (R Z7292 u74 74) u123 123),Z3143,Z3143⟩⟩,⟨⟨Z404,Z4178,Z404,Z404⟩,⟨Z1371,Z5414,Z1371,Z1371⟩,⟨Z2303,Z6770,Z2303,Z2303⟩,⟨Z3353,(R Z7397 u123 123),Z3353,Z3353⟩⟩,⟨⟨Z659,Z4426,Z659,Z659⟩,⟨(R u96 Z1549 96),Z5867,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2485 112),Z6927,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3542,(R Z7517 u89 89),Z3542,Z3542⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4726,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115),(R (R Z6248 u21 21) u85 85),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115)⟩,⟨(R u119 Z2867 119),(R Z7127 u89 89),(R u119 Z2867 119),(R u119 Z2867 119)⟩,⟨Z3774,(R (R Z7661 u21 21) u85 85),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z261,Z4039,Z261,Z261⟩,⟨(R Z1195 u85 85),Z5167,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u106 Z2119 106),(R Z6624 u123 123),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3181,(R Z7318 u123 123),Z3181,Z3181⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4223,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1418 32),Z5463,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2338,Z6797,Z2338,Z2338⟩,⟨Z3412,(R (R Z7426 u21 21) u85 85),Z3412,Z3412⟩⟩,⟨⟨Z697,Z4502,Z697,Z697⟩,⟨(R u32 Z1580 32),Z6002,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6976 u21 21) u85 85),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3616,(R Z7550 u123 123),Z3616,Z3616⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4807,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R Z1893 u38 38),(R Z6344 u123 123),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R (R Z2971 u42 42) u50 50) u57 57),(R Z7180 u74 74),(R (R (R Z2971 u42 42) u50 50) u57 57),(R (R (R Z2971 u42 42) u50 50) u57 57)⟩,⟨Z3848,(R (R Z7681 u21 21) u85 85),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4090,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u96 Z1238 96),Z5230,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2208,Z6718,Z2208,Z2208⟩,⟨(R u119 Z3251 119),(R (R Z7337 u21 21) u85 85),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R Z564 u67 67),Z4294,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1456 96),Z5592,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2405 48),(R (R Z6826 u21 21) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3446,Z7455,Z3446,Z3446⟩⟩,⟨⟨Z748,(R Z4570 u100 100),Z748,Z748⟩,⟨(R u32 Z1629 32),(R Z6094 u123 123),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2724 113),(R Z7045 u74 74),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3663,(R Z7579 u89 89),Z3663,Z3663⟩⟩,⟨⟨Z1017,Z4926,Z1017,Z1017⟩,⟨(R u102 (R u98 Z1963 98) 102),(R (R Z6457 u21 21) u85 85),(R u102 (R u98 Z1963 98) 102),(R u102 (R u98 Z1963 98) 102)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7208 u74 74),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z3872,(R (R Z7716 u89 89) u123 123),Z3872,Z3872⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3978,Z7800,Z160⟩,⟨Z1114,Z5062,Z1114,Z1114⟩,⟨(R u119 Z2020 119),(R (R (R Z6486 u21 21) u85 85) u123 123),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z3109,(R Z7258 u74 74),Z3109,Z3109⟩⟩,⟨⟨Z377,Z4142,Z377,Z377⟩,⟨Z1348,Z5287,Z1348,Z1348⟩,⟨(R u48 Z2249 48),(R (R (R Z6752 u21 21) u74 74) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3325,Z7370,Z3325,Z3325⟩⟩,⟨⟨Z633,Z4367,Z633,Z633⟩,⟨(R u32 Z1521 32),(R Z5781 u100 100),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2461 48),Z6887,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3500,(R (R (R Z7501 u21 21) u85 85) u89 89),Z3500,Z3500⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4693,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1656 96),(R Z6198 u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u119 Z2828 119),(R (R Z7110 u21 21) u85 85),(R u119 Z2828 119),(R u119 Z2828 119)⟩,⟨Z3758,(R (R (R Z7638 u21 21) u85 85) u89 89),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4010 u100 100),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1147,Z5116,Z1147,Z1147⟩,⟨(R u112 (R u102 Z2071 102) 112),Z6574,(R u112 (R u102 Z2071 102) 112),(R u112 (R u102 Z2071 102) 112)⟩,⟨Z3152,Z7298,Z3152,Z3152⟩⟩,⟨⟨(R u65 Z450 65),Z4190,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1376,Z5432,Z1376,Z1376⟩,⟨Z2312,Z6776,Z2312,Z2312⟩,⟨Z3375,Z7404,Z3375,Z3375⟩⟩,⟨⟨Z667,Z4446,Z667,Z667⟩,⟨(R u96 Z1559 96),Z5872,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R Z6935 u89 89),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3560,Z7533,Z3560,Z3560⟩⟩,⟨⟨(R Z931 u114 114),Z4751,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨Z1828,Z6272,Z1828,Z1828⟩,⟨(R u119 Z2873 119),Z7144,(R u119 Z2873 119),(R u119 Z2873 119)⟩,⟨Z3810,(R (R Z7666 u21 21) u85 85),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u102 Z288 102),Z4046,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u32 Z1209 32),Z5184,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u106 Z2165 106),(R Z6646 u123 123),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z3191,Z7323,Z3191,Z3191⟩⟩,⟨⟨Z541,Z4242,Z541,Z541⟩,⟨(R u32 Z1425 32),(R Z5470 u100 100),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2342 u110 110),(R Z6804 u123 123),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3422,(R (R Z7431 u21 21) u85 85),Z3422,Z3422⟩⟩,⟨⟨(R Z721 u110 110),Z4522,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u96 Z1600 96),Z6020,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R (R (R Z2677 u100 100) u114 114) u115 115),(R (R Z6981 u21 21) u85 85),(R (R (R Z2677 u100 100) u114 114) u115 115),(R (R (R Z2677 u100 100) u114 114) u115 115)⟩,⟨Z3620,(R Z7559 u123 123),Z3620,Z3620⟩⟩,⟨⟨Z990,(R Z4816 u100 100),Z990,Z990⟩,⟨(R u102 Z1899 102),(R Z6358 u89 89),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2979,(R (R Z7186 u74 74) u123 123),Z2979,Z2979⟩,⟨Z3855,(R Z7697 u89 89),Z3855,Z3855⟩⟩⟩,⟨⟨⟨Z329,Z4103,Z329,Z329⟩,⟨(R u96 Z1245 96),Z5242,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2212,Z6726,Z2212,Z2212⟩,⟨Z3264,(R (R Z7342 u21 21) u85 85),Z3264,Z3264⟩⟩,⟨⟨Z590,Z4303,Z590,Z590⟩,⟨Z1466,Z5658,Z1466,Z1466⟩,⟨(R u48 Z2409 48),(R Z6831 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3454,Z7469,Z3454,Z3454⟩⟩,⟨⟨Z763,(R Z4579 u100 100),Z763,Z763⟩,⟨(R u32 Z1638 32),(R (R Z6121 u21 21) u85 85),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R (R Z2755 u38 38) u50 50),(R Z7057 u89 89),(R (R Z2755 u38 38) u50 50),(R (R Z2755 u38 38) u50 50)⟩,⟨Z3670,(R (R Z7586 u89 89) u123 123),Z3670,Z3670⟩⟩,⟨⟨Z1022,Z4940,Z1022,Z1022⟩,⟨Z1977,(R (R Z6462 u21 21) u85 85),Z1977,Z1977⟩,⟨Z3055,(R Z7221 u74 74),Z3055,Z3055⟩,⟨Z3876,(R Z7724 u89 89),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3983,(R Z7806 u123 123),(R (R Z164 u2 2) u3 3)⟩,⟨Z1133,Z5069,Z1133,Z1133⟩,⟨Z2025,(R (R Z6492 u21 21) u85 85),Z2025,Z2025⟩,⟨Z3121,(R Z7265 u74 74),Z3121,Z3121⟩⟩,⟨⟨Z382,(R Z4150 u100 100),Z382,Z382⟩,⟨(R (R Z1356 u74 74) u89 89),Z5306,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 (R u106 Z2269 106) 112),(R Z6758 u74 74),(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨Z3331,(R Z7375 u123 123),Z3331,Z3331⟩⟩,⟨⟨(R Z640 u9 9),(R Z4382 u100 100),(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1531 32),(R Z5788 u100 100),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2473 112),(R (R (R Z6905 u21 21) u74 74) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3510,(R (R Z7506 u21 21) u85 85),Z3510,Z3510⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4711,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6212 u74 74),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u119 (R Z2835 u115 115) 119),(R (R Z7115 u21 21) u85 85),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩,⟨Z3762,(R (R Z7652 u21 21) u85 85),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4019,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1173 u55 55),(R Z5138 u100 100),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R (R (R Z2107 u9 9) u42 42) u57 57),(R Z6593 u123 123),(R (R (R Z2107 u9 9) u42 42) u57 57),(R (R (R Z2107 u9 9) u42 42) u57 57)⟩,⟨Z3156,(R (R Z7308 u21 21) u85 85),Z3156,Z3156⟩⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u42 42),Z4198,(R (R (R Z481 u2 2) u9 9) u42 42),(R (R (R Z481 u2 2) u9 9) u42 42)⟩,⟨Z1403,Z5438,Z1403,Z1403⟩,⟨Z2318,Z6785,Z2318,Z2318⟩,⟨Z3384,(R Z7412 u89 89),Z3384,Z3384⟩⟩,⟨⟨Z671,Z4462,Z671,Z671⟩,⟨Z1572,Z5955,Z1572,Z1572⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115),(R (R Z6959 u21 21) u85 85),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115)⟩,⟨Z3589,Z7540,Z3589,Z3589⟩⟩,⟨⟨Z936,(R Z4774 u100 100),Z936,Z936⟩,⟨Z1843,(R (R Z6302 u21 21) u85 85),Z1843,Z1843⟩,⟨(R u113 Z2927 113),Z7151,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3827,(R (R (R Z7671 u21 21) u85 85) u123 123),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z300,Z4062,Z300,Z300⟩,⟨(R u32 Z1216 32),Z5197,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2189,(R Z6682 u123 123),Z2189,Z2189⟩,⟨(R Z3207 u110 110),Z7327,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z548,Z4258,Z548,Z548⟩,⟨(R u32 Z1432 32),Z5503,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2346 u110 110),Z6815,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3430,(R Z7437 u89 89),Z3430,Z3430⟩⟩,⟨⟨Z736,Z4538,Z736,Z736⟩,⟨(R u96 Z1604 96),(R (R Z6054 u21 21) u85 85),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u49 Z2686 49),Z7008,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3647,(R (R Z7569 u21 21) u85 85),Z3647,Z3647⟩⟩,⟨⟨Z995,(R Z4860 u100 100),Z995,Z995⟩,⟨(R Z1923 u97 97),(R Z6394 u123 123),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u106 Z2988 106),(R Z7196 u74 74),(R u106 Z2988 106),(R u106 Z2988 106)⟩,⟨Z3859,(R Z7702 u89 89),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z346,Z4114,Z346,Z346⟩,⟨(R (R Z1278 u9 9) u57 57),Z5253,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2224,Z6735,Z2224,Z2224⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7347 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z612 u74 74),Z4318,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1489,Z5704,Z1489,Z1489⟩,⟨(R u112 Z2429 112),(R (R Z6837 u89 89) u123 123),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3462,(R Z7477 u123 123),Z3462,Z3462⟩⟩,⟨⟨Z768,Z4626,Z768,Z768⟩,⟨(R u96 Z1644 96),Z6138,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2769,Z7063,Z2769,Z2769⟩,⟨Z3686,Z7605,Z3686,Z3686⟩⟩,⟨⟨Z1027,Z4971,Z1027,Z1027⟩,⟨(R Z2001 u55 55),(R (R Z6466 u21 21) u85 85),(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z3078,(R (R (R Z7230 u21 21) u74 74) u85 85),Z3078,Z3078⟩,⟨Z3880,Z7769,Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3885,Z7775,(R u65 Z28 65)⟩,⟨Z1036,Z5001,Z1036,Z1036⟩,⟨Z2010,(R (R Z6473 u21 21) u85 85),Z2010,Z2010⟩,⟨(R Z3099 u123 123),(R (R (R (R Z7236 u21 21) u74 74) u85 85) u123 123),(R Z3099 u123 123),(R Z3099 u123 123)⟩⟩,⟨⟨(R Z352 u67 67),Z4123,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1312,Z5264,Z1312,Z1312⟩,⟨(R Z2236 u123 123),Z6742,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3317,Z7362,Z3317,Z3317⟩⟩,⟨⟨Z618,Z4338,Z618,Z618⟩,⟨(R (R Z1514 u85 85) u89 89),Z5744,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2434 112),Z6857,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3488,Z7487,Z3488,Z3488⟩⟩,⟨⟨Z775,Z4643,Z775,Z775⟩,⟨(R u96 Z1649 96),(R Z6162 u123 123),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2782 u114 114),Z7076,(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3704,(R Z7621 u123 123),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z3993,(R Z7842 u123 123),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨Z1140,Z5083,Z1140,Z1140⟩,⟨(R u48 Z2047 48),(R Z6522 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3135,(R Z7271 u74 74),Z3135,Z3135⟩⟩,⟨⟨Z400,Z4171,Z400,Z400⟩,⟨Z1362,(R Z5376 u100 100),Z1362,Z1362⟩,⟨(R u112 Z2287 112),Z6766,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3341,(R Z7386 u123 123),Z3341,Z3341⟩⟩,⟨⟨Z651,Z4418,Z651,Z651⟩,⟨(R u96 Z1546 96),Z5863,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2482 112),(R Z6921 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3533,(R Z7513 u89 89),Z3533,Z3533⟩⟩,⟨⟨Z883,Z4721,Z883,Z883⟩,⟨(R (R Z1789 u3 3) u51 51),Z6244,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R Z2864 u55 55),(R Z7122 u89 89),(R Z2864 u55 55),(R Z2864 u55 55)⟩,⟨Z3769,(R (R (R Z7658 u21 21) u85 85) u123 123),Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z247,Z4034,Z247,Z247⟩,⟨(R u119 Z1192 119),Z5146,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u106 Z2113 106),Z6618,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3176,Z7314,Z3176,Z3176⟩⟩,⟨⟨Z519,(R Z4214 u100 100),Z519,Z519⟩,⟨(R (R Z1412 u89 89) u123 123),Z5459,(R (R Z1412 u89 89) u123 123),(R (R Z1412 u89 89) u123 123)⟩,⟨Z2334,Z6793,Z2334,Z2334⟩,⟨Z3395,Z7422,Z3395,Z3395⟩⟩,⟨⟨Z680,Z4490,Z680,Z680⟩,⟨(R u32 Z1577 32),(R (R Z5984 u21 21) u85 85),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2648,(R (R Z6973 u21 21) u85 85),Z2648,Z2648⟩,⟨Z3613,Z7546,Z3613,Z3613⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4800,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1887,Z6328,Z1887,Z1887⟩,⟨(R (R (R Z2967 u42 42) u50 50) u57 57),(R (R (R Z7176 u21 21) u74 74) u85 85),(R (R (R Z2967 u42 42) u50 50) u57 57),(R (R (R Z2967 u42 42) u50 50) u57 57)⟩,⟨Z3832,(R (R Z7677 u21 21) u85 85),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z314,Z4078,Z314,Z314⟩,⟨(R u96 Z1232 96),Z5217,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2204,(R Z6712 u123 123),Z2204,Z2204⟩,⟨Z3234,(R (R Z7334 u21 21) u85 85),Z3234,Z3234⟩⟩,⟨⟨(R Z560 u67 67),(R Z4275 u100 100),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1450 96),Z5541,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2402 48),(R (R Z6822 u21 21) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3437,(R Z7443 u89 89),Z3437,Z3437⟩⟩,⟨⟨Z745,Z4550,Z745,Z745⟩,⟨Z1624,Z6076,Z1624,Z1624⟩,⟨(R u113 Z2713 113),(R (R (R Z7041 u21 21) u74 74) u85 85),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3656,(R (R Z7575 u21 21) u85 85),Z3656,Z3656⟩⟩,⟨⟨Z1014,Z4916,Z1014,Z1014⟩,⟨(R u102 (R u98 Z1957 98) 102),(R Z6444 u123 123),(R u102 (R u98 Z1957 98) 102),(R u102 (R u98 Z1957 98) 102)⟩,⟨Z3009,(R Z7202 u74 74),Z3009,Z3009⟩,⟨Z3864,(R Z7711 u89 89),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3973,(R Z7785 u123 123),Z141⟩,⟨Z1040,Z5058,Z1040,Z1040⟩,⟨(R u119 Z2017 119),(R (R Z6483 u21 21) u85 85),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z3104,(R (R Z7243 u74 74) u89 89),Z3104,Z3104⟩⟩,⟨⟨Z357,Z4134,Z357,Z357⟩,⟨Z1317,(R Z5269 u100 100),Z1317,Z1317⟩,⟨Z2242,(R Z6749 u74 74),Z2242,Z2242⟩,⟨Z3322,Z7367,Z3322,Z3322⟩⟩,⟨⟨Z626,Z4358,Z626,Z626⟩,⟨(R (R Z1518 u85 85) u89 89),Z5749,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2453,Z6862,Z2453,Z2453⟩,⟨Z3495,Z7494,Z3495,Z3495⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4682,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1653 96),(R (R (R Z6186 u21 21) u74 74) u85 85),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u119 Z2822 119),(R (R Z7095 u21 21) u85 85),(R u119 Z2822 119),(R u119 Z2822 119)⟩,⟨Z3733,(R (R (R Z7635 u21 21) u85 85) u89 89),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4006,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1144 u85 85),Z5100,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u112 Z2064 112),Z6570,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3147,Z7294,Z3147,Z3147⟩⟩,⟨⟨Z405,Z4179,Z405,Z405⟩,⟨Z1373,Z5415,Z1373,Z1373⟩,⟨Z2305,Z6771,Z2305,Z2305⟩,⟨Z3357,(R (R Z7399 u21 21) u85 85),Z3357,Z3357⟩⟩,⟨⟨Z660,Z4427,Z660,Z660⟩,⟨(R u96 Z1556 96),Z5869,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 (R Z2487 u110 110) 112),Z6929,(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,⟨Z3553,(R (R Z7520 u89 89) u123 123),Z3553,Z3553⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4743,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R (R (R (R Z1815 u67 67) u97 97) u100 100) u115 115),(R Z6250 u89 89),(R (R (R (R Z1815 u67 67) u97 97) u100 100) u115 115),(R (R (R (R Z1815 u67 67) u97 97) u100 100) u115 115)⟩,⟨(R u119 Z2869 119),Z7137,(R u119 Z2869 119),(R u119 Z2869 119)⟩,⟨Z3794,(R (R Z7662 u21 21) u85 85),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u38 38),Z4041,(R (R Z270 u2 2) u38 38),(R (R Z270 u2 2) u38 38)⟩,⟨Z1201,Z5181,Z1201,Z1201⟩,⟨Z2128,Z6628,Z2128,Z2128⟩,⟨Z3182,Z7319,Z3182,Z3182⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4230,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1419 32),(R Z5467 u100 100),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2339,Z6799,Z2339,Z2339⟩,⟨Z3417,(R (R Z7427 u21 21) u85 85),Z3417,Z3417⟩⟩,⟨⟨Z705,Z4506,Z705,Z705⟩,⟨(R u32 Z1581 32),Z6004,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2672,(R (R Z6977 u21 21) u85 85),Z2672,Z2672⟩,⟨Z3617,Z7551,Z3617,Z3617⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4808,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R Z1894 u38 38),(R (R Z6354 u21 21) u85 85),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u106 Z2975 106),(R Z7181 u74 74),(R u106 Z2975 106),(R u106 Z2975 106)⟩,⟨Z3849,(R (R (R Z7685 u21 21) u85 85) u123 123),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4091,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u96 Z1241 96),Z5235,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2209,(R (R Z6719 u21 21) u85 85),Z2209,Z2209⟩,⟨(R u119 Z3252 119),(R (R Z7338 u21 21) u85 85),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z565,Z4298,Z565,Z565⟩,⟨(R u96 Z1457 96),Z5596,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2406 48),(R (R (R Z6827 u21 21) u85 85) u123 123),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3447,Z7456,Z3447,Z3447⟩⟩,⟨⟨Z749,(R Z4574 u100 100),Z749,Z749⟩,⟨(R u32 Z1632 32),Z6098,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2734,(R Z7046 u74 74),Z2734,Z2734⟩,⟨Z3665,(R Z7581 u89 89),Z3665,Z3665⟩⟩,⟨⟨Z1018,Z4929,Z1018,Z1018⟩,⟨(R u102 Z1966 102),(R (R Z6458 u21 21) u85 85),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7210 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z3873,(R Z7717 u89 89),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3979,(R Z7801 u123 123),Z161⟩,⟨(R Z1116 u21 21),(R Z5063 u100 100),(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z2021,(R (R (R Z6488 u21 21) u85 85) u123 123),Z2021,Z2021⟩,⟨Z3114,(R Z7259 u74 74),Z3114,Z3114⟩⟩,⟨⟨Z378,Z4143,Z378,Z378⟩,⟨Z1351,Z5303,Z1351,Z1351⟩,⟨(R u48 Z2259 48),(R (R Z6753 u74 74) u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3326,Z7371,Z3326,Z3326⟩⟩,⟨⟨Z634,Z4370,Z634,Z634⟩,⟨(R u32 Z1522 32),(R Z5782 u100 100),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2462 48),(R (R Z6889 u21 21) u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3503,(R (R Z7503 u21 21) u85 85),Z3503,Z3503⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4694,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1657 96),(R Z6202 u74 74),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u119 Z2829 119),(R (R Z7111 u21 21) u85 85),(R u119 Z2829 119),(R u119 Z2829 119)⟩,⟨Z3759,(R (R (R Z7640 u21 21) u85 85) u89 89),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4011 u100 100),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1148,Z5122,Z1148,Z1148⟩,⟨(R u112 Z2076 112),Z6576,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3153,Z7302,Z3153,Z3153⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4194,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1380,(R Z5433 u100 100),Z1380,Z1380⟩,⟨Z2313,(R Z6777 u123 123),Z2313,Z2313⟩,⟨Z3378,(R Z7409 u123 123),Z3378,Z3378⟩⟩,⟨⟨Z668,Z4450,Z668,Z668⟩,⟨(R u96 Z1560 96),Z5883,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u113 Z2515 113),Z6943,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3561,Z7536,Z3561,Z3561⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4757,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R Z1839 u34 34),(R Z6286 u123 123),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u119 Z2876 119),Z7145,(R u119 Z2876 119),(R u119 Z2876 119)⟩,⟨Z3813,(R (R Z7667 u21 21) u85 85),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u102 Z289 102),Z4050,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u32 Z1210 32),Z5185,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u106 (R u98 Z2170 98) 106),(R Z6648 u123 123),(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨Z3193,Z7324,Z3193,Z3193⟩⟩,⟨⟨Z542,Z4247,Z542,Z542⟩,⟨(R u32 Z1426 32),Z5483,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2343 u110 110),(R (R Z6806 u21 21) u85 85),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3424,(R (R (R Z7432 u21 21) u85 85) u123 123),Z3424,Z3424⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4530,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R u96 Z1601 96),(R Z6022 u123 123),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R (R (R Z2678 u100 100) u114 114) u115 115),(R Z6984 u89 89),(R (R (R Z2678 u100 100) u114 114) u115 115),(R (R (R Z2678 u100 100) u114 114) u115 115)⟩,⟨Z3642,Z7560,Z3642,Z3642⟩⟩,⟨⟨Z991,Z4841,Z991,Z991⟩,⟨(R u102 Z1901 102),(R Z6360 u89 89),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u106 Z2982 106),(R (R (R Z7190 u21 21) u74 74) u85 85),(R u106 Z2982 106),(R u106 Z2982 106)⟩,⟨Z3856,(R Z7698 u89 89),Z3856,Z3856⟩⟩⟩,⟨⟨⟨Z334,Z4106,Z334,Z334⟩,⟨(R u96 Z1247 96),Z5247,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2214,(R Z6731 u74 74),Z2214,Z2214⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7344 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z591,Z4306,Z591,Z591⟩,⟨Z1482,(R Z5671 u100 100),Z1482,Z1482⟩,⟨(R u48 Z2410 48),(R Z6832 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3456,(R Z7472 u123 123),Z3456,Z3456⟩⟩,⟨⟨Z764,(R Z4582 u100 100),Z764,Z764⟩,⟨(R u32 Z1640 32),(R (R Z6122 u21 21) u85 85),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R (R Z2757 u38 38) u50 50),Z7059,(R (R Z2757 u38 38) u50 50),(R (R Z2757 u38 38) u50 50)⟩,⟨Z3680,Z7597,Z3680,Z3680⟩⟩,⟨⟨Z1023,(R Z4942 u100 100),Z1023,Z1023⟩,⟨Z1984,(R (R Z6463 u21 21) u85 85),Z1984,Z1984⟩,⟨Z3056,(R (R Z7225 u74 74) u123 123),Z3056,Z3056⟩,⟨Z3877,(R Z7726 u89 89),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3985,Z7807,(R (R Z165 u2 2) u3 3)⟩,⟨Z1134,Z5070,Z1134,Z1134⟩,⟨Z2030,(R Z6498 u89 89),Z2030,Z2030⟩,⟨(R Z3130 u57 57),(R Z7266 u74 74),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z386,Z4158,Z386,Z386⟩,⟨(R (R Z1357 u74 74) u89 89),Z5309,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u112 Z2274 112),(R Z6761 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3333,Z7376,Z3333,Z3333⟩⟩,⟨⟨(R Z643 u9 9),Z4389,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1532 32),Z5834,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2474 112),(R Z6908 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3512,(R (R Z7507 u21 21) u85 85),Z3512,Z3512⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4713,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6214 u74 74),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u119 (R Z2836 u115 115) 119),(R (R (R Z7116 u21 21) u85 85) u123 123),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩,⟨Z3763,(R (R Z7653 u21 21) u85 85),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4026,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1180,Z5140,Z1180,Z1180⟩,⟨(R (R (R Z2108 u9 9) u42 42) u57 57),(R Z6594 u123 123),(R (R (R Z2108 u9 9) u42 42) u57 57),(R (R (R Z2108 u9 9) u42 42) u57 57)⟩,⟨Z3157,(R Z7309 u89 89),Z3157,Z3157⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u42 42),Z4199,(R (R (R Z483 u2 2) u9 9) u42 42),(R (R (R Z483 u2 2) u9 9) u42 42)⟩,⟨(R Z1407 u89 89),Z5439,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2319,Z6787,Z2319,Z2319⟩,⟨Z3385,Z7414,Z3385,Z3385⟩⟩,⟨⟨Z676,Z4466,Z676,Z676⟩,⟨(R u32 Z1573 32),Z5956,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2628,Z6963,Z2628,Z2628⟩,⟨Z3591,Z7541,Z3591,Z3591⟩⟩,⟨⟨Z941,Z4776,Z941,Z941⟩,⟨(R Z1844 u34 34),(R (R Z6304 u21 21) u85 85),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u113 Z2936 113),(R Z7161 u123 123),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3828,(R (R Z7672 u21 21) u85 85),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z304,Z4066,Z304,Z304⟩,⟨(R u32 Z1218 32),Z5203,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2193,(R Z6684 u123 123),Z2193,Z2193⟩,⟨(R Z3208 u110 110),Z7329,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z550,Z4262,Z550,Z550⟩,⟨(R u96 Z1440 96),Z5505,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2351 48),(R Z6816 u123 123),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3432,(R Z7438 u89 89),Z3432,Z3432⟩⟩,⟨⟨Z737,Z4542,Z737,Z737⟩,⟨(R u96 Z1605 96),(R (R Z6056 u21 21) u85 85),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u49 Z2687 49),Z7009,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3649,(R (R Z7570 u21 21) u85 85),Z3649,Z3649⟩⟩,⟨⟨Z999,Z4900,Z999,Z999⟩,⟨(R u102 (R u98 Z1951 98) 102),(R (R Z6402 u21 21) u85 85),(R u102 (R u98 Z1951 98) 102),(R u102 (R u98 Z1951 98) 102)⟩,⟨(R u106 Z2991 106),(R Z7197 u74 74),(R u106 Z2991 106),(R u106 Z2991 106)⟩,⟨Z3860,(R (R Z7703 u89 89) u123 123),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z347 u67 67),Z4115,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R (R Z1279 u9 9) u57 57),(R Z5258 u100 100),(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2226,(R (R Z6736 u21 21) u85 85),Z2226,Z2226⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7348 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z613 u74 74),Z4322,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R Z1490 u21 21),Z5706,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2430 112),Z6848,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3463,Z7478,Z3463,Z3463⟩⟩,⟨⟨Z771,Z4630,Z771,Z771⟩,⟨(R u96 Z1645 96),Z6142,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u102 Z2774 102),(R Z7066 u123 123),(R u102 Z2774 102),(R u102 Z2774 102)⟩,⟨Z3697,(R Z7610 u123 123),Z3697,Z3697⟩⟩,⟨⟨Z1028,Z4979,Z1028,Z1028⟩,⟨(R Z2002 u55 55),(R (R Z6468 u21 21) u85 85),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z3092,(R (R (R Z7231 u21 21) u74 74) u85 85),Z3092,Z3092⟩,⟨Z3881,Z7770,Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3886,Z7776,(R u65 Z29 65)⟩,⟨Z1037,Z5007,Z1037,Z1037⟩,⟨(R u119 Z2013 119),(R (R Z6474 u21 21) u85 85),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R Z3100 u123 123),(R (R (R Z7237 u21 21) u74 74) u85 85),(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨Z353,Z4126,Z353,Z353⟩,⟨Z1314,Z5265,Z1314,Z1314⟩,⟨Z2237,Z6745,Z2237,Z2237⟩,⟨Z3319,Z7363,Z3319,Z3319⟩⟩,⟨⟨Z620,Z4346,Z620,Z620⟩,⟨(R Z1515 u89 89),Z5745,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2435 112),Z6858,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3489,(R Z7488 u123 123),Z3489,Z3489⟩⟩,⟨⟨Z777,Z4646,Z777,Z777⟩,⟨(R u96 Z1650 96),Z6166,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u119 Z2815 119),Z7079,(R u119 Z2815 119),(R u119 Z2815 119)⟩,⟨Z3706,(R Z7630 u123 123),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z3994,(R Z7848 u123 123),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨Z1141,Z5089,Z1141,Z1141⟩,⟨(R u48 Z2048 48),(R Z6524 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3137,(R Z7275 u74 74),Z3137,Z3137⟩⟩,⟨⟨Z401,Z4174,Z401,Z401⟩,⟨Z1364,(R Z5381 u100 100),Z1364,Z1364⟩,⟨Z2295,(R (R Z6767 u21 21) u85 85),Z2295,Z2295⟩,⟨Z3351,(R Z7390 u123 123),Z3351,Z3351⟩⟩,⟨⟨Z652,Z4422,Z652,Z652⟩,⟨(R u96 Z1547 96),Z5865,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2483 112),Z6923,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3536,(R Z7515 u89 89),Z3536,Z3536⟩⟩,⟨⟨Z894,Z4722,Z894,Z894⟩,⟨(R (R Z1791 u3 3) u51 51),(R (R Z6246 u21 21) u85 85),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R Z2865 u55 55),(R Z7125 u89 89),(R Z2865 u55 55),(R Z2865 u55 55)⟩,⟨Z3771,(R (R Z7659 u21 21) u85 85),Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z249,Z4035,Z249,Z249⟩,⟨(R u119 Z1193 119),Z5147,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u106 Z2115 106),Z6620,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3179,Z7315,Z3179,Z3179⟩⟩,⟨⟨Z522,Z4221,Z522,Z522⟩,⟨Z1413,Z5460,Z1413,Z1413⟩,⟨Z2335,(R (R Z6794 u21 21) u85 85),Z2335,Z2335⟩,⟨Z3397,(R (R (R Z7423 u21 21) u85 85) u89 89),Z3397,Z3397⟩⟩,⟨⟨Z694,Z4494,Z694,Z694⟩,⟨(R u32 Z1578 32),(R Z5986 u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6974 u21 21) u85 85),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3614,Z7547,Z3614,Z3614⟩⟩,⟨⟨Z967,Z4802,Z967,Z967⟩,⟨Z1891,Z6330,Z1891,Z1891⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7177 u74 74) u89 89),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3842,(R (R Z7679 u21 21) u85 85),Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z320,(R Z4082 u100 100),Z320,Z320⟩,⟨(R u96 Z1235 96),Z5224,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2205,(R Z6714 u74 74),Z2205,Z2205⟩,⟨(R Z3235 u55 55),(R (R Z7335 u21 21) u85 85),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R Z562 u67 67),Z4282,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1451 96),(R Z5543 u100 100),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2403 48),(R (R Z6823 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3439,Z7453,Z3439,Z3439⟩⟩,⟨⟨Z746,(R Z4558 u100 100),Z746,Z746⟩,⟨(R u32 Z1627 32),Z6080,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u119 (R u113 Z2718 113) 119),(R (R Z7042 u74 74) u89 89),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,⟨Z3660,(R (R (R Z7576 u21 21) u85 85) u123 123),Z3660,Z3660⟩⟩,⟨⟨Z1015,Z4923,Z1015,Z1015⟩,⟨(R u102 Z1960 102),(R (R (R Z6450 u21 21) u85 85) u89 89),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z3018,(R (R (R Z7203 u21 21) u74 74) u85 85),Z3018,Z3018⟩,⟨Z3866,(R Z7713 u89 89),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3974,Z7790,Z158⟩,⟨Z1041,Z5059,Z1041,Z1041⟩,⟨Z2018,(R (R Z6484 u21 21) u85 85),Z2018,Z2018⟩,⟨Z3105,(R (R (R Z7246 u74 74) u89 89) u123 123),Z3105,Z3105⟩⟩,⟨⟨Z366,Z4135,Z366,Z366⟩,⟨Z1327,(R Z5272 u100 100),Z1327,Z1327⟩,⟨(R u48 Z2247 48),(R Z6750 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3323,(R Z7368 u123 123),Z3323,Z3323⟩⟩,⟨⟨Z628,Z4363,Z628,Z628⟩,⟨Z1519,Z5751,Z1519,Z1519⟩,⟨(R u48 Z2456 48),Z6871,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3496,Z7498,Z3496,Z3496⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4686,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1654 96),(R (R (R Z6188 u21 21) u74 74) u85 85),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u119 Z2823 119),(R (R (R Z7107 u21 21) u85 85) u89 89),(R u119 Z2823 119),(R u119 Z2823 119)⟩,⟨Z3735,(R (R (R Z7636 u21 21) u85 85) u89 89),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4007,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1145 u85 85),Z5104,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u112 Z2065 112),Z6571,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3150,(R (R Z7295 u21 21) u85 85),Z3150,Z3150⟩⟩,⟨⟨(R u65 Z443 65),Z4183,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1374,Z5418,Z1374,Z1374⟩,⟨Z2308,Z6773,Z2308,Z2308⟩,⟨Z3359,(R Z7400 u89 89),Z3359,Z3359⟩⟩,⟨⟨Z665,(R Z4430 u100 100),Z665,Z665⟩,⟨(R u96 Z1557 96),Z5870,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u49 Z2500 49),Z6932,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3555,Z7531,Z3555,Z3555⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4745,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6252 u89 89),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u119 Z2870 119),Z7139,(R u119 Z2870 119),(R u119 Z2870 119)⟩,⟨Z3799,(R (R Z7664 u21 21) u85 85),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u102 Z277 102),Z4042,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u32 Z1203 32),Z5182,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2135 u97 97),Z6634,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3184,(R (R Z7320 u21 21) u85 85),Z3184,Z3184⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4234,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1420 32),(R Z5468 u100 100),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2340,Z6800,Z2340,Z2340⟩,⟨Z3418,(R (R Z7428 u21 21) u85 85),Z3418,Z3418⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4510,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R u32 Z1582 32),Z6008,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R (R (R Z2675 u100 100) u114 114) u115 115),(R (R Z6979 u21 21) u85 85),(R (R (R Z2675 u100 100) u114 114) u115 115),(R (R (R Z2675 u100 100) u114 114) u115 115)⟩,⟨Z3618,(R Z7555 u123 123),Z3618,Z3618⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4809,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R Z1896 u38 38),(R (R Z6355 u21 21) u85 85),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2976,(R Z7183 u74 74),Z2976,Z2976⟩,⟨Z3852,(R (R Z7686 u21 21) u85 85),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4098,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1242 96),Z5236,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2210,(R Z6720 u89 89),Z2210,Z2210⟩,⟨(R u119 Z3257 119),(R (R Z7340 u21 21) u85 85),(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨Z567,Z4299,Z567,Z567⟩,⟨(R u96 Z1458 96),Z5603,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2407 48),(R (R Z6828 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3451,Z7458,Z3451,Z3451⟩⟩,⟨⟨Z761,(R Z4575 u100 100),Z761,Z761⟩,⟨(R u32 Z1633 32),(R Z6102 u74 74),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2736,(R Z7050 u74 74),Z2736,Z2736⟩,⟨Z3666,(R Z7582 u89 89),Z3666,Z3666⟩⟩,⟨⟨Z1019,Z4931,Z1019,Z1019⟩,⟨(R u102 (R u98 Z1969 98) 102),(R (R Z6460 u21 21) u85 85),(R u102 (R u98 Z1969 98) 102),(R u102 (R u98 Z1969 98) 102)⟩,⟨Z3052,(R (R (R Z7215 u21 21) u74 74) u85 85),Z3052,Z3052⟩,⟨Z3874,(R (R Z7721 u89 89) u123 123),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3981,Z7803,(R (R Z162 u2 2) u3 3)⟩,⟨(R Z1119 u21 21),Z5065,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u119 Z2022 119),(R (R Z6490 u21 21) u85 85),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z3115,(R Z7262 u74 74),Z3115,Z3115⟩⟩,⟨⟨Z379,Z4146,Z379,Z379⟩,⟨(R (R Z1354 u74 74) u89 89),Z5304,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u48 Z2260 48),(R Z6756 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3327,Z7372,Z3327,Z3327⟩⟩,⟨⟨Z638,Z4374,Z638,Z638⟩,⟨(R u32 Z1523 32),(R Z5784 u100 100),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2468 48),(R Z6901 u74 74),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3505,(R (R Z7504 u21 21) u85 85),Z3505,Z3505⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4706,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1658 96),(R Z6206 u74 74),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u119 Z2833 119),(R (R Z7112 u21 21) u85 85),(R u119 Z2833 119),(R u119 Z2833 119)⟩,⟨Z3760,(R (R (R (R Z7641 u21 21) u85 85) u89 89) u123 123),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4017,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1165,Z5127,Z1165,Z1165⟩,⟨Z2083,Z6582,Z2083,Z2083⟩,⟨Z3154,(R Z7305 u123 123),Z3154,Z3154⟩⟩,⟨⟨Z471,Z4195,Z471,Z471⟩,⟨Z1385,Z5435,Z1385,Z1385⟩,⟨Z2314,(R (R Z6781 u21 21) u85 85),Z2314,Z2314⟩,⟨Z3380,Z7410,Z3380,Z3380⟩⟩,⟨⟨Z669,Z4454,Z669,Z669⟩,⟨(R u96 Z1561 96),Z5943,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u113 Z2517 113),(R (R Z6947 u21 21) u85 85),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3564,(R Z7537 u123 123),Z3564,Z3564⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4763,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R Z1840 u34 34),(R Z6288 u123 123),(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨Z2892,Z7147,Z2892,Z2892⟩,⟨Z3823,(R (R Z7668 u21 21) u85 85),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u102 Z293 102),Z4054,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u32 Z1212 32),Z5186,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u106 (R u98 Z2176 98) 106),(R Z6665 u123 123),(R u106 (R u98 Z2176 98) 106),(R u106 (R u98 Z2176 98) 106)⟩,⟨Z3202,Z7325,Z3202,Z3202⟩⟩,⟨⟨Z544,Z4250,Z544,Z544⟩,⟨(R u32 Z1430 32),Z5499,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2344 u110 110),(R Z6807 u89 89),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3427,(R (R Z7433 u21 21) u85 85),Z3427,Z3427⟩⟩,⟨⟨Z724,Z4534,Z724,Z724⟩,⟨(R u96 Z1602 96),Z6026,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R (R Z2679 u100 100) u115 115),Z7001,(R (R Z2679 u100 100) u115 115),(R (R Z2679 u100 100) u115 115)⟩,⟨Z3644,(R Z7566 u123 123),Z3644,Z3644⟩⟩,⟨⟨Z992,Z4843,Z992,Z992⟩,⟨(R u102 Z1905 102),Z6374,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u106 Z2984 106),(R (R Z7191 u74 74) u89 89),(R u106 Z2984 106),(R u106 Z2984 106)⟩,⟨Z3857,(R Z7699 u89 89),Z3857,Z3857⟩⟩⟩,⟨⟨⟨Z335,Z4110,Z335,Z335⟩,⟨Z1250,Z5250,Z1250,Z1250⟩,⟨Z2217,Z6732,Z2217,Z2217⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7345 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z600,Z4307,Z600,Z600⟩,⟨Z1485,Z5681,Z1485,Z1485⟩,⟨(R u48 Z2411 48),(R Z6833 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3458,Z7473,Z3458,Z3458⟩⟩,⟨⟨Z765,(R Z4583 u100 100),Z765,Z765⟩,⟨(R u32 Z1642 32),(R (R Z6124 u21 21) u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R Z2759 u38 38) u50 50),Z7061,(R (R Z2759 u38 38) u50 50),(R (R Z2759 u38 38) u50 50)⟩,⟨Z3683,Z7598,Z3683,Z3683⟩⟩,⟨⟨Z1024,Z4953,Z1024,Z1024⟩,⟨Z1990,(R (R Z6464 u21 21) u85 85),Z1990,Z1990⟩,⟨Z3075,(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),Z3075,Z3075⟩,⟨Z3878,(R (R Z7730 u89 89) u123 123),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z3986,Z7809,Z184⟩,⟨Z1137,Z5071,Z1137,Z1137⟩,⟨(R u48 Z2035 48),(R Z6508 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3132,(R Z7267 u74 74),Z3132,Z3132⟩⟩,⟨⟨Z389,Z4166,Z389,Z389⟩,⟨(R (R Z1358 u74 74) u89 89),Z5314,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u112 Z2275 112),(R (R Z6762 u74 74) u123 123),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3335,Z7378,Z3335,Z3335⟩⟩,⟨⟨Z647,Z4390,Z647,Z647⟩,⟨(R u32 Z1533 32),Z5853,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2475 112),(R Z6909 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3515,(R (R Z7509 u21 21) u85 85),Z3515,Z3515⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4714,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1765,(R Z6224 u74 74),Z1765,Z1765⟩,⟨(R u119 (R Z2838 u115 115) 119),(R (R Z7117 u21 21) u85 85),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩,⟨Z3764,(R (R Z7654 u21 21) u85 85),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4027,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u119 Z1181 119),Z5143,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R (R Z2109 u9 9) u57 57),Z6602,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3158,Z7311,Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u42 42),Z4202,(R (R (R Z484 u2 2) u9 9) u42 42),(R (R (R Z484 u2 2) u9 9) u42 42)⟩,⟨(R (R Z1408 u89 89) u123 123),Z5440,(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,⟨Z2320,Z6790,Z2320,Z2320⟩,⟨Z3392,Z7415,Z3392,Z3392⟩⟩,⟨⟨Z677,Z4470,Z677,Z677⟩,⟨(R u32 Z1574 32),Z5958,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2645,Z6966,Z2645,Z2645⟩,⟨Z3594,Z7543,Z3594,Z3594⟩⟩,⟨⟨(R Z958 u51 51),Z4778,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1871,Z6314,Z1871,Z1871⟩,⟨(R (R Z2942 u89 89) u123 123),Z7166,(R (R Z2942 u89 89) u123 123),(R (R Z2942 u89 89) u123 123)⟩,⟨Z3829,(R (R Z7673 u21 21) u85 85),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z308,Z4070,Z308,Z308⟩,⟨(R u32 Z1219 32),Z5209,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2200,Z6686,Z2200,Z2200⟩,⟨(R Z3210 u110 110),(R Z7330 u123 123),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z551,Z4266,Z551,Z551⟩,⟨(R u96 Z1444 96),Z5506,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2352 48),(R (R (R Z6818 u21 21) u85 85) u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3433,(R Z7439 u89 89),Z3433,Z3433⟩⟩,⟨⟨Z738,Z4543,Z738,Z738⟩,⟨(R u96 Z1606 96),Z6066,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u49 Z2698 49),Z7010,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3651,(R (R Z7571 u21 21) u85 85),Z3651,Z3651⟩⟩,⟨⟨Z1005,Z4904,Z1005,Z1005⟩,⟨(R u102 Z1953 102),(R (R Z6404 u21 21) u85 85),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R Z2994 u114 114),(R Z7199 u74 74),(R Z2994 u114 114),(R Z2994 u114 114)⟩,⟨Z3861,(R Z7705 u89 89),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z348 u67 67),Z4118,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5260,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2228,(R Z6737 u89 89),Z2228,Z2228⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7350 u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z614 u74 74),Z4326,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1502,(R Z5712 u100 100),Z1502,Z1502⟩,⟨(R u112 Z2431 112),Z6850,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3464,Z7480,Z3464,Z3464⟩⟩,⟨⟨Z772,Z4634,Z772,Z772⟩,⟨(R u96 Z1646 96),Z6146,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2775,Z7068,Z2775,Z2775⟩,⟨Z3699,Z7611,Z3699,Z3699⟩⟩,⟨⟨Z1031,Z4985,Z1031,Z1031⟩,⟨(R u119 Z2006 119),(R (R Z6470 u21 21) u85 85),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z3093,(R (R (R Z7232 u21 21) u74 74) u85 85),Z3093,Z3093⟩,⟨Z3882,Z7771,Z3882,Z3882⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36489 ok36489)
