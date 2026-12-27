import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s29973 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3514795) (lf 15570108466) (lf 286731)) (node (lf 1035927981531660455) (lf 8043681221830785957916) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 972891882211819656) (lf 9298276037806919712880) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16577896691) (lf 1125974681821200392) (lf 16577896691) (lf 16577896691))) (node (node (lf 9887652997286160605194) (lf 1134986279256350736) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 3288719401) (lf 8043591156435308150824) (lf 3288719401) (lf 3288719401)) (node (lf 22683533398) (lf 88520216100878) (lf 22683533398) (lf 22683533398)) (node (lf 9445854497302006923448) (lf 9224047654872394416142) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1252047979033067543) (lf 1117002666804314147) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 3825655861) (lf 9150548926545760272430) (lf 3825655861) (lf 3825655861)) (node (lf 8389369885) (lf 1157560355171254308) (lf 8389369885) (lf 8389369885)) (node (lf 2105585) (lf 1098960780235718678) (lf 2105585) (lf 2105585))) (node (node (lf 990895282853224602) (lf 954862087250018328) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 17114325179) (lf 9372062984415078187066) (lf 17114325179) (lf 17114325179)) (node (lf 15638257831) (lf 1157559260223012968) (lf 15638257831) (lf 15638257831)) (node (lf 3260711) (lf 8707755005684329529380) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13355786375) (lf 3457393) (lf 9076843028238220197958) (lf 13355786375)) (node (lf 92919941079177) (lf 6715371534432717832222) (lf 92919941079177) (lf 92919941079177)) (node (lf 12175328519691929477130) (lf 725164211529007112) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 139104664461493) (lf 675616914885754892) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 25839664226315) (lf 963877533110681628) (lf 25839664226315) (lf 25839664226315)) (node (lf 11879653521) (lf 9150503887250951602216) (lf 11879653521) (lf 11879653521)) (node (lf 5839052823) (lf 141297310908438) (lf 5839052823) (lf 5839052823)) (node (lf 139105067229403) (lf 1044913185855258638) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 7896026205551422750854) (lf 1135039055815114787) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16711622825) (lf 8043708256622689763380) (lf 16711622825) (lf 16711622825)) (node (lf 14967070927) (lf 1125991177113255974) (lf 14967070927) (lf 14967070927)) (node (lf 3514795) (lf 8560027925209495666714) (lf 3514795) (lf 3514795))) (node (node (lf 105014031999119) (lf 9372080980121890029592) (lf 105014031999119) (lf 105014031999119)) (node (lf 2105535) (lf 9298276015816687157320) (lf 2105535) (lf 2105535)) (node (lf 136905372803273) (lf 17248993398) (lf 136905372803273) (lf 136905372803273)) (node (lf 3391797) (lf 9076861023945032040484) (lf 3391797) (lf 3391797)))) (node (node (node (lf 110510650499207) (lf 3473785) (lf 1099008059235991626) (lf 110510650499207)) (node (lf 8560118009301034107016) (lf 7896026205547059920926) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 120960239378572) (lf 1157560353292206088) (lf 120960239378572) (lf 120960239378572)) (node (lf 140204444672243) (lf 891789696731332620) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 927828394321764486) (lf 1134993975837745182) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 134702859460773) (lf 9298239969427482083368) (lf 134702859460773) (lf 134702859460773)) (node (lf 5973401625) (lf 1157562553255018518) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672658288700) (lf 8707908115977032499214) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 32437539397643) (lf 6715371526736136437776) (lf 32437539397643) (lf 32437539397643)) (node (lf 4094124085) (lf 9150503894947532996662) (lf 4094124085) (lf 4094124085)) (node (lf 1827037) (lf 108856617779233) (lf 1827037) (lf 1827037)) (node (lf 3490065) (lf 108861986488346) (lf 3490065) (lf 3490065))) (node (node (lf 417827) (lf 6715371533333206204444) (lf 417827) (lf 417827)) (node (lf 2654284) (lf 8855401038958056620110) (lf 2654284) (lf 2654284)) (node (lf 68726792478765) (lf 8707502788712033533960) (lf 68726792478765) (lf 68726792478765)) (node (lf 3195205) (lf 9002902911963730853926) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1006739467) (lf 3539327) (lf 135256305746036) (lf 1006739467)) (node (lf 11611185293) (lf 8043699237328807100446) (lf 11611185293) (lf 11611185293)) (node (lf 5436448841) (lf 1044923633632083980) (lf 5436448841) (lf 5436448841)) (node (lf 9150697582724241866934) (lf 1062926485121744908) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7674638256168252850316) (lf 1116988373152940067) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 93694038668630720082395158) (lf 9298140892434703007788) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6376087579) (lf 1157559254988521498) (lf 6376087579) (lf 6376087579)) (node (lf 14093889002893308837950) (lf 747680004871340054) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 120407194820755) (lf 9150666003643397701648) (lf 120407194820755) (lf 120407194820755)) (node (lf 12684992669) (lf 9371846811632964010042) (lf 12684992669) (lf 12684992669)) (node (lf 23757406242) (lf 1318986) (lf 23757406242) (lf 23757406242)) (node (lf 3326235) (lf 7305658340891777351716) (lf 3326235) (lf 3326235))) (node (node (lf 1026919682631073957) (lf 954862087518453788) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 8486430125394151096454) (lf 1144052858045317244) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 139104127393965) (lf 1062924286098292744) (lf 139104127393965) (lf 139104127393965)) (node (lf 3359055) (lf 137450094542886) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597573) (lf 3228003) (lf 16375513138) (lf 1597573)) (node (lf 1384489) (lf 9298077833243826683932) (lf 1384489) (lf 1384489)) (node (lf 1044953874766045320) (lf 88519813898248) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 2007157) (lf 129751499767816) (lf 2007157) (lf 2007157))) (node (node (lf 112710479126669) (lf 116558433378328) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288702993) (lf 7896026211044618059816) (lf 3288702993) (lf 3288702993)) (node (lf 134155184308437) (lf 1062938032275816462) (lf 134155184308437) (lf 134155184308437)) (node (lf 69827377979483) (lf 6125057700878335901710) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 118207768879251) (lf 1135019264605519907) (lf 118207768879251) (lf 118207768879251)) (node (lf 8120639541) (lf 9298276001523035996206) (lf 8120639541) (lf 8120639541)) (node (lf 14832853149) (lf 91270270238758) (lf 14832853149) (lf 14832853149)) (node (lf 3219847) (lf 127553416003606) (lf 3219847) (lf 3219847))) (node (node (lf 17044242358287) (lf 8043618169236979400728) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819226783) (lf 9371864833728054919240) (lf 12819226783) (lf 12819226783)) (node (lf 1908841) (lf 1157562558757945448) (lf 1908841) (lf 1908841)) (node (lf 3457321) (lf 9224263839749136498724) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11208417415) (lf 3178869) (lf 9224434995226674561094) (lf 11208417415)) (node (lf 101716168335497) (lf 8043537107742221467678) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928820162635) (lf 88519813251080) (lf 59928820162635) (lf 59928820162635)) (node (lf 9298276040563618382004) (lf 738667308058443788) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 43433863553039) (lf 756691601501478942) (lf 43433863553039) (lf 43433863553039)) (node (lf 11289668611578937106466) (lf 8855364989270316662824) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 135804250415303) (lf 1044923634303172630) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144052860663513306) (lf 1107963581577969678) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 5972893719) (lf 7379382255796850196496) (lf 5972893719) (lf 5972893719)) (node (lf 67624193450011) (lf 1144030865665278004) (lf 67624193450011) (lf 67624193450011)) (node (lf 17114587351) (lf 17247584306) (lf 17114587351) (lf 17114587351)) (node (lf 3211529) (lf 747682203894595610) (lf 3211529) (lf 3211529))) (node (node (lf 8191210140627843072142) (lf 6715326497336932417564) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 2105533) (lf 1117009269511618636) (lf 2105533) (lf 2105533)) (node (lf 9150666052579048063176) (lf 1157562559563251828) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3359035) (lf 137449960325156) (lf 3359035) (lf 3359035)))) (node (node (node (lf 110511187370117) (lf 3219847) (lf 16509747274) (lf 110511187370117)) (node (lf 1425580) (lf 7527109338470707314718) (lf 1425580) (lf 1425580)) (node (lf 1062970472298815628) (lf 725162012774154252) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 140204444672183) (lf 9395650572) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1187857) (lf 810742494416699427) (lf 1187857) (lf 1187857)) (node (lf 134152768102564) (lf 9372080988917983051816) (lf 134152768102564) (lf 134152768102564)) (node (lf 14564384969) (lf 1157516374034399258) (lf 14564384969) (lf 14564384969)) (node (lf 139105067245789) (lf 9224434964440348983310) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 50029859659787) (lf 954862086713147408) (lf 50029859659787) (lf 50029859659787)) (node (lf 4094074909) (lf 1117009268035223606) (lf 4094074909) (lf 4094074909)) (node (lf 1826977) (lf 1062958374515998790) (lf 1826977) (lf 1826977)) (node (lf 3277077) (lf 1062934181703139354) (lf 3277077) (lf 3277077))) (node (node (lf 1315079681179164706) (lf 9297915703657241051164) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 179226167279687) (lf 9150566958536455831630) (lf 179226167279687) (lf 179226167279687)) (node (lf 62129722466349) (lf 675614715862499336) (lf 62129722466349) (lf 62129722466349)) (node (lf 3342661) (lf 1062940778772906022) (lf 3342661) (lf 3342661)))) (node (node (node (lf 5033287691) (lf 756683904920084496) (lf 5033287691) (lf 5033287691)) (node (lf 15906218125) (lf 8855419026968287068190) (lf 15906218125) (lf 15906218125)) (node (lf 5436416017) (lf 17248124940) (lf 5436416017) (lf 5436416017)) (node (lf 66528440393833) (lf 1125976880844455948) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10335994003) (lf 116561320247348) (lf 10335994003) (lf 10335994003)) (node (lf 135802102669479) (lf 7896026214343152943150) (lf 135802102669479) (lf 135802102669479)) (node (lf 67626072629275) (lf 1125988427864424474) (lf 67626072629275) (lf 67626072629275)) (node (lf 1153061709118619838) (lf 82468338548758) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 981871590655615122) (lf 7379400274593406222360) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4228341807) (lf 9298086856935755857978) (lf 4228341807) (lf 4228341807)) (node (lf 1990887) (lf 135247849668641) (lf 1990887) (lf 1990887)) (node (lf 3490077) (lf 91270471270436) (lf 3490077) (lf 3490077))) (node (node (lf 1368103) (lf 7379517370382741323804) (lf 1368103) (lf 1368103)) (node (lf 5436416071) (lf 9371927891819419615318) (lf 5436416071) (lf 5436416071)) (node (lf 1135039063399170220) (lf 1125974681821003784) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3277139) (lf 1044943972181000242) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 106662426886276) (lf 3211625) (lf 1062958370958950470) (lf 106662426886276)) (node (lf 57727112241189) (lf 8855419025868775440412) (lf 57727112241189) (lf 57727112241189)) (node (lf 58829040082955) (lf 134151224172660) (lf 58829040082955) (lf 58829040082955)) (node (lf 136905641320629) (lf 9076897037348888281096) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 774704907479523460) (lf 711654505380560924) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7583703057) (lf 9297996775047603634216) (lf 7583703057) (lf 7583703057)) (node (lf 16376365269) (lf 1157559254183215118) (lf 16376365269) (lf 16376365269)) (node (lf 68727731871803) (lf 9076536752677232869390) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 118208171532435) (lf 1080977167783411747) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416639157) (lf 8043618184630142189620) (lf 12416639157) (lf 12416639157)) (node (lf 14832738461) (lf 1062940782329954342) (lf 14832738461) (lf 14832738461)) (node (lf 3285391) (lf 134150485868566) (lf 3285391) (lf 3285391))) (node (node (lf 52231030431771) (lf 8855355973274968883224) (lf 52231030431771) (lf 52231030431771)) (node (lf 516153) (lf 9150548940839411433544) (lf 516153) (lf 516153)) (node (lf 66527500509225) (lf 1157559260491448428) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457325) (lf 1098968476817113124) (lf 3457325) (lf 3457325)))) (node (node (node (lf 22541666230281) (lf 3211639) (lf 9076897071433748742214) (lf 22541666230281)) (node (lf 128104984289445) (lf 7895990176750040891422) (lf 128104984289445) (lf 128104984289445)) (node (lf 59929625469003) (lf 74775448338440) (lf 59929625469003) (lf 59929625469003)) (node (lf 2023543) (lf 747674507313201164) (lf 2023543) (lf 2023543))) (node (node (lf 43433863667727) (lf 878304192522305566) (lf 43433863667727) (lf 43433863667727)) (node (lf 1482805) (lf 1144030864859971624) (lf 1482805) (lf 1482805)) (node (lf 1108007568621101254) (lf 10805755926) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 1144052310303523002) (lf 108861181181966) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 828750302635278472) (lf 6862891436130552741904) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16845873339) (lf 9298276004821570879540) (lf 16845873339) (lf 16845873339)) (node (lf 17114587295) (lf 141303082745906) (lf 17114587295) (lf 17114587295)) (node (lf 3178765) (lf 9002758790178584969242) (lf 3178765) (lf 3178765))) (node (node (lf 270361) (lf 7600770212876601507868) (lf 270361) (lf 270361)) (node (lf 1450145) (lf 9298140910026889052236) (lf 1450145) (lf 1450145)) (node (lf 9150666052579047833768) (lf 630578719588712456) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3375425) (lf 1062940778772709414) (lf 3375425) (lf 3375425)))) (node (node (node (lf 110512261177481) (lf 3416479) (lf 1126035154961088586) (lf 110512261177481)) (node (lf 59926403915789) (lf 8855274911780210950174) (lf 59926403915789) (lf 59926403915789)) (node (lf 122609439662223) (lf 738678858970333196) (lf 122609439662223) (lf 122609439662223)) (node (lf 135805995245751) (lf 891789696999931916) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 82208726765350394861289480) (lf 981879282806915107) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 31339772796951) (lf 7527172396562072010796) (lf 31339772796951) (lf 31339772796951)) (node (lf 16711885001) (lf 88521021407258) (lf 16711885001) (lf 16711885001)) (node (lf 9445872513899808129212) (lf 7305649325995941199894) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10404368998033204142090) (lf 9150404794865009737744) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 8389107741) (lf 9298122883533751631926) (lf 8389107741) (lf 8389107741)) (node (lf 1810593) (lf 1107994370789785670) (lf 1810593) (lf 1810593)) (node (lf 3277079) (lf 1125984577425850394) (lf 3277079) (lf 3277079))) (node (node (lf 125905692598437) (lf 8043555121041219354652) (lf 125905692598437) (lf 125905692598437)) (node (lf 113812943986823) (lf 1117010369560117334) (lf 113812943986823) (lf 113812943986823)) (node (lf 13429788191944845393964) (lf 738665110645800968) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3293511) (lf 1125991174495617062) (lf 3293511) (lf 3293511)))) (node (node (node (lf 15944059559947) (lf 819734300642795536) (lf 15944059559947) (lf 15944059559947)) (node (lf 11879702695) (lf 9150666011339979096094) (lf 11879702695) (lf 11879702695)) (node (lf 16174948559) (lf 1157562552583929868) (lf 16174948559) (lf 16174948559)) (node (lf 136905775554793) (lf 9224434963340837355532) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 18522472472) (lf 927841584031383587) (lf 18522472472) (lf 18522472472)) (node (lf 135802505322647) (lf 7896107279136445759534) (lf 135802505322647) (lf 135802505322647)) (node (lf 122060556427418) (lf 891802896977936420) (lf 122060556427418) (lf 122060556427418)) (node (lf 2105473) (lf 1098960780235522070) (lf 2105473) (lf 2105473))) (node (node (lf 1286173) (lf 7379409281792660979736) (lf 1286173) (lf 1286173)) (node (lf 4228309023) (lf 9298122885732774887482) (lf 4228309023) (lf 4228309023)) (node (lf 16443580645) (lf 137447141359649) (lf 16443580645) (lf 16443580645)) (node (lf 3178789) (lf 90164919943204) (lf 3178789) (lf 3178789))) (node (node (lf 1324087979945549858) (lf 7527109337371195686940) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 57729259986953) (lf 9298276023513268551766) (lf 57729259986953) (lf 57729259986953)) (node (lf 13577380161131920359472) (lf 108860778528776) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3424599) (lf 1126008766681628722) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 90169349832837) (lf 3285391) (lf 1126008766681661510) (lf 90169349832837)) (node (lf 89464347826477860678582280) (lf 9298239962830412316700) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 58829979607051) (lf 725157614459142152) (lf 58829979607051) (lf 58829979607051)) (node (lf 139104933028053) (lf 639588117866725388) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 918828892453707908) (lf 878304192388087836) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16174686383) (lf 7896107275837910876200) (lf 16174686383) (lf 16174686383)) (node (lf 5973401623) (lf 738678859641421846) (lf 5973401623) (lf 5973401623)) (node (lf 67627146502203) (lf 9002758783581515202574) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 7895918115861830975622) (lf 131955623329827) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622761) (lf 9150503893848021368884) (lf 12416622761) (lf 12416622761)) (node (lf 8523604055) (lf 1098969579348983846) (lf 8523604055) (lf 8523604055)) (node (lf 3350935) (lf 6125057707475405668378) (lf 3350935) (lf 3350935))) (node (node (lf 86441664369572614550765582) (lf 9150566928849641881624) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564861) (lf 9298140907827865796680) (lf 1564861) (lf 1564861)) (node (lf 128108608430249) (lf 1157562559026380908) (lf 128108608430249) (lf 128108608430249)) (node (lf 3195187) (lf 9003056033251550101540) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1188972293469110281) (lf 3375481) (lf 1099005860212703306) (lf 1188972293469110281)) (node (lf 128105521160329) (lf 954862087652671518) (lf 128105521160329) (lf 128105521160329)) (node (lf 100344827939109294114947084) (lf 1157554855733985288) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826975031351) (lf 8707610877302113878028) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 113810124972175) (lf 981871586225446942) (lf 113810124972175) (lf 113810124972175)) (node (lf 7852171315) (lf 8855419032465845207080) (lf 7852171315) (lf 7852171315)) (node (lf 9076798002144061472918) (lf 1107967979624341526) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727732019261) (lf 9530064910) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1269787) (lf 6862900443329807499280) (lf 1269787) (lf 1269787)) (node (lf 138001528610971) (lf 8855337975369133785142) (lf 138001528610971) (lf 138001528610971)) (node (lf 761937) (lf 141303619682354) (lf 761937) (lf 761937)) (node (lf 3211535) (lf 10335174682) (lf 3211535) (lf 3211535))) (node (node (lf 1319065) (lf 8855148809891132719132) (lf 1319065) (lf 1319065)) (node (lf 1630403) (lf 9298276018015710412876) (lf 1630403) (lf 1630403)) (node (lf 8255266891) (lf 639585917232857096) (lf 8255266891) (lf 8255266891)) (node (lf 3506497) (lf 891803990651093030) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7379454313395251101828) (lf 3539325) (lf 9076897090125446414440) (lf 7379454313395251101828)) (node (lf 11879686309) (lf 7600959365160463040542) (lf 11879686309) (lf 11879686309)) (node (lf 999913480378695822) (lf 88520081686540) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 135805189939383) (lf 9002902897670079692812) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 79724190736521) (lf 810743593928343587) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424633258023) (lf 9298077842039919706156) (lf 65424633258023) (lf 65424633258023)) (node (lf 6241869899) (lf 1157554856941944858) (lf 6241869899) (lf 6241869899)) (node (lf 69827243728959) (lf 90170020102166) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 102815008792731) (lf 8043681215233716191248) (lf 102815008792731) (lf 102815008792731)) (node (lf 16980091067) (lf 9298239977124063477814) (lf 16980091067) (lf 16980091067)) (node (lf 2105553) (lf 127554154201162) (lf 2105553) (lf 2105553)) (node (lf 3490073) (lf 9224434971037418749978) (lf 3490073) (lf 3490073))) (node (node (lf 99517413499013) (lf 7379481341585722294300) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023109831) (lf 1135039061720793200) (lf 127008023109831) (lf 127008023109831)) (node (lf 139104396091565) (lf 91268592222216) (lf 139104396091565) (lf 139104396091565)) (node (lf 3244363) (lf 9076861025044543668262) (lf 3244363) (lf 3244363)))) (node (node (node (lf 24740957921293) (lf 116557896507408) (lf 24740957921293) (lf 24740957921293)) (node (lf 11745419407) (lf 8855220874082240544808) (lf 11745419407) (lf 11745419407)) (node (lf 14027432081) (lf 738678859104550926) (lf 14027432081) (lf 14027432081)) (node (lf 136905641238745) (lf 675618014397382670) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 47830836387863) (lf 1135007169977434147) (lf 47830836387863) (lf 47830836387863)) (node (lf 1107989974287310998) (lf 7896134300734210031662) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8389369947) (lf 1062939682818326564) (lf 8389369947) (lf 8389369947)) (node (lf 1056881) (lf 108861718052886) (lf 1056881) (lf 1056881))) (node (node (lf 85837127663781805736280076) (lf 7379454317788934766616) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8523341855) (lf 9298140900131284402234) (lf 8523341855) (lf 8523341855)) (node (lf 16443547813) (lf 1062977066213671016) (lf 16443547813) (lf 16443547813)) (node (lf 3309861) (lf 1098968476816916516) (lf 3309861) (lf 3309861))) (node (node (lf 127005338443943) (lf 8855274910680699322396) (lf 127005338443943) (lf 127005338443943)) (node (lf 128107668906183) (lf 9298239996915272777818) (lf 128107668906183) (lf 128107668906183)) (node (lf 1153054011597586608) (lf 1062924286098489352) (lf 1153054011597586608) (lf 1153054011597586608)) (node (lf 3408225) (lf 134148203823154) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 17314365450) (lf 3539297) (lf 1099005860212703282) (lf 17314365450)) (node (lf 1035923583082487942) (lf 9371846795140289593372) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1044949476249747592) (lf 9372063014101892137072) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16846332147) (lf 127552476479496) (lf 16846332147) (lf 16846332147))) (node (node (lf 9887797121271134789642) (lf 783709901133471768) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 3288719377) (lf 9297969753449839362088) (lf 3288719377) (lf 3288719377)) (node (lf 2768982) (lf 78073983221774) (lf 2768982) (lf 2768982)) (node (lf 9445854496202495295672) (lf 693632411296284686) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1252047979033116695) (lf 927853678659469347) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 3825655833) (lf 9371909855430677545006) (lf 3825655833) (lf 3825655833)) (node (lf 14832853205) (lf 91270270042150) (lf 14832853205) (lf 14832853205)) (node (lf 3162371) (lf 1107967979624677398) (lf 3162371) (lf 3162371))) (node (node (lf 8117414157133615939724) (lf 7379517368183718068248) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819292335) (lf 9372080998813587701818) (lf 12819292335) (lf 12819292335)) (node (lf 16577781959) (lf 1108013062487457896) (lf 16577781959) (lf 16577781959)) (node (lf 3309863) (lf 108862657576996) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10134610055) (lf 3482023) (lf 129755660517446) (lf 10134610055)) (node (lf 128104447402149) (lf 6862945487022662680606) (lf 128104447402149) (lf 128104447402149)) (node (lf 12175328519692063694858) (lf 738678858701897736) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 139104664330421) (lf 8707538819708075819020) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 43431850270731) (lf 981891931620196380) (lf 43431850270731) (lf 43431850270731)) (node (lf 16174686377) (lf 9298077839840896450600) (lf 16174686377) (lf 16174686377)) (node (lf 7986667543) (lf 891801246972297238) (lf 7986667543) (lf 7986667543)) (node (lf 139105067229371) (lf 1062927584633176078) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 1253401) (lf 1144046255204073507) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 1080980470881976372) (lf 16711622809) (lf 16711622809)) (node (lf 17114587355) (lf 1157562554328760358) (lf 17114587355) (lf 17114587355)) (node (lf 3547567) (lf 8707601877799440515098) (lf 3547567) (lf 3547567))) (node (node (lf 122606218043535) (lf 6198817663272125448220) (lf 122606218043535) (lf 122606218043535)) (node (lf 1548473) (lf 9372062992111659581512) (lf 1548473) (lf 1548473)) (node (lf 136905372803241) (lf 16778535034) (lf 136905372803241) (lf 136905372803241)) (node (lf 3359031) (lf 9224434976534976888868) (lf 3359031) (lf 3359031)))) (node (node (node (lf 110512261111943) (lf 3506553) (lf 1108015258624950346) (lf 110512261111943)) (node (lf 12550791341) (lf 8043600158137004769310) (lf 12550791341) (lf 12550791341)) (node (lf 129756332400780) (lf 1125988426656464904) (lf 129756332400780) (lf 129756332400780)) (node (lf 136905775538359) (lf 76970780409868) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 927837190414786694) (lf 783718697226534947) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 103366442524836) (lf 9372026945722454507560) (lf 103366442524836) (lf 103366442524836)) (node (lf 8120901705) (lf 738678859909857306) (lf 8120901705) (lf 8120901705)) (node (lf 114852675792889672121417788) (lf 127552879132686) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 50029725442059) (lf 7895963147455695224848) (lf 50029725442059) (lf 50029725442059)) (node (lf 4094124077) (lf 7896134305132256542774) (lf 4094124077) (lf 4094124077)) (node (lf 1827033) (lf 108862456283206) (lf 1827033) (lf 1827033)) (node (lf 3522833) (lf 9076689881661633511450) (lf 3522833) (lf 3522833))) (node (node (lf 1351717) (lf 6862945485923151052828) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 9150548944137946316878) (lf 1630279) (lf 1630279)) (node (lf 59930564993069) (lf 78074452492296) (lf 59930564993069) (lf 59930564993069)) (node (lf 3227973) (lf 9076689888258703278118) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1812045835) (lf 684626310546522128) (lf 1812045835) (lf 1812045835)) (node (lf 15906218149) (lf 9371864810638310735902) (lf 15906218149) (lf 15906218149)) (node (lf 7583965261) (lf 1157552656979132428) (lf 7583965261) (lf 7583965261)) (node (lf 9372063017957162926262) (lf 9395847180) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 7674638256168252850312) (lf 1135002771930857507) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 93696104730989123407855654) (lf 9372026947921477763116) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8255135819) (lf 1107970178647597082) (lf 8255135819) (lf 8255135819)) (node (lf 140204578889951) (lf 747680006481952790) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 120409073901723) (lf 9298275985030361579536) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980091053) (lf 8043699252721969889338) (lf 16980091053) (lf 16980091053)) (node (lf 1892581) (lf 2105418) (lf 1892581) (lf 1892581)) (node (lf 3375389) (lf 747687703063347236) (lf 3375389) (lf 3375389))) (node (node (lf 1026915284316102788) (lf 8043591149838238384156) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8486466154191170060422) (lf 8855419057754612645974) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1135039063399366860) (lf 9127215112) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3162451) (lf 9076897053841562697766) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1204359) (lf 3260771) (lf 16509747250) (lf 1204359)) (node (lf 26940786663461) (lf 9371864809538799108124) (lf 26940786663461) (lf 26940786663461)) (node (lf 58829174317131) (lf 88520082333708) (lf 58829174317131) (lf 58829174317131)) (node (lf 68727597867061) (lf 134149546344456) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 112711552868493) (lf 1080947480969109528) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703085) (lf 8855256902879259574312) (lf 7583703085) (lf 7583703085)) (node (lf 14765719765) (lf 10805690382) (lf 14765719765) (lf 14765719765)) (node (lf 69827377979451) (lf 738668407570071566) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 100615985504407) (lf 1144026463994478627) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825541145) (lf 9372062977818008420398) (lf 3825541145) (lf 3825541145)) (node (lf 14832804045) (lf 141298384846886) (lf 14832804045) (lf 14832804045)) (node (lf 3227907) (lf 9076843001849941131286) (lf 3227907) (lf 3227907))) (node (node (lf 34636696870935) (lf 954873082366459928) (lf 34636696870935) (lf 34636696870935)) (node (lf 17114325167) (lf 1080980472224153672) (lf 17114325167) (lf 17114325167)) (node (lf 66528037642313) (lf 15839010924) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522857) (lf 1044925280483360804) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13355901063) (lf 3277173) (lf 134153707094086) (lf 13355901063)) (node (lf 128105521160359) (lf 6862963501421172195358) (lf 128105521160359) (lf 128105521160359)) (node (lf 6241755211) (lf 891801246032773128) (lf 6241755211) (lf 6241755211)) (node (lf 9150688575524852891828) (lf 7305649320498383061004) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 25840603750411) (lf 783713199668355102) (lf 25840603750411) (lf 25840603750411)) (node (lf 1378131176279400482) (lf 9150512894450206359592) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 119311441649815) (lf 1157552657650221078) (lf 119311441649815) (lf 119311441649815)) (node (lf 1144052860663513274) (lf 1125977980355887118) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 84628054252200188107210760) (lf 7526956208386795044880) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 67623924949019) (lf 8855419039062914973748) (lf 67623924949019) (lf 67623924949019)) (node (lf 14967038111) (lf 127554154201138) (lf 14967038111) (lf 14967038111)) (node (lf 3293449) (lf 747682205505208346) (lf 3293449) (lf 3293449))) (node (node (lf 1318945) (lf 6862900449926877265948) (lf 1318945) (lf 1318945)) (node (lf 1515697) (lf 1135023668021133388) (lf 1515697) (lf 1515697)) (node (lf 9150666052579048063144) (lf 1157562559697469558) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3506491) (lf 9224471005331995918372) (lf 3506491) (lf 3506491)))) (node (node (node (lf 110512261111941) (lf 3244411) (lf 16778215498) (lf 110512261111941)) (node (lf 1523884) (lf 954865386187603998) (lf 1523884) (lf 1523884)) (node (lf 1695823) (lf 1157507577001721868) (lf 1695823) (lf 1695823)) (node (lf 136905775440055) (lf 1098955282677383180) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 9346855575561) (lf 819749693805658147) (lf 9346855575561) (lf 9346855575561)) (node (lf 134153036538020) (lf 7527082324569524437036) (lf 134153036538020) (lf 134153036538020)) (node (lf 16711885015) (lf 88521021210650) (lf 16711885015) (lf 16711885015)) (node (lf 139105067245757) (lf 134149948997646) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 50031738740763) (lf 7379517363785671557136) (lf 50031738740763) (lf 50031738740763)) (node (lf 8389107765) (lf 1144030865799495734) (lf 8389107765) (lf 8389107765)) (node (lf 1810649) (lf 13288874054) (lf 1810649) (lf 1810649)) (node (lf 3293461) (lf 10335371290) (lf 3293461) (lf 3293461))) (node (node (lf 1315079681447600162) (lf 9371702679952213475356) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 179226167328839) (lf 9298140911126400680014) (lf 179226167328839) (lf 179226167328839)) (node (lf 68726792233005) (lf 9076473698983914684424) (lf 68726792233005) (lf 68726792233005)) (node (lf 3162439) (lf 11140677670) (lf 3162439) (lf 3162439)))) (node (node (node (lf 5033385995) (lf 774698303698001936) (lf 5033385995) (lf 5033385995)) (node (lf 130303739076749) (lf 9150566932148176764958) (lf 130303739076749) (lf 130303739076749)) (node (lf 7583965201) (lf 1107974028415385612) (lf 7583965201) (lf 7583965201)) (node (lf 113643749955258445950812216) (lf 129751768203276) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 3557007385) (lf 963877534721294388) (lf 3557007385) (lf 3557007385)) (node (lf 135802102669463) (lf 9150404811357684154414) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825608357357895706) (lf 747687708901818404) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445881521099733975230) (lf 1044917583901769750) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 981886983952629915) (lf 8043483061248158040088) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228341791) (lf 9371873833230728282170) (lf 4228341791) (lf 4228341791)) (node (lf 1892547) (lf 135250735710282) (lf 1892547) (lf 1892547)) (node (lf 3359007) (lf 9002758795676143108132) (lf 3359007) (lf 3359007))) (node (node (lf 30239724216359) (lf 7896026204447548293148) (lf 30239724216359) (lf 30239724216359)) (node (lf 5973286983) (lf 9150666042126304673878) (lf 5973286983) (lf 5973286983)) (node (lf 1135037413527748780) (lf 891787497976676360) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3293523) (lf 1062958370958917682) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 9463472261) (lf 3309929) (lf 13288161350) (lf 9463472261)) (node (lf 57727112241161) (lf 9150566931048665137180) (lf 57727112241161) (lf 57727112241161)) (node (lf 58829979639883) (lf 141303753916449) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104664576213) (lf 9224479997138087886856) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 918820095555379332) (lf 878288799225069596) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11879702701) (lf 9371783751342576058408) (lf 11879702701) (lf 11879702701)) (node (lf 134155184308437) (lf 1157560353694859278) (lf 134155184308437) (lf 134155184308437)) (node (lf 69827243630683) (lf 9224110705267177717774) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 118209782145171) (lf 1135020364117164067) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639145) (lf 954873084245508148) (lf 12416639145) (lf 12416639145)) (node (lf 6376087639) (lf 1157554857747251238) (lf 6376087639) (lf 6376087639)) (node (lf 3293443) (lf 135249997512726) (lf 3293443) (lf 3293443))) (node (node (lf 86441664234464075638292494) (lf 9298077831044803428376) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 516145) (lf 9298122893429356281928) (lf 516145) (lf 516145)) (node (lf 1621357445551554600) (lf 1108015261510713452) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3506477) (lf 1107975676206071844) (lf 3506477) (lf 3506477)))) (node (node (node (lf 40133852274697) (lf 3252619) (lf 9224471024023693590598) (lf 40133852274697)) (node (lf 101716168319113) (lf 8043564129339985739806) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928551710733) (lf 1044923633363648520) (lf 59928551710733) (lf 59928551710733)) (node (lf 69827109511255) (lf 7305658327697637818380) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 9961593105863934074890) (lf 900827138461597726) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 4094074931) (lf 8855401018067335692328) (lf 4094074931) (lf 4094074931)) (node (lf 999917878962077846) (lf 17248206870) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 2072701) (lf 9002902898769591320590) (lf 2072701) (lf 2072701))) (node (node (lf 972878685320454294) (lf 7379400270195359711248) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 138001394393243) (lf 8043618185729653817398) (lf 138001394393243) (lf 138001394393243)) (node (lf 778333) (lf 1318962) (lf 778333) (lf 778333)) (node (lf 3244301) (lf 84667361804314) (lf 3244301) (lf 3244301))) (node (node (lf 270353) (lf 954849992890368028) (lf 270353) (lf 270353)) (node (lf 2105521) (lf 9150666036628746534988) (lf 2105521) (lf 2105521)) (node (lf 9150666052578913616040) (lf 8559919828922833928200) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3408193) (lf 11140481062) (lf 3408193) (lf 3408193)))) (node (node (node (lf 110512261243017) (lf 3441021) (lf 129757942218856) (lf 110512261243017)) (node (lf 11068316686594672459788) (lf 9150422816960100646942) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 122059751022790) (lf 1157515273583230988) (lf 122059751022790) (lf 122059751022790)) (node (lf 140204310323415) (lf 8560181039900245147660) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 82209907429036952849072140) (lf 1080958476085461027) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 34638307680295) (lf 7896125292435443646508) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564270233) (lf 141297579540506) (lf 14564270233) (lf 14564270233)) (node (lf 9445872510601273245884) (lf 738672807227195414) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10404369013426366930954) (lf 8043618164838932889616) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12685107381) (lf 9150566945342316298294) (lf 12685107381) (lf 12685107381)) (node (lf 1777873) (lf 1157560357452955718) (lf 1777873) (lf 1777873)) (node (lf 3293463) (lf 8707908122574102265882) (lf 3293463) (lf 3293463))) (node (node (lf 99517145063557) (lf 9297933718055750565916) (lf 99517145063557) (lf 99517145063557)) (node (lf 127008023060679) (lf 1080983771564343386) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104396091621) (lf 9002749773083725561864) (lf 139104396091621) (lf 139104396091621)) (node (lf 3342663) (lf 8707908129171172032550) (lf 3342663) (lf 3342663)))) (node (node (node (lf 42332338626571) (lf 900799095143424016) (lf 42332338626571) (lf 42332338626571)) (node (lf 11879702671) (lf 9298239963929923944478) (lf 11879702671) (lf 11879702671)) (node (lf 14027448465) (lf 725162012908371982) (lf 14027448465) (lf 14027448465)) (node (lf 136905775554777) (lf 137448349712396) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 18522472476) (lf 963877534855512118) (lf 18522472476) (lf 18522472476)) (node (lf 135801968320663) (lf 8855337970971087274030) (lf 135801968320663) (lf 135801968320663)) (node (lf 1126021967399051418) (lf 90170758610980) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 1056895) (lf 891795194558070806) (lf 1056895) (lf 1056895))) (node (node (lf 1946378253) (lf 7526983234382605828120) (lf 1946378253) (lf 1946378253)) (node (lf 8523341879) (lf 9371909862027747311674) (lf 8523341879) (lf 8523341879)) (node (lf 15638241445) (lf 137449758998602) (lf 15638241445) (lf 15638241445)) (node (lf 3195173) (lf 1044925280483164196) (lf 3195173) (lf 3195173))) (node (node (lf 1324087980348203042) (lf 954865386053386268) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 7047094345) (lf 9372062999808240975958) (lf 7047094345) (lf 7047094345)) (node (lf 111225898279994892218925104) (lf 9002902895471056437256) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3391835) (lf 127550328750130) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 9597689991) (lf 3375473) (lf 8707908146763358076998) (lf 9597689991)) (node (lf 89464347826477860678565896) (lf 9298275991627431346204) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12175328519692063703115) (lf 1157503178686709768) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 139104933028021) (lf 78074720927756) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7527046286980976582788) (lf 900805692213190684) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11879686313) (lf 8043681228427855724584) (lf 11879686313) (lf 11879686313)) (node (lf 6376054855) (lf 747686058896179222) (lf 6376054855) (lf 6376054855)) (node (lf 13946297033705294348346) (lf 9076545759876487626766) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 7896026205551489900690) (lf 1080981565829988387) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12416622745) (lf 9298077846437966217268) (lf 12416622745) (lf 12416622745)) (node (lf 8523604047) (lf 1157559255793827878) (lf 8523604047) (lf 8523604047)) (node (lf 3416479) (lf 738675004639838234) (lf 3416479) (lf 3416479))) (node (node (lf 87421577519247) (lf 9298239960631389061144) (lf 87421577519247) (lf 87421577519247)) (node (lf 1564857) (lf 9371927884122838220872) (lf 1564857) (lf 1564857)) (node (lf 132506789388489) (lf 16375881844) (lf 132506789388489) (lf 132506789388489)) (node (lf 3277107) (lf 9076843009546522525732) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1188989886728896521) (lf 3408249) (lf 1108013059601662026) (lf 1188989886728896521)) (node (lf 6789194545579406164104) (lf 8043591150937750011934) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 130306155323533) (lf 10805641224) (lf 130306155323533) (lf 130306155323533)) (node (lf 1684415537923154006) (lf 91268860657676) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 113811198713999) (lf 981891931754414110) (lf 113811198713999) (lf 113811198713999)) (node (lf 7852171301) (lf 9150566937645734903848) (lf 7852171301) (lf 7852171301)) (node (lf 1108007568553853078) (lf 1107967980363235350) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727329366109) (lf 1098956382189207566) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 17044376608779) (lf 7379409277394614468624) (lf 17044376608779) (lf 17044376608779)) (node (lf 16845856923) (lf 9150485880549023481910) (lf 16845856923) (lf 16845856923)) (node (lf 1056857) (lf 141303753916466) (lf 1056857) (lf 1056857)) (node (lf 3244303) (lf 1098962979258777626) (lf 3244303) (lf 3244303))) (node (node (lf 1319057) (lf 9150296715071022415900) (lf 1319057) (lf 1319057)) (node (lf 21743894600) (lf 9372062994310682837068) (lf 21743894600) (lf 21743894600)) (node (lf 1941613) (lf 7305550239107557474312) (lf 1941613) (lf 1941613)) (node (lf 3522881) (lf 8560181054193896308774) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7379454317793297612932) (lf 3359103) (lf 134156257230956) (lf 7379454317793297612932)) (node (lf 11879686285) (lf 7896107270340352737310) (lf 11879686285) (lf 11879686285)) (node (lf 122059683840142) (lf 891801246301208588) (lf 122059683840142) (lf 122059683840142)) (node (lf 9372063017957968363734) (lf 9076689873965052117004) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 97316511015053) (lf 819750793317302307) (lf 97316511015053) (lf 97316511015053)) (node (lf 65424633258007) (lf 9371864818334892130348) (lf 65424633258007) (lf 65424633258007)) (node (lf 6241869851) (lf 10805788698) (lf 6241869851) (lf 6241869851)) (node (lf 14093889002893577470014) (lf 9002749780780306956310) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 120407194837147) (lf 7896125277042280857616) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685058221) (lf 8043681238323460374586) (lf 12685058221) (lf 12685058221)) (node (lf 1712289) (lf 127552006717514) (lf 1712289) (lf 1712289)) (node (lf 3244315) (lf 134150754304026) (lf 3244315) (lf 3244315))) (node (node (lf 125906229502117) (lf 6862999529118679597084) (lf 125906229502117) (lf 125906229502117)) (node (lf 127007486173319) (lf 1144046260975550576) (lf 127007486173319) (lf 127007486173319)) (node (lf 132507057627309) (lf 891787497708077064) (lf 132507057627309) (lf 132507057627309)) (node (lf 3293515) (lf 9224434977634488516646) (lf 3293515) (lf 3293515)))) (node (node (node (lf 42333143965709) (lf 963849490866135056) (lf 42333143965709) (lf 42333143965709)) (node (lf 12819226767) (lf 9150368779262130241576) (lf 12819226767) (lf 12819226767)) (node (lf 16174948553) (lf 747686058359308302) (lf 16174948553) (lf 16174948553)) (node (lf 136905641238713) (lf 8559964868217642598414) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 47832447000599) (lf 981891933633462330) (lf 47832447000599) (lf 47832447000599)) (node (lf 1107986675685179542) (lf 8855364992568851546158) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 6241869853) (lf 1157554857613033508) (lf 6241869853) (lf 6241869853)) (node (lf 2105599) (lf 1044917583901966358) (lf 2105599) (lf 2105599))) (node (node (lf 103914386186381) (lf 8043537104443686584344) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325111) (lf 9371927876426256826426) (lf 12819325111) (lf 12819325111)) (node (lf 1099008067021611172) (lf 1157554862176436328) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3326245) (lf 1107975676205875236) (lf 3326245) (lf 3326245))) (node (node (lf 127005875314855) (lf 9150422815860589019164) (lf 127005875314855) (lf 127005875314855)) (node (lf 128106595147913) (lf 9298276025712291807322) (lf 128106595147913) (lf 128106595147913)) (node (lf 1153054011597390000) (lf 9127411720) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 3440993) (lf 135247849668658) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 1106053) (lf 3162467) (lf 15838576690) (lf 1106053)) (node (lf 1035927981128999046) (lf 954875281658183708) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1044953874296258696) (lf 9372081028500401651824) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16846348531) (lf 9003056017858387312648) (lf 16846348531) (lf 16846348531))) (node (node (lf 95117487743109) (lf 810731499300347928) (lf 95117487743109) (lf 95117487743109)) (node (lf 7583703087) (lf 7379517376979811090472) (lf 7583703087) (lf 7583703087)) (node (lf 2768986) (lf 1044923633766301710) (lf 2768986) (lf 2768986)) (node (lf 2056315) (lf 8559982882616152113166) (lf 2056315) (lf 2056315))) (node (node (lf 87421443301523) (lf 1080976068271767587) (lf 87421443301523) (lf 87421443301523)) (node (lf 8120639543) (lf 9150666020136072118318) (lf 8120639543) (lf 8120639543)) (node (lf 14832853197) (lf 141298384650278) (lf 14832853197) (lf 14832853197)) (node (lf 3187075) (lf 1125982378402594838) (lf 3187075) (lf 3187075))) (node (node (lf 990895282853224588) (lf 7527091320773662916632) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819292319) (lf 8855355999663247949896) (lf 12819292319) (lf 12819292319)) (node (lf 16577781927) (lf 1157560359734657128) (lf 16577781927) (lf 16577781927)) (node (lf 3326247) (lf 9002902910864219226148) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208351879) (lf 3506545) (lf 9003074066341757288518) (lf 11208351879)) (node (lf 97318121824393) (lf 7379454321087469649950) (lf 97318121824393) (lf 97318121824393)) (node (lf 1679437) (lf 747686057956655112) (lf 1679437) (lf 1679437)) (node (lf 9298276040563618513108) (lf 693631311784656908) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 25840603766799) (lf 1080949679992365084) (lf 25840603766799) (lf 25840603766799)) (node (lf 16174686353) (lf 9371864816135868874792) (lf 16174686353) (lf 16174686353)) (node (lf 65426780905495) (lf 1157533965952270358) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204578660539) (lf 9529868302) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1677910025) (lf 1144052852273938467) (lf 1677910025) (lf 1677910025)) (node (lf 1531963) (lf 1117009267901005876) (lf 1531963) (lf 1531963)) (node (lf 14967070879) (lf 108862456250418) (lf 14967070879) (lf 14967070879)) (node (lf 3383707) (lf 90170288537626) (lf 3383707) (lf 3383707))) (node (node (lf 8191210140627843104918) (lf 6346391615862070296604) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1548465) (lf 9372081006510169096264) (lf 1548465) (lf 1548465)) (node (lf 132506789159081) (lf 17249026170) (lf 132506789159081) (lf 132506789159081)) (node (lf 3408183) (lf 134151425392676) (lf 3408183) (lf 3408183)))) (node (node (node (lf 84122371432581) (lf 3539321) (lf 1126029657402867786) (lf 84122371432581)) (node (lf 12483674284) (lf 9150404802561591132190) (lf 12483674284) (lf 12483674284)) (node (lf 1062970472298815628) (lf 1157562552315494408) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 140204444672231) (lf 1044912086343630860) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 927837191354318991) (lf 1080956277062172707) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1098981675520925860) (lf 9298275998224501112872) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5973286937) (lf 1157515274522755098) (lf 5973286937) (lf 5973286937)) (node (lf 114852675792886373586534460) (lf 129751902421006) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 50031738724379) (lf 7379481334988652527632) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124061) (lf 8855364996966898057270) (lf 4094124061) (lf 4094124061)) (node (lf 1827025) (lf 108860308799558) (lf 1827025) (lf 1827025)) (node (lf 3178773) (lf 9224263834251578359834) (lf 3178773) (lf 3178773))) (node (node (lf 29140078370853) (lf 7379454319987958022172) (lf 29140078370853) (lf 29140078370853)) (node (lf 1468220762757857351) (lf 9298122896727891165262) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 68727060930637) (lf 675614714251886600) (lf 68727060930637) (lf 68727060930637)) (node (lf 3260741) (lf 9224263840848648126502) (lf 3260741) (lf 3260741)))) (node (node (node (lf 5033271307) (lf 702640709056036880) (lf 5033271307) (lf 5033271307)) (node (lf 12684992653) (lf 981901277603250206) (lf 12684992653) (lf 12684992653)) (node (lf 5436448785) (lf 1157554856002420748) (lf 5436448785) (lf 5436448785)) (node (lf 9372058511608756486326) (lf 1098955282677579788) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 7674638256168252833928) (lf 819754091852234787) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 93696104730989123407757334) (lf 9372080991117006307372) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6107521051) (lf 1107970179386490906) (lf 6107521051) (lf 6107521051)) (node (lf 140204578889919) (lf 91269531746326) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 120409073868947) (lf 5829873772398985314328) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564735) (lf 9371864826031473524794) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 134151224066122) (lf 1990885) (lf 1990885)) (node (lf 3391773) (lf 8560036937906308562980) (lf 3391773) (lf 3391773))) (node (node (lf 1026919682362613892) (lf 8855247889082935050268) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8486466157489704943750) (lf 9150566962934502342742) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1135039063399366828) (lf 1098953083654127624) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3195219) (lf 9224480013630762303526) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1597575) (lf 3309923) (lf 16778215474) (lf 1597575)) (node (lf 31338833174565) (lf 981901277469032476) (lf 31338833174565) (lf 31338833174565)) (node (lf 58829979623499) (lf 17247584289) (lf 58829979623499) (lf 58829979623499)) (node (lf 204517216788532) (lf 135249057988616) (lf 204517216788532) (lf 204517216788532))) (node (node (lf 95118293049477) (lf 1116976278524944408) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288670225) (lf 9150404808059149271080) (lf 3288670225) (lf 3288670225)) (node (lf 134155184308437) (lf 17248141326) (lf 134155184308437) (lf 134155184308437)) (node (lf 68727732002907) (lf 738668409180684302) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 118209782161559) (lf 963883575726948387) (lf 118209782161559) (lf 118209782161559)) (node (lf 8120639529) (lf 9372080992216517935150) (lf 8120639529) (lf 8120639529)) (node (lf 14832803997) (lf 1044926383820439590) (lf 14832803997) (lf 14832803997)) (node (lf 3252619) (lf 129752439291926) (lf 3252619) (lf 3252619))) (node (node (lf 34636696870927) (lf 7896107267041817853976) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325151) (lf 1117009269243183176) (lf 17114325151) (lf 17114325151)) (node (lf 66528037642281) (lf 17248911468) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375405) (lf 1062939679261278244) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13356032135) (lf 3309941) (lf 135253218738246) (lf 13356032135)) (node (lf 128104447402121) (lf 8043555122140730982430) (lf 128104447402121) (lf 128104447402121)) (node (lf 7315497035) (lf 74771757015048) (lf 7315497035) (lf 7315497035)) (node (lf 9298262528114529304756) (lf 738667309669056524) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 43432789794827) (lf 810734797835231262) (lf 43432789794827) (lf 43432789794827)) (node (lf 1378133375302656034) (lf 1117009267095699496) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 135804653068487) (lf 1062938032812687382) (lf 135804653068487) (lf 135804653068487)) (node (lf 1144052860663316666) (lf 891790796511559694) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 101715094462601) (lf 7895891089861657165840) (lf 101715094462601) (lf 101715094462601)) (node (lf 11585104751533025091610) (lf 9150566944242804670516) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 17114587343) (lf 141302814277682) (lf 17114587343) (lf 17114587343)) (node (lf 3326217) (lf 8707610884998695272474) (lf 3326217) (lf 3326217))) (node (node (lf 270367) (lf 7379409283991684235292) (lf 270367) (lf 270367)) (node (lf 1515681) (lf 1144030867275890764) (lf 1515681) (lf 1515681)) (node (lf 8855486620552901755048) (lf 630578717978099720) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3522875) (lf 891803990382493734) (lf 3522875) (lf 3522875)))) (node (node (node (lf 92919001391241) (lf 3375485) (lf 1108019656671526986) (lf 92919001391241)) (node (lf 1523886) (lf 7896044219945569435678) (lf 1523886) (lf 1523886)) (node (lf 43435743043599) (lf 725164211797442572) (lf 43435743043599) (lf 43435743043599)) (node (lf 136905775308983) (lf 1107962482066341900) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 26939175837705) (lf 918828887084204067) (lf 26939175837705) (lf 26939175837705)) (node (lf 1098981675520925860) (lf 8855247897879028072492) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16711885013) (lf 141297579343898) (lf 16711885013) (lf 16711885013)) (node (lf 9445872513900345131196) (lf 137448483930126) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 50031738707979) (lf 7527091316375616405520) (lf 50031738707979) (lf 50031738707979)) (node (lf 4094009373) (lf 8855401025763917086774) (lf 4094009373) (lf 4094009373)) (node (lf 1810641) (lf 17248600134) (lf 1810641) (lf 1810641)) (node (lf 3326229) (lf 1098962979258974234) (lf 3326229) (lf 3326229))) (node (node (lf 99517413531813) (lf 6862963500321660567580) (lf 99517413531813) (lf 99517413531813)) (node (lf 118211393167559) (lf 9371927887421373104206) (lf 118211393167559) (lf 118211393167559)) (node (lf 13429788193594314408012) (lf 738665109035188232) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3211591) (lf 1098969576328740902) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9814001127880497659915) (lf 783705503086960656) (lf 9814001127880497659915) (lf 9814001127880497659915)) (node (lf 8707709976289488437388) (lf 9298140884738121613342) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448525) (lf 1157560353560641548) (lf 14027448525) (lf 14027448525)) (node (lf 113643749955258445145505848) (lf 9003074034455920082956) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 151736094523416) (lf 1080962874132037667) (lf 151736094523416) (lf 151736094523416)) (node (lf 105015642742935) (lf 8043618181331607306286) (lf 105015642742935) (lf 105015642742935)) (node (lf 138003542139035) (lf 90170758414372) (lf 138003542139035) (lf 138003542139035)) (node (lf 1153061709118423230) (lf 1062931982679687190) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 981886983818403986) (lf 6198817661073102192664) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8523341883) (lf 981901279482298426) (lf 8523341883) (lf 8523341883)) (node (lf 133056343867586) (lf 135248588226634) (lf 133056343867586) (lf 133056343867586)) (node (lf 3490079) (lf 9076545771971115532324) (lf 3490079) (lf 3490079))) (node (node (lf 10846928735012546469922) (lf 8043600157037493141532) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 7047028807) (lf 9298239994716249522262) (lf 7047028807) (lf 7047028807)) (node (lf 62129722695729) (lf 8560181037701221892104) (lf 62129722695729) (lf 62129722695729)) (node (lf 3342675) (lf 13288128562) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 11074084997) (lf 3178861) (lf 1098987168514785350) (lf 11074084997)) (node (lf 57727112224777) (lf 9298140883638609985564) (lf 57727112224777) (lf 57727112224777)) (node (lf 50033081278475) (lf 141304022384673) (lf 50033081278475) (lf 50033081278475)) (node (lf 139104664576181) (lf 5682236762817187397644) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 918828891648401540) (lf 774704900767768604) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879702697) (lf 7600959370658021179432) (lf 11879702697) (lf 11879702697)) (node (lf 1761367) (lf 1125988427059118094) (lf 1761367) (lf 1761367)) (node (lf 69827243630651) (lf 747675608435441678) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 118209782210711) (lf 1144027563506122787) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639129) (lf 954875283268796468) (lf 12416639129) (lf 12416639129)) (node (lf 8523604059) (lf 11141390374) (lf 8523604059) (lf 8523604059)) (node (lf 3318163) (lf 137449020801046) (lf 3318163) (lf 3318163))) (node (node (lf 86441664369572614550798358) (lf 9371864807339775852568) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 499761) (lf 9371909869724328706120) (lf 499761) (lf 499761)) (node (lf 1621361843598065704) (lf 1157560360003092588) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3522861) (lf 1125990074983989284) (lf 3522861) (lf 3522861)))) (node (node (node (lf 40134926016521) (lf 3277175) (lf 1062977062656868426) (lf 40134926016521)) (node (lf 128105521160357) (lf 6862999530218191224862) (lf 128105521160357) (lf 128105521160357)) (node (lf 7315529805) (lf 1157552656710696968) (lf 7315529805) (lf 7315529805)) (node (lf 69827109511223) (lf 747674508923813900) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 9961593105864873598986) (lf 927828389891694622) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 3557187621) (lf 9150548923247225389096) (lf 3557187621) (lf 3557187621)) (node (lf 1108007568621101206) (lf 1098966829831716886) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 68727732084845) (lf 1044913185855455246) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 7969822190145161576584) (lf 8043483056850111528976) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819325083) (lf 9297996782744185028662) (lf 12819325083) (lf 12819325083)) (node (lf 778329) (lf 2105394) (lf 778329) (lf 778329)) (node (lf 3293453) (lf 1044919782925025306) (lf 3293453) (lf 3293453))) (node (node (lf 1319071) (lf 7895918118056491204636) (lf 1319071) (lf 1319071)) (node (lf 2105505) (lf 9298239989218691383372) (lf 2105505) (lf 2105505)) (node (lf 8255283307) (lf 76974940848136) (lf 8255283307) (lf 8255283307)) (node (lf 3440961) (lf 1098969576328544294) (lf 3440961) (lf 3440961)))) (node (node (node (lf 6198790635083801870468) (lf 3473789) (lf 9003074085033454960744) (lf 6198790635083801870468)) (node (lf 11068532865974057410572) (lf 9297996769550045495326) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 114363102445710) (lf 747686058225090572) (lf 114363102445710) (lf 114363102445710)) (node (lf 140204310323383) (lf 8707754992490189996044) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 82209907429036952849072136) (lf 1135001672419213347) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 34638307680279) (lf 8043699245025388494892) (lf 34638307680279) (lf 34638307680279)) (node (lf 16711884953) (lf 1157552657918656538) (lf 16711884953) (lf 16711884953)) (node (lf 2089087) (lf 8560027923010472411158) (lf 2089087) (lf 2089087))) (node (node (lf 10404369013426501148682) (lf 7600959357463881646096) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12685107373) (lf 9298140897932261146678) (lf 12685107373) (lf 12685107373)) (node (lf 2105561) (lf 1126008769299300422) (lf 2105561) (lf 2105561)) (node (lf 3326231) (lf 127553684439066) (lf 3326231) (lf 3326231))) (node (node (lf 125906229469349) (lf 9371720694350722990108) (lf 125906229469349) (lf 125906229469349)) (node (lf 118210990497927) (lf 1117012568583372890) (lf 118210990497927) (lf 118210990497927)) (node (lf 132507057823949) (lf 9076536749378697986056) (lf 132507057823949) (lf 132507057823949)) (node (lf 3162443) (lf 129753513033766) (lf 3162443) (lf 3162443)))) (node (node (node (lf 42333143932939) (lf 918813493921341456) (lf 42333143932939) (lf 42333143932939)) (node (lf 97318524477583) (lf 7379481348182792060968) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432137) (lf 1157507577135939598) (lf 14027432137) (lf 14027432137)) (node (lf 136905775554745) (lf 5682272792713718054926) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1237015) (lf 1080963973643681827) (lf 1237015) (lf 1237015)) (node (lf 855785096552431766) (lf 9150485876150976970798) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1126021967399051418) (lf 141298250629156) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 1056893) (lf 8560181045397803286550) (lf 1056893) (lf 1056893))) (node (node (lf 4093878299) (lf 8043492068447412797464) (lf 4093878299) (lf 4093878299)) (node (lf 4228243487) (lf 8855419042361449857082) (lf 4228243487) (lf 4228243487)) (node (lf 16443613413) (lf 137447611514954) (lf 16443613413) (lf 16443613413)) (node (lf 3227941) (lf 1062939679261081636) (lf 3227941) (lf 3227941))) (node (node (lf 100617059377319) (lf 7896044218846057807900) (lf 100617059377319) (lf 100617059377319)) (node (lf 7047028745) (lf 9372081014206750490710) (lf 7047028745) (lf 7047028745)) (node (lf 132507057856689) (lf 9076689871766028861448) (lf 132507057856689) (lf 132507057856689)) (node (lf 3318163) (lf 129749620441138) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 10134560903) (lf 3408241) (lf 127556637229126) (lf 10134560903)) (node (lf 97318121824421) (lf 9372062967922403770396) (lf 97318121824421) (lf 97318121824421)) (node (lf 12175256455500821782538) (lf 725162012505718792) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 136905641074869) (lf 6051207673089068548108) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1171471) (lf 900827138327379996) (lf 1171471) (lf 1171471)) (node (lf 11879686289) (lf 9298059825442386935848) (lf 11879686289) (lf 11879686289)) (node (lf 6376054807) (lf 1157516373765963798) (lf 6376054807) (lf 6376054807)) (node (lf 140204713140467) (lf 891790796242960398) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 7896026202252887867526) (lf 1135024766928781398) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16711622837) (lf 9371864822732938641460) (lf 16711622837) (lf 16711622837)) (node (lf 8523603999) (lf 1107976778603741222) (lf 8523603999) (lf 8523603999)) (node (lf 3449251) (lf 7305649328194964455450) (lf 3449251) (lf 3449251))) (node (node (lf 105014032031895) (lf 9372026936926361485336) (lf 105014032031895) (lf 105014032031895)) (node (lf 1564849) (lf 9298239987019668127816) (lf 1564849) (lf 1564849)) (node (lf 136904835899561) (lf 17248977012) (lf 136904835899561) (lf 136904835899561)) (node (lf 3309875) (lf 129753378816036) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1188989886728962057) (lf 3424633) (lf 1126027458379579466) (lf 1188989886728962057)) (node (lf 8560118009301034123428) (lf 6863008537417445982238) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 130306960629901) (lf 17248092168) (lf 130306960629901) (lf 130306960629901)) (node (lf 1684412239320891446) (lf 9002758782482003574796) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 113811198828687) (lf 1080950779503992862) (lf 113811198828687) (lf 113811198828687)) (node (lf 93091568025198314593337380) (lf 9298140890235679752232) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5973401673) (lf 1157560354231730198) (lf 5973401673) (lf 5973401673)) (node (lf 114852675792889672658419804) (lf 1107963581578166286) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 32437673631771) (lf 7895918111459421437968) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126004373065261210) (lf 954875283403014198) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 729121) (lf 137449758998578) (lf 729121) (lf 729121)) (node (lf 3440913) (lf 891797393581326362) (lf 3440913) (lf 3440913))) (node (node (lf 303139) (lf 9297870667660967264284) (lf 303139) (lf 303139)) (node (lf 21743894600) (lf 9372081008709192351820) (lf 21743894600) (lf 21743894600)) (node (lf 68727060930667) (lf 639585918843469832) (lf 68727060930667) (lf 68727060930667)) (node (lf 3547567) (lf 8707755006783841157158) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7379454317793767399558) (lf 3383707) (lf 135255768875116) (lf 7379454317793767399558)) (node (lf 15906250925) (lf 8043681222930297585694) (lf 15906250925) (lf 15906250925)) (node (lf 7583965263) (lf 88520081883148) (lf 7583965263) (lf 7583965263)) (node (lf 9372063017957968363702) (lf 9224263826554996965388) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 97316511015049) (lf 927837185984806947) (lf 97316511015049) (lf 97316511015049)) (node (lf 34638307581975) (lf 1144030865128407084) (lf 34638307581975) (lf 34638307581975)) (node (lf 6376087627) (lf 17248239642) (lf 6376087627) (lf 6376087627)) (node (lf 115457138711704186634616894) (lf 9076536757075279380502) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 102814874558611) (lf 9298077826646756917264) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685058205) (lf 9150485882748046737466) (lf 12685058205) (lf 12685058205)) (node (lf 9445732885817342951584) (lf 141302814277706) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3277083) (lf 135250265948186) (lf 3277083) (lf 3277083))) (node (node (lf 125905692565637) (lf 7379508363183486566428) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486466157489772093634) (lf 1135043459767304312) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 139104127590605) (lf 74771757154312) (lf 139104127590605) (lf 139104127590605)) (node (lf 3342667) (lf 134151559610406) (lf 3342667) (lf 3342667)))) (node (node (node (lf 42334217707533) (lf 1080943082922598416) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015105872015) (lf 7379508369780556333096) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027399313) (lf 88520215904270) (lf 14027399313) (lf 14027399313)) (node (lf 9445854497302812360888) (lf 8707538820807587446798) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 47832447049751) (lf 918844288233209928) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 9150512897748741242926) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369933) (lf 17248321572) (lf 8389369933) (lf 8389369933)) (node (lf 2105597) (lf 1062931982679883798) (lf 2105597) (lf 2105597))) (node (node (lf 121508719730843) (lf 9297915701458217795608) (lf 121508719730843) (lf 121508719730843)) (node (lf 12819325103) (lf 9298239979323086733370) (lf 12819325103) (lf 12819325103)) (node (lf 16577798375) (lf 15570575464) (lf 16577798375) (lf 16577798375)) (node (lf 3162407) (lf 891802891139465252) (lf 3162407) (lf 3162407))) (node (node (lf 127004935774343) (lf 9297996768450533867548) (lf 127004935774343) (lf 127004935774343)) (node (lf 128107132035209) (lf 9372063002007264231514) (lf 128107132035209) (lf 128107132035209)) (node (lf 1153054011328954544) (lf 1098953083654324232) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3473761) (lf 137447141359666) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 1204357) (lf 3195235) (lf 1126029657402867762) (lf 1204357)) (node (lf 1035927981531652230) (lf 8043699236229295472668) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8560262142083443769480) (lf 9372081032898448162936) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 137455464251635) (lf 9076842994153359736840) (lf 137455464251635) (lf 137455464251635))) (node (node (lf 95118293082253) (lf 900803493189935128) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288703017) (lf 7600878305864728363048) (lf 3288703017) (lf 3288703017)) (node (lf 22683533398) (lf 1157552657113350158) (lf 22683533398) (lf 22683533398)) (node (lf 69827377979499) (lf 84671925010446) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 100615582834835) (lf 1117004865827602467) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825639449) (lf 9372026949020989390894) (lf 3825639449) (lf 3825639449)) (node (lf 16980353243) (lf 891803996489564198) (lf 16980353243) (lf 16980353243)) (node (lf 3195139) (lf 8707908120375079010326) (lf 3195139) (lf 3195139))) (node (node (lf 1302559) (lf 7896026202248525037592) (lf 1302559) (lf 1302559)) (node (lf 17114325175) (lf 9298077857433082495048) (lf 17114325175) (lf 17114325175)) (node (lf 15503777959) (lf 1126027460996972648) (lf 15503777959) (lf 15503777959)) (node (lf 3424553) (lf 9076689887159191650340) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13355835527) (lf 3539313) (lf 9076861042636729712710) (lf 13355835527)) (node (lf 128104984289447) (lf 7895963155152276619294) (lf 128104984289447) (lf 128104984289447)) (node (lf 5436448843) (lf 1157516372826439688) (lf 5436448843) (lf 5436448843)) (node (lf 9298276040563618513076) (lf 693631313395269644) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 43432789811215) (lf 1134992876326117404) (lf 43432789811215) (lf 43432789811215)) (node (lf 32439284441139) (lf 7896134297435675148328) (lf 32439284441139) (lf 32439284441139)) (node (lf 103367511432038939215052822) (lf 88520752971798) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 138005018534075) (lf 1098956382189010958) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 3825410071) (lf 5829855753602429288464) (lf 3825410071) (lf 3825410071)) (node (lf 33539064487963) (lf 1135023666410520628) (lf 33539064487963) (lf 33539064487963)) (node (lf 14967038159) (lf 10805133362) (lf 14967038159) (lf 14967038159)) (node (lf 3178761) (lf 9224110711864247484442) (lf 3178761) (lf 3178761))) (node (node (lf 8191210140627843104910) (lf 6641539521041959993372) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1548449) (lf 963886882180743244) (lf 1548449) (lf 1548449)) (node (lf 136904835670185) (lf 1157560360539963508) (lf 136904835670185) (lf 136904835670185)) (node (lf 3522871) (lf 135250937036836) (lf 3522871) (lf 3522871)))) (node (node (node (lf 92918464454789) (lf 3187075) (lf 16375513162) (lf 92918464454789)) (node (lf 12483674284) (lf 7379535385880762466334) (lf 12483674284) (lf 12483674284)) (node (lf 129757137707148) (lf 725157614727577612) (lf 129757137707148) (lf 129757137707148)) (node (lf 140204444672215) (lf 1062926485121548300) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 927837191354310790) (lf 1116985074618007587) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 134153036562613) (lf 9372062974519473537064) (lf 134153036562613) (lf 134153036562613)) (node (lf 8120901657) (lf 747686059164614682) (lf 8120901657) (lf 8120901657)) (node (lf 139105067245805) (lf 9003074035555431710734) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 32437673615371) (lf 7895990169053459496976) (lf 32437673615371) (lf 32437673615371)) (node (lf 8389107771) (lf 9150512902146787754038) (lf 8389107771) (lf 8389107771)) (node (lf 2105567) (lf 1044943976006484038) (lf 2105567) (lf 2105567)) (node (lf 3195157) (lf 1044919782925221914) (lf 3195157) (lf 3195157))) (node (node (lf 1315075283132653602) (lf 8043537106642709839900) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 179225630408775) (lf 9371909873022863589454) (lf 179225630408775) (lf 179225630408775)) (node (lf 68727060930605) (lf 7305586267904576503816) (lf 68727060930605) (lf 68727060930605)) (node (lf 3293509) (lf 1044926379994988582) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1812062219) (lf 711647908310794256) (lf 1812062219) (lf 1812062219)) (node (lf 15906349229) (lf 8043744273325080887326) (lf 15906349229) (lf 15906349229)) (node (lf 7583965257) (lf 10805673996) (lf 7583965257) (lf 7583965257)) (node (lf 2039929) (lf 1107962482066538508) (lf 2039929) (lf 2039929))) (node (node (lf 10403111059) (lf 927840484519739427) (lf 10403111059) (lf 10403111059)) (node (lf 101717107859607) (lf 7379508373079091216430) (lf 101717107859607) (lf 101717107859607)) (node (lf 8255135771) (lf 1157560354500165658) (lf 8255135771) (lf 8255135771)) (node (lf 140204578693311) (lf 891795194289471510) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 837756402579759250) (lf 6862891440528599253016) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4228341815) (lf 8043708259921224646714) (lf 4228341815) (lf 4228341815)) (node (lf 1876163) (lf 141303619682378) (lf 1876163) (lf 1876163)) (node (lf 3473693) (lf 8707610890496253411364) (lf 3473693) (lf 3473693))) (node (node (lf 1026919682631049348) (lf 6863008536317934354460) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1646665) (lf 9298140915524447191126) (lf 1646665) (lf 1646665)) (node (lf 1080994217999302828) (lf 1107960283043086344) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3227987) (lf 108856617779250) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1597587) (lf 3342691) (lf 1044943972181033030) (lf 1597587)) (node (lf 22542605918217) (lf 1144030864054665244) (lf 22542605918217) (lf 22542605918217)) (node (lf 50032947060747) (lf 141303082745889) (lf 50032947060747) (lf 50032947060747)) (node (lf 204517485223988) (lf 137448081276936) (lf 204517485223988) (lf 204517485223988))) (node (node (lf 112710479093893) (lf 1134990677302861848) (lf 112710479093893) (lf 112710479093893)) (node (lf 7583703081) (lf 8043618178033072422952) (lf 7583703081) (lf 7583703081)) (node (lf 16376332501) (lf 1098966829294845966) (lf 16376332501) (lf 16376332501)) (node (lf 68727732002875) (lf 90169483231246) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 100615985488019) (lf 981897981551394894) (lf 100615985488019) (lf 100615985488019)) (node (lf 8120639513) (lf 954863188640710708) (lf 8120639513) (lf 8120639513)) (node (lf 16980353229) (lf 1157552658723962918) (lf 16980353229) (lf 16980353229)) (node (lf 3260675) (lf 9224434968838395494422) (lf 3260675) (lf 3260675))) (node (node (lf 52228882915343) (lf 954875281389748248) (lf 52228882915343) (lf 52228882915343)) (node (lf 516157) (lf 8855401035659521736776) (lf 516157) (lf 516157)) (node (lf 62129453998121) (lf 1099008062255956076) (lf 62129453998121) (lf 62129453998121)) (node (lf 3391789) (lf 11006459940) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1122313) (lf 3342709) (lf 137452242026566) (lf 1122313)) (node (lf 97318121808009) (lf 7379481342685233922078) (lf 97318121808009) (lf 97318121808009)) (node (lf 5167996941) (lf 88519813447688) (lf 5167996941) (lf 5167996941)) (node (lf 9298276040562678857908) (lf 90169349013516) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 43433863536651) (lf 819741997224189982) (lf 43433863536651) (lf 43433863536651)) (node (lf 1378133375436873762) (lf 1135023665605214248) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 135804116066455) (lf 1157554856673509398) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135045111048782010) (lf 8560181040999756775438) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 119307280507017) (lf 5829873768000938803216) (lf 119307280507017) (lf 119307280507017)) (node (lf 12685107355) (lf 9298239976024551850036) (lf 12685107355) (lf 12685107355)) (node (lf 14966972575) (lf 129753177489458) (lf 14966972575) (lf 14966972575)) (node (lf 3490059) (lf 91269800181786) (lf 3490059) (lf 3490059))) (node (node (lf 270365) (lf 7526983236581629083676) (lf 270365) (lf 270365)) (node (lf 2105529) (lf 8855419052257054507084) (lf 2105529) (lf 2105529)) (node (lf 9150634525732254580904) (lf 7305541231908302716936) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3350935) (lf 91264431570982) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110511187435657) (lf 3391869) (lf 1126034055449444426) (lf 110511187435657)) (node (lf 1417261) (lf 8043618172535514284062) (lf 1417261) (lf 1417261)) (node (lf 12322848423588720590862) (lf 1157509776025010188) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 140204310421719) (lf 1125976880844259340) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 44533509398537) (lf 927836086473162787) (lf 44533509398537) (lf 44533509398537)) (node (lf 1499191) (lf 8043618180232095678508) (lf 1499191) (lf 1499191)) (node (lf 14564368537) (lf 891801247240732698) (lf 14564368537) (lf 14564368537)) (node (lf 9445872513900345000124) (lf 738672805616582678) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10404224882845128286218) (lf 7896026197850478526480) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 8389107757) (lf 9150548930943806783542) (lf 8389107757) (lf 8389107757)) (node (lf 2105565) (lf 1098987171535028294) (lf 2105565) (lf 2105565)) (node (lf 3211543) (lf 1107970178647932954) (lf 3211543) (lf 3211543))) (node (node (lf 95119098552453) (lf 7527046286976412385308) (lf 95119098552453) (lf 95119098552453)) (node (lf 127007486189767) (lf 9372062995410194464846) (lf 127007486189767) (lf 127007486189767)) (node (lf 13429788193594314407980) (lf 7305649318299359805448) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3260743) (lf 1107976775717699622) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1155085) (lf 810727101253836816) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 9371927861033094037534) (lf 1433647) (lf 1433647)) (node (lf 14027448521) (lf 1125988426924900364) (lf 14027448521) (lf 14027448521)) (node (lf 113643749955257345633878072) (lf 9076861010750892507148) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 18522275864) (lf 1135006070465789987) (lf 18522275864) (lf 18522275864)) (node (lf 135802505322663) (lf 7600959373956556062766) (lf 135802505322663) (lf 135802505322663)) (node (lf 137453853442267) (lf 141298250432548) (lf 137453853442267) (lf 137453853442267)) (node (lf 1153061708849987774) (lf 10066739222) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 981886983952621714) (lf 6862900447727854010392) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4228309039) (lf 8043744288718243676218) (lf 4228309039) (lf 4228309039)) (node (lf 15906709733) (lf 141303753916490) (lf 15906709733) (lf 15906709733)) (node (lf 3522847) (lf 9224119724561060380708) (lf 3522847) (lf 3522847))) (node (node (lf 1324083581899038754) (lf 7379535384781250838556) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 4899528713) (lf 9372026971011221946454) (lf 4899528713) (lf 4899528713)) (node (lf 13577380161132188794928) (lf 8707754990291166740488) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3359063) (lf 1107994367903711282) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 11074117765) (lf 3244397) (lf 1107994367903744070) (lf 11074117765)) (node (lf 89462576903014139050622984) (lf 9371927859933582409756) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 58829174300683) (lf 725156514947497992) (lf 58829174300683) (lf 58829174300683)) (node (lf 134706483601589) (lf 639588116256112652) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 918828892453732493) (lf 783712100156727324) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879702673) (lf 954873083440201768) (lf 11879702673) (lf 11879702673)) (node (lf 5973401671) (lf 725164212468531222) (lf 5973401671) (lf 5973401671)) (node (lf 69827243499579) (lf 91268994875406) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 6715326495144419672198) (lf 119860995244067) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16711622839) (lf 8855355988668131672116) (lf 16711622839) (lf 16711622839)) (node (lf 6376087583) (lf 17248337958) (lf 6376087583) (lf 6376087583)) (node (lf 3326211) (lf 9224470997635414523926) (lf 3326211) (lf 3326211))) (node (node (lf 86441664369572614550798350) (lf 8855419023669752184856) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 96718788214909369626001440) (lf 8855419050058031251528) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 136905372803303) (lf 1126029660020228204) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162419) (lf 8707908128071660404772) (lf 3162419) (lf 3162419)))) (node (node (node (lf 40134926082057) (lf 3309943) (lf 15570108490) (lf 40134926082057)) (node (lf 128104447385737) (lf 7379508364282998194206) (lf 128104447385737) (lf 128104447385737)) (node (lf 7315496973) (lf 1062938031873163272) (lf 7315496973) (lf 7315496973)) (node (lf 66528440148023) (lf 8560036924712169029644) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 96216999387271) (lf 963857187447529502) (lf 96216999387271) (lf 96216999387271)) (node (lf 64324987412517) (lf 9298122875837170237480) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108004270018969750) (lf 1157559254720086038) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 68727732019293) (lf 1062927584633372686) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 972878685320454280) (lf 9371648630159615164432) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16845889723) (lf 7896107283534492270646) (lf 16845889723) (lf 16845889723)) (node (lf 761945) (lf 134151224066098) (lf 761945) (lf 761945)) (node (lf 3326221) (lf 1062934181702942746) (lf 3326221) (lf 3326221))) (node (node (lf 1319069) (lf 8043492070646436053020) (lf 1319069) (lf 1319069)) (node (lf 9445588753034933305504) (lf 9372026965513663807564) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 7315742795) (lf 6051171642093026263048) (lf 7315742795) (lf 7315742795)) (node (lf 3473729) (lf 1125991174495420454) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7379382255801213173892) (lf 3506557) (lf 137454523727976) (lf 7379382255801213173892)) (node (lf 90673421238059478307602444) (lf 9371783745845017919518) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 122059751022734) (lf 1157516373094875148) (lf 122059751022734) (lf 122059751022734)) (node (lf 140204310192311) (lf 108861046964236) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 82209907429036952849055752) (lf 1144008871808172067) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 30239992635415) (lf 9150503889449974857772) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 1062938033081122842) (lf 1794139) (lf 1794139)) (node (lf 69827243728991) (lf 8707601875600417259542) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 87421711769747) (lf 954873081829589008) (lf 87421711769747) (lf 87421711769747)) (node (lf 12685107357) (lf 9150666024534118629430) (lf 12685107357) (lf 12685107357)) (node (lf 1777825) (lf 127550328750113) (lf 1777825) (lf 1777825)) (node (lf 3424537) (lf 129752707727386) (lf 3424537) (lf 3424537))) (node (node (lf 125905424130181) (lf 6862972507520915324956) (lf 125905424130181) (lf 125905424130181)) (node (lf 127007083520135) (lf 1135026967092887642) (lf 127007083520135) (lf 127007083520135)) (node (lf 139104396091597) (lf 747672309900558344) (lf 139104396091597) (lf 139104396091597)) (node (lf 3195211) (lf 9003074048749571244070) (lf 3195211) (lf 3195211)))) (node (node (node (lf 42334217674763) (lf 927820693310300176) (lf 42334217674763) (lf 42334217674763)) (node (lf 12819226791) (lf 7895990182247599030312) (lf 12819226791) (lf 12819226791)) (node (lf 16174948557) (lf 725164211931660302) (lf 16174948557) (lf 16174948557)) (node (lf 136905775456441) (lf 675618012786769934) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 30238650343447) (lf 1116992771199516707) (lf 30238650343447) (lf 30238650343447)) (node (lf 1107989974287311014) (lf 9371864819434403758126) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 6241869901) (lf 1044925284308811812) (lf 6241869901) (lf 6241869901)) (node (lf 1056889) (lf 8707754997987748134934) (lf 1056889) (lf 1056889))) (node (node (lf 6241361947) (lf 6715371531134182948888) (lf 6241361947) (lf 6241361947)) (node (lf 8523341871) (lf 9150566947541339553850) (lf 8523341871) (lf 8523341871)) (node (lf 15906676901) (lf 141304022384714) (lf 15906676901) (lf 15906676901)) (node (lf 3260709) (lf 11006263332) (lf 3260709) (lf 3260709))) (node (node (lf 96218610196615) (lf 8043618171436002656284) (lf 96218610196615) (lf 96218610196615)) (node (lf 128107132035271) (lf 9150666044325327929434) (lf 128107132035271) (lf 128107132035271)) (node (lf 1153054011597586640) (lf 1044909887320571912) (lf 1153054011597586640) (lf 1153054011597586640)) (node (lf 3375457) (lf 606258) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 11208302727) (lf 3441009) (lf 9003056051943247773766) (lf 11208302727)) (node (lf 101716168335525) (lf 9372080982320913285148) (lf 101716168335525) (lf 101716168335525)) (node (lf 12175328513094859710474) (lf 1157507576733286408) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 139104664461525) (lf 675616913275142156) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 17043571204107) (lf 927827290380066844) (lf 17043571204107) (lf 17043571204107)) (node (lf 16174686381) (lf 9371846801737359360040) (lf 16174686381) (lf 16174686381)) (node (lf 7986667591) (lf 88520752775190) (lf 7986667591) (lf 7986667591)) (node (lf 140204713140411) (lf 78070292037646) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 7896026205551489900678) (lf 1117024657037197347) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416524441) (lf 954876382780440628) (lf 12416524441) (lf 12416524441)) (node (lf 14967070935) (lf 1157560355305472038) (lf 14967070935) (lf 14967070935)) (node (lf 3482023) (lf 738675006250450970) (lf 3482023) (lf 3482023))) (node (node (lf 122606218076311) (lf 9298275989428408090648) (lf 122606218076311) (lf 122606218076311)) (node (lf 1564833) (lf 9372026963314640552008) (lf 1564833) (lf 1564833)) (node (lf 128108474212521) (lf 16510099574) (lf 128108474212521) (lf 128108474212521)) (node (lf 3326259) (lf 9003074047650059616292) (lf 3326259) (lf 3326259)))) (node (node (node (lf 92918464454791) (lf 3449251) (lf 15838576714) (lf 92918464454791)) (node (lf 8560118009301034123400) (lf 7379517371482252951582) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 129757137731789) (lf 1098966828892192776) (lf 129757137731789) (lf 129757137731789)) (node (lf 1684415537855774774) (lf 9076545758776975998988) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 783713206245908614) (lf 1116979577059827742) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 134702591025317) (lf 9371927866530652176424) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120901719) (lf 1125988427595989014) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792889672658419772) (lf 1125977980356083726) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 50029859676187) (lf 8043492064049366286352) (lf 50029859676187) (lf 50029859676187)) (node (lf 1548349) (lf 7896125297933001785398) (lf 1548349) (lf 1548349)) (node (lf 106390194915959185433296928) (lf 141304022384690) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3457297) (lf 8707755000186771390490) (lf 3457297) (lf 3457297))) (node (node (lf 319523) (lf 9371657643955939688476) (lf 319523) (lf 319523)) (node (lf 2654280) (lf 8043744299713359953998) (lf 2654280) (lf 2654280)) (node (lf 68726792478797) (lf 8559928836122088685576) (lf 68726792478797) (lf 68726792478797)) (node (lf 3178821) (lf 108862791794726) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7379454317793767399556) (lf 3506559) (lf 137454792163436) (lf 7379454317793767399556)) (node (lf 12684992677) (lf 954875281792401438) (lf 12684992677) (lf 12684992677)) (node (lf 5436465169) (lf 76974471593996) (lf 5436465169) (lf 5436465169)) (node (lf 9372063017957968232630) (lf 1044912086343827468) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 6493974569610265067656) (lf 1080959575597105187) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 65424633159703) (lf 8855419034664868462636) (lf 65424633159703) (lf 65424633159703)) (node (lf 8255168603) (lf 1098966830100152346) (lf 8255168603) (lf 8255168603)) (node (lf 14093889002893577273406) (lf 9224110709665224228886) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 102815008776339) (lf 9371864802941729341456) (lf 102815008776339) (lf 102815008776339)) (node (lf 16980091061) (lf 9298059835337991585850) (lf 16980091061) (lf 16980091061)) (node (lf 876579) (lf 129753177489482) (lf 876579) (lf 876579)) (node (lf 3293467) (lf 137449289236506) (lf 3293467) (lf 3293467))) (node (node (lf 810742502202318980) (lf 7527082315773431414812) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 7896134315035445444742) (lf 1144050659022061688) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 139104127590573) (lf 1044909887320375304) (lf 139104127590573) (lf 139104127590573)) (node (lf 3391821) (lf 135251071254566) (lf 3391821) (lf 3391821)))) (node (node (node (lf 42334217805837) (lf 1116971880478433296) (lf 42334217805837) (lf 42334217805837)) (node (lf 855780697969049742) (lf 954862088323760168) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16174948497) (lf 78070291898382) (lf 16174948497) (lf 16174948497)) (node (lf 9445854497302812229816) (lf 82472901722126) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1252030385236410391) (lf 981894683016511560) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1107989974220062870) (lf 8855401021365870575662) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6241755165) (lf 1157559255659610148) (lf 6241755165) (lf 6241755165)) (node (lf 2105593) (lf 10066935830) (lf 2105593) (lf 2105593))) (node (node (lf 846764701413228684) (lf 7527046284777389129752) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12819325087) (lf 9298276008120105762874) (lf 12819325087) (lf 12819325087)) (node (lf 15638257863) (lf 17248878696) (lf 15638257863) (lf 15638257863)) (node (lf 3211559) (lf 8560181053094384680996) (lf 3211559) (lf 3211559))) (node (node (lf 819750800968704134) (lf 9371783744745506291740) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1044953874766045382) (lf 9372081016405773746266) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 9445818463007429755056) (lf 1107960283043282952) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3490145) (lf 1062977062656868402) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p29973 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7340e9823715b6039404d895e8fd315cc38086ff0b02088c2d547118c2e15cc8b186ff0df62eec37e8bbd0e020ebc1d082b10c161c446c886271a6215a430085ab1b2a088c3cdc79b1a251c4637f86fb0dfa2ef415886170ae6242c3808bb70ab20ed41d983af074216f48b086270ad218042d582370446039417b895f169606cc14885610dfa1bfc37d8701176e2ef42e38adb06962eec40587110fd2369c1538b6504862bdc1b784829b4f459469d4aaf875e0e842c0857d1a36369c3cdc2f705b22d2a30bd1630dfe1bec5dd86fd177a1c045db8d7b0b8e2b6c30b857903b636043058b1c8c2f458c37d8701176e1bf45de8d7b0b7a242c37f8bbb0c2e360430586b51b12425c3028d2d1b0a2abc3cd87e90556459631b8482a12f1bf437d86ab064a158484b8d2c8c2f458c37d8701176e1bf45de8d7b0b7a242c37f8d2d0c2e189c1589164a2d31efc1e05167900a15828b2c6fd0df6158440587110f361fa41568485064a1a443558d888c2f1bf437f8617229f453c3144bad941603ac4ca8053026d185e37d86171759458e8af91618df615542a7848917594576018915ca2bf1c0437e85750bc5208638f8820a2bb04dc4ca462f875e0ea416645b3802609b204dc171049e171c03c809b18c916c62d985630b6118a631785650c51456e00b8010a2b3005483e515783860b323c5c7230f15455611b81e2a2a7098404a515181ce00428a7c5550a9e122a3e5d0870f952d2e37d85550a9e122c5a5514d852211ac2f9514b86961b128a4c3510a0219bc362883b228f214442750e98ef21f1e3fa87c68ef71dec87483c0a28b182c69c82b519fd450e0e682cca2831bfc37e83b3075e15b43138587039a08f289fc1cd058544f61de87bf8ac21efc4238804a277153c1da83a9030944e61d483a10e2a0cf289bc069083d44d6243870f80061fa440c870ea26700ec3be8727908e1c9a872d0bb03e51e163c290e5079144c616b90aca25f0aec0e549d38b461a0a25fc4bf068e0d0c4e944bf939a0d3c4fe436f897e1bdc182836f0c6e0e5c336883d0f690f961dc83e4a25b0574008512b836e0602893c53f224e1b72894c53f0dc2449e42d87f694b3180c2b645ff8e0217fa3d9c7b3072d28be52c80a9014e28ba52cca59014a2bba892c23b04821604103511ba2360e5a891c6010cb9197e32f85690cc54486302865aa1631c8c401474fa1621d3a41ec71d10791d9629f876510a21fe23ffc8510f1d1c8639087ff0a7d447e3c8882310a944761808639072e1b8488dc7b110b7217442d511990921d3a88bc8510f41445611f802d080d444e2688680a2230554887c7e7221b20cc3ad510b8b4e1a0a629cc5318a20eda884c6050ad9441e0e6835b058944162b7856ca2070d6c14d83b6a20315dc21f4131837204c287fc52509e104d60dc8134a1fb1f643f347a990ba1ea21eec3b907b91b8637986e0a1f721443b250f9872e208441187b6a1ef214440e484b9066212a87ac26101212c362bc856c8fdf21743f747e190ba1f8240ac84710292c1e85d81ee900f201c2b0475190321d4257bc7010dfa1bec5868b070b8a2bda879c01308912a760f486fd0df60ecc1d781c3042208f454f8687153943c637e86fb21e21a3c34a869917fd43c637e86fb21e22dec3468b82a1e31a4c3438b78a1c7438c1e350ef8fea1f4238cc785090e1c643f650eda13a1df2875c70b0eb5436e38086ff21b543a638c87c8a1cf1c643c250e58e321f4a384c7090f9a0f2a39cc8490e7142b60df90ad03e5438e3e887f50f0543863cd871121bf1c3c00150dd8e021bfc2c7859116ad436e2c7859117d543661e590b7890e1f3442487e48fb320cc3ec47158dfa1bec85b86ad0d520c9430186050e29435e03190a387821c163df87050e071c0c0014d29837e428a5a4cd2909ca333238ac1e907420ebc17b81bf1a6a368416c82af0f3a1c543f586ff0df615542a7848909062d243198b4a955f1c448504aad83d206fc37f86fd0aaa153c1d983af0aea15dc2b784891b3a33f411e8d7f04222abc55684850c161fb40e490d58e321dea869d0870fc542f638086fd217941fe001907f03951d16423874482a7018c0b98152a1a30b64867c49f2169433600e8010a197162c6bf50c98c160ab4863d0b3090943163fa87eaa18343042b050c38ac21214860c80b217f20643f450bd84c6179285dc5610efe212440350b985b2368285bc54f0a8e13c285ac487055e42ce3f587f50f3942c64248798a15f06fc16c90958ac2425415750ad8efe1c243cc82aea15715542a78492a15305cc07950a7a0d61e62852c2d71979428e16c82aea143202c2b0509f8f2e42764238770a1370adc1564731908e1cc284cc2b90ac2425e15690959016424e40c879a8e1720cc3854b0b8c722c2a5e7c637179d41be83784228fb71fd43ed50918e121dfc0f7508f804e0042846ccff04223602386c4210fb21c34845c70b000541be83787d8a1131f54843c8470f7d42160f99077a0ee1dfa841c561101a1c4e38a871300054206001907f8ee2211c381507d8036004283dc3cb20f31f3483bc7090e0f1c1c0015075900e41ce42487cca0e333742728d62a0df1c34404c8090ac141b62e485cb17f141ae424877ea0d306fc0f950678b0a1972154c1c1055141960e082aaa0c70ecc1d781f50479) (ReplayFast.packedGroup 6 0x6dc0c24ae586a21b0a38dc6050e352b7601180be943f000c875814e943b008c8a84a178c0a1aaa3c2c78503e1283e13c824c940732446438669192527fe2bb90bc861b0c3410d49d5858e079a3a0c8010e81010638086ff076a15641d980e3008200fc2d849cb852211ac06949a1876a15641d980e5003603824cac60112bf122c31249378ab215541ff481f80260042405c6fd0df615542a7848b17c11e6e12780988e8718042b8871b8afa15b22ccc5990ad9026e04d871b076a0ea42a781850e021bf404385e90e86319437d85550a9e122c507807f15b91e3642b876990021da227ec57f0811118e38086ff1015026e23183b90ab2153c30b826309fa207c5a5895f0f361e84008878d0892026a405c57f0b551e860ec82568f1b039c3d044fd88c6185c1318bef0772161c3f484fd010e1e3400880e71016213e300856c8f1b15541da83af002a073c09b878c90172b0c37e86fb0aaa151c1da83af074212d44ca813305f217145a5880b17ea268407d8cbc89fb098c572446387520e844ff833d07721c54301846309fa2dea38dc5590a9e2c72231c6030e2a1a1430483b908c6285c27ec5871a2d118e561808708c6153c1d483b503061c0437f86fd0df61bc42f487431776319450e8a1f13aa2e2427e86bd051624dc427871b103a17cc2c6858b13961c445014b8387520e8419e4b7b8ab2153c50b8b1d976e112250bcbef0ad927fe5ed8bbd17fe15945c18b1c937f2dec50b89ff029626fa5c1c5590a9e11025bdcb9f14ae04fc5bd4b1d8a9e0ea41da818315861c0437e86fb010e178c6018bbb0b8a2e0c58e4c0395861bf437d8a1f142e27fc34885c51b312ffe5ed8bbd0a9e0ea41da818307722b0c37f86fd0df615641258bef0c4e15b42c185870a66098c222879b010e171458e8a1f17072ffc0a28b8297df0ecc1d485790aea09b25edc6fd0df6180c3554bbd8a9e151c279476f8dfa1bec35647238e461dba5ddccd902e631925dbc7010dfa2eb62ba85e4974b43e42f94a9395861bfc37d8b810b1a2a4a5cfc145027a29ba4afc60112bd2e2603d807d13a92d966878d8505b234b258eccd30866313a57bc3af07420bd42c282f895cb15642a7844895c733543348ce695b71bfc37d91228eaf20fc3ab4ac98f6a0e5a561c7010df615542a7848b17b506062a783b50752055c0c0485d87660e840fb827e8f4f1d5c41f873c85cb211417287230f4d1e8e42e87a2955f15541da83af002604da3b2c76502f12a96421875990021d6254fc0250021242e305914a90771c0437d883b0b16242a41dc7010df620ec5cf473f8a7e1d5c41f87fa8e3f1c7c39f476b90ba1daa418c8491061298e1959094941706f40e08cee933b08843c742ab83821bfc37e86fb0c02196c32e8627092a0b3c158848321660aaa4caccaf1a620ebc1d082f91b2a0b6c5a547a18aaa151c25a87a10f11257e37f86fb0b06197240fc6ff0df60ebc1d082f505ee18042c184af0cb51e8638086ff0df6207a3a1c7010dfa1bec3a187a118091e6e6988d95075e0e843cd490b8b222b0a3c7c57903c91e362ac855508121bfc37e86fb0f1e242c2e28c07174a2684564858b0f19242e2ac855508121bfc37d8d7b18720fd441d8ba2908310b46b7483b8b1a2a7a40fc80b0b8a300c31b8bee90171bfc37e86fb180e18dc5fa47a18b922b923a1c7010df61d0a3c7c7010dfe16c437d8c03133a2b0c5cf85910f1b00dc61a47899a76429468f47438b8a172c57147258e021bfc2ac855507660ebc11d84010b0216a2043d161010e185e1d483af0586095a299c3af07520b0a233c3c121d2072204dc6fb22c61c045db86fd177a0ea41d9808704da2b6c2e38cfb075e026c69843c58e461d0a04dc2c3056a2c72043d1630df61bfc5dd86fd177a1c045db809b002e021c552858d078a2b6c0f185c70ae635ea1e2c2610135064e1e290750ac1021e04d806f03861bec37f8bbb0dfa2ef43808bb70de2021c5c484c308ce162c0c98adb039a074458e860b06960c24337883b0e361e8415e82571b022abc2d442578dfe1bf48a741938516171c1a782570be643dc3c740878df6021c028861712bd021e37d86ff17761bf45de83af0752021c304860b058e2c72043c09b002e1bec2aa83b5075e185c4af8087141602640e687891639021e2ac83b3076a038c04e809b00de070c8b186fb0dfa2ef43808bb70de215542a783af0752021c56d828b0b8e0d3c6078c3904ae1e343c887250e3e1dac42a813703021b144ca8125027214cc65781930336298a30bc0c90136005c8a9409b8dfe1bec5dd8701176e15542a783b5075e0ea404d858b0b1a2e245528617039a2c740c28bac8f1304dc0758994808715642aa83b3075e010c88a471d805a08fa30bc6fb0dfe2eec3808bb70136162c5c4858d154a1c444af91630dfa2ef42a783b507522b6c2e38c6500f2185a388c559076a0ecc02880e48c2f0614505409b81364582147c33b0e29026e30b86fb03861bfc5dd87010a9e0ed41d48609030a282c04d8aa50b620c3437d83b50aaa0ebc388895f051e00bc8ae428f8e021bec5db846b051e1bc410d87870e3a207c2f847118e021bec5db828f0dfe2eec3788559076a0ecc072802f009e086c4ca8789098e1c7c420866e81371bec3888b1d0c2e458c37e8bbd0e022edc2ac83b50766)) (q (ReplayFast.packedGroup 6 0x15a437e86fb0a9e1dfc554c6ab14f71aa419d84f08eff1dfc2c28aab0efe29ec12681f90aaa151c2c284b10b022aa2559cb43178d29ee3bf858514f62aae55a8da0955324dc54cca991afd29ee19285550a8e1dfc2c284b10ab207ec04e845914f229ea4a3c947015202c449e4a7b8dfe1bf437d8bc7121a2f0c5e28da11a6a369431a8afc94ef18cc6d04a758cbe0b3c856477f83f602741d083b304fe09345df8aa903f602741d083b304fe093457b83a9067a039c554857d15ee1bec37f8a75092a197c16781fb013a0e841d9827f049a0c942b58d17037e34d46bf82af0f3221243bf81f10426084461e8a7719f929d60fd809d07420ecc13f824d177e07ec04e83a107662aa413f824d15ee15f41d4833d01ce24dc53d8aab1afe1bfc53a4aab8afa345c5558d7f0cb22a62555c5470ab207ec04e84590afa35fc54581eb14f22a5638086ff15292aa66028be095371c0437f8aa894f715ac1d983af047a08fc53bc015219928c637f8a9a928f027438086ff076a15641d98af915fe2c0451880a71afe251c53b858b01c601445784a799556353253aca7915e629ec2c58a7495372ae455d858b15352a6637f8ab315312e3e4a780a514812dc62a38559013a11646d28d4d1ac62ad4582c44d16e12ad624f8d4c95671bfc55990db15692aae2268d6283f707ec646475b9a6a07046d08d4d219e34d20fdcaab04f2092437d85690dfa07ec35484d70d560cec19285850b0e1d6a55bc1c1055d1fae42487cd078d1d6e6d08d4d1a6a070424f84870fd61f9c3fa88330f3a1d6c1568bbd04c20ad467e41fb9556323413c82490ad62e4401280110b0e160449b824d064a16142c385550a8e12c42c08da51b42353469a8d7f0382127c5c78b05059e07ec85a8689156d2c162c28da10b0e15542a384b1004a16042b485630dfe1bf41d783a903fe073c161862716092e460058aab0b0e15642a383a9074209e4126833d02be114c0634085810a09b254ccab31722163454c4467837a119a555c5690dfa1bec6018aaa96a72d4c68b4c398562189a61ac4e709c6334a55fc6ff0df62b0c5fe858d157d2aae5558c3516ab153c2a384ee966b2cd45b58b54986b160c6074b558dfa2d2c59a868b16a9303e1d083af05ee369468b8da116a734d46b181bf05b22d2c37f86fd09c62d545a9868b0c6642d2603c7010dfa2b0c5fc868b16e92aae5558c058df615a437e8c038d562efe19d87151a2d2dce12185e496e31bf437d8bc5178e1a245df4aaf8dfa1bec5578b6b16e61a245b84bd1894232ca3b8c8470ee2071a5e6d06b0f812ef666e815318d12c0e2a7854709ea1c0437e8d8d1ac62ec45de8b9e955f1bf437d8bcd16dd2aae6468be115ee008c2b586ff0df62f44073819b00223694555865f02320b3c5f98aaf02ce2b74192826f1606345a5ffc1c121292c0e8568d34955715ac01180e70022066c2b187010dfa125432c8aab022e2fcc0b381690486135c2f28d17037e2fd2557caaf076a15641d98b0297eb363424385b521812fce557913a97a315f437f86fb0a9e151c1d483a1067a13cc126826f17e60b3c32f84951b4a345c8788bf517a233325facb971afd2f462738bd0972f06fc38086ff19ba0cac273848716ea2ddc3f2858d21212ae638086ff172e2fdc2c88ab897e70ea41d0833d049a09bc2a3854f09e636948788bf31a0a298c6644af78dfe1bec2aa854715ed29e638086ff14f12fce0df90e497df0cac66a4be79a7e0b5c6604a638382298a5f0c5550a8e35345a8c4b116a12e4e0118b9296a30e841d782f70dfa369468b8da11a6a06fc16c849f16962d443458afd8d1242d2563cac715fa354a563c49f158d2f460df8b38972b09bc8564af795ee12cc32f4b8f8dfe1bec5618bf30b162e525a1cb430c6a2f0a582c5550a9e123437f8d7f1a9a367424f866917a12bf62518ca495671c045594af58c6a42d23c4cafd193a1e2416d8d0495831c0437f86fd15812b1e2508cbc95672acc86d8b8e90771bfc37d8ac310762b1c2c78ba294ef1c0437f8a7695e716342c78af494f32c1453c859115e52aae0cd802315562b725c9c0e7033604825b2c0e7033605ba53bcb0114ee163457f4b3b8d1e1a544054b39a182121a581c04501c92a2e38086ff1516437459c858d16752bf63c48afb85b20b7c6504a8d9a1e2d948568d2c95171c0437f8a8b151a162c5424aefa17607c2555c56b00220ed42aa83af022e011409b4aa9969a2a242c68b4e952b2aa4555858b15292b1e37f86fb10762b1a574c6ff0df62ba2575c7010dfe2bf457d858b15dd2ade37e8ab721b62e4a574caeb160618d43198ae896071bec37f8aeb169618dc5814bdb8046066c0634ab58b162ad25e6cbe70d162fa2407c80f0ac12e7600a801095833004560859117392cd637e8b4b16661a2459a4b6b8d2e1a444054b6996d22f343458bca96d31bf437d8b6716d61a245b44bbd98d210cc6c64bbb959e1a2c5704bb199ba13a46d24b07837e2c1a5cfcbb1175e171c56a473b945e2552385c189016a000c385873a80bf153c2aa8493075e0ea416686ff1aba35bc67a8d67057619a4592405d80be001402e4b898c26187c2b64b7b8a461bba585c52909612bae5758b0b1601101623f82a501c5100e2018553080917c637c85f088fb11f40704b1d8dfa0c7430d867e830b) (ReplayFast.packedGroup 6 0x1bec5bd4a998dfe444a23ec1bb08f9272e0d989ca94f71be48a6499d802a267253ac1bd225d243e00b90f4900b0c6488340e58376039206fc1bb01bd038e0dd80e281c306ec070417f836e05fa0c1c1b7030506a60da81a8834b06d40d245fd8e0217f22fdc7010bf517e638085f88bef1c042fb43e387720f8a1efc3b907bd0f861dc83e0826f06e409b4133837204ca369c6fd0da51a0e37f86828ddf1bec37746818dfe1a0233fc6ff0cfd19f637f867c834f06d40d346ed8df61bb2375c6fb0dd51ba637d86e88da31bf436846cf8dfa1b3a366c6fd0d9910160dd8404843308643dac3970f6a1e1e41f87868f770e5c29f90b10f751dc62b0877110091ec63d883968f0b0e5c3de87ba8eb7066c060445b81b2025222ac45b0a8a1152392cab91a2d07ce37e86fb0a9e151c39281f30c0a29ec48741f383e63532147d0730ee507ce0f9875b0e4907ce6a6872507420ebc17b85550a8e12c434281f302121c0437f86fd0df60ecc68b81bf051e0cec355824d0aca09fc2d485ab17260f9c1048ac70f121e12392c7251a9929160df87848e4b369408481f314ea291454c82f30fd22b6c2a7854709de1564392845907520ebc1628d351ac632346ce8cfd09c6113415b8b209533153c2a384ef14ea29143928da50aaa151c259855908b2358c6468bd116091c960f987e902121bfc37d85550a8e09e401287d104060bcc11684b30cb6159439242af83820b3c1574a459b4a29d40f98a451a2e358c0df84e31532125459c4a99837e042438086ff0df6196c32f8565059e16ac1048aee94eb29d42a7854709de15542588da116e2323253ac5590a8e0ea41d0845314ea283c54c833c83e707cc6a64a79864a24de127824a8d2709e401280c683e724dc0f981090dfe1bf437d85550a8e1a4c302890f0d52197432d832509ae0b3c24a84b305e63414520c1c121691a4e5208aab126e36946468693092a29e46b184e321b11a4e69a81c11b4a1bfc37d865f059e0bcc3498bd116d62cec59c4aab926e042452082790fa2093416782f3064a1a4e6d28d3517a2070485a90950d261a344054a4183e6345a49bc1f3126e345c6d2875b9b421bf437d8ab50eb6323453c90d909ae2904838475b8ab2151c229810904f21f4454c824d059e41c4192875a87af0f5c37f86fb15652a76134824a953304241d783a10fa20be454ac27917b524de2aa8547096234d46d08aab03821a1437f86fb0a9e151c2778d63155e138c1928be515ea2fa23e8c279004a081a0f9c7d103e6285c6d243d386760932147c7151b4907ce6a6828f0aca06fc08486ff0df607cc32d84951afe0f4c5b58aad17e90f4e37f828f0aca042437d81f30cba0b3c0df8d35126e2a5484a41f3953209340f983d2952b2a544ff8cfd07da2a7253ac5550a8e2d42522c5b91ac5285e38a86638676243a147c6630fa20a3c6d2890f8dfa1bec50b428f851e198e3e88d7f03d2358c2718d350a9e151c34284ef0ab2114c5228663157629e4646824d04de2d9437f86fb19ba2e5c1958a748cc704240f48d6309c634d42a785470d0a13bc2ac8453148a06fc38086ff0dfa1bec1d483a1064a0cf44878a79191a2f6c1378243215a1794167866317e9243e08486ff0dfa243c5e58bc90ada43243008d9c95771bf437d8b68957342e469a41f383d20e841d782f70aaa151c25883b304de09fc5c981f28fa315542a384b103d20ecc1d783a115320bdc1e9824d04de09fc5c98d4d03e706fc0f4878903e61e0c3fa87d107420ebc17b85550a8e12c437f8ac7169e1c045a690cb07910f4e0f485550a8e12c438a8d4d049a09bc1e98da50a8e153c38a84f30e021bfc8788aaf093e339c69d832b09ce2ddc5ba858d160d2a660f4913906762f8254ac5b51b192a3683987988cc712543314a75892a29d2522c1090dfe1bec2aa8547075e0e8417a84b30cc5290619d86ac8f9b1f3442487e50905254619290ac929f41e41e343d39b120f4c6964947894a0f2a41acbe71a451dfe52080a7129d1c2e0108b9c87b3019c38543d78dfe1bec1eb8bcf16950f5e3198639168d0f4e5f78a8c879f29140538950876b19a431e41fb903220d20e5c1bd0395042608483af0efe15fc2c383b30ad607ec04e83a104fe092411e85630ad245044ff824d064a345c6ce8d8d1ac606fc69a85b7213104263bf83b507ae07ec04e858707420ecc13f824d021212542c183af1b42345c2518cb305ee44e419d80e71b4a04840b18b52876b0f643bf41eb876a151c1d081a701ce06a2084c1fb013a1dfc2c383a1076609fc2c1857f0ad60ed42ac85550a8e0ebc124824d03d60f3c11e823f04c2073c01080e100220f4c084844b128d0f4e1da85470742057c0d343cf879e1dfc1e983d98b06161c2bf83af0742368468b8d7f05ee34d416c8a8a879f1dfc2c383a10b0615fc1d78da11a2e35fc17b8d3505b22a6a0f5c1fb013a1dfc2c383a1076609fc12682490b0615fc2b585690ac60ed42ac85550a8e0ebc0f5823d047e45044ff801504c2008400880e1079e04261e984b50212015a1e7c6ff0dfa368468b8d7f1b3a36343348bf10d6a0a3e1478da483d71dfc2bf83cf07b20f4c0fd809d0b0e0e841d9827f0b0615fc1d78d171afe2a5457581eb05ee2a2a1ecc7010dfe2a9c5e08bc30b1a35fa1e7c57f079e0f6454c477f8a8e))) (q (q (ReplayFast.packedGroup 6 0x2d7e37f86fd17f61a2c5bb409b81362d7c5ae41eb801607cc08483af074207ac13c80bd05ee0f9459a81110f112d7e37d816b137e2b8e5718ce096bb1bfc37d8bfd16d62e024d0c9a108c61c0437f86fd0df62d7c6b7866912022e845d1868b0d0e2d742b082430f8e2d825afc5b91342118c38086ff0dfa1bec5af866912022e845d185610d161f1c5ae824316c3454c2f44b5f93fe1c0437e8d01037a15843e383bd084a10bc2f4826918d926860f9858916be359c2dc8b61037a203c8b390d5210e1c0437e83bd084a26848b085e896bf1a1423186fd0df6153c2a38bb7048613bc5cc8b6b16bd2e6637e86fb16b62e6c3458b9896c327fc67f4b5f96c21a245af5171893e121a8b7c18502d145b63bc916b8f8e0efa8b2d0e90395458e1049161849e071a8aec3b30742009c016827ea2a710941de4b7388c61c0437e86fb0bd2178c12185650d551dbe23187010dfa1bec354876f0aca2dca8a7c79d156d45360338712a29743143e384811aa7354c1df44638e021bf42ac854f13fe452422085e9049e31a46b18cfd085e118c3bd81c6a29309a412451418032004289ec7bf077d05960b28010987b15dc2b6446383e6082461e8462a25f0144071511ba28e1eda59ccd631b4a138c59c46518ca2446a891c2d717fd4476016823a88c7118c6bf511b875e0e8417c51158ee641ac0f8511384d21102885c8070ff61652883c0e5018541de83b81f08fd71fac3eb5103844243e261ec109187943f63548da4987b084410a82091a2e30f487cc01f040543de2508ab2a1eb1f2c1e3508d87da44f269ccc3d1afe084c68b4ad3802601620c0c3b3075e090411e801f002603640498011030202fa4d0c1c30412423468d8109005a081416787010dfa10942f4824f15fe34e2231c56f08c5256e037810915a601e44ad871113420f8c0f950f1862e1a02286c50d06ae060a875c2990bf543960168206834f0e240d3405380a60c7c09b50dba18a121a655c223212208140f2831107060be2654ccab19520eda868c6c1228e1eca867c2cf040936462b9823707f636440f183e1053e3292865c2d903e143261678bfea1830e941d582c6a17b0b6c55b50b986b60a4c1db463b892a18ea85ac2d903d942c616c9064a15b0a7c2fd50a58562079284fc2d9213707c4660c209198142660fd8780998333040f250918b0242425f4c4a317d1425e24f83c8a12b11c41f050918446080a844d11b0dbd42063ec8420a0eb0a9406150718e0a2aea6d3c2bf0f1d365624a84829b2315cc11b83fb0b5936062418d5387ce12541f14d4da24a07fa69dc7c7078134c684081c69a5b0b6c57f4d2386be1b4a68fc3170cfd0bfe87481c685f70bfc1cd82fa9a1f0fb41de4cf5864a34a2677c26f20d1337610981f099b342745f340db81b6024257cc4830fce1f8c3ec90870777107c57c83ba999b16046664cd58e0a0ef2666c22b05ce0812660c2b120c9329623885fa9923108c602d0fd0909300e113820297eb180c2b8856c97df0b6c5e54be985be040a39bc7370f91274e1f283e308960f9c4e94be7841e071a5f2c2df20d12f8688c81028edb1db41cb4bdb83f620aa5e8cab9106d2f3e265867e97970adc8324adb95b61b7a5e4c3f107912f1e167820904092f162728484978708840ef4bc1957215825dfc7cd07912ef63898b9d8f3a419219cc31305f10cce1998338972f0afc10f878e97230ae48324b7b88f2038a19cc339076d2dc634e856c96d3421c1dd4b538c1a2d463fc8796969f0ac41564b4d87de0f225a1c49f09463b4259dc215038d2c8624a844b07c92c3627283e107c6112c24a842321fa2142582d0c50ef12c061b186d295ff0ad45794afd8572120c859906495f30f9c22583e095ef180c36486ae95eb0adc579d06515e3427c0e54aef856a41fa575c2b1049e079a572c8310c792b6e390885e958f19a43064abb885a0f0255cd0c509052ad683983c89567120c86983c0955f180c5864849877221224e9c41f21120eea485c42d077921462728486909300ac8a84847889a0f2a41fc5ef106720843fb482b8c7e121c36a84d70d6120a61b9911c9047070484c48198dea452240bc1c1219120460df90d0901b1bd457248018dee242a3fac6ff13a51ef618c91028f5f1bfc885466f8dee19ba336c6f70cd905e60d781788dbb1bcc36e46df8de61b7a36dc6f30db503460d980d08cd71bdc33546bf8dea1afa0e3c1bd038d07260de81c881af06cc06b40d38366034a2f9c6f90be504ae0d8812a8d831bd436046c58dea1b1235ec6f50d791b0e37a86c28bdf1be42f747ad8f7a1eb23cac7bd0f2901b6400806c8edb20043b640038f5e000a3cfc7af0f3d1d863d787608eab1ebc3aa474d8f5e1d3239bc7af0e6d1cb63d7872c8ebf1fd43af47538fea1d4a3a5c7f50e951cd63fa87348e571fd4395479190461e423f8c83f0fe11fce42887f28fbf21443ef4803903220aa3aec8190eb91d2640c87488ffb20cc40b473390661cca3fdc84910211ca642487288ff3211c4144561901a158229fc8030a7d1fde3fe853e8f731fec29f47b78ff214fa397c7f70a7d0e5e3dc83968e2f1edc1cb406d8e5e01b2001c717000506560d68194832f06b40cb40d583660352556c1c121350ab60e082ac83e306fc0f841ed837e07b20f7c1bf03dd06660d681989557) (ReplayFast.packedGroup 6 0x20f43dc49c9805a0812463d0a10cc7424c83245b1918e442a2c7c56500961bf437d85590a9e358c6c685b11afe163c6d0899f0af244046ce842d120e1ad43318da4920f1c0437f86fd176a2a8c2c68bb88cc7198c354458f8b6235fc0258d8d1ac616dc38086ff0ab2153c21f842d133e15e46ce8669120e2a845d991670b1e2da24cfcd63009636342db8cfd133706f44cad167210e2aea0cac19515a116c638086ff0b620f9c2b98cfd1ac6012c6c6842d077a1f1c0de85b70ac121061d983af004244723b8c24f0ee10bfe17f83be907709bc124480b958617144054837803e004240ac33d04951fae3448a568ecb11343f59136832b1c0437e8b850b8e2e1a0c9c6330325013e0f9804f032a3692392c02d07c51c7608487151992342c03585b716191b7e130801703c5065623183b907ce04241d783a1032a15b430186051a6a36746d081c1100e41ac41886df1a2e1c9417b871521ba0f4c13790b48dbf04242ac8547005a0f8c1f0849508ae0ed436cc2cf0fa113d608484f48daf135c35646b986f21b7a328c6510ad91ade30284b48c5f15642a3827908ad173e00f80150442016a2e6c015139113d61dc856c821b04241d983af0219130e2168d76832b16dc6b1410d87c2008438e404f80961c042ac854f0a8e1a140278ac3021a1a240ca843f09de2eba0cac10d009e2b0c34486850e021bfc0ca8b5517ed0656086804f15861a24342854f0a8e0ea41d08195027213d419e8c06832b118c027810d1586065436b88410d6a1bfc37e85550a9e10b44ca8d66832b118c08685cf0c5e130c23086b70de21edc0ca90fb0b9918be2168c0c8b9f10b466945cd8a9e1a142a3804f08c62b0c08686890d6e1ae42778701142210dc0bc419588c6043435b84c30de21184397876b0e4216442e586b5009e2b0c344868507ce1c042aa854f0a8e17342778c0702b2210453486d90c6606545f180f50969173642186850a9e151c318866b061213bc38083af075228c456f913f1655043623185b5009e2b0c34287010dfe1bf4378854f0a8e300449084c309de2fe45b58515186a459c5be8139102a17342e7846109ee0434318863b143205643178a728c7706bc1a6807f0ec918be37881ad06f244a2086c7010dfa153c342854709de2fe427b8c3502722b0c28a86ff18021bc42aa88410db218d43198b5917da12d407a810d022a266c53981b1032a1c8c29f404f9ac60f9c2c7858b009e118c35a85c503e616e4084862f1b4220ec41b8d17037e203c403856121ce20c43ed863b07c200ac57d81f08c7716e408485590a8e112c22b841b004e1a2431d83e2906f00b410383e307c20b3c24a844b0c7a20dc0fd87db2142000420f483b83e604242ac854704de45741f08457160e09e468b462f83e60ee4084884f1b39118e0258d8c809f358c2c586850dfe1bf42a7854709de138c5fd404b8e021bf42ac854f009e118c3178d77133e357402586ff0dfa1bec2aa854f0aea122441d89ff0b162f743448bde93ff1c0437e8ac30d122f6241dc4630aea153c2aa84890c5e151c277899f1aba012c38086ff17aa162c5e9446388c616e43178da488c727fc67e846303e6156450d854708ae09e44cf8a8300960fd44ff83b3075e08f454083e71076112c38086fd037a202440787d921ce2a4c20f8423084a10bc34485e916e609a46384a9388c607cc8ae85591436151c22b8279133e2a0c4ff83b3075e08f405d804b07ce09bc0328a9118ae2b4c6134a91842207ba541c99f1afd2a061f386ff0dfa2b042c7858b1589286e02583e708c604248ae83e0939308840f1499f80960f9c08487010dfe15bc2d4476f85760722025c7010dfa15642a7804b0ade013e2f291130bc5012e6bf846302121c0437f86fd0df615642a78589009627fc331876f133e2a7422085e30aca196c32e849520c6013c6bb8c71085e0ef4869848293431c0437f8b8d152e16345c5499f8096042437d86ff0e021bf423182430bca159432d84950bd2109455946638a9e151c277866309e1266686382ac809718bc02549978422071c4bed0ed03dd012e0258da492f715d42b6462f8ab2153c2a38b730ede110427881eb86762a7202fc2092149013e548897a809726842c484630ab215542a781f313fe013c0f58a9d12fa1024220804b0c5e457c02f8a910b72135c50588090fb231a4032842f084118be342854f0a8e13bc317497d87724574008462f958616245ae858d0c5d25ee5498b6b157d18be1dc86fb0ab215542a78409088200848af80110096124c55841eb83e60ee423187010dfa15642aa854f048617a420484410137008440f404f93fe2684342858908c6042438086fd0ab215542a783af0742001c0058b550136090c2f48bb70c5e102422081eb01220144027897b01ce0be45a582050f1125ee3428b8283d7002c00381f30772153c1d4912d2255013e37f86fd0122014402781eb0d1225ec5988a1b01d6267a4bdc6fd12f627244be80eb150525ee38086fd0b1a2cbc4cd80eb143107ae38081eb132e271c54080eb12f5265e2c68a11132e03ac59541eb8dfe284c4cc80eb1659026e3428b55001627fc0f9858908c62a7489d81eb02d6026c5489063166a36846b1863517622d7a548c7010dfe1bf455e8b6b0d122df45bf858d15212af637e8c0716be163455e868b151d)) (q (ReplayFast.packedGroup 6 0xee40218109009e022c50d8161055629641e785550a9e06542458a04855703d42a383a1034a174450d8463079e1c0437e86fb0a9e0ea45f9815902b606143568013011a065462281251322171c4bf416181ea151c1d081a50dfa1bec0b082ab02b2056c35642ab879e022c2e88a1b1ac60aac8a284631ac61c041d783a905560b344f285c513bd0aae00b90ab00a228120b0c3cf1b52182c23180f50a8e0e840d2808b0ba2153c27781610f3a0aac0b6808f0a9e0ea40c28017011a113a155c3cf064a0ab469f41618e9603ca045c0f50a8e0e840d283af0752055c0af8d3f02c20aac163808a82c334fc07a85550a8e0ebc1d082f9096a36ac16d84a313d5022e2aa854f091a36a430589e0809f03d42aa83af0266022c02585590a9e11146b18555009e095c0288493162a03ac4c7404f88ba03d42a383a1034a022c02585590a9e11146b184630b6e0f3c1d783a9009e05840ec85d102be0b1c69f81c1055636ac20fc4a31781013e2808139079e07cc1dc80410086042438086ff0ab215542a78c7102f2057c3b4801110ae074c00a86c10b5618242048c630926013c4d0416182c2358c231843301ea151c1d081a5079e07cc1dc8041008615541d783a90022078c0af82c71a7e0aac25a8dab0946256a0b0cd6308c610cc03285b703e6010402181090e021bfc2ac855503a600542d5840907c2112c20f87d5210e0f020afc6fd0df605840af86ac88bb03d42a383a1034a022c02585590a9e1114280813908c60f3c1d983a904da113c36088570ed205e46b1806508c616dc5059082889f1c041d783a90c12182c166844f159a172c58b444f8b8a171c565408b8a0205c407a85470742069409c84f5079e01bc0bc87630ece1da43f0871f10ae1b04304860b01ea151c1d081a903e60f0c02585590a9e022c21f809d0e0215542a783af0752026404b80170172124c1668b1f1646146c22e844e811703d42a383a10352118c1e787010aaa153c1d783a9011616c42e8801709260b3458a85c5164517460f983b9008200422d8c0f50a8e0e840d281a90dfa1bec2aa854f075e0ea4003816102be024c35682c7091a03644c081251889022e037809d0e0215542a783af0752022c2d882c7091a272c59145b18aaa153c1d783a9058e12344a444f58ab2153c0258463087e021a240c7fb106216545e3863c88b713d40f940879016021a086c7010dfa043456a8ae10b8a2b7a086c24f0e021bf4836810c87af06f43df43d5842607ba1e7c04b079e36321e8c8090fb2428485f82fd85fa106a1e7c3cf07a10aae021810905550f466b185b907a2070469a43d183e601046b181092142202485f87d9090e12541f2844b085a106a1e7c4e31ac50bf65908480808307cc020802d1a2d010602181090e021bfc0f485b10b5616a40f9802b004e0f441ea804110ba116c6d083af074207a422d82fd0a8e06a41eb8ae91966323416f83cf171d16c60f981e91ac615642aa854707660ebc1d0802b0042009c09a81a901c608fc2e883e707a20f5422d82fd0ca216c463a8c1b1926084c16f8a21151203e44bb45b1875e0e840f4845b05fa16c454d865b0426310416f8c1e8cb7289c55380a7128516c61d783a103d20bf42aa813500961bfc32d8771195e307c65e85b7042618dc2d8477185be03f407d8c41042625b232dc7010dfe0f3c5a28a870b1a2d1a1e7cb4b0dfe29dc1e74651875e0e840f4845b05fa151c0d486ff07660ea46438ca91b0a0f5c16f8b4b0efe18cc1e745d1804e00ac0f481bf1ac6174422d84950ca2321c50b80691b12138c89a465183d200ac2e8845b07660ebc010823f001a010c084865b0ca22a2a32dc1e908b612540df8d6302121bfc37d82cf0cba181441a85b9167117461d983af03d2008411f802b1ac60e8417e85d10f122a2a2e8c1e9037e012c1d983af07520e846bd8ca91b0a16dc16f880720d634e40f8458f85ae419227ac0430c0a13d222dc6ff0df60ebc1d082f50cbd023e02585590a9e023c22241d796f204f450a40b38e7202ca0cac04b098636620b2ca831765043638086fd173d014621685d08087159c2b281090dfe1bec2ac85550b1e04342cf8043133e07440eb84090442116c028824b002205940ca865b181d014622d810d1436163c4cf81d70aaa167c2ac840900a2074404a804b16051746025842f18c9116e2b286fd0df6153c2a38aa882cb159c0b2419582121bfc37d85550a8e0ebc1d080e7096a0bd432e410d821a358a0c0c01308b5043608685730b1e04242ac854703e621041f084570302092413782790b1e28c41048b071a2d060608685730b1e07cc420810907c2112c0c08571146208242b286fd0df6093c6ce8cfd038e10b43bc87750fb61ff420d85d109ae1ad487e4181821a15cc518858f0412012c67d81bd0ee2163c08685730096156451882090212151c0f9884107c2115c124826f04f22c1c689410d8b1e012c2ac854f07660ebc0ca8579087e08f452b858f0ab2151c0c081f308ae04320c0c04b07520ecc13683af047a159c13c8180832b35fc2c78a7303aa15642a7910103a2012c6ce8d8d085a2a04541858b03292a0e37f86fd1772171c56b4a818e021bfc37e8bb51766182c58b4a73809615ea52bc58f03e6043431782489463012c2db8d8c9437012c2ac854f087d2866035842293ff) (ReplayFast.packedGroup 6 0x11c414c85fc8a8f161c1f0453d8ac617ac299c5e50a3711dc2fe44f58abe1c1a261c10307961d543e94489803a4542231c37f0a4a058c0d2445b8b7213a42114085853a0212227c1bf05ae41da218c0d9002606040498361225510a618b8d1f0d06190c32591048837132c34043d78a6e14ec29e868b06da43421e8c3210f5d04ce3ff82548217042c09943cf8612182c33543b786c61784368432389aa0c8c09b43b38992134c08e43af89aa04ca1d4c59f0b310e8601584af07c9047e2b981e08237046c005811e866709241be824a859708ac17482048083010485c42c980820cca12bc0410f7907ce020855c83b301041db416585960e8c16441618bfa17dc14c811384ba0922088c0410492080c103825d06260eda086c79f1721042610481ec81730c9412640b583ae29b2043c13f13f901460308712809f0efc025d0e90391010e10481e48083058450d804f008215542a7848b002e118c6b1853304ae10b437f86fd17562ea48a28b148083013c00381f307720104021804b02121c0437f86fd0df615642aa854f0a8e0ecc1d48051010e09b40e781d90ada00542d582570c0a0614089848b08120f8422580b90d5a093426b84f104de059c0c3819b1752358c23185b708361f5c39c8a0300d202d205cc555009e012c1d483b304da00542ac86ff0e02042402181cf0b5610240f9846300820cec12182030e39021e028846303e60ee46b18043021202e404382510ada092c19d86a7021a059408884e51989059638086ff02c90446084804303e60ee42b6860304960cec89c86051ac6139466487e915c5021e23186ff15ae021c6b185b703e60ee402181090ada092c302832506761a9c08684e51692339c31a8bfe8173118c0f983b91ac6010c084856d04960cec35380b9189d01460288d6281731394086404f8ba2013c6b18463009615642a780b9088a044462584330227013c23180870dfe15542a7848b156612545d484f50c6632f2088c0b9009615642a7844503e60ee40208d630086042437e86fb0a8e0ebc1d480e709e21c542b686ad0c060c9416380510222044c1f183cf074234121e7c041021215642a3862f089e080c22b810f0e222b721d0c6ff1a360e8415c8b18822707cc07384630082044c1e6844f0e39044608481f300820f94069c495156502e60f983b90082358c02181090dfa1bec2ac854f0a8e0ecc1d480b901a6039c2788715225615b43568603064a0f3c1f083e5022604441e883a10d26081c1028243225e02421e8c5550a9e12342a384f11ac6118c2db83d0879f15542a7848d01ce151c2788d6308c616dc1e783d19692245c86143cf8a9e039c2a384f11ac6118c2db83a12192113a1d0c5550a9e123437e8d1b1992139440b8bd681a7013c0f983b90082010c08485550a9e0ebc1d483a11942034c2b6845b07a6181430183e50c5e0be465b848d058e1e2415c8b0e81a7013c0f9804102120ebc1d08715091232741f284f505f2113a05cc0b9009e358c23185b703e60ee4020804302121c0437f86fd0df60ebc1d0856d0c0a034c22d8ca105f20f940e0844f0f1232745ab87150b8a0cec36b83d081a7042402181f3077215b430185550a9e151c07384f1091a034c1d783a9058e358c37f84e51692338415c8b2481a71bfc5ea40b983e60ee402181090dfe1bf42aa854f0ada180c2468bdc809f07cc1dc86ff0dfa03d402780b901a60f3c22d8bf0879f034c05c846307ae013c07a81f307721c0437f85c508b62faa1bbc51d06f2449a069c3d708c60f3c26140b9894612641e784950a3607cc020810907ca118c1eb880b0a32358c21884330852013c37f86fd0de215642a387210fee217c38f86dd07260de41bb8457013a034c05c85c5161202ec4b140b98e021bfc53880b912c1146e60a8c1309eb042437f86fb22410f5e02585590a9e10fc1eb448983e60ee422dc043021215542a386b70ad90f5e1e78da5009e03d40f983b90082010c08486ff0aaa151c1d783a10ada181417c84b516820f942278788832b0f5c1e0404f89ea03d41e7804b0ab215542a78547075e0e84027843f08b6180430184b505f236ac0ca851a88b7010c37f86fd0aaa153c4af404f809e116c1e7804b0dfa15642aa854f075e0ea46d4843f091206545d5860b058e2c52027c3a1075e03d417c804f1ac6118c02585590a9e10fc216854f0aaa122407a8547096a297c5d380fd1679146e3198635167d1176167849515f9113e02081090c5e081a0abca0714c204f45b1408f934a28b40a28a2a81170704577404f81ea07cc1dc80410dfa1bec2a383a1034a013c045815702b2056c3568011079e1bf42a783a9011e2fcc0ca8993030a04940098c448697036402b4161879e36920afc40f2105022e045804f01ea151c1d081a5079e012c37e85590aaa153c21f81610ba2057c245819517550aae19d824a82c315541d780f5026615642a7804b087e013c02181090e021bfc37e83b302c2264c1558017002a03944ae80eb163607640e98ad90b56241c03c8c6285571bf41d783a901d60b0c58d416188c610b46b1408b809e118c6b1804b0dfa15642a7843f085a2822027c3cf009e0d2c1a78351011605842e882ab14360f3c6b1844f032a273c4ef81d90c2d113e02186ff0dfa0ebc1d486030c4e0b0c00b87a100a2273a027c3cf03e6)))) (q (q (q (ReplayFast.packedGroup 6 0x22561a981d890d71ad43074701800a18e6125824903c6079c20d83530c7113a61a984e88c730df4274c29503b110863e083be8837079c18c81e285c7005411981e4809b0fd41de403f84c2005c36f831903cd0006026871504be00fc00081c1037e157c7d782e3064a0cbc1a983311e52079c7db84e9002e38c4217815308421d843ee42e38e021c52026c03f0e2a0b8c02681f70fb5013638a825f007e013420d44cf90d622042e3887c809b1c5401f82e30c721f4412f8841009a1c5412f81d5099e005c22583a50382092c1ab832f06b222542a38e491136229443988a71bb60fd47f448a79bc60fc4800489b83823a847418db91d3a0fc40b9889a914b032c6f148958896070415e84030bca0f94264840908ea0cfe19f90048c7307e431c42e384be0b8c0f04547805a151a15ec47b0bf9075600a822110f100fe38a803f0ac60af410281d50aee0e9412f86350fa207041258357065e094c06f88951e6e3a8c6f086b71c8d225638a803f04be0af42b187d1074a08140ea824b06ae094c1ac85730aee17e4221833e91171ad446a88a700f2220215ec71504be15cc2bb857907460e940e081bf1f623ed412582bd06ae0cbc1a98359066208fc7948fb703be1ad400b88a702e638c215ec715037e07047d8825f074a0e643ed824b06ae0d641988fb70d6a0af471884370886242215ec715121e036413f403f8e2a15cc2bb857907460e940e081bf000a097c3ed824b06ae0d4c1ac833103be07dc7d88fb7047e3ed435a803f11aa229c48782bd110121e60f1835b03c92176257811c9083088c2c081e3106b001410247a5805a0f92026c715038206fc12f804d0aee1c041a9835903c217ac2f284250fb620d41118fb28e03097c12546e986b2092a20dc1e705c70d4c125404d8e2a097c1d281c1009a32942fd85f9119e11dc23f85731206106c43b807d1c8e172c171835f1225013602687da8c73097c12446358b9a08842f6c5630409172679b84331c49111e23684568887111c2a68442867f0cfc48288cd0b8e242220dc25f0835133e1d280df01c6005c23c81e706ba026220dc90f002e0d740f3404d8e2a097c0e0824b009a4012145c0151785094e48780170132077c23c822101c50136198835906a60d5c38a825f07460e6414586e9067e094c47a88d312460c0413c804d0c7218d448d841b0446047a129c71504be0d6419f833107321ba41a983570382094c2e388cf119a235c236830104f2403434488d106e7148422b4253867e0e9445388d51226094c38080790176220219fc33f0b92171446a433f867e234a180c1c1037e3eca171c715038206fc2b9811f03ce088c00b84371c610a2e198835906a60cbc1ab871504be18c4180828b05c6172419fc5cb12410c0638a81c1037e15cc08f81e70446002400b8f291f6e1d0c7188fb502e61ad445342e386620d641a983570e2a097c0e081bf0516013413c8fb2857b01e4718428b867e0e640de81c1037e233c46988c911aa225446587d50df20c040d788d706e60b8c3d287a3222e1ec415e85ed0d6a415a026c3a3067e0e941cc81c1037e1c0412988f51222229447689210faa06bc18086f512460dcc17187a30f6203ac14382891116231443e8919099e013409b4253867e0e640de86f90516171c12988a711de244c47c87ff035e0c043ea87b306e62492380c06f0e02171c48488a7122601e423680e111011c060378911120a1c0423680e110f920d62a7816108ee240a40bc72d0f911676190859d0481202e29686ee8c6b23d44918635123d202600f822903fd1ff62c390e48ff7049401e405389a6014a3f4c3ed077d1f862c08bf48fb709341aa82488faf09c414f82488fab14b437647bd865e059c3dac3610495085e0de81bf00620c2c3da82168f5f08b487c47a186761ab4358824b02d6180c1b186d3153a06123c4c4e5031222e22f3c4410bcd1dfe13387758662092a3b3c587005a1d9a3b8c24906f60c4c14d476784060c4c126837b0e3b1c741264115870a04543b1c52b03511ce622a802d070a14bc22a84570352161c237811507c51c76124829b85360d540ec4715838206f47bb4711844616042d74701914a01e446946ff83823a9237ec1ff06f6093237dc25904911b5e19a81d88abb07040df81b7036a06ec681855d121e196c62c8c290dae032c63e86f1804a17da36bc5570376154424588788cb706ec0dc801f002a196a35bc17301962192353c1250196218a32dc22100a919460dd81b50bed192e0c480cb10cd190e30b83c08c5f032c43945f784f202fa1d0c5830741156621283c0818b06d40db80c518fa01840338c59199609a42fb824302ce05ac00384d70ab2185e86984848bef34bc0308067199600041e98d3d0b6a17dc00387bf0ab117de2da81b700ce332c0da816909ae000486140c5837606dc062890f18b20194693459989424362062c24f19da06ec0da859908961a4c06280c11a0609bc00d8c290ba3083c0f78cd90ef916661278599048606ec0da81b70ab61544693806500d6316466585b184d2059c003843f0125166667683ad037606d41d880bf15ba009c00d8025193e3494614823b1a06083c2cc877317cd16660da81b920e641ac1e581f101f603f44b6455d838206f46764559837606dc62c83c1084a024a2aac5e50bce0d7c28786ce8a9f) (ReplayFast.packedGroup 6 0x9ac0f3462f8a06147c278462989ce121a284c19b16ca039c0c2c1670a120612309c3fb00420f82308c5ab063a184416345f9927a03dc49645ed852211ac2f845cf877211c422944bb861e131c09587a701a912de25d8543096d10ae05283750331109e213842b0f71143e28786c7087d1726189829503ea08fa286c30f0cd5133e29881a888fb0074090440589ce12121dbc5410a9a115a1bfc48306df434c1df43658f8e204a15ec2bd212a17f219fc2990a9e0af42a343018b0a4422176c72700750a2e01482ed040d0a162508482842f1d343e441358442005400f85730b0242440f285cd015308141c183110081000638a8301026a09c413c80010aba02a446b824b04c207f410b802d0509085e38a8301026a09c413c80010aba02a446b824b04c207f410b8315040a161c142c7890806037c0e090011c923a947f68de307e218ba10bc3010aba1c5405488d7026a09c413c824b04c200040fe80df0f120a141028587042d0a16180813504e209e438a80a904960984000855d11ae07f406f837e83fb007c00a81fd06360c542f681e484a7098412541fd80aa11f42e741b388120f8a000c301026a09dc13887150aba087c0fa800103b1060e7528ff7089a3fb209ac24d01531e2418087150aba02a4138827704f2090c09a81d900020d4c1ab832f06b20cc40fa828b03c2094c2bc857701be17e40c181c11bca37846f4888b1b59060e0e08183099e39240658ea4830707047518e470d6e3cda09ac3010e2a070410f81350306101406f80e3002e1b7c2a68479172e077c2bb8d23067d060e00f828b062218d209ac715060207f410f8135003e005402a41358e2a0c040fe821f0f12070409a80170dbe077c2b18311040a00a401681b2826b1c5418081fd0f12060c014813483071c5418081fd043e07041db81e106220c7415f82050b0e161420182851bbe39140c18ea0850b07041b2836f1bb6379c6f283ed05090dbe0e0818306dd0d960e08dad1c8239341b28e4a876f0c0438a821f0ac608141bfc2e7026907f610f831b062a077c0f080050bd902a618087150152092413081fd000a0094014802d003e0eac06f83010e2a087c1bf82010ac6079418d813486ff0eac06f87150602087c3c48315042f100c10b436f9d3a3aa4753836587e20a163348900842f07046f18e4903063a920fec715060202a410f87890aba07040ff82030ece0c4418a82e70ac60b8c0d9c4031bc63fb48008eef07e2049444341838196218c439803710d104d60e08de31d4a39243538eee815309243c483010e2a157412f825904c2098c0ec836506f60cdc1bf83350ffa19f40fe81ff004a00a400f80df0bf21bfc054821708b215042a185270da2060c09a84070365085e0548301040216140ff801f005200943fe854d0a8a154c23786d1030604d425c81b3850a06cc1db86f90522085c31480a5115e22a44608891116e16341a8836e842f06cc47188c3112e220c1a88216876f237c05288bc83fb157438a825f04b207641bd837f04c20c0411083b703fa143437f85f701ca11cc349450d813a037c18087fd013a115405443b78e2a0c04110855d04be09640ec837b0ffa0dfc13087d101be0edc2a9854308b21bfc054c50d116a02a4433450d8a1a21b405888768a1b029405488dc876f0c042ae871504be09640ec837b040e00a413082210fa2037c0e681d1066e0dfc19a83810cfa098c0e08135076e1b3428685c90c52192c3058881118223e4309888e8c970704456888510de184c4724629838221fc45f88f7111a184e05280f71ced17260e08de51c963a9c778864b1e7514360e088e311b622ac46c888311c203dc3058ef0876f0c04103800d0ada00a438a82210fa2037c3fe87890c0212dc1db86130a1a1724245428590fa21b4438886510e6220443f887b050a06bc1a8858b06dd172618087fd0a9a142c2ff84550b9221dc48a88dd113e23c448888e7122624340d986f30a320a141a888288b9307043eb43b781be070431486d1076e141c22a85c88cfb0c043fe871504c6097c3c48889044207440e6867d0fa2081c00680290ada21d434086010d0521d638a826104b2037c13181c110e919f62b485850d0219f42a584cd0da218b2444c3010ffa1c54131826104b21e240e081ff04020094014801f0b0a037c34088758a96154c2a184d5099a22e422c84f30b9322242e48875120602a4752478986021c542ae8573044616043c485ab106a235c44a824911a70964469489584e2090c44a48d78496093412f825911ab09dc0ec47d7a00a3a94054887510fa171444047898e2a0c042ae87d68b93070421685c91d461e24776488983823774774812511111f5e3eb8573112a097c469824d04ee076441a826321d611ec38848358b02088c2b9831d062e20d40f248d384be1604111857304864244100800506f6079418881d8912b088c2b982490496210408f827706222252464c26111912346238854f0492096413185fe919f11c40b048cd8afe15cc00a82370042078c1318d90919715cc38d484f8af2213a464c24904960ccc27443b78a1e0eda05dc29701760382462c2990bc922e613082630891229e1c5880a8dd31ac430186d2876f0edc37486d0914b098c2bb85ea8a5714ac0d340a98152029c455489b866609fa274c01704c21b7c01f84e903cd)) (q (ReplayFast.packedGroup 6 0x192432389ed023603dc3578cbe832715241cf86850dda064a46ec1bb036a24e41488a5091b706d40db8a53027e27ea043c1b5036e021a46cc1b5036e06e44b3813f12dd230e0b989ca9183284c09e8a6a8dc304f42808a6c8d0f06d40db81b912ea04f44b546338dee0c3c26389ff0cd9064e2a883a70d0a1b440dd81b5036e156c4df88bd1172254c0c9828905222eec8568b74832706dc4fb8551074e1a143688b790a020d440da8a4f0a3a0de40dc89890376254c37981ab0ab60ec446083970f0a218442286e10c62230c5ba85ff0b12064c5bb85a116b611a426287ba832706dc4fb8551074e1a143688b790a021a1c0da8a4f0a3a06e44c481bb12a61bcc2ae81ab0c66131c5b787210cde11a422f86b516b6064c5b383cd1a91230e0d58785104e06e44c481bb12a6155c1d6846b0bda1eec2c484c70d022dda460c1b5149e14740dc89890376254c379855703560c2c1878307151e2ddc58888bf16ea11ac460829d16d923062c485a70be22d6c41284c50e4122fe2ad83b10b4617fa45ec1b5036e1a5c34580b4917306d40db8689010f021c52a48b7893e120a45ac22d0b020ebe102805b0b5e0c541d748af871609fc2c286ee915b0a4c13648ab8a0a2bda454c00b07c20f941f3849506fd227e387848488eb102423d84750bd106ce44581b2912f147c2594151a21a0542448c27904050a7618e861d0d05039614e80e4911f019c001488d837e000a445c3e308de0f922e0c5c10c1d2226300897a910f181435848858c061b1c3574883a1be1d2484980f31103051415644238fba108a43fc617077d21f613d827303b121ee003815d013113f62a1854507ca13f41ef48778f921fb443ac485081e0f02439c2b510e3072c53c82ac90df0c9412547018aee1c02205c3bd08160f1a434c01320f916c630186c70d5e1aac1c58aaa818b135c2a881b7036a06ec2a484f109de21bc2d886f105560cec06283d302ce09bc073887100ca329c4348d0890e331244348c548b6306ec0da81b70ab61544155833b0b6121be2a8854909de13c40dd81b5036e156c155833b02ce001c437809304d210fa437c86f00c201a462e486f9902019462347098e121f92436d0c7156d21a616b90690f0643142424865a0d22adc05cc26f0171218e19282ac9053156c2ab806f0026102460c83f5013d1f5e2518ab28f73128c5204789822e046c01584b08e2b0ae416e46ff884a190a2fcc4a105ae2bf22fbc3e7041216ba25cc5570376156c0dc83ff00b9108615a82dd95e20ab2154c2b50559074e3388626813f06ec04f872712ad065e28e8379032d02861a886c0813f06e43dc8005000e074c00b8013036a06e42fc8031097203ac1df87c120d60aa460e8117059e1084050809f20d23092154c1d3000a001c00b8013097203ac2fc803105523094210809f837606d42fb83ad036a0e9c04f42a98972001400381d3002e004c15480eb077e1f2486a81cb069a1f0483585f9051a00c418583ad036a0e9c21080a105ba027e04f82c3146d0b7660481ab01a21d041cb82dd20d102860dd81b504de028405f8c188d6f15c4353c6710b5d12e6002800703a6005c00985f900620aa41d681b7074e12e461445f78bee3062210c55d084119f63e483be8bf30aa42ae83ad036a06dc1d881b910ca17e44d689c5047609042c0867d03ea045c4f480f70e06027c3e88c728cfb06dc0da89ad05520eb40dd83a7017e27640528c7d09730b0c15a89dc85530eb40dd81b5036e0ec40dc8c23024a00c464c8117055226b44e2823b03ea02fc25c89d8855306e40da8c23024a326408b8031075a06ec1d880eb055229f451b823b03ea02fc57384b9814a31e2154c3ad074e0b0a0e9c3ad037606d40db83a707620e7c3eb82a9127626b425c8a2501d6219451b81d318a50aa6003855d036a06dc154832502ce31340a384218bf21c0a154c7d7037606dc33e893308423164154916b0f3919f63eb878909721a9c62a867d0d6e0b3c37f46a78fae12e41d681bb074e0ec41cf81b90e2a305c32d805d18a6219435381f50d6d1c563eb855d0e2a108441488630f39219e8708ab690530aa462c45f9a10e0efa154c0eb055112e60dd81b9041200c402e8c16884319f400380050aae15240dd81b503720b3c08b8c490842082402e8205182e16142c38c6b0972316c25285f900622632210c005000e06e40da82cf022e3124414867d10ce088460b8125007a1ca4210486783720eb41d383b1073e314c43287b890c71c4c04f8863188d2196075804e90c700143284829836a06e451280f712f11e2600281bb036a1e2233ec67d0faf06e43dcc98b0e4f155c2a8848a8cfb1c9c0dd81b900ba305c2ab85510f7200c433e47b98aae06ec2a8848b12ad1e9e0dd81b9150a260c018894a8e4f31540038005036a06e439382cf022e312416b8c588e4f082400281bb036a06e4393892912e21bfc3c4c26f014a02fc62347278412155c1d683a70aa20ec41cf80eb009e314c0e9848b16251c560dd81b7037224cc4b48031138a1a9c13786b7059e07d462a86ff83da1b368b587828d6f06e40db8969036a26b40038005022e27a407b8c488d4f06dc0da89ad037624cc00280bf13b20294623467d89162a5a325c3f507da30aa05dc4730175165618c831104090d961fa8669077e0d942ca4635802e) (ReplayFast.packedGroup 6 0x154427c89fd13e62e2436941f5837606dc0eb813f1262226446c81b507260de40c6818b06ea0dc44df89d713ce1b6c47089f911b611ac25d803103ea270a0ebc1f90ab60ec40eb8348861b147435c41d7837207e44c4830d16ee131c187853b036e27dc0dd8953036a293c0d583a70aa20a44235837703ae1b4c41e8175032120f647d81b9131206ec4a981b5149e06dc1bc818d03160dd41b889bf09762bb459985b3005e00c42e48a8e83230644235829102ee1eea0c8c29103210dde148830f06a20ddc0c8c191031e0e5c3a088c286ef0d44280846b0522131c18787bb0a7e06341e288c2861b14ec0fc81b9131206dc4fb81bb12a606d452781930aae0eb40d583a70aa20c341858303060e2a3c5998b11117e23845ba89bf08d61e1c369867f07a2075c3188b5b0a0213141bb47878c3a2db229dc1f90ab60ec437c83498bf62dd2186c1f910c20d2418681b9131206dc4fb81bb12a606d452781930aae0eb40d583a70aa20ec41cb87b315921d0437491470f0e2d6c41e8a8f00622db429d86d30d06075c2c485a10a02203410d8b75038611ac2e380d7159e01bc136483d83f221841a4830d032620f2430c1b5149e06dc1bc8371137e23845994349836e07e44fb81b5149e0e9c2a8834906a22c4447181d6907b06e44c481b713ee06ec4a981b5149e155c0d583970f66451c3748b5b07a214ec5b646e98e821aea29dc6090c32075c28086c0861b06ec4a9828d05222a3c45f8b7483f3064c0dd81b5035606dc34381f9027a0d1449f830d0a6a14ec29b84c1098a131c5328a6714ba29ac1e7860b137e188c39e8785051a0a4451486e914d11cf62ab81b506160c1c5148a3b0c3a0f42311c557075a06d443088590dba18c433f86090c32188a305c549073e191c37743cf836a06dc1b3836d148623844df430d836a07e409e81bb127e0d1434383ad035606dc1d383cf145200c4146830b0c1626fc36d8a690df211ac402836714862384535858d02e6035c075873d147620f43c3866f061a18248ab480586160a3401883970e821902305c687061606ec0da813d127e0a3401883450356156c1d886f306da0e5c0b9874101ae11ac40243cf836a07e409e81bb127e1a1c0c981ab036e0e9c2a883cf0c160e44181830f060e290c5358a3b117e29a423588e1137e17b4318864d14ce146436e885f0e421b84471c61b0da517b60da813d037624fc1a28557075a2c743408d1f0dc229b42c486090d82215441085ec91c315241cf88df8c921bba305c1f9027a06d445d81b70c160da41b3836d1466290c4df81f583ea1b462a4839f114507d60fa8549075a0e9c2a883b1073e1b4436985b3047a1bbc32a8aae91471bbc47186ec8c1707e409e81bb036a24fc2ad83b10c160a44402c5fb14d1182e0fc813d079e06ec0da893f068a1a1c0c9855703561e141cb88590e821aec52e88051476182c53583d10c12186c37086238d8229b2305c1f9027a06d44028a3b0d0e06ec49f81ab079e0d141cb87410d7629743748a690f0a21641d385510c161b4c3118a64900b07e407586868c1707e41a2813d032606d40db86e114da2034360860b0b8e182451d8805011d1ba62ad83b10b4a17fa35dc03308d219060b980d6879f06d437c86f714d222fc53541f9836e0e9c2a883cf142a1b4c0fc8619141907e62a883a7036e0f3c50a86d10da6180c0da89b706d6228c343855b0762284c32085ff14221aec374834306820c9c4e889e30c4215b40fc89c70b1a34aa0fcc3ad0762073411e81f904991ba60db81bb126a0a44263830f0dee18242a481ab073e1e1442288e08d7706dc1e78a150aa20e9c358c6e90da119060db8551074e1b44369860311461ac42d9c549073e1d0c37743cf836a06dc4db836b037624d4343855b068e16cc50983cf0b121904263830f0dea06dc1d681ab074e1e14422866f0c12182c16389e2879f1acc18784c7079e1ab437a81b7037624d42a481ab0ab60ec41cf85ff14220a443c28397108a1d0435d88df0cd91aee42c86b30d5a064c35d86bf0cd2364c471c6050d5d1aee0db83b10ab617fc5088859108a06ec49a846b098e1bd40da89b7032615740d585bd0d761b0429f860b031e203c4e5874d21511aee2638549073e1aec470c50d11bf18c437743cf8dea06dc0dd8935036a26dc0c985490356156c1d8839f1b2e0f3c37589bf0a3a237c2c485ff14220a4484448df836a06dc4db851d0dea06ec49a81ab0db62844148846b0f0a1eec42286bb0cdd1b6e2ad83b10bf50f3e37a81b7037624d40d5855b0c620f3c2c4866d108a1e14320c289052227448568a10879f18c40c98d970dea06dc0dd89350356156c1d885ff1b0e2844148858d0b8e1e144e389d1108a19ac1e78609100a278a2d9c3470dea1acc0da81b7136e0dac0dd89350d0e064c2ab83ad0356156c1d886410d5a26fc2d985ff0d021a0c508863105221b6c4308785060e278c30e8a0c8b67064c6cb81b7037624d40da89b711be28442e285c702ae27442d98c43006600c450085a7138d16ce0dd855b0aa206e447085b30b4e43cc02a45b383760e9c1d881b900ba015c11b85b291c3006c00e8c95031232fa46fc1b7037624d40dc88bf0b42271c02e80311885190635985570a920eb41cf86410dd619fc30186ae8c831acc0da81b7136e1a1c0c981b90c82))) (q (q (ReplayFast.packedGroup 6 0x55e2ab83a70aa22c7430d88870d9d04ce0dd81b502d603ac09e893f068a1a1c0d587170f660e5c41086e9026620140b580eb027a06d45148a5d032616ec2ad83b10bde19ac2d285fc826706ec0da816b01d604f449f8345032616ec0db846508d6055c33585db011e01e409940eb82d6064c0dd81b5035606dc2ad83b10372293c4c4895302ea03ac21486450bfe1bdc263818d110a0a744df837903221b045ba418d8372262432285ff098e1bdc21481750376254c0da8a4f11f605ac0d581b7074e154436d8b7506ee0a44235819116f20de40c6818b06ea0dc436789bf09762bb42f8869d005e00c40198a8f16b60ea42e446db836a293c47d816b032615240db855b07620e7c36d8379137e17f437686ef0afa181488246db8372262432285ff098e10a407581750376254c0c981ab0ab60ec4360c6c10da316242fe46c18dee16ec40c866f16f221142ec878505122b3a322c42901d605d40dd8953037226240b581930b76155c1d681ab10c2191460886830b121af45ba87f50b422a3c02e8031187d19160b58861085203ac0ba81bb12a606d452781930b7606ac0db8885053a26fc379864516ea0a440c887850a6e21645b686c50c322de2214c1b913120c3c18385ff16221e1c0dc8989061e17fc18185f111f6064c2ab842881d70e9c30481b913120eb407582c7162105d60ba816a8d7f1b14232911a8d7b0a442358ba48d77175c45c46b988d620cc53d464f88ca01ec3db87df087119060b586b10326221430485bb036a06dc44c8641137e193c30c89f28c9f06d40db89ab06f2145c0dd893111b2155c1d681b9010e22e427c86bd109a215442d88210dba18c4340858914f627e42d185a10c9e270a358c193110a18240b585bb0aae0eb40dd81b5036e06e40a2814b125e224c4b28641137e1a5c28a836d0d6226f41a386bf109a215442d88210dba18c4340858914f626e42d185a10c9e268a358c1b5036e18644d9466b836a06dc508813d14d119a60b58557075a1a0434381bb0372168c2d0805d0cd230ec018803712b119a60da81b7138e04f451446458c8a155c1d686810376254c0dc89890b461684547864f80ba00c461d46458ab60ec433885fc8c8315241cf86eb0c8a22222ffc16b0bfe2dda05ac16b036a06dc05a462186da1b7230fd0a90e8a1c0a2ffc1b5036e23022f8c16b036a06dc5998a3d027e279a2eec7f90c1d120633484808b8f0ffc02b45c58bba2dc22d9c5850ad914ee35786ad0c0a202a28ec7ad10b11436225906e87af0a44235883e853b15241cf86ec83f315c433885a883eb15c433885aa83af33442168cd683330664348868b14dd06663f58a4e82d706d40db816b19b5064e0da81b702d6336c0da81b703ae06640a58145037225942a4839f03260a7437786530caa046c4da89a901f632c20c9c193074e15440fc86d303ea15441d386d30da10d260db81b50372259426084c7136a182c4dd41f983f206dc0eb8199029606ec0da8145125e1b6c4dc846b05221be40dc8965032606ac3048349137a13e41a386c110ae1c8426084c7136626d44dd861d0c16269c4df830707ad0d260eb8199029605140db81b511262e244d941f983ae06640a581b7036a05144498549074e15441cf85130a2a26d44df86ef0dda193c329856d0d5e1b4c30f89b2833306ec0da855b0762066449c81f908d617ec52841f983f20a760c983a70aa21ac40fa41f983ae23640fc88db098e0c3c1a481b5036e06644d5814309f6064c2ae854903560e9c2ad855107620e7c14e87211086215c2fd86ef14a218c433586090da6021c40685bd210511261e28640853b075c0da819911b2144c52681b5036e26ac4588549074e15441cf86ef0dda194c32786af0ada1b4c310842a83f30d240da819903ae06dc286829d03f2144c28a8a4d0c1626fa1a4c1b5033222c40db83a70ab615441d886f90de61bd452889bf14aa17fc2d986d2853b06d40cc81b71356075c46c8557098a292c523844906920a742154349869223740da8a510a1a06ec49c85890b4e288c01880d70e8220942f84449836a06ec49c81b71356156c2a8806f00f6112452443498ab60ec41a4450d836a06ec49c855b076211ac2348a51148e0d262d085fe83f3075c0da81b7033226ac27d81bb127223640d5855b07621c8429f8857078a07e452885ff117e16845118a47051a1aea0fcc1d7036a06dc0cc89ab09f606ec49c88d903260e9c2a8829103f218243698087101a17142e38a49011e0d24215c0eb14690d260da81bb12720eb41d3834900de035c01882cd039a288a1a4c55b0aa211220fcc1b5036e26ac1d38551014229543698619149506660cc8551074e1ac40cc819303eb1ab46d14199836e075c09f855b076206642fd89f88333075c09f81b70332275c0dd89310a2e23642a483a70aa20e7c37786ed069218c430288db098e147427c89fd0da618240fc850d0ca6195441c89f513ce1dac07e842a833307d40eb8517027e23642a481b7074e15441d8839f0dde1bb431886050692236c263851d09f227f4369860903f2143432988af0caa20e44fa809d13ce1dac07e81988a3b075c46c84c7061e06ec0db813f126211ac37c851703560e9c2a88721108619ac30486d30d5d0d260db813f11b206d40dc88e10c16279c08d80f7196107e60db8899074e) (ReplayFast.packedGroup 6 0xc606886f700f205ac0c985bb037606d40d581b711b2131c03d8609110a02d409f84fb12720a744df8515006200cc234818f019e1c841ca828910ae1b1404785d9010d00c603c81b5036e05ac0c9807b110a02d409f829d137e14540dd893909f6034446c84c70dee16ec0d5803109ca193a018c07902d602d409f81b5036e064c03d8885053a26fc28a84fb0c12034446c830f098e1bdc2dd855b0762292401880cf0bae021c3688818819f06d40dd89390356294446e846b02e900c60da8a47037624e426386f70aae156c01780311446055c20440b582d601e446c855d037606d40db89311356052405a8033019e13dc66a40cf80f205ac0da81b7135615740dd893111b202d40a48713006600c40c9807b110a0a744df83790a2e1824068830f098e1bdc2dd81ab019e035442188450e421e14232846b13e227e42ed85d7097d0356409830f098e1bdc0d5866f07ae164a067c1b7037624c40b5807911b202d401989ef0062270c0da89ab032601ec442829d137e0de428b80d1098e1bdc2dd81ab05220a2414180cf13f227344eb872f0e4216942ec87a310ae021c40080d4816b06d40db816b032601ec442829d137e01e44d58517037624c430480d111b20c3c26386f70b7606ac075818b13f202d41ca8289139a176c2ec89f10d7e021a05ac1b7035623640dd8931036a26ac28b818b13f20de405a846503321aec4f8418b852211ac05a40eb836e05ac0c9807909f213dc04389f101af1784125407b80f205ac26d81bb036e01e40b580eb027e24c403d89f90a2e034446c84c70dee064c2dd81ab07ad035603c816b0292034446c830f0aba0eb41d8802f047e172438981e90be21e7407b82ad05c101ee0db807902d603ac09f851701a2236426386f7032615240da81ab073e071406a89c3031614fc39083c510ae0a344e680d713e2175c10d807b010d0a360e281b70b760eb41d385d9010e20048a189da81af06ec0db89310aae156c144807d01ae00bc01989ef0b4a102210dc1c50b7606dc2ed85d7097e1b0c043418b80f205ac075813f036e03544e181bb126211a44f785a5026503560c9816b00f204fc0e281bb036e24c428b80d111b20c3c26386f70a9206d40d5839f01aa11944f885d7010e062c03dc6850d1201ea0c5c13f036e06ec49881ab11b2145c0e280d508ca27c42eb80870bb612fc018828d0b760664361818b10a61d5c09541c5836e13e427b80870bae27c206ac031051a02d605a853f078a03520ccc1bb036e24c42dd81ab0a7211944f885db0bae12fc043878510b21b0a0c8c58d14f503ae0b58079036a06dc07589aa82af06d40dd8939035616242d28156831f00cc2348175889214fa0abc6b914a104ce2ad83b10bf9034603c816b01a204fc0da814514a606e44b7813314961874215413382d601e4068814501d704fc0da85570aa2124c52540d180f205ac099864101a203ac0db85570aa2124c4f940eb875a155c03c86410d061624075863102d606ec0da81b70372052c497896502ae268c01881751372168402e8c3a82eb06d40dc81b702d601e40a58965037624bc018828d061605340c985bb0aba06ac37c846b14f6206c412882710b61d043c580d70436437c84587490e6605d41a489bf0d2e18820bac72109ee42a40e2808281a305ac03c8133075a155c32086830b12064c2dd80d107a205d42ae81bb036a06ac0db88d9126226ac4fc89ef0292145c37c846b14f61314412872109ee428a0bac3ad0aae01e432086830b1205ac0c985bb0aba06ec0da81ab036e06e40a6814b125e25944dc89ad0df211ac53d84c51042000c3e481570fee13dc1e0415780f205ac0da81b70a2a144c4df860b136904ce0da81b711b6052c4dd40eb80f2155c1d686410cfd034603c8557075a06dc06889fb0c821fd2068c07902d6155c1d681b5036e052c4dd86b10fe902d60c4818f0e7e04aa03cc1b700f21c9c506407b8dda26fa03cc16b032616ec2ae81bb036a03ac343813d127e055c03d813307220ca41b483cf0bfe131c03c80b50dc22034429885510b21d5c38f8175089204ac0b9845f07b203420bac16b01d604f40da81bb127e1a1c0ab807b0266064c2dd832900f21b8405a880d10ae1ba452e885510420da45198367148600bc0188a290b9216242d28a7b0cd501e60b580eb0d0e04f40ab807b026606d40db836d137e0da45198367148606ec49f8345032616ec0ba866b00f2023c2ef81b5117615241cf818d8dda1bbc32a910880f311ac03c82550f261ffc3a0881d01ae17cc01780310b1217245144175836a22ec2a4855b07620e7c2e985fd0dda1c6c377407b837606d40b580eb027a24fc0c981b70df21bd43358a6d0bae1764530809700f6302a0abc1bb036a05ac075813d127e064c2a481b7073e0a24148808f0cd6176445181bb036a05ac075813d127e0a443358193036e0a2404785db14c201ec2ec80b50d5a066454e8c6e826706d40b580eb027a0d1434381ab036e0e9c2a881330a6a14dc26084c7098a299c53285ff14ba182c39e89bf0f0a188c34288bd0c321b3a099c1b502d603ac09e8687032616ec0db813306060c3c1838a430bfe28ec47089bf02ae02d437088bd101a215c426885b02ea1464533864d0cd217b43354175837606d40b580eb027a24fc0d5872108d61b7433586310cd1)) (q (ReplayFast.packedGroup 6 0xefc21283e702d60f8424a84290fc6120a214c563213a1fe40e481cb0c1e082412786b30406153c2f442cb9d3e139474141079d96123c22d8e8f1d62158c083857b0852174c28a802905960efc02787c90f8a08243cf90bf040a0b3c1799065116e3aa2165c56707de0fb46df8eb51d420b2c74284e5133214ee1928a9c8a2b39e42f884e30a7510a60de84a1050a173c2f78514820f158c2b785d3085217fc014860b0c22041c1df8b130f92167c3cf85da820f00a42b785670ac60f9c1f78dc1002608b402d8205020e0042308c4891d71182e74f84891d4517fe73c84891cf910a60de84a10852173a2f9d09d210e1fe40e48591877e164430645f19cf612142f7c3ed06dd17b65a8860e8bc31de43ce85df839208242edd0cf20c917663f187ed213a175e3cf88728b8b00041e844e987de0efa22dce971d1e13a40df8eb91d961224762856f1d8617142dc8ecd153a0c9419d8e8708b63a922e2d0c30ac213943e380d70b8913a675c8ecb09d23a922e9c2b71d49173e0af8bc109423ab22e5c561101e1f1c86183c1081e000a255c02b07f212ac1f145c98ef207222e2c5671d0e370c1658e7e8b2708442c945a58b4a17063f688508b4b01ac001453b9d022a7413482ab064a39d422d8e76885310a429d459385be07c484c83b488532acc15d84288b1f048c01e45158a2a3ad22c5d0f5077d15761f7820f077e0bfc3e0824f20d6092413781ee8a7f159c00990cc8a773adc28ac1bd0a2a120a29cc20f17ce07bc29bc24f107514d61f680ea82bf06f40ca815f2185146627290c28a2f42743cb8aac8a2b1f8c843842b078113ee1f384c489eb00841fd83e289e71394035870c89d306f4267879d0f8e431443a8712899f0adc2c744c5895e124601583e2891f12442a5848e898309bc8a444bf87da1b3454844bb85ae2192244c5b7133511ae0358e8288d30adc232c46508520f043e487c521aa200c2e081ca88cb06f4850880f032a200c86a860f0b96072a22fc88d101d116e15b84e51331112620c864288571034208889e8853170c2df81cb0c1e0f5e401877687a316dc4ca43cf879e16e42da8eb6879f3afc2db8ec8878b138c2dc90c2875308441f6804e872f439c5ff8395817241a21c9c86304950e4624a82cf0cce19821c7c2650ee90de619584e714810dde279803086eb0adc1b8c32b09ce26621b6c7ed08090da60798a7502e21e6a1a5c1c1118d0d260e09134868b0dec17c43418ad21842194c4ff0c750c2e0d88632860f070444741fd844207f2181c37d09d10b8603084f48597004c244429d84ee1bf2148c7670ff90a3613886fa8513004c1a54079898e01e20fcc57d03f107d62be81f4814314040504283804a224210dc2630e01042e18a810a839b15f416541c58ae621020d5c06b08b506662b9871083271404406408f8052023a0c8c5870f49063e29685ce831b15fc309418b8aee18d20bac38d099d05ae2c38724826b196c09a415780523332075d097093e1f3206bc3f5077d03561028207043e087446a40d18772161c2b640cf8af20b040f040b5856a0722047c58505e6081a043c5070d9d01f61d583a5058501ee88286d280f30c3c33640318a9206d40db839f02d6021c4df88a3036a06dc0b58087137e01e4018814b028a064c03e807b0a2626d40478893053a1a742b685df0495023e2a4839f0ca61bba03ec685053901ee0da81b702d6021c4df80d100f200c40a281b90296259426381bb125e1bdc0c985bb0a9206ac1cf80b5071e0d9c4d480cf00f626f436188570e42117c4d8853b0dd901ee0c980d10dee05ac03c8031028a052c0da81b9036e259426380b5071e021c4df83671352033c03d8795072606ec49788930b7615241cf80d7135e01f404785df031901f603e8254819f06d40db889309f213dc4de89af0a920e7c37686ef0caa171205ac1b5036e05ac04389bf01a201e401881450372052c4b2830f098e06ec49788930dee064c2dd85570a9206ac2ad839f016a033c047834300f613e427b89bd135e175c4dc86bd0b12162c4d686ed0dde17142c183fe80f721642dd81b5035606dc29f86c300f626f2067c1b7037606d449781ab019e14fc232846b135e176c4dc40cf836a06dc06a40b581a205ac03c8031028a06d40dc81b70296259418781bb125e1bdc0c981ab019e023c05a80d589f213dc4de85e1135d02d60b581b7036a01e4018814b0356034437b8145037624bc0dc8965061e033c0478087137e131c44981930b7615241d683b1073e02d44de807b0fee20842ec85df13720a4435c81910f7616244d183410dda1bbc4d3869d039a15b42c2823c819f0d0c1448784816b03440b58079006205140da81b9036e052c4b2830f098e06ec49786f7032616ec0d583470d861e1442b829105121c844dc808f08ca176c4d7408781a205ac03c8031028a06d40dc81b70296259418784c7037624bc37b81930b7606ac34b851506da021c4de84f9068e1b0c42b88590e421e14232846b051226bc4dc85db011d021e018836d00f2145434b80d102d605140da81b9036e052c4b2830f037624bc37b81930356021c27b89af0bae17844dc808f05220d0c8444087832605ac03c8031028a052c03d836d0a2a1a5c06881b5037206dc4b284c70dee06ac56d407b836e06ec0da892f08ca11ac4d785d71371) (ReplayFast.packedGroup 6 0x1d343cf90bf1006158424288130aee15d443082b901e64194156860f06a20d9c34c81450326147628e832c90c3216c7c848138fd60fb41df87c5217e12143e4879f0d06020c0e08efd10b6039c7c68f490af2223c82086bf057222340a682ac8fd7020c1c986dd08631fac2bb84308fd740d42b98f8c8dbb0ae42eb85d910b61e2c3e4882f116e121424183e90e960f04306851309ee0c2c07846bf9f921e9475b45bfa0f219aa218c56f1f150e4e1c9856f0ae241021c9d0350aea40e2041c1c10726020c082c06b20e1020e082857301060e4c0e082b9086216f472f83ed0fd60efc70c87c90f4a1d343cf8e3501e60ab40a0888c8b7b10dc2cdc6bf215110c604182b9020a094c1928823055a1e743cb87c70ff216fc1e04105810618241c981390b76041422182b902ca05fc2348e2d086e05cc4ef4105810618241c9813903820ae423487eb020e18240b285bb0af60704074848f020a0efc58987c50f8e166c4018561164616f430741058786002c1f383ef1ba20364144810508620302041c0830d8b15e48234083872604e42dd86c50886020c2c48571109a399421b816502fe05cc15a89de81071b141c981c101060fb443088131c59020e3628393109a397c21b806304a20ad40b981cb01061cd43bc46c58dba1624426857107260704005885b0f160ad41f383ef0e9645346fe80f10d8a041a422c7ef0e5d1b761c986dd07da0efc3e488438bae3e3a36ec1c10016213415a885b0f160f9c1f7874b229a37dc0788eb50d8b048c144439383820f447a586c501ce21144218579091e15cc36e85bb088615cc15c8393086e397c3438e2087272c541e081db0f921e7c1c948458d8a211415c8865084a21c6130887b04a521961e087c90f3e21664318252908b039c36285790ae61b74421c1c107a11b76780868720711b160e088430d8a0f4478f46c5908616ec0e0800b01ce2114304857b07a2158c3628ed3094217e457e86dd1ec521160738843038221641f688450d063b4a42cc84303820f44426cf910ae23e2a421c84d08d2210c0e088451e95210e42c8842909b2184234884c90c30fb442dc5d70cf92136073884d10b316dc42bc1c10dc1213642b8571109a3c0242bcefb109b176414248458b6e10b484648439e9a15c47a348418002428a39bc73701051eee15a81bd0f7520fe29781a48f9b1c4c3e6483d8e82084441dc77d1073427405a47bb8e261eea30fc063037a0aec30f48339de2039c79d4827904e039c79487a51d05209e77087a51ced209621b90d69043018c001468d83821a3240ec7450f2d1ed621b916882ff05fc1ab87b490370b5c40cc7830f3a219240bc0670da5204e21b806319a920360738f528fff1ffc7aa480b8d3a1212402c4371a1d200603187128fff039c78447f78f3a0ab2261c4a505b6130a3fac2d7072f06fc1cb880e8fd7019c15c888f2106428c41785bf8b7e183a3e6c2b70f75119615d84648c6b0adc31a47cb856a1efe16b820f222a07223ddc7790f3a21c23d9c2d70c470ad431147ad8b6a298a3d2c00b0e3d1e8e00085608f3708443bc87830f2b071c29b8a908f27002c2f0478b8f3a1de4439474184221d023c3cbe10f311e1626b89988ee30984155476b8412432a3b3c4e70b6a430a3a0c2d703e11cfe09181008e7b0ba410347338192015a393c0f501d11c363868f1a8e4b128485b866a8e47048c07847219e72039c777471f8ca21c4238bcd791fa61c462b182790fa20a0c3b88a0e8e1f43543cf88708e1b039c767470984f2023a382ced901ce3c92380c203040e0c4c12046fd84221dba37dc27904911be63f28a410def4464375c1470205175e86a85d68dd30bcc10246e1a142459c84e909310e51b7611690ce88cf0ad423346db857203c2369c00311061b463f684848d9b139403585b70d1310b43448aba8d8b3b4c1b78dd08b4b12842d246c189ca01ac44f446d89ca21fa218c54108da10c22a0c5410a9a114a35fc21707811af635c8df48d7716d481146b9842a00f609283f501ae205c01e46b189420f2a1b4c00705760da2356c4251a751a760a180f28d37128438482848d2f1c1406b468d8e1e0a12344d0810f851a1e1f68683877e1f2c33544bf87da084425f853705fd19ae25083c88a23024404a8511225512ce2ab84b2887b10f40f946698ace026a331c5b70f7d11b6236843e8cab02445bd80988ca7002c00383fb00b511e61fa8215009d0e960db81bb01210b2e1f682ca86bb0d741ad8479074a0d741ad80e30121193e3fc864d8002459a322c72b0ef1190611381d886df0a141f7836e8c771ad434d463585ae188a319c28f078d188e8328af30f32093c8358cef049118868598482820f0594083461d87de013a30dd165078118663e983c888f3026423c80908c270dec0ec460b86f6182a308c399074a0e8c17c82410409182e1be87fc8bff0d5c89545f1a0ca17be07d80f08bb7076417485ce8ba7007c10245cf845208120d4c3890351167e0e486630eed153e0cb87231089116e0b8809885970fbc6df410788b60b2c0834515826204944c042cb85963b2a214d0d50f3e177a165c02d1d1e06f42b185d30a2a15ec21487c90f8a1f1c86a879f217e200c2b081c90396183c104824f040a0b3c24290650d1a0b2c1558eaa8a2b15bc3088ec48853174c01685630782))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20c1b480bb1df1033612782aa8177033421a806b017505061d08053017a023a095c42f1c3902ee05d8ff6819b02ec1b48720817721d40a083690ac622e444c88a90e9a1e7c41685db0c120ae45c8860f091e03cc07880ed055a18341878367098e0c9428083470dea093412581db01760cb4342868b16520e2c3ea40bb8f561ea43ac87690f6204ac0bc80cd00de02ec4a441db83b605922edc14106d2176c0738f250af23d6a2edc8f51db1173e454844b0bb507460038a9d04d207420a0c14100d62302218c00704c2094c0e8c325055a1e743a587c701e623841e0414585ce173a0a0c141113220b445c879f0e9a0da42eb871708620ae4307860d06e203c407982ad061e131c0a28193090a214c3f18757210e035c095405385e612bc262820500a6046a0a0c1410ac6002c36282b90b7a210c45c879f17220ab416783250496094c0e882051c691b163628843908622e20a0c8f70af2050482348f791ee050615c88c1113222e43ce874d028123060e088c091ef23dc43a81ae91ef3e3c44c879a91eb15e478848f185ae2ef2477c261117a094a45dd14911762a722c8c7990f3a1e5c83587c70ff216440f8486785ae219a476c3f519a910f615c834a887710ec21e48e78576166e217859a91cb049407848e38b6e3f2a470c42508b51146256845107c911263bc80b486d300041b488e10f4a11242b048e180021e541b4487591321e2a3cac79521451e963e390c510e91e56001842b101d112621584488bb713946028a188bab069405f453b837a420a25dc001000510d600088c086d310d41b48577207d0e4e13885da86d314ec1b483931d1a22e43cf90e71ee21e9425d8f62872714ec1b48392820f041c70c458d97821f1c6a94393886a17543d2858d0aea0e4c45c90d521ce1fac4198faf0dbb08443ca46bf8a6e071a1c9c3930dba3fe22c6c4351fea1afc41e858d0725175675b8e9f0aea3aec2c6c7eb11710da621a83690e2e14ec45c879f1f1a00047b8800300c238b454e82b910c50da60de853b086a22e43a690d50006018447085751132175c2478165105a3fe44198e4305761dbc1b4860d0baa1632470c5d71fe916362c68b2291ab0b5c7de453b886a020c29d90111efa23542b7900f107a3f9a29dc435010640447f38f7d0aea15bc80a900f056e1f342f980610f2e394429d8aac91bb018c73148c780c6386221ac8c70b6e10d47fb42fd80160bf246dc24f04de265a463c001118d23560418ead0f4a3ee2463c435118d094612888d4918f0f4404188c71fcd176e13b85da91b301a483848d580c61cde21b81730e6e0f02463c8990ac1230e1b186aa9183000c45c443583820f4421a48bf82aa03f455b475d8eba0552451caf9092a274a21ac8a3086a03d407482b90be2109421b88711cc517c655983c10f921d343cf85f0917b092445dc32517290ed625182db17a20ed245cc5631163002c42d48af8312444424245158a2a373a451c6c5086b10d47c7485b8fda1f2442d48998ac6002c449c7c7218a216e6c083be886b0ad407a80e90272020c2b1800b0f16216c2ec874b0f8e0f9c24180f301e20f0424a8499093a03ec21a83e3104f2bfc386cd4506511a260a48486882b3dfc2b88f84875300048614083800210541d485730aee020c34488a30b6e10b455d8893211a209a279c001210510561d485730aee020c20a86871ffd105634388b11fe50ea620a83a909e6020c7b88f750e1a15bc7b988930fd110561d484f301063dd42b786871ee50ea620a84f30751224e3e2858ba17e2f121d4c1bd0106002c34485750ade0ea42c586890ade020c36088268753158c7748ff31ff20fb43f482bb0f8a0ea402790bf1f5e082445b820505e63fea344c0831dda039c79b80830d823fd220ac689037a0a1420a869b0fda105c00148339fea15bc7f94689810613cc7fa856f112513ce27980831ee216dc419870d00d61394344483389e6020c4588f70884701ac226888f084513ce45784f28ecb084469844f388ca22642db842d0eca06f42794765810620cc2b88765104f3bac0738f348ecb020c1f68d0f0eca1f1c3cd8826913306f40418ee91ff2039c2b88f331fe60fb41df87c9111e3a7c04184bf113122c621690f6915f228c2db81bd082b128420a48a381063fda44fcfc70ae23f3244cc7a51f5d224e3438ff291230b5c3898818910f0cdc12644158ac243bc86286b1090e105484148178382205a441ced301ce3c7a406c80d1e0d1f360e087cc90cb03cc0a186d2909b04e407447418e82429c55b48138f0e2ada3f5c2b70e1d1c9e09c872687b311341ec47178e2e15dc2bc90408e2f3e342ba8f908363070489e41af909a15cc2bc903881db06bc0d880ec80f301e4552812a8dbb20f47e6414181e60504156408383821fac041858b87da0efc3e287c7217e158424284130b15020e3f580830e2e15bc2bb81c10dba204c76a80e70d823c82409c6dd0ade15dc2fc868d10ca3d9238bc0830ade15d42bb87eb10c23e62041c7eb0106204c0e086dd110615cc38b8f0701ce1b047a947178bf21a3438b80691d81220e0e088831dae039c3608f22910717e43468f6710cb01a43d28e8e90271fac041886510c2204a432c5730af24152430c1c10bae1e2c43b871290273e7c2b88f968fd7020c0e087eb07da0efc3e487c50f8e) (ReplayFast.packedGroup 6 0xe4073887f01062344426888319a218e2468c0831e4e33a431c487f90fe234420283710fce1f640d582b920812346236904490ff3d247ac884d89c621fa31cc00704c618e2095c84d120a244c2c18083001e15b430088d10382002c486885b01d21e7c48b812b1da62444780412b89c612143f1908712363b6c15c83c103a204aa48dc083000e098c12581e708360cbc163491780723b5c40689171df923462c4891b0106001c45488d11db1243648d800b1dbe243478b491b80723c3248bc039195a020c27184850fca1fb4835800300ca01a47118e7d0dbe098401f8209046221e40f7826f10d50dde1cf8551074e0cf41bb40538b06002c0738052922b098c0f34913920a160c4898915122e13141f383bf0f8a42fc242840509ca3f4248cc2b906e1245e4268912922b244c09c89149227160c01c8083001e002c2b68601122624547968f19121a3cc248ac5830016014c074490d90b60ae43cf890c9227020c2c1800f0ada180407380390016216c3cf8f0d1db23c44488c2b9121b0ab4131886e92131f1c06b49079e2a16e477f48d191a2098c2aa81e6920b020c2c188b9801e4422244d0e721aa1b7201cc03909111bb64478ea4877714a437641bd8b6e0eea01cc039056a06f445c85870b061c3c3e4880f0b6e238c82482d90782170c57f43bb8f921f741dd48f9801623de2eb885a917322e4458435d86ba0b0a2cfc2b505061f4410482cf0b3d12267fb8489007123d615a80070e9a43543cf80f3039641940b8824f05ae026471a48b98bae00e2451cee501ce3cba157c2af0fa11a263448be890cb135c86d485f80ce062410b90de90a7161c7e547c3859e046a3aec06703121d7486f472d8f3e435400585de807300e4366872d1f1d1f066b588c91ccd1cde68e88c91c7d1cb601c817f0e5a020c69988c91c911cb601c81c107a205fc30bc0831ac2232473140ef8fca1fb4835879f00bf07c402f90b0807300e42c1858701de3ddc7d3870511ee3da22c6c483218a2062077c0390b0e020c2c686170e42128c55984370e5a06fc077472d8c2e0f447fb46178072161c2c181c107a2163430b8f4b1f96039c47c8efe8c2f2f0425182de8b1b00e42c185871fbe06fc1e89048842f1d4408140ef9a2a232471d406d80da085c06b406d8106001c077403980da22e42e280390b1a0b7c041800b000e05fc30b80a904461b7c62e4617810622a4003800b007a1a2c81b8dfb01ae1f1485f8483092a16f644581b30a86115a2c6c03901063b8c0738f2b02fe1da217ec2b106e105fe041800700c605fa038c4a30c4242f201ec65b10a500e601c85b7085a2aec3e187c50fb242fc17e84e30b1a10b42db8abb0f861f643e290bf05fa138c3e087290106003c00588a31566019424a84a307c60f9c038803d056217c48069109201500f6041800703ca079c104822104c200f46da458d8106003c7f0856d0c063f744608fb280733f2c2c680f50b76020c00580070002219401c458d8106002c0038d6110a6216c6fd874d01df049401e805f01e101c604185bb01ea01c400380ef056217c480040ef83ca079c104822104c21fec6d940718016001c43240398106002c0038d5910b6214c001872d0e9a37dc09280f101de0ac40f281e70412098401c80711cbd13ee0e0858c88872aec2718616861b00042c6417f8b7a2bac39b406d80da05fc16f81bf07a10b7e77f80e71e9505fe45c81bf0d9a0b7c0bf87671ff905fe16f86cd027216ec041800f155e123c69388c90886390c0bf843702e6281216fc6cd027203a416f904b0b6a101419587e3215e421c82484fb077d0b7e005885b0f3e1b34041800f155e442482482d91722411a036c8b90e4e01b42db88f480db020c00788f50ada16d40df8903120a3fec16f84a31566120c21b87e50fda4464835883100062fa4834863f061a02ac036885e920b18147fe49038106002c00382d710b6439c3cf909a821b002c16b810d10b524061f387fa91f716d482548f98b6e412447bc81b09462ae247ac1bf0b19238613081e691830ae42f8458d801616342b048b991721c14041800f1f1e10b455d8ab30f8a128c85f8fa7090a44242718fa891731b347c746c9860e216a315c62b0c4e1b24245489987ee17ea43cc1d910fa21d619a824490d70cbc1328244875f08b41d74865844602a410281e503c621e41cf855b075a0b1c85681f505f1214e0ea91030442173410281e505260e0c2ca81d8877710b403583ba90870ae44354043808607c2054d0910446079405481e28f57165402047699a12232471a475985ae1eb23abc1c1217610c238bc6a90deb0e0437746c5919209841d2468b8016176e3288279052110c616b834b00be07c20edc2d91031050640790e703b5014e029808f02820e8429781a6861f16dc216806b13a5076e85782d9064a0d2c1268109856209bc08481e481770b5c842408383b6039c05d80831e82020c18780bb1fd9105620a85790ae6407a187c30f08620ad405d80830f1617643a584852152139472881d1202110c605d80830bb615dc2bc9011204a0ae42cd84311ca9176e05d80831f023df42ba8f850572166c0e88e2a861f00041878435856a1e2c2ec874b10ca1212187c001061d0da63668f7c861f020c05d830f07a215e405d8083202a0ae42de84311ca10c3e1e88f7c83b7)) (q (ReplayFast.packedGroup 6 0xf8c086800b000e043c15a81ad05b242c457f834b0f3a1e7c127874b0f8e431442d86bf01e60f04242857f042205c403f8425081a026472f41ad856a0f0c0d6870f0fda1f24242848307820efc26d84e109ca12f423084a71ad235b442241ad856a1c3c3f687c9090a120c1e083bf097a144c27b8461084e065e78180e71e9d043e1f1805f021a065c2bf8fa705b218540d6813901d2182415c8b91091e05943ce8b0f0e96431408780f3090a04fc51c41ad87c61cbc02f810d007206b401c808300163e447c68f9508da1b1c1928d290f3a1f1c86283c1077e120c21283e7092a178c46783de835b1cbc27284851f3a3e947d487ed08da1e7c67a419787c6017c0868fa705b2002c42d90e70f3e049e1ca8d2881570b5c0e084a309061f943f6911920d620c43cf800317d204045f281f10c7e42c485e81ad06d6049c05582810de6065c159876c8d7f1afc694832504960934127826f038e43b485a46bf8f321e5c835909d0d7e42d2296c4a30a591a261c686ee8a5b1d4c8628688835716e40d544578f3a42c21f1c05f021a07041f184571ed20ad42f8870f0fda121424184a3101e10347e7445787c604340e0803900161ca415a88f90ad215fc38787ed0f92203c242848307820efc26b8495081a0f9c48a8fcf1f923f1c1ef83e508ae3f447e686c7028214b4354472987c6017c7b445598ab217aa2cdc4a30c422fba236c5b10499115e15b8ac70e1e20ba1f1c59b021a017c2c380f508da1a2c39484a309061f8c843800b11520efc1f383e30a4e12d42a984568e5307040058e91122601a47c9471789460b6c0e090df06921d448498103029642f22cdc58700be11b42cd87170e520cac20287ed0f3e2adc16787d1060e3a3a394c58708da1a2c749800b0d911c5e2c3846d0c2b017c382459b8b0e017c041800f0ada180c2cd86150b0e11b47c785871152112c236806b09ca12143f387d9083a10bc7d28e2f0572074230ac58708da00e47ce459b8b0e11b438244818382107a1f9cd150c723f52170d10f02a505063638717110903be363862c80bf070c08680390106001c02f83f30282161c2bf88bf026603bc821414187e6017c07a8141021a00e430a904309460b844818fc885c300e40418d5f11923984821800f0016001c01e868b122223446fc8eb7206a2abc1fa82e1090241021f9c05f021a00e4041800707e6161c2bf859b026603bc82e43f38282043402f8615001e03d401c800b0e52216c0748aaf0f3e0aac130905d05b6128c5c88ab3085e39b202fc1c3021a00e404183f30b0e15fc40688bf0266410c6af87ef11923984031805e901b00e404181331e1a362c07388c91eae39ac3f8c4e5085e190a2cdc1331fa90fce0a0810d0072003c00583f310b61e7c2cd861520861fbc16c8d2917220cac8208aaf20891fbe77e80e71e91166e005885b0f3e22a422581c30072020c00785b90c2a3c340738f5700d6139424287e70fb210742178867155e21fc15c90b109f7364c4648e6e87e700e4005885b07e618547e48efd0d16039c75b83071e910fce30a83f289bb0ae42cd43f39152112c04180391e1a039c7ab806b09ca12143f387d9083a10bc6c588c91cd5050608680390106001c47a814109f615fc3ab81c102660fca26cd0931982113a077c4a309060b5c07743f3883e3f620d8c1250201050647a810d038200e40418007036213ec2bf8133208605047e441b191ea04340e08039078613ec2bf87ef026614640d8880c8267020c31c8133121906c60e08083000e430c2b081b11782050426e84d90f8e12f41f9842707811fbe0e0851911451856041800f000e18e413186150e8d1cbe1958405216634a2213c4a70fde1fc421380e719ca338c3974427997232ec21349159e56039c77146158ada15442ad81e7074a110430a85ea80bf0b640e08083000e1c4c3c1879d00bd06ae2b090c50355243604180070c72098c48649118016001c6554815873e0e9c40a41ab90a2139403581aa921b15442ad83a50bcd23d62c384fa8fef0ad43964793921a1fda3a7c2b50f251d1e003874682571d3c832410d8256160c041800f122215b430286010e52043448a88f512463d8a48ac72908da3e3a086c00b10b61e7c86a85b9122a21cc7d5810d1edd24562368fa88e5300e404181c31206245439488bf917e3f22394c915010600e4005800711a200f43948c2f0c7124564818039010616e448a8fdb1a4218e248ac5b9010600e4005800711a200f4394891491eb002c15a885b0be21d3486a842501e6072c03f88f4924704347c84921856a419448fc79f10b5246e0058912922b310c31c49019a1a18e23a3c63904c60e9c1d689d48e53020c0058007024a245415880f10e8e1d2c3a287290f3a1f8c8328483059e125410283e30412240248bce05187e02a2236c00b08d9244e001885a9223160c27d490d83821c4a482c1c10d81234681f85b920bd22fe68486391ec50bf67b18fd11c6a0bf40c5487f9f3e363c4648e6c90cf365c7d188c91ce121360e088668a1b443484988be8257160c47c812a88db0ad4396885a87cb0ad41b841ab892a14341f2412b8b0604ac26283e70742112c041800f0ada181430080e7007221fc426846d0656139c24283710fce0ac415c910d0fb2054c0d58e6503163e42236c08308da3e546b98638909b) (ReplayFast.packedGroup 6 0x2c00383a9068a16142d9803d875e00f448b43af9f320ebc6e943458106003c1a287431a1a3d9448088c91fa610dc71b4345868a3daa1d4c2850fc61fb43cf87f90572183c15686910d1e430a1a2c42501061d1c4388fd7086e38f2098c0a9050a431440d40a981ea03a400080390106003c00580070152116c24c849b1f06194c098806d09b62e5c1a282db0946107c1d48482868b002c6a88df511ae08842e68345048607fa26dc0070016003c041803901ea3e0c329813109b60ed481544db8072020c6a8903108da232446084371cb504c607a84b709b615b43038b97007a04c46f690211a8e049416d84a311ae0d144c344db8b02407224dc03909b61f5c7e14499856a1c3c01c87ed090a120c27184a3202d116e0548153000200e40418007015601dc7c3846d0b6a1d5a054c1530072020c007845b093202a42d98fbe8153116c05480f501d200e4041800b000e126c460842509b61614270806d007a21c43a38daf086e37ba270c0391f05126e041800b000e3f047c2858500da00f46f940a98072020c00780a90e8616cc7dd40a98c6203d407480390106002c003848f01520ae4460830b084a0b3c26d8585040a126c11184e110e210dc72944db884a020c7b0852d10e210dc71940a9a03e15f4054449b81ea3dfc0b281cd045a1452054d01f1f823e146a780a8893300e415a85f109361614396874f0fda1f243a5848509060efc07980f109c6137c24c846101f6209a24dc2b500721c3c3f6848509c63ee222dc0010072020c03b87f50d76352c31c8f8288730ae42c88b9086170ae457e88c1172212743ce87970e961f1c3fc80f301e20efc30684ff08c20c2a03bc2d70072001c15a8aff0be2419412784250f3a1e7c3a5871310ee03cc03b845b1ca1103614e81d887531f943f688310f3e18fc34a90bc82bf127c16c858c82a7057c0a980010106103436083a8881b054c09c80010106208414088251f2a185482243a99f2a35cc4648e6882bf0ea40a9800102be10343608ffc881b054c00085d70fda1f2424186c1078212141df849b092e35c46ba84db07d20ad43db86d30fbe018c0a682dd0b8610e21f9c06b09ca0d220afc15310ae057c7fe407f85ae01fa1d4c1530072020c09c83a91f1218548148d5502fe232472e43a982a600e47f88001056a1c3c140901882a70ea42dc8ff707e60ea40a984e7090a1f8c84383bf07da1fb4000888f07de16e420643f389f60f941d485b501060fca27dc15309ce0cac40886ed027200041f283a90b7216d424287e30fda421c41083bf07da020c37e872909f63e82394c6151f251bf600787430a791bce39b8f6c8ddb04e404183e5075216d448c8fa50c2a416a1d4c4e707510fce1f98f688dbb160405446a78c0219c4312463b8b6a18ea345c8d51ded194e2c089108b6718042d9436984f21f6c1b4462385b61ee21b4ca0f0fa20dec19e41538d1600e431184e7090a1f9c8868083000e1b141b481528c47139c24287e3210e188c55d865282a73fac0a98e548d17139c24290bf0272000401c80830c2a194c2dc90a08ca73f9c1f28f7c86d3139c24287e3210e0f0401c8083157610dc7f38d431ca20f9446483688c473fac1f28f808c2b18e4131881482a70cac0a945cf911a19f22c9cccf1e7e18e478e453d9ab240d431c8f8a8a5b3ef468386391ec113866a3901b0c723dfa236cd5108da409a26cc4e709ca4062236c6391f0d10366fd90371d720f7e2c0822d05050e562739018861b16e480941959e861b0480b417783e21e0c087c52d0e2500e602f810f00723fdc00083e30a3100e602f81770b0e15fc0878039200a04cc0ca42ff8b723d7a0cac19501ea1c820cac0e91eee3fdc00083e30502065486190d5084a10bc27182ff1c9e21ec12542ff849e09a40e38e3104223912087c1770afe160c2c3805f00720c341ca813901d2401408782ff1ff63dc47fc8ff31f5e0f5e15d821103920f5c56342ff80020a0486a90091eee3ecc37e9000821f1dfc041846d0d8e0c9419b810f1ee23fcc7d7821105fe0924462853c85ff349c0058007049e097413481c705fe0764721877907ce0fd403181730e6a3774040812d0e65043e00084e505021d843768153021e09a4724439582664012186c1770afe160c2c3805f007240140998f3901ce0cec2368a9d1eee3bbc1598ffb1ff23fcc7d784a30b250ace000834d0f290a063f687c9101e121420683c082ef017c140817701ea03a41598ff707c60c32159c083001e296419d82ab0e8e2a7412788b121aa0e541ef82b3094f01a40308e4287bf3a9c53a8e8a872b439c86a874d00021a2c00183df069b0194724417780be0e540bb8ff707c6173a0bbc28100be020c0078a59091e1d1c007808314b222c486a874d02ca1a142b68039084e3dc47fc82bb0ede29d485480f3050e093c1a6817704aa092c3c886a310aa1b0c593442780021b021f1c5b920190f7e7fc8faf1ee21b7415d876f1fe603c4104820f0246194c6ee439580be1c821b5c267065e092a159c00112350a0602f8039200906b610486a6821f0924139853c821b0b643114099917a092a03fc1c10106001c26c90de80bf04340e0800b00be0f8c03f80f505ae03a409c80ab01320ad441e90650f3a1e7c38987a510b615fc81d4099827202ac16b81c110321c4c3d28f9280ff))) (q (q (ReplayFast.packedGroup 6 0x1f1c2ac428185ae3d8a0eac32b080a04043f6879f156e0b5c74483751d31074e031884c83a303d43f387ed10961e7c55b82d70d1618ec7e0415f8656070420283710fda0ac43cf818b156e0b5c4108e328267412c2be81330656101408087ed1d721e7c15741338656139c7e582d710d9040619584e700db019c457403d9f8a3e242679032807318040e94003807a01b4390806d007a00e400181010a6a1ffa080c06d007a0754080400383aa00e40e0803d00da000c041800f0016001c0af828103a20b7c2c087f7026600f4036870485bf00f403688a282bf003c0058007032e127c24187e30fda42743cf815f10e62454099888283ab000c036803d0382020c007830103aa228c0e8c1d105010756036803d05bd07462e58345111905fe36385ea82670ebc32941019eba039c7894039807a01b401c810081d31b1c074403d800200f43608ff681d309a42f5403d827203a40ea803d026605fc36680030072020c007800b000e0c041d787c107be14d43628e5e8267001c005800f0106000c09c80e903aa00f41d78301038204cc36081c3010614f429a81d08267001c005800f0106000c09c80e903aa00f41d783d0807b075401e817f0d9a185a01ec0030106003c01e871b0612075404180070d8a04cc0ea81c30382020c360853d1cc20fb4410867c807b0c240ea81c30382020c00386c507d2127c01e8ab3117e10bc71c8c550c710fa636081d19ad60742184c1d50072020c003830902fe1b341efc6c51ca10c2618483d183aa00e409990228613020c01c81d50386000c007871b08da075401c80830612431424284e51a8618e480843af8dba088c2c08157074e079455782c68613070c0ed852c84fb3e2c74683df1ba109ae3a4874b0eee09f20eac1c10d823e3c0e08434807b127c01e41298ca209e4507828304920cdc115829a815f0b9c404407783aa196c11085cd04b21032036c06d094201dc057855f156610ac7fb40af80da1284054407780da128439380f5010609ac18483a90d0e1a0c34d82850d1a0fac3f287ed015e4464418879f0bae01dc16d8afd02510ea625083a9082e10642cc43a9838241ec2098348861309ac0e0806d0942000c041800f0e360c043438ab30d1a10ac0578fc684d7070403684a1178104a616d863f0c7a41940818309015a153c33740779f263f3c329903a80db00e40368fe700ee02ae2af83450f2901de01c806d00ee3fbc25180a9890601fe86287a280ef00e40368fe70006020c007807706023eb203bc1bf0b9501b607a80030072020c135807701d204a403f849b0156128c16d807115fa120c19287e50fda20c43cf863f20ca1b54158806d0b6e02a430186ab0d8e408a036c0830016001c6a18f7d202a1b744ce806c8157405c2db846c80ff04a403b826b0e4e00e405590171f0e0d1403f412982521e2a13ec79d10e501de13581c1000600e4041800f06023efc03b8f8300fe0d14809426b875e070401c8083000e0ea413e856117820ac43e384a30782405c7c3842d085e079c813826b1cb50ebe0e080390106001c1d4827d0ac2430c15887c707820ebc1f485851f723d841e8842f031638ca1f4c003010622e21e8cfb907a23ef21d7c1c1100e41ac2189083081e3df21d4c1c1056a09f2094c2b50be2070439380390e961f1c86280f101e60efc24184850252118424e80fb0e262bfc207870c82971d440a581028697128416d8717065205340a4878721790ca625086f9090d0a9e37b87e483a318e482141539f0a353c4648e58808706fc448403d83a2120c3f287ed20d61e7c02190b08007054c01e82a700060d2c1a283288697054c01e82a7000215843d28328865b1ea4196434588321044321400382a600f4153800100060a04194cf0501ce3d42153c03d054e00e47f884a100022acc5e0842b1ff90a9e00082a70d1a0a143f690bf0d06175c1f680af0d3600f4041800b000e428420b8f951fa240f46b986dc854f00f401c902e84fb459c5e0834b0e8a17ba091c2d7213500f60a9803d02461c82021c2b1054e010a0e8c49f0c4234a2091c123007a054c000808303a2039c13e85b50886220c66888c90f6a389a13ec001078a220c30a87ee83a300f40a98001010607442da84431106329c46487b51c41074600083c511063bf4653863882470ad4091803d02a6000438787ed0f92203c242848307820efc14085b509be1a6424b83e90fde0ab40e8879d0e961c4c07982dd00ea317c1944123807a054c01c827d0072020c2718443090a1764091427d9de6039c79e41238246164c0738ed1194618e2091cef701ce3cfa080cef901ce3d02057c2850fda1e7c3f2906b223241cc25080830016001c16b83c920d207c4080906502061a6c1f383ef04de02bc104812305620ad40c3844b00b607940638db682630bbc13e820680db37ac036900e807b00f40008131050a43142b085b91fed04c601c8fec81533e143a39024807b000405484a1050a42fc3f288310fda1e7c20f83a90fc6421c1df83e715661a1c1b780f501d2020c00580070262175c1a283af007a116c3298b971b06381c46b828d03aa1b5a22dcf9b116a375201ec03d0b02416220fc2db217a18fc34a90a0875f020c7b68d1d0de618e421b8fd8868b0dbc2508ab3050a1fb43f19087077e0f9c2eb868701ea03a40008083001e) (ReplayFast.packedGroup 6 0x160c0e883b90b0622240e081d50ece3f220eac2d722461eb446841d189ce07040e88c811d2a430c0e981d5079e38642bb88c883a3139c01381d104560ae44cc422b9f9a1d6482041d189ce07040af83752296216c3ce8ab705ae208417e415f9f9a0b5c0e988bb1cc900f601e901300d61c5c816403d807a0c1c3f68bc52025042636386a8820b10bc72e403d807a04141158325141e3ac2082c2191d5900f60808003007a158c2b5810902be0412084d00f1a863ab47dc81d11efa23248ac8e511bd6018c109844e807b00f40af826b02120416115832500d60704126824b04de041405d8f6104c63ef205dc1c1017504267be8fb90af20422135c15f120a350c80c8f7d1f720cac2bc81d3119239420afc15f03a208ac192806b0382092c12787651f7d08ae272806b03820fcc845850d21bd074641e8fb882bf04048078fbb00d60b5c4268325049a09bc1a2403d838208ac01e815f0d823ab20afc10102be070400186c11efa3ee416b81090ace45646f58cdd179a035a0afc1c10d82403a01ec4d9090a1f8c84383c1007a40647be832b02be074201ec42f007908ae115890505bd08ae48290148433161401282790ca21cf418441ed84d642a20a5c0170d8904d6195862282673e4c05c8f6282470fec2d7410788f642b2080c101020e07042d2834b02461284099836f1bfd04ce2c0822d02ee0a0c167885f1d7904060838123026a04cc1b781008263019c75c41298b020a0c0128651026208ac32041018ae207042d28581094204047009109001a04a40a5415380ce1a32080c10106f21b646de4133826a041c0e085a5024604cc0a48152826704d408381c10b4a048c2c0813304460a0c0a9c36f02971a340338dbc826704d408381c10b4a16240a384a102960a141b7868d0fda30b46188dd1056e04ca0a5c135020e07042d281230b0237f41f7814b209e4424006812902a63aea09ac107038216940918581094216240178135045a007c87c817705060b3c42f837904fa320475f839303da15c433881f50b5e11ec3bf90ad0ee907b60e085a5190631fc0a384a11d760a1434682b702661fb20a9c0670b7d052e27387248293009438f41338eaa43543cf81c9039604cc156828705a20b5419382188247041c0a38123038216940a4806700c63a5471a814b06de375a0a5c57100261b147b180d90026006c250828515660dfc3f1842507ce42740c0916300b105263468106828f128416b8147065205340a48812828f0b5c25081c121be0d240a5884c8247041c09181c10b4a1284142836f0d1a1f943f68dd722321e7c16b81338dd62ada091c107038216940998123002638d42fc8e648247041c09981c10b4a12840018147050a1a343f287e30fda019c88c906b210e1e7c3f583bf07ce054c83e856703da048c3b441ed80363d8c71682d70e7e0a220a9ce951d1a15cc091414783821694823413380c61a32083c13302a6041c2c084a305b600b438b807110b6051c3aa8102820f041c0998153054e00b42c086c903d90a9e01685da83db07043608ebc82ef160411685d282a705dc0a9418b804a04a62c0812882ef128c16d871700e20a9c24141338266041c0bb818a835744643f2848682ef15fc1dc857114b205dc25182db06f202e47f041778ae20ee42bf8a59038205dc7f284e706561d7474d802703563f3a0bbc571077215fc52c81c1000605dc0ca832b0d8241420cac3b9109a074c03580671cce3e4c75e8017211d05de0bb820f07ca4144035844e82ef15fc0bb8e1320a213d424a83f282ef0b5c2bf832b06f2213424a806b09ea37fa087c20f0f321e5c835909d03da14dc5f340b985b6070408787830f3a02e48344153820e40b2099c18b02a6041c0e081330946166c03884830fca1fb488c81771ed215cc41086c10ed104ce099857f03821b047c985730f8207043608d6b104a2084821821b10b504ce2bf81c102661b047e74133856e070426781330d821e7c033885b004e3af20c5c1070272062c251807109061f9488c8fbf02ef05dc5f4418b838206520bbc1470e2d054e083815302ee16240c584a30e2e0fcc0318f911cca35940d788c883170704360904c82ef0ee40e080030316128c16d83f306e23f34107817686e3070425182db10be1c5c1f980631cca3aec4348dfc831715fc7f1904d07e6062c24a84f51c210bee5f280b9817242f20a9c10701ea0bec2c484b720623f0425182db11e60dc420a871700c6054a1b8c2db094607040018717021e217c03187831d6639640f88869041e37ca0c5c06b03150d160e0806b210906ae0e081aa820f2414083418b841e113a01ec6cd178a1fb43cf8345156e419419582b1007a40a40c58e5c868b03d416b868b1f8a057c7b04133838223c2083c57d0266404c0838345005a0dc42b98cf30d921c447464345820e16241b88573035e3d8c16b86310615041e2be8107005a0d141b885711aca1c443648eba868b00b415b842910b5041e302857d0b120dc42b881c303820e443f587ed105e216c1a280270f3a1c4c4008067020d0e460e0889f05ae248401380211d7637f40338713109a1de4192893717cd0dc61dc871a82130b5c0e0910900120f7c0e98801064a1e0c3ce824d021241921a2c2b70c1a120c1c8906486130a0c13c81310e390b7e31a8fb8855f4194579879d049e)) (q (ReplayFast.packedGroup 6 0x29c05283ca8163075c00e8023005204fc08d8349078602c41a7c2b909fd02c6006834f07b60d3c2be85570ab6101c05841d7827e027c2ab83ad074e15440eb80e7091a0b1c15c813d19b50d3e884837683af117409fc09f1b35046e1a483c3037206d42ab85490962046c001851481630f44058409f813e039c26240b187620e7c058409f86920f0c2ab8549036a06e4001809f0a2a1e2204fc3490786155c2a4855b07620e7c27583ff013e00a4011801d07a21164058c27f0162322a04fc55b0aae0d241e184eb07fe000c1d681bb036a0ec40dc811705e604fc2b38579047a01741e88011037606e402e809f00de006209fc1b503720ddc00181170232195c32c82f30ab6155c1a483c309d60ffc3018549036e15442788a590d520024363850f09920f441a788fd113a23fc09f81d689d7000c0da81b90a32045c17981b503720ddc0018519022e046432b857d0ae2180c1a483c30aae15242ad85510762296427880090d521b1c26484010bf607e2264c5490aa213c40188325037206d408c8495022e0b3c1a484eb0992290228cc57d0ae20ddc0068a588693000c1a445158aae15241d681b5073e06e425882f7005204621a4cd4b036a06e41a4450d8c422ada1a4c02b022e0464167849509061fb43cf8ab7064a00c426b80c5069113fe07381b5036e059c0b483250f0911760da81b9022e117408c44fb89761fb209ec1b5036e278451c813f027a266227ac3df0f390dde2a4837689d706ec0dc805500ae08241f38a4489c312ec30c40fd800e15240da81b70aa200c40b384f081f7181461e40f7836a06e407b898312e203f44c640f781ee2cdc07c8a3e81ef03ec07b8a5a89bf049461743f7894a0fda1e5c1b5037241cc83583cb20d212543e144db878e136625d87d2899334242728cc6898b15240da81b70aa205a40b3833b09dd12ae1d683b11a9912761ef8778893712ec2e04499864a1082240c06701150146647877b14e90006000805085bf000416f42d180020b4223fc0010b9511ee000880088bf000422f43c580020f12238c0010a3111b600088ec88b7000441244238002108a228c00111b1110e000907e87b300041ec44398002453221ac001111d10c600085be885700042d2441f800210aa20cc0010e0d105e0008702882b000484544138002437a208c001101d103e00090a0881b000440343f7800241ea1f9c001143d0fae00081bb036a06e466a8703213a2f9c0e38c7b193600d401b8189124d0fa62ad8551222610fa1f2c215042633aa1edc5490ab60f6c22c40b1837606d405843e1800233521efc0010e250f463258c3307de351a058ca2f07a22514058893a87a306ec0da873a879f114c06043b589ae0c9401842e585ca19b21d7c02b10b90e561028295040d0e4e2b9915486bf0d7c3674391803a045a1bcc379072a3cf21bcc4e509c63d121bac7b70fe613aa1b8c57703c50da62b185e2869f22cc00842f985ea0be42c2820281c311fc070424584c20912117c259045e078a143c3110c25095636388850d56148c28184f083271dbc53a90a901e6183c143834f04aa447c0c9436185e600a4102434b8afe15b21a2c20f12fa07221a0c8810909069e22a87390a5e069c3fe4339968612847c3432988e243aa0d5c1ab02050c9e25b84b509920f82184c0bf107e030a183c02503fd091e1b0824681c30a9407042fd87060a640ec42df87e2253a16ac311062e189a161c35305850b46331890a8097012c1de428987ee42542d441538526054a140c583109d09f62c1888884d716141c94077803e01da0dfc1bf0d2d08ae2b2834081d315d407441fd875607f20eec589105100e62b88038828b00740a241d58ae21a9a0e9c5770c71074600d8288838315fc25541958afe13d20c0c5830989057e00980d9003601620a9c16f071209fa099c4d702dd04068b1818081eb0094008856b0085034601e868701a200f408081c10b4a03d40a98eb481eb07042d2834b043240ea068c03d028e04040e085a51f8d02ee1dc908e80871f441418a0f04320dec19c403d807a24140214047808e1c0205cc6030aea0342021c0b90086019c38b90488087010c1538eb88173010c01685870d92010c05c83b90602052475c40b9808600b42c386c900863ae42c3813906d1010e482804280e315d452c404381ea01c4033871700863f3a038c0f5020202e47e38fcf09460b6c1da83791f9a3f440388325049a16c47e488e3090102e607a83b90202000c05c903b1d7a009c008815f064a0934125826f049e02ec4cb80630266005c733415f85ae1d040ca40f581ea3f2c021c067008503d62c183b90202000c0e886050ada03d4192815f03a63a541dc81d5155e20f474641d585ae10e475d41d3804e09341378fcb05ae41a4873885a82bf0ee47e38eb505ae009c008824b03ba093c57f8f8a81eb0ee40e886050b0615b400181d501ea3a5416b81d3156e38643cc866920d633746de40f5877218142c1856d027203d40e08003004e1144008815f155e2224115826f22623f247b188e30dc108ae12687db04920cdc04285d482bf0ee40018027002204040af857b03ba092413791311f9a3f24471882282bf0ee40af8c3d10b61e7c3f58281156d07560808fc703aa3ad20e8c1d10656412a0e8c58303a23f4475f81d585ae009c48f8ab683a3) (ReplayFast.packedGroup 6 0x92c12481e708360a5416843ad87e218cc59d43a78c8a00ea1d2c2ab11b60f4a0d9c3b303650e7e1258249066a0cbc1c9404b87ea0854025439384e203f21bbc64f0c190dc60318412810f0e34043435185460c4c07e41bd803e06f20bcc50106a205e21aac33d06fa09220b4c37b02d10d261ac80fc862b0194420430b915a0f4a181c35505fb0cdc07e42fb8b422a6217ac0691921021e29881a480f701ec350808685a30d4c1be80fc827b04f484b42c98336045a163c13d078d0b168b681ca85370ad47fc4291856a0aec80140a18f1a0282143c42f1fe909ae29084fc84af008c0cd8118813f008c04f42298a620e3410c86ee844b089411480fc847b0ad415d8de484370d4c07e400b80161eaa0f9c00b05f90776005828683b3002c21d41d38016074a0ebc00b10f106f6005826a81ab002c06a41bb8016235a0dcc00b043506de005887c836b002c4694195801622520bfc00b0e3905a6005829a82a3002c181414f80160a42088c00b022101060058040826f002c16441258016095a07fc00b03e503f600581d881ef0f04062d0870c99027e0cd8b93012f046418a81368117093c0454033827a1ac2005c003036a06dc005819502d100c600a8392801700c4049800a8063336c0338c8b018a00c41d3839f00660cf2049c425108101b62da87a2801703dc0058cdb036a06dc19d800302cd002e07b800b00c6105488680330fe2018c04f8c8102e606240a783b502a101462ba817e801706ec0db81bd01ee00cc11e809f0016317462384e500d9002e07b8033047a06ec0db809704d203f412780090016024c6408c79191207742168c850fc20142049c2c7013e019c0c4806d0832135c88c803101260b3c07f84e509bd002e0dd81b7012e09a4163824f0066027c0da81b9058a019c0c48417213a075c0058cf3184610b409289728017019c00584811851002e0058be707d610b468442c58016320463c8c89183201ac21683ea847b0c9401885490aa204e427841d7986e33e45f38d10837b243c63341518312054420a40f786ee03dc0cac0c509ae03e627d848481ef06d40db800302d1024e0dd81b7012e03dc07c809304860014255413f84de0d2207ec1bb036e03f207cc01301f20b1a087c5830ad903f604980f987d20e9207bc1b70376243a02bc6050cc100f61ef8448806b098c1b84033806634cc01a809f00be06ec0da86f1007a0ee400d80bf04de015c008409f801632c202bc2d712a203f201ec00b1936017c06884c5198d00d601a8033003606ec0da86f10aae0eb42ad83b1037212e411e80150b8d00d6019801b079e16240dd81b50066006c378800b0aae0eb41d38551073e06e41e183b907f623342bf805703a22fd400382f5058a124c04f86310c0a441407e84c5064a00d407b803d01f2329c16b830a807b002c66f803d196903e600582b9161e0ab416b879f192e06f465640f79a4e34dc6768c5911ce332a04fc557006606540058549096900d66848d1919d631544738cc6806706ec0da86f1001630ec07b8027018202fc13780351962002c1d6839f077215fc17a8d150376156c2a883b1037234cc16b810f013e18144659105047610fc07c820f19f210b416889850066253204fc2d720d21e0c3c090931b3e42f4192809f0061043e16b83b90afe2fd46b290690f02424c5c84035837606d43788d15037606d43788c3b01ee009c05f80c1006a075c1d683b1047e09bc08782fb01f206ec0db8d2b1a4e33b44cb824f012e04fc212806b08d903e600583ad037606d41cf81b905ae0bd44bb8a21128203e40198a89079a1e9a17dc00b075a0e9c1d8839f19523264548877d1072327a087c00b075a0e9c1d8839f021e329c6548c491932019409dc3df0f35043e0eb826f027635640878c60827709bc00583ad036a06dc1cf82fb18a2265c12782f518b20aac16b844f189a288409d89c085f709bc17d8cf3132e093c693834f85ae026217dc26f021d04fe1558cca806b156c1d885fd04de06ec0db8551121e04fc1a784451a2a0bec01a83f51af100d60dd81b907ea3564630806508660d2401a803712550d3e0dd81b7121e156c2a882630aee179a17dc26f1afa084c0f787830e561fea09fc00b075a0e9c1d8839f1936329c6548c490426043e032834881ef002c658810f18760fbc09f82fb01ee002c2a484b285f706ec0da86f100160eb41cf82f4827f155c2ad8400821f06ec0da86f11a4a043c01883250676333c0058ca31a0e0b5c09f83df229d04fe0358d42821f30ec062813f069e03140058ca3037606d43788d071a4a0b5c66e8d47021e354427a82fa821f002c65182d711960f440878cf0869f003c262834e87a3002c65188cb0e8633c42678d4e879f15240dd81b50ab60f3a1e5c5b711a10d3e2a4855109e10d2609f81ee858f06ec0db80130125002e0058d3283af075c1f28d0c83af083c1098cf6827f0f7c3c1413da0e6103208dc4fb090d02c615a90a8814f0f7c5ce40a5956a1e6204fc0c507bd002e04f83490786155c1d681b5036e0e9c2a8813f03ae002c014801d0162123416380a5064a059c05383b1075a08ec15c813d14fe331c610820f1985029e2ab855b0ae60ffc1e882b9162502960eb8023005204fc04f83490aae0eb40dd81b5074e154424682c705720d3c09e8949055a28e46638c770f32)))) (q (q (q (ReplayFast.packedGroup 6 0x112608e82090b1d111e15b88930b91111624f8b4c88830b6405383df05621e0c3b5878e83e3199c0f8441b886e03da204c3ef01d5101606284e883e341cc83583c90bee07c21ffc0d7179a0f521fdc26301310f2e2bc814a8407080c87581f4878f0bcc0bb41f98afa15bc30286c70ce207e40c780390b5e17d40ee83530632197437280fc82372c8408d4185830a05ba1dac3f121c60f52090c62f0a0643fc0904097812e04821c9c0230eb50e363a480f2870f0ae416b83c68363111c2a3404b8d5e012c354412b83620ad40954367915a09321aec57f17e90d561e987bd07250a46285848a847b0a4411e421d843a087c07e43518c061b2c3134349893e211a1a0c04909a6102219fc5b71cc50ce61e588fb11a10a5e7a48efd01a23fd2020c27304f6010414b432d80d601a470a40dd81fa06dc00d80dd0611030629380c086471acc307431d8f8e43141fd83be851f128c1e641d583aa0a3c5e442fb8106159c00a883685f30f9c0c042f7893e1e8c86286288313127c1e641038312128408142e58c1a0d9c18282e485df1134168c3ef09b50b0e05a90d510b50b063bc87830a710a961be8348853f15d42ac422f8a2e08ba093c2d9024d0a6619283b4826301ac098403d842200f2045c08b05550a5e168824a81c717fc2a680e284bb0aec3b7877902871d2c862848501e6050c1ef4257868203ca03fc4e300fd09561aa824a845f0adc0ea42278c4e18b426690f084371a4428e86c283e709341c781b683b30194217846c83ab08540e4407b8a0e01ea0c7c255001d02de00b80b6813f039c04f405780a6015a01ac577006905a6073825682c700541174161862605a20adc5810f5d0506298868881df180c31540e184e2044a06dc33f0875031e89981ee81430a5c44d407f80fe121a044c44d207d01e616b82d900f1021e19687b0809714a437a400f81de003c30185750d8e189418e804a80b7152c2a9844080b30a7c2fe404b86b6097407e83370d5609341c58040801f180c2ba86c70c4a01442f2847700b6021c298838d001e1abc45580ff0ce62aaa007c05b00a20584043838d0a6215d436385e50096180c312847707720224006800f001203bc18e835301fa17d415182a501c21a2402c86490645021e36386030d560424282852502c613c2025c05b0d8e180c02586ab08c60422025c05b02c200342ba86c70bca180c31280ef063a063c0438175009604dc14c90748097016c04381390c0615d4363862500a2179423b81610772022430486850d5e22ac0ad844100de012c48e80a11141012e077805b071a180c2ba86c70c4a0c740ba80510bca11dc0b088ab0882002404386af02b6036c07e82c1012214c407f80d90ce619e41dc84250562012a02dc6030aea1b1c31280510bca11dc0b083b901120034007856b01de0c74063805b02821abc3558523070e237a0a0c35306f607cc1a882f8818f11dc36386030242031c35582ef03b9031e18e83870c920bec11386ee8113132c04481090c8e2c2a044c5050a3e03fa02dc0ef0c0615d43638625063a01442f281610112050402d4089877211dc363860303aa022435580c70a42114a063c00d018e030414b82d0811311dc2828441001a003c0c785230d4a0304278808902cd07560068109110a063c1a98381018e030414b80fc82830ee425b84cb112e191c084405b80a215d436385e508ee180c312821b00b6075433c81410a0a03fa02dc0510aea1b1c2f2847700b60a8c2fe405b8c0615d4363862500a2179423b816107720384006800903c6016c16140e189a20ffa02dc05900b6038426a81d88587058400480510aea1b1c2f284770c061894077831d058614141ae8440858715d436386030c4a03bc18e82c31109086e0b0856b00a215d436385e508ee180c31280ef063a086c2a182f70cca1a0210dc161001215d436385e50c061894077831d0b4617d40f1821b0a460b0c355421b82122214373821a8097012c25084a306721af4810404b8096127c5a18dc71dea3b9c10a84668097372c76e804b1e1505862ba860302c215b217bc5430835058602886030aea1b1c31285e50b2e11dc0b042278aea1b1c3018545044e148c35581dd04ba1794177c5f502c1089e18e85750a86042444283870dc6077487882f70bea089c2d6408f8bda0ab202bc181095e15fc01582f3011e1ba409085a70712015a174c2ef05d203f205dc01301750b8627382e1080905462bb8a9d02a24522163c3f1058d10fe1d18265073d10ee01685870405015e1d084af0b06015c3ea865e88671b1c5d6442d87121d8a148c2150521106e3718681075617f20bcd0c103c102860508178882b019427940ef8c0615d40774407800a148429280c686470c8c08e41098c0604221cac353005a161c30583950b2a03f203ec07d03b905c6079817110c605b2200c0f302e205b20d4c52f017a06a21fdc3e71b2a12420d6c57d0ae206b207dc58501f50fae1f682c6816f098436282490ace020c00882ab071e144405b82970caa038c2a6912a87d301a41ef41dd86a607721f2c4d10cfd0f6e2bf85af113216aa0bfc29507560e740bf43d186fe0adc1df885b0f8a1e7c40190650c6e18321a5c3b906950f3e15a85de879b13ec24143c7a0ca207447243b5928e2a3485e43b38b0e27221d8c567076100d613180350763) (ReplayFast.packedGroup 6 0x405c6ff80bb1ccd051e0a38ddc80ab000c02a40dd8b6e382203dc1410d55015603d814d00aa02ac06e40ed856a0d1206ec2ab049e0f4c13781390d0a17443c58c31185a099203dc14d00aa000403d8165015601ec24782ab049e1a1409c82b509721e2c22188e90e9621a407680f3010e01d462f407b86760f4c03d80ab02721a1406e815e831b03a408381f481bb180c155824f07a609bc15a878b15fe072c0c690ef059e1dcc2be86710cc241ac24a81ef01ba0f220c6c10d2091057e6a28d41010d05360558ff680f7063405d80bd00f5051e72180bb1fcd049e0e4804f0ef20f9c3a5872303a102c658284868127024c028409b8b6e408a02ac459084e026c02a80b1064a092c126824f04de17446fd40b185521e643cb906b213a14e46fd4055813611640af814700021eec03181ad016207c4192814d024e064c02a846903f239920c9c24d04f6092c127856f153a044c7328e67047219dc15b857d0b5e0f9c16240b181621a142dd877f0326004c06c82690a21064e3cb87f9213a1e743a58e65056e064a0f8c2ad155a0a6a0d6c4590002026c0af87bb00c6051c3018571035a0c940c7824b00aa07e419f81f1041507e600981f910ad082e2b88e6706ce19c41ad8350824f049c24f8718835b06b402a82a92126103c731801303f1015614b8e61002601520d6c1ad05620ab416e879d049e1f1c14f41f9867e015477f41ad8ae2180c363818f0c4e0cdc33d811282bf026c0009013004e048e2bf88f6820312ec42d409b88b2109c04d40dd87ce06b204dc12308b20004774809b1fce1a0c080836f07ce018c6ee8e4302be0e3c11c80dc81370ee41ae8ff904ba187c1078e43013637720f9c3df0581048e22c84270b12048c2b8883308ca3fe2091c00108b2048c00483b91fce04040318e4300aa15746ee4055871e008c06c851104b60624096805483130e3c17e81f282030624446884107be3fec3e484250ef20b041df8ddd07ce07e40808e4283f3094430f8ff503f23fe2091c71b1ff6048c7f380eb03120fbc0318ddd10d2390a091c57f063a0d743bc8783105a3fe429c82bb0ede18346ee82090cce048a000c003000107c624f82d9215e10342078481064a0d0c0f8403d87d21e2a000c03d08b2000415a82ab049e072c3bc90c503d2121426b8152810f0ad413287790f3a02d40e5820d0416021a132c7c7218a0992043d065055a0b4c04340cd87d20332099c18702650996242848307820efc28984f7097a11841ba40cd8ef20ad406681ca84774584155407b8f7a0612000c03d08b201ec11d803d08b20e9403d80011fe611447ff400180f600f422c800104770e947504001800201ec03484aa800301ec01e84591d3e3fcc0f5879b0002390a03dc2871fee00f422c81e900f60f0c0c181531d4a135c03490050b6e324203dc2871fee00f422c81e906760f4c155839902a60a4c13284d704fe0e6c1c5807b1fd63a740c185b705e901ee1dc857f01360d7403d823b0d56159430283db07ca2f3c2d6832907b90a1e01e828708b1054e19d83d302a60aaa199c33b0b620f4a143c1e906760f4c15581eb06d60a4c13f8389030900f6001803c81d315f435b403d807a109c074422f8b6e3b12074ce9f02621eea02cc25b01f900f601e8067086a1f74199844d09ca016420f841c816340fc234904680b31394211403d807a02c402c80e9045e026c0358492845f01ac09d8eae81d33ad4098813a80b30164058803d01d201ac75883b906ba1b3476387cd1d4503a675683b90afe0d7404d8e9f1d7636f415b820f0f7e072473c831d0ef10166058803d027203a454e9149064a09bc2138ead1d6a3a7c04d8dbd045e0f5475d878121260162074c1e90ade0a1c1a58ead09ca3a7454e832508c63acc37f80e88163019c058833380ce0f7c3c58ff681370ee404d42878ade09a454e914906661a8c13f85f50bc9095e301818e82130ee41ae40b18b16104a038c5831ccd01661dc8603031e01c419285831a523af201ec4c5007a131c07c403d898e104c85f84170e8a0f7c3ce84e5007a390c15a8256807b139426b8417210e1d141dc83c108b61094058861f021201641ae8e9f007a3ad2084c29b215102c6058828680b30ee424880710212221436380510b060da41c086ef0a8a0162262c4c7082e1d1426282b5215202ac72844c780d6019c46344c59fce390418ac42f0629031e1f88213018d0bb6176841689730ad430d439785b20e5a089c77f01fa06dc0894399849a092c149827f07320d9a259c4390f1512ae09d900089232fd42b485630d8e1244212805106d2093c2cb8c39088502860508248892704ec1ef82c11b7d122623d82c0853f1b1c14f40d789121f2406b40dd81ba06dc44341db87be076a248c06710810d0e2b490bf17b5021e1a1808688ff16e423f448d84ee0892205c4bb0fa6105c84383ed081613ca0b0c7d104f20a0c5078161049109d601282751805122e42d82b508510a8615a85e082230ad415040438222010a150c40f0822424c86a85de808f1bc413c82830542011c0084111805209e414587db02211206572840c88ff0fa43d1447787ce0efa236c8930f45119e2db8f5688c70adc4cc445d877e12ec3e4405584720152080c10102bd01e6263807888b302ac7a5407f893e01fa055c0ab08fd113e08b852b0239)) (q (ReplayFast.packedGroup 6 0x10b43de40578efe038407e405380ae014a00cc2a700310076276813702f9006600c827900ba452400e8249049e283c19283d3043201f4144845900fe3fec3f88e4c80ff1c54830401980ba007400c82790492093c507832500fe01f603e809e80ff3e0c81587151fd90066001849f00ba09e400e83d300320374057807e80fb09e40b08569141e0cdc3ed82190292062c363807c81bb037402e401984f2030454f8a0f066e044c192801910120b3c286401984f2006204fc279141e0cdc089809f02c215a43ed814903161b1c16a8627024a0c1a06ec27901822a7c00cd1490031030e82485b720b90176001805c8137026c809408581ba37ea02ec01d04f20f4c5078337004a09243ed80c1153e021418486f10346030c229855308de150411481610ad213c43548b01003a09e43ed8a0f066e03041248a9f010a1bc40778025044a017408581fe81df007413c83d3004a09243ed8085141e0cdc1848279003a09240a4801904b60624173809f060e0c64077407d804a08940ff807d044d04d60e3823d039504a624f882a8233127c0ea401d8006007207acdcd1c523dc40ec8f7281b3376c7208fe903b23f9a060c56b02c1027e1908317060d011e25182db042d010e0d28692803b0a9c00e804700fe0a2408c804280ff3fb47778ff708563ce2021c043205a0de422c902f026a3be2021c04300fe139c0c7879d218a08ec8b8904880ff3d2c17f807e80873d7c78a842b20950076023801d00860ce438482890b3e09d47f64047813e03d40048289004a036409480c10b0a011c3e88187059e167c7f68eef1fee138c0d541298512027c06c82790492093c09485b909c6103c42b90bf1fda45c480541299fee41246968efe81b3027c817900d01b23c541d4904a823316142cf40d9a01a215c7d4401d8e1209e4012856b141e1f6c54f833d07360e741bd829d0342007489240c18b0a0a0c13c80250252080c11680c110d6101c14b84ee813f09e40128a950336150405f847308a6150c29085270232036404f429b9ff6128c774407f9eba01fc7af4275a01a402c17b8f388407160413a40e9845a03a41fe820285330fb41f78df6852f15342a09106835712840d541258632090409282cd054610ca145c43506d9036e016858701b60a8c15e4119823205ba08dc4e302350a260558f8e808b0a64022428781c204ca13ec77f067607ac284424787761972099c1570b020832057ca0f04f20cdc0578112825f223436840c184f204a4197824702d902ce03080b2808b166409984c2803b00741c8847d025e011406084b0836700a4179844900a902ce06580b3083106061f680c480a7160c0298181095e0bcc0d9426b8b72383a08dc0690236324212ec0651c3508ee03583de824700b411d4119865e45ba086c08d085a059a010c0210299017e03480651c2d0086010805f023100860558f8f01560974010810d04d6048c2c188f68247048c81d426b842241242c182c284bb02ac010825d1ec6214c47b425d9f1e008411d4251836e093203dc33b07a60aac19988ad0f7a1b2c03d423b8b0e122a11cc32b05c1086e5a982ac841b03f413b828a841716dc80241f39f8e375c7b181f308f105f60be816c8107456c041814a83f30ce41cb41f5802e23820a3c1471f1d01260248fca83e70ad47b141f19e0a16d477e41ed802a37720e8c33f1cc1072601685870b7a06420d6d093081d064e20b8413213a424c1e7418f86560aa20b4c57f1fe5059600a803482bf09fc08e40c5818a0efa0aac2d907f5051e2dc8fa8828724243d1413b8b723b32093c5b70b723c3a090c5b70b72401a08ec263049104661dc870a81af13e410d40bd8afe0a2205dc51f04d501de17d8076810f01941964079877209f2037c00907610166041853e80ab16141b0400183860002027c30500f1012e03487cc809316e47f0402787722874257818102d20124269809e8003000c0558001097e009c02a86851ab6355c15a878b0286021a000c001004e0164108804b00de02f405d82b5107a11e402740bd809601641088001004e0ad406b84791bd5012e02c80270096394441e81191c41012e02c879b074a012a02cc02700aa000480783b9023a016405e87cb1df5047602a8d571ab6009c34282b503da021a027cdc9056a1afc02782f902bd046610882b50d7e013c17c8e6681af0ad40934059877202f410782b50d7e013c17c903a804f0004013812102760e9422c806b00c612fc02c40bd9cbe21a46fb40598d72051a013c027097e0482025c47b08b1009e00080551fda04740138ee91dd6387c0aa8164804f000401383b90022015406b804b0b0612bc0c083a111160d041d7816902320bac1788459017a044c18782490fb60164723404b800204840aa804b1bc505561d2845900d607ca025c0270772207c72685c51c8e0f5c0258e4a8243015480040d7800201547f980d7028d047602a811d1dd23bac21782110c860f0427287c908b2435411d411d8002009c1dc801100aa40041088ff700ca04742c184af03020e84445834102d2046422c8187017a1394124824d049e0c940e381550ebe1de208ec055200204746f1800100aa009c8008ff70002402c1eb85c52012012c802411d874a122422c404b8c0615d400786c70666063c19b8113025a0b5408e81210095059605d8dc482bf) (ReplayFast.packedGroup 6 0x424c42c40f184122d3c0f0406d817601b43e384050fd237740188ff281df01a423540eb83da079a074c2b90c9a10f41bb80c5080a1d141f6804f01e103861e2810501ed037635a85b50bba1932068c0d106e1036e75781431b75016e11b818d0061014602d805080e7060472f40078f260c9400384170e8a01cc09740d78b6a193c421405b80b60a4201dc213007503463a490a8819b0bfc7a540bd80d2097205dc1211fea16d47fe4087898e021c7a540b98aaa17f428d854d06be2292052c1b7014a0922059c3b9021d02c60108ddc815f0c0c12840238336008c08b404180820922056c4a71d3d02961268259066a03f204fc34701ad022e0fe800a80ff070c005405d8032002a02bce8f1f1e015c0058069084e12ec22c87ed090a135c001815280af3ea423f8f8e809b16d420d403d889a02ca019c17306e20ae41c6401d824e07c2006c4a5014a42f2005c28900163a94005800d008a215a006c01d001a002c01e88570556093c023803306663b2c15b8af5058a0b3c1f681771d8500f60058ea5001600f422c8045081e424c238818f1d7d011609d8eb8807b002c006801d08b200f4301804502ee056c2b88383009a1b1c16a8056809b05dc16785810c06007c074804708e2103c5ff8ebd217e07ec1928128808f08bc75c4045807a007c0238257064a0cdc19882251d860fb429a83bf0f921f143cf90bf156e121416784e5008a0812023c0471d7100f601e801f009a16040bb856f059e3b2c15b842900b901367658ec3056e0fb43f480eb0be61f243f18429178a011201ec0471d7611a475b403386d6027a005c04d003a0f0c0c1803d001600341b580e1011603841b58033011a07ac25384d900fd00ce29d83eb006601a47f981331dd100f6026801d001a116403383c3030602b40ad826f02ee0b3c0338419223210d43e9807f078e00f41ec8eee815b136c1f69000813f0384045c5850115025e250849f1e050136006804d0ad61eec034801f0006207c03e404d80160074006801f054243141f4843908b203841b5804d050a3bfa045c2e9003e081424682068017002c04580691fed022e045800b801a00743dd806708b20184034801f001615ac42b81d10006207a005c06100d2002c00f81108017007c1e1833905560f4c14982770016000c0e8881f087e01340de80c3096e127c15a88ea811b0f8c7fb408b89e6012e1058ff6808f01ac11784f2808b161475e400d801a3a9400e800d008a378c226806905a101167fb800d8156003475c402987e240da006c00d003a00a40668069089a13cc2dc8096801b00740258029011600346fd804520920fbc00187a321de1cac33583c91dfe12540d9404587de04f2006c3390aea0dac07080450b0a18042d982e9001a081c13b80fd0cea091c3304045a09237ec19c836b093e1eec0468287120e000c22280450f9e02b4023408d85320dfa045c01d0052215c045806105560f4c1278271011a027c81b8e63071e04cc1b78efe813f0eb459d821507e2028c1d3408d810a07ac6d8404b803a012c76581e9013e370a025c01d015e012c034808c815f411c0f48dfb013f0fbc15b861d09d20dbc204837f042a1f243e284970f3e200c55682e5179500f60818ee8805300a479c803d00523a92036cffd00da3fd203fcff70692402a01ec01d0052378c27484350f9100a601e8e87007a01fc01480d11cfd025e1688e0e811b411c1778e0a80ff00f474382b5007a007403f85850b021eec0358dbd1d7a046475a407f83260ad43c5874b218a202a01ec4b308b1007604f801d1fda0074758801d007a404a039c4d7080101360a2820c803b00740918ea4803b0134091801d005a161c7fb83e30235013600e8123201900ee1fa872b0f8e00ec039804c80a70184029407d80c2398a03dc3570ca901764178323055d014e06582ec803b000c03e8fed00fa3a9402e8021005a00743028053039a01ec79c83d305560cec13b827106aa03f40ba88c2803b01740848021005a01fc79c83d305560cec13b8271011a055c0e0813306aa19fc00e83630282067c07f86ab0aca02f2046c33b07a600b42c380bb0322222c1db81a9114e0dcc3d0407f82720084016810b092a06440b581a707f2025c033900b051e3bba03dc067021612ec24a87c908ee05aa02ec021005a0ee403f807b00a6072424a808d1e720f4c155833b00ba0434008408d80ce036a03dc07f0c0602e4010802d077202bc79c83d305560cec0088271049e072403d849501de037404682e702da0ecc26b82090162071c7bb40db89761fb44288ff680ff00841dc807f060207242bd849502163ce40f580e1094e03d424e80da8217019c1e640db839212b425480db07720c04302877f05d20ecc104859d038e419c127824b0d3e17a423a81b080ff00840168587015e3ce41e9833b039203bc05d82e70766082403f8f731b9a3de41b28f7a817710b40b780bb064e12d42a9837281df0f4c138827706aa090408a83b280ff00840e48495005a0aac19d83b900fe00b41dc914080ff093c03f801081bb00b41dc80110b0e1844216826d011a059a057c067004207247fb8495093501f603e809f9f063a3c01685871f1e01a4080407d824601f203fc08d026a05b4432877880fb1a1415a88611a823514756881704ca1e2a02ec2ab07a602e4084830b0392))) (q (q (ReplayFast.packedGroup 6 0x4e0038009011a006c02b87bb00ba002402480ab0036011419c8035026201847a58e63153a09a405080131176024404a834f059e05740ac8425120e034c23e401b80ba00240248147011a013400d878b001202ac6b88d75056a0f7c862874b090a1a74132401b8012023405590370f160024046801b0f66241a00dc009011a00d4055801b067201441258249013209cc13d82cf05b2412401c836b01ce075c09682c880730234066833d12320d4c1ac8039208d0146127826704d2398c1ef80631e961264284404d80ba0024024808d028e0844026826f10762a42027c30d203101360048147011a092412784990499012e0b98063082e0fcc39881870102032405f4035801209ac6fd4031851a00c2004c04b009a012c1468009006301640dd40098096087c0278051051a02141318577006a047412581e1001206540ee80fb076600c202cc33105f9014617d80770296022a027c04b009e0a340a48279141e09241318059010a20240ee82e2809f012c026c007006e05946ec404b8082006201dc0211ec5006600c803b00ad006600c803b1ed10106000828880770004010403791c63f52018ce0d1c0614d46f84021804200ac10c807e805702ac7e54021838601747d981c300ba215c0248031004202ac6eb8fcf00563b8c16d84a3025500ae01580ab1f9e375c0e181f30afe042442d8fcd0e9a111c1e880370db500c60e1805d1fbe3efc2eb87ed116d001e025800702aa0532003c0310076012c055857f000e15e41dc8a5903f218c405d80a908da00ac14d403b8096053402082d9015600c4010881903b60e5c0e88085007640da025c0ab006200841dc80070af2012c0a8826300f23fec7338dff001e414411c8f4b06d60924125826f066a0ffc81d857f220a013c07e82310bea08ac0f0404b800e0f2c01880ab000e012c2bc86030166030c821841b1ccd012e055804b2086399c0269050809f15e415f823503c1012e01883b90502001a018c03100830f2c00340318062404c0038041001e00c404d84151cad010601883151cba16e40704031800e15e4055804f0062003c0288e6300da0054025805b008201c40308eb880e3001c446844101861042036c06d00c601847a582ab04be0f4c149833b000e027c042804707de01642848bbf046a063404b406d89e602141f785ce80a3001c0278031001e02ac2bc8e6300a20054025804100da0184023807080db22343e4807280a3398c028806300c201b440d8f4b0f061e8c1e9833b05560214023826f04be0f542848efa80e740fc402903680a30a641f08e63086e40fa018c04f0156001c018805107f60b6401a80090e864122028c263000e15e40f48051014e021c01a824904aa09cc00a83a3047e033a028c263000e15e401a824b04920054192826f014e0d3c81b80511bf6241c1ea80c7076a1e0c06480a3089600ec1c98e1880a3001c2bc8411160e1e7c07840318156014403a80070156013c0398139067215e420890e70f3e023c00a8163009600c402d909f0fea097c0cb8f0301fa067419a8184811f02ac19c808f013f106c2028df8811f10146d8407591ba3d2a039c33900e31e8c3e3807308361fa481a406d8f8e0a641de8e63086e40d401d8df880a30ce422f404f8156001c2bc8e4300a2003c7fa806d015a018c7a5804f06760e8c15f82e30a1237741b78ee880db390c21b884080a302ac72180070af20234028826308be02b403180350492092c7a5801504de09ec139832f1bba03f415f81e1041208d40f78ff300761e0a028c08d0156390c20d8ff4801f098c028800e8083010412c817f03c50106020805984be02ba020c04103cd013e155825f0149012e1198da6804f0924125837d04fe0a540bc401d863e0782003c007002e0544055801d1ff241040018027202a01641dc904f002216d401587f51e01009e0a890411ff223bc16b8f01009616d40a58027209d012e0e180f5018a0ac41f681af03e90076055800702a2005c0258003009e016400e80d7123240447a58021109237e41c38efc80b309840a580b7069e008402c8ef2803b0ae40a8801720320ee401080111c0200ac07a83870039013e0a88fe71fea008405880b71ffa02ec06e814305623fcc2b981f4809702ac003804b057223bc1298325055a086c3ce874b0f8e1b6c27487e9009d012e130815100da052c05b857300b23fcc3438ee8804f016405b40078156411c02582b9000e098c04740078156027c001804b057201c40688f4b01ee10dc80883b9004237e41c38efd00560044003806100ea3adc07980270e96115c82140078572001a038c0ab013e012c7288e61004236c41c38e2100560cfc1cb807108d9012e055809f1fce390c058804b04c606e40748063049609247a5833b04de02341ff816908d903a605884bb037e05a442d409f8156027c13180e90572023e1258325011e0ab4359879d0d5a2292074c2630aee390c07480f91e96018c068845d05620fbc07540f984c60aac04640e9880a05946ee409f8156000c02582b901d217e40e880d11e9603dc21b8efd013e018403a8eb701e6066c3a587bd0f3a218c0c240f78572000c1e086430f92135c3a6879f02e1012e7218ff50096106a053c263014e0ac40f08209027e0922053c26310de1e4a04fc0a709761e4c07c82d3105e027c30740f5881e) (ReplayFast.packedGroup 5 0x240078f631f5e003c006826300920aac7a58029003a3f32004c009001a017413186fb0aee052c04382ab00fa0112004c00d00ba098c37d81b90aee0a340048249049609dc192819500360d64152821d03c20ac42ca81dd072a16143c98ee91fce060c1fb8ffa80330084007c0070512000400489070f6600040464009803200e4004803b00720024024801900463d2c00685770296003c7e68faf003b00342bb814b006638d2004c05d003a00340118035006e00647a5802f0012412c01e804f07de117201ec2a70516011200cc039004600342dc80190092033401a80370fe239ca00cc039003200e4011800d0aee00f40a5800f003a38ec79784dd1fb90076006857704c606e40e98023051a0924125827900b20b9c00e844e807b00342bb814b056500e605580071f1e0004004820f00463d2c01c909d016a023201cc00d0efa105c0f784c1005d00de0a5805c806b15dc02e402f80d6237200ec31b003900a6049800c804700a401780090046083c1278be70ee641ac0f7826f049a0c9400084210119008e006802300ae09f40a3402f804601740248023003100a6155824904de0234011805d0012051c076804880470034011802904c60e7a014c007001a098c013c2ab0091008e006802706260c7c011821f07560e6c0af402381ce008a013c00d0aee039c0dc82630556078415f831106360b2400682630aee00e40134013802e0984129865501c61442006c00d006a004c19c80370052011c0a4802504f2283c0a583d304920c940e88f4b049e012a014c03d00520104017809b001a004c01b84e10862127c77f80550185010600680350672019c0308f4b0ee2074201ec02f01360fbc0044029805e026c01a8013006e0a3400683390012082410f822300b2094c0e8802900a500be0098037001a00d41dc82a7005a161c023808303a20184080400d867200d4020828d0b6e002401e85630b02161c2c2814b20a6026c0618e6b07e200bc0238279141e09243ed8325066e0c0c802821d001a0c1c1738f0c805f00241f8802f013a1134065845501be100c4aa403d867200d402085b7007a0aac124824b08ce065403590530816014404d403d806a01042db800904c239ac032804d141e0934117826f00a200f404d4051805a0402026c035008216dc1308e6b00ca00240da824302c2414c0a7822f0136022416f4041802600da01ac01300ba00da009c339000e0102004c0350012004c024403580ba013413185770b9a00d2026c0090671005611082fb00ee00540f2808b062209e41834039851a098c2bb82490496065400d82a5043e078415f80b8803715dc13185331149)) (q (ReplayFast.packedGroup 4 0x9e418382e7061203942a284730085001601583a300060a340a482fb0026021a001c02b051a00142c08019044615cc36f800904be06d400580fd04ee08041c28002801715cc0178835020e0662004c02b000a088c146811f038a0774125400580560a3400786fb003a0014016801f004e19540bd802901fa087401f81df0562092c192800900d2002a004c0210f3e0ab40c18fe71bba00247f9402984ee21d2013c02b001e1bec01d401d8056003c37d801d0ac6052c1cf824b0072087c1928028803b00ac00786fb007a0e8c00e80d50ace0b3c1258083064a009c01c403d80560e7c007c02b04c2005401e8279018200dc0e7843b060e0b3c1268325004e03641a6800f1bb900f6130803b817a01f475c4039894e017c74f40038006061201bc003153d00460018010806b009437d81cf04be0a7407e402f843e1604017403383760172014c02903c100be41a85aa80530ac4011c0230559002600482c6804f00245ff4023801206b2010c0090821003e00484048017158c005802d0041002e004800b0ae61e8c3e383bf0596003a010c00908d9007610f859503c100662bb80188037002442b401984460a34131824b038a07740f0400f8012036a006c4f3001302ac007800d003200247b185770296098c71a801b00c6009c7a5401b8032) (q (ReplayFast.packedGroup 2 0xa3400180090016052417d80050066021c130801700f60952005c0030056002c13080170dbe07d403782b1006e00440fb8245064a008c0778f4b00ce3a7a005c02b0016000c1468087018200d401b400b8012000c015839b074600fc19e8a0f010d0026001802b00620e6c10f80050dbe005404380250df6) (ReplayFast.packedGroup 0 0xc002800100363fdc1e2900c800b000c003828880070034015805d0056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29973 : (runProg 6 (evenMask 217) (s29973,get4 s29973 0) p29973).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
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
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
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
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h34 h41 h42 h50 h51 h55 h57 h69 h74 h85 h89 h98 h101 h105 h117 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s29973 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3763,(R (R (R Z7719 u55 55) u89 89) u119 119),(R u1 Z13 1)⟩,⟨(R Z984 u81 81),Z5152,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1866 u98 98),Z5869,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u113 Z2921 113),(R Z6862 u101 101),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z268 u2 2),Z4041,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u32 Z1206 32),Z5347,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R u41 (R (R Z2105 u9 9) u33 33) 41) u42 42),(R Z6138 u101 101),(R (R u41 (R (R Z2105 u9 9) u33 33) 41) u42 42),(R (R u41 (R (R Z2105 u9 9) u33 33) 41) u42 42)⟩,⟨Z3103,Z7067,Z3103,Z3103⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4577,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1414 32),Z5574,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2364 48),Z6396,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7374 u101 101),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z720 u74 74),(R Z4984 u42 42),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1602 96),Z5751,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u113 Z2605 113),Z6664,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3503,Z7534,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3829,Z7785,(R u65 Z118 65)⟩,⟨Z1018,Z5196,Z1018,Z1018⟩,⟨(R Z1896 u33 33),Z5970,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨Z2990,(R Z6924 u101 101),Z2990,Z2990⟩⟩,⟨⟨Z303,Z4168,Z303,Z303⟩,⟨(R u96 Z1244 96),Z5387,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u41 Z2204 41),(R Z6252 u89 89),(R u41 Z2204 41),(R u41 Z2204 41)⟩,⟨Z3137,(R Z7122 u89 89),Z3137,Z3137⟩⟩,⟨⟨Z564,Z4713,Z564,Z564⟩,⟨(R u96 Z1457 96),Z5627,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2429 112),Z6446,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3337,Z7405,Z3337,Z3337⟩⟩,⟨⟨Z767,Z5056,Z767,Z767⟩,⟨(R u96 Z1647 96),Z5786,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2671,(R (R Z6696 u55 55) u119 119),Z2671,Z2671⟩,⟨Z3564,Z7559,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z174,Z3862,(R Z7809 u101 101),Z174⟩,⟨Z1041,Z5252,Z1041,Z1041⟩,⟨(R (R Z1972 u98 98) u101 101),Z6024,(R (R Z1972 u98 98) u101 101),(R (R Z1972 u98 98) u101 101)⟩,⟨Z3026,(R Z6983 u89 89),Z3026,Z3026⟩⟩,⟨⟨(R Z348 u69 69),Z4245,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1351,Z5413,Z1351,Z1351⟩,⟨(R u48 Z2249 48),Z6292,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3181,Z7158,Z3181,Z3181⟩⟩,⟨⟨Z626,Z4787,Z626,Z626⟩,⟨(R u32 Z1520 32),Z5677,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2472 112),(R Z6569 u101 101),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3397,(R (R Z7457 u55 55) u119 119),Z3397,Z3397⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5076,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u42 42) u50 50),Z5824,(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u42 42) u50 50),(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u42 42) u50 50)⟩,⟨Z2743,Z6743,Z2743,Z2743⟩,⟨Z3633,Z7602,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3886,(R (R Z7849 u55 55) u119 119),(R u1 Z195 1)⟩,⟨(R u85 Z1127 85),Z5280,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u48 Z2041 48),Z6078,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3049,(R Z7011 u101 101),Z3049,Z3049⟩⟩,⟨⟨Z403,Z4409,Z403,Z403⟩,⟨Z1381,Z5501,Z1381,Z1381⟩,⟨(R u41 Z2308 41),Z6340,(R u41 Z2308 41),(R u41 Z2308 41)⟩,⟨(R Z3236 u55 55),(R Z7321 u89 89),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z657,Z4898,Z657,Z657⟩,⟨(R u96 Z1559 96),Z5716,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R Z6614 u55 55) u101 101) u119 119),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3449,Z7492,Z3449,Z3449⟩⟩,⟨⟨(R Z931 u81 81),(R Z5120 u42 42),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1814,(R Z5852 u42 42),Z1814,Z1814⟩,⟨Z2780,(R Z6834 u89 89),Z2780,Z2780⟩,⟨Z3680,(R (R Z7629 u55 55) u119 119),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3769,(R (R (R Z7727 u55 55) u89 89) u119 119),(R u65 Z23 65)⟩,⟨Z989,Z5163,Z989,Z989⟩,⟨(R Z1870 u98 98),Z5875,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2946,(R (R Z6874 u55 55) u119 119),Z2946,Z2946⟩⟩,⟨⟨Z288,(R Z4093 u42 42),Z288,Z288⟩,⟨(R u32 Z1215 32),Z5357,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2183 u98 98) u105 105),Z6150,(R (R Z2183 u98 98) u105 105),(R (R Z2183 u98 98) u105 105)⟩,⟨Z3108,Z7082,Z3108,Z3108⟩⟩,⟨⟨Z542,Z4613,Z542,Z542⟩,⟨(R u32 Z1426 32),Z5584,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2378 112),(R Z6418 u101 101),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3320,(R (R Z7384 u55 55) u119 119),Z3320,Z3320⟩⟩,⟨⟨Z735,Z5007,Z735,Z735⟩,⟨(R u96 Z1606 96),Z5760,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2628,Z6672,Z2628,Z2628⟩,⟨Z3512,Z7538,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3842,Z7790,(R u65 Z128 65)⟩,⟨Z1023,Z5203,Z1023,Z1023⟩,⟨Z1927,(R Z5986 u89 89),Z1927,Z1927⟩,⟨Z2995,(R Z6948 u89 89),Z2995,Z2995⟩⟩,⟨⟨Z310,Z4189,Z310,Z310⟩,⟨(R Z1275 u9 9),Z5393,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨Z2223,Z6270,Z2223,Z2223⟩,⟨(R Z3152 u117 117),(R Z7126 u89 89),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R u10 Z569 10),Z4741,(R u10 Z569 10),(R u10 Z569 10)⟩,⟨Z1482,(R Z5637 u42 42),Z1482,Z1482⟩,⟨(R u112 Z2433 112),(R (R Z6504 u89 89) u101 101),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3352,(R Z7412 u89 89),Z3352,Z3352⟩⟩,⟨⟨Z775,Z5061,Z775,Z775⟩,⟨(R u96 Z1651 96),(R Z5799 u42 42),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2675,Z6708,Z2675,Z2675⟩,⟨Z3589,(R (R Z7563 u55 55) u119 119),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z182,Z3868,(R (R (R Z7813 u55 55) u101 101) u119 119),Z182⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5259,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1976 u98 98),Z6038,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z3032,(R (R (R Z6988 u55 55) u89 89) u119 119),Z3032,Z3032⟩⟩,⟨⟨Z353,Z4317,Z353,Z353⟩,⟨(R (R Z1357 u74 74) u89 89),Z5417,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u112 Z2273 112),Z6300,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3190,Z7166,Z3190,Z3190⟩⟩,⟨⟨Z633,(R Z4831 u42 42),Z633,Z633⟩,⟨(R u32 Z1531 32),(R Z5690 u42 42),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2476 112),Z6582,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3417,(R Z7463 u101 101),Z3417,Z3417⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5086,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5829,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2750,(R Z6771 u101 101),Z2750,Z2750⟩,⟨Z3641,(R Z7607 u101 101),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3985,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u85 Z1131 85),Z5303,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u48 Z2048 48),(R (R Z6088 u55 55) u119 119),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3054,(R Z7015 u101 101),Z3054,Z3054⟩⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),(R Z4444 u42 42),(R (R (R Z455 u74 74) u89 89) u105 105),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,⟨Z1395,Z5526,Z1395,Z1395⟩,⟨Z2315,Z6346,Z2315,Z2315⟩,⟨(R Z3259 u119 119),(R (R Z7345 u89 89) u101 101),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R Z666 u69 69),Z4911,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u32 Z1574 32),Z5730,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u113 Z2512 113),(R Z6621 u101 101),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3456,(R (R Z7497 u55 55) u119 119),Z3456,Z3456⟩⟩,⟨⟨Z936,Z5128,Z936,Z936⟩,⟨(R u34 Z1819 34),Z5856,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R Z2784 u117 117),(R Z6838 u89 89),(R Z2784 u117 117),(R Z2784 u117 117)⟩,⟨Z3703,(R Z7699 u89 89),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3794,(R Z7771 u101 101),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z993,Z5183,Z993,Z993⟩,⟨Z1881,Z5943,Z1881,Z1881⟩,⟨Z2976,Z6881,Z2976,Z2976⟩⟩,⟨⟨(R Z294 u69 69),Z4121,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u32 Z1221 32),Z5371,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R Z2187 u74 74) u98 98) u105 105),Z6160,(R (R (R Z2187 u74 74) u98 98) u105 105),(R (R (R Z2187 u74 74) u98 98) u105 105)⟩,⟨Z3115,Z7093,Z3115,Z3115⟩⟩,⟨⟨Z551,Z4633,Z551,Z551⟩,⟨(R u96 Z1440 96),Z5603,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2389 112),Z6430,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3324,(R (R Z7392 u55 55) u119 119),Z3324,Z3324⟩⟩,⟨⟨Z740,Z5025,Z740,Z740⟩,⟨(R u32 Z1628 32),Z5776,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2648,Z6680,Z2648,Z2648⟩,⟨Z3531,(R Z7543 u101 101),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z158,Z3852,Z7794,Z158⟩,⟨Z1028,Z5229,Z1028,Z1028⟩,⟨Z1932,(R Z5999 u101 101),Z1932,Z1932⟩,⟨Z2999,(R Z6960 u89 89),Z2999,Z2999⟩⟩,⟨⟨Z320,Z4212,Z320,Z320⟩,⟨Z1307,(R Z5402 u42 42),Z1307,Z1307⟩,⟨(R Z2236 u105 105),(R (R Z6278 u55 55) u119 119),(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨(R Z3157 u117 117),(R (R Z7141 u55 55) u119 119),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R Z612 u74 74),Z4757,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u85 Z1501 85),Z5650,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2437 112),(R Z6516 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3372,Z7420,Z3372,Z3372⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5065,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1655 96),Z5809,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2679,(R Z6723 u101 101),Z2679,Z2679⟩,⟨Z3614,(R Z7583 u89 89),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z186,Z3875,(R Z7817 u101 101),Z186⟩,⟨Z1114,Z5264,Z1114,Z1114⟩,⟨Z2021,Z6046,Z2021,Z2021⟩,⟨Z3041,(R Z7001 u101 101),Z3041,Z3041⟩⟩,⟨⟨Z374,Z4349,Z374,Z374⟩,⟨Z1363,Z5464,Z1363,Z1363⟩,⟨(R u112 Z2285 112),(R Z6318 u101 101),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3208,Z7311,Z3208,Z3208⟩⟩,⟨⟨(R Z640 u9 9),Z4846,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1535 32),Z5696,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2480 112),Z6594,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3427,(R Z7467 u101 101),Z3427,Z3427⟩⟩,⟨⟨Z922,Z5097,Z922,Z922⟩,⟨Z1798,(R Z5840 u42 42),Z1798,Z1798⟩,⟨(R Z2759 u50 50),(R Z6798 u101 101),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3649,(R Z7611 u101 101),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z249,Z4001,Z249,Z249⟩,⟨(R u85 Z1175 85),Z5307,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u112 Z2064 112),Z6100,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3080,Z7030,Z3080,Z3080⟩⟩,⟨⟨(R (R u10 (R (R Z483 u2 2) u9 9) 10) u42 42),Z4481,(R (R u10 (R (R Z483 u2 2) u9 9) 10) u42 42),(R (R u10 (R (R Z483 u2 2) u9 9) 10) u42 42)⟩,⟨Z1405,Z5545,Z1405,Z1405⟩,⟨(R (R Z2343 u101 101) u105 105),Z6366,(R (R Z2343 u101 101) u105 105),(R (R Z2343 u101 101) u105 105)⟩,⟨Z3264,(R Z7350 u89 89),Z3264,Z3264⟩⟩,⟨⟨Z671,Z4927,Z671,Z671⟩,⟨(R u32 Z1578 32),Z5741,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u113 Z2550 113),(R Z6625 u101 101),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3488,(R (R Z7514 u89 89) u101 101),Z3488,Z3488⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5139,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1828,Z5860,Z1828,Z1828⟩,⟨(R Z2865 u55 55),(R (R Z6852 u55 55) u119 119),(R Z2865 u55 55),(R Z2865 u55 55)⟩,⟨Z3719,(R Z7704 u89 89),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3823,(R Z7775 u101 101),(R (R Z87 u74 74) u98 98)⟩,⟨Z1014,Z5188,Z1014,Z1014⟩,⟨Z1891,Z5958,Z1891,Z1891⟩,⟨Z2984,(R Z6893 u101 101),Z2984,Z2984⟩⟩,⟨⟨(R Z298 u69 69),Z4148,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u96 Z1236 96),Z5376,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u41 Z2193 41),Z6238,(R u41 Z2193 41),(R u41 Z2193 41)⟩,⟨Z3125,Z7104,Z3125,Z3125⟩⟩,⟨⟨Z560,(R Z4657 u42 42),Z560,Z560⟩,⟨(R u96 Z1450 96),Z5622,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2407 48),Z6438,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3328,Z7398,Z3328,Z3328⟩⟩,⟨⟨Z749,Z5048,Z749,Z749⟩,⟨(R u96 Z1643 96),Z5781,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2664,Z6688,Z2664,Z2664⟩,⟨Z3555,Z7554,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3858,(R Z7805 u101 101),(R (R Z162 u2 2) u3 3)⟩,⟨Z1035,(R Z5240 u42 42),Z1035,Z1035⟩,⟨Z1948,Z6012,Z1948,Z1948⟩,⟨Z3018,Z6966,Z3018,Z3018⟩⟩,⟨⟨Z335,Z4233,Z335,Z335⟩,⟨(R u10 Z1317 10),Z5408,(R u10 Z1317 10),(R u10 Z1317 10)⟩,⟨Z2240,Z6285,Z2240,Z2240⟩,⟨Z3167,(R (R (R Z7148 u55 55) u101 101) u119 119),Z3167,Z3167⟩⟩,⟨⟨Z618,Z4773,Z618,Z618⟩,⟨Z1508,Z5668,Z1508,Z1508⟩,⟨(R u48 Z2462 48),(R Z6524 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3384,(R (R (R Z7440 u55 55) u89 89) u119 119),Z3384,Z3384⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5069,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5814,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2698 49),(R Z6737 u89 89),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3618,(R Z7597 u101 101),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z190,Z3879,Z7840,Z190⟩,⟨(R u85 Z1122 85),Z5269,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z2028 u119 119),(R Z6058 u89 89),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3045,Z7006,Z3045,Z3045⟩⟩,⟨⟨Z380,Z4369,Z380,Z380⟩,⟨Z1375,Z5479,Z1375,Z1375⟩,⟨(R u41 Z2300 41),Z6332,(R u41 Z2300 41),(R u41 Z2300 41)⟩,⟨Z3224,(R (R Z7316 u55 55) u119 119),Z3224,Z3224⟩⟩,⟨⟨Z647,Z4863,Z647,Z647⟩,⟨(R u96 Z1549 96),Z5703,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2484 112),(R Z6606 u101 101),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3437,Z7482,Z3437,Z3437⟩⟩,⟨⟨Z926,Z5105,Z926,Z926⟩,⟨Z1808,(R Z5848 u42 42),Z1808,Z1808⟩,⟨Z2775,(R (R Z6814 u55 55) u119 119),Z2775,Z2775⟩,⟨Z3665,Z7625,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z261,(R Z4021 u42 42),Z261,Z261⟩,⟨(R u85 Z1186 85),Z5336,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u112 Z2071 112),Z6114,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3092,(R Z7060 u101 101),Z3092,Z3092⟩⟩,⟨⟨Z519,Z4505,Z519,Z519⟩,⟨(R Z1409 u89 89),Z5560,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u48 Z2351 48),Z6382,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7366 u55 55) u119 119),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z695,Z4942,Z695,Z695⟩,⟨(R u32 Z1582 32),Z5745,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u113 Z2557 113),Z6654,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3495,(R Z7519 u89 89),Z3495,Z3495⟩⟩,⟨⟨Z969,Z5144,Z969,Z969⟩,⟨Z1852,Z5864,Z1852,Z1852⟩,⟨(R Z2888 u119 119),(R Z6858 u101 101),(R Z2888 u119 119),(R Z2888 u119 119)⟩,⟨Z3759,(R (R Z7709 u89 89) u101 101),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3764,(R Z7720 u89 89),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨(R Z985 u81 81),Z5156,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1867 u98 98),Z5870,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u113 Z2924 113),(R (R Z6870 u55 55) u119 119),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z272 u2 2),Z4065,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u32 Z1209 32),Z5350,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R u41 (R (R Z2107 u9 9) u33 33) 41) u42 42) u57 57),(R Z6139 u101 101),(R (R (R u41 (R (R Z2107 u9 9) u33 33) 41) u42 42) u57 57),(R (R (R u41 (R (R Z2107 u9 9) u33 33) 41) u42 42) u57 57)⟩,⟨Z3104,(R Z7071 u89 89),Z3104,Z3104⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4589,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1419 32),Z5576,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2375 112),(R Z6406 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3317,(R Z7375 u101 101),Z3317,Z3317⟩⟩,⟨⟨Z721,Z4992,Z721,Z721⟩,⟨(R u96 Z1603 96),Z5752,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u113 Z2615 113),Z6666,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3505,(R (R Z7535 u55 55) u119 119),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3830,(R (R Z7787 u55 55) u119 119),(R u65 Z125 65)⟩,⟨Z1019,Z5197,Z1019,Z1019⟩,⟨(R Z1897 u33 33),Z5974,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2991,Z6927,Z2991,Z2991⟩⟩,⟨⟨Z304,Z4172,Z304,Z304⟩,⟨(R u96 Z1245 96),Z5388,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u41 Z2205 41),Z6258,(R u41 Z2205 41),(R u41 Z2205 41)⟩,⟨Z3138,(R Z7123 u89 89),Z3138,Z3138⟩⟩,⟨⟨Z565,Z4717,Z565,Z565⟩,⟨(R u96 Z1458 96),(R Z5634 u42 42),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2430 112),Z6448,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3339,Z7406,Z3339,Z3339⟩⟩,⟨⟨Z768,Z5057,Z768,Z768⟩,⟨(R u96 Z1648 96),Z5787,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2672,(R (R Z6698 u55 55) u119 119),Z2672,Z2672⟩,⟨Z3572,Z7560,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z177,Z3863,(R Z7810 u101 101),Z177⟩,⟨(R u85 Z1070 85),Z5253,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z1973 u98 98) u101 101),Z6026,(R (R Z1973 u98 98) u101 101),(R (R Z1973 u98 98) u101 101)⟩,⟨Z3029,(R (R Z6984 u89 89) u101 101),Z3029,Z3029⟩⟩,⟨⟨(R Z349 u69 69),Z4257,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5414,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u48 Z2259 48),Z6294,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3182,(R (R Z7159 u55 55) u119 119),Z3182,Z3182⟩⟩,⟨⟨Z627,Z4793,Z627,Z627⟩,⟨(R u32 Z1521 32),Z5681,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2473 112),(R Z6570 u101 101),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3399,Z7459,Z3399,Z3399⟩⟩,⟨⟨Z883,Z5077,Z883,Z883⟩,⟨Z1765,Z5825,Z1765,Z1765⟩,⟨Z2744,(R (R Z6744 u55 55) u119 119),Z2744,Z2744⟩,⟨Z3635,Z7603,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3973,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u85 Z1128 85),Z5284,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u48 Z2044 48),Z6080,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3050,(R (R (R Z7012 u55 55) u101 101) u119 119),Z3050,Z3050⟩⟩,⟨⟨Z404,Z4413,Z404,Z404⟩,⟨Z1382,Z5505,Z1382,Z1382⟩,⟨(R u41 Z2312 41),Z6341,(R u41 Z2312 41),(R u41 Z2312 41)⟩,⟨Z3249,(R Z7324 u101 101),Z3249,Z3249⟩⟩,⟨⟨Z660,Z4901,Z660,Z660⟩,⟨(R u96 Z1560 96),Z5720,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u113 Z2506 113),(R (R (R Z6616 u55 55) u101 101) u119 119),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3451,(R Z7493 u101 101),Z3451,Z3451⟩⟩,⟨⟨(R Z932 u81 81),Z5122,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1815,Z5853,Z1815,Z1815⟩,⟨(R Z2781 u117 117),(R (R (R Z6835 u55 55) u89 89) u119 119),(R Z2781 u117 117),(R Z2781 u117 117)⟩,⟨Z3697,Z7630,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3771,(R (R (R Z7728 u55 55) u89 89) u119 119),(R u65 Z25 65)⟩,⟨Z990,Z5164,Z990,Z990⟩,⟨Z1874,Z5879,Z1874,Z1874⟩,⟨Z2959,(R (R Z6878 u55 55) u119 119),Z2959,Z2959⟩⟩,⟨⟨Z289,Z4105,Z289,Z289⟩,⟨(R u32 Z1216 32),Z5359,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R (R Z2184 u74 74) u98 98) u105 105),(R (R Z6154 u55 55) u119 119),(R (R (R Z2184 u74 74) u98 98) u105 105),(R (R (R Z2184 u74 74) u98 98) u105 105)⟩,⟨Z3109,(R Z7084 u89 89),Z3109,Z3109⟩⟩,⟨⟨Z544,Z4617,Z544,Z544⟩,⟨(R u32 Z1430 32),Z5585,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2385 112),(R Z6420 u101 101),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3321,Z7386,Z3321,Z3321⟩⟩,⟨⟨Z736,(R Z5014 u42 42),Z736,Z736⟩,⟨(R u96 Z1607 96),(R Z5770 u42 42),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2645,(R (R Z6674 u55 55) u119 119),Z2645,Z2645⟩,⟨Z3515,(R Z7540 u101 101),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3847,(R (R Z7791 u55 55) u119 119),(R u65 Z129 65)⟩,⟨Z1024,Z5211,Z1024,Z1024⟩,⟨(R u34 Z1929 34),Z5994,(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨Z2996,Z6950,Z2996,Z2996⟩⟩,⟨⟨Z314,Z4197,Z314,Z314⟩,⟨(R (R Z1278 u9 9) u57 57),Z5394,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2224,Z6272,Z2224,Z2224⟩,⟨(R Z3153 u117 117),(R Z7127 u89 89),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z590,Z4742,Z590,Z590⟩,⟨Z1485,Z5643,Z1485,Z1485⟩,⟨(R u112 Z2434 112),(R Z6510 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3357,(R Z7415 u101 101),Z3357,Z3357⟩⟩,⟨⟨Z777,Z5062,Z777,Z777⟩,⟨(R u96 Z1652 96),(R Z5800 u42 42),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2676,Z6712,Z2676,Z2676⟩,⟨Z3595,Z7565,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z183,Z3869,(R (R (R Z7814 u55 55) u101 101) u119 119),Z183⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R Z5261 u42 42),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1977,Z6040,Z1977,Z1977⟩,⟨Z3034,(R Z6989 u89 89),Z3034,Z3034⟩⟩,⟨⟨Z354,Z4321,Z354,Z354⟩,⟨(R (R Z1358 u74 74) u89 89),Z5434,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u112 Z2274 112),(R Z6306 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3191,(R (R Z7167 u55 55) u119 119),Z3191,Z3191⟩⟩,⟨⟨Z634,Z4839,Z634,Z634⟩,⟨(R u32 Z1532 32),(R Z5692 u42 42),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2477 112),(R (R Z6586 u55 55) u119 119),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3418,(R (R (R Z7464 u55 55) u101 101) u119 119),Z3418,Z3418⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5087,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5830,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2754,Z6777,Z2754,Z2754⟩,⟨Z3642,(R (R (R Z7608 u55 55) u101 101) u119 119),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3989,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1140,Z5304,Z1140,Z1140⟩,⟨(R u48 Z2050 48),Z6094,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3075,(R (R Z7027 u55 55) u119 119),Z3075,Z3075⟩⟩,⟨⟨(R u10 Z471 10),Z4448,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1396,Z5529,Z1396,Z1396⟩,⟨Z2319,Z6350,Z2319,Z2319⟩,⟨Z3260,(R Z7347 u89 89),Z3260,Z3260⟩⟩,⟨⟨(R Z668 u69 69),Z4916,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1575 32),Z5731,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u113 Z2513 113),(R Z6622 u101 101),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3460,Z7498,Z3460,Z3460⟩⟩,⟨⟨Z941,Z5132,Z941,Z941⟩,⟨(R u34 Z1820 34),Z5857,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R Z2785 u117 117),(R Z6848 u101 101),(R Z2785 u117 117),(R Z2785 u117 117)⟩,⟨Z3704,(R Z7700 u89 89),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3799,(R (R (R Z7772 u55 55) u101 101) u119 119),(R u65 Z62 65)⟩,⟨Z999,Z5184,Z999,Z999⟩,⟨Z1885,Z5946,Z1885,Z1885⟩,⟨Z2978,Z6883,Z2978,Z2978⟩⟩,⟨⟨(R Z295 u69 69),Z4124,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1229 96),Z5372,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2188 u74 74) u98 98),Z6164,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3119,Z7094,Z3119,Z3119⟩⟩,⟨⟨Z554,Z4641,Z554,Z554⟩,⟨(R u96 Z1444 96),(R Z5610 u42 42),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2402 48),Z6432,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3325,(R (R Z7393 u55 55) u119 119),Z3325,Z3325⟩⟩,⟨⟨Z746,Z5027,Z746,Z746⟩,⟨(R u32 Z1629 32),Z5777,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6682,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3533,(R Z7544 u101 101),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z159,Z3854,Z7795,Z159⟩,⟨Z1029,Z5230,Z1029,Z1029⟩,⟨Z1934,Z6006,Z1934,Z1934⟩,⟨Z3005,Z6962,Z3005,Z3005⟩⟩,⟨⟨(R Z323 u3 3),Z4216,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u10 Z1313 10),Z5404,(R u10 Z1313 10),(R u10 Z1313 10)⟩,⟨(R Z2237 u105 105),(R (R Z6280 u55 55) u119 119),(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3158,Z7142,Z3158,Z3158⟩⟩,⟨⟨(R Z614 u74 74),Z4758,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1502,Z5658,Z1502,Z1502⟩,⟨(R u48 Z2456 48),(R (R (R Z6518 u55 55) u89 89) u119 119),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3375,(R (R Z7436 u89 89) u101 101),Z3375,Z3375⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z5066 u42 42),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1656 96),Z5811,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2680,Z6725,Z2680,Z2680⟩,⟨Z3615,(R (R (R Z7584 u55 55) u89 89) u119 119),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z187,Z3876,(R (R Z7833 u55 55) u119 119),Z187⟩,⟨(R Z1116 u21 21),Z5265,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R (R Z2024 u101 101) u119 119),Z6048,(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨Z3042,Z7003,Z3042,Z3042⟩⟩,⟨⟨Z377,Z4353,Z377,Z377⟩,⟨Z1371,Z5475,Z1371,Z1371⟩,⟨(R u112 Z2286 112),(R Z6320 u101 101),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3210,(R Z7312 u101 101),Z3210,Z3210⟩⟩,⟨⟨(R Z643 u9 9),Z4854,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1546 96),Z5699,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2481 112),Z6596,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3428,Z7474,Z3428,Z3428⟩⟩,⟨⟨Z923,Z5100,Z923,Z923⟩,⟨Z1799,(R Z5843 u42 42),Z1799,Z1799⟩,⟨Z2771,Z6803,Z2771,Z2771⟩,⟨Z3651,Z7618,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z251,Z4009,Z251,Z251⟩,⟨(R u85 Z1177 85),Z5308,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u112 Z2065 112),Z6106,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3081,(R (R Z7033 u55 55) u119 119),Z3081,Z3081⟩⟩,⟨⟨(R (R u10 (R (R Z484 u2 2) u9 9) 10) u42 42),Z4492,(R (R u10 (R (R Z484 u2 2) u9 9) 10) u42 42),(R (R u10 (R (R Z484 u2 2) u9 9) 10) u42 42)⟩,⟨Z1406,Z5547,Z1406,Z1406⟩,⟨(R Z2344 u105 105),(R Z6370 u101 101),(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7362 u101 101),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u10 Z676 10),Z4928,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u32 Z1579 32),Z5742,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u113 Z2552 113),(R Z6626 u101 101),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3489,(R Z7516 u89 89),Z3489,Z3489⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),(R Z5141 u42 42),(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u34 Z1830 34),Z5861,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨Z2866,Z6853,Z2866,Z2866⟩,⟨Z3735,(R (R Z7706 u89 89) u101 101),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3826,Z7782,(R u65 Z115 65)⟩,⟨Z1015,Z5190,Z1015,Z1015⟩,⟨(R Z1892 u33 33),Z5960,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2985,(R (R Z6897 u55 55) u119 119),Z2985,Z2985⟩⟩,⟨⟨Z299,Z4149,Z299,Z299⟩,⟨(R u96 Z1238 96),Z5377,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u41 Z2200 41),Z6242,(R u41 Z2200 41),(R u41 Z2200 41)⟩,⟨(R Z3130 u57 57),Z7105,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z561,Z4677,Z561,Z561⟩,⟨(R u96 Z1451 96),Z5623,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2409 48),Z6440,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3331,(R Z7400 u89 89),Z3331,Z3331⟩⟩,⟨⟨Z761,Z5052,Z761,Z761⟩,⟨(R u96 Z1644 96),Z5782,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2666,(R (R Z6690 u55 55) u119 119),Z2666,Z2666⟩,⟨Z3559,Z7555,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3859,(R Z7806 u101 101),(R (R Z164 u2 2) u3 3)⟩,⟨Z1036,Z5242,Z1036,Z1036⟩,⟨Z1966,(R (R Z6014 u55 55) u119 119),Z1966,Z1966⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z6967 u55 55) u119 119),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z336,Z4236,Z336,Z336⟩,⟨(R u10 Z1327 10),Z5409,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R Z2241 u105 105),Z6287,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3175,(R Z7149 u101 101),Z3175,Z3175⟩⟩,⟨⟨Z620,Z4774,Z620,Z620⟩,⟨(R u85 Z1512 85),Z5669,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2466 48),(R Z6528 u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3385,(R Z7441 u89 89),Z3385,Z3385⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5070,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u42 42),Z5815,(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u42 42),(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u42 42)⟩,⟨Z2734,Z6739,Z2734,Z2734⟩,⟨Z3619,Z7599,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z191,Z3880,(R (R Z7843 u55 55) u119 119),Z191⟩,⟨(R u85 Z1124 85),Z5271,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R Z2029 u101 101) u119 119),Z6066,(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,⟨Z3046,Z7007,Z3046,Z3046⟩⟩,⟨⟨Z382,Z4373,Z382,Z382⟩,⟨Z1376,Z5480,Z1376,Z1376⟩,⟨(R u41 Z2302 41),(R (R Z6334 u55 55) u119 119),(R u41 Z2302 41),(R u41 Z2302 41)⟩,⟨(R Z3233 u55 55),Z7317,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z648,Z4870,Z648,Z648⟩,⟨(R u96 Z1556 96),Z5712,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2485 112),(R Z6607 u101 101),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3445,(R (R Z7483 u55 55) u119 119),Z3445,Z3445⟩⟩,⟨⟨Z927,Z5116,Z927,Z927⟩,⟨Z1810,(R Z5849 u42 42),Z1810,Z1810⟩,⟨Z2776,(R Z6830 u89 89),Z2776,Z2776⟩,⟨Z3668,Z7626,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z262,Z4025,Z262,Z262⟩,⟨(R u85 Z1188 85),Z5337,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u112 Z2073 112),Z6118,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3093,Z7062,Z3093,Z3093⟩⟩,⟨⟨Z522,Z4536,Z522,Z522⟩,⟨(R Z1410 u89 89),Z5562,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u48 Z2352 48),Z6384,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7371 u101 101),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z705,Z4947,Z705,Z705⟩,⟨(R u96 Z1599 96),Z5746,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2574 u98 98),Z6656,(R Z2574 u98 98),(R Z2574 u98 98)⟩,⟨Z3496,(R Z7520 u89 89),Z3496,Z3496⟩⟩,⟨⟨Z971,Z5145,Z971,Z971⟩,⟨Z1854,Z5866,Z1854,Z1854⟩,⟨(R Z2890 u119 119),(R (R (R Z6859 u55 55) u101 101) u119 119),(R Z2890 u119 119),(R Z2890 u119 119)⟩,⟨Z3760,(R (R Z7710 u89 89) u101 101),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3765,(R (R (R Z7723 u55 55) u89 89) u119 119),(R u65 Z19 65)⟩,⟨(R Z986 u81 81),(R Z5158 u42 42),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1868 u98 98),Z5871,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u113 Z2930 113),Z6871,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z285,Z4069,Z285,Z285⟩,⟨(R u32 Z1210 32),Z5353,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R (R u41 (R (R Z2108 u9 9) u33 33) 41) u42 42) u57 57),Z6146,(R (R (R u41 (R (R Z2108 u9 9) u33 33) 41) u42 42) u57 57),(R (R (R u41 (R (R Z2108 u9 9) u33 33) 41) u42 42) u57 57)⟩,⟨Z3105,Z7076,Z3105,Z3105⟩⟩,⟨⟨Z539,Z4605,Z539,Z539⟩,⟨(R u32 Z1420 32),Z5581,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2376 112),(R Z6408 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3318,(R Z7376 u101 101),Z3318,Z3318⟩⟩,⟨⟨(R Z723 u74 74),Z4993,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1604 96),Z5757,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u113 Z2616 113),Z6668,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3506,Z7536,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3831,Z7788,(R u65 Z126 65)⟩,⟨Z1021,Z5198,Z1021,Z1021⟩,⟨Z1924,Z5978,Z1924,Z1924⟩,⟨Z2993,(R Z6935 u89 89),Z2993,Z2993⟩⟩,⟨⟨Z308,Z4173,Z308,Z308⟩,⟨(R u96 Z1247 96),Z5389,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2209,Z6260,Z2209,Z2209⟩,⟨Z3147,(R (R (R Z7124 u55 55) u89 89) u119 119),Z3147,Z3147⟩⟩,⟨⟨(R u10 Z567 10),Z4729,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1466,(R Z5635 u42 42),Z1466,Z1466⟩,⟨(R u112 Z2431 112),(R Z6498 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3341,(R (R Z7407 u55 55) u119 119),Z3341,Z3341⟩⟩,⟨⟨Z773,Z5058,Z773,Z773⟩,⟨(R u96 Z1649 96),Z5788,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2673,(R (R Z6700 u55 55) u119 119),Z2673,Z2673⟩,⟨Z3574,(R (R Z7561 u55 55) u119 119),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z178,Z3864,(R Z7811 u101 101),Z178⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5255,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R Z1974 u101 101),Z6028,(R Z1974 u101 101),(R Z1974 u101 101)⟩,⟨Z3030,(R Z6986 u89 89),Z3030,Z3030⟩⟩,⟨⟨(R Z350 u69 69),Z4297,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R Z1355 u89 89),Z5415,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2260 48),Z6296,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3184,(R (R Z7163 u55 55) u119 119),Z3184,Z3184⟩⟩,⟨⟨Z628,Z4816,Z628,Z628⟩,⟨(R u32 Z1522 32),Z5683,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2474 112),(R Z6571 u101 101),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3412,Z7460,Z3412,Z3412⟩⟩,⟨⟨Z894,Z5078,Z894,Z894⟩,⟨(R (R Z1786 u33 33) u51 51),Z5826,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2748,(R Z6768 u89 89),Z2748,Z2748⟩,⟨Z3637,Z7604,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3977,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u85 Z1129 85),(R Z5293 u42 42),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u48 Z2045 48),Z6084,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3051,(R Z7013 u101 101),Z3051,Z3051⟩⟩,⟨⟨Z405,Z4421,Z405,Z405⟩,⟨Z1385,Z5508,Z1385,Z1385⟩,⟨(R u41 Z2313 41),Z6343,(R u41 Z2313 41),(R u41 Z2313 41)⟩,⟨Z3250,(R (R Z7328 u55 55) u119 119),Z3250,Z3250⟩⟩,⟨⟨Z663,Z4904,Z663,Z663⟩,⟨Z1572,Z5724,Z1572,Z1572⟩,⟨(R u113 Z2508 113),(R Z6618 u101 101),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3452,Z7495,Z3452,Z3452⟩⟩,⟨⟨(R Z933 u81 81),Z5123,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1817,Z5854,Z1817,Z1817⟩,⟨(R Z2782 u117 117),(R Z6836 u89 89),(R Z2782 u117 117),(R Z2782 u117 117)⟩,⟨Z3699,Z7632,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3773,(R (R (R Z7729 u55 55) u89 89) u119 119),(R u65 Z27 65)⟩,⟨Z991,(R Z5173 u42 42),Z991,Z991⟩,⟨Z1879,(R Z5922 u101 101),Z1879,Z1879⟩,⟨(R (R (R Z2970 u42 42) u50 50) u57 57),(R (R Z6879 u55 55) u119 119),(R (R (R Z2970 u42 42) u50 50) u57 57),(R (R (R Z2970 u42 42) u50 50) u57 57)⟩⟩,⟨⟨Z290,Z4109,Z290,Z290⟩,⟨(R u32 Z1218 32),Z5360,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2185 u74 74) u105 105),(R (R Z6156 u55 55) u119 119),(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,⟨Z3113,(R Z7087 u101 101),Z3113,Z3113⟩⟩,⟨⟨Z548,Z4625,Z548,Z548⟩,⟨(R u32 Z1431 32),Z5586,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2387 112),Z6426,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3322,(R (R Z7388 u55 55) u119 119),Z3322,Z3322⟩⟩,⟨⟨Z738,Z5015,Z738,Z738⟩,⟨(R u96 Z1608 96),(R Z5771 u42 42),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2646,(R (R Z6676 u55 55) u119 119),Z2646,Z2646⟩,⟨Z3527,(R Z7541 u101 101),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3848,(R (R Z7792 u55 55) u119 119),(R u65 Z130 65)⟩,⟨Z1025,Z5217,Z1025,Z1025⟩,⟨(R u34 Z1930 34),(R Z5997 u101 101),(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨Z2997,(R Z6951 u101 101),Z2997,Z2997⟩⟩,⟨⟨Z315,Z4201,Z315,Z315⟩,⟨(R (R Z1279 u9 9) u57 57),(R Z5400 u42 42),(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2232,Z6274,Z2232,Z2232⟩,⟨(R Z3155 u117 117),(R Z7137 u101 101),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z599,Z4745,Z599,Z599⟩,⟨(R Z1490 u21 21),Z5644,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2435 112),(R Z6512 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3359,Z7418,Z3359,Z3359⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5063,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1653 96),(R Z5801 u42 42),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2677,(R Z6720 u89 89),Z2677,Z2677⟩,⟨Z3596,(R Z7579 u89 89),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z184,Z3873,(R Z7815 u101 101),Z184⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5262,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1990,Z6042,Z1990,Z1990⟩,⟨Z3035,(R Z6990 u89 89),Z3035,Z3035⟩⟩,⟨⟨Z365,Z4333,Z365,Z365⟩,⟨(R Z1359 u74 74),Z5439,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2280 112),(R Z6308 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3206,(R (R Z7169 u55 55) u119 119),Z3206,Z3206⟩⟩,⟨⟨Z638,Z4840,Z638,Z638⟩,⟨(R u32 Z1533 32),Z5694,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2478 112),(R (R Z6588 u55 55) u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3420,(R Z7465 u101 101),Z3420,Z3420⟩⟩,⟨⟨Z920,Z5091,Z920,Z920⟩,⟨Z1796,Z5831,Z1796,Z1796⟩,⟨(R Z2755 u50 50),(R Z6795 u89 89),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3644,(R Z7609 u101 101),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z218 u21 21),Z3993,(R Z218 u21 21),(R Z218 u21 21)⟩,⟨Z1147,Z5305,Z1147,Z1147⟩,⟨(R u112 Z2058 112),Z6096,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3077,Z7028,Z3077,Z3077⟩⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z4453,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨Z1403,Z5537,Z1403,Z1403⟩,⟨Z2331,(R Z6358 u89 89),Z2331,Z2331⟩,⟨(R Z3261 u119 119),(R Z7348 u89 89),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R Z669 u69 69),Z4921,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u32 Z1576 32),(R Z5733 u42 42),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),(R Z6623 u101 101),(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,⟨Z3465,Z7499,Z3465,Z3465⟩⟩,⟨⟨(R Z958 u51 51),Z5133,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u34 Z1821 34),Z5858,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2853,Z6850,Z2853,Z2853⟩,⟨Z3706,(R (R (R Z7701 u55 55) u89 89) u119 119),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3810,(R Z7773 u101 101),(R u65 Z64 65)⟩,⟨Z1005,Z5185,Z1005,Z1005⟩,⟨Z1886,Z5950,Z1886,Z1886⟩,⟨Z2979,Z6886,Z2979,Z2979⟩⟩,⟨⟨(R Z296 u69 69),Z4129,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1232 96),Z5374,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2189,Z6166,Z2189,Z2189⟩,⟨Z3120,(R Z7099 u101 101),Z3120,Z3120⟩⟩,⟨⟨Z557,Z4645,Z557,Z557⟩,⟨(R u96 Z1445 96),(R Z5618 u42 42),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2404 48),(R (R Z6434 u55 55) u119 119),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3326,(R (R Z7394 u55 55) u119 119),Z3326,Z3326⟩⟩,⟨⟨Z747,Z5028,Z747,Z747⟩,⟨(R u32 Z1633 32),Z5778,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6684,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3534,(R Z7545 u101 101),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z160,Z3855,(R Z7803 u101 101),Z160⟩,⟨Z1030,Z5236,Z1030,Z1030⟩,⟨(R u34 Z1936 34),Z6008,(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨Z3006,(R Z6963 u101 101),Z3006,Z3006⟩⟩,⟨⟨(R Z326 u3 3),Z4221,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u10 Z1315 10),Z5405,(R u10 Z1315 10),(R u10 Z1315 10)⟩,⟨(R Z2238 u105 105),Z6282,(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨Z3163,(R Z7146 u101 101),Z3163,Z3163⟩⟩,⟨⟨Z616,Z4763,Z616,Z616⟩,⟨(R u85 Z1506 85),Z5661,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2457 48),(R (R (R Z6520 u55 55) u89 89) u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3378,(R Z7438 u89 89),Z3378,Z3378⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5067,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1657 96),Z5812,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u49 Z2686 49),(R (R Z6727 u55 55) u119 119),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3616,(R Z7585 u89 89),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z188,Z3877,Z7834,Z188⟩,⟨(R Z1119 u21 21),Z5266,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R (R Z2026 u101 101) u119 119),Z6050,(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,⟨Z3043,Z7004,Z3043,Z3043⟩⟩,⟨⟨Z378,Z4361,Z378,Z378⟩,⟨Z1372,Z5476,Z1372,Z1372⟩,⟨(R u112 Z2287 112),Z6328,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3211,Z7314,Z3211,Z3211⟩⟩,⟨⟨(R Z644 u9 9),Z4860,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1547 96),Z5700,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2482 112),Z6598,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3430,(R (R Z7475 u55 55) u119 119),Z3430,Z3430⟩⟩,⟨⟨Z924,Z5101,Z924,Z924⟩,⟨Z1800,(R Z5844 u42 42),Z1800,Z1800⟩,⟨Z2772,Z6804,Z2772,Z2772⟩,⟨Z3661,(R (R Z7623 u55 55) u119 119),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z256,Z4013,Z256,Z256⟩,⟨Z1180,Z5330,Z1180,Z1180⟩,⟨(R u112 Z2067 112),Z6108,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3082,Z7053,Z3082,Z3082⟩⟩,⟨⟨Z512,Z4497,Z512,Z512⟩,⟨(R Z1407 u89 89),Z5548,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R Z2345 u101 101),(R Z6372 u101 101),(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7364,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u10 Z677 10),Z4932,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u32 Z1580 32),Z5743,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u113 Z2553 113),(R Z6627 u101 101),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3491,(R Z7517 u89 89),Z3491,Z3491⟩⟩,⟨⟨Z967,Z5142,Z967,Z967⟩,⟨(R u34 Z1834 34),Z5862,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨Z2879,Z6854,Z2879,Z2879⟩,⟨Z3756,(R (R Z7707 u89 89) u101 101),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3827,(R (R Z7783 u55 55) u119 119),(R u65 Z116 65)⟩,⟨Z1016,Z5191,Z1016,Z1016⟩,⟨(R Z1893 u33 33),Z5966,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2988,Z6918,Z2988,Z2988⟩⟩,⟨⟨Z300,Z4152,Z300,Z300⟩,⟨(R u96 Z1241 96),Z5380,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u41 Z2202 41),Z6244,(R u41 Z2202 41),(R u41 Z2202 41)⟩,⟨Z3132,(R Z7119 u89 89),Z3132,Z3132⟩⟩,⟨⟨Z562,Z4688,Z562,Z562⟩,⟨(R u96 Z1452 96),Z5624,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2411 48),Z6442,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3333,Z7402,Z3333,Z3333⟩⟩,⟨⟨Z762,Z5053,Z762,Z762⟩,⟨(R u96 Z1645 96),Z5784,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2669,(R (R Z6692 u55 55) u119 119),Z2669,Z2669⟩,⟨Z3560,(R (R Z7557 u55 55) u119 119),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3860,(R Z7807 u101 101),(R (R Z165 u2 2) u3 3)⟩,⟨Z1037,Z5247,Z1037,Z1037⟩,⟨Z1970,(R (R Z6016 u55 55) u119 119),Z1970,Z1970⟩,⟨(R (R Z3023 u51 51) u57 57),Z6968,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z346,Z4237,Z346,Z346⟩,⟨Z1329,Z5410,Z1329,Z1329⟩,⟨(R u48 Z2247 48),Z6288,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3179,(R Z7150 u101 101),Z3179,Z3179⟩⟩,⟨⟨Z621,Z4778,Z621,Z621⟩,⟨(R Z1515 u89 89),(R Z5673 u42 42),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2467 48),(R Z6530 u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3394,(R Z7453 u101 101),Z3394,Z3394⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5071,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),Z5816,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨Z2736,(R Z6740 u101 101),Z2736,Z2736⟩,⟨Z3620,Z7600,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z192,Z3881,(R (R Z7844 u55 55) u119 119),Z192⟩,⟨(R u85 Z1125 85),Z5272,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u48 Z2038 48),(R Z6070 u101 101),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3047,Z7008,Z3047,Z3047⟩⟩,⟨⟨Z385,Z4389,Z385,Z385⟩,⟨Z1377,(R Z5493 u42 42),Z1377,Z1377⟩,⟨(R u41 Z2306 41),(R (R Z6336 u55 55) u119 119),(R u41 Z2306 41),(R u41 Z2306 41)⟩,⟨Z3234,Z7318,Z3234,Z3234⟩⟩,⟨⟨Z650,Z4874,Z650,Z650⟩,⟨(R u96 Z1557 96),Z5714,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2487 112),(R Z6608 u101 101),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3446,(R (R Z7484 u55 55) u119 119),Z3446,Z3446⟩⟩,⟨⟨Z928,Z5117,Z928,Z928⟩,⟨Z1812,(R Z5850 u42 42),Z1812,Z1812⟩,⟨Z2777,(R (R Z6831 u89 89) u101 101),Z2777,Z2777⟩,⟨Z3670,(R (R Z7627 u55 55) u119 119),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z263,Z4033,Z263,Z263⟩,⟨Z1191,Z5342,Z1191,Z1191⟩,⟨(R u112 Z2074 112),(R Z6126 u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3100,Z7063,Z3100,Z3100⟩⟩,⟨⟨Z531,Z4556,Z531,Z531⟩,⟨Z1411,Z5563,Z1411,Z1411⟩,⟨(R u48 Z2362 48),(R (R Z6388 u55 55) u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7372 u101 101),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z707,Z4950,Z707,Z707⟩,⟨(R u96 Z1600 96),Z5748,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u113 Z2603 113),(R (R Z6658 u55 55) u119 119),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3498,(R Z7531 u101 101),Z3498,Z3498⟩⟩,⟨⟨Z972,Z5146,Z972,Z972⟩,⟨Z1863,Z5867,Z1863,Z1863⟩,⟨(R Z2891 u119 119),(R Z6860 u101 101),(R Z2891 u119 119),(R Z2891 u119 119)⟩,⟨Z3761,(R (R Z7711 u89 89) u101 101),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3767,(R Z7726 u89 89),(R u65 Z21 65)⟩,⟨(R Z988 u81 81),Z5160,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1869,Z5872,Z1869,Z1869⟩,⟨(R (R Z2942 u89 89) u105 105),Z6872,(R (R Z2942 u89 89) u105 105),(R (R Z2942 u89 89) u105 105)⟩⟩,⟨⟨Z287,Z4081,Z287,Z287⟩,⟨(R u32 Z1212 32),Z5355,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),Z6148,(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57)⟩,⟨Z3107,(R (R Z7078 u55 55) u119 119),Z3107,Z3107⟩⟩,⟨⟨Z541,Z4609,Z541,Z541⟩,⟨(R u32 Z1425 32),Z5583,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2377 112),Z6414,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3319,Z7383,Z3319,Z3319⟩⟩,⟨⟨Z724,Z4996,Z724,Z724⟩,⟨(R u96 Z1605 96),Z5759,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2617 113),Z6670,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3510,Z7537,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3832,Z7789,(R u65 Z127 65)⟩,⟨Z1022,Z5202,Z1022,Z1022⟩,⟨(R u34 Z1925 34),Z5980,(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨Z2994,(R Z6938 u101 101),Z2994,Z2994⟩⟩,⟨⟨Z309,Z4181,Z309,Z309⟩,⟨Z1255,Z5391,Z1255,Z1255⟩,⟨Z2214,(R Z6262 u101 101),Z2214,Z2214⟩,⟨Z3150,(R Z7125 u89 89),Z3150,Z3150⟩⟩,⟨⟨(R u10 Z568 10),Z4734,(R u10 Z568 10),(R u10 Z568 10)⟩,⟨Z1472,(R Z5636 u42 42),Z1472,Z1472⟩,⟨(R u112 Z2432 112),(R (R Z6502 u89 89) u101 101),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3351,Z7410,Z3351,Z3351⟩⟩,⟨⟨Z774,Z5060,Z774,Z774⟩,⟨(R u96 Z1650 96),(R Z5796 u42 42),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2674,Z6704,Z2674,Z2674⟩,⟨Z3579,(R (R Z7562 u55 55) u119 119),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z179,Z3866,(R (R (R Z7812 u55 55) u101 101) u119 119),Z179⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5258,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R (R Z1975 u98 98) u101 101),Z6030,(R (R Z1975 u98 98) u101 101),(R (R Z1975 u98 98) u101 101)⟩,⟨Z3031,(R Z6987 u89 89),Z3031,Z3031⟩⟩,⟨⟨(R Z352 u69 69),Z4301,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5416,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u48 Z2261 48),Z6298,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3189,Z7164,Z3189,Z3189⟩⟩,⟨⟨Z632,Z4820,Z632,Z632⟩,⟨(R u32 Z1523 32),Z5684,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2475 112),Z6578,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3413,(R Z7462 u101 101),Z3413,Z3413⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5083,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5827,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2749,Z6770,Z2749,Z2749⟩,⟨Z3639,(R Z7606 u101 101),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3981,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u85 Z1130 85),Z5298,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u48 Z2047 48),(R (R Z6086 u55 55) u119 119),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3052,(R Z7014 u101 101),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z443 65),Z4437,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1394,Z5511,Z1394,Z1394⟩,⟨(R u41 Z2314 41),Z6344,(R u41 Z2314 41),(R u41 Z2314 41)⟩,⟨Z3253,(R Z7344 u89 89),Z3253,Z3253⟩⟩,⟨⟨(R Z665 u69 69),Z4910,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u32 Z1573 32),Z5727,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u113 Z2509 113),(R Z6620 u101 101),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3455,Z7496,Z3455,Z3455⟩⟩,⟨⟨(R Z934 u81 81),Z5127,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1818,Z5855,Z1818,Z1818⟩,⟨(R Z2783 u117 117),(R Z6837 u89 89),(R Z2783 u117 117),(R Z2783 u117 117)⟩,⟨Z3701,(R (R Z7697 u89 89) u101 101),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3774,(R Z7770 u101 101),(R u65 Z32 65)⟩,⟨Z992,(R Z5177 u42 42),Z992,Z992⟩,⟨Z1880,Z5934,Z1880,Z1880⟩,⟨(R (R (R Z2971 u42 42) u50 50) u57 57),(R (R Z6880 u55 55) u119 119),(R (R (R Z2971 u42 42) u50 50) u57 57),(R (R (R Z2971 u42 42) u50 50) u57 57)⟩⟩,⟨⟨Z291,Z4113,Z291,Z291⟩,⟨(R u32 Z1219 32),Z5368,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R Z2186 u74 74) u98 98) u105 105),Z6158,(R (R (R Z2186 u74 74) u98 98) u105 105),(R (R (R Z2186 u74 74) u98 98) u105 105)⟩,⟨Z3114,(R (R Z7091 u55 55) u119 119),Z3114,Z3114⟩⟩,⟨⟨Z550,Z4632,Z550,Z550⟩,⟨(R u32 Z1432 32),(R Z5591 u42 42),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2388 112),Z6428,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3323,Z7391,Z3323,Z3323⟩⟩,⟨⟨Z739,(R Z5022 u42 42),Z739,Z739⟩,⟨(R u32 Z1627 32),Z5775,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2647,Z6678,Z2647,Z2647⟩,⟨Z3528,(R (R (R Z7542 u55 55) u101 101) u119 119),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z141,Z3849,(R (R Z7793 u55 55) u119 119),Z141⟩,⟨Z1027,Z5225,Z1027,Z1027⟩,⟨(R u34 Z1931 34),(R Z5998 u101 101),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z2998,(R (R Z6955 u55 55) u119 119),Z2998,Z2998⟩⟩,⟨⟨Z316,Z4205,Z316,Z316⟩,⟨(R (R Z1280 u9 9) u57 57),(R Z5401 u42 42),(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2235,Z6276,Z2235,Z2235⟩,⟨(R Z3156 u117 117),Z7139,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z600,Z4751,Z600,Z600⟩,⟨(R u85 Z1500 85),Z5648,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2436 112),(R Z6514 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3368,(R (R Z7419 u55 55) u119 119),Z3368,Z3368⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5064,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1654 96),Z5807,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2678,Z6722,Z2678,Z2678⟩,⟨Z3613,(R (R Z7580 u89 89) u101 101),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z185,Z3874,(R Z7816 u101 101),Z185⟩,⟨Z1095,Z5263,Z1095,Z1095⟩,⟨(R Z2002 u55 55),Z6044,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z3037,(R Z6991 u89 89),Z3037,Z3037⟩⟩,⟨⟨Z372,Z4337,Z372,Z372⟩,⟨Z1360,Z5459,Z1360,Z1360⟩,⟨(R u112 Z2281 112),Z6314,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3207,(R Z7309 u89 89),Z3207,Z3207⟩⟩,⟨⟨(R Z639 u9 9),Z4843,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1534 32),Z5695,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2479 112),Z6590,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3424,(R Z7466 u101 101),Z3424,Z3424⟩⟩,⟨⟨Z921,Z5093,Z921,Z921⟩,⟨Z1797,Z5836,Z1797,Z1797⟩,⟨(R Z2756 u50 50),Z6797,(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3647,(R Z7610 u101 101),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z247,Z3997,Z247,Z247⟩,⟨Z1148,Z5306,Z1148,Z1148⟩,⟨(R u112 Z2061 112),Z6098,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3078,Z7029,Z3078,Z3078⟩⟩,⟨⟨(R (R u10 (R (R Z481 u2 2) u9 9) 10) u42 42),Z4461,(R (R u10 (R (R Z481 u2 2) u9 9) 10) u42 42),(R (R u10 (R (R Z481 u2 2) u9 9) 10) u42 42)⟩,⟨Z1404,Z5543,Z1404,Z1404⟩,⟨(R (R Z2342 u101 101) u105 105),(R Z6360 u89 89),(R (R Z2342 u101 101) u105 105),(R (R Z2342 u101 101) u105 105)⟩,⟨(R Z3262 u119 119),(R (R (R Z7349 u55 55) u89 89) u119 119),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R Z670 u69 69),Z4926,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u32 Z1577 32),Z5738,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u113 Z2549 113),(R Z6624 u101 101),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3467,Z7500,Z3467,Z3467⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5138,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u34 Z1822 34),Z5859,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R Z2864 u55 55),Z6851,(R Z2864 u55 55),(R Z2864 u55 55)⟩,⟨Z3716,(R Z7703 u89 89),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3813,(R Z7774 u101 101),(R u65 Z67 65)⟩,⟨Z1010,Z5186,Z1010,Z1010⟩,⟨Z1887,Z5954,Z1887,Z1887⟩,⟨Z2982,(R Z6890 u89 89),Z2982,Z2982⟩⟩,⟨⟨(R Z297 u69 69),Z4133,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1235 96),(R Z5375 u42 42),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u41 Z2191 41),Z6234,(R u41 Z2191 41),(R u41 Z2191 41)⟩,⟨Z3121,(R (R Z7103 u55 55) u119 119),Z3121,Z3121⟩⟩,⟨⟨Z559,(R Z4653 u42 42),Z559,Z559⟩,⟨(R u96 Z1446 96),Z5621,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2405 48),(R (R Z6436 u55 55) u119 119),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3327,Z7396,Z3327,Z3327⟩⟩,⟨⟨Z748,Z5047,Z748,Z748⟩,⟨(R u32 Z1642 32),Z5779,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2659,Z6686,Z2659,Z2659⟩,⟨Z3553,Z7552,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z161,Z3856,(R (R (R Z7804 u55 55) u101 101) u119 119),Z161⟩,⟨Z1031,Z5237,Z1031,Z1031⟩,⟨(R u34 Z1943 34),Z6010,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨Z3009,Z6965,Z3009,Z3009⟩⟩,⟨⟨Z332,Z4229,Z332,Z332⟩,⟨Z1316,Z5406,Z1316,Z1316⟩,⟨(R Z2239 u105 105),Z6284,(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨Z3166,(R Z7147 u101 101),Z3166,Z3166⟩⟩,⟨⟨(R Z617 u74 74),Z4767,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u85 Z1507 85),Z5666,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2461 48),(R Z6522 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3380,(R Z7439 u89 89),Z3380,Z3380⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5068,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1658 96),Z5813,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u49 Z2687 49),Z6734,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3617,(R Z7587 u89 89),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z189,Z3878,(R (R Z7839 u55 55) u119 119),Z189⟩,⟨Z1121,Z5267,Z1121,Z1121⟩,⟨(R (R Z2027 u101 101) u119 119),Z6052,(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,⟨Z3044,(R (R Z7005 u55 55) u119 119),Z3044,Z3044⟩⟩,⟨⟨Z379,Z4365,Z379,Z379⟩,⟨Z1374,Z5478,Z1374,Z1374⟩,⟨Z2295,Z6330,Z2295,Z2295⟩,⟨Z3223,Z7315,Z3223,Z3223⟩⟩,⟨⟨Z645,(R Z4861 u42 42),Z645,Z645⟩,⟨(R u96 Z1548 96),Z5702,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2483 112),(R Z6605 u101 101),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3434,(R (R Z7479 u55 55) u119 119),Z3434,Z3434⟩⟩,⟨⟨Z925,Z5104,Z925,Z925⟩,⟨Z1801,(R Z5845 u42 42),Z1801,Z1801⟩,⟨Z2774,(R Z6810 u101 101),Z2774,Z2774⟩,⟨Z3663,Z7624,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z257,Z4017,Z257,Z257⟩,⟨(R u85 Z1185 85),Z5334,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u112 Z2070 112),Z6110,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3087,(R Z7057 u89 89),Z3087,Z3087⟩⟩,⟨⟨Z518,Z4501,Z518,Z518⟩,⟨(R Z1408 u89 89),Z5558,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2350 48),Z6378,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7365,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u10 Z678 10),Z4940,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u32 Z1581 32),Z5744,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u113 Z2555 113),(R Z6628 u101 101),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3493,(R (R (R Z7518 u55 55) u89 89) u119 119),Z3493,Z3493⟩⟩,⟨⟨Z968,Z5143,Z968,Z968⟩,⟨Z1850,Z5863,Z1850,Z1850⟩,⟨(R Z2887 u119 119),(R Z6857 u101 101),(R Z2887 u119 119),(R Z2887 u119 119)⟩,⟨Z3758,(R (R (R (R Z7708 u55 55) u89 89) u101 101) u119 119),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3828,Z7784,(R u65 Z117 65)⟩,⟨Z1017,Z5192,Z1017,Z1017⟩,⟨(R Z1894 u33 33),Z5968,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨Z2989,(R Z6921 u89 89),Z2989,Z2989⟩⟩,⟨⟨Z302,Z4157,Z302,Z302⟩,⟨(R u96 Z1242 96),Z5381,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u41 Z2203 41),(R Z6250 u89 89),(R u41 Z2203 41),(R u41 Z2203 41)⟩,⟨Z3135,(R (R Z7120 u89 89) u101 101),Z3135,Z3135⟩⟩,⟨⟨Z563,Z4709,Z563,Z563⟩,⟨(R u96 Z1456 96),(R Z5625 u42 42),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2428 112),Z6444,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3335,(R Z7403 u101 101),Z3335,Z3335⟩⟩,⟨⟨Z763,Z5054,Z763,Z763⟩,⟨(R u96 Z1646 96),Z5785,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2670,(R (R Z6694 u55 55) u119 119),Z2670,Z2670⟩,⟨Z3561,Z7558,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z173,Z3861,(R (R (R Z7808 u55 55) u101 101) u119 119),Z173⟩,⟨Z1040,Z5248,Z1040,Z1040⟩,⟨(R (R Z1971 u98 98) u101 101),Z6018,(R (R Z1971 u98 98) u101 101),(R (R Z1971 u98 98) u101 101)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6969,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z347 u69 69),Z4241,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1348,Z5411,Z1348,Z1348⟩,⟨(R u48 Z2248 48),Z6290,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3180,(R Z7151 u101 101),Z3180,Z3180⟩⟩,⟨⟨Z622,Z4779,Z622,Z622⟩,⟨Z1519,Z5674,Z1519,Z1519⟩,⟨(R u48 Z2471 48),(R Z6532 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3395,Z7456,Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5072,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R u34 (R (R Z1736 u2 2) u33 33) 34) u42 42) u50 50),Z5823,(R (R (R u34 (R (R Z1736 u2 2) u33 33) 34) u42 42) u50 50),(R (R (R u34 (R (R Z1736 u2 2) u33 33) 34) u42 42) u50 50)⟩,⟨Z2742,Z6742,Z2742,Z2742⟩,⟨Z3632,(R (R Z7601 u55 55) u119 119),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z193,Z3885,(R (R Z7845 u55 55) u119 119),Z193⟩,⟨(R u85 Z1126 85),(R Z5278 u42 42),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u48 Z2039 48),(R Z6071 u101 101),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3048,(R Z7010 u101 101),Z3048,Z3048⟩⟩,⟨⟨Z400,Z4405,Z400,Z400⟩,⟨Z1380,Z5499,Z1380,Z1380⟩,⟨(R u41 Z2307 41),Z6338,(R u41 Z2307 41),(R u41 Z2307 41)⟩,⟨(R Z3235 u55 55),Z7319,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z656,Z4875,Z656,Z656⟩,⟨(R u96 Z1558 96),Z5715,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u49 Z2501 49),(R Z6610 u101 101),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3447,(R (R Z7485 u55 55) u119 119),Z3447,Z3447⟩⟩,⟨⟨(R Z930 u81 81),Z5118,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1813,(R Z5851 u42 42),Z1813,Z1813⟩,⟨Z2778,(R Z6833 u89 89),Z2778,Z2778⟩,⟨Z3672,(R (R Z7628 u55 55) u119 119),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z267,Z4037,Z267,Z267⟩,⟨(R Z1199 u119 119),(R Z5345 u42 42),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u112 Z2076 112),(R Z6137 u101 101),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3101,(R (R Z7064 u55 55) u119 119),Z3101,Z3101⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4572,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R Z1412 u89 89),Z5573,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u48 Z2363 48),Z6392,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z7373 u55 55) u101 101) u119 119),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z718 u74 74),Z4957,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1601 96),Z5750,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u113 Z2604 113),(R (R Z6660 u55 55) u119 119),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3500,Z7533,Z3500,Z3500⟩⟩,⟨⟨(R Z983 u81 81),Z5147,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1865 u98 98),Z5868,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2892,(R Z6861 u101 101),Z2892,Z2892⟩,⟨Z3762,(R Z7718 u89 89),Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29973 ok29973)
