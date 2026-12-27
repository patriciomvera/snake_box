import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s42643 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309943) (lf 90117) (lf 90117)) (node (lf 11879686313) (lf 1135039058432458864) (lf 11879686313) (lf 11879686313)) (node (lf 48933972369477) (lf 1157559260625666158) (lf 48933972369477) (lf 48933972369477)) (node (lf 2039929) (lf 945840589646381082) (lf 2039929) (lf 2039929))) (node (node (lf 14026924173) (lf 927831143905607708) (lf 14026924173) (lf 14026924173)) (node (lf 67624059232307) (lf 9371729710346070769708) (lf 67624059232307) (lf 67624059232307)) (node (lf 16711884953) (lf 1071931485487251464) (lf 16711884953) (lf 16711884953)) (node (lf 140204578824383) (lf 16778215460) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 50031738707979) (lf 981879287706239020) (lf 50031738707979) (lf 50031738707979)) (node (lf 1056825) (lf 1144052852273938504) (lf 1056825) (lf 1056825)) (node (lf 1810641) (lf 7231799294908138962958) (lf 1810641) (lf 1810641)) (node (lf 3473695) (lf 15570108466) (lf 3473695) (lf 3473695))) (node (node (lf 1324083581899038754) (lf 1135009371618508858) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1486246157188956170) (lf 84671052791834) (lf 1486246157188956170) (lf 1486246157188956170)) (node (lf 13503521126143666798638) (lf 84672461881366) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3195211) (lf 8707908145663846449220) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1188989885655097348) (lf 3416479) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 64325255864357) (lf 6862900447727854010392) (lf 64325255864357) (lf 64325255864357)) (node (lf 134705007206597) (lf 8781289765007005958152) (lf 134705007206597) (lf 134705007206597)) (node (lf 9445854497302006923448) (lf 945840589646479386) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14295670941) (lf 819744752982736926) (lf 14295670941) (lf 14295670941)) (node (lf 4094124077) (lf 1080959575597318190) (lf 4094124077) (lf 4094124077)) (node (lf 138003407855771) (lf 8781713103371979554824) (lf 138003407855771) (lf 138003407855771)) (node (lf 3187075) (lf 1107994367903711268) (lf 3187075) (lf 3187075))) (node (node (lf 981871590655615114) (lf 963877534318641198) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1728707) (lf 9372081009808703979598) (lf 1728707) (lf 1728707)) (node (lf 1621361844068098088) (lf 1044913185855143950) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3424553) (lf 129755660517446) (lf 3424553) (lf 3424553))) (node (node (lf 57727112224777) (lf 139648916504648) (lf 57727112224777) (lf 57727112224777)) (node (lf 130305886822541) (lf 17247387686) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192107241) (lf 891795194289373206) (lf 132507192107241) (lf 132507192107241)) (node (lf 3342675) (lf 9003056051943247773766) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1155085) (lf 756694357796782104) (lf 1155085) (lf 1155085)) (node (lf 65424633159703) (lf 9298113862040845713436) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215052822) (lf 9002704737087451774984) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 138004481663163) (lf 9076689881661633511450) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 100615985504407) (lf 1134996726899245086) (lf 100615985504407) (lf 100615985504407)) (node (lf 12684992669) (lf 9371927874227233570870) (lf 12684992669) (lf 12684992669)) (node (lf 8389369885) (lf 882782497342275596) (lf 8389369885) (lf 8389369885)) (node (lf 3211529) (lf 15570108454) (lf 3211529) (lf 3211529))) (node (node (lf 1302559) (lf 1116991674574110772) (lf 1302559) (lf 1302559)) (node (lf 179226167279687) (lf 9127862280) (lf 179226167279687) (lf 179226167279687)) (node (lf 16040960235) (lf 135249460641806) (lf 16040960235) (lf 16040960235)) (node (lf 3391797) (lf 130857722298476) (lf 3391797) (lf 3391797))) (node (node (lf 11068532865974057410572) (lf 963883580894396494) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 131405666967751) (lf 15570108449) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727329169461) (lf 1098960780235522070) (lf 68727329169461) (lf 68727329169461)) (lf 3514795))) (node (node (node (lf 918828892453707914) (lf 1116982327987077144) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8120639541) (lf 8043618178033072422952) (lf 8120639541) (lf 8120639541)) (node (lf 1777753) (lf 1071931485487153160) (lf 1777753) (lf 1777753)) (node (lf 139105067245789) (lf 108856349081636) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14563877015) (lf 981877088682983464) (lf 14563877015) (lf 14563877015)) (node (lf 12819325103) (lf 9372026955618059157562) (lf 12819325103) (lf 12819325103)) (node (lf 6376054863) (lf 8707745985290935238668) (lf 6376054863) (lf 6376054863)) (node (lf 3424537) (lf 1098987168514752550) (lf 3424537) (lf 3424537))) (node (node (lf 104464276177038) (lf 1116992774085738550) (lf 104464276177038) (lf 104464276177038)) (node (lf 57729259970569) (lf 17248141326) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104396091565) (lf 8707754993589701623822) (lf 139104396091565) (lf 139104396091565)) (node (lf 3178821) (lf 945864778902454322) (lf 3178821) (lf 3178821))) (node (node (lf 104465417232526) (lf 1144030864524427348) (lf 104465417232526) (lf 104465417232526)) (node (lf 16174948559) (lf 1062957271447273505) (lf 16174948559) (lf 16174948559)) (node (lf 69827109511223) (lf 8781713111068560949270) (lf 69827109511223) (lf 69827109511223)) (lf 3285391)))) (node (node (node (node (lf 1335435) (lf 3449251) (lf 1335435) (lf 1335435)) (node (lf 16174686377) (lf 1135043453861691427) (lf 16174686377) (lf 16174686377)) (node (lf 12544308438262711230532) (lf 76974940848136) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 113643749955257345633878072) (lf 10335174682) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 11879424137) (lf 963859940924637212) (lf 11879424137) (lf 11879424137)) (node (lf 11585104751533025091634) (lf 7600977387255553949740) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6241869851) (lf 8707745983091911983112) (lf 6241869851) (lf 6241869851)) (node (lf 1153061709118554302) (lf 127550328553508) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 10404369013426501148682) (lf 1144008874291871788) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1564857) (lf 9371900864724097204300) (lf 1564857) (lf 1564857)) (node (lf 2105553) (lf 8781325797102559870990) (lf 2105553) (lf 2105553)) (node (lf 3195173) (lf 16509747250) (lf 3195173) (lf 3195173))) (node (node (lf 26940786663461) (lf 112163272884296) (lf 26940786663461) (lf 26940786663461)) (node (lf 6241755205) (lf 2550431777) (lf 6241755205) (lf 6241755205)) (node (lf 132507191861423) (lf 8707556839604143472662) (lf 132507191861423) (lf 132507191861423)) (node (lf 3342667) (lf 8781713136357328388164) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11275534473) (lf 3539325) (lf 11275534473) (lf 11275534473)) (node (lf 16443220149) (lf 6715371531134182948888) (lf 16443220149) (lf 16443220149)) (node (lf 9003002018649834406084) (lf 675614714251886600) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69827377979451) (lf 1107970178647736346) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 14228553880) (lf 107212987498526) (lf 14228553880) (lf 14228553880)) (node (lf 4094074909) (lf 9150512897748741242926) (lf 4094074909) (lf 4094074909)) (node (lf 137453719216282) (lf 5682272791614206427148) (lf 137453719216282) (lf 137453719216282)) (node (lf 3252619) (lf 1108000964973576228) (lf 3252619) (lf 3252619))) (node (node (lf 10478164998020239958042) (lf 1135002774548742190) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 46734143692805) (lf 9298239996915272777818) (lf 46734143692805) (lf 46734143692805)) (node (lf 16644964585) (lf 891790796242862094) (lf 16644964585) (lf 16644964585)) (node (lf 3440941) (lf 137452242026566) (lf 3440941) (lf 3440941))) (node (node (lf 89464347826477860678565896) (lf 954875282128011340) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1062963875027648652) (lf 409633) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 132507192074417) (lf 10066739222) (lf 132507192074417) (lf 132507192074417)) (node (lf 3408215) (lf 9224480031222948347974) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9887797112474035109892) (lf 819744752580083736) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 135802505322647) (lf 6863008537417445982238) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804250415303) (lf 74770146426888) (lf 135804250415303) (lf 135804250415303)) (node (lf 9372081034554964132026) (lf 9002956948562189631514) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 100066162573463) (lf 783718705078321192) (lf 100066162573463) (lf 100066162573463)) (node (lf 1564735) (lf 981886979388538938) (lf 1564735) (lf 1564735)) (node (lf 14832853149) (lf 108861046964236) (lf 14832853149) (lf 14832853149)) (node (lf 3178765) (lf 16509747238) (lf 3178765) (lf 3178765))) (node (node (lf 86441664234464075638292494) (lf 100066497462326) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 14362927298) (lf 1157552656710696968) (lf 14362927298) (lf 14362927298)) (node (lf 1941613) (lf 945833992576712718) (lf 1941613) (lf 1941613)) (node (lf 3359035) (lf 134156391448686) (lf 3359035) (lf 3359035))) (node (node (lf 129754989985965) (lf 1080977171206242382) (lf 129754989985965) (lf 129754989985965)) (node (lf 130855844044998) (lf 16375513121) (lf 130855844044998) (lf 130855844044998)) (node (lf 1675407238955171892) (lf 7748515298953851863062) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3228003))) (node (node (node (lf 1216014783430647818) (lf 734173611149213724) (lf 1216014783430647818) (lf 1216014783430647818)) (node (lf 12416639145) (lf 1144006672785145896) (lf 12416639145) (lf 12416639145)) (node (lf 5973401625) (lf 107761266884616) (lf 5973401625) (lf 5973401625)) (node (lf 9445872513900345131228) (lf 134148203528228) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12416393353) (lf 1144006675268616232) (lf 12416393353) (lf 12416393353)) (node (lf 12819292319) (lf 1135019264605519944) (lf 12819292319) (lf 12819292319)) (node (lf 6375989279) (lf 8560181039900245147660) (lf 6375989279) (lf 6375989279)) (node (lf 3277083) (lf 1108000964973576230) (lf 3277083) (lf 3277083))) (node (node (lf 1335331) (lf 1144021519950659638) (lf 1335331) (lf 1335331)) (node (lf 7181295693) (lf 1071934785297694734) (lf 7181295693) (lf 7181295693)) (node (lf 1135039063399415980) (lf 9076743918260092289038) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3293509) (lf 1108000964973576242) (lf 3293509) (lf 3293509))) (node (node (lf 130854635823246) (lf 1117010366271782998) (lf 130854635823246) (lf 130854635823246)) (node (lf 1974481) (lf 1157552660871446598) (lf 1974481) (lf 1974481)) (node (lf 1684415537923153974) (lf 9224480004834669281302) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 3441009)))) (node (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (node (lf 1378133375302656034) (lf 1144052856904466556) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 134705007206611) (lf 5534662808028219293704) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905775456473) (lf 127553684439066) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 96766553849992) (lf 1116982328255512604) (lf 96766553849992) (lf 96766553849992)) (node (lf 138001528610971) (lf 9371873825534146887724) (lf 138001528610971) (lf 138001528610971)) (node (lf 8255135827) (lf 8560235080896750436360) (lf 8255135827) (lf 8255135827)) (node (lf 1056893) (lf 891820483057057828) (lf 1056893) (lf 1056893))) (node (node (lf 102814874558603) (lf 95668450951214) (lf 102814874558603) (lf 102814874558603)) (node (lf 1548465) (lf 9150666036628746534988) (lf 1548465) (lf 1548465)) (node (lf 1925283) (lf 84671925010446) (lf 1925283) (lf 1925283)) (node (lf 3326245) (lf 127556503011396) (lf 3326245) (lf 3326245))) (node (node (lf 26940786663433) (lf 117658683621448) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388872717) (lf 2105380) (lf 44535388872717) (lf 44535388872717)) (node (lf 1144046262788374702) (lf 82466727821334) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3359055) (lf 9076870048736472842308) (lf 3359055) (lf 3359055)))) (node (node (node (lf 106507) (lf 3441023) (lf 106507) (lf 106507)) (node (lf 31339772698647) (lf 9372026936926361485336) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232641470535) (lf 9002686722688942260232) (lf 52232641470535) (lf 52232641470535)) (node (lf 13946306041455445885018) (lf 8560172040397571784730) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 47830836387863) (lf 954852741804097566) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107741) (lf 9371864822732938641460) (lf 8389107741) (lf 8389107741)) (node (lf 6241869901) (lf 693631310979350540) (lf 6241869901) (lf 6241869901)) (node (lf 3326211) (lf 1108013059601661988) (lf 3326211) (lf 3326211))) (node (node (lf 12684861595) (lf 98966985834548) (lf 12684861595) (lf 12684861595)) (node (lf 1459212463857246212) (lf 9372063014101892137072) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 136355549880488) (lf 9529868302) (lf 136355549880488) (lf 136355549880488)) (node (lf 3506479) (lf 134154512400466) (lf 3506479) (lf 3506479))) (node (node (lf 127555698294953) (lf 1080976068271767587) (lf 127555698294953) (lf 127555698294953)) (node (lf 1695823) (lf 13154394180) (lf 1695823) (lf 1695823)) (node (lf 9445818464107210014928) (lf 127553416003606) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 3539287) (lf 9076861061328427384936) (lf 3539287) (lf 3539287)))) (node (node (node (lf 11610988683) (lf 918823944382414872) (lf 11610988683) (lf 11610988683)) (node (lf 135252682399894) (lf 9371783745845017919518) (lf 135252682399894) (lf 135252682399894)) (node (lf 118211661586583) (lf 1044909887320260616) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727732084845) (lf 9003074042152501477402) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 117659959279767) (lf 92369916067880) (lf 117659959279767) (lf 117659959279767)) (node (lf 8523341883) (lf 8855355991966666555450) (lf 8523341883) (lf 8523341883)) (node (lf 16980353229) (lf 130851279847436) (lf 16980353229) (lf 16980353229)) (node (lf 3244303) (lf 134148203626534) (lf 3244303) (lf 3244303))) (node (node (lf 87421577519247) (lf 927841589735833654) (lf 87421577519247) (lf 87421577519247)) (node (lf 57729259987013) (lf 9396297740) (lf 57729259987013) (lf 57729259987013)) (node (lf 68727060930637) (lf 1125977980355887118) (lf 68727060930637) (lf 68727060930637)) (node (lf 3350935) (lf 137455329034356) (lf 3350935) (lf 3350935))) (node (node (lf 1062952877965025420) (lf 1144027565989544014) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 130855776862350) (lf 17248993398) (lf 130855776862350) (lf 130855776862350)) (node (lf 139104664330421) (lf 7748524306153106620438) (lf 139104664330421) (lf 139104664330421)) (lf 3178857))) (node (node (node (lf 13892837519) (lf 783715955829489692) (lf 13892837519) (lf 13892837519)) (node (lf 12416622745) (lf 8043735271623384268840) (lf 12416622745) (lf 12416622745)) (node (lf 8120901705) (lf 129751499767816) (lf 8120901705) (lf 8120901705)) (node (lf 2089087) (lf 13153894436) (lf 2089087) (lf 2089087))) (node (node (lf 972878684850667656) (lf 837764099630121004) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 17114325151) (lf 1135024762163740744) (lf 17114325151) (lf 17114325151)) (node (lf 778321) (lf 8707908114877520871436) (lf 778321) (lf 778321)) (node (lf 3391773) (lf 1108013059601661990) (lf 3391773) (lf 3391773))) (node (node (lf 29140078370853) (lf 927843788759089210) (lf 29140078370853) (lf 29140078370853)) (node (lf 7181279243) (lf 17248206870) (lf 7181279243) (lf 7181279243)) (node (lf 1957999) (lf 9076842997451894620174) (lf 1957999) (lf 1957999)) (node (lf 3227975) (lf 1099009158747635762) (lf 3227975) (lf 3227975))) (node (node (lf 7583703087) (lf 1144031966183538774) (lf 7583703087) (lf 7583703087)) (node (lf 185823237144659) (lf 1107994367903711265) (lf 185823237144659) (lf 185823237144659)) (node (lf 140204444672183) (lf 945840589646364698) (lf 140204444672183) (lf 140204444672183)) (lf 3178869)))) (node (node (node (node (lf 4630814725) (lf 3309947) (lf 4630814725) (lf 4630814725)) (node (lf 64325255864371) (lf 9150287705672744402968) (lf 64325255864371) (lf 64325255864371)) (node (lf 16443416787) (lf 7231763262812585050120) (lf 16443416787) (lf 16443416787)) (node (lf 136905641238713) (lf 135250265948186) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 114361021595784) (lf 756694358199435294) (lf 114361021595784) (lf 114361021595784)) (node (lf 137451571470490) (lf 9298276000423524368428) (lf 137451571470490) (lf 137451571470490)) (node (lf 104576584825608357357961242) (lf 8781695088973470040072) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105597) (lf 1098986069003108388) (lf 2105597) (lf 2105597))) (node (node (lf 120407194820747) (lf 927848737299611694) (lf 120407194820747) (lf 120407194820747)) (node (lf 2105521) (lf 9372081008709192351820) (lf 2105521) (lf 2105521)) (node (lf 66528037642313) (lf 8781343811501069385742) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260711) (lf 135253084520516) (lf 3260711) (lf 3260711))) (node (node (lf 57727112241161) (lf 136347495497763) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724033677) (lf 137447611514916) (lf 114912724033677) (lf 114912724033677)) (node (lf 1974385) (lf 1071939182068531222) (lf 1974385) (lf 1974385)) (node (lf 3195219) (lf 9076743949046417866822) (lf 3195219) (lf 3195219)))) (node (node (node (lf 9597722763) (lf 734172511369134104) (lf 9597722763) (lf 9597722763)) (node (lf 30239992635415) (lf 7822338307344378200092) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426781003799) (lf 7231817306008113594376) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204713140443) (lf 9224254827052323602458) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1252047977422454807) (lf 981874339568369694) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16980091067) (lf 1144014369366540342) (lf 16980091067) (lf 16980091067)) (node (lf 8389369941) (lf 9395535884) (lf 8389369941) (lf 8389369941)) (node (lf 3482023) (lf 409638) (lf 3482023) (lf 3482023))) (node (node (lf 12684861581) (lf 954862087988478004) (lf 12684861581) (lf 12684861581)) (node (lf 1630279) (lf 141296371269640) (lf 1630279) (lf 1630279)) (node (lf 893035) (lf 127552879132686) (lf 893035) (lf 893035)) (node (lf 3277107) (lf 130857453863016) (lf 3277107) (lf 3277107))) (node (node (lf 1417261) (lf 1135019269370642508) (lf 1417261) (lf 1417261)) (node (lf 5302181903) (lf 17248600134) (lf 5302181903) (lf 5302181903)) (node (lf 2007157) (lf 135249997512726) (lf 2007157) (lf 2007157)) (lf 3408225))) (node (node (node (lf 11611119757) (lf 963859940656201752) (lf 11611119757) (lf 11611119757)) (node (lf 3825655833) (lf 8855364983772758523934) (lf 3825655833) (lf 3825655833)) (node (lf 972895731106496662) (lf 74770146443272) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 114852675792889672658288700) (lf 9224470999834437779482) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 84628054252200188107210760) (lf 954855490918711336) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228243487) (lf 8855364999165921312826) (lf 4228243487) (lf 4228243487)) (node (lf 6376087639) (lf 882782497342373900) (lf 6376087639) (lf 6376087639)) (node (lf 3293463) (lf 1107993268392067110) (lf 3293463) (lf 3293463))) (node (node (lf 855771350710796430) (lf 963870386754863158) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 57729259986953) (lf 1157554856002420748) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429788193594314408012) (lf 8781532962685419290638) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3473729) (lf 1044942872669356082) (lf 3473729) (lf 3473729))) (node (node (lf 11142328850567662002190) (lf 1117009266760155220) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 7583965263) (lf 141301337702450) (lf 7583965263) (lf 7583965263)) (node (lf 138554908508340) (lf 9224263832052555104278) (lf 138554908508340) (lf 138554908508340)) (lf 3244397))) (node (node (node (lf 113811198828687) (lf 89620667236380) (lf 113811198828687) (lf 113811198828687)) (node (lf 16711622809) (lf 783720897994670124) (lf 16711622809) (lf 16711622809)) (node (lf 16711885015) (lf 137448081276936) (lf 16711885015) (lf 16711885015)) (node (lf 115457138711704186097745982) (lf 15838576676) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 50031738724379) (lf 927836092177694764) (lf 50031738724379) (lf 50031738724379)) (node (lf 516129) (lf 1144034160575987784) (lf 516129) (lf 516129)) (node (lf 761889) (lf 9224434963340837355532) (lf 761889) (lf 761889)) (node (lf 3522845) (lf 1126035154961088550) (lf 3522845) (lf 3522845))) (node (node (lf 10773096719422698307588) (lf 981886984287633466) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 7181393931) (lf 1157560354231730198) (lf 7181393931) (lf 7181393931)) (node (lf 69826572574767) (lf 9003083042754686468110) (lf 69826572574767) (lf 69826572574767)) (node (lf 3424585) (lf 8781541999571487998020) (lf 3424585) (lf 3424585))) (node (node (lf 11879702701) (lf 1135026963804553306) (lf 11879702701) (lf 11879702701)) (node (lf 117661972979906) (lf 1157554862176436328) (lf 117661972979906) (lf 117661972979906)) (node (lf 139654621749430) (lf 1125984577425539098) (lf 139654621749430) (lf 139654621749430)) (lf 3342709))))) (node (node (node (node (node (lf 286725) (lf 3375481) (lf 286725) (lf 286725)) (node (lf 1450157) (lf 1135039060579942512) (lf 1450157) (lf 1450157)) (node (lf 51132995625029) (lf 1157560360539963508) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528440393833) (lf 1071941381091803162) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11879440521) (lf 927848736091652124) (lf 11879440521) (lf 11879440521)) (node (lf 34638576115739) (lf 9371765739143089799212) (lf 34638576115739) (lf 34638576115739)) (node (lf 1117012018962530456) (lf 1107960283043086344) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 140204310388927) (lf 107756703334436) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10404368998033204142090) (lf 1080958479508570156) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 401441) (lf 8855365009061525962828) (lf 401441) (lf 401441)) (node (lf 2105565) (lf 7305586271203111387150) (lf 2105565) (lf 2105565)) (node (lf 3490079) (lf 15838576690) (lf 3490079) (lf 3490079))) (node (node (lf 1324087979945549858) (lf 1135014320964337722) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1486246157188972554) (lf 1125984577425514522) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 13503584176538449985582) (lf 693636809342795798) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3244363) (lf 8781695121958818873412) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1188989886728839172) (lf 3441021) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 11363716799950966136882) (lf 8043492068447412797464) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14832804037) (lf 675614713312362504) (lf 14832804037) (lf 14832804037)) (node (lf 9445854496202495295672) (lf 1044919782925025306) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12080873624) (lf 837759151492251678) (lf 12080873624) (lf 12080873624)) (node (lf 4094124061) (lf 1144009971320029230) (lf 4094124061) (lf 4094124061)) (node (lf 137453719216338) (lf 9003083039456151584776) (lf 137453719216338) (lf 137453719216338)) (node (lf 3195139) (lf 1126008766681628708) (lf 3195139) (lf 3195139))) (node (node (lf 981886983818403978) (lf 981880387217866798) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1613893) (lf 9372026969911710318676) (lf 1613893) (lf 1613893)) (node (lf 1621357445551554600) (lf 1071934784022020110) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3506473) (lf 130855172161606) (lf 3506473) (lf 3506473))) (node (node (lf 57727649128457) (lf 139651063988296) (lf 57727649128457) (lf 57727649128457)) (node (lf 130306960629901) (lf 127550328455201) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507192107217) (lf 945838390623125526) (lf 132507192107217) (lf 132507192107217)) (node (lf 3391829) (lf 8781713137456840015942) (lf 3391829) (lf 3391829)))) (node (node (node (lf 24740957888523) (lf 774708756306296856) (lf 24740957888523) (lf 24740957888523)) (node (lf 93696104730989123407855638) (lf 9372026939125384740892) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748167) (lf 9224065665972369047560) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144052860663447770) (lf 9224263834251578359834) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 118208171548823) (lf 1135014319085289502) (lf 118208171548823) (lf 118208171548823)) (node (lf 16980091053) (lf 9372026953419035902006) (lf 16980091053) (lf 16980091053)) (node (lf 14832853205) (lf 1062926485121449996) (lf 14832853205) (lf 14832853205)) (node (lf 3260681) (lf 15838576678) (lf 3260681) (lf 3260681))) (node (node (lf 17044242358287) (lf 1135006073083625524) (lf 17044242358287) (lf 17044242358287)) (node (lf 179226167328839) (lf 1157532865501102088) (lf 179226167328839) (lf 179226167328839)) (node (lf 16846266603) (lf 137448483930126) (lf 16846266603) (lf 16846266603)) (node (lf 3424565) (lf 134156257230956) (lf 3424565) (lf 3424565))) (node (node (lf 130304007577741) (lf 963883583041880142) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858267791) (lf 17248878696) (lf 114912858267791) (lf 114912858267791)) (node (lf 1675407239156768852) (lf 1107967979624480790) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3539297))) (node (node (node (lf 1171471) (lf 1134996726496591896) (lf 1171471) (lf 1171471)) (node (lf 8120639529) (lf 9297996775047603634216) (lf 8120639529) (lf 8120639529)) (node (lf 5973401685) (lf 1098953083654029320) (lf 5973401685) (lf 5973401685)) (node (lf 139105067245757) (lf 115454224154660) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 101715094462601) (lf 1080956280485314600) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819325087) (lf 9298276008120105762874) (lf 12819325087) (lf 12819325087)) (node (lf 8523604055) (lf 9002893890470824935436) (lf 8523604055) (lf 8523604055)) (node (lf 3490073) (lf 1107994367903711270) (lf 3490073) (lf 3490073))) (node (node (lf 270367) (lf 1135007172595253302) (lf 270367) (lf 270367)) (node (lf 99135164195684672269221896) (lf 1157532865903755278) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132507057627309) (lf 8781541969884674048014) (lf 132507057627309) (lf 132507057627309)) (node (lf 3195205) (lf 1044943972181000242) (lf 3195205) (lf 3195205))) (node (node (lf 130854635831471) (lf 981902377450422358) (lf 130854635831471) (lf 130854635831471)) (node (lf 1712335) (lf 1157554859760517188) (lf 1712335) (lf 1712335)) (node (lf 66528440148023) (lf 9003083047152732979222) (lf 66528440148023) (lf 66528440148023)) (lf 3342703)))) (node (node (node (node (lf 1597579) (lf 3473785) (lf 1597579) (lf 1597579)) (node (lf 1974449) (lf 1135043456478969976) (lf 1974449) (lf 1974449)) (node (lf 119311307530437) (lf 7231754255613330292744) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905775554793) (lf 107762474844186) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14026907785) (lf 963877533110681628) (lf 14026907785) (lf 14026907785)) (node (lf 94905178124558541550665754) (lf 8043699245025388494892) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6376087635) (lf 8560181037701221892104) (lf 6376087635) (lf 6376087635)) (node (lf 1153061708850118846) (lf 129749620244516) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 87421711769739) (lf 810743601377476654) (lf 87421711769739) (lf 87421711769739)) (node (lf 1564849) (lf 8855419052257054507084) (lf 1564849) (lf 1564849)) (node (lf 140752254075088) (lf 9002686725987477143566) (lf 140752254075088) (lf 140752254075088)) (node (lf 3227941) (lf 16778215474) (lf 3227941) (lf 3227941))) (node (node (lf 31338833174565) (lf 113260637044808) (lf 31338833174565) (lf 31338833174565)) (node (lf 7315497029) (lf 17247289380) (lf 7315497029) (lf 7315497029)) (node (lf 140203773485263) (lf 9076491721079005593622) (lf 140203773485263) (lf 140203773485263)) (node (lf 3391821) (lf 9003074065242245660740) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1138699) (lf 3359103) (lf 1138699) (lf 1138699)) (node (lf 134153036562613) (lf 7896026202248525037592) (lf 134153036562613) (lf 134153036562613)) (node (lf 1761367) (lf 7305586267904576503816) (lf 1761367) (lf 1761367)) (node (lf 68727731871803) (lf 1125984577425653786) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 14228553884) (lf 918823944785068062) (lf 14228553884) (lf 14228553884)) (node (lf 8389107765) (lf 9298140893534214635566) (lf 8389107765) (lf 8389107765)) (node (lf 137453652033690) (lf 82472767504396) (lf 137453652033690) (lf 137453652033690)) (node (lf 3260675) (lf 1126015363751493668) (lf 3260675) (lf 3260675))) (node (node (lf 85837127663781805736280076) (lf 1144009973803499566) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 46734412128261) (lf 9372026973210245202010) (lf 46734412128261) (lf 46734412128261)) (node (lf 136355549880488) (lf 945833992576614414) (lf 136355549880488) (lf 136355549880488)) (node (lf 3457325) (lf 127557442535506) (lf 3457325) (lf 3457325))) (node (node (lf 128104984289417) (lf 963882481382768716) (lf 128104984289417) (lf 128104984289417)) (node (lf 1062970472298815628) (lf 1056818) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 132507191877809) (lf 107762206408726) (lf 132507191877809) (lf 132507191877809)) (node (lf 3424599) (lf 9003083080138081812562) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9887797121270128132100) (lf 837759151089598488) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 104465954168982) (lf 819741998432305182) (lf 104465954168982) (lf 104465954168982)) (node (lf 119311441649815) (lf 882780298319003656) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135045110511911098) (lf 9224317877447106904090) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 117658348617879) (lf 810740302842593320) (lf 117658348617879) (lf 117658348617879)) (node (lf 4228341815) (lf 1116994970222919738) (lf 4228341815) (lf 4228341815)) (node (lf 14832804045) (lf 115458116829196) (lf 14832804045) (lf 14832804045)) (node (lf 3244301) (lf 16778215462) (lf 3244301) (lf 3244301))) (node (node (lf 86441664369572614550798358) (lf 107214598111286) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 117661570228418) (lf 1157554855733985288) (lf 117661570228418) (lf 117661570228418)) (node (lf 68726792478797) (lf 1044913185855258638) (lf 68726792478797) (lf 68726792478797)) (node (lf 3391803) (lf 135255903092846) (lf 3391803) (lf 3391803))) (node (node (lf 129754184654988) (lf 1117005968225271886) (lf 129754184654988) (lf 129754184654988)) (node (lf 114363102445710) (lf 17248977012) (lf 114363102445710) (lf 114363102445710)) (node (lf 139104933028053) (lf 8560172038198548529174) (lf 139104933028053) (lf 139104933028053)) (lf 3260771))) (node (node (node (lf 9961593105864873598986) (lf 878288799225069596) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12416639129) (lf 7822338313941447966760) (lf 12416639129) (lf 12416639129)) (node (lf 5973385289) (lf 108860778528776) (lf 5973385289) (lf 5973385289)) (node (lf 9445872513900345000124) (lf 135247849373732) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14563877001) (lf 783720904101576748) (lf 14563877001) (lf 14563877001)) (node (lf 17114325175) (lf 1080977167783411784) (lf 17114325175) (lf 17114325175)) (node (lf 8523603999) (lf 8707754992490189996044) (lf 8523603999) (lf 8523603999)) (node (lf 3293467) (lf 1126015363751493670) (lf 3293467) (lf 3293467))) (node (node (lf 303139) (lf 102259413696547) (lf 303139) (lf 303139)) (node (lf 5302231051) (lf 1107963582316724238) (lf 5302231051) (lf 5302231051)) (node (lf 1080994218401956012) (lf 8707908115977032499214) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3342661) (lf 1062977062656868402) (lf 3342661) (lf 3342661))) (node (node (lf 1450033) (lf 1135024764781297750) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 1062958372368515142) (lf 1728595) (lf 1728595)) (node (lf 1684412239320891446) (lf 10335059994) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 3457393)))) (node (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (node (lf 1378133375436873762) (lf 5829873772398985314328) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 14832804051) (lf 639585916427550728) (lf 14832804051) (lf 14832804051)) (node (lf 136905775456441) (lf 129752707727386) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 114358739894408) (lf 1134996726765027356) (lf 114358739894408) (lf 114358739894408)) (node (lf 104466222637210) (lf 8855419034664868462636) (lf 104466222637210) (lf 104466222637210)) (node (lf 6107586587) (lf 9002956938666584981512) (lf 6107586587) (lf 6107586587)) (node (lf 1056889) (lf 1044942872669356068) (lf 1056889) (lf 1056889))) (node (node (lf 120407060603019) (lf 107214061240366) (lf 120407060603019) (lf 120407060603019)) (node (lf 2105533) (lf 9372026965513663807564) (lf 2105533) (lf 2105533)) (node (lf 1597603) (lf 7305604285601620901902) (lf 1597603) (lf 1597603)) (node (lf 3162407) (lf 129755526299716) (lf 3162407) (lf 3162407))) (node (node (lf 57727649128487) (lf 117660831105096) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928551661581) (lf 115454224138273) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080995317913600174) (lf 891795194289356822) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3457359) (lf 9076897070334237114436) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1812062219) (lf 3473791) (lf 1812062219) (lf 1812062219)) (node (lf 65424767508519) (lf 9372062965723380514840) (lf 65424767508519) (lf 65424767508519)) (node (lf 52232641470487) (lf 9076473698983914684424) (lf 52232641470487) (lf 52232641470487)) (node (lf 13946306041455445753914) (lf 8707745992987516633114) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 47832447000599) (lf 954870333990141982) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107381) (lf 9372026952319524274228) (lf 12685107381) (lf 12685107381)) (node (lf 8389369947) (lf 84671790792716) (lf 8389369947) (lf 8389369947)) (node (lf 3350935) (lf 1108015258624950308) (lf 3350935) (lf 3350935))) (node (node (lf 14832345243) (lf 918833290969448500) (lf 14832345243) (lf 14832345243)) (node (lf 13691822274) (lf 9372081028500401651824) (lf 13691822274) (lf 13691822274)) (node (lf 1925227) (lf 107761669537806) (lf 1925227) (lf 1925227)) (node (lf 3162419) (lf 135254024044626) (lf 3162419) (lf 3162419))) (node (node (lf 127555161366664) (lf 1080976071694614604) (lf 127555161366664) (lf 127555161366664)) (node (lf 5436465223) (lf 17248583748) (lf 5436465223) (lf 5436465223)) (node (lf 9445818464107209818288) (lf 129752439291926) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 3359067) (lf 9076870068527682142312) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13758472331) (lf 927831143637172248) (lf 13758472331) (lf 13758472331)) (node (lf 1515577) (lf 963857187447832606) (lf 1515577) (lf 1515577)) (node (lf 135804116164759) (lf 1071931485487136776) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727732019293) (lf 9224434971037418749978) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1253401) (lf 107213658587176) (lf 1253401) (lf 1253401)) (node (lf 4228309039) (lf 9150503897146556252218) (lf 4228309039) (lf 4228309039)) (node (lf 14832738461) (lf 134149814779916) (lf 14832738461) (lf 14832738461)) (node (lf 3293455) (lf 891820483057057830) (lf 3293455) (lf 3293455))) (node (node (lf 105014032031895) (lf 927848737836482614) (lf 105014032031895) (lf 105014032031895)) (node (lf 40136939708425) (lf 17248124940) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930605) (lf 7305793436785970806798) (lf 68727060930605) (lf 68727060930605)) (node (lf 3375425) (lf 137455463252086) (lf 3375425) (lf 3375425))) (node (node (lf 1433647) (lf 963886879429279828) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 16778215457) (lf 1712209) (lf 1712209)) (node (lf 138555110105300) (lf 8560181045397803286550) (lf 138555110105300) (lf 138555110105300)) (lf 3211625))) (node (node (node (lf 13892968591) (lf 810737553593761820) (lf 13892968591) (lf 13892968591)) (node (lf 16711622837) (lf 9298140890235679752232) (lf 16711622837) (lf 16711622837)) (node (lf 5973286937) (lf 130851011411976) (lf 5973286937) (lf 5973286937)) (node (lf 69827243729007) (lf 13288128548) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1269787) (lf 94568939323436) (lf 1269787) (lf 1269787)) (node (lf 9371806279240076607646) (lf 1144031961552699464) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1056863) (lf 8781695091172493295628) (lf 1056863) (lf 1056863)) (node (lf 3440925) (lf 1108016358136594470) (lf 3440925) (lf 3440925))) (node (node (lf 24741763391493) (lf 954865386523361338) (lf 24741763391493) (lf 24741763391493)) (node (lf 7181393999) (lf 141297310908438) (lf 7181393999) (lf 7181393999)) (node (lf 69826572574827) (lf 8781713106670514438158) (lf 69826572574827) (lf 69826572574827)) (node (lf 3260743) (lf 1108019656671526962) (lf 3260743) (lf 3260743))) (node (node (lf 3288703017) (lf 1080983764853276707) (lf 3288703017) (lf 3288703017)) (node (lf 185823505580115) (lf 1157552661676752978) (lf 185823505580115) (lf 185823505580115)) (node (lf 136905775308983) (lf 1062934181702828058) (lf 136905775308983) (lf 136905775308983)) (lf 3195253)))) (node (node (node (node (lf 1122313) (lf 3342715) (lf 1122313) (lf 1122313)) (node (lf 33538661834789) (lf 9297861658262689251352) (lf 33538661834789) (lf 33538661834789)) (node (lf 134704738771141) (lf 7305550239107557474312) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905641107641) (lf 137449289236506) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12147990681) (lf 774708756708950046) (lf 12147990681) (lf 12147990681)) (node (lf 137451705688218) (lf 9372080991117006307372) (lf 137451705688218) (lf 137451705688218)) (node (lf 138003542139091) (lf 9003056017858387312648) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105593) (lf 1107993268392067108) (lf 2105593) (lf 2105593))) (node (node (lf 120409073901723) (lf 954858789453594670) (lf 120409073901723) (lf 120409073901723)) (node (lf 1153025970829459632) (lf 8855419053356566134862) (lf 1153025970829459632) (lf 1153025970829459632)) (node (lf 66528037642281) (lf 78067876003854) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309863) (lf 137452107808836) (lf 3309863) (lf 3309863))) (node (node (lf 26940786647049) (lf 136350381572168) (lf 26940786647049) (lf 26940786647049)) (node (lf 130306155323533) (lf 311329) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856946281) (lf 1098960780235407382) (lf 62129856946281) (lf 62129856946281)) (node (lf 3227987) (lf 9224317901636362715206) (lf 3227987) (lf 3227987)))) (node (node (node (lf 10403029131) (lf 878287699444989976) (lf 10403029131) (lf 10403029131)) (node (lf 65424633258023) (lf 8855355975473992138780) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426780905495) (lf 7305604282303086018568) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204713140411) (lf 7748524308352129875994) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 10256777044239291973655) (lf 981891931754414110) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 12685058221) (lf 9371864823832450269238) (lf 12685058221) (lf 12685058221)) (node (lf 6241820701) (lf 882782497342259212) (lf 6241820701) (lf 6241820701)) (node (lf 3514795) (lf 13153894438) (lf 3514795) (lf 3514795))) (node (node (lf 14832345229) (lf 963869287243235380) (lf 14832345229) (lf 14832345229)) (node (lf 47834058006599) (lf 74769341095944) (lf 47834058006599) (lf 47834058006599)) (node (lf 8255299691) (lf 129751902421006) (lf 8255299691) (lf 8255299691)) (node (lf 3309875) (lf 134155988795496) (lf 3309875) (lf 3309875))) (node (node (lf 26941055082509) (lf 1144026466477916236) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731087) (lf 14093533217) (lf 7449731087) (lf 7449731087)) (node (lf 68727597867093) (lf 137449020801046) (lf 68727597867093) (lf 68727597867093)) (lf 3440993))) (node (node (node (lf 13758603405) (lf 963877532842246168) (lf 13758603405) (lf 13758603405)) (node (lf 8120639543) (lf 9298086841542593069086) (lf 8120639543) (lf 8120639543)) (node (lf 1108004270019068054) (lf 882780298319020040) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 114852675792889672121417788) (lf 311332) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10330573028833030774792) (lf 954870334661230632) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8523341871) (lf 8855419042361449857082) (lf 8523341871) (lf 8523341871)) (node (lf 6376087631) (lf 891789696731332620) (lf 6376087631) (lf 6376087631)) (node (lf 3326231) (lf 945864778902454310) (lf 3326231) (lf 3326231))) (node (node (lf 87421510402190) (lf 963877534855512118) (lf 87421510402190) (lf 87421510402190)) (node (lf 57729796874309) (lf 78073982910478) (lf 57729796874309) (lf 57729796874309)) (node (lf 13429734148749316948012) (lf 9224254820455253835790) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3506497) (lf 1062957271447273522) (lf 3506497) (lf 3506497))) (node (node (lf 91277957943850287122137102) (lf 1117009268907638868) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436448841) (lf 141303753916466) (lf 5436448841) (lf 5436448841)) (node (lf 1135043461982617780) (lf 9076743922658138800150) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 3342701))) (node (node (node (lf 927837191354310794) (lf 107212853280796) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 9150418326558640242840) (lf 7600842279266732589100) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564384921) (lf 882780298319118344) (lf 14564384921) (lf 14564384921)) (node (lf 115457138711701987074490430) (lf 15972810788) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 32437673615371) (lf 954857689941966892) (lf 32437673615371) (lf 32437673615371)) (node (lf 499769) (lf 1144046255204073544) (lf 499769) (lf 499769)) (node (lf 663585) (lf 5682272792713718054926) (lf 663585) (lf 663585)) (node (lf 3359007) (lf 13153894450) (lf 3359007) (lf 3359007))) (node (node (lf 10773132748219717271556) (lf 981891933633462330) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1486246157188972620) (lf 10335035418) (lf 1486246157188972620) (lf 1486246157188972620)) (node (lf 62129856700463) (lf 9076870019049658892302) (lf 62129856700463) (lf 62129856700463)) (node (lf 3457353) (lf 9076689904751377694788) (lf 3457353) (lf 3457353))) (node (node (lf 11879702697) (lf 1144034163059310682) (lf 11879702697) (lf 11879702697)) (node (lf 119860996235458) (lf 1157562558757945448) (lf 119860996235458) (lf 119860996235458)) (node (lf 136356019486902) (lf 10335076378) (lf 136356019486902) (lf 136356019486902)) (lf 3211639))))) (node (node (node (node (node (lf 286731) (lf 3408249) (lf 286731) (lf 286731)) (node (lf 16174686381) (lf 1144046257687216240) (lf 16174686381) (lf 16174686381)) (node (lf 64327135158341) (lf 630578717038575624) (lf 64327135158341) (lf 64327135158341)) (node (lf 113643749955258445950812216) (lf 1107970178647638042) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14026924169) (lf 954852741669879836) (lf 14026924169) (lf 14026924169)) (node (lf 67624193450035) (lf 7527109346167288709164) (lf 67624193450035) (lf 67624193450035)) (node (lf 1794139) (lf 7748515291257270468616) (lf 1794139) (lf 1794139)) (node (lf 1153061709118619886) (lf 108856349179940) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 10404369013426501156891) (lf 1116987276527599660) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 96718788214909369626001440) (lf 9298086866831360507980) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1777873) (lf 8559964868217642598414) (lf 1777873) (lf 1777873)) (node (lf 3522847) (lf 15972810802) (lf 3522847) (lf 3522847))) (node (node (lf 1324087980348203042) (lf 1144016570873266234) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1679437) (lf 1125984577896005658) (lf 1679437) (lf 1679437)) (node (lf 140203907735759) (lf 7231817313704694988822) (lf 140203907735759) (lf 140203907735759)) (node (lf 3260747) (lf 9003056050843736145988) (lf 3260747) (lf 3260747)))) (node (node (node (lf 9740205152083657170948) (lf 3473789) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11363716799950966136868) (lf 9297870665461944008728) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16443482325) (lf 675614713446580232) (lf 16443482325) (lf 16443482325)) (node (lf 2056315) (lf 1062934181702942746) (lf 2056315) (lf 2056315))) (node (node (lf 14228357272) (lf 878304192522305566) (lf 14228357272) (lf 14228357272)) (node (lf 8389107771) (lf 8855355985369596788782) (lf 8389107771) (lf 8389107771)) (node (lf 120960977617050) (lf 9076870015751124008968) (lf 120960977617050) (lf 120960977617050)) (node (lf 3219847) (lf 1062964968028782628) (lf 3219847) (lf 3219847))) (node (node (lf 981886983952621706) (lf 1080959579020197934) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 46734412161093) (lf 8855419057754612645974) (lf 46734412161093) (lf 46734412161093)) (node (lf 1621361843598065704) (lf 9529769998) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3522857) (lf 134153707094086) (lf 3522857) (lf 3522857))) (node (node (lf 89464347826477860678582308) (lf 927853684363739212) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1062970472298815684) (lf 141302814277670) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 132507192107185) (lf 1044917583901671446) (lf 132507192107185) (lf 132507192107185)) (node (lf 3424597) (lf 9076870049835984470086) (lf 3424597) (lf 3424597)))) (node (node (node (lf 24740957888517) (lf 783715955561054232) (lf 24740957888517) (lf 24740957888517)) (node (lf 93696104730989123407757334) (lf 7527046288075924013086) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415315) (lf 74769341120520) (lf 135804250415315) (lf 135804250415315)) (node (lf 1144052860663447738) (lf 8707809043382299934746) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 118209782161559) (lf 1144003926154002462) (lf 118209782161559) (lf 118209782161559)) (node (lf 16980091037) (lf 9372062982216054931510) (lf 16980091037) (lf 16980091037)) (node (lf 14832853197) (lf 9395650572) (lf 14832853197) (lf 14832853197)) (node (lf 3293449) (lf 15972810790) (lf 3293449) (lf 3293449))) (node (node (lf 52231030431767) (lf 1144013272338382900) (lf 52231030431767) (lf 52231030431767)) (node (lf 117661570228418) (lf 1157533965012746248) (lf 117661570228418) (lf 117661570228418)) (node (lf 16846282987) (lf 882783596854001678) (lf 16846282987) (lf 16846282987)) (node (lf 3359031) (lf 135255768875116) (lf 3359031) (lf 3359031))) (node (node (lf 130304812884109) (lf 981897979403911246) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405666967695) (lf 17248911468) (lf 131405666967695) (lf 131405666967695)) (node (lf 1675407239156768820) (lf 1125982378402398230) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3162467))) (node (node (node (lf 43433863667727) (lf 1135014318682636312) (lf 43433863667727) (lf 43433863667727)) (node (lf 8120639513) (lf 9371783751342576058408) (lf 8120639513) (lf 8120639513)) (node (lf 5973401673) (lf 1107960283042988040) (lf 5973401673) (lf 5973401673)) (node (lf 139105067180221) (lf 127550328455204) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 119307280507017) (lf 1116985077504344104) (lf 119307280507017) (lf 119307280507017)) (node (lf 17114325179) (lf 9372062984415078187066) (lf 17114325179) (lf 17114325179)) (node (lf 6376054815) (lf 9076680866765797359628) (lf 6376054815) (lf 6376054815)) (node (lf 3522841) (lf 1126008766681628710) (lf 3522841) (lf 3522841))) (node (node (lf 270365) (lf 1135014320695902262) (lf 270365) (lf 270365)) (node (lf 99135754527527676485877768) (lf 891790800202547214) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 139104127393965) (lf 9002902898769591320590) (lf 139104127393965) (lf 139104127393965)) (node (lf 3227973) (lf 1071965570347876402) (lf 3227973) (lf 3227973))) (node (node (lf 130853696299150) (lf 981902379597906006) (lf 130853696299150) (lf 130853696299150)) (node (lf 16174948557) (lf 1157560357318737988) (lf 16174948557) (lf 16174948557)) (node (lf 69826975031351) (lf 9076870023447705403414) (lf 69826975031351) (lf 69826975031351)) (lf 3375473)))) (node (node (node (node (lf 13020446858) (lf 3506553) (lf 13020446858) (lf 13020446858)) (node (lf 32439284441139) (lf 1144050655733727352) (lf 32439284441139) (lf 32439284441139)) (node (lf 14564368595) (lf 8559919828922833928200) (lf 14564368595) (lf 14564368595)) (node (lf 136905775554777) (lf 108861986488346) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14027202701) (lf 981874339434151964) (lf 14027202701) (lf 14027202701)) (node (lf 11585104751533025091610) (lf 9371864818334892130348) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 67626341195859) (lf 8707754990291166740488) (lf 67626341195859) (lf 67626341195859)) (node (lf 2105473) (lf 135247849472036) (lf 2105473) (lf 2105473))) (node (node (lf 102815008792731) (lf 819750800632234030) (lf 102815008792731) (lf 102815008792731)) (node (lf 2105535) (lf 9298140910026889052236) (lf 2105535) (lf 2105535)) (node (lf 23757406242) (lf 9076473702282449567758) (lf 23757406242) (lf 23757406242)) (node (lf 3260709) (lf 108864805060676) (lf 3260709) (lf 3260709))) (node (node (lf 22542605918217) (lf 113262784528456) (lf 22542605918217) (lf 22542605918217)) (node (lf 5167947789) (lf 294945) (lf 5167947789) (lf 5167947789)) (node (lf 140203773255855) (lf 82465922514966) (lf 140203773255855) (lf 140203773255855)) (node (lf 3440973) (lf 9076861041537218084932) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1006739467) (lf 3383707) (lf 1006739467) (lf 1006739467)) (node (lf 1499191) (lf 9371765728147973521432) (lf 1499191) (lf 1499191)) (node (lf 48934106587207) (lf 7748308125674411048968) (lf 48934106587207) (lf 48934106587207)) (node (lf 69827243499579) (lf 7305793443383040573466) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1237015) (lf 918841536971112478) (lf 1237015) (lf 1237015)) (node (lf 4094009373) (lf 9298239972726016966702) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 8707538819708075819020) (lf 1810525) (lf 1810525)) (node (lf 3293443) (lf 1062977062656868388) (lf 3293443) (lf 3293443))) (node (node (lf 10478164998020239958028) (lf 819754099167117364) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1459208065542299652) (lf 9298276025712291807322) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 16108036264) (lf 1044913185855160334) (lf 16108036264) (lf 16108036264)) (node (lf 3359023) (lf 129756465823826) (lf 3359023) (lf 3359023))) (node (node (lf 128105521160329) (lf 963882483530252364) (lf 128105521160329) (lf 128105521160329)) (node (lf 1062970472097415308) (lf 2105394) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507057856721) (lf 108861718052886) (lf 132507057856721) (lf 132507057856721)) (node (lf 3473751) (lf 9076870056433054236754) (lf 3473751) (lf 3473751)))) (node (node (node (lf 81000834017453136196747268) (lf 878304192119652376) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 135252682408119) (lf 9371765731446508404766) (lf 135252682408119) (lf 135252682408119)) (node (lf 135804250415255) (lf 891787497707962376) (lf 135804250415255) (lf 135804250415255)) (node (lf 1144052309766652090) (lf 9003056027753991962650) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 117659959230615) (lf 819747502097350696) (lf 117659959230615) (lf 117659959230615)) (node (lf 4228341807) (lf 1135009369000837178) (lf 4228341807) (lf 4228341807)) (node (lf 16980353237) (lf 127552744914956) (lf 16980353237) (lf 16980353237)) (node (lf 3293453) (lf 108856349179942) (lf 3293453) (lf 3293453))) (node (node (lf 86441664369572614550798350) (lf 918834390481076278) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 44535120453701) (lf 1157509776025010188) (lf 44535120453701) (lf 44535120453701)) (node (lf 68726792478765) (lf 1071934784022134798) (lf 68726792478765) (lf 68726792478765)) (node (lf 3473723) (lf 137454926381166) (lf 3473723) (lf 3473723))) (node (node (lf 1062952877965025420) (lf 1135020366734786638) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 130855844044942) (lf 16509747233) (lf 130855844044942) (lf 130855844044942)) (node (lf 139104933028021) (lf 8781532967083465801750) (lf 139104933028021) (lf 139104933028021)) (lf 3309923))) (node (node (node (lf 10671480971) (lf 756694358065217564) (lf 10671480971) (lf 10671480971)) (node (lf 16711622839) (lf 8043699242826365239336) (lf 16711622839) (lf 16711622839)) (node (lf 8120901717) (lf 115457848393736) (lf 8120901717) (lf 8120901717)) (node (lf 9445872513899808129212) (lf 137447141064740) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14564139161) (lf 810742501865848876) (lf 14564139161) (lf 14564139161)) (node (lf 12819226783) (lf 1144027563506122824) (lf 12819226783) (lf 12819226783)) (node (lf 778333) (lf 9002902897670079692812) (lf 778333) (lf 778333)) (node (lf 3326235) (lf 1062977062656868390) (lf 3326235) (lf 3326235))) (node (node (lf 319523) (lf 102265520717882) (lf 319523) (lf 319523)) (node (lf 7181393997) (lf 141297310810134) (lf 7181393997) (lf 7181393997)) (node (lf 1135037413930401964) (lf 8781695092272004923406) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3162439) (lf 1099005860212703282) (lf 3162439) (lf 3162439))) (node (node (lf 3288719405) (lf 1135024766928781398) (lf 3288719405) (lf 3288719405)) (node (lf 50033618231379) (lf 1071965570347876385) (lf 50033618231379) (lf 50033618231379)) (node (lf 1684415537855774774) (lf 882790193923653658) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 3482023)))) (node (node (node (node (lf 2483134469) (lf 3244411) (lf 2483134469) (lf 2483134469)) (node (lf 1482805) (lf 6862891440528599253016) (lf 1482805) (lf 1482805)) (node (lf 134704470319301) (lf 78074452492296) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775325369) (lf 130852219371546) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 114361021612172) (lf 1135014318951071772) (lf 114361021612172) (lf 114361021612172)) (node (lf 137451705696443) (lf 9298140892434703007788) (lf 137451705696443) (lf 137451705696443)) (node (lf 67626072694811) (lf 9224317867551502254088) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056881) (lf 1062957271447273508) (lf 1056881) (lf 1056881))) (node (node (lf 120409073885339) (lf 918829992434565166) (lf 120409073885339) (lf 120409073885339)) (node (lf 1515697) (lf 9298276018015710412876) (lf 1515697) (lf 1515697)) (node (lf 15705063586) (lf 7748326143371455447054) (lf 15705063586) (lf 15705063586)) (node (lf 3211559) (lf 130855037943876) (lf 3211559) (lf 3211559))) (node (node (lf 31338833174537) (lf 119857706909768) (lf 31338833174537) (lf 31338833174537)) (node (lf 100344827939109294114897932) (lf 127550328438817) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1144046262788145326) (lf 945838390623109142) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3490127) (lf 9224480030123436720196) (lf 3490127) (lf 3490127)))) (node (node (node (lf 122891) (lf 3506559) (lf 122891) (lf 122891)) (node (lf 34638307680295) (lf 7527046286976412385308) (lf 34638307680295) (lf 34638307680295)) (node (lf 65426781003847) (lf 693629111821877256) (lf 65426781003847) (lf 65426781003847)) (node (lf 13946297033705294348346) (lf 9002893898167406329882) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 47832447049751) (lf 963859941058854942) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685107373) (lf 9371783759039157452854) (lf 12685107373) (lf 12685107373)) (node (lf 6241869853) (lf 8559982881516640485388) (lf 6241869853) (lf 6241869853)) (node (lf 3416479) (lf 1108016358136594468) (lf 3416479) (lf 3416479))) (node (node (lf 103914386186381) (lf 927840490224205876) (lf 103914386186381) (lf 103914386186381)) (node (lf 14228693186) (lf 9372081032898448162936) (lf 14228693186) (lf 14228693186)) (node (lf 7449976939) (lf 108861181181966) (lf 7449976939) (lf 7449976939)) (node (lf 3195187) (lf 137453047332946) (lf 3195187) (lf 3195187))) (node (node (lf 127555698237576) (lf 1117004868713644108) (lf 127555698237576) (lf 127555698237576)) (node (lf 6375989319) (lf 13288128545) (lf 6375989319) (lf 6375989319)) (node (lf 9445818464106941382832) (lf 130851950936086) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3318163))) (node (node (node (lf 95118293049483) (lf 927848735823216664) (lf 95118293049483) (lf 95118293049483)) (node (lf 3825655861) (lf 8855355976573503766558) (lf 3825655861) (lf 3825655861)) (node (lf 135804116066455) (lf 1107960283042971656) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727732019261) (lf 9003083049351756234778) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10330573015638421454856) (lf 918826693899681832) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 4228309023) (lf 9298077849736501100602) (lf 4228309023) (lf 4228309023)) (node (lf 16980353181) (lf 135249326424076) (lf 16980353181) (lf 16980353181)) (node (lf 3211543) (lf 945863679390810150) (lf 3211543) (lf 3211543))) (node (node (lf 105014032031887) (lf 954863187500105782) (lf 105014032031887) (lf 105014032031887)) (node (lf 44535120453641) (lf 1157532865769537548) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129722466349) (lf 8560172033800502018062) (lf 62129722466349) (lf 62129722466349)) (node (lf 3408193) (lf 891820483057057842) (lf 3408193) (lf 3408193))) (node (node (lf 61026184060967) (lf 963886881576763476) (lf 61026184060967) (lf 61026184060967)) (node (lf 5436465229) (lf 17249026170) (lf 5436465229) (lf 5436465229)) (node (lf 138555110105268) (lf 9002902903167637831702) (lf 138555110105268) (lf 138555110105268)) (lf 3309929))) (node (node (node (lf 113810124955787) (lf 819744752848519196) (lf 113810124955787) (lf 113810124955787)) (node (lf 12416524441) (lf 9371927866530652176424) (lf 12416524441) (lf 12416524441)) (node (lf 8120901657) (lf 134149546344456) (lf 8120901657) (lf 8120901657)) (node (lf 115457138711704186634747966) (lf 14093533220) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 32437673631771) (lf 918828892922937388) (lf 32437673631771) (lf 32437673631771)) (node (lf 516157) (lf 1117012562409111624) (lf 516157) (lf 516157)) (node (lf 778273) (lf 8781713105571002810380) (lf 778273) (lf 778273)) (node (lf 3473693) (lf 1126030756914511910) (lf 3473693) (lf 3473693))) (node (node (lf 29139809902597) (lf 963872585778118714) (lf 29139809902597) (lf 29139809902597)) (node (lf 6107553803) (lf 1157559254720086038) (lf 6107553803) (lf 6107553803)) (node (lf 62129856929839) (lf 9003074035555431710734) (lf 62129856929839) (lf 62129856929839)) (node (lf 3293511) (lf 1126035154961088562) (lf 3293511) (lf 3293511))) (node (node (lf 7583703085) (lf 1080983768276009050) (lf 7583703085) (lf 7583703085)) (node (lf 185823505596499) (lf 1108000964973576225) (lf 185823505596499) (lf 185823505596499)) (node (lf 140204310192311) (lf 1071941381091786778) (lf 140204310192311) (lf 140204310192311)) (lf 3277173)))) (node (node (node (node (lf 40134926082057) (lf 3375485) (lf 40134926082057) (lf 40134926082057)) (node (lf 64325524299827) (lf 6346391613663047041048) (lf 64325524299827) (lf 64325524299827)) (node (lf 14564368581) (lf 8559928836122088685576) (lf 14564368581) (lf 14564368581)) (node (lf 9445854497302812360920) (lf 882790193923768346) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14295474329) (lf 783715955963707422) (lf 14295474329) (lf 14295474329)) (node (lf 1548349) (lf 9371765740242601426990) (lf 1548349) (lf 1548349)) (node (lf 121510733439131) (lf 9076842994153359736840) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105585) (lf 945864778902454308) (lf 2105585) (lf 2105585))) (node (node (lf 120409073868939) (lf 954870335063883822) (lf 120409073868939) (lf 120409073868939)) (node (lf 1614019) (lf 9298239990318203011150) (lf 1614019) (lf 1614019)) (node (lf 62129453998121) (lf 9529753614) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326247) (lf 115462009143366) (lf 3326247) (lf 3326247))) (node (node (lf 57727649128485) (lf 138549404860488) (lf 57727649128485) (lf 57727649128485)) (node (lf 130306960629957) (lf 1056806) (lf 130306960629957) (lf 130306960629957)) (node (lf 111225898279995991730552880) (lf 1107967979624366102) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3277139) (lf 8707908146763358076998) (lf 3277139) (lf 3277139)))) (node (node (node (lf 10403045515) (lf 734173610880778264) (lf 10403045515) (lf 10403045515)) (node (lf 65424633258007) (lf 9298077833243826683932) (lf 65424633258007) (lf 65424633258007)) (node (lf 103366625961301253300994070) (lf 7748326140072920563720) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139105067032763) (lf 8560181047596826542106) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1252047979033067543) (lf 1080953531370700830) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12685058205) (lf 9371873831031705026614) (lf 12685058205) (lf 12685058205)) (node (lf 8389369933) (lf 1062926485121433612) (lf 8389369933) (lf 8389369933)) (node (lf 3547567) (lf 13288128550) (lf 3547567) (lf 3547567))) (node (node (lf 14832607389) (lf 981883685752750132) (lf 14832607389) (lf 14832607389)) (node (lf 1468220762757857351) (lf 141296371286024) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 909419) (lf 130851414065166) (lf 909419) (lf 909419)) (node (lf 3326259) (lf 135255500439656) (lf 3326259) (lf 3326259))) (node (node (lf 59926672416805) (lf 1144026468625399884) (lf 59926672416805) (lf 59926672416805)) (node (lf 61028197523471) (lf 14093918290) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727597867061) (lf 891795194289471510) (lf 68727597867061) (lf 68727597867061)) (lf 3473761))) (node (node (node (lf 13758734477) (lf 981874339165716504) (lf 13758734477) (lf 13758734477)) (node (lf 3825639465) (lf 9371873817837565493278) (lf 3825639465) (lf 3825639465)) (node (lf 1108004270018969750) (lf 891787497707978760) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 114852675792886373586534460) (lf 3355754532) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10268893321) (lf 963862690173468712) (lf 10268893321) (lf 10268893321)) (node (lf 8523341855) (lf 9150566947541339553850) (lf 8523341855) (lf 8523341855)) (node (lf 8523604059) (lf 1062926485121548300) (lf 8523604059) (lf 8523604059)) (node (lf 3375385) (lf 1044943972181000230) (lf 3375385) (lf 3375385))) (node (node (lf 104464276209814) (lf 981884785264377910) (lf 104464276209814) (lf 104464276209814)) (node (lf 44535120437257) (lf 9529729038) (lf 44535120437257) (lf 44535120437257)) (node (lf 13429788191944845393964) (lf 7748524301755060109326) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3522881) (lf 1071964470836232242) (lf 3522881) (lf 3522881))) (node (node (lf 131403519221903) (lf 1135023665269669972) (lf 131403519221903) (lf 131403519221903)) (node (lf 7583965257) (lf 1157533969039278148) (lf 7583965257) (lf 7583965257)) (node (lf 2023543) (lf 8781695096670051434518) (lf 2023543) (lf 2023543)) (lf 3211631))) (node (node (node (lf 9597722761) (lf 918823944650850332) (lf 9597722761) (lf 9597722761)) (node (lf 1531963) (lf 8855220876281263800364) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 891787497708077064) (lf 16711885013) (lf 16711885013)) (node (lf 140204578889967) (lf 16375513124) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 50029859659787) (lf 963864889196724268) (lf 50029859659787) (lf 50029859659787)) (node (lf 499745) (lf 1135043453861691464) (lf 499745) (lf 499745)) (node (lf 106390194915959185433296928) (lf 82472901722126) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3408159) (lf 13288128562) (lf 3408159) (lf 3408159))) (node (node (lf 10773132750418740527108) (lf 1080966176089964602) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1486237360290627594) (lf 17248239642) (lf 1486237360290627594) (lf 1486237360290627594)) (node (lf 69826438324271) (lf 9224443971639603740686) (lf 69826438324271) (lf 69826438324271)) (node (lf 3539273) (lf 9076743947946906239044) (lf 3539273) (lf 3539273))) (node (node (lf 1450159) (lf 1117024657037197347) (lf 1450159) (lf 1450159)) (node (lf 119861130453186) (lf 1071986462344200300) (lf 119861130453186) (lf 119861130453186)) (node (lf 1144050661371592886) (lf 84665751093274) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 3252619))))) (node (node (node (node (node (lf 141839281766404) (lf 3424633) (lf 141839281766404) (lf 141839281766404)) (node (lf 1450153) (lf 1144046259834699888) (lf 1450153) (lf 1450153)) (node (lf 12544308438262711230546) (lf 630578717172793352) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 113643749955258445145505848) (lf 1125984577425555482) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14027202703) (lf 954870333855924252) (lf 14027202703) (lf 14027202703)) (node (lf 67623924949019) (lf 918828887084433452) (lf 67623924949019) (lf 67623924949019)) (node (lf 51133398278171) (lf 8560172030501967134728) (lf 51133398278171) (lf 51133398278171)) (node (lf 1153061709118619838) (lf 115454224252964) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 10404369013426366930954) (lf 1135001675037114412) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1564861) (lf 9298113888429124780108) (lf 1564861) (lf 1564861)) (node (lf 2105561) (lf 8707538820807587446798) (lf 2105561) (lf 2105561)) (node (lf 3178789) (lf 16375513138) (lf 3178789) (lf 3178789))) (node (node (lf 1384489) (lf 112161125400648) (lf 1384489) (lf 1384489)) (node (lf 5436448837) (lf 1157562553523453978) (lf 5436448837) (lf 5436448837)) (node (lf 140203907735727) (lf 7305604289999667413014) (lf 140203907735727) (lf 140203907735727)) (node (lf 3293515) (lf 9076843027138708570180) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11342651529) (lf 3506557) (lf 11342651529) (lf 11342651529)) (node (lf 16443187381) (lf 6346436649659320827928) (lf 16443187381) (lf 16443187381)) (node (lf 16443416773) (lf 82472499068936) (lf 16443416773) (lf 16443416773)) (node (lf 69827377979483) (lf 1098962979258777626) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 116560313417880) (lf 89620801454110) (lf 116560313417880) (lf 116560313417880)) (node (lf 4094074925) (lf 8855364992568851546158) (lf 4094074925) (lf 4094074925)) (node (lf 1126020867820241050) (lf 78074720927756) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3227907) (lf 1071972167417741348) (lf 3227907) (lf 3227907))) (node (node (lf 1286173) (lf 1116988376039227438) (lf 1286173) (lf 1286173)) (node (lf 42336097181701) (lf 9150666044325327929434) (lf 42336097181701) (lf 42336097181701)) (node (lf 136905372803241) (lf 882783596853903374) (lf 136905372803241) (lf 136905372803241)) (node (lf 3375405) (lf 135253218738246) (lf 3375405) (lf 3375405))) (node (node (lf 89464347826477860678582280) (lf 927853686511222860) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 990906280989720716) (lf 141303753916454) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 132507192074449) (lf 1107967979624382486) (lf 132507192074449) (lf 132507192074449)) (node (lf 3359063) (lf 9224471024023693590598) (lf 3359063) (lf 3359063)))) (node (node (node (lf 42334217805837) (lf 810737553325326360) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802102669463) (lf 7600842271570151194654) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441748119) (lf 9127100424) (lf 119311441748119) (lf 119311441748119)) (node (lf 1144052860663316666) (lf 8781596019677272358938) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 118209782210711) (lf 774711505823563816) (lf 118209782210711) (lf 118209782210711)) (node (lf 9298010295745849426076) (lf 9372080996614564446262) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16980353243) (lf 107761535320076) (lf 16980353243) (lf 16980353243)) (node (lf 3326217) (lf 16375513126) (lf 3326217) (lf 3326217))) (node (node (lf 86440483642843358226989070) (lf 837769597188259894) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 13826056386) (lf 1044909887320236040) (lf 13826056386) (lf 13826056386)) (node (lf 137454927315179) (lf 891790796242960398) (lf 137454927315179) (lf 137454927315179)) (node (lf 3506487) (lf 137454792163436) (lf 3506487) (lf 3506487))) (node (node (lf 103365905588364) (lf 1080977167783411747) (lf 103365905588364) (lf 103365905588364)) (node (lf 131405532684431) (lf 17248927854) (lf 131405532684431) (lf 131405532684431)) (node (lf 1675405039931916340) (lf 7305793441184017317910) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3195235))) (node (node (node (lf 1216014782356905994) (lf 1144003925751349272) (lf 1216014782356905994) (lf 1216014782356905994)) (node (lf 12416639157) (lf 963862685005971496) (lf 12416639157) (lf 12416639157)) (node (lf 8120901719) (lf 9127215112) (lf 8120901719) (lf 8120901719)) (node (lf 139104664527069) (lf 130849265991716) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 119309428007063) (lf 1134999476013858856) (lf 119309428007063) (lf 119309428007063)) (node (lf 12819292335) (lf 1080976068271767624) (lf 12819292335) (lf 12819292335)) (node (lf 8523604047) (lf 9224254819355742208012) (lf 8523604047) (lf 8523604047)) (node (lf 3244315) (lf 1062964968028782630) (lf 3244315) (lf 3244315))) (node (node (lf 270361) (lf 1144014371850010678) (lf 270361) (lf 270361)) (node (lf 6107553869) (lf 1157554856136638478) (lf 6107553869) (lf 6107553869)) (node (lf 1135039063399416012) (lf 9076689875064563744782) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3260741) (lf 1107994367903711282) (lf 3260741) (lf 3260741))) (node (node (lf 1071961176731410574) (lf 1080981569252753494) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1712333) (lf 1044943973859000390) (lf 1712333) (lf 1712333)) (node (lf 1684415537923154006) (lf 9076897045045469675542) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 3408241)))) (node (node (node (node (lf 872488965) (lf 3539321) (lf 872488965) (lf 872488965)) (node (lf 1378131176279400482) (lf 1144052854756982908) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 121510330785989) (lf 8707493781512778776584) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905775554745) (lf 115459056353306) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14027202697) (lf 1080953531236483100) (lf 14027202697) (lf 14027202697)) (node (lf 138001394393243) (lf 8855364991469339918380) (lf 138001394393243) (lf 138001394393243)) (node (lf 52232909905947) (lf 8781541966586139164680) (lf 52232909905947) (lf 52232909905947)) (node (lf 1056895) (lf 137447141163044) (lf 1056895) (lf 1056895))) (node (node (lf 120407194837147) (lf 837765199141748782) (lf 120407194837147) (lf 120407194837147)) (node (lf 1548473) (lf 9371927886321861476428) (lf 1548473) (lf 1548473)) (node (lf 1925315) (lf 693632410490978318) (lf 1925315) (lf 1925315)) (node (lf 3309861) (lf 115461874925636) (lf 3309861) (lf 3309861))) (node (node (lf 57727112241189) (lf 116559171977288) (lf 57727112241189) (lf 57727112241189)) (node (lf 7315496973) (lf 1056804) (lf 7315496973) (lf 7315496973)) (node (lf 1144046262788374734) (lf 10066624534) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3457357) (lf 9003083072441500418116) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1812045835) (lf 3408255) (lf 1812045835) (lf 1812045835)) (node (lf 31339772796967) (lf 9150539907251877609496) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106587159) (lf 8559964864919107715080) (lf 48934106587159) (lf 48934106587159)) (node (lf 67627146502203) (lf 7748515301152875118618) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 30238650343447) (lf 927831144039825438) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107757) (lf 9371765743541136310324) (lf 8389107757) (lf 8389107757)) (node (lf 6241869909) (lf 9076473701182937939980) (lf 6241869909) (lf 6241869909)) (node (lf 3318163) (lf 1071984262045827108) (lf 3318163) (lf 3318163))) (node (node (lf 10537361549) (lf 837768497676632116) (lf 10537361549) (lf 10537361549)) (node (lf 1459212463588810756) (lf 9372063002007264231514) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 16644907176) (lf 1071934784022036494) (lf 16644907176) (lf 16644907176)) (node (lf 3457327) (lf 130855977467986) (lf 3457327) (lf 3457327))) (node (node (lf 101166882300040) (lf 981896879892283468) (lf 101166882300040) (lf 101166882300040)) (node (lf 8707854109071898083468) (lf 13153894433) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132506789224625) (lf 115458787917846) (lf 132506789224625) (lf 132506789224625)) (node (lf 3490135) (lf 8781713156148537688168) (lf 3490135) (lf 3490135)))) (node (node (node (lf 10537246859) (lf 89620398800920) (lf 10537246859) (lf 10537246859)) (node (lf 135252279746710) (lf 9150422816960100646942) (lf 135252279746710) (lf 135252279746710)) (node (lf 135804116164807) (lf 945830694041714696) (lf 135804116164807) (lf 135804116164807)) (node (lf 2072701) (lf 9224416956638909235226) (lf 2072701) (lf 2072701))) (node (node (lf 963870386419859607) (lf 837761900606865448) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4228341791) (lf 1144016568389795898) (lf 4228341791) (lf 4228341791)) (node (lf 14832803997) (lf 129751768203276) (lf 14832803997) (lf 14832803997)) (node (lf 3211535) (lf 127550328553510) (lf 3211535) (lf 3211535))) (node (node (lf 86441664369572614550765582) (lf 918841538581725238) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 48933166964805) (lf 9395511308) (lf 48933166964805) (lf 48933166964805)) (node (lf 59930564993069) (lf 1107963581577969678) (lf 59930564993069) (lf 59930564993069)) (node (lf 3506491) (lf 135256305746036) (lf 3506491) (lf 3506491))) (node (node (lf 129754989961356) (lf 1135020368882270286) (lf 129754989961356) (lf 129754989961356)) (node (lf 1071971074416623758) (lf 16509837430) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 136905641074869) (lf 9076680872263355498518) (lf 136905641074869) (lf 136905641074869)) (lf 3342691))) (node (node (node (lf 11745353871) (lf 774708756574732316) (lf 11745353871) (lf 11745353871)) (node (lf 12416622761) (lf 9371864816135868874792) (lf 12416622761) (lf 12416622761)) (node (lf 5973385241) (lf 127552476479496) (lf 5973385241) (lf 5973385241)) (node (lf 9445872510601273245884) (lf 409636) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 119309428007049) (lf 819749701120606252) (lf 119309428007049) (lf 119309428007049)) (node (lf 17114325167) (lf 981902372551442504) (lf 17114325167) (lf 17114325167)) (node (lf 778329) (lf 8707809035685718540300) (lf 778329) (lf 778329)) (node (lf 3375389) (lf 1071984262045827110) (lf 3375389) (lf 3375389))) (node (node (lf 417827) (lf 918836589504331834) (lf 417827) (lf 417827)) (node (lf 6107537419) (lf 10066599958) (lf 6107537419) (lf 6107537419)) (node (lf 1135039063399170220) (lf 9003056021156922195982) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3211591) (lf 1108013059601662002) (lf 3211591) (lf 3211591))) (node (node (lf 3288719401) (lf 1144031964036055126) (lf 3288719401) (lf 3288719401)) (node (lf 1522266157846528083) (lf 1071965571623272518) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 140204444672215) (lf 891797393312612378) (lf 140204444672215) (lf 140204444672215)) (lf 3539313)))) (node (node (node (node (lf 4630618117) (lf 3277179) (lf 4630618117) (lf 4630618117)) (node (lf 31339638579237) (lf 8043483061248158040088) (lf 31339638579237) (lf 31339638579237)) (node (lf 14295916741) (lf 639585917232857096) (lf 14295916741) (lf 14295916741)) (node (lf 136905641238745) (lf 134150754304026) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 114361021612168) (lf 1144003926019784732) (lf 114361021612168) (lf 114361021612168)) (node (lf 1126004373065261210) (lf 9372026947921477763116) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8255135771) (lf 8707908112678497615880) (lf 8255135771) (lf 8255135771)) (node (lf 2105599) (lf 1071964470836232228) (lf 2105599) (lf 2105599))) (node (node (lf 102815008776331) (lf 927837191689322542) (lf 102815008776331) (lf 102815008776331)) (node (lf 2105529) (lf 9372062994310682837068) (lf 2105529) (lf 2105529)) (node (lf 1908841) (lf 8559982882616152113166) (lf 1908841) (lf 1908841)) (node (lf 3227943) (lf 134153572876356) (lf 3227943) (lf 3227943))) (node (node (lf 57728185999399) (lf 131952334995528) (lf 57728185999399) (lf 57728185999399)) (node (lf 130306155323589) (lf 141302814277668) (lf 130306155323589) (lf 130306155323589)) (node (lf 1144045712696787118) (lf 1044917583901655062) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 3162451) (lf 8560235114981610897478) (lf 3162451) (lf 3162451)))) (node (node (node (lf 221195) (lf 3539327) (lf 221195) (lf 221195)) (node (lf 65425170161715) (lf 9371765730346996776988) (lf 65425170161715) (lf 65425170161715)) (node (lf 47834326425623) (lf 84671522357256) (lf 47834326425623) (lf 47834326425623)) (node (lf 13946306040904549089338) (lf 9076680874462378754074) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1252030385236410391) (lf 963877533244899358) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12685107357) (lf 963870381587365942) (lf 12685107357) (lf 12685107357)) (node (lf 6241820749) (lf 76968364376076) (lf 6241820749) (lf 6241820749)) (node (lf 3449251) (lf 1126030756914511908) (lf 3449251) (lf 3449251))) (node (node (lf 121506572230797) (lf 927848737702264884) (lf 121506572230797) (lf 121506572230797)) (node (lf 116561924366530) (lf 74769206878216) (lf 116561924366530) (lf 116561924366530)) (node (lf 8255283307) (lf 115458251046926) (lf 8255283307) (lf 8255283307)) (node (lf 3227955) (lf 129757942218856) (lf 3227955) (lf 3227955))) (node (node (lf 1044936280432255112) (lf 1135019267223158860) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 7449731143) (lf 13288611910) (lf 7449731143) (lf 7449731143)) (node (lf 9445818463007429755056) (lf 134150485868566) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3375457))) (node (node (node (lf 112710479093899) (lf 954852741401444376) (lf 112710479093899) (lf 112710479093899)) (node (lf 3825655849) (lf 9298077834343338311710) (lf 3825655849) (lf 3825655849)) (node (lf 1108004270019068102) (lf 9127116808) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 114852675792889672658419804) (lf 9224443978236673507354) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10330573028833030774806) (lf 927833893154439208) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8523341879) (lf 9371864826031473524794) (lf 8523341879) (lf 8523341879)) (node (lf 9298154428528259072156) (lf 137448349712396) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3277079) (lf 1044942872669356070) (lf 3277079) (lf 3277079))) (node (node (lf 105014031999119) (lf 954870335600754742) (lf 105014031999119) (lf 105014031999119)) (node (lf 57730333745223) (lf 1157540562351046668) (lf 57730333745223) (lf 57730333745223)) (node (lf 68726792233005) (lf 8707745986390446866446) (lf 68726792233005) (lf 68726792233005)) (node (lf 3440961) (lf 945863679390810162) (lf 3440961) (lf 3440961))) (node (node (lf 61026049777679) (lf 981901277938794580) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465225) (lf 108860308766770) (lf 5436465225) (lf 5436465225)) (node (lf 136355885252788) (lf 9076689879462610255894) (lf 136355885252788) (lf 136355885252788)) (lf 3178861))) (node (node (node (lf 113811198697611) (lf 837759151358033948) (lf 113811198697611) (lf 113811198697611)) (node (lf 16711622825) (lf 9372026945722454507560) (lf 16711622825) (lf 16711622825)) (node (lf 14564384981) (lf 135249057988616) (lf 14564384981) (lf 14564384981)) (node (lf 115457138711704186634616894) (lf 15570108452) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 50029859676187) (lf 918841537910636588) (lf 50029859676187) (lf 50029859676187)) (node (lf 516145) (lf 1135026961187029064) (lf 516145) (lf 516145)) (node (lf 761945) (lf 9003074034455920082956) (lf 761945) (lf 761945)) (node (lf 3490077) (lf 1108019656671526950) (lf 3490077) (lf 3490077))) (node (node (lf 10773132750418941878306) (lf 963877535123947578) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 7181295627) (lf 1107967980363235350) (lf 7181295627) (lf 7181295627)) (node (lf 69826572574799) (lf 9076861011850404134926) (lf 69826572574799) (lf 69826572574799)) (node (lf 3342663) (lf 8707755023276515573828) (lf 3342663) (lf 3342663))) (node (node (lf 7583703081) (lf 1117012565295038554) (lf 7583703081) (lf 7583703081)) (node (lf 120410953392339) (lf 1157560358258262098) (lf 120410953392339) (lf 120410953392339)) (node (lf 139654621749462) (lf 1098962979258662938) (lf 139654621749462) (lf 139654621749462)) (lf 3309941)))) (node (node (node (node (lf 1188972293469052932) (lf 3391869) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 64324987412517) (lf 6641539518842936737816) (lf 64324987412517) (lf 64324987412517)) (node (lf 16443449557) (lf 8707502788712033533960) (lf 16443449557) (lf 16443449557)) (node (lf 9445854497302812229816) (lf 891797393312727066) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14295670937) (lf 810737553727979550) (lf 14295670937) (lf 14295670937)) (node (lf 4094124085) (lf 927837185985019950) (lf 4094124085) (lf 4094124085)) (node (lf 138003542139035) (lf 9224416946743304585224) (lf 138003542139035) (lf 138003542139035)) (node (lf 3162371) (lf 1044943972181000228) (lf 3162371) (lf 3162371))) (node (node (lf 837756402579759242) (lf 963865988708352046) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1630403) (lf 9372062995410194464846) (lf 1630403) (lf 1630403)) (node (lf 66527500509225) (lf 78068681310222) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408169) (lf 127556637229126) (lf 3408169) (lf 3408169))) (node (node (lf 57728185999397) (lf 138551552344136) (lf 57728185999397) (lf 57728185999397)) (node (lf 121509793800333) (lf 2105382) (lf 121509793800333) (lf 121509793800333)) (node (lf 111225898279994892218925104) (lf 10066640918) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3293523) (lf 8781695123058330501190) (lf 3293523) (lf 3293523)))) (node (node (node (lf 84671925944459) (lf 878288798956634136) (lf 84671925944459) (lf 84671925944459)) (node (lf 65425170161703) (lf 9371864809538799108124) (lf 65425170161703) (lf 65425170161703)) (node (lf 103367511432038939215151126) (lf 8559982879317617229832) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204578660539) (lf 9002902905366661087258) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1252047979033116695) (lf 1116982328389730334) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16980091061) (lf 9371900852629469298742) (lf 16980091061) (lf 16980091061)) (node (lf 6241755165) (lf 9395552268) (lf 6241755165) (lf 6241755165)) (node (lf 3178761) (lf 14093533222) (lf 3178761) (lf 3178761))) (node (node (lf 990895282651873420) (lf 1080962877555081268) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 179225630408775) (lf 9127075848) (lf 179225630408775) (lf 179225630408775)) (node (lf 1007723) (lf 134149948997646) (lf 1007723) (lf 1007723)) (node (lf 3375413) (lf 137454523727976) (lf 3375413) (lf 3375413))) (node (node (lf 59926403915789) (lf 954876383787122766) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644900102929432590) (lf 17248698450) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 66528305913909) (lf 945838390623223830) (lf 66528305913909) (lf 66528305913909)) (lf 3490145))) (node (node (node (lf 112711552966797) (lf 1080953530968047640) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825639449) (lf 9372026940224896368670) (lf 3825639449) (lf 3825639449)) (node (lf 1108003719927611542) (lf 1044909887320277000) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139105067245805) (lf 107756703236132) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12416393367) (lf 963877533915988008) (lf 12416393367) (lf 12416393367)) (node (lf 12819325111) (lf 9298239979323086733370) (lf 12819325111) (lf 12819325111)) (node (lf 6376087583) (lf 1107962482066341900) (lf 6376087583) (lf 6376087583)) (node (lf 3408153) (lf 1071965570347876390) (lf 3408153) (lf 3408153))) (node (node (lf 104464276209806) (lf 1080963977066709046) (lf 104464276209806) (lf 104464276209806)) (node (lf 48933166948361) (lf 9530515470) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104396091597) (lf 8560181040999756775438) (lf 139104396091597) (lf 139104396091597)) (node (lf 3547567) (lf 1126007667169984562) (lf 3547567) (lf 3547567))) (node (node (lf 131404458745999) (lf 1135023667417153620) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027448525) (lf 1157552660737228868) (lf 14027448525) (lf 14027448525)) (node (lf 69827109511255) (lf 9076843001849941131286) (lf 69827109511255) (lf 69827109511255)) (lf 3244399))) (node (node (node (lf 11879440525) (lf 918841536836894748) (lf 11879440525) (lf 11879440525)) (node (lf 33539064487963) (lf 9297942734051098345516) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564368537) (lf 1044909887320375304) (lf 14564368537) (lf 14564368537)) (node (lf 140204578889919) (lf 16509747236) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 50031738740763) (lf 963877534184423468) (lf 50031738740763) (lf 50031738740763)) (node (lf 466993) (lf 1144050653250650184) (lf 466993) (lf 466993)) (node (lf 1810649) (lf 675618012786769934) (lf 1810649) (lf 1810649)) (node (lf 3440927) (lf 14093533234) (lf 3440927) (lf 3440927))) (node (node (lf 30239724216359) (lf 1116994973108994106) (lf 30239724216359) (lf 30239724216359)) (node (lf 1486246156383649802) (lf 84665751052314) (lf 1486246156383649802) (lf 1486246156383649802)) (node (lf 69826438094895) (lf 693636808537489430) (lf 69826438094895) (lf 69826438094895)) (node (lf 3162443) (lf 9224317900536851087428) (lf 3162443) (lf 3162443))) (node (node (lf 16174686383) (lf 1117024659922944112) (lf 16174686383) (lf 16174686383)) (node (lf 1744981) (lf 1157559260491448428) (lf 1744981) (lf 1744981)) (node (lf 139654554370230) (lf 891797393312628762) (lf 139654554370230) (lf 139654554370230)) (lf 3277175))))))
set_option maxRecDepth 524288 in
private def p42643 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b1428c8699158e2afc54185530d1a07d42cf87eb0d721ef43ac87e90d6e1b843f386b50de225a454e8bff0b7a2abc5268a2d04ca059c19a84710142035c0a28a36957f2a7455dc31906260722392c6bd0e49293619a86970d362b1454e831906262afc526809f013a2abc51b826115760742526c3350d2e1a6c5628699149a2b1a55fc969066a1a5c34e8ac30d362b1454e8699158e2a0c2a98bff149b16f452649698d3a1a6c294896895771a5c34e8ac30d362b1455c851908e21a64563868d2182154402e8aba92d31a5c34e8ac30d362b1455c8519153a1a6456385090a062fe42a9855115062aec4b4805d075d293604f8aae92d3109c19ac69712d20cd434b8abf0a06142454e86970d322b1c34e8ac3157229341d28aba949b15441928be2828b02b434c8697158e1a3418684c1056213f40958305028a03cc0ae8a4ca18b3f843b650c385561972860c2b10982182432e90bf900a42f6410881ea17716ec23684b90c12101c3d1880498031c3c3b4c7b50ed12a7654e869712ce25a428a47438e862fee404882297e71af43724b8797f612445f94ab58a362f0a54ec6970d362b1434c8ac7156a2a7455785d5158316f45e54ab58d3a1a6c34c85090a060c6418981c70ade0e9c55a84270ba52ad685e8bca953b150434b896712d21a6c34c8ab50ba642f46008fd715392ad62a186990d2e2b1c2818313061a028451b90bb052e12a455a8ac101f218ac5c350bd8d2e1a6c5628699158e0c5c18985bd04562aba85dc69712ce25a484447618a1a1d8455ec8110f892a7634b869d1586142418c830d0ae2079c1e68a9d0af62af285cc03506fd42de01e8124a16b1a7434c85410acd42ce1fa879d800e1e743f086aa8d7f204435f41858e2a0612811c6990d2e190c250834a8e3b1c748118340a16311441a250af807a0032856c6970a1542ae2648113027d42a62938622a14f08040d750a5860a181c851c8070ead428683e812ca13f0444006507989fa41e4204509b89fa426c33b509d89fa40f484dc82b0f6d42661908458a12f1324285509585ce420a849c2b705be0c6a848c3f90949423e18a830903c142360fc81cca1170acc149508980760032843c1fb035d2d565aa831a8b6f1a742db50858986131419b47558eaa0c12841c1fb03c1420618e8334a0ef41dc182507f863a0cda519c68f0d2628ca801c6bd0f851b5680186d4900f1adc403507d89fa1bc441087b8a0f7134c02f813ea0f31ee43d1c8210f451efe35d87bf09f941de3a9882b905a20aa83ac8130da941ce2498eaaa0e320843a0506f844a41b6182874110421d52835c1090f361b9e3fe86e6a0d30a1c77d50678a8615b2832c2010576071a831c8090e85418615d822aa0bf09bc051505d8576080418d505b8a86145282cc6810b2d415e5d6831aa0ab2e7c18d505385be0a4a828c31f0019413e051904f015540ce18e9032a09f11fc078504d863a0032825c31d0a2941263c1879aa08b41143b8503b856240ea823c06b0e2f1c5c822c7fd0da1410e18f844f07f91d264168748a083151428a503f8cfa17fa1a2c31f068919ee34784e70cf540f6347867aa0771a442608305025a1d5481cc8210de140de34a859d206b0c143f587ed0eb140ce20b83faa0631e6c40ac7fd10291ece27e87b3105a1eda3d3c82d0f4d1e7e3f28791905a1e42357c79f0b921abc3fb47d790221f5a817c71503011f1e3e3850ca05b1c6436bc7e10dad2c8634e86990d2e2c842bc8b1c8eeb1ed43ba46a78d4e001a815cff10e2540a606e845ca04f001c356c6af0d591ace359871ca04b1c741a190238d661dda352c6a50ede0d0a367c8130d9d40661dc90189ff705b411d8ffb1fed402e34e869b0a510d2e186834b0a8a1a6434b83132015408621a901f868640761fa901b8ede204c3cc50198a721aa23c1c7fd0f05405e19886a18ec21a8434fc69f000d405600c817c9fef05b47fb47118d661c42809cfe10f2d3f6e0038fdb02f940160b69004a0231ed43cf47cb8f961432807c50d07e61f2e3e5900d8fc21e7238ac50d0e2a204c3e3500b85261912804c3f50426401e3cf87b50e7540160eb818486970d2c34c86971fa61912801c8130e6940060c781829fff05b411d8fe78a1a3f9c1094ffd8d361a5c18b830d0bee17e4229824a9ff706147fccfc30e692de611c8b789fef08ec1094ff58f9614327f9c7331fe320443834fef9fda3f9c2864fed843e0842364c8110d913fae29c87c89f8b3f143c14fe98d361a6420c85d29fcf1f2c39cc7e10e713f961c080070f063f563fe86a6955b0c8420b83368d531aa41c14a7f8d3a1a645568a7e8f0f1ed43c34fcd87160e023e4c3810d533f343c1434b8d321a5c2a18fd30c8e2f1428184a50a66143c7ea87c90d521e0c2428bc716fa00dc1c08383070a0e2c1d883b717662ee419b83f706953f8e7e787809fc320443b04fdf8d361a5c22785f6955b1a7434c85550aae2ab253fca7f0aa229f27eac5331fa93f760038fdb8e0e204434f4fd98a22143c7ebc03900193f560b6850c9fa70c4c18682929fa31f1c7e7c8130edd3f363548fcb8f9214327e4c50f08a20ff27e3c5550aae2ca27e2c7fd0f913f0e40987149f832f0c7dfc18f17213ef60b68184841f05bc1074fbb86323ee618681e09f6f0f740fb851d0b393ed618c83170361) (q (ReplayFast.packedGroup 6 0x2c12028c69d0d322c7402980511606155c54750b58742159a7eaca9f15da15e457546d1828601ac0038fd50da12b8606d83650dcb2b84372459f8d2a07dc28e859ea147080c04a507d81d202a281ac3e90416025a5fcc2c50cd9167634a859c97d3030c0b04bdd8ba213343354b758562196a27cc4f909da02c4595814b169b1bec36e4b358a82165a599c32507b60e52589c4fd1626053a1b1c46b064a0d8a598c165054603e40944b2b88d202c406b4b23864210641fd4b1984ca11d456bc4fd15ae035a382c71d0305192638286489613071c1d3856e9603098c0d44afb83c22f72570c75f0ef92ace029800c952f12ec55c4a77a0162f0c34c86970d362cd40db8519160129962608b191462197252fc16704ca11d406b8b790c11290e26082b10cba04a4518c8270def1f0437b4a0796fa2f541438bac8c931a6434b86488e0b1a6434b85030952150c32246bd8d7a1c124b4c51b04c640d42cf46b5836e1a6c34b8ae50a3629920dbc69d0d2e142428183190626281c5028bf9036e290c09f800d007a0252324c5430c9106de18c81b70a122fe404c41b78d321a5c34e8b330562130434d8b31003606dc35a8a3108ea25a2378c38f16991aee0b286f08d6b06dc34c86970d3a2ccc15884c102ca2fe434685090a060c641898b2302521bdc35d88270cba152455941b7836e02b434e86970a060c34079815d14be03d407b8ae1165612a432086b4903f208c35bc6b7103d29be236896982ca0994378c0db0de204a240fc7a5080d1ad634b869d140a281c28a41d18562130432c90bf0c0906de34b869d17f20c6418981b7038e2a5a0dbc6970d3a06dc35a881f03a22fe45028a070a120c640dc809514ee00320e8cbf90d3a1a5c18c83130fd625a40e88a9714de011c5ac49698d321a745fc8968956707341d58a6f0fd529de34c86970d3a2ccc15884c117f21a34284850306260c3401e83ab0a9215a432d854309520a5c5f447e985621304096c165025906de34b869d02ca1a6c59886df036e28c423a826501ad06de34b869d036e2acc34d86990fd22c8c04f85d316e91fa65fc85090632176e06e8098836f1a5c34e869b166206dc2388afa836f1a5c34d869d1662098434c8b330b7a1a3440286090dbe3f1451886990d2e1a74599869b166216f410a8bf9036e2dd42ed87e9084e2c220dbc5170d2e1a6c34e8b3106320c5c06e81b714ed3f16130816508ea035a55cc16715712ffe34d8699082a174a370c8090dc12fee3ab830497f31a5c34e8a07140a003434e869900a601443f5856f14de2f125f4cae10c562caa5efd0a306092f7634e86970a120f2c2ca4b238d321a5c34e8b330d362cc42dd85bd1646027c5594745905a1d125edc16501ee137c5d3d07d02552e1e132860501b62de640686e38f821b8a5a5cbb317720d445e14b458a82163a5a1c0c501e12c66158812c962f16f48614ab58d76059c37180da94ef1a7434b8ab50a3229da55ac69d0d2e2ad457d4b138df61eda587c07d07952c262848503074d2b5e37088090f752b1e1ff9080958b1f9437dc82d0df52b0e5fd87a4958315042c84abf838e15a255cc0db0de204b254ec7350ff7204c3fd47e98fd21a6434d85d295370a1c7f346ab8d56001a3a1c74304452a3634d86970bf126f606e80cc8fd30cdc3f489bd0d3a1a6c18c8317013e00a4534c52903610cde18e83368fd31fac34e869b0d321a5c2818319062e2a6c8058abf0fd22bec57f8a8d0ace150c0db8fe914d2128c28d8b8715f12a3654e900b06320c5c0db8ab88fd31fa41b08a8c957f2a6c805869d0d361a5c18c831716862f745ef835915f62bfc28d81b714d12a7634e86990d2e2c042a88afa9537402c54d4a6f8d3a1a6434b8a6f153a2cca54dc7eb157e2b0455c86990d2e2b0c2a8855515762a6a561c69d0d321a5c5998abb14dd2ae634e869b0d2e2ae45fc8b3115f629de28f8a7695830c6418b81b6957f0c7c34e86990a120c64189856f0ace42d428881c7068e3f5c1e64ab98d361a5c5fc8be316960d8457f8ab58a3629a2558c5d5155f02842e94a9d8aaa2a6a537c69d0d2e29ba546c35317d12a0e5ed8b79174d29be2a88557152d0cde21383368e8316f415582230c121d044108804949b0cc4600817a8fd729343f58aba949b1fac34b869916321a745898a8d0aa62f1251fcfd10a190516126823b02891f163e2850c946f14347e2837e8fd71a6c34b8b170d3a2c4c34c856f0fd628dc832852b156a29ba51bc6990d2e1a6c58b8b19156226f4560496992d215ba4dec69b0d321752378c6f110421b7a3f5c69b0d2e2c5c34c8b190fd616f44de8ab08fd71a6434e856f0082152434b85670a861fac02c8a3e8fd71a5c34c8b190d1a140c189830d02ca1304158865d104e1aec37b812b01e60a5c2548ad701f22c3a35cc6b90fd528b6028800c937b1a5c34c8b190d362c5c2dd8b09014228fc158854909821a340b28041025a1bdc35d88270cb626f44dd90890c4a1a5c34c8b190a060c4c186829709522b5c3158b0e92d30c6418981c68fd32d145a1835116911f9e405877b8fda1dea19ac77910121fa20a2c69d0d361a6434b868d158e2b0c5628ab907ba11c428c8a4d145a059c1328abf150607d42a9859f0fd21adc37080db028a01042848319003602620a2c6970d3a2b0c55c83dd0d36) (ReplayFast.packedGroup 6 0x456e242842b07f9456620b9080a2af14b429482770c3d455624d850aa2a71f5c3e25151844e175a872c12f17b60294055828f052243928a7c78321811a86350832ca29b0ee43ba8342a2970854107514987ca16ca8a3c3e10b65451682483f2a28715148255141848202fa89fc1fd03c543c60c690f0947f28fc89ec3b7068544ee1208fbca27341d405f51378e060c1289acfe307051d3e381874ea26728fc1a05131871628da897d081066611dc265850aa25b14b42948277225711e430f51298e961d52893c0190022316a892c21f041d448e126912184d6032a88fc5eb0a3e060a88ec3510681436e2f585e70d1e0b5c86d8678a2370374014511986b20d0288bc3611875445630185c6a20b440488250bba1761432889c3b906fe44467f18342a037406c1f8510f817a443636b86aaa217004c8135109a04e441e39d820ea2030a3c88051058a8a193432586810cc60c6a881c3e7012d4406148831aa1ff12040544805900a42f432c50fd841e171c3de8732a1f70e7c83f50f98716004c19650f786a60d0287ac4350872364a860d0c1068d43ce0d090f1802205e2877c38321db10ac1d88344a1d7124c1a38349076210ac1c19049163143a6330864aa1cf3fcc0be50e584e20c6a871c03b209943863e390df8ff617aa86ec0dd0149436e3df88348ab3193c2cc8558a1b31cbc35850d3825e0182860c3b106fd42ee80883f0a1530dfc1c28332a14341241c0505d87e2404c198503b8b8208425edc03b21a52e1e18f908896eb0e3c1bf4b338e7a1e22595c6710bcd2c6624983f4962f0ee41a14ae18bda0fd433884850c992af62398ae0952f05ac55e496983ee25a2537c1652141074634881d094cb059c58c4a5f82ca29923a0c6910e81290e34890c090431a4c5c34813896a2f6a408c46f152d202625d8a6e8ffb059452147f58d2242ea3f8c16520751fb63498a5e86c70f6c1b147e182ce2caa3ecc4b716651f4e3488b748f831a4c58b47b58d3642a23d7c26f20b91d7e134824a8c131a4c30446078d26181a095c165025504a60b281288cef1a3c33b46798d1e19e233ac68f0ce91816349860482f305ac0bc417d82d605f20bdc16b02f505de0b5817681b7059c06d40d582ce035206bc16701ad03660b380d88cb31a4432c465d8d22197232bc6910cad196e348865a8df31d7c37c47958f821eba3a8c7c10f291c0e3e08702800f1d44003473d8ea21cf2376c7510dd91b6e3a886da8d8f1d4436346eb8f6a1baa36cc7b50db11b363da86cc8d8b1ed436247938fda1e4a3c7c7ed0f1d1cbe3f6872e8e571fb439547ab90121eaa3d2c8090f491de640487788f1720843c5474b90421d2a3e8c7e10fe91ba63f086e88f9b1ff43ec46cb8ffa1b2a3e1c8130fa51b0640986c08f7b20443f847bb90221f42286c7cd0a1913f63e184fc8f731ef427e47b78f7613f23adc7b909f91d663db84fc860b1d6c18246b18eb20c12003c6b1000d1a8e3518006a1af0c747eb414982c605220a5c163029505360b1814c828f058c0a34fed82de3fb2108c16f0421060e0b68182830305b40c0414f82c6053a2cfc3dd0b3d2f7634c8bdc97f31a645fc508d856a4232598c4b51661421618e9084a1ab09bc853507b84de4182590ca5d164116d634e85b48b671a742d945b18d3a16c21fcc32107f13ede34a8fb686930c7c1a44347863e0d1a1fdc32107f50ff619083fc8cdf1a6433746238d36188a345c6970d15188634d86208c3f1a6c30f461d8d361872344c6970d111a1e34b86868d0b1a5c342466d8d3219b2335c6990cd519a634c866886670c741995003858241ea3abc1a70e430c143ab88090e411d7618284fd20061d72869c12f02451d4e3a98304a1a30c143af875ca19f0f1c1a250cd82a242da800c16d20012fde01e8bf6963f10d458f41e983ae3af20f2c1e5061607a2368c0330da1406601b8b6787163faa5b1c5030a120e945b38b6307162a22416c03520311cb6416872ca1973f3c384470582da1c12864c16f20112c7e248901e95db1a6c34b81b7163e146457650c78d321a5c3224ad9836e1a7434c8ad8963b0fdc2e94ad995b218a458e50c39f9e1cd2823d0471f7940be34d86970bf217dc116842b15e51b4e3da86d2a04705ac00c8abc973f408c5cf4af58d361a6457e862715e91eb63c987ed0f5940561a185eb0ee61ffe3f087fe9fcf05ac80a48178fc2205a7eacbd1177e10d45dc421382de084a3b7c8130ede0cfa55ec17d0e0f143455e8706949b05ac5264a758d361a5c0db8b2f0a3629d256dc69d0d3206dc594862915b53f4629a8ff497430d0c2c087df0ee12bce8128fbc95e31a7434b8fd495df1a6434b8af315de189c57847df8ffa1f7a5b6c16f1fcd06160b681848d5b001c356871a953705bc54d4aa78a1a001c35687cc95072a9c5b68a83047a2e82601c67302892dce0a880d095530d0c003876f10261a8a3e5c7cb07e92a9e541823b04822dca38ac715030505165e88319061a0c5c1899055028a415a54fc69d0d362aa45538519153d2fde0a8807a97cb1e042c187dd90261f72586cc0317ee2ffc5f247cf8f9e143253ec62d0c5629da53dca7d0aee29ea52ec57f0af606da52cc16d205d291e34e869714ba29642bc8a46960b2c34585855315152c0e2868fd1067d2a263f5869d0d322c0c2bb8a890aa6))) (q (ReplayFast.packedGroup 6 0x128c4b54a738a32189403b869b0d3214242818a7314ea155458a83a521022a7c2518b2d09222efa54fc3ff0a12140c03b86990d362c541d28a090a7e2ffc3e287bd0b862f2a539ca7314eb01dc5e24a738d361a64504853f14c6454c2ae4a63870a09461c583331765047618f851480ef01dc128811d068e0f1c7dd49db80320cc24ccc18f030101de08e825114c60d1c28483cd00ee4142128d00b04a2047418c830d03c6078453a807716960c7454f800c84a3094485a434ba0260fc2128c251069626644ed90c70a2e29cc5ea8fb50d6929ce128834b1332276c86385031ffa128a4edc16f0d361a6434b8313061a09f414a82930c8617dc2fc8485094210ac1169009177d266618c831706260c3482b434b823a0c64186854103c5094634d86990d2e29cc12885430696191432185d30baa09f424283ff042a2eb4324cabf04210d2e53982510a860fac34d85070a060c4c1868bd11796180c1a584291766266420289d913b64224324434b86320c5c189830d063a2a7c55590af06964152555c3191f720472540d02b030109461288bd494e709445398bd494eb1a7434b8b4494e72aac5df4a618a82145235aca610d69298e34e869706320c342888fbb03c60f1c2c746b58d6a29f453a4a618d3a1a6c34c8a6114fa189c56f8ae30a36298a530c69915b6281c28d8a730c522982503c69b0d322cb43148adc92d71a6c34b8b2f14fa2b92128c6250d361a5c50382510a822f1c5e88af10c062bfa128c251140e25ac18f86250d361a5c2818bd11332180c4cd8aff15ea422425449998d3a1a642848503074e159a128ca0712d60d1c1a483b10c4a1a6c34c86970a062f4429f860313323f2c57e8aff0f062bd4313837b09460fdc1284a0797963fa4312850306260c342518a07052a2a02503c62506260c3414a8a7d0d321a5c5034a818d321a5c5648af90c522bda503cacf0c4e2b324b5ca070c4a047434d86990d2e0c4c1868a8117a214fc3018afd15fe18a414a896a95031894283850317962ffc25184571faa2bba503c625023a0c4c18691db17a22f2c29f829512d6281c189830d052a140c5408fe909462f6a565cfe1065d25ae0e9869b0d2e0c6418b8313061a25ac5658acf0f8e17847e18fbd20a9476e5e886250d361a6434b8313061a180c57e8aff0c520a5456551d9a0360d0a8ebc14300d54756600817ca3a7205c31b51cb87ee10a2601c1d703012e7e019902695db1d8419747cb91c623a42bc88c8823b1a6408e85430f962a0434e856700ba15a2560c92b0aee2492555c543173d04765ea8ac1023a2f1a546c31f0a120c648e5474184c21d020a2d0bd0eb50476312811d15e2051208ec30d06260c5c18c90570c4a0a5408e869b0d321a5c2818fdf151a17dc2518bbf045a10ac2488adb21920fd43d0873d041e08545558aed0baa2f2a555c57915551f2e5608bc70f96474c2ee8c02a3a7047418f8a9f0a2a150c5ea47cb823a0c7c54f85150a861f2c5ea51d182de14323e5cbd1023a0c7c54f85150a661a6c34b8319062e0c4c1868fdf0bee10ac82b8bbf02de1f2a85ad00b17852e9624883f48f9712443e54b9782da3f2a590c42b0bd52aae3148aaa963708e45b6404b805a012a584c01902f12bc65ea867317a1192614986488ae715cc2864aed8d361a5c53b8b2f0b7a16ec56cc20f157f401c1f94ab58e123f0c0c14aa58d5a060a3b7c37f0ede1e0208ed00b02391b1e363877694f71a7434b8a7a953f1a7434c8511216a2a7a08ecac1023a2f1a551c6b910652a7e34e869906320c4c2888abe951f1b8406d4297956a0c1208ec50915820f245dc83b7023a2a7c5e1411d9786142456083c916422ee41db8a8f063a1a74189830d15da15e44e48aa317aa189c56c8b1b052e04740064aa38d3a2724550c31d20b52a3e547850915820f245504a918aee2a92547cac1178d2a0634e86990a12140c18c8313161129ee5478a7b15012a3e52e869d0d2e2a3c2bc8a9095432d2c34e869715e22974550857715452e2e1a8832d1693431419f4b3d86320c5c189830d20a92ce603e8b3d16722e2c0cc8b96967b2e945a4818f16792e960c681a117492b0634e86971581473e2c6868aa39b09b431051cba11202528e4c13f057a02a28e3c4c30951295e52b80f514794716176815ea38712841fd51c185ce46fe135824ca37b07f404c51bb8c0217aa8dcc3b706fd430e861820ea36f0a9432c90bd0ea946d6116914aa3670e2c198838123630ffc24283faa35f08ec0c151ad85c60a4a8d5c241030546a621583ff07f1469e25083fca34b08f410951a3864242228d0c321215d467e35586e902051d463a88304a33b193432284c722cd2d5e5ab831aa3370d6429251998476083a8cbc6030b8946561c7838b19b1464e06e80a8a3231664291518f830e08b40c1518d86a630fa8a0c4392281462e21a8340a3130f841a35187a0ee19e28c2c36121f1460e3c18380a30343b458c517f8416164a8bec3ff090a0fca8bdc3f122f310ac1a451778c02174a8bac42b068545ce0098c44a2e311441a4516f87160cc28a7d14f0d4d45b639c86aaa2d70fec1fc844322a93f767ee8178a2d31914175868aa2cf0afc337516584da187a8b1c3c1068d42a61dc90a884a30e1483f424f84a20c24127516188260fea8afc241047633fa8aec23b1851) (q (ReplayFast.packedGroup 6 0x1418f80770a060c6418b8313061a00340888039007a0734028838f0de22b7c83f8417094a2d5c2498a8a80a3001418f800d022200f428a8319062601dc01c81cd138e29d43238051036e42c47e480750c8209445be41b7800a0c7c0068111007a0c6418980770072073453a86470a0606da088c1110a1200145c385068a1300140288509079a42c418686990d2e140c18989f28c8f1424281807720160eac53a869d0d320c6418b81110c8e2acc3f581b116721a6e47388e30aa6231a323cb6114ea191c5e3405180a22dc2346c4eb05ba426a329c2dd0cf1191e1dd868c8b2b28241984051815a0144002831f0d361a6434b8317061a2a54006824b12c617e454141e7905619e20dbc4a5036e2a2a02ac4a1024101460028ae300a2015454c81e7007a194c283c509079a2d8453a85070b29079e18c831300ee07342848503075629d434c86971fa6191c2528b7d04a22b7c0f3907e84a31a7434c8251146a280c5684a358d3a1a6452b855314aa03d451d4251950a28d407a8a4483cf105c56f41b7977e124c5be405584a201545ea81118ca6001202ac055178d015e1fb84a480ab00e418c830d03ce14241e6803b15c601545238b6102862df202ac3bb16c1014657181b714ea001403b85090a060c64189830d15322bac4e381112156044c02b8055094a194c1e681e716fa0d141fb907f178e29ec52d805116c5296e52e8a7f14b5044634c869706260c3432381110525296e34e8a5d1521014634c814300a2154c52d4aeb9532001418f8aeb001a2bbe34c86970a22190a575c005063e0034574c6990d2e0c4c18685110c8a045414949f3894a27ca571c0ad061a05740b0803d000a0c7c54c800d0d321a5c55dc5110c86046c3224ab380ee142428183ab21ae0e9254cc25117a92a5653a8005063e1a7434d8697062e0c3400687eb049617e454188ef0aa6257a549c6591513209c53bc6f702511fae03b8aba836f1424281807714ea1fac1d5805d0a12140c03b8a750fd60eac0db8a770aa6001418f869712122aca3f5ca890fd52a2e34e869915322a2c54a855115252a660dc869d0d323f1c5714a0982d61d82405c26508ea181c38ac59d0d72202a35ac16d0e2909468058077178a094435a8fe91795094600286b51fbe2f0c128853f0d361a643288bd10c0628243e38ff50f861f44292919700ee1a6c34c8319062607245c8817115311ad65e185030c4a128c3128319062e0c4c186829503621ad2002d00b000a2f0a573c239041d2b9601991d695c71a7434c8b0495bf0c6418b8313061a2b7c1c78b5507162b7e03b8be3071a2d6256ecff102f51c1e0b580190e0e05ea56dc49307e52b5601b838295a700641964acf900e1eda566cff515931ce41074abf8076434a555cff102f92a7e10a8a8d825e02aa544c1b70aa229da543c12f0241280e2aa855315a91dbe20c83f88d1b14241c28539079a1a7401a90b50b361a3232ac539146d165603b85090a060c6418981cd07562d4c1c78a89178d141e1dd8bc6800b29d432a80050d2e1a742ca81d30a72145c18c831706260c3482a8fc114b100165dc850714ea14e412883b106660e143b78005160527f61c78b528cab14241e48a7504a22ee434e8bc70b360edc575450784a229d4284850300ee0e94501807706320c4c28381c9150d151e21390808a0f1a7434c8ae70aa62ba2128c69d0d2e151c128865513fa15142c8858f03a60ec428b8bb90d361a6434b850706320c5c189830d0c8619141498b4b20aa128418e902f08ae3f544f4851484a309445ea865313f929f601b853921d527f65e38a750a8e1a6c34e859b13fa14e43e387c30a423efc59e49b1847a4382329c69d0d2e151453e858e8a8f26c428c85470a3e09445ea84850d321a5c323851706260c341498653063e14241a38a7d215e0f3253ec69d0d2e0c6418683c70a8a07842c84a63978a2e440df8b5293e70a4c32349c78a060c4c01c803d027d26c62a384850a2e146428f86530d321a5c189830d0caa191c321850f052601dc2848503136242241d549b186662d2a4b5c02b00191a364e38a368cab09445ea46538d3a0c6418b81b111c5151e53a853914c6146428b85471fea1434806878706f60ec432983471695194e84083ff07e6105c5df454780ee1a74284850302de00144d88381074a42043c283ff201a0fcc20b8bd884a301dc34e868d0a12140c312896b036e29d429b85470c52189c32986550ca2094453e847113e60e9458589b115a212a42868115023603cc3c38a3b14aa13ac0b287c906f600c41eb8ba693e742045468bcb0d3a27cc7fa900d07fe0c8c5ff8a9f08560fbc5df4a9f836e1a7434d8697164a177c2fb83f316192a36312850309462ffc5e54a7d80ee1a7434d85090a062c9c58884a322b20e92128c38504a229d2501c38b1765151e4b586250d3a1a642818313061a151c2518b2914fa280a539c165055a011c5d34a0782961af427e45478d321a744b5862506260c342a38a03852a2b7a2a3c0770d321a744b58a031402145431285470a0629f459484a9140e0d1c1e38a8c940f1a7434c8a0123420c641868afa92d729cc03b8bc50a3219442a8896b0c52189c5e5862506260c3414a862500ee1a6c284850315a6281c1d28bff094525ae31280770a12140c189830d0fd60e945e58bff052a) (ReplayFast.packedGroup 6 0x17e2925c4930701492610f801907e21abc3cb8ff11fc205f42ab89daa48f2de406d524582d61f3c00c9238a48714f469e524188960d2291fc42908fe028a91ed2390f422c6291dc0e9005148e601b8006a46f087c8cc5235888e48ce20683f8a463034c054522f88f602a2916c42b07f148ae3b68340a453034c012522796920cba912c32f218a0d02911d07501793f9624980371fc948861b783f295cf087c573521f889e0fe290ec7750ed23f0290dc17b0b7e149290cc18f242f087c0bd520f8a7215361c585948a97485c2a583310ed61d9c38887d10a9a05f22a5c54f0a9605f490785c8a42f00640b58ff50f9e16543e887110b92155c0be5215a0561f3a909c019154d48461b6837123f5483e3e8870ca41b08b4215903e95db0d44576520b892214fc8075209845a17ea903c42b045a18042fd52058c2217da901c21f1a7d480614384952191192614384950c9147fe23d8344a3fb07fc0f051fb8f3a0fca0d2c257034942a601a90a8a203059c8804b5780262d5a566c16f159926c60b789b0a1d700dc87551db88de476a852c167214942ce0b790b2977f00d45df4fef82d63fba3d7c5410f5d1a360b1868c94e712fc53951318a7244c255ec167157925a63498968959f059c567509787ae425a8f2c16f205d165600c85949fa305ac7e85113806a444a532c69314c9297e1588a5e9043059c41051e183e24782320c2b50c81012e007804a948f0abc52347fd8d221ff28eec27723c92f1e23a91dc836b13045e341b3836a0c540d94f658a8a3d925c8c47517211a662a086988de315043784a7b806e29ea3e9c4c10fa51ed613b87b48ebf0b9c3af509b85d2426a8fcc2f10d0d47de1788160938f09e44e34a5d88f22972501c3e914052c2e1728b0a941313445044bf989aa2fe28fac3e3012947ce2d0852aa3e30d4456951ef877a075c57951ed86160c5412551eb88760d028f4c4710a32181a8f3c1f903c1479623e87b4a3c707c42ce51e18af616726afcd5f076e35b28efc0d9048a1d1436e46418c820a528eec2650c0d476e06d84090f461b7a8ebc6e101b1473e22a8348a3731614344519f8dc2035a8cbcff903051abe10f86af07e145b61d886a8a2d715042d08590a2cb19cc2f651558c1614a2852c26508ea42928a9c6f7166144de53b83048ca713ac3295133900a1822897c6e301ad44163db87ab087d2b3e349826508ea2b3c3035101815e096489b814ea1cf40ac3bb833ea1cb132c5b88298a1c3131487450d382ce058c21b80b8a18f08e405b50b582ca058c8cf4ba38dce040a5a3c35122652cee5d18b47031e2cea5d1c18d03422e8a1cac01500320e52858c4c9027d426e063815ca12f119427084fca12700a404b505584060262818c47f085140be01980068843106c2108298a05705b4003454d8a9a1722809c143016d402e16181f9038d402637381089ffb150c32f864a9fd30f842da4af580262bd27f1c78907053f7e39b879b04220fcc10a8fd587fe02aa7e9c1cb11e93f2601b83b7227a3f8c53d4fc787be1a5c1fe8a8b07f53f061968369067d3efe20590809f7714d43e24fb987e640c431a4fb5859e0a343a7814c8d4b1a943cc4f658cfa163a7b1c1870a5d3006815817897ff08540514be3a1ce08425eec60b0ba92f66094814b0df61bba5eac0d717a31b845fd4bcb89d60b740a64bc7856219625e2c60b0a5d2f0e8b6821295972b2c3b64b5786c2180c1978b570a49015e2618056839f12541fa41cb83960c440e74bbf87722aa25dcc53d23712ece18f858507c20f225d6c2ed0b0e1a2a5d3c38707121eda5c8c2650c092df624a83f296e311dc1a44b63a0260cba5b0c2eb0bea1a2a5acc2bf17b92d5e3b487d496ab0fa42da4b538cbe19125a5c43707e12cf6097811e964b2c941dd83b91ec92ce6178815e965f0ffc0544b2d898e19b2594c3e301312c9e2de8dc0964b35341db8d46962b05bc0b68eb896230d441964b0d880a2a92585c63f0d0d2c1617791ce96070bac3434aff8b1e165c57ec1ff0b6d2bee135824a95f33d8c1a98f58875b1cac3a643a9875a14041d44af78bf217fc23c862295eb0d4c1964af184de02a2571c49115c52bbe1a8832e95d711dc0544ae987760e0a571c38320920fd256fc7650f0642e2568c2e9018e0582559c201056a0942552c3311533404c1f94a95886e407a548c0bf06861b6c3bb4a8b88ee0a62542c67d0bed2a0e11680cc94ff0b8c08d815c94f714fc24b838294eb05b411c8aa494c7163c039859094bb17cc8b24a5b88f2188252bc47707ee116a52ac45307f1069639290d1046a0692523c4c1008e155c522c12b1462196a51dc2610b7a181251ac2eb0bea1a1a504c2c30aca19b2501c20b013127f609c80a293e711541a249c78902188a3f5c3a106651ebe2d085290b9a15a2378c5a10d321a76177858e8d3316842c94697898a132c1fd464780c2080c04b450b89fe04ec20985098156029413880f0800b00148724507800a4412281c005225d0c6e002916a863300148aa4317800a4402189c005212d0c3600287ae853700148494299800a142a128c0050635073614c8307053506de016902682231da43fb40778b920fcc80887f680eb30040bd40518a3605ea002ca9914ea01dc18c83130c8e00140048aef03922ba40308a6313fa23d2002c64714ea)))) (q (q (ReplayFast.packedGroup 6 0x2a662488a98a78b0f949e1c2090b652a6654c916ea78310d41f843298eea4044952832916954efe192833b06f94ef601b849321654eee37d814ea5c7005c97153458c16174a40bc739102e4d1410853b9816a073a9a2d3450c694ede1c687c8a70f124c01b900f270e1f229dac65f0acd4c369869026a76714f429f8e56a763124c56a53afa00a34428c0c4930f421e248c08ad4a75b0c2c34553ab8a7a36d29d4c53d1e094e9e2d0852ca74b206c31b53a3830e14b29d0c53d1e5d4c3621c930ca73f09a4126539d85e21a2a986c6d920224c329cdc28717854e660149397840e06c29cac439047a05bc35590b30dae1ce405f80ff2349459629d9164a72716642c0516d8a7a45b29c8c16f14ea2f0c80b86a12166064c0cb828304fe0d6c9c7c43326c94d2e32f934b1ff94e3632f85d8a71708ec8025371a6e24cc29c4c1d30d3145b6286901122d94e1e1958aa6a2db2c64249803722d94e16765853b1d894e0e29f8f34a7030a1c79a537f880a4df60b791faa6f714fc7a3514589264514925537988ea20825e1c16f17854dde1438f46a62f1b9c39c9316a54300d495050ef82de001c859878921dd4dd63d38440a2db10ac8b68344a6e710148075371806a001a55acab502f14dbe101929097bf2f7c302536d9b3e08f4764536b8422083c1438dbb04723b2a702c23d1c094da611c823d1dd14c369869140a6c700cc0a193630d554d9e21c823d02de3fd45b686d7201a450407f83f4a5b3005c96c5365880610043ae53638dae02fa8b2cff50ffe45929b0c439200e46929afc0351a494d7681e814f26b71af441b53598c16175a09bc1370c8d4d5e30585f6a6ab0e2c9255353892e0e029a8c42b219d4d3e1e38346a69b0bac12553098bf64c242fb534b8c864d26172868aa58f05b49634e059b1608e470253458c9e4d129a3c2871d014d1610a85d88ecb124c01b853907161d929a1c455219d1ab60b5818f0d594d06177858d0d114ade1c981bf256d4cfe34485fea67b05b480b51098472442299dc1d700d54ce60448250978708e45e147e78c0e1f9c1b243a387360e8a99bc53d0f9d4cd61c5853921811ab63568c02a6670f0c14c531b8a720e2c0b5931aa1831e1c86053319a4a0f1c76252d3a5a6084a910c0010ed240449108330a65f0c2c0e4532d806e384a3b2c76506614cae29e83bb0d514ca629e8f40a64f14f4286532594621f4a053c0d3014d4c8e38d8182a643196451887e8a63f1a242fc531d803239ba98dc019229d4c662499018a62f042405a8212a62b0b9c0f0506ba0d60fca8bdc7a122f54c4e808917aa62308e4802530f850e3ca2986c0fd07e94c2e2fd930985d61a22983c23d22c9428629c90a09f9b00dc24985391f99492e01b924aa60b129432650a1871642827f1c037077240bc7f1530384da188a980c2e302b93f760c78fdca5ff0ee489a8b16a5fb10dc553850d0eea404495392fb86ea0fd297ccdbb1b6a40fc6dc52f78d2a1a4c29052f586e60fd289cd13904254bce0a18066a5e313848824b79978e2de406c52ef86a24a92850c03709264284976c40515b54bae8f283b90f1242e2974c789177145d61d89174a5cf19f432652a9837e4aa2600c18f18022662972c40516954b8e01780068f3b05bc3ce52e19972005c738501b886e101480d92a4a5bf081c8fa4ff39fe6084296ecbf310514b6e7db81a70e4a1fba577c40515dd4b660179026a5af3b0c0df8cbe9ff32b9c7fc92c2a5ab1b3c03352d382121bac39d52d1887608f454846d1877a075c36852cf81a602da966c27d16d91d863b08b10a5970634964cab502f52d261a98b48a58f00cc55352c58a6e2a6a961c18f258544e689c8734a58708e40c1434b8696276a960c0b9017e096406d52bf84761c1280ec437203a4a925a4cb4915e94af60098c46a5770d4462852b984de06c272ece890332397290dc1a1243549262029248a56f14347e587c50ed21f347f88ad30ab6147458450c98f32432483a80fb017d4ad62028e70a1e70a1c29b8fee90371cf440d4523a1e6148c569523d886e48f2959c353067d4ac620291fb892600dc8fd52af8a020f22956c351169247c2955c1fd04a14aa62ad851d02f14a9e21b83428d4b10dc3528b4aa3070e14552479d8f3a2d2a3b2d1830ec9148e2aa8522a54b10dc1a052a389fe11621d1c3a305314a8601b8d10a53f49443cb529d831e063460e529b825e029294cc5390ec14a5e08885c6a52b14042658646a5270fc469b5103a2060182948c2bb03914a3e115928d857a0292945c2730c4528fe29e8a3ea51309c423d80f0a50f049c0835275857a0aec93a8311012d4a16362870ea5070acc1155251803249425b1cb4b00260d4c5b1528184e2029293fc5391a7549f609d80a48e1705f42ae87cd0e15152e00c854aa4f74664803d00707e147568ea89daa4f30e8c09d8060a4ef1ddc1a0527587ce0182939c2df04a149c61848160a4df05ac909526d85d6165a935c67d0c8549a617685969a330cec6814d139a320edc68952679a6a0edc69e52658b4a163a931c2ed02c1498609d80aaa4bf07f404b525d87be0d1a564c17b15921c3292dc2ef0d11496635e880ea4af131c33441c3838a070c12852558ce217e2929c13b085148be23b922ea4a33fc47f087bd02f60cbc28f85c6a49f11ec014524d8cfa) (q (ReplayFast.packedGroup 6 0x406e82e850522ae0f842d683471d863af480d906b870a0ccc1c58ebaa0bb41741c2906b0a520ccc2d68ebb20df0e2c761506b8c2641741c2851106663aec1c5838d1d8632fc2d6856b0a5a080c04581aea0bb4174309906f1d7a0d1c1ef83e120d541be82e861320360f9c835ceb91cb63b1c10f8511126626cc11582bb057e15ac47a89b70aa63b0a82ed0131d7a406c294407580ea0cb280dc5a707c20f9476283b71349404e8c485288d5f3ae472d821f00321444202924922f641743578ec30e220e149f04fa79d8e16842d38ec306320a6476592570d2e19441c589b69dcb3c540eb8eba9cdb24944758553125139a60eb8f049cc304bc881470586a606343824bff806a4caa5e1c2d522012b6601a92fe8da305b4368468d8d1e1a3252fc69114bd293600c8a4c8e4714e4994472187b247820cac539236506460ca819120dd0c4e18980aa8c67107c14c45eb84e208aa195c0bd0656083a0b7c23902de3ee4195910e820b04bc051410181a62cba001c00302020d44249901c8203000c08081051d81064e18f8fd68007064c0098019188e064c00c8e5b032600642f580171972124c18f800101e602b40b782392632000c299853d0a7e39e473d8e8100fa34740a1863325a6101413e8e7d0cbe056c3228515114219f41274633828600041f987990f361e8483a86e70e7a404c081820f01a6049c5ff45eb8c66064e0c9872284ff130c0554193806e064c2f58193006e04040b78ad90d463cf47e192c31cfd064e390828704fa124c01b816f03263b2c9be84051d8e09fc8f2932b0f123b147e685450cfa2d4c761427f82de45b40cbd331068d064e390827f05060a1c2498037020205bc7dc923923f61a8c85a82150f120ffc2028fc31f9a2f0c9618a75032e064c1129071171e1d525e1cf3f1e764e3479b40a7824e029a5dbc2b505252c0632f8642956b13142b64723820205bc01b84930e420a0c13f8ebd1e3e2edc5da8fb914ea4e448fd93bd04ba064c1c3938e8e43124c01b816f277a1a9c98b86aa8e3f0d840d080228bd74e5476441a9831e2ad2082c1a901f9040608281010a2e06a4194c0191cb506a60098019086e08e4194871b0e763ef40c18213041e07bc13f825d03521c8c38f86e320e20894972901b0f320d3c9114101820a05bc91e40fd886e08e42f590c9020203f489c45eb847210dc0b786ab21664f545e1432b842a48c2082c105065617ac390823d0872004c00c80171cda2c62390c0191cfd17ae056824f07d6117c7938439047a256c4ac8ebd26ce14cc28a432b8bd60414195872095b310e40b7930d272a1cec8d28e61020241d43cc83f48e433b240b7937d006e48e41ff8fb917861e2410a82871f9a3d4c9c68f448bd7041428b8ad9080a39a400c80131cfe10e411e936107e20a0c13f87990f4241d47e187fb0e7a02f49e3820f04be396c2f685eb2276060c34781ef0e422c02734d37f15b139868a080fb27292b660828e7d00323d3c195c03727290416082832b0032398472d82391cd2124c11c8ad90cbe39e2734c38b0a724d548a2878507fe1ce48a5935895b34d145ee83ff042a2b62730c32b003239847348e5a9dc3428473c4e698472004c00c80171cd24bb4736c79920ea32e46238349085602fc0a1807d1a3939a600c8e7c9cc30cac319c0191ce50cae08280ad0656182c0b793bd23f610ac1ff85f70bf64d6433f843384ce092a195cee102de4ac47924219870e4d92082c6331dca3e9c10c810508662e641958e6c973345e458c432b84721e643d090751f861cf49e38213041e0a0c13f818304ba0caa219c493086508663198fa71dca4bb43cc87a120ea3f0c39e8e611cda08e49e38213041e0a0c13f82190657004c28b81831f7a07bc0d48b990e4104167a88493006e0a1c29f81050656492c3c286e90e72403408493b90425041629f8105240208e47344fa79dca124c01b937f1f4e4df41ff935920d608547dc8e6c9f4f3a8c7a84ee580323b868bc93bc9d4714fc87546339dc218ca730c4930a7e000a319c4931cc23a8c219c53f0c660ffc2194e619e4a4bb43d0873d1cc2084c14393ee9cc308e47304433850e10ca770c019006e3e9c7708493006e4df41ff9359042a3ee4772906b850e14fc2194fb982de44227d3c01926fd3b867d3939b1dc12df6202821f0b8e0fc4903820e917710ac90446498c162a12319c60b050e12545be86490f361e8410a88150e7a2f74109864f045a4954319481b828622ea219d359268a08543278211103618d2217c60b26b217ec2fb826726990416219842f02de12541438b7d0c923ee43cd87970f421a4415586e71fc21cf410980b525c641ac082800109820cc419783db14dd4fbe7728ea315ce3e9a9f6c38520b94e4e9c993e4a0cf197c83353eb8b4214a29f4c65f0ad14f9e96c873aa7cb3f0c9d18180a5bb4b7406b53e182fa193c9f053e383722aaa9f0c1b90ad9488e06d9222a18b431419853df886e4f741bb837915294f760b78aa906e642ca9edc50d24422a9a001c0030002403c19587c8a7b306b413d5247a48e18229ebc3511e794f5636b80ff017d432621b90c907e94f4e075829895970d4456592eea7a317642e982150c02083c54e85eaa79f1d2414653cd86a2063c3825007886a401c7fb53cb88ee17ea9e4c03119914f1e0b18167016d) (ReplayFast.packedGroup 6 0x9161c28ab51d7e3ae42158e5b0696100400c8b9b173a002436d87110e7a05f40bd8211041e07cc13e82a10596095c18287550dc61bdc3a58fa7048a0d6c6cf80031bf604940a092c1003a02e21adc187070a396c1ad87450342446c62b4745830e3b04296848f87ca0a621adce5b089611e475e852f23e23b02122cb9d17360b2c5fd88070ea61d143aa874b04fa100475c80510b7205a428887630ece1da43fd900d0a1a0fd43178ecb051a1934001848f0ce209149b285e706b618227d3c169126226541968b310ed221e4286809b0c5e213c146800301ad2ad6591805090272c64824924a8fef002454346af8c9a153e2488eca8a9709f4288864f0c56192c765435f89860a621aecdfb050e3b2a189c3f91d7e41fc72d908521f60e7465f81cb1d8606fc48088fb07da23f2028c0511cb63b1c75c821f0a9e3b042a589310d5e315c189834912763af41a98ebb21020ccc1ff84cb0fee3afc21b84351b3e3b241ae90ad0bfe17dc116860121f90d76840847f08fa14bc0668529041209a40d743138a96014475c8e5b1d8e087c55a8ebd0a063aec1ae8939080a3afc1fd844306250d763578c571d72396c763821f0a9624c40288ab51d7a0d1c2818ebb06be0d745ce800908ee0a6426784cd0996130c4398943126624f4158838d197e204c3238071113d2ad672d86af18ae3ae4763821f0a9624c4028835322291abe02886af1d76140c3578ebb21020ccc26583ff0a96014472d8ec71d72087c1a4893b1d7a1fdc75f8437086a367c7649139045a083c39987bd0b8e180487c47f79f7e0a62357c54b00a2396c7638eb9043e006435789390fee24ec55a8ebf07fa130c14c847f108e00a40c38ac9045a02cc89c8d9e956b1fdc1a48ebd0a963ae472d8ec7043e24ec00c84371b3e26f406e822d150700a40c38ac88fef3ae472d8ec7043e152c357893900320c8c288842b08ee1fdc75f842924920fc426684cb1d861e5c9f1856c8fef152c3578eb91cb63b1c10f893908ee014420982988d5f3ae472d8ec7043e152c498805107fe10141928ebf126602a434b93d28a97153c76080511cb63b1c75c821f221208ac18382bb057e1fdc75e83490a063aec35790c901ba03ac04f824b0a96101475f844f07f60c6c8ab936d1f4e4e14566454b9d72396c00c842b043e14444aa854b26da3b0c227856d27da3afa357c0510fee3af41a485031d7610ac2a78ec1221208ac1888ec7035e14bc23c861f089e1abc75f47f78a9e3b04884822b0622396c7638eb9043e2ad40d7852f0c02439475d908107fe027c20b85c71d7e1fdc3fc90110e7a2d2c1f8820f1b3e10ac54150e58a9e3b048848ab504560c440d7852f0c02396c62b8011057a3b1c75c821f06a6439405283ff252e0cba884c26f04e614ba872c54f1d823b1c138809f0456263c1888405035e3afc29783f908f2187c52a9288956b3b1c8728ab51d75439672d8eb9043e42041ff809f082e00a475f8187221205ec387870d20221ce41f8842b21c9442619983851cb605a40008015197e1fac03e8ec31a4a14e41dc8a36956b153c76080511cb63b1c75c821f0a220064864827101ba03ac04f822b06220aec15f91091fe21ef40bd81870a5e14b430085c7080a3afc1fd8fa705322ad42d951099d72367c0288e5b1d8e087c399879725ca3afc1fd831905324dac24e8dfaa193396c00c854f1d823b1c75c821f0a2200a40c3907b035a05ec115870f057a0afc3b480a507fe0cc41c2906b0ada3b0a2a7cec70a9e0d1c75e910921023aec1a8898f080a3afc1fc842b24563ae472d8ec7043e153c1a38ebd2212420475d83511262006480d85111fe23f840bd817d23e2061c0dc838520d64322884c54f068e3af480d851700a23ae472d8ec7043e44244988aef06a244562818ebaa037145c72d81b318ae0d640d088d095df24c449a833b1275153e0288e5b1d8e3ae410f854f15de3aec840833307fe132c80d87bd0b8e44543008ec921f317dc20e90aca0372bbc75d90810a9e406c75e83b10a2e3ae472d8ec7043e1ccc87c835918ae4424872893aa2730334887c47f0531439675c8e5b043e105c75f8437041e43946cf5109813e4406014820725712bbe2a7901b1d7a0ec4763835115de43e63b6833ea1cb08b44de4aef9cb6006475c821f1fc2494457783ff07f23afa2a7d01b1d7a0ec40288e5b1d8e3ae410f81690a2210ac2818ebb00320d44498833d0eda3f3c7f88fe10f7649443e3817b02fa47c490d81870372153c1c28c57219300a476182710ada42d615f822aa03701447638eb91cb60d2421590b51d7e406c75d908121ca0cca85ac5171d8e3ae4228844f049e4db47648603088618744b0501b843e101494f83f080a3406c76085051cb63b1c75c821f216a43241a38ebd21f20e141f283971d7600641a891f11262265c3b5928b0e2201444cd50f9a1920d1c75e90b51d72396c10f851106663aec00c8351130e262c1b483b7152e3b140dc85a30ad5432685a8e5b1d72087c28883df07c20ccc2b58ebb037200640be8a970e121c3c29e8fcf0ed23b141e08ebd06a23f0285acec31cb63ae410f81690a721f3c2868fcb0e221da43e690b507be0f841998ebb00320e2c196817b0a3a26ca85acec31cb60d1c8358ebd23e23aec1998399197e072c00a92a9037e23ca82ed29921f1))) (q (ReplayFast.packedGroup 6 0x159c189c3e9053109160288e5b06260d741ff8375084e106475d8ebf09223b2c12282150baa197c9078ec2848b1444122837500a20d7420c8ebf09223b2c75c8e5b084e3aec00c83130866175432580a104fa106c5f14433848a0dd4028835d08323afc2488ecb084e3aec2e8865f20de24ca20dce5b001214440dc80610ada4b5a1bac313048a26bc1ae851100a2109c75d838d071632fc76183751d96197c7fe85d50ada190c11382e503850dd6028835d08323afc1ff816924150d76189824500a241fc2e985d71d760afc1ba838d071632fc761865f06ba2f6c3fb82e305290d7612283fb1d7e014418985d320fe3aec1ba838b1d86197c765849106ba3ae21bace5b048a41fc75d8019062601442eb82150ba6193c1fd8ebf135e12442498ecb1bf6197c76185390e1606e40df8abf197d0dbe09d84d686bb37ec0e68a08862701441898b231d7d0c4e189842b048a0ccc75d86010a22014475c835d1d920dbc24884931d9637ec1ba83f107fe106c32f906f06f5106e2ec86430c960854338827d0bce2a74108437b80a2396c2e6865f151a3b0c65f81bf1fa50dd6288836f09223b2c1ae8ec9062610ac300805102d21e6480687fb1fea179c29c867116023b0a1b7c24506663aec28880510b7226bc4ca8325071a0e2c4eb8cbf1d86172c2b689f914be0164446435d862610ac72d824506663aec00c805102d2182c760835d07ea26543d0901106a24c9c75e9371068d0d76028860b1d820c4c2f78e5b048a0ccc75d851102d212442498ecb1bf6190c32f85cb0b9a3b0c29c92b7151a32fa189ce5b048a0ccc75d801900a205a41fe83491d7e3af41898ec90c163b041a88995130e0dbc1b68aa6862705a421a89e3132226ac192836d217509160288e5b02d20e1412283fd1d7e0c4c1ae837b1d9214dc20d829907be0d2421986311d7a172c21a908113c6270475d837306ea484a318c385048a0ff475f837b0a6e106c189829907ca18c42948ec094130a1c4bc4631870a09141fe8ebf06f614dc20d8ec906260a641f283491d7a10d44f489910a32279a20dc0510c5e18c4760841b019a039407388198a5e1d9e2948209035d18c620d80cd01ca0d2480d8ebc88371d9c0288eb9045a083c39d87690836175c133824d01c20ba4065441b80a2396c1ff841b156918be30d84810a9f0334065854b85d209321bdc051048a0dec2ff822d1d7214442a5864d0c86197c13e8ec30a722db22a5c051048a0dec2fb860f0c1617fc1ae83fd1d7e396c765849113f2172c2e68a09127a24040b888e1015206cc0d880dd23d90dee1ae8313048a0ff475f83850ce2152c2a786311d9618bc248853f1032278c3c3837b07620d1475e8fbf86762652318c0510cbe19f47618ec505320f941ef834922aa3af476083b70b362722317c4910c61153e12280510c1a17ec75c854b045a1d9c10787390a9e3b2c338862e8ecf014410a86af883e175a317c35d0e6e205431786318a7e18c2317c24507fa124475f454f80a2396c32f867d1d863f44762454b86ba0c4c12283fd1d7e01444f589f907da2774319843393d60f7c1a4899d086627321aec313048a014475c80090a22193c1ae827d0a96192c4f18ecb0d5e0a1c3148dfb13f604948fc8ab10c1a0a641ef8349132a2714219c33b1d790d76327824507fa3afc288835d0c96153c4bc435d8c9e14441ae8ecb0c860b94219864f06ba3b2c288864305ca0c4c12280510c5e1d9c7d3c24d04ce09b42ea476780a203343b384810db518be327835d1d9614443218313048a0e140288fa70c5e17ea7d3c0511d72396c11685f10426174c39d83ff0ed2109c55ac9db1d751d9e2ea809f0ba510ce12283fd1d7e014429b87670baa10cc2fd476786260144317c60d0db514de6cf8eb91d92093c9b6853686bb09141fe8ebf1d72002431281cd06ba048415b829505ca0b7c2ff80d11d924db46cf8537887225621aec6250626014428882e3052a0acc15a85d90baa11f41ae8ec3091e15a21aec3ff00a20d742138eba86bb14dc1c285951cb50c4e12280510b72002425684d30996134418985d906ba22344fc82b1045218bc2a483a9008204b437b88270cb2189435789790eab07343a2c29505c60482357ceb9001209f414381231bf518be26584d3048a0c4c75d835d09a227e444680510bb2085475c85b902d214443fe8a5f27ce084413e828721d23b2a1aece5b048a132c1898ebb0032014426885d9042a134c75c83fd1d7e0e142dc81690a2212442498ecb21d209f4108873b0e721da419883ed1fea22244f585390ff909161c2824509a6132c34b84d100a2174c2ec82151d723afc27f842b001214441ae827d04221cec80883f5163237ec09084911d96029432180c30bde116a1aec0510012144487481231d9637ec29f8812848b10ac1c280511d72396c55a8ebf048a08542a38ebb06960ffc2eb80ab0bb218bc3aa83a5074e1d147fe8bdb06ba1aba3aac1690a220f941ef858f068e3b1451f8ebc8e8b0e941d3865f025e0732357c5110d5e25e2317c4790bde0a6492e8456848b0144122835b8a8e3aea122ceb9156a3afc21580511cb605a400c82450f421f3c1fa835b02f61c3439c821104fa18bc7658ffd0a723b0a1adc18706b6315c01480eb0db70f9c14c435b830e014472d81a11d8214bc2968617091d) (q (ReplayFast.packedGroup 6 0x2dbc06e88470146287c006806d009e042c01f4117842a2ea4190816702ca058c11686eb0e6e2884050883914261b545b7800d018e045c08c91a7142a285c5e98b590c56286a510c22d17521bac39b8267042a470c0528bd3057a288436a8b6e944302948e1816702c62954510854b1079288609781330642059c0b1800d213e042c8558a2114462c8c315866b14491b560b381630da91cde10a816702c6037436a8b6e8dd708545d4816502c608b45bd86eb013e0fec2428737020600bc019901d969e406603e8b5c8e6f1b9c39b820e8dd72ea45bd82150642059c0b28163045a407441c8a132032426c107873b0dd6040c24283fca03b0c8405082bd07f61324858901d2136424280ec16702c620f480dc04f001940660178033169e3f5c5ae441188220fea54ec26b15392d0e1358b42a02705ac00c8351255a0cfc7e790e706e21f1a7bfc1f50e56070277ac2d9029938be13392729c073ff426184a497c71fec7e18fcf086a08ec88f918a82031b143b4802502020cba219c41907f24d64219845c8dab083c36a80b695db028c05484cf027d2ad621a92be953b11ec5a14a8180220634540817a951708e487e4a099412290e24984971efd282671c84911c5d26c64d88df9092237c24d8c49720e5205e77a84971c051fde3fb8eeb092e38023fbc4910926381a386c271019118be1a3845e8bcf16f45214537853e14da2a7c4d3027d14de12e8752883701c40ad437b81ba032a1bac20b01290d7610787351f9e47aa1adc2e703fe094219ec01902d62bb2122c5a10ad6159c16184cd0cd505a62a2926a80a301440b48419048a05a4261835d094506762618a8a82d30914242854f06b610ac0b48ebf07ea1e5c7f8819d0532131c20d419d848a12141ad842b02d23afc1fa87971fe206742a7837500a2396c1bd817b030e14bc296860b07c2067e1a3845682d3396c1ad90811d7600640ce8517048a10ac1ba848500a22e6c5ce8eb902d2067c6fd84a11d9614fc19e8ebd0f8e3fd43e78acd1f9e205c38882cb06820a040be817b06a607cc12b8756867b09140cf8dfb09423b2c29f854f06b6127414c819d08563ae4228844f2026367c76486011361067e122848500a23ae40798037033e3b2c254853f050e131c40b870d0835067e8408ebb033a153c122848500a205a42888319033e2d9c761419f8b5a197c2b485d90ace0e8c832852c833b091424280511d72067475f819f098e126c24e841b1d9637ec386853f050e205a0cfc35b033a3afc8408ebb1d8210ac1bd819f0e121c3c3868ff11f9e1da439c833d1d7a114429b433d82d20d4458887c506d20cf229bc35b21023aec21583751d72083c9b6844f223a3af20cfc54f06b60a641bd819d1d7e396c760837502f6061c0d08c570052067c06e845d085f0f8c1a3419f86f60d6c8408ebb085605a42278ebd06a22d1c1a0876d0eee3f8400383711621067672d8ec1048a0d6c215854f06ea12140288eb907d60fd43cb87a11fe21cf4107822d033a174c263837b02f6061c0d08c570052037422d85370bf106761ba8eb9048a12141ad842b07ea1e8439e820f04220b2c3cb8ff120220fac72d8ec10a9e01445cd8b9d02d210bc26385cd015209e431085dd0bde25141bd817d02f60a840ce819f0ea6128c41593270c4a19d21bdc37b1cb510be13e824506b6153c02885110bb209cc31085ef0c8a106c251437b80320dea20dc375048a396c84284c9098a3aec20d8fe686b70d6c1a48ebc86b70d6c1d883f91d7e09142428051085e179c8108ec88bcf182c9a285f7098e14de31c84a2885f28241ad83b107f23afc1228485152a367a1adc3f91d7e09142428051068a3af42f38d9f0a6e10bc760901d06a20d6a2f3c3f91d7e0d1475e8245090a179c1fa84351d9218bc1ba805115de1fdc1388ec10c164554297820901ba06ba2f3c3451d7a1e643fd83751d721e8439e8211041e08b406885e700a217ec3058a098fee3b022f3c3f91d7e09140288ec9086a282433891f90bce18e48bb4a0986ea24ec13e80510a2227bc2f089e90b9a27ac32286291d951fde31780dd203518be05283f90152014431785cd048a132475f84a3094a18e408785f7019614da317c54f048a0294264862f053118c64db8fd30aa626ca317c0510ba60d2475e83f91d7e02a4122848502d214442a38ebb0c5e00a41f3808b010a41942b68d25105a3b0a317c05118ae406c1a98ec11322182c21a8ec88a9f18bc23080510b723ae42a783f908861114223847b1d7a093c9b68547109225244b08ebb04ca0d441a992468a9f18bc1ba8245090a014472d8ebf0a9e10ac23d83f50a8e1e5c75d8ff1003205ec0c3852f00523b040d08c568a9f3afc0288433044e18bc2e984ff048a153c2fb85fb0c720bac253824b01c2029408780ca8a9f14dc070854e8c5f014423c860d0c5e0fe43184433a1fe175a1bac375048a014421984c30832128a219c3751d9614fc2198ebb042a0914242805102d2176426384a9151a32fc01893b68e1700c41c683808c6314dc75f44338a8e01421bac35d06ea0dee8408eba86eb0dd46fd8051042a0d742ec865f1d860914242816920310dd61918051042a0d742ec865f1d86175c54683a907160dea1aec245090a014472d851107fe130c2138419083e3aec75f8019154a0e148358ec30cbe) (ReplayFast.packedGroup 6 0x422e171908a98bf2dc41a4847908f6112c224890511e6210c12788ef18be00a49b8c20726db06c4137907ca6d74a6c0494c5f8366231c28f801d1713317c64e823b18fd2cde28b804f16762e240cc8b36a6cf098c28d8606a6cb002c0049040a6c70544065502d82420adc14a4c9b84723ef481680be98a3326c628821f18fd4b9e2a292e6a6c30ccc1ef8502a6ab0fe48e383fca69b0c8482d5337861e09bc576442f88ee115a20dc07107c6106c0af830706120c2c1748097085e26f2998c4910d514cae29c937a885f0f8c04b8095085e0f8c1e5442f81ba10bc09d80a3014a1094115532980b602924a9c95112a60032217c44b085e0a62993c3b923b12b8e01a83b915c54c8e81281809313261c4c48514a6332b1c85d505580ba415298bc331261b3f843e252ff8a7a124c3e452fd8a7a1aa2971c3b921714b6691e92a6a5af0edc53d52c1870a405a95fc5350a194ade21b8aa8a5630ffc80b4aab886e3faa3bfcaab0efd4aa61d88aa895c714fc571529f87fe476294cc7110f9d1b2e02486cb0d4d2d365a6814696eb00c429c8b74a52f1afc34f527788563faa38ec71d1f7949ce92a8180a4d70eec92bc53d276149567e186a2a4a3003c0db5247a01a3fd291ecfcf0f8d48e600c817a9fd73fac1fa5107a04e441a918c7391fe901a60348717030148ae008818d244b2c540bd522388ea48561328605225f44bc4065213831a0602908c51b0fd9482e00790269fd7001c3d04ab7800e49da529c38f1fd5292e5298ab70162292a529c0b3015e294a904c33f000e1dda903c1af0a5948061dc833e962b409c387479b962a1e6a0dbcb15036d2d9e58a8b66a0bb2c5482e4a3f962a28fa8fdcb1527b5459658a9164a3d72c5496c51e5962a48528f0cb15241546ce58a9386a3132c5498c517b962a4cda8bccb1526e545de58a936297ff2c545ff516d962a4c9a7f1cb151fc53f7658a8fdca29f2c5495b514b962a4bf23b0cb150ec13f6e58a8fda973f2c545cf502f962a40ba7f2cb151fc9450658a91faa2772c5491c5139962a48f25a3cb15168d44c658a9210954f2c545534bbf962a2efa807cb15201d3eee58a8fba8d532c543544655962a195285dcb1521751f2658a87c88ae72c542b9511f962a453a51bcb15146d447658a91308d472c54351469f962a1a7a353cb150d4d1aae58a86aa8f9f2c543e74ff5962a3fd23e2cb150f893f2e58a8fca8a1b2c5428647c7962a1f1a813cb15204d001e58a800695532c54554482d962a20b27f5cb151fd544561de8342a2172c54885510d814a08541ff8a4ca1ff048414946a1962a1a8280bcb15202d43f6070841f014943e620e8423053143a623e90fea1cb0d4491240cf88fe033a869c485164543263108a5b217f11f41fc50ab877a160a851c47b08fe0fe284fc207013141ce69783b71a5141be23b84cd053141ae2a18545228d412617480cd02b5406e15f866a9f3703340ae4ba38bf61a1a5a5c63b23f12a8e12a820d04451c961ef83a7075213442b444fb89f63e6c24b8e3a89f7124c2488e4286cb0cec1b2430386760efa17cc4fb06060be427a85770b3a2a8c33c410b8216057a0d3c1a70e4a203a426c84b109a0032541c2c1038d289617392aa94470f9c1d34a218406071a50fc8b311620032452c8a3114a003250ec2c100b22874280813e943b0164851454f80b6153a50dd0bf0c1120fe1f3805b09a60eaa1bac493020505b634485f681770fa41ba404f81762dbc06e822d02da013c1ff80a9175208545c68547175e0064541483b830e00a23cdc1b72645013e116883b175202ec5b780dd009e1cec107871b107e2e6c3cd8a1b171a059c0b1822d060e0ba40e38a1d02e2060a027c04f177620ec5e6901107e210ac21a8116907f02ec5b780dd107620fc1748a1b849a284e1348028907f059c0b28163107a20fc80d8a12942f0ba49cf483b82da02ec5b7822d048e092458a8ba901ba20ec219c08908662856114825090772e345a7801510760854114820f04a21cec0db808316b920ee06e80a30f3609441628bdd036200a23cdc0dd0e6f081c014471985821bae101825082db02ec5b7816d07fe037405480a504ce0af411546d597461e6a0b6cbc917521b540b6443393fa4ce20b6c0bb16de08b45d4804f177603745cd820f0e7640441f883f30856032c1168ba9041e1cd4367816702ca058c0b6883b10720034036802b16ba019c1d8834507722ed20b6c485045a2ea4107873902da10cc37590cd025e2d745a7802d0d5600545c646eb89262dea219c10d056e414a05dc04f177608b4219802b0dd602ec88693c6817702ec5d78017169e00ec5bd800317511bae0b68b9a82d705ac00c86a2817702ec5da90d320ea1e645638b4a8177059c0b19179017641d43cc8ac707e110ce1168b9b08662f245d493c720ea1cd45738b8c886708b49e390750e6a10cc10a820f175110ce5d4822d009e2eec9e390750f3210cc37583ff07e22d2c21581168dd7013c5dd822d278e41d439a821304fa02b483e824b05d204945bd80030a8e2eba219c48507ea10ac21b811786922ed2027c16702c608b45d48117009e1bac5b78b8d043e2f2420c83f9085602ec36b87191736093c961844f08662f02375c04f022e2ea406e80a908322f2436ac21f1719013e1168ba9022e0c840b381630daa))))) (q (q (q (ReplayFast.packedGroup 6 0x338e3288cd2995b1c1c1b784c70012018402188f5120e23ec5988cad064a23ca656cce30ca2339a598c38f11e91c1e288836f098e15b4021870711ea23ec47983251e251c1e288836f098e15b400480610086135c37980a504e208ac159829d06220c1c27f870712de25cc0238cf719c233746618bf5080a187c6778a55049632b411c89468e0f14046678047136e025404c86910e0e037407980f502ba22aa383c51113120594256800902521bd437c811f093a01c40a88347134a4a8c84b89aa8de7199c02180a504e208ac15984c706de0024288886f111a221443b84c5210a01842b6887d26f61e3437986f5093a1c1a3c6d08509361c1e7528cf719c2101467746f58f4a37ca379c87d1d4a33e41438cdc8ccf010c052827104560acc1888307098e0dbc28080090a2212141fd84d70c96048c3799279073a2824333888510ee1bd407f88690bb60572333c043090a0fec288827104560acc263864b09fe00243fb89b106de15a42a48311060e1c1c3c686f501ee199c452928b0c3e05742d080c301824cfa37acb310de91e3607c878d16631014707470793ba25cc598862b26491bce0048043014a09c411582b3090a048c28884c70c960c4418386f30e0e3aac4ee8c9512e53aae27f82710c3e144411582b3098e1214325804307f63aac4c080f91c1e386c1f6862d13d617bc5074eab89fe09c430f851104560acc26384850c96010c1fd8311060e002464a8eab01ee22940ae80dd018606bc4ba88cf07da26c43fb818d18d93aae70d8627130a385c2f7865112ea0fb47224c9581f23dfa383c009090a048c288864b07f60294449888510ee18ac70d80ff10d2057406e80c3035e222443683ed1dd63aac0c68c948de7002402180a504e208ac15984850246131c38386f31122224c2dd88848de7010c26382b317ea1444242864b07f60a74188830706de14040b280f916621bcc37b88071efe241c50589dd0d2611b470d862d141e1a1c2ee8e0f07da27ac51a896304b60b2c182860703ea145c2db8a009eff18ac70d4bf5930225fc2dd89728e0f010c052827104560acc2638311060e1c1a3c6c0f91c2d1c1e00484850246144432583fb014a26c43fb86f50cce224c43b862b1ea1199e00480f701f222940ae80dd018603040d786668deb39242488e588ccf26044bf897312ea251c46783ed04b6063c3fa44c780860afc26a84c7250208aa263c4c70012134402183fb09aa0dbc10a84ad0b72173433386610f1a1bd4383812105c6048a383d32b0012018483f81cd13621fdc5048bf50f4a3dfc38388789eff0ab407c896f12fe25cc023846d1efe04b25fad27d10dd1c1e442832510f91bd602184c707f6134483f8661095a0dbc15f84d50b7217343338227014a1e340048295024628243fb89b104a207ac9958061042a1bd44378891110a21dc3d2869308da0a8407f870710d2057406080c310ea22242fd825b05960fb42f18bf517f51bd637a927d91f62414478846d16623dfe38386f28deb1bd407c87a5996606fc7094707900e1e9438346f5855a25bc4bf8973008e11b409686f30dea201c3d288cf041225f42aa8f7e8f4b098c0c786088f1b24044fb89d7135e2234156846d008e04b437987a508120c944ca436f8f1a0dbc26884d50cce4e423c6c2bb0086418418a827124fa071a1b7c2bb00861e34242938706de49229c3c2bb09fe080c948936f8746071a83dc51d192d1e369b7878d09a61314446478d8576010c2dc907b095a492409d938f110a21f42a4878d10f14dbe15d80430b7241ec256812726de27e44ee84c5136e49249c78549133a1e3623583250fb210243d2878ca493144492481caa6df41ec52f854926dd41ee15d804114411ade26c83ed08c61adc3db40438a22132c266938720f6010402181cb057649262b38205038d41ee924842520f54e5600d80d8a493133c265854924924e469c781caa0f7027c2619161099e1334265851100124e442b685670576418483d830904a609cc133939527724e6c42e88630fd21bdc41387d30c4a18ac14a884ca77327dc50587e90dee209c3e986250c560a544bf539b8a0212b4004851108ea4e6c4db89f911ce4ee4321864b052604841b393b713994ee64fc8009052a048c4c089b10fee0a8c0c68ab8a73712b400482b10fd22ae437986f70dc2209c06b87d3015a189414a812302ba4e6c4ae80af11714e6e312862b13621fdc0c688cea72b140425680090a222234449887d107221b444893952736208c32d82a510ee0a4c14a81210c860d9c44093b780e216141e6539b88ea1b8406d801d10f14e56312862b052a21da9c8c4cf0996333c9c7c00926de01829c3c50121f1010e02184cb11ea492428884cd0ada3a92924c4cf0086132c47a800900c2140487c838f06970e2c66340438012133c2658061098613341ff82150a0212b421290f90826027c1a5937b2492010c02280510a724792924ccb9055a01446658cc7198a334c1c58a4d249221440c5818d08d22ae21a5c5110ada0024030834b10fa4e166678ea5871a3c4a74ac38d1d290d2e288856d0012018410a82ad270a333c02389af10a20d2c752849309224c94094434b808e0ab40288f131e5a2934249818b031a0d2c23486baa70b26dc9bfc047199d4df63158f46a6f7224c2ab887ca6e72cc409488f101e6) (q (ReplayFast.packedGroup 6 0x10c33385d304e616e4280822914be15242a98b3112f2228c07b8ce78922383a598c0090c5618a44fa88b913f603d410582510b660bbc2c2892300f627140328d109463197402284c50432131c02186670ba609cc2dc822914be154c598862b0c5227d451889fa96631bcc02284c509ae131c02186670ba609cc4bc897d0c4e2614518c2f11203082c128465d84320abc33385b9095a4c8210cc045098a1bcc33385b9098e0dbc483865d04311c1e51881b489af002426b465d86de131c48386f310de0ac402284c51202199c2dc84ad0012144431290e10c8606d415982e5104e0a4c37b937302410866004821911e2135e159875484332404437862b036a454c4134045898e0dbc021851120fe15b402288f504322cc47524363871a3d6a10cc36f098e0114379804311ea14442b6800900c241fc10c428586760d8a022c51106de131c2b680090de60184021907f008a224c4db804704330d2c66741bd871632ea022c2190a220dbc263856d00121bcc03086670b72085425682af19de21f44b784d7037a19746678f47105201140b282af0d22014473c8f0303760a1437ad0d1031608bc56441bd89ae0864677896f0de612b402184c70cce00241b780610a2215b438382af0d22174c2808553136606f40df8e6f1d02082c05d82870b6e37ac305811f02aa1a1a0dec96f19ae339c43e81650012014465c8cc5037a0a1c3d2812b023e1bdc8fc83050be208bc4a644d7843233bc4b786f310fa12b402184c70cce16e4004836f00c214442b684d70e0e0abc83f86250936127c0da881d104e1cb437b86f50f1a04b237ad32d0dea03d44558b3900c601bc48a81ed059a3cb497f81d899df155c02184c70de600241b780610a22338e2b6907f27091c1e2888645093a155c7a3870726fe225a383c5570c524dfc43b449d92de26ec3148f4719ae06fc74042198a220dbc263856d00121bcc030804309ae41fc1598707039a0a5424e811b05920b9416f82e119c633e4449888510fa225c43a886910e24dec34882af09d6058c0f68ea519c233746618cef045e086267ccce305661c1c14a82e50616131c02186f309ae073408d80f30cce00241b780610b72140425682ad02521bbc37d8eab1dd6283c67c88c09dd7155c3fe4eab937622ac67ccbcb00c60252671c2b30e0e0a5416f82e506160b2426380430de6135c0e6811b093a03cc33385d30a220dbc2b685b90a0213fc25688f5120e21bc477890911360ac43fe84eb0aa22f6448180ad016a16dc47e860b08b51c1e159851106de131c2b680430de6135c33385b90a02189431f849f05260c2c17182e10e0e241c4378909113623ac0da881d1056194c2b885790b66240a383c2b3098e010c37984d7093e0a4c170830b0592414c24d8625014a14441b7856d0012018483f85010e0e1e34752887d136e253448a8165055a1f4c34881ed1052434404c8257004e23523c6c1bf1cea39c48c48dea8e0f0acc26380430de6135c24f829305c60c2c164863f0c4a199c288836f0ada002403085b90a0212b4667937b055a04b437786f71056209c38381b5136d1c1e2aa85571402283c46085b309d615c433c46f3898e010c1b782150a220af426984c9026604ec3798293039a0b9432146f38a2215b483f864b0de625e4478896f1d561bd4752849719f11bce1fd85110ada41fc37989071dd61c1a379c5110ada4cac1fd907f0f1a1c1c3798ea526fa26ba3c6c3fb20fe24044d890231411199e263836f008612b42888667057a134c26481330276026c115856d07f60c24129827304de0a4c325878d120e240442188fb11e2241446387f7136218ac23782a50b76208e0c791328f1b144432583fb20fe338c3838eeb0f1a1bcc4118ea50dc226a44d7885111aa1fdc4d8846f031a036a775c9b713f23a940df89b08e0f333c66b8707136e27e41c58a088e0f155c3834ce3a0fe25bc7558bf51d4a33da3c6c2a119c61bcc752865b0e0f18ac4d746f3837e155c4d889ae8ccf131c1b780430a0212b40048511014a09c4115830706220a7415986f302ca199c3258645098a01842b68707120e27744db8981008e1e3409685550dee28042d985870cfa24a412681ed059a258c0288b51198a08bc182470780120dbc2888043014a09c411582b3098e199c32584c500c2127c379829d06220c1c28084ad0e0e209c37b87e902523dfc023896f01ea026477588aa9eff140447880f50132226c775c0dd02b91c1e288836f098e010c052827104560acc333864b098a15b432286250de60c4428084ff0fa606d477588f511f615442dd8903120a1c1c2d94eeb8a0213fc2ab8553135226cc2dd85b3136a1c1e33e861e8ccf1bcc3338043014a09c411582b3053a0c4418384c706de0024383908521f627e409189011dd625e2671cccf19c6335a383c6f302ca199c02180a504e208ac159829d06220c1c263836f09fe12b400487070d2e13144fc81231202275c4bc86911dd601041d1812d0df23dfc45c80f51c1e386c70b84050ca238ca7bfc4ad02ba057c03880c3138a278c84b89949dd71a446f9c1650a0212b404c80dd004e092c0ae88e112ba22e40f982cb04ae32b607a91368e0f1bcc263836f001201843838cad1be6011c0df89b71cfa19447404df39be6335a755c9810aae25ba6f9cce3069626da673c2851989) (ReplayFast.packedGroup 6 0xa1c6f5413b808604ec09e427f9d160e2c741413d8086176402285111cfa13540558133027a134c2648deb249241fc1fd856d1ce23b8473a4221808a010c379822109a6133c499907f071639c2110c043015609fc02184c304421a5a141ce8f268e37e2110c043099e21cc26584c3128614441108549050615b2110c043099e21cc2658933008a00240c588ed00c2155c0238cbc83170ad41b740f980121444091864b136101160c580f9008a152402184d1099a176c499907f039623b40df834a831703e40218221031624ca110c04301f2250c02285490aa2155c49f88ed040a072c0e482c1056a1a5c26184d481f303e40228043043e09fc11087650bb213543aa8cd28ecb09fc11080f90436087c0228501095a0ffc26790f9084a104c78b8f3100320e2c54c8765136e2a4c43e44d58086498213fc043099a04ee26a80aa81f301142a480430276088449980f9071e23b466285570bb6250a110c0430317134c0c540f98a92072c02189330bb6250c2a8893f040a072416082b504fe24bc43989430012144449e81230c9603e43158e2a82770114110813b198a1d562a481bf071e3f4a09dc221008a152409d85db8012135403082c306dd0886268813b808a010c11085d9015604ec269907f232a26dc4d485c11e0d153600c916e86df080c0e4422187fe011428090f90a72153477d404580861404004851100a21bcc3aa84cb099a133c261842521f2104c0518045043e3c0c77d8eff0ace15b41028221092612447048f0b0246048418b866704ea03a43238c6700e2063446b836711a90886288856d0ace0814110821f00a222344fc89af0b7a0e344fb8cc523ba09e40e288e120ae06241b740459e2e3cc40228f51092226bc1c687a4808b14447a1856d0ace0814028864b0c860ad433382e50bb6094414980e901e631d40c680448f4b223452f89f88eab1bcc0218511015604ec09e84d309aa49242ec856d1e06087c7a146f38086144437980ab027604f426984d52492338c49946f38086002428884cb099a133c261893310e61a5c14188ed0ada01849bf4697927a21cc4a180090a2224bc325812319290a0e28882b5091a190c17282828ccf0ad40e345db84ea002403082010ac3009c0d744d784c21f042de8a1a898f0b0c2b0820503910a0e14980f305051236004875486df0b243f841f983f2078a141c0431266250c15884ad0c4a0a3c52387d311da209c92486f7008204aa10cd3151245062e26580aa808b239c3fe886c8087123414180450a22199c0c590e10566131c02185d304e6131432182e504a209f41b782150432176c2b48ccf1e0643ec1088f13040e022426b45db808a1444333818b21c20acc26380430ba609cc262864305ca240210cc0450086152410c908107510866028848d00861bcc26386670ba609cc02285110316438415980a501a6131432182e504a209f410c821521f6082c10380890cba063463385db04211976473855311c5176e02887350d82135c634818d0022007a26bc7331fe2014491c818d031e14b4637448d8506011428886670316438413e821509fe32e473783a31cf2084429c92308507010c37984c70cce174c13980450a22062c87082b3098a190c1728251052609f410c869706de085405280d30012048402882831cde39d410887350e7641d424682391b1e054406e8d1d24a2311a246c14101a602dc6c780c3018225644ae83ed12a90a0e02880090242050400a81bf05063c0c10887350e7641d40db8d3b02a2431c6d942838a22082c2b4418b8432011426286f3098e010c33385d304e6002428884d70246123402085db0d220abc0c5888505061974315888d0f4a0a1c07a8e6f117206fc0528b3905e201c40378f030d1237cc518c5a50b251e9602284c50bb60a0c32e862b0de62234246800909ae048c10c86670b721e942a487fc8f4b010437a465d85061bcc02284c509ae12342ed818b110a00240918697098e010c33385d312f221dc32e8ce68deb1e946f5465d92f20104004851101ee229459c91f905e201bc03885ef0be2057434485931f36037450142838de6011426284d70012048c34b8e1b0cba12b410c85db055e199c2dc8659105200243798045098a135c091848d1c361a4410a805117a63c2c7408283002a06ec37a48858012048c44b89fb192a26120c5c5db0de6011426284d7031618a43138978831708642ed82af0d22123400486f3008a131426b81230d2e131c02186670ba609cc2dc836f095a196440e88291056386c0c5865d966225e20c5c5d30a220b440288bd31e163a0479a81bb037e19748688f47031615a447086ef8a4e4e5a32ec2d109ba03e433b888504760fb49e845db80121bcc02284c509ae048c2638893130227e407c85db141e18b470d45db898e010c4ee8045098a27e400486f309ae048c34b8981112603e470783ed13d6123402086670ba6140427f85ef146a1a1c8fc845b0616176c064448d80121bcc02284c509ae048c10c8697098e010c33385d309fe12b432e889313ba26044fc82ad01f204ac7078a310dde12341f6862d0df627ac50785ef08b61a1c8fc80ad0592052c460465d8cba1bcc02284c509ae1a5c43b888d0c5628c4598c4931e6928c600486f3008a131426b81231c35197632e8a3100121bcc02284c509ae048c10c8697098e))) (q (ReplayFast.packedGroup 6 0x35c26e8f190dc22e9a1d9c3471e4e39fc1b683b3077200d4567842b22260e141998f1900322aa2567c3471e4e0ecc1dc85db13163d2c50d8765019a010c07089bd053231dc1a983591e323cf42a38a998b4e455a3b2c5db1cfe014417480c1049a09a446b80290ec9286e28880cb09a603442cb876784d61a66175824c8bb73c243b3805087673d2c78480511a822e841d986990bb61d9e1278db90472254234cc98b0d32074c02883471e4e39fc2158a99264602143b2c18d18ed0ece6a08ba11e961a640e983471e4e14441d983b50eca1d9c1f38a1b010a020478c8c7719aa0d4c1c689888ecf10ac34c81d300a20d1c7938e7f00860a643b38f1908f611e454c884f13360d043b687771fc21acc569899907122b3a54cce7f068e3c9c3b38f1900860a641a98a9918ee3d141d2807d0eaa33523b2c3471e4e3c243b28050974335047a5806f0d31286e28280511e4e39fc840833307320e5c1f28cd503963d1400a81bf11e6300419d8f3d11fa455c20a84568d330d1c7938043001214442cb859300f647e434083e91742286c4c587671e320d4479e86991e8a0e941c589a49743010c14c83471e1239fc21585031e32006455b8f3308be4ef40a88e18956f11dc22391c302b9286e021829924663c240288f3314362adc01b8e1902a2093c6dc823912b12ade73f836d24de4c6478c4a1b9e660d1c7938043067610dc6dc8151094a38643e0c49313291d962ed824f1b7208e4379c95906762522378c0510012245c03d81d71a811a5e0288e7f17424c8c2cc8187031e14b479e436d80a214f47a586f31cfe14e47a287650d2e0db4242853f1ea6010c28886f10532168c2c785930c72074c2b38569070a0e8c0dc8cd5180200c479e837d27ca1e02378c3471e4e262c28287671e320d443e08f3d0d32168437890830a591bce34b836d0a723d1429e8f4b0a7e3d4c50d83390de62adc28283cb0f822f4e3b38f188f83010c288832306a20d4c79e8c770b4201f45318a230f812ade02185110532168c1ef85670666197c78c915727ad2a6628284790a064fac9eb8f18943739fc29c8f450eca14f47a58f0900a23c9c1a48885078e10ac23b844b1a8236e401a816e8d2f0ec434b83471e4d1f0631c85668d2f0ddc1b483b106da121429c8f450a7a3d2c29f8f531e1239fc02183b91a821d9434b8f3327be42cc6dc842b0bb6054425246978a221a5c18c85a30b1e18e43d2c3e70acd1a5e73f87650d2e0ffc20590171e311a5e73f876507f2420421584791e322adc9f593d686db14e47a286971e661e943e08f2706da0ddc50d4a93849a291613380a894373c2473f89950eca0cec85947c18f4a1a5c79985391e8a14f47a5853f1ea61f04442c0430ffb0d1c3f8c3c105311f065b889d721023c642028f4f0cbe174c23c83488f4b1a5c79985391e8a14f47a5804306e60de41b68f2722c60a641a48f091cfe0144215847708961d940b78db88d2f14f47a58e7f07f60ff423b869708561e941b983790f822aa479347c19e1201440218451049e36e414c8239078225423d2c3fd1e1201443d28f2708a2093c6dc823912b91e968198f190f4a0da41bb8e7f07f61a5c95847a58a7e3d4c1fe83fb08ee14e47a2853d1e96010c28886f3138a3f1c14c83330b463c642b383510cbe455c79e436d9cfe14e47a287651e1200249ef8db906da0dc40188035006e0de44d78cd51a8238640a8805b02410db673f85391e8a1bcc3b2800715521e843c4876b06da0fcc1be83ff064a420478c436d9cfe14e47a2836d07da276c78c878d86660e5c3b3d0f921011d9600a801919aa1fac78c46f380a214e47a28e7f067e1db47f086f31e661d9c1b6837915a6439c78c80150fd63352379c765067e1ddc29c8f451cfe0fec37983ff0d2e0dc40188379244e33544d783a11e311d96028833f0ee21e0c29f8f531cfe12143b38f330942386401b90e70d2e1d923b3c33f0ee640343b887830eda3f8429c8f451cfe0fcc1ff876506e200c45698cd51e320e8483f47659cfe01441be90e7070a006437bd07f1e311bce73f83fb000e1a5e00c84171e31176e004851101960344269826b00f609349368d7a89a7032c8e080d0891b063400892728827282c4ee85bf12850dbe07580a4844306cc13a8766837b04f41108c4b189a0d440de4221827a066472f8361037b266c28d8996827b238c472851911a104ee4e5833b133503e6824815e808b0ae414a404380121444022813b0996133426780f9027a01842b68221008626dc4838047197a0dbc0de42218a2204ec26684cb01f204f42b68009099e0184022887d10de4dec65e84231d29010e288813b099a132c07c813d0ada00242678061044201140218501091a134c73c8e7d071e16f43288fd3136a3a042a980a321f2104c4d982790f1a1356105831689a7109409d448d808a002409d84cb099e03e409e806119710dbe211813a855326142bf890e81f304ec20980f8850747e4178845302b904f628880090276133c26684cb098614040c582b5091a15242b392490c4a190c02082e5052603cc090813d276e0a0c440836710f90a0e09e813b099a132c11084ad055204ac37b88270fa626dc1b389cc827b04ec26784cd0986088425689f9111a0aac52240f98a22002409d84cf099a130c02281230c9603e44bc82831cde) (q (ReplayFast.packedGroup 6 0x1d5c4b34c598a22169c2c94c45988a316283dc967061e0c246248c45041a05fc11c8985125613d4149908f1d9f05440644757833618543ab8c8198a231246228c63831e311a622cc63043e31123abc68f03361854136827904a60c5418485171846078c6188c81122e254442982d303de05fc0b38c5918c608743ab4c818afe15dc1f48924984714442d3858e8c2b066c13b827304f20c5418488cb1d9e1854611861d20f6235c8428a990052078c34588c911d215fc618cc5318623202842cc231e8541ee611861504ee066c83d8f4298473b3c13982771196066c136827908f200a4611507b8a0a0f84296861c8c2b18540cf827704f200a430a86131d9e09cc13b88cb0336010c1368279184617bc14c88e918a2235c28883e907ce238c2c78333068e23442bb8fb118f630c610f8ca2984721040668f5b184630a410f8c309d9f09dc13c8273119609b41878309184a3694767861307c6235c466834711a20f9c46a833315f208344678293052a0d9c470863f023612842ff80c908b13b3e13b8da5184a066c30e8eb187d214b26d2cc251e8531966de84351b7d309613990e890530d4c1ac8dca8c33370c6ce821f1bcd183e11e823918c913d627a8c2e844b08945c484f59846063c612422589e608946c6835f83423692112c18d09e9066e0cd861b033f0f8c7a1419b9d16183c30c85b904ee09cc136827904a60c241af84ed09de066c0cf88cb11ae139c27084db11d223744708687161618e431288cf0bb2239c14f8a570cb202b496e419f8c360d7c30782730612089449a84e709c2136c4a2893b127a1a1c31c85d907ee067a112c30904a609e4136827304ee16e430c860f1d160d7c0cd830f105208946248951041a25c40518293022a04344e284df115d08961af84e1044939761fb85d8844b186c021835f05320f9c1f483470612094c13c826d04e609dc2dc86190c1e3a2c0cd84f10a220c3c18a80a90b9610642b38457039208944c84829803a13cc4c584e709b63dfc4d08995041a2c2c4b644f5833208ec75844f39cba06340d08ece833713d427984ed00122124423884110a6139c26d886710ba1a1c58586390c4a2134431820d05960a7c62486591cba20a40cd90d0a0e3172c054449d91ea12744db4c7d92ba24f4106897898f731ec1a88c7ca093063c62d835118b93ec662692bb189531268248c489e87010c14c4eed850e31e262ac8d711a20cec46e422588e6007406d86df20e231547a38171054e089262ac01d189a31740c78abc86bf3a2c30786190c36144413b827304da09e41878315061202a40518419084e172c1a38eed06be0fa41f384570ace03340e48c55119623447ad8f43185531561a385110ace072462a90851f6225344a488ef12be3dfc2aa907aa10b0d1c49888ed12662bbc49f801d0aaa32327d8c3470a2242143258293157e04347d85085868e010c2528abf021e3ec60488ee11496018c7a188f3133a229c15381f30d222f0a1afc511013204bc02c829318aa0d7c3254eed81462124423884100120d1c4278f6b1dda083404c884d025e0a4a7b5d08515f24122776c8630a220fa41f3885f10a2159c2a8851d1f623dac11d8eeca1670a7c5514c55852a315449688cb12620074623904900a2063c11d8c9c98ab315446688d1119e083457c8c7b18fa0d4463f4af995f20d641b08f54a10b312474283591d11315684288f1128e25b40b8801d1892315411d8c44a10b42147bf801d041a23cc0b88e5ca10b311c0b888ef041a412662c818f18fd3f4e07a8d829f8f23240b888ea9eff233400e89489eb7233405988dc9e8f23e419d88fc9e873d1c19d88d71e8623e27a3c8dd11fa3d0e00e81711845292e22f8ee11856292a770cee112b202bc45a4ee1816202cc4504c2b9b8e374c1b08c2a9497117c52588d1132235ec6c9818d18553aae43c888906762202747c2a301ea2f62745c27704f200a26f9c073211d35ee6d08da7086a368a67cc84102fe211234cc2690d3133be0a5935b0ced338e34a81f70ea5325627284eb13dd2f4e2df82610c092f3e16f91be977310dc7d64ba180120734170902c959f47f42c743b3a47a0cfa1b6c7c71f9e47941b5833e82d705ac6a0803507660ec473f836d24de3c641998765870a28da0b5c3b3008605ac378c3e3053105ae0b5850524663ccc5e98e7f003205ac1a48f2706da452c8d98db91c3205be070936282d70ecc784805106da1d943788f2702d635042ed8db904721ad20b5c6f11e4e10ac7848e7f00a200d40b5850516e2112c2818db91e3200640b7416b80a200d43788f2707661d9473f8043110a0a647a583df18060ccc7e1816b1e311bc61d9876508560ec47848e7f06da0ce41a1876d1fe21bc46a083cb15b214141ef848508ae0ccc5918f191e9e087c91c47659cfe01440218187031e3cf4297852d08f20f8414c46f187660ec4028842b06861ddc3598f09030608b411c8db900e2010c06483e30d2f038414c45db80860d24225933287670d1c79383b3076e262c3788c770bb61a5c018803519aa01f46a046f186a60d6478c8f3d210243e4199841d0a8e0f948ab45db8bb60dec3b289bc8d2f0d1c79383b3076e176c056898b0ae201445e78f09179a0db421583430d2e1dc40e987830de22ee41c1876501864e741c2895110a62744199822f08e6) (ReplayFast.packedGroup 6 0x1e6436b8773254e0fd41b98ff4816f02dc5d7816702ca1b545c683330f2e004400a8b3f169e03741d0883f10711e5e05b8baf0c3a2e6c5d48b8d0a8e42045e483ff043e0fc43cb8ff10f7a05ec2e38187031e18042978bc08dab02dc5d7831d001a187436a802b0c3a20ec5da80b7175e0c748578a2916b90dd60b2816306e928a61dc806782c6019c8228342943314fc998461d816e2ebc0b38b9b171a187459f8011031a007c36087090a8e2f240bd821f1751187641d8bb5086e2dbc215861c8dab2dec01b86d493b7132c14c483b816e4ffc5d746d582ca058c24986d5163110ce29f83b9266102de5cd8433167e004c0b38b8d031a007c36086bf0ec61a8c3b680b7176a0d4c959836b15a502de05b8b6f1076473c5e6483b88662cfc0098167171a063400f86c50e3628bc0c144cf87c6497a219c0b716de037421983ff015208545c68019099e20ec91c44cf8e1e40748134433816e2dbc02789bd08560fc43cb8fe1171a02dc5b7804f137a10ac2198bb513b647641b490ba8867013c05b8b6f137a133c05b8b6f08aa2f345c6804f02ce03740648433178228645cd818f145228be11d8ba89433013c06e80c91432054403e8207266e06c250cc04f01ba0324103834708960f8c20d91f50532010c5c3443381ba0d1c0148071083606ac0d691f502a610ca267cb8d016e2dbc0278bc9080a1874215844b08aa0fc43cb8ff101ba032401484cf030e06ac1a3923900e2106c10a810523e9187602789bc899f2f345e0832307d6059c0b28bc90c3a10143018a2f1432133c21440b7816e2e32361c6a320ea02e205bc0b721862cfa05bc01902ce058c5cd818d003e1b0c36b80b6a18700640b38163173640743519075016d407601a80312039405603e8b4e8d970e3436540b7816e08e45d445bf886a40541a191d90b7e430aa11c5451eca165c0ff93148d8f059c00980210d8e4acaa10c5a7278d507e0098019188d507616f82e9023d31fe8e082ed023d30be88b8c7f000630ba1d9c35107650d7611e835c8cab0e2c32a541ba06a025ca0cc3e70ad5505e5fb917516e550561909040a1433c8478e8e0d1e4a42847864be58a7a2f9457454138a0a0f2aa08c78721512ba601a853d15d1503e96a86a2a81b050421580d0a81707cc1538304a81311fc28284ff21020e9aa03c2590166035a094c0f7025138be1598e2ea80b0f7c14c5403889e0d22195c6d70e720caaa00c60b26b213342ea53cb88fa4f2a8a8c3070622078230dc61b083e45429ffc34926c20d1a9fecb7121012bd61c98af4a4bf01cc92f50b9877614f41c690b8a7f7099c126830704554fe629f84970f914fde1038090a50b4a1401153f58336091c2fd53f3866642041ef90f8988303749f940258d8e009261acc35043e31028c6c0dd06f601b407c5117a22e0d448c65117a22e38f29f9c0f906f54fc63879238a51f4a3c05453ef824249e409153ed86220c54115407586a6063403a47618a720e2c3b053e7876e4472649c18f2471313e627821f192519561dc8654a43f105c90f53e38832470a8e4d1c901494f8623d80a4a7b70bc40ae532589c64c92928c4e324a14f5e0608160a7ab08241348250a7a30b1405553c78cfa15142c851b78d220b3c8db53b9a112057a181c3d706052b5e0b384bb15ad4ede03891f6834f146c0d39366a6bb13ac032857f26b91e7e13a81ae8c271c8403282d90c250efe1ec857b0e421e7c1df412b89820ac4095539b85aa13a40a7539785de1a1a805c567201615aa9c8c5290a5a09dc8958348a70f0b7c55953858572094291fc321063a48fc055537f802e00c480b47d382ca13040a287d2a0f311ac19290788a9f0b142a7537d806a1aa29bdc61105314dce18883070d1219942d9535b8c2e0a6299fc2cf02994c962ef8676a633172c30f52dd89a2157c84083aea57702bc12c80d897a711b45e9528b87da1364882528189d22c4a93ec279090203c293cc2e302c149b6060815ca0ab0f9c82a5261890209e430f52518bca19da181c4e1060548c62f7912aa3fb139405a8bd8a3bb39cc79081bf1991474e23d82988adf0e142ab83250ade41fc670481f903e19628e5c1d71a85470615982e104a1465624887c8a31716845a2515da47a462a8a9c241087602f284fc3e3213d444e8e98ff4984b179448f419b8336010c61286f08c1f183c6244c8382fe0142619cc8322ba30ca87dc1f703e6240a873c917139215e44e850c7938a31f45924c838c1e0904641507b92a205fc48b4da599f221220cdc19b1b492b163fb818d13611d5e2c381e28c2b08ec6c84613958a053a0cdc61504e609e40cd8757108e0074498419b84f209dc01485050c2a066c02182730c2624d41a3893107d20f9c49f852d066624cc28e8c8719160c9457783671272472c49e47578eae09e413682770c2a2a64282819b061e0c24842861d09e6083483d50858b4e14b283dd085003a41ec4b650858012213483dc29507d23d92640c01d12220fa42bd899698c7214c00e898a988b3bbc0d08e668eaf09e413b8615062a0c240f1826d15321d5c0284a999efe21223abccf902fe007448846138c2a066c1848c4515323204309868b210a05fc3ab4a998336311430a8a9918c6314254cc5050336184c54c47578c2a066c1368279062a0c243ab907b1256308c0f1508584da)))) (q (q (ReplayFast.packedGroup 6 0x22562728163112a277c508901d1371225623284e502c6010452f886b00b221fa435c69107b612f43ad90bd0cad12b645b89ad13da27544c989f102c613ac4354145a71a0c0415d887b040a197c2e98273038e010412882c90b5a16842b18617268a0c8418f85430a9216e4312864b0c8a45a45d98457273a135425684c92186051445b89ad13da27544e1816309d221ae3488bae828b430c232889510d6058c0a2489594be260c4b288c3054603d48fe487b8a5a0c0432f85430ace174c30b938d10cb0e8c83248118cbe174c9c6827306020aec2a188110ace219443d88950386288244ac00b06160b9417881c700be047a43dc31d0a86197c32286cb052213140e183a690cb197c2a185d3271a09cc18082bb10221e9240fd0d1212d20462a1865f040a0c5c128864b0c8a1a0433f849f09aa14142d6862089ab4d6c2da43018cbe174c9c682730a8615242dc862520ce15a41f2881f063e0c74190934b2556135453f8bb305e2240432590e1074e0a64252804108c2120430680f326c6043c066868b0b4a506c128801b009e0a740a2812b133e277c4e789ed10ca204425d84e107ae0c045374145910e2254445887b11061a4425c865709c20f5c0a24901a556419c40f832114fe0bc42a1865f0ad2174c9c682730566240253fc5430cbe191436584c50236129226ad2ab0a86197c26a864514fe1b2a26ad2ab0a86197c2b485d3271a09cc9ed84d52556197c2e990670a8615a41f290e127b6192c087940ea74b0b7c125534b88f24cdc36585ef08ad4aae9c6865f0ba609cc83385430ad2207c9a58321063e0f942a1865f255650943229429274a0f242d28316a853002c03d81fd238150961f2831d098a0e9c190800b0c7e129402d811ea557002c3658ffd17660acc17292ab00f54eb623c8458a697419c2a1865f0ad20f942e993ad268a168430b933726954eb632f85d3271a09cca14865f0ba6419c2a18569284a4eb2a14c5430cbe2bfc2b45425805202ec24083a2a75b150c32f90350ad12b0e21c824112b1285625c84091586195a40fd067142a1b2c262865f0a86191440f83eb0ad20f94a1285d2942b419c2a1865f0ad20f942e9938d04e64eb42628a14a75b419c2a1865f0ad20f941398ffd05660b9412885a5269618349ae481fa0ce150c32f856907ca174c9c682730a2a010c40f86cb1ffa0b9415982510b4a0a64306934a903f150c28a8043103e10ac1fc90670cbe15a41f285d3275a1914a12d4252749509e21d8f1ca84b0454a07c299090202929d6c54320ce197c2b483e50ba64e341398a158532185c30693ad0d02169450a53ada75a16d29d2c4c509491f4e1eb87d2903f419c2a1865f0ad20f9440f846126bb0a640218514a66f131414c481fa0ce150c32f856907ca174c2dc8625266e131414c8479103d4cde9c682290a86197c2b485d304e616e431286cb1ffa0b9412885a50d1617bc40fc51513a627ac47e82af0972207a998c2b320a54b6e00e8c5b981a321c0c78c5aa25f2f1c23a912e8a770ef429d923d068515669a2855922a944d61db913522794b269d291a4a56b17c458152a78a3a4b6a952c031252f0e3451b525f8c164d5c8fac5fb0cfe092a330c65f0cc20eaa3b6c01103320d64952876d0d7e008a7eac6c91fc2013419881271fa92c1e41887ab0881290627f84a2947b0cec6154a39948228e425c84bb147928e65208a3909822c1a520c4b7097a12fc52051c5851e19128c3c31f00e20f2a888c06f2389430e43d8a5f133d263e2e584cd08511346268898ea0f32dec62250458d1e42722e6c2bf0b9940ee02190e90531263e2af83a491f7263c72e88faa03b1a3c5d75019928a24d444f8e93121540567e381711136242447c8e9385b24d7272ec17118892bfe10481b08b63144457f85b0988b30347d8836106a63a7a53cc1f303de29e2606cc4b1d26066472f4c05864a12dc8ed4bcd980a30340c78c0697931a3c8c34bc1890209e43104baf87b612dc83c478f896e11ac3dc878f0fb12e6e0c6818f18dd2e360eb8cfc96f729c46228c6094e306340c78c9894db39d495a8e7c8b8b1ef42e241e78d1e0b440f3853694d729ac25884b714e129ae53684af14d52dbe00e80da965b18f459645cd84e61734115470785ba19da095c70702552d7623c93ea967f141422c4b0180621f22517cfcf227928a6888837c907f31ac623805118de06cc0c7835111a120ee0c792c88f2f0c8453046cb8a862c02363c77522d91b162fc86c385ca1a2230ec315225644b4104852e881f103c14c450b8c7a397222dc64f201a1ce42a2867d02d21914242827d20760fca08bc45b069102e605c8021022d02e628580b9175d142e30e850b167e40740108bb5016e2eec228879716dd142e0108bb5016e2eec2288b6f08561b0c0108bb5016e2eec228801b08860dcc01a8b5d266600c42858b4e86e700841a38bb48043059c1b986cb167e000405c8baf06a60084362850d06ee1b1a365d01d06e702e45d783730c3b00645c6437390760dcc30e8b5c86e70dcc59f86cb202920ee1b98b3f0d962d3c1dc901886e702e45d7816700260dca3cbc42b0d850dce1a983728d87059c0b186c28dab037406446cb81722ebc00b81650d9518760b1940e86e74a5c01040b9816e45645dd40b782ce02dc5b7861d02c620ec5da80b920ea) (q (ReplayFast.packedGroup 6 0x18942608a1109ab13c427184e709aa2642508c5f70a2219142ff82df0336092c06584810536010ca0284c1056205944d1868f015a17743128a110f6a0b74383882f106a42f438181b50cb6053c2dc80630c46508c0798293062215248a485610a59284645a88af10d6229a4d1c0430a22190c2fb85ff0336191416f824b0196120414d9405015a17744f788c5141e274427281630d22268c14982b7112e13044d0886b88ca0cec1eb886a93471a44021940513a2045414c889713420f4c2608465067621ae9ba8758853717fc2fb819b0a22191416f824b015a190c2ee862510d60a6c188829301e604544d18a110f6a242444b8a47141d268e45589bb0f6b325416e8cee853714442fb819b0c8a190c14d87b48aaf15542ab8a0086af238c4cb89031cba24fa14dc5ff0a22191416f83570ae2078c2fb819b0536190c435824b019612044d1831893e3439c4efcac10afe15ec50244d5938222bc26a89d093470024030837b07c601ec04844d588ca1a321abc5110bee066c32286430bfe0b7c12580cb090202b42ee835709aa128418c829306221dbc311898303c6252a4c1c5a713bd252e1f1898b114e2684749891089ab17dc28886450bfe0b7c0cd824b0c8621ac1ab84d50ada032c2408983129616e49ab89a305260c444ef83e90b6d252e0cd85110c8a190c24080430c4627c44a5831113be169c14c49f180862756199842893070ccc4c1499fa02a39ea4c1c5f70a2219142ff82df0336190c435835709aa260c2dc899f0526268e079811511e626747758878933f14442b68009056e0184479899d10f2011c2ab8cf4930717dc28886450bfe0b7c0cd824b0c86032c24080430852252c15982b70155252e0cd822b13e11356288898886af17dc2ff819b0a22191416f824b015a190c2ee862509aa252c2dc935706ae260c4558c9513a9260e2dc851110d615b400489a3052603cc08a806112ca260c4cf8a11913623045238868934716e41a483330a2215b40048311056e06c403089651306267c1bd90791131252e26a8349066614442fb819b0c8a190c2ff82df10d615b412580cb090202b42ee80430012189431189a30852128418c837b013a027c149806106220a740f181af129614b41f0901918623c541a98fa3072633224d1c5f70bfe066c288864505be092c06584810c46190c1fc89a30a5a158418893ed13e30a4c08a80aa9347010c3da85af05311ed602183170949135619985110bee066c32286430bfe0b7c435856d0496032c24085dd0086002431289f109aa182c4d18251053638bc4ef829d00c21ed42d3898312960c641ed832512ca10a4458868d13c127c619985f70336144432286430bfe0b7c12580cb09020d5c31189a31c5e277c2d383190536120402189ed885202aa4efc043278e3d940f083c50531268e2d4852d03f64f1a1abc5f70336144432285ff05be21ac12580cb015a17749ab835690d70ad492481c303150d5e2dc834906661444322862520ce21ac64a89d5134611944f588fd0aae3ddc1ab8f8093ab26ec4db82dd0ca620bc41a90bd0e0606d40a5887d01e626e615b82929347267c25b84bd12ca02744ee486b8666226c46088b5118a22ac2ab846509c62f8443544d58bee17fc0cd85110c8a0b7c12580cb0902188c2dc83490bba002431284d504a206c414d8e2f053a0ad48338061129625944c1899f113621a446091dd008e155c1a88cf0933f0f6c0b18c950d1a2424507855710d5260e1a4834f08ca477447e4965897a12fc449494b915626ec46a893311ea058c64a82dd04ba07cc5e444d58bee17fc0cd85110c8a0b7c12580cb0902010c14c85ab03fa4f1a180c6950d2627fa0a2cc45028a06840c68ed6828b230c643405f8cbe4e342a185d306020aec0a2805f040a13541f08515038e010c14c848100b2029226ac05f271a0c04102865f0ba609cc0a282bb04a2252c1f482e50a86244c28a8b35008613524a5c5430cbe191433f86811296185c2d6935c929716d4282862092270bbc1708644918741247d8486585c6046c0af405f8cbe174c02f938d06022194461490182fe15ec69748658c2e197c2a188650acd230e296805e877f0cec1df48b385be093244ac2f100f51f4e27087d280bf197c44a938d0ba62f0413986210a86159c18085471152017c05248958cbe150c2b3938d06020aec2e9860d112a4dba456cc1318c20ef462e489584060c0243dc88f1d5621e443888810af614747cf46b7895e1ada408c14108563b8405a8848895b225c4388e93110105169c683010576197c2e98273064220440a2887b095a10ac44a830b176d22a627f8505074d225613982511c5e0b9436585ff0c4213fc252487b8a86192c32284a509fe140426286210ace19f410285b4895b0c0440884ad05c62eda256c1450cbe4e342e9830110220c8418f82bb0a9216e4312829320a60c2c17281c7008212b4801839b014a4d2c2ff8bc0895b0c8418f88a9095a058c23c84590192026c861887b13be28444dc88878d1e21fe2758bae90f7297c443890110fd051632f938d0ba609cc1808321063e0aec2a485b90c4a4d1430b887b0ac608142938251038e051417282e31c5e0b8444a845709592256454842b01a22252454c8b3118622b4454890188d60c9450a4895912a244c46989a3129617940bf80b51b4d) (ReplayFast.packedGroup 6 0x934459830b14360144737837b035e319c0c688e90bbe2392537c9090bbe241250dc5110c8a10d4240931907f23bfa50ac4350876093c6df8a1107f2267c23e819b0ede187a508c5df0bc6259a4cfca0d0bca25823a5c74b0efb0d2477e47439b7a090476645cb8b72172c2e7809d13d624ec444825505561d0c0da474b93de181409682850e961df44a5c0e101951df612789590bc227a42408859015e36a23a5c74b050a134c6d482850e96134c12789590c0a0904028474b8e9634c4096891f0086019437889c08e971df4031812d13de0b743028c95050a1444312803717961bf4381874b106a19e42b8883309a6093c4ac85e113d207f40f182e1122625d42e6828b053e24ea419c04300121bc403d477d8efa002441992a900f520ce302828509a6093c4ac8051048236a23bec0430efa0a623dac26f25051df64f7851113221df41f383e9066626ac53189e7064e15dc7ae477d87c627023bcc3e90b1d1c1e81391d08c0b0a140b5440986320ff21c8c21704362f22096c285118a04b41c888b5049e22842f28db9077f08e40284391916a093c45085e51e1104b609688b1118a22d427182850a22189405684d301a2032c44e822d04d611fc16d88b30c8a193498c8485117e177c23393251062201c3d5843f1e120fcc3d0873d041e0984302821f1cfd04b646288b5050a14441ff83f9072204b432688b907da0efc127912111650efe45a80d1114217947b48ee90472376a1c8c8c5116a0a1428886250c8a23041c8819b1166034445082d70bca49444178831217a1b841df85b90b824a0c44f43bf91662284460846307fe0efc2ec81b510d2026ca03883c872323041ff88b50ba622fc2dd85df07220efc5e780d0877f3dcc77b824f1bce08e44504391819620f41278ee11bcd04b645a8463118a1a3c27182850012189431e88a505a20efc45f85df264a20bc418883520721e8c40386e117a6227c09680cb107a093c770826501ad04b615f804304e2026c11588690b72197c0b282a309761efc096840907a601041c88323075e22aa1dfc8c5001218f445282d10d1e22d4142819b0b9a227c14f83bf0bca2284127824d01960c1c18592610b72197c0e4889b01720374028819b035e22640b881918322311a1dfc5cd113e002431e88a507fe0fe445a8285077e0344450820d1b863da421b83491ecd0efe31288c5116a138c004863d114a0b4433b88330d72173444f819b050a093c12680ad09a6032c183830b113a4984240865f033e072450d88af077e15fc4cf889889ef0274065429b8b9a43a2142c2850bee0a6c1f184ad8b9a40ea17cc32502890a162fb829b0b9a066c2ff85dd008600242888625068a0a1432682b905be0a4c12580f3015a032c2408299144a165c03d82f92032058c64a87b513a224ac59282d900ca052c37d8703095a23a412e84f7098e242480a8b5b281513de12e89d11256019416c85110b2e27c450a821b1a4512b6288859705be09440f5938727aa24244f882a716d229bc69142f985be092c0568251117222d426c84f7115e231444e82db0afe19dc41986b90416252c7db88bc850b0d142fb829b0b9a17fc2ee80090a22189431e82f905920c2c12482e70b2e01ec14288a5116a2314457889f113a138c33b857f10661ae41df889903de079c0108bec877f066c0d885170a4e1c8445e42858a22165c0cd8c95050a06bc0d8801b0a2e149c4f883bf0e0e20c441987790d7212b448b898b13920f748f144ad89aa247c488846507ae0d921dfcc9513de274449589a1140a01941df4285992a058c28885970b9a12b44f7898513a22514474892b053e09740f7806516be14dc86886fb0efa4cfc0a780f301ea02c444b886724fa027400d89e10a9e268414289ba895b058c3478707105612b426a8a1094df085c3a94a119216232453f81f703e6249426388ea89ab01942bf8d3c895b25c449a88d7122e07bc29b42f9853618f42fb85cd033617fc2ee8625049602b426a82f902c632545088a6f0d1e0b74383883510561c0c0a78063284607942569019058a09440f58a7f1d2625c429b88d694ff243c29b88c894df1774004898513a2251444b88e9059e0a7c162825d142a131c1ad892b00f640540328d1c942b27440b18f65140a338c37d814f00c601940f2892a94230be414d85f7033617fc00486251422274444b82c504a24f540fd8f6513e224ac03d80651a79284664a85ff0336092c05685dd05ba1c1c41a8703029e018c84a84ad058a268e103825085f317dc14d85cd033617fc2ee80090c4a229445a88c510d222bc44f82d109c60b1433b825110560be427bc20711310be60f5868f05a214dc59b82f9041622f226ac5ff0bee066c12580ad053618f42ee862509a913c627b8bd889ab13544f788c5130a27444d084e5059e03d419d8465029611043d586fe89ab135450884f112da268c4534a11916a25d44d1c0f50f6913c6004846509e2229445782d106762c1c33b44f188ca1ed438380f5106225c43d5833b08810a6e2fb819b0bfe177402185110c4a191432182df049602b40658481053650144d184ed09aa2844278899d13d623044e6846506762c1c3834a1190d2222426a8eab10f21c1c2328b0689db04544dc44d589da1352278c9a3008614442fb85ff0336191416f824b0196120414d94050bba))) (q (ReplayFast.packedGroup 6 0x4b415280d1030e00a41afc4f506be0e42152c8111dc220f20eac12d01f6075418a8253033609a413580cb049e177433e852f0b6a0a9401485378e9614da1afc18d06bd1d2e5cd80508a6f0e4439380b1117e14dc45e472790c2217c29bc51b1ced0e4627a8d8d0332365a152c899108202c442088e5027a44ba0eac0fb05d6010c125894b053104b607d812d01a20bac065826b049a17c40ea881900a206cc46e82899736311c0cc8e76846308c40cc81a11a3508c6690818d1a59083e144805083ab0dec0964191811e078a096c8b501f6010c312812d12ea0e440c8867f0cfa092c4ac85fb041e02bc42c848124fa0a641df8051116a0b3c0b18231011e0752144ce691a6107567828bab20ae078c14e891f05120754894420f9b5206441c880fb0cfe092c2fd8959025a25d445a8625041a24ec2e689eb054a03d40288889045e083a152c191072203ec33f824b0bf604b44ba8959041a24ec2e689eb116a002431280511b0208bc08f820f82c60af41158251014216e40f589d3097246da0c8c12d01f618941278959041e27a40c88639054a14dc37ec0510b9708ec6dc45378c4a04b410789e901f6064431c8da9054b25d44f582a5049e256445a80af10b249842dc85370b96274c2ec84b901361964444882701ea29da29bc24f07e30efc4ac4191849e25644ba88b50012278c09281910dfa14da107c24f12b20e440968975116a03ec00483f1041e18e44f1812503221bf607f8e04841f1804127895912ea27ac37e893b0baa08342de820e8dfb27ac45a824f12b202bc42c860112ea002404f860513a6174c08f88890b7603d47028e2687e318041c8812d12ea22d407d80090a6e18e437e83f10c0a047c7e9888887e327ac30083f112751bf6127895912ea22d4004820d1276181408f888901ea1482302c2bd155e08aa29bc24f12b225d445a800913c604940c880ff0a4335fc11d8d8a872322d40968975059e058c07d8309062a0c3c129819b13d20e4442c85211276099c1378ee111ba181429b82a30542222447e865780b2071a302c1ef03ee247c3ab89e68a6f11d43498bd48a430e4442c819b13d21a4c18a8309116a04b44ba82cf01f60a7c290824f04d2177433e88dd03c6247c0f790a50a3e2642290c215072221640cd89e9025a25d407d89591dc217ec10681910c7227ac1f8c5d5164d0e460cd89e9025a25d407d826b04e225642fd893b041a064431c89eb0baa16f46e0820f9da209047b9419192ea22d400489e3024a03fc7148d83048237f20b9c0090566026c87f412d825a22d407d82e50c7e278c0b9863b13d612cc31280510322083c4f4828512b247b412582691c5e094c13588dd1276175442c82ab1cfa11d4411428580a208b411c82410bf63c22107c0510012066c12589591dc208e442c8e091e0e048404d809d0bb10646028812d116a03ec172863f13c605cc31d89eb008616e40c889591dc208e412088591c123c2414785fb0336120493e89c704a20a640d585af0a59064612791ed0be238bc4f485bd127504b645a80fb05ca18fc4f1817309be18ec4f584b307fa09f400486251b5e36a46c78d81024206442dc812c832327ac6db819112b2093c2f88ab0832336dc6c78da900a208b416a823b029636e497c86fd0bf6182c85e86011b62195c0c7859b1f761eec290417381e603dc14982b7111104b610f8fed12761cec941901103360fc42dd89e881f704b407d89ef05ba18143a58c9502c60a14288862500a208ec4ac824f015a134c065891f04d622cc12686450c9a25d418584850692064449d829f02e61d3c73980f511120dec04e81af07f2237473a81ef03ce15fc810419184d622cc4ba824f015a4fec04d85d11112274c25d8e8e82e70a1407d874b0c0a014411d8959049e032c135824d06160c1c28888b30c8a134c48f812d13de0b7464a86250722087c26381c913ce164432f85791e9103ee302874b025a325414285110c4a014411d8a1b049e134c065826b11660934322864d05920c1c18583490a6e1c9c93085cd0b72197c0e481910efa03ec4858a6f1f8d03ee0568391125e23b4150874f01f6083c39c837b035e232c0b986aa872302b402881630722086c478874f01f6225c4638a6f86f606ba44bc1ef03ce05d42be8aa68723085c3478163054e07b41c8875303ae4eea3bece73086a39d20c8c05102c624244a282a706f606bc4748171171e0642393c0cb069202b464a80430a222c1c44b809b0efa0a7c3a780f321620dec04e80410bae19bc2a48b3700b229bc0f681c10e4e1bec0a7806328352cde49585df124d1d3e0a5874f0519225e5838009023e29fc07a88970bbe2242583c9850bbe25fa53fce0d086a383a29bc76f050a286c12784d30c0a29fc2ef892b019609ac45989850d260fe4288864521464c64126830b059204b40b1862527f60dec3be81af013a0a7c4748537112d29fe14283f91436093c065826b0a2222cc32290a32632093418582c909a6181409681630c4a25fc50689270d1e1dbc9fd837b0efa06bc04e829f11ca224429bc1ef0a6e03d49e74a1b8c0a0a140688a11133e066c53f847d0c3e0d24560876f14352b0621a84391b5929fe1fc8a1b086a10e41a48dac943736bc21d83491e39285621c94268efb25142ef89408e970a14302874b0efa285406880cb04d6) (q (ReplayFast.packedGroup 6 0x69c2f8867d0cfe049c09d812d054a49f40c8802705e90cd62bd830285eb006c1e982f507d2074405a890d12be25241f184650a3a25441b283350e410bf60c78d2283a32284641889c834f049c09d812d01f607440d3867f0bf6092c134826b0a5e00a427880b105fa2262278c0290a5e210417ec3e90a6d069e17e81d1024e075409d8505025a03ec12782a5034e135e13a802701e10e6e19d87e6834f093c29782f509ae006c1cd88a1117e119c0d3889d02fe3bc428f88a6834f096c17781e503c2161c0f588bd0a36069c11c8f6e873714bc05a896108ce0e6c44b84f1053a13f4345830b16aa257c28d8f3c89fb1a04047825089e307bc16c82630d26058c868880f26ce0fa44af439b82c60c2418a830f04e2423c345892d0736243226bc24f05ea14bc28280f106120c541878271211e1a2c25e8163016a24344b0892d07370b641cd88ef02e239fa1cdc3d30a22071c0e485490736168c2b3895f0c7625a414f8946897b228444e860f02fe39ac0d08ef085fb049c0ea813b01f604a41778173150a05aa17ac8cd016a22620e8c12703aa04ec07d81d102520bbc0b98a850b0e14a40428ddf06be06cc09e41d181f6208c09381d51b72049c07d867f0cfa17ec125826904d614bc014835f119201445c68db482e71a2c0f191ed0bf504a600483e300f5049e0ea813b06920f4c09680fb0a22189405680d101960bac135824d0cfa17c409383fd05fa192c17a81730d2204a445c89f7127a058c2728467147609842de880d03a21efc44684b9013a275a094c3d3096612f426b81630966136434884fd0f6e4a2c37c880709e228ec49c809d10e60ac409444f1896627644a082ab013a04a444844bd917e227c23382ab147616f440242fd85d618ec1f182fc896312d4258887c85fb0f9c89f83e907a60c04004807b09ee049426b84f105fa12f44558367115d12f60b184bd12e2269407f82cf0962281a25ec4bd06ce2452278c00900f627dc45f8927097a272a26bc46708ca266a25ec16305b2019458984891a250bf645c89c5132a27d417e8922887b21ec43642f58a0a0f4c288864b13f2282c0b984d90d26119c2ea82f507be0f9489f84bc85eb23040b18043136e12c494589d513b9049e07d80d105d6032c135824d0be2075409d812d0086002431286390c7e10f427883e705ea049c08f84a4897b2304505899d139a280449482fd8a32184a17ac6bd01a2032c13583d305ea23044ee8893141626dc0b184e5096e181434987b71286201c5e942f58d7a0344065826b097a0bd427284f7117e21a445583e10c0a22f4453889f0aa2146426b42f581a2032c13580ad07a6010c17a80f309490bd62e980090a220bd43029061023e15b403086f510dd0bd625e82f502c60bf445f88b1113e28ec2dd88048d7b119c23189d889ef139427088ae85eb1a4425e84fd0f6e1efc35e8807104e0bd445f8a3b113d0bd60a582f5059e2fd432c44bd897212f44d444f180860024252809d023d10f607d863f0c72034417580cb04d609342f880ad03aa04ec09683eb14aa10f427884f710d2224c2728891087e1e9c4018a3b013e21ca278c467013a224221ec0ad07a610f4151874309ca03d4167814b0dfe1eac278843e8e8705941e988bf11821a4c23384c1220a13841f188ae887b0594451897f130213943498467098244120eac0fb0bba07540688767019507562ee813b069204b407d824f03aa0fac8d383fd07f218fc21e82a50876027450d87431c3e22844a380f510e9286e11e88a1128e21d407a8e0c887b177421e8051047636a221ec24f128e10f41f18950887b2284167843d19fa019444b443d91421394031814f12921bfc232833b0f5610f20eac5dd049e0d2409684f503aa22d65608dae912f2434411c2ef102307f40f041d58692208c096413b825a03ec0ea80d102760d247a18481214617ec27a86031022208e56194269023428c27a8391129211fc8408481102237446e4835301d630b2408c955086a0fb46e3895d080a18e42e98dd48c0712042fd83490c0636e23abc35311a1180e79390a3086e3cca27acd7b09ea3b8c21b8ee889eb10e421d8eda872308ec1208c6482770d240ea839109ea04b415280d11022180c408839103aa13d409682a501a21bf43ab83910a5203ec0ea812d054a03446de813b0b0a0f22408c1d510921d5c4b08265025a11a445084e512920e4429785290412061c07d84f50a2e0a94068881112a22c142c2890d0d160f3c16c830900c606bc0a7801b23ae1bfa408c26506760f5c6de8d930fda087c564801115791df66ed823b1b7d1d5e1c880430532066c3a7c47d0e97185c94744f580864dec2fd4391825a07540218391033613d414c860d27964a3a27ac19b054a03448648621069211f46bd9081273206cc1af84f511a22be461444f583660d7c466884111a230cc11d8a4b06a6373a1c8c12d03aa0a9406885fb072213d40d988cd11ca180e2f18db889eb01440ea85fb025a0a940688db903aa0e4427a812d054a034407d83490052081c0d8826f0c0636f421a8dbf06330ff491983188c07002411d88a1109225844a4892d043e1fb428c895f16aa161c2c2890d00f625440328d1889eb17ec09682a501a203ec6ce8d911b2e08ec4b088cd0c06366c10381b1069209bc87a85d51b2a18e41fe439183aa) (ReplayFast.packedGroup 6 0xbc48d3810f0f4a0b142ab8151049605cc8f6826904ce09ac29581c7131e261c42088430e4e05c4423498f825e2a0a4c3c26b04d200a42f888978a560f8c4c589cb11ae209e00e8826838f09ac13480290be214ac13385dd069214141e980430a220ec41f380810666071c1ab80a90ad610a441185b921f61eac44b8965803a32044cd88fb8a36202a3d5c859109e1eac4214557825603dc3d282c50a6e0bc48fb93f504a2080c2ab48ad9396214c4e488d704c6146c8974557825604bc09580f70f4a0b14178853723ee4fd417c93d7021a043c8d385f107d219f42ee850500861444456856b1ffa0e5c2ab48ad86920f44021866f0b72261c47d896500520ccc09e81bd031e068444b88ad10a5261e2a383a892cb23ec28b81b30036225c429885d06ce214244bd3791396225c4da48fb815a23ec4da87ed10a123ee47d885306ce217247dc7ed1396225e1b389f690f725fc3f6884a866b002419a4825872e0cca19ac6390c76048a163c8e30aaa231a095c53705f217c41f4867d0bba03dc1788625104a18e409582c701022ce49eb8104858f14dc17c85f1104a18e431280f70bba19f41f4812b07ce14442b3863f06660bc40e582c710f6469c9368aec825714441f383e30ace1c8c1a483330a520c0411682f107a6010c10a8267271e092c43c81cb015a030443e939902ca13040d98823025612941f583351322266c4c5846725e10cd65668f6a82570f8c1f380f302a202449f685b9066a04aa412c3e90a6e0be42f883e706660f8c07b82f106920024288862507fa20942b3864b0316018443e8879056221ec71793ed056616e414980f3024d21ee28280430baa27b2412c3fd0a6e0be41f3833301ee0bc42828043001218ec09193db167249b49fa808704a2198c2abc429251d0be629b85050bf6155c31c85cd07fa0be41f38333131e02aa17cc5570a6e17ec0cd80f705e20b141288203069214dc33e83e90aae18ec2fd85cd0c7220941e890c701ee47dc17880cd03360b1412883fd040e0be235bc3d11392257c4be893f041a2c9217cc19b05e20b1412885cd069214141e9851107ce0234047852d0ad60ccc4d4809d0c460d5c17c85b90d2a1adc47d89388d6f1adc1f68b3b1725166e6478c8d0b36322a412c5370bf6155c162819b01ee0bc4043825085f341fc4d5899105f2274a40ec145188a147441f87b786a6063476e455781ee0bc428885570f4a3e6c3db89b90c951ede0218513013a42423d2c511021e1eda2cfcf9d06a6325a2abc5370bf6066c1f4867d0bba03dc17883490a0a189444b81870f4a0f9c2ab81f9039601041f180810a5a21ec8fb862302ca02b42dc89d713d628044db89cd133a1a544b289d48aaf0f8c2cf45518aae154232cccc3197a0634607459f81ee225c0c3859f010a446c8fb459f8c4a03dc29b85fb03360fa444b83e706921e94004806110f221f428281870a5a188c2dc89d7066b13042dc82b10cb2209435c881d0f22061c296833305e20d2409380f31672018c043806f04a208a41ab859f11fa23e4479833511d5167e02385530b3e261a4ebc4c105624c823d2c5110f492756270886a90f3072c43c89cc93530d241f18893104647dc066802727ed24ce1db8cf4912f0f8c44b4907a7da413a44bc5370bf6066c1f485dd01ee14441f38567112647dc06680ad0ac2238c46e88d511ae2344436869509c225940b2886a8ac3081c2b048938692021c0428081035e072c411436588ca0d9243ec86f1d56477243cc9eb120e1eac4ce48738a2223cc4c48879148e2672413c51f18dd208e46e88c711ae1eac468480583fe078a3f3c8d7060623423dbc10d0c9515464818551120d1d0e1f487428f570cec8ee47a78e2a18223b3c51b206d0a2e14f828a8e8714441f186bd0e7f01bc2c9472180122d2c31c81228df3169c28291568ddf21d4093896285170b2c551820d0e7e1d241454613928624cc4768a4710e514de1f480f70a6e184c9ce46e58a3e3bc235ec51107c619fe40885928c27144430983e30b25184e07b82f1102114de07b939d00de0bd227bc51d13350bd61e281d58a2207461f48592836b03dc8d382f1049a0c440d8813b050a25620d3c2391d1a063c7b7413b815a13d409d816a83233d9c21b8f68827702b4561843b07223a747cb818f119904b62d38528824f06d42608a8881ef04b409d850503aa049c0d3819b01ee093c3108db9054a49f41f480270a5903ee0fd81af010a078207bc1a70336049c09d8349025a03ec33f867d0be20bd41f480f70322074421ec1fb03c5074609483d0832344fc0c888af122e272434a81f112a2245c1698163040e262c0d7825108ca006c013829d10a64aec12c8bd0832344fc09483d30322081c0d781b104a2006c0138517053a0744032890d1222211423283650dca4aea0e8c8a1113a22f441e82d303e215ec0b38259206d064668183b71a1103de09381a7027604b41a480fb0cfa17c417a867f07d214dc014819103360754282851107ce0f8c047808b0a5a13dc12886230cc608a42dc85670bb2072c04e82c7087a18fc0b2861303a21af457780f706763d1c83d81711b1903de2888995133a262447980f71dd51af66d08d93031e374a309c8d111c6235c46a869512ca21aa29bc3e707c614b4199835f09fb234451e88d689e3066c37742f581f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe441428db88fa70a6c07b8155052e054412585fb0d1618cc3d2812b00860a643e9847f01551f4e14d80f702aa0a5c0a8824b0bf61a2c31987d28ea314440ee917e8c67010c2888335058a094433781dd14610a6e0958043053203dc14d91f701c218ca357c41f00bd18ce312812b052e0a6c07b91f7015a0bc4066824d0bba19f42f886af0fce18cc3a848a9883e120a3a8c04305321184004851127da08ac83085b50b660a749b982bd251e43e428b85490ada22a4881801b131e216443088531072213c3a88862931f03544b286df1416224485e84c10cb526260eb80508fcf1abc14d829701ee0bc48fb80cd049a17c409580430a221f9c9f6822b20c20af415f928f21f215a41d28529271e4e6404c47e781ee0a6c8fb80cd052e0bc412685f1025618ce02182990906010c31946af85360a5c07b82f123ee033412685f10256010c14c86af0fcd208e1058b548fcf03dc14d91f7019a0a5c178824d0be204ac02182990906041405190f9074e1e9409882510cde02ec28882030ad50a6e0958043053203dc4dc829b0bee12043e0c47d01490a6e14d80f7137204ac0218299052e14442a5848702c249e4164830705da19143e080a50fce174411547e7949603da3e0c46108fe180c4c889d3111227bc4e0891f02ca12ec1eb84e70afe4112243c0e101990a6e07b89b90256010c14c82970a221774243811b0c8a152c021829905360be229bc5dd0902263c17c44878bba002409193ef1166033424082f8852f0a5c095804301da0a6214bc19b0256010c14c848321f204ac02182992466066c095804301ee0c3c14b91ad05320c247cd82690a5e00a41a4882304ce1c840ae93f5015a057c03184610a22028c57684a50c9a192c3458537090e1e446288c4918f623423c8caf909e62342243c57104a60c5424387c11082237406b86dd0f2229bc3f347c1833614bc0148349062a29bc02c854f18c61f0400e8c4502e2210a3e0c51113120d9c4ca4487833614bc014834904a6314461a8c4f0f82210447288dd11a204f4470816701ae1a4c2c2848717e6425c46b47c191861f0229bc19b0a5e00a44a088471196209c49842978a6e04ac07b8315052e05448494537852e00a418a812b0a6e099c08280988fa71e9405147218cbe175229bc0f70a6e066c2fd829704f604ac021829909060ffc23091a71046152431290f901421c849db85fb0a5e00a41a487d31546210446e88d111ae3d6c51e4aa386be183c279823d26d208e47788ed91cd63b8c8938aca8fa725844a4895910ea25444b187518d261f4a29bc29710460c2409580f71372058405290f900e2066c2fb824f00de066c297802906920c5459a8b550a6e27c40de429781ee09bc52580f70612066c13485fb0d1603348fb90cf00c615c4137882304a60c3c9f581b300fa01c40378a21052e2164430884f1086211c4298849108a1a4c2f1833b06060a9c16981ed17e21d4214bc30f033603dc18482690bf61a2c41193eb019a47dc0d9807d144201bc038812b00860a6423090cf04de469c14b8aa31292254419d816b15823c72551c0f706121a2c8fb90cf09ea04ac0218299072202cc30d8dd70c322bba14bc167003609bc134819b04a627a44ac893b11fa247c34982a705a607b414b4a7192ba25341b389509047208c187812b01ee010c2888a710cde1e948d682990c962a2691984a494ef066c129884111ae231c47288e3027a0f640fa84750f4e0c5418485710af6078c4644a718256010c30d82988aa7217c421855310c529be03890928bcf066c12988e5119621b4473813d0d36179a534c2c711a9224e13380a29047417c1878315039204ac021800905320294014809900c210741d244f7872213d2095c3e9025603dc27b819b11261734411852d0ac2081c0d7808501f2292e4dc80a28f571eac4294823912604ac07b84f71352155c1f189f103360d2428286210c4617fc500866305d2092c06082512732080c0468207140e208a449c12b01ee13dc4d4855707c627c41f3819b0a221914321856710ca224c0428a1b830e28462968a0796f61c9c73381991d5d280628889d727d214442b286450c860b8c08d8bb68403144455982010c8a0b0c12849ed860e4cba4eec0430a2226e409f8663056e19124ebc511276927562e680a293731444087810d0c9926de16280a2935314444d444f78256144427b89a987c6163a2cdc9cb0a36272227bc0f70256166c27b499f9342265c2bc8910931f0ba48df42f985f2267c4f4459b87c6155c4f8859b130f09d42b0459b8a52166c0b98f388b3714a42fb859a89ef04ac2fb834901ee14441f383e30a520ccc2c784f70052155c4f881bd0b3723a447288dd027a177c7d9455785da44fa0decb7b037914de06685290bee2394420813d05f23d6c6ef41bd837a3aba27bca17040e06cc06681b1010a49c221ec52903650be650889ef0bc225620e3c2ed087905ce0b984f713fd05ce28d851f132d04ae07b82f10a6e177433e83e905f217c4095817327b62ce493693f50aae166c0e3496584ca44ba393cc5314e231822cdc3b1005214ac1a483d3008614441f38081010e01bc199813f15060af4162856b06ae175444987ab03ee25941d8859b15de0edc6184557840e29a20e3c1c70052225a0e3c3e310a505ce095853705f217c41f4867d01ee) (q (ReplayFast.packedGroup 6 0x15447368897003a1c9c2bd89b290c714a40d988630aa61a6c00e8bcc90c714a40d98659027a33c242fc00904a20c5c0fc8122907332f466e821f19ed20de3c587d88fcf2aec3f348198bde11723f3c51127b64c0432247d3a21220623e0c2f108f20e6c2f7888508ad1ebe43d87ed10920a2c42347a99082488c47247a385c6181239fc19b08f2481c311448f81ee010c288865f00be419c2b48477091d1bbe11c823b16f119de4b0851f129119960b98c6e8a6f066c07b80430a22275c0e1912b24620b8c0a98453260913f647c89030aee2422243c905118e4844481439b8bde1a2a18cc09d014209ea14bc2ed03c504ee07b909b018e093c2fa89b905d2092c135889282570f0c1a340f7808603dc0958297053204ec240847d063206d617483ab049904ee1cd813b0256010c14c829701ee2a142a5831901c203ac9ed81b486330c6409d80f70086144406693db26024c12210c51127b649a40ae431982560c62203d23305310e6e0958043053248cc1a480f7052e04ac02182990842121c09d84fd05e22ce428385fb24da0e6c203841f0a6e04ec07b84fd05e20a5c09580430532108424385070bf649b430285110cc31294325460585260adc15980a28a6f14dc85a80a28a6f010c162825100fe04fa203c0f705e204ec14b812b00860a6421084870a0e17ec93685dd015a118494785b90ba618e490a89f713b212bc4f484d907da101a1cdc0f702760a5c09580430532108424385070bf61774056839a880f10fc20387a30f510e6e178926d10c21a4c42c8b3900860a642308483109e43e420f85370c324e6402781ab0736106c294825104c2214c9b9884709c21814431886b098220e229bc84f10c200a429788410a3e3dac0a28c450c66211c1159283014241849f6829d057e078c2da85368c67314410f83531f410e6e427801b273201c428b885307ae0e6a30cc1af03660824294453790c2211442788391082217c425855302ca0f7416689688a0f0bc424085f11f3513f607b82970256010c14c8421090e17fc2fb80c108fa0eaa243c54b090d108607b813b27b61444980864d0256010c544829885372544486857f12cd08861a483c8836b0be40d3413b8256010c14c822101c206d407b822102a204ac09d8349079e054c0218299052e033412687c11509088611081b5027604ac0218299052e03dc05180a5083e08ac183829a844306d409d812b00860a6414b80f7090211fc210854b06de069c9db8536834f1204110852f0c0627a44ac899111ba089428f81a71de1108614b91f50bed06d609d812b008603dc4dc82f1036a1a5c14dc07102c106d607b89b9021a043c09d834900e206d2142c5cd015106d614b812b01ee0f3c8fb92e70a96033209dc12b00860a6414b80f70536055409d848108fa06d414282510ea21a2c1d5c60d251d0a160958043053204ec23e848101ee02940fcc2c50f4906d60958043053204ec23e848101ee26e4052413b81ee0a6c0aa829702a2092c8d380f30256010c14c84610c4a04ec0fc81b513720804128807f1576197c33086ef13d222244f789c111fa1cfc4d542018a22198c8e241b583f204ec2dc80f70536055414b8151049617ec1a291a70256010c14c84610c4a1a2c3a882510a0e0a74331810f0baa174c23f81b5036206bc28b87af00fa1eac43e887909821f9c1329132836b04ac09d80f70536055414b8151049617ec345875104a2198c2e9842100860a6423f8345005214bc0da835f09fa23720fcc13b01ee0a6c0aa829702a2092c2fd81f90d161d4412882c3057617520fcc13b01ee0a6c0aa829702a2092c2fd8345234e144417c82010756163c2958a0103f2072c4f8807d1de63e946f28eb51f5a3ecc3b68ca4827703dc14d8155052e054412585fb068a469c288863305f204ec83082850756163c0fc89f11f4a2ee46f243ab8a22131c10283170c890a162fd82f912b224ec1428618827703dc14d8155052e0544125863305f226e4095804305321184312813b13d2256444489ef138223f4349825b02ca0b5c27382ad0cee20c441b880721a2181c0f581f50a2e0eac2d889e6827718cc07b829b02aa0a5c288813b07561994105856a8ccb0a6c07b863313720a5c0aa813b075601fc9f6812b00860a64a0480a28757144418b82510cca191209dc0f70c6626e414d8155052e054412585fb068a469c079812b00860a6431286ef075601fc03e81af0a5e04ec45a46ef868a17ec27a82f908c2002403087d30dde01bc43789051122011c4da486f801201841a284f50dde1184349825b146223e443788eb11ea2424273816505a615fc1ea84bf213928c61a291dd1d5605941568047134a24544dd84e705a615fc0f68bc88fa725844a8896710ea23bc4a6873f8d26139c1ea8a728c6703dc14d8155052e054412585fb0a221a2c319873e8ddf32bc11c8cde8c671f4c07b829b02aa0a5c0a8824b0bf61a2c3a8825105760a7418b86330f4a0d148d380f3175a1f9c34986ef12b222244f58975123e23f412d816509820b2c0f691368ddf469c1a280f7053605440aa8297049617ec34587510fa6094415d87e70c660a743d280f30256189427a88b5036a168437785e3131f08e40c846ef808621d44b188ef0dde291c2dd894d12aa43e41d248b58bf60d1445a8db88fcf17ec4f4896109ea) (ReplayFast.packedGroup 6 0x17419982030372144481a809707c60d1c2c984db0a16244448b90730a6e232429680830332230a29bc1b3214e066c294450b868e30542768d3506a634ca276c9970af6262a26dcc211a4634bc6ac8d63031a2c2486590f682e70c24947413d82e604f2268c51123ce244c34084c70b1d12964f88d3c8837194c33a88bf0bc22282161c5110c8613b43224285a45e03da0c5c18b01ee0a1482a924f05850a168328284866b112414c42fd8a060e9a142c28505822882171c17301050a1614282c38316010c36d428581ee11dc0554231a7320c3c510418b8276131c10292490cce2a0c15d85110c96011c004811f031603da100c29920de07e623d928e8277072c288813a8317015c055408d85fa34ba041c2311839011e07b80430a22020c04680bb037a0f9c02381cb027721ac2b3404783f2010c07b8083011a06f41f383470a0a02ec0c58625040203cc250810f08b2115c06181531eca204409d83350f8221cc29480468277020c07b818b03f202341008043037a14141a384a108b2115c061810f02762aec4ea85f88403010c0ad805701864722046c1f90106062c432813b01ee010c004851104020a641f383e901160ccc0468061021e056c8888b3900ae030c3228285063102360fc804304020a641f3833301160fa4041813b011a056c888815f167227b429b8318811b01640fc80f70086080414c8347011a062c09d84a108b2115c0a982e30c720b0c2fc819b04a10b8e07b820103f2010c14c83470316128422c80c307d20f9c2888567271e028a100c18b01ee11dc23d82010517043c052420181ee020c0c5804302b6111c25241f98836010c07b808307c606f4281829903160024288810f079a504c22593b70fce498c2c884c709a201820c5c0f70086062c1f1829908ee11ec052804301ee020c0c583e3053208044dc93b70896504a0dec29908f618ca0c5c20101e6020c07b80430012144431281bd0f4a2aec32593ef05e2030c40881f905320f9c1f48743068e159c1cd818b0a5201844398047808e00a482f939883f3020c10081bd01ee00243d293ef0186136a0dec20101ee010c1718335037a0f9c02d906f2102288a0dec08305c618ec10081bd17b602ea0dec20105c60cd40fc808323ee02b4178881101ee2fa431d85110276010c2c9939d07361774226845505320ccc294850b10d615ac33785b90516023c1038727115a06f43d4428b8b72020c07b8be9040203cc09d862510be0244113801b0d6e0a2c9bc87af0a32213a145c96112fe0a2c4a0450b81ee0b8c1788083102214442c9839b008647dc9ce844d053214a422a8201066a07e45f4813b011a022c02c885f283606cc2f341bd8cca32040de42e38a220804041813b0086193417188110a160a641f383e906661984046808b062e066c18c466181060b8c40883e907ce144407b8be9057226e409d804310d615ac3378661062e024482f80288cc30fa41f38333011e0c642e690708c67025439b80928a1708044dc808301ee144432682e317d2136e23b80a48403020c288815f16720b8c326408381ee04ec038806f0402142c041807d00fe18cc31d863900820bc423d847908ee118402180a5015204e45ed805b00b21f4c12893db0366094c11380ad089a459c2a484db0e4e035c33086df1336276441b89b48e4f369402846618d26059c06b86df0dc61e2c393801d0a3e19845c4894c8e4f25244b688f314f20b2c15083048cc31f6400e851f1712255226dc8e511a2235c42088d511c229ac1ed84db14c918ce07b82010a160bc455b847b08ee010c28880a50f4a1e8c330408381ee080423b84790106174c23d8633061e4a3a319c0f7040211dc041847b014a010c3d2813e810703dc100850b05e201c41a385050a0611ec23c84770c661c9c4378251040e020c297879118cd21be16280a490d70b0c51047278c6603dc10085050a06010c038850b0c72288c1788ab708f611e423b813b0e4e0afc8e4928f04a205442dc8207010618bc29785dd14e20efc1af87a88e4f03dc91782008c6703dc100850508f611dc309c3150b6702642a9caf10051142e07b820108f611e423b850b0052154c29493708aa7142c04180f7040211ec01480710a2201bc2cb850508ee16d42d981ad00be4a3a285c0710a2201bc2cb80f704021414281847b08f211dc09d8319041616d43e980a8863317e42888597068e14a44f88552840301bc038813b01ee010c288829907ce0fa40438081010a04ac17a8333063227c4309819b0e7e2774100825105c6055c322927d13a9080607b80430a22198c10086450c860acc28584a48c2714a42fc8553836606f447488cd11ca04f42f08f3c8633144403880f700860a641f3833300de0bd409580850102021c1f4813b05e20e6c9ce852903660c64061845302a212942a980a32116192c15f8251144215ac2f3c66f0b7229dc33281bd18c62a646408cf900a1154e021829907ce0ccc09f82bd01520b142ea8428863303dc021829907d20bc41cd8529036604ec22c93db2386128442f8319061e288407983e90a5206cc1f3833301ee189419a8873008e4a2430985d50aa605cc7b581450c6631122a9c8e508e2179a023c3e907ce14442b5852903660ccc43185530b3e21b446a8047118d167e29481730b3e05122a9c3e90a5206cc1f385530d36))) (q (ReplayFast.packedGroup 6 0x129484f41e383f606bc18481e2894b0e6c02180f700ae0f8c14c847708f6081c252936c873703dc02b80430736153e01484b387c6474a1cdc04301ee015c1cd84b28a6f0a6422483c889670f8c21ec29903f311dc0fc439b80ae0c5459441eb81ee015c02183df053211dc23d81eb0c264a3a171c029013107ae02d80f700ae010c1ef85e680af017407b80430a22015c89f830706120b8417789130c9a19bc0418299033a07e2041c3e92831015e1cd805701e60024023807b00ba03dc31281eb023e0d1c04182e3087a3472171c90d121e083448593ed057a08ac13791090136066c01488c916aa0b8a21ec537087a0144021924302fe08e467e80c908f60a641f383330f8a3fc491c8d32887b22844778951128e13a41508fb483d70024023807b00ae0e6c079827d051e10f4129819b03d612cc2f58d1d0a9e34fc004807b041e490c7f7454f8012011c03d80c9113a243442280af19f907ae004804700f60e6c68e843d03360e6c02b8009008e01ec02e853711d6227448b890d03d6249c7e382a709d21a4c13a8bc3108914de901820e8967011c02e890b126a227c49688ed1282058c16a84e903da1a4c77a87010df61cbc3a982af1286076431d857f128910f61cd805701e60024023807b00ba4a0c18b8207041610f42598d3f1a3a087c49f8935125a240446544b391d6227448b890d12162324492816305aa13a412a82a719c61bec0a6443d9a3e083c7e3890a87370024023807b07360d1c041439b808e134402b800900f60e6c13e820d023e17149f682bd0bd608ac097826f005202421cdc04709a2015c004807b00ba0e6c44e8917121e0b54147852b03d612cc21e825304aa4a0c2e244b391d60a9c25987b50b8907ae02e88eb03d607cc0fa83171192249481a81ad16a914ae1dd8916896723ac004807b0086144415782a7125217148b393ed0bd600a4a0d443d808e2274274816301ee18945e4892b269218ec31f85ef1252248c49389110d2212cc1eb84710eb90e6e02384d100ae01744c482d3073610f444d81ed0a56320c44c452b80ba011c44d8625040e0c5c129819b04ea09bc45f883d0b8a1a4c0b38475054e1d4c5fd882b100e106c46293490c76177451d88c0887b262402384d100ae002403d805d00ca23e429b89c90a9e0c5c0cd852b087a066c4e58027035a262c06488530a3202bc6ee452b91ae14ac0bf859b1ddd153e4c4820727da235c2e2817f02e2399a29bc3e9206a082c2da8317033606b4297439b8736228a02bc009008e01ec07b804300ae0fa481a820b053216d423b847908f614bc252c1ad251d0e6e032897080af14dc004804700f6017402b839b0c46167c69e84a50a9e245c4a8820d00a224d40bf826f11ad188e004804700f634c22cfc53700ae0e6c004804700f6017469e84a50a9e22bc4a8820d1a2224d407a822b057a22022a7c3010a9e22f44ff890312be24940b184e905aa096c15081ed060a01443818239029d153e2bd88eb113a249c48682a103ea058c27482d504b608341828bc312161c0c422814d013603d443844a592fa243c2bd897087370024023807b01ee066c91884a480af14dc02380f700ae0e6c0cd84792462188c17989a30a590e6e02b804301ee14dc023805d0a2214a41cd8207036606c4013826f0b3e19bc2b5854f0145167e02380f700ba14dc02b839b040e14a40d8826f0366009c288864b0b3e022c576459f833a02a21cdc529068e1344004807b0086144409e87330b8a17ac9f680c90052424c59f941b0d6e45648b38911119239b42cf405781ee14dc0238347001201ec02e8511060e0c441878057057e0af42b4864b0c8a0e6c29481b1027a1e941f3933708f6424a3d2c00900c23ce44c488eb122e0ef48ee4057861e03dc29b804709a2017428885c50f4a48c4322864d00ae4f423d2c30f062214a40d8813d0e671ccc39bc9891e711cce4878fc7041a3a2229bc009008e01ec02e80f70a2214dc39b873313e215ac172863b07360a4c188830f056614a40d8813d1a7217144c48e6d1f8e3ab2399c00900f61ccc02182b705260c2494183e90f4748bc14c473f801201ec399473781ee010c1f3829908ee11ec17e873702e60a4a39bc2b313f918ce23c847b0bf2032431745378a6e03dc02183e705320bf423b847b26511716485893500ca227a29bc009008e01ec02e80f70a6e18cc31e85c48e67018405d45c58a22010c337856b0c9e0a4c1849283061600241a3833300f6020c13e941b07d22d5483783fb0152158406e852f0c021b7c2e28e971b323a9c0018df48dbf378c72a8f8f00063eaa2e2cfed043e171439946338012011c03d85110a6e0a4c184928305ca0c2c19980f70086190c02b80ab027e02a423d829907d2022c39f83188a6f0174004830706220c3c15c82b3056e018466880bb012202ac02e85110ada03dc02b86430c0a48c4013852f027a3ebc3aa8eae89a322844a8806512190dbe02191d2831711e414c405d83160174045805901ee010c14c847706dd020e592820f122d017602e84cf0106062c040805901ee010c2f3408389a2079202ec18b00ba0ccc101804701ee10ac2888633206a025c04185370a5a0f8c1a385930d6e2444492881d11911ade4c48a070cc3235c03288988c67062c02c804701ee010c09485e78532136e23b93e08107) (q (ReplayFast.packedGroup 6 0x3dc0fa84db044b035c02b804701ee010c14c8487060e0c441878173130606c20fac04701ae015c07b80430d0219f40fa85e684030fec31741f58a2214140b983150b5607ec37c8593036607ce1e09029273105ce282939f029209d4064888508b9052637c81b081af015c02e804701ee010c2888625029205cc06b822b25060a7415e82bf0c96191433e923103ea11ec04f829903e622c444c88bf1142230423684b90b76095c18291330a3622f20f9c3d30012047c2b8851104020c142b481f3118e2394467886d11ce197446c80f50b7639420f9c2d502c6098c12b82af03e643ec3b3890283e7058c0f986b10ea61ae43a482250a361672112c88f044a25f2182c5850b0e0f9439f42af82c6098c448890513b225fc50581f3097232b2131c6910d26282a112c0f5051908060b188ef12c223344a3887512aa07cc3498263059e12ec65641f58192295c94740d7829205cc02b804704a6066c138924d019200a41009109044a035c466867710923dfc63740d782c6017416a829311a2231c472884108e21a4c05780d70dc607d418282af0542239c31d88ce83eb07d40f688e30b0e2322149c35f0c1e02bc2798861109e08f411c86e4844b09c40648899114209c441e9109114e0d7c00e860e840305241388029008e05cc06480570336493412985710c4a08042778225113222fc46288a1107a178416b867510621b845b788a6844b09c427588e912ce219c0579109044908060a482710052015c18493ed0a22080403181e1206a1642100c62500ae15c40a4817304a6066c138820106ae010c014804701920c3c184805d0a220d8c0798293090e467414c91f308c20e5c474896710ce02bc1af439782c60b74329814f10621b841cb80af1efe036a1cbc8411086212c0f982a1179108060a4804301ee09c4014804702e6032402b819b249a094c2b8805d0c4a226c44c88bf118a228441e81f30bc20b5c0b38475179240f415782a1055a20c446088a310d2201c37091670c7a02849b380d723e60fec45e820109790d8e1ab814d17960b544b343578dfe1c0c37088350ca628344b38867015e09ee23a80d6846f15448ac883906c63a5410f838d1f1506962e08412829306940a4831501ee010c21e41a582920c2c02b85ab010e1af20a4c14900ae15c402e804701ee10ac021851104f611ec442839b060e0a741878397053202b41e99085138e493422b860522b20d5c2bf813d07c6163c2c981d3046e18e40d288cd1196234447288e7119e08342388740834b04f418081a4846f0f9c8ac83fb013a08da2bfc27b01ee11ec258c04306250d5e02b80f704f611ec442839b0292010c14c9085138e493422b830f060e45641cb80ad053a0174023842b056e02ac1fb83e9110a0f9c11bc13d0602181484283d30ae214441f186bd0b26018c0e98237034b069412b826312c108de46688d11132239447088d708e2058c16a84b1250106961ab90fb0b3a1fbc3099037034a15fc5c48791046a08dc778457f91de05c449641a59d1206942bf461396762e52302c3e90b8b021435e439b81ee09ec23d80430736094414c80570d02144424382e10b4716442cdc3e10b2d0e6e0a4827b01be0e6a243c05700ba010c28886450cde168c2c783df0ad50e6e02b80f708f622141cb819b249a117213dc149008e03dc064827b251e11dc1cbc05701ee010c442829908ba421433e8af685870b14161427b833609ea100c5890c5d052602b80f7008614440a483090d020b9c16f86450b22165c1f08200829303dc1cb8a9d029202a21cbc02922362bea0a4c0f708ee010c5a180a3072e10a41fb839b049a093c18780ad05320fa41f3805d01ee29741f183d300ae0a14297822d0ae2011c21580430a2215ac09e859306ae19bc35e81d30c96018c040829301e6052446888c70cba23547528862829343ec2ce87e50df615fc2438935113e13a40a4448798a2121c279457f988a3a7c38e8e64890f05c410f848710850e6e02b805d01ee010c28885f502d24b9c14c82c50cde0a4c2d1812f0b1e1c942b5439781ee015c142804322b20ccc1cd85f505860b1433783970a050e6e22b80f6850b2214224844b049d07ae49a857f1215015e02181eb00ae05cc142829883d707ac187805d008614441cd80830cdd0e6e0f5830901ee015c1358b61073507ae07b805716c205cc02e80430b360c2c18891ed049a031422682990b8a19bc0f545c58a22020a2cdc05700ba03dc02185110b36094416f86450c9a19bc10086050b8a0d1c1ef83e10ad51816282817301ee010c1fb84a1251e02ac09f808b168517162828b3f0492115a2cfc4eb029d166e02b817301ee0c1c12580c5136e015c18380f7049603141cdc17303d70b0c051417381ee14449f6826727f638bc11585f5057e191202bc0f70086015c1f1829908ee11ec0b980a9251e4fb4137909282e703dc02b804300ba00240f5839b07c60a6423d806102e60af44fe41738736010c07b805700ba00240f583e3053211ec03e807f094a011c064847900c20ccc288817304a2166c3e9826f025e3fa4302856b027a1c9c8ce868b0bba112422285c506be167c45380af12911716466889911ca02bc4b2459f803a4b6c6178c908b37015c07b804307c61e8a0b9c04301ee015c1f1829908f611dc0b944a580e607921cdc0570736) (ReplayFast.packedGroup 6 0x477a158c2b10a41121e29e913488db00dc9fc4449806a195221ec25d2815106e1dd8be4878314fc8ca43af87ca4b72122c54104890ac60568e04834b0ffc0d241278562049a1bac03706e90e6e01b9352872f0b742cf427f948209fa1b1c2e924d90d5e16b925086270064197430185722cb213fc4c5280907d605b8bba804300845da4199803247520b9c011243500961ac8199004a4462095c23d1db103de2ff93ad0bf1015e17682e70191011e023817300ae03dc095847908f6186c267805da73212942c48528808f015c07b812b00ba123c28285030086011c0fa83a5122907d607b812b08ee011c48d84b712220c9423d884508f2249c13280570b72186c8ed801b003a1864464404782e6015c07b812b08f211dc2e98663008e11ec06b85d700ba123c282850308c216e4021862503ea09bc30c84db00364e6410385170a52451c12885710b0a0b24180830504fe0b7c18988f5115626d44dd896f03da194c349836286270c4c4d08a0d06ae2782189c68f0626229c479899b12da194c0f6836384ca0a8483b4313862622fc458835784ca3012189c68f09d6194c5d7883113b2201c1328608860b035c41e884f10ae28cc433887f10a10c0602d83ae84ff082406d86dd0dc620ac406841b0c122832104c25904ca25820fac04701ee04ac23d847900ba14bc01482090892112c62f824f03da09fc09e830103ea226442088cd015e36c20fac12b18de07b407b847b08f2011c5038293003a07d2149c24f107a0a4c424430184fe04ac07b84490896093c23d802908f2015c23085b9008e15c43938301027a234447288e304ca0f743d34301849e14bc332801d1efe0b0e14988a684ff04ac07b805d08f214bc02b848f0a0a09fa112c05118de30cc33b88cc841303dc09584790a5e015c02e848f0a0a0824112827f841616da112c0f7025611e402b84770bae174c23d80470a2216449e386810c720fec22f80c904ce0932104c12b0a0a0f240b941f581ee04ac23c8301008e11ec06b805708ee174c23085b9114e265c4cd884f05b215e413286091342203c31d90d1054225b20a2c1450f6e31120b9c0f7025611e423d80470a2205cc03181f5041214bc0149035044a164c35b42258a5e249c4228911104e2322104c1f501ee01740958057091e11e423b85d70ba6198c282851104de081c0d882510a5241649e141f5808603dc0958505008e017402b848f08f211dc2eb85d30cc605cc03181bd068e0854281847b0856074c0f2908f03fa2894849924d0192136c097818700b601440c087131fe207d491c82091e1907d60288d8f1bd607d40a18c9a84130ee499141f584fe3a346c88241129905ce07b804700ba04ac02b848f08f211dc2eb85d30cc61414281847b0a2205cc294852f221208249e182510d02165c1ad91c103be18cc32684a1090a49fc69d8d3307164a843e44173842a440400481b302e601ec0e98afd027a39dc0288a8118dd05ce0d99035027a34e20a4c13d18dd04ae02186f103ea12c40a4817300ae017402380430532123c1f38009044a01ec095913f010a020429682ef0586231c27e8a0685870ccc16188d7139226942aa82c79d4a1962161c52d06660b0c46a89b3137615dc50342c3a3ba14b416182c70aaa0d2c4cb839302890b0e7528932844b079411288ea83eb05cc07b80430a2207d42588f650b1e0a64095852d08ae0b0c18983570c720c121abc05701ee144458e864a8627066c52d43059646015a161c0570c7e2c8a0fac043053214441f4858f0b261a044084149808614440e9819f02920c4c2c9414980860a64004804703a6067c03d814900ae017424783e703ea022c1f483330a1634f20facd1d1a761d54653414983a6010c0a481f483ab0f8c0ea4257907e31a20fac173008e010c14c83e300a207d44c4866107d2063c2968f3883f3491c1fa41f5931239ea0b9c04305320f8c0b941f3837e34ea0b9c1f5008e07cc0e98043053204a402b805d091e05cc1a38257058607e42aa926700ca0f9c45542c3808e017402b817303e6010c14c848f03ea095c161898907ce26942aa8f408587011c02e805702e607cc0218299091e07d412b81d302520f9c4d285551a75095e0e98129113623e4032857b1ae60f9c19988f5071635620fac04703e6010c14c817307d2074c09488bd07c6272403281f483e701740f988eb02e6015c02380430532123c09483e707d20f8c112c915124a245c1a3855503f3499c1dc83bb1f4507d61a3926683e705cc02181e503c60746042829882e7010c378817300860a64288858f0b2e098c611908f15fd05ce02380f700861a0433e8699053205cc0fd81e101f604ac13a80c908b905ce0218149853214440cf81d081af058c0b3883c80af07d40a481f301ae015c0b98257044907ce18382c282e703dc23d814901ae015c021851102e619bc5ae81b303e62d149cc8df30b2107ce06b80f700ae010c0b9866f16ba06cc23b820926d905ce07b847b08ee052406b85110c8a1ed4054414981ae015c02380f700861a0433e8149062a09d41378172829303dc02b867d01ae07e40a441a5834a104c2dd89408293010c28882990df205242d581b303f607cc2c9417382e60abe575829884af010c288829904c6095c2d14263878a1de212bc2e1210507d606b81f50f6a028c4c380d683eb)))) (q (q (ReplayFast.packedGroup 6 0xfec5ac8219128914ae07f83e300860a641e5847b0691086610f84191c2d03fe4298243008e03fc10c82871a860ee41a3930e843303fc4298219008e010c68883b907761f0442191ff0ff903fe02180470952271441e8043008e12a407f89c510a6090c1fd83fd1c36011c004862d0c5627444e68a3516b2254c106893481ff2714429821901fe20f429588ae87e3090c2ff80d109aa0fc421b843b1e65214e02380430952011c0e689710432010c4bc885308f60a641b383e712dd214e02381cd07fa20fa295c15b01860ff210cc047039a144410c885310ba165c2958971055209ec4bc8f4d092e385242ec51103ca015c567452b8432214c288852b0b2e210a429c0471672183e0658a35019114ae121804700a2183c1438d43239614aa307cd11131214aa10cc047039a010c0048219109a183c428c4a912f1183e0048047039a056c45289710c1e243c0328d43092e3442307c009008e07340ad88a50c1e251c057835b808e360424b8dba843308640ad8243008e0d6c24284d510a2183c028823912a2228407f8d111c360ee431687c112ce410c9cb485189aa12141fe815b0486011c288805104722144143862d1a22134451a85971256262470a485189aa090c0288239090a056c0238d431c36134407f824f115e410c1dc87c089ab090c0238d81050e36ea1adc21902b6135467e827b138a22e41ad806512450d6e28881e506b61a74408435ba11e45441218047039a0d6c63e8b230455211e25483fc89ab011c02184a909a9210e12180471c2a0a1c7a644d58432056c023851107fa271442e88b9015e25748f68a35262a27ec2cb84d5124508660ad80470956073410c883f92f220f6023883d19ce386a41ec497008e2cc210cc0470956090c10c82871e6a36ec6a18493028622e210cc051008e12ac1218e0f1c36360468884910472271445c895d00ca47b410c483985f236e2412cee104720a9451546f38de625423b8c13909b51d1e85f82988aff14a42af857e8cd3245448d83251221130648b891f06762442122c47d0c1a120494742439072011c0e68243098209ec12293551dfa0fec23b80470086410c99987f10d0a083c0f2892b124618b448744c18486011c122935508560ec441c83430ee21e0c53d8e08848b090c1d888390a7e011c0e684ab1cde20f44bc8e09006e2b5477f8785201a0fcc93783ff21021c92121c8390a7e090c1228e0923663bfa122c839008e073413d8245098225e424b83471c3d130602383470f81091613d83fb07fe0ff421582431cde006412290e51e01091613d82431cde0ff421583fb07fe130433489c5076e20e40238e091e0a11b49078385103a10641224669907214fc28685950eea0d9c1a144c184f60fec1ff8e6f048620e429f8047039a25c44bc83670b2909ee02380430951090e77d8839008e07348ac84ab107a25e44e2824313c60d147df87c0848720e441e8547098224f4840841d107220f44e28047039a25e402190f9068e2cfc3e08457076a0ee412189fb0c5227e44128668848717740568047146a17bc4ae89f704aa0b2c12187470dc61c0c0a788b9018609ec42e44c1938a011c0e689790086406c4fc862913f6420420e90f9013e02841e98347167e217444687c108ae02b426083b50bde29944fb483d8922125c7104839808e3c2a07cc0f9019520de1ff9140904f08547ea481d9e064ddc709480f8bee4c0c2ff464f8c9e159a3f7c28704211f9e02394148fcb0f7c1e447d9853211e485f46738ce64b223e0cefd261e38323dbd147068d1ebe92e907e8f534a1c05547a7808e14523d2c04726991de624d91608ecf28d48fc80c88eab112c14c47498a722a9a332c7890cc91d068fb80f68cdf004433746f998b6303437c81a11dad0cae1ff832a8e7f34dc8178e0e8e6706fc66547279e6a194479847259e361c768348e0a8e274c34196400f8e2600540078c4a8e2732ec0088c0a8df3063460646e5831a48e20f9cca703e6347236fca5d06911ae628c84710f4d11d630f926108f20332067c477019d068e23a88070dc22f1c0d180da8d3310d458b46918dbe3dc20b9c7bb1fe20d840d0817316ad1a2e29f87ce8d03196c38d467b806e14fc937465b806a409a303c03507724822085c02b20a101b606e8029040e01b40d8830904de042c05145c788562dca1c3c3b9163d0bee0eb93110e2e2b92155c0472081059633d8387174e1d6c40390bd05560bec303410382c6059408142fb85f6098432d85c88557171c2e182ab0cb519ee34886930b8519de1f6837c8ceb3fcc7f3466f962a43c2332c76b0329198e061815c8cc30b849c2465d863e426232cc027108e003232ac4e90299194e4208a2d144d1936239846914cd18ee01e807a8c7309a4843462380762cf2264c11f024a13242514613a68e37aa307d1ed262916ae11d85aa8bcf14e49d845b78b6e3c522e0c7dd0b0116de29e90ea8b57465c89244fd847613f22d1c5390f9d04ae11c812a8b3f0044634459d870a45122c4c49103f115fe29793c50a5115ee7728d328aab0e2c8b783ff0ab11506305930b26ad12f610f84bc8a43011c18f8a608a1717542ec847d239913f600892ca89e732cc662828719ad13be2bb867a897b0684008817a88df11bc56b44bb861631fa25cc405264d12c601b92fe8943380c02f448f84b2) (q (ReplayFast.packedGroup 6 0x16640f8859304f625e4028823902fe233c0388207114a137c0a780d90dfe066c137880712fe2f4c49740b581fe01bc02381cd0552068c2c68971029a25d427080b1128e15c407f80630012229416a80b5029e1c043c9830312d9053602381cd0552068c2c689710b0e25f41ec8695018a02c44a385dd01fe018c02180090bde25fc12d81db114a058c27482d512da47a42388803101a1bec3df814d091221420d1c047039a03fc4c28263121e01bc02381cd130a098c48780b1018a251c16b85dd055215c407f80630486002445284eb00e640f44b888350e06014411c939a816303142ee82a90ae203fc0318047039a002405882f705fe09144bf821d146a426c4c288a504c613ac487903d03be20c441a8703072e02b4125875f04d6233c0d1884c843b02c406282a9008e073430085f7043a4d042c2890f03e225f210ec0c5055218042fb8683016203fc02381cd00120874254824b00f609a42c388cf03ee25f210ec047039a25c406282a912ea119c2ee857101fe018c05682dc8163031402381cd001208744c28a350be225d44bf80b106c621349ed80ad08ce031415485dd0ae203fc0318047039a0b644b882dd92da138419d83030f5a110216cc0c50bba0aa42b88047039a16144be83ab12d902c602381cd018a08744c285f112fe28d44ba846701fe0aa434180430162092c06582d905ea1a5a16cc0c50bba0aa42b88047039a16342c3897112fa15841ec88cf26ce146c38a40b18012011c0e688a5018a08744c285f112fe28d44ba85dd055215c407f806304a609ac134884d0162233c16e82d9121e16342c3897112fa0f6447d42dd89ca053c37f86e10fc1087606285dd055215c407f80630486011c0e680090ce21a3c131890f03be09144bf85f7213622940b184eb05ba40f441888351056201c3818397015a092c129826b04ce1d4c426892f043a2e42122c0c50be6011c021884701fe0aa48678047039a25d402184a712f213ec1228299078a25c419d896c848b066c12280c484c719c406285dd055215c407f8047039a010c28881d305b60bd42cb827b053225e426e903d1062201c2478047039a0aa407f827b12f2010c14c83c7018a1774004897f0bee11ec281844512da213450484fb06a22f1a062c2a901fe011c28880c523f2098c1dfc0710b2d098e06281db80de03fa062c047039a03144c29397008e073406289850012229415480ff0486010c487807b02521614856827b16061a1c4be846112f2251c184830b03e2137c1df80d9808e07344a3890f05b20aa42b880ff00c6090c004814f0dfe1c04370872f03b608bc0bf88cf0ac206bc9ca884c818b002402381cd114a0aa42b880ff00c6010c288867109d60b743aa8263128e093c05683970dfe1c0438186e10e5e20d433c843d121e01ec094859104f60a644bc86271302131c47881ed03b603144ba80cb09022c1a062c043055203fc14c8461008e073413d8979078e02b44a380090856031423c8447109a140c4bf89b109f6099406c8705141110f60048047039a229407f80630eaa098c4a3824f015a0e5c37f86e10e060b74347816305520b9c26981dd049a4e7c062830f0336099c467884d12fe24bc21e8fc511e2195c43b4263808e073433882a901fe010c28885e50bc225d44bf847904c60a623aac009008e073445282dd09d60aa42b880ff00c6090c81e88350e060e5c056824f077e251a37ec04700121a2492d88948cc71a4c10f821b17bd15e6891824e8553011c0e682a904f64d5441f44a9849e4f6c17485f70336092a252c00900f60b9c89f448f83360912154c047039a0aa448780ff0086496c4c2848f053212944b883e9010a25f40f185771422233a252c0430de2123e02381cd0552243c2528047039a002423d884d0552243c92d89850af2251c16b848f08f217e423b80430c5e12a41fd4579808e0734154890f05ce15e2154c0ff00c6011c0e6800903a60aa451a909b130a2294419846108f611e4426897f04ca198c12780ad072e1bbe8cf86fe8cc70aa407f81d30012426c03d81290a5515e623b847b0af22914125457988ee11ec2268a928a57010c29b42a983a603fc02381cd008614ac425847b0af220cc331829905e20aa22bcc047039a14ac425894702fe261c467452b808e07344a382d301fe090c02180d30a5603240ab8689130a123c14c82a9095208ec4bc816b08a620f2247c0ad0486011c0e6804308c2112c226844708ee11e4253908112fe25b44bc85e1091e1bbc2bc8e371f2a12547be46ef9c823ea424a8f988af309641a983510ddd123e2478ed906a63b8a295c047039a251c12183bf0a550aa602381cd130a074c02184a912f2205c154857912e20f844be452b8856090c0238db51b0236ec37e852b089e3f246d6452b808e36ec6c081cd008636bc24a84a712f10f7612180472702383a058c009016221321d5c3dd0a32202a1add3cb0bf6066c1d542a59dc20a9442c4285a04a060a07fc52b01fe010c4298051050a03e43aa83ca850b214c07f827b0486010c1ad823910d20f2c14c83cd08860a144314869808e03fc429835b048608e413d9355107a2574434824e816325d405888a490d3010c1e5833506910d6e13d8047039a13541ad897890c720f44ae485f907a248a429c3e301fd18ae12180470c5a18ac6f5883d141e) (ReplayFast.packedGroup 6 0x4c7a03cc0470086031407a933307860f1c221833527fa02f45b8847908f61b0c251824f00e201f403c890d113a0bf44938845125602bc2f086691b9d03d6062801b01ea018c05880f3008e01cc487891102522114038802900fa11cc419889d040e199c23c88eb124e4774132813f27322d74361892b17962a3c37f413f808e053a094c043096503161f18129008e010c14c847b018a04fc22180bd094601e44888845121a30cc00e88c9040e06bc0a7c309061e0a5203cc04700f22e8209fc0f5027e01cc487413f80860a6423b80c508be0fec058811509b50316021829908f611e4281812901ea011c19a85f92682243c488890d0d8a03142c28529185504a602383e302520b7c14a830f049503d613e80f507c604a612780430532111407fc0b1008e010c05a40fb808611ec0e88a9c81eb010c259827d017a36b40628073121903160398071108a02bc44e40bd8162011c0219333088602d62518071216d02c607f80b500e6014407d80bd02ba063c09480b501fe03d40ef80b1008e0d1c46887c106a20d6462a8725027e03120a6d1b5015104fe3028502818b02c41218047018904a607d80b501fe03d40ef81dd00a202c412181b104d209d409f8f9b019a04a209fc043027e0a6405a80ff01ea077407d81b104ea09bc575413f81fe03ec04281b281f702d407f80f503be010c09f814d053204b40cd80fa829b04fc0c380b501fe03d40ef814d0b42011c05a81d300a206047e1932b0f8d053602385110b1e14a43088686827f04fc0cd852e827f03d4021813f029a421414c414d816a03fc0ef852f08f21844240824d1f3504fe05a80ff01ea077c0219085053204fc12686110a5d04fe05a80510162090c29784790c2212042698129904a135207ac0b5008604a40ff8805052e0c1c18482e707d22d5414c814d0a5e02d402880b101fe090c02181e30ac2006c064807d09aa04fc11c82a510ea21244b088a108ee0a8c07a880912a904a605a80b101fe010c0a784a5227e0c24185812903c606c42b080c9010a135414c852908f20a92094c0ff0dfa02c40948842829f03fc37e80b1108602d40e3812981b201440ae818f0a5a02f206cc8e311d215dc46b40bd8162090c0238e11050e3cfa05ac0b101fe144405a80bd0b26210c37e89f0817b011c02180d9017a129c42f40bd816203641ee83b1017a03fc031804700860b340f881290ae20f1c3e084a703b220f43988a95203e1c0c218814f00e222e2094c0b101b202f4421857502ae010c02384a701620d249f987250fca04a20aec0b10486011c3094157885602c41ee850d202220f41fa412981620f7441e8995135e0c9480740d9876202f405880ff008e010c09487c104f64d541fd842b08ee0d0c14c88331f9e0f14141884301b215d43e340d986861dd405e8573125502f6058804701b202f409487c1076202d449280ff008609ec9aa83fb085611dc1a1829910663f3c1e28283108628142be87c6825303fc02380432666110c9aa40bd816a011c02180bc81b302d405880ff0a22164c4e488430dfa277a05ec4a7107a27d205ac0b1008e036405a83450f8209ec1fe883d132a278c19d89c4816b002407f80d9041602c405e84d500f6055c02183e9053202d412180470a2211ec23b844d213647e42cb884316aa0a6c297820d025209bc9468250825307ac4a240d9816202f426a804307d20a6405a815d0252111c06c415d80e203fa05ec04301fe0fa414c80b1008e05741d880bd0f822dc413d83fb00e204a20aec051048608e405680b101fe002403d842127b6057442182e9053502f602180b1008e02f42158437108e0f7205ec0510672090c11c80ad008603fc1f48299016a02c4023800903460d0c54881870ee6050436b807b025202f406c84452146140c12780290a5e1c944a48f7f1dda445a0d1c239050904a607f83e9016a002403d83b101b202c402380430532140c3928129034611ec12183dd094e06d406484d500060ac443141b581fe0fa405a800900f60ec406c80b1008e010c14c85030e4a04a40d1847b085608b412785db0f82090c05883dd008e0144142901f030e2b144d8852f00523bb49e68c3e8347010c14c847b085602c41218047066a113422285f90f8213541ee84a7045a000c0288285203e061c562862b0052310a094c04701fe0fa4004807b016a03642c2852b0d09036602380d90b0a4c2434240d980860a6405885f701b2428c06584d5049e0a9206cc5f700860a6405880ff008e08841e387c107e2252c12740b581b202c4278819b07d2011c021829908fa11e424080b521020fe41a480290e4a0f7425387c1025210dc26a8163836a0332094c0b1008e0d243e0824313c627bc4c8862d06a63bb462140d981b203fc021812904162d5414c814d8162011c23e847909021844342834907f2032c3e0824f07e1036627880b101fe090c023804300120bd406c807b078e16143ec87c105320f7423e8479090242041f880cb00521c9412784d50c2210dc00191171321036607f82f50086144414c80b5077d03167768c36816b11e4023850723f102c607f8047039a010c00482a9018a02c40d18683016a0bd414c80d912fa161403d93db089a141c5d140d9808e073406280b100860aa407f80b505ea0a649e5897308c2251c48782d30bba018c12180090a22))) (q (ReplayFast.packedGroup 6 0x111c51a939f11660b24092827f015202c407993fb0b720c1406a87ed0dba283445f86fb09d6052a110c073033e013c058903514064d8c23b929a83e3067c070804e80e7067c027804700e607c423d844d0ecd07c6039804f008e07c458191f901a107c61a4819f009e17ec1249413009e02c40238043001201c49b190a3094607ae816812480e7067c0278073089a17da039c1eb027a14a40cf804f0162011c28881f100e2298c03985db01c200a49b180c908564d84116821d0f96267c0a28c9f22ca327210eca0719323e0c3ab8f9e83e3067c282804f0a2207c423d80e50692133c2c883ce83e3013c0cf81eb01ce14a428285112732424c267830b0b2209341e7844b0199039e282831501ce424a0f5c529033e141402780b1008e14440d980e524824e646f98269019203340a8844d079e47e42c841e386160c4414a41c7834a104c2de89d8836b0a2402841ab816204340524147931e13d203cc9e30ce217fc4ac804700f225d43168f751df208e46f440798ce217fc058810d03a1017611c8db8809f01e4027805d033e03fe24085f7049e0be405dc0eb034d01e602e804f0162002403c80b5060e0c2c17582f105ca047c04d819f090211fc02380b10012049402190a304fe144429785fb038e04f42eb866b0ace072431180fa816b011c34480b515f62e8a05ac043090249f4302829880f3261c02ec04f028e01e41f182070362017405a82e5036902d602e814f009e17fc03c8147040e06c41f18043053202ec93c80b4817701740a7804f0bfe01e40a38207036201c405ac2a50e9e20e202ec079028e081c0d883e30356013c021829903c64814127805d01fe081c0b092df03c202d202ec30703c6010c1f1829900f2051c10381b1035e013c058824f03d60174294848305e6055405d841f016208ac08241eb80860f8c14c8079028e081c3a781b083c7010c1f1829900f2051c10381b1009e011c0da82eb06b6071c3a78528836b011c1258ba3036a1a1a03cc079027e0c240d580b101fe058431180ba80f3013c0cd814707c609a402383090bf61a1c17c83491be601e403881d1854a36e20d5c3e3009e010c20341478356053c8f68147005202c41f180710c4602620d5c14700c600a402780b101e6010c1f18071054a06ac1af8841119a2264326812903a217fc1ad90ac83a3013c46e88d10692078c2f188e503a213da0f1cddf06b2375a0d5c04f028e01c415280d700e60f8c0318029069202c4079852f036a06ac54c81d103b613d46d2877d072209642348b771bae370c6ce8431046a0634468889906aa13e458941db91ba216400e899083a3010c3a341b5808617fc30890ac828f00a40a341ab854a309a0d1c74f0531055e2ff91f70549051e0278349008e010c28883e3099e025c81a830b23da0a641e7859106b61a1a03cc0470a220f3c5d18590809f02c4021804f07c60a6423d807881f73cdc05ec5110ad61544318407988ee01e205ac0b10012047c17981aa80f34a6c0de404f8162011c03c81d3016a093c8f68a350be6053c2ee80fb017a09a40d7801b009e01c441990b708c211dc222827f251e16e41828821141a22fc4cd89d9110e26d205ec0b523da03ec058804307c606d205ac043017a153c0a38043016a0fa427885f90b0a14da05ac0bd016a010c1f1829908f211ec2949398817b010c05e814988f21bc205ec147016a17e430c852f017a052402383e90b0a16d418591b8817b02d430c852f017a051c03c81d326c2010c54c83e300e20cd40ab81a311a2226405788291855068e00e835f015e229a0abc52f109e21846d288410a3e3b5c1a98edc828f02d403c80630086068c14c846108f211ec0ab86190a5e01c40e88a9905a6051c1498840828f186454c852f016203cc10481db113202bc377814683b7007416141d18a5e08920d5c13504a1055e02181a3053211ec23c80b500f2074c023939900e214a40ab81ab05e6071e2c286848357010c14c847908f64e6429480290a2e01f400d847708c2018c05880f305ca06ac3da85b90ba60ebc182820901b61b7437186fb101a18245068bcb117d06ae02187a282af010c0d1829908f600a405a93990356145c03e8071003611dc23c846100c602c402380090d0e094414e81c705660ae415b812102ae0fac17e8a3903a2215c0d2830483a302c4079820903a21aec0948874838f02d402181a3053211ec01493990356094402386870a2e01f4038801b08ee11e4230807903a6018c9b080b101e6002485b811f0e320af4162815707d603141e482fd22d612740e3820903a204a44b089550fea258a0e8c009117e287c3fa88c0838f00a428980091096213c42488570cb20c941068efa82af011c02184a2816b01e40e980430612066c09f8157016a068c14c815d88f611dc2a94157817a0c54058804302ae05740d181b5853211dc94d82e2834714141e1845c82bb066c09f830900f2074c05ac0b1008e010c2fc868905ea0a6422280b482af02f40cd8043036609bc29483e9055d01e603c8050829f04fc9d2412985aa02bc5a692ba80f301e421583b100864c8c0c3854f08560ec403c9323030e2bcc0398043017a21141f180710532227423c80af0a5e0d7a07ac19b035d02f654e80bc80f301e402840c588864cca05ec047008611ec93e80f105324ccc22e8309078a) (q (ReplayFast.packedGroup 6 0x24063809502aa01ea04ac0c705ce0bbc04a40c780f2027c04a826b0a9615e204ac2f90129027e0238686812b01740588b73018e01e406689e9012a027c2e989d30b763d3a04ac9e90baa0252066c0b116e601e402186030531031e0278345139a27ac4ce896314160cec2f180c681970b8489f40a5814a02bc0a785fb0252013c058804723f22c2c5d0863a815f01e40218696814b067c03cc04300f2066c05780a50166068c0d840b3808e078a052c0af00f2013c0218009053211f40d580a500f602ca052c1ab0162011c5d08115014902ce03c8043053211f4014936b016102be03c8043015e0a640cd847d0e964e62057c0790336010c05781a3036502be021829901620024057812502461444027807903360174023804308f211f41a383fd2102032c947929b0262183430b83a723f2093c924856d0b621eac24e80bd0296076c3c88a9909ea02cc2e540cb88f211f40588009024a066c0b140af808601e4023829908fa02bc25140bb8a7e124458040af8086062c1fc409995a247dc2fb4095927616f47a740598582016451040798162026403c810f025e02540148093809e02c404991bd0c750256058809900f2043c097805d009e081c04a863b015e06742e980a904de4a3a057c04701961d7c15285fb1b724e5c17c4079815e02c404c8131008e010c004812500f247e417882990176058422693f504a2081c05880bb013204bc01480928177011c03c80b1015e002409282f10d12010c14c91f9009e026409781310ea2094405d93cb0b6502ee0588099025e04c4027804700f202bc004812505e21a243a8825104d20b8a03cc0b1015e0024092804301ae033403c85f70bf202ec14c826715d5033605880af0012049406b8099025e433406680bb062a0252066c0430162026409781bd019901e6057809900ba013c021824f0532036c1a2923305f201e412780471b72051c4b1894712ce18a47a940db809e11dc10040d781620264097830b02aa0252057c0b1013204bc098804f008e00240868115052a2e84185807b012902660218299014a02c405180470086002420f840d015e04fc04c40af8162011c021800925060266251812280bb02c40238043001212b404c804500ba0a6434380af023e035c0518b590149035e23d85fb04d6030412540af80860a642568047058a19ac057847f0136175a057c0430532011c162866b083e12b4021809900ba0a640238687058a19ac5fc86890bae02bc5ae80d70c36094206bc04701320174344804f01620c543a8939926d502be02780b10a2217ec133824b04a24d8c2d2867e80bb12b405785f901ae01740739081009e010c14c80b108f6071c0a8885d015a05ac02785110b2e036c107857b03a208ec02841d1809e011c0218951109225844b3895512920a6c1eb82090d26139c237832510ea25341628bf90aca157c33588ef12be16e40f686b8838f013c2fc80b10c5e0a2c1fd40d7895a02bc06b412985f205aa03cc07913dd039e05784ad20de035e17c85f902d5031e6eb8ee304723d9a057c05d013212b40588043017609a4057906f0bee093c0a880e7053102ee126824b018e17da057c04700860c3c13385d70cd5017604c8045095a02c402380430012047c162866b053202ec83785d700ba099c126844d049501760218047001202c4022811f058a19ac2eb80bb08f611842dc8bf9009e032402e80d7038e04a405789cb0bc22742057c04f0a2202bc031806501b6078493281e4825322fc2f088c4815f0b2c09480b101e6195492c80ae838f25fc2f089848253266c2f089a0815f013c1a380b101e602bc4308129003600743e981b311c902be05880f30bc2096c3048867015e04a41ac8dac81af035c0218047001202c4022811f058a19ac2dc8bf9009e03cc4a8884912c2251c4b388a112aa252427382090d260f5c0e8933f0dfe1bec40387590c1212dc28c81c683a3013c031881109a1017606485f90086011c00480b1008a047c162866b01ae013c2dc8bf900a201744a8884912c2251c4b389551292139c3498b9105a20f5c401880d0f7e20ac25b84ef038f25342af895e80bb017478440bb8bee15e406882f901760742022c047008902660218099053103fe027829b1a79036e49589270bc2243204cc043008e0c1c335841f08c203fc18580b12536025407f80b1060e0c242568043008e19ac94d81c70b720c2c164804f01e6018c31d809905ce0bbc0ef801b2732145c2bf83050412036c36e86e30df6203430489cb0caa22fa0e3c4ad038e010c0238307053203fc454866a838f02c40aa80ff061641bc94d8094812f0c2c04b40ff808602c40e382f102a60a6423d80fe838f010c02383070cd612b4058804300120a6423d847f0bae038404d80ff05ca047a0cfc0430293120414c4073876e4a92027c07300860524027414b981e0e34644404f80e6066c0f8804f0162032c066854b0be24d8c1a483cb07a20f844d441458a2216441b083531f3e05143e540d58a22164429688d1133e281a039c1f1033e013c058822100524904039826901920544a094073833e013c110802900e6082c058804701aa054c0a891b904a24b7c09a814b09b603320d2c1a5038e24e20a5cad10bee285a06ac0730416013c11080290362145c0cf801b08c202b405880470012032c0648477089a) (ReplayFast.packedGroup 6 0x4fac9d38117035a11d2058ce0b015e02c205ac38b218202ce01580468163002429e8e0f1bd6384c00c8fbb0a1a3f843c3810b032902be3d28e0e814b002418f809d208238647058e151bd6384c6fd920f1fa20ffc39c87ff1c1208ec8cc82150bae0d243008b20813f063435a409d8012416a04dc405043e4c4c9f840978c022a2a04ac3bd03ae4c8a049c0dd165d0246048911a811f446c0478091840e09a40d8408f80124144036c06d0da90236300805c810f0c3c8274085842a0ffc9ac408387264c5a03dc009023901e60048321231a003202ecfc31ec6060a02cc5a70a61014687b90cb0dc9013e0628346808f00248284045a7d6462c3008b2a808719f4542847d101d009e97a850c801301741f3804f00f6144400485930b1e0bbc02285c500b9002603d851100120114013805d0666022c04280950106333c0f2834b1229002602e807b07ce0024022802700ba013c2888915011e021402140098082025428883850ad600241998ea48087079434e81e080130104022805100ba02c40238043001215240e580bd0cda2fe415c8307023e02140b0404580ba0fa402c804f0a22164c02281b303f60242022c04f0a2201642c7859305de01743a183e70d7a42141a38333010202548058045017a06d446888d5118e052c75291dd06a63382022c0b1008e00245fc8045023d016602c807b0a5a024c02cc05d07d206cc013805d009e02c402380090a220f9c19980870dfa020404a808300b227c406c85570196047c5fc80bd058e127202cc05d0a2206cc01383e7010e020404a8083066602ba013c05d009e14440e9802705ea0fa437e808113e20f9c04280950666020c02c80790366029203cc02700ba074c027808505ea1bf41f4807901350166013805d03a6013c04283e905ea1bf44f88a1a804f009c02c808d012701741f48207012303d4294408d9d62017203cc05100ba1414078927d04ea14ba02cc05d07d2013c013834700ba074c62c80510a0a011c288852d0a520f9c26b809b01161a1440c92b5012a055c0418cfd1312025a013c1d3009e144403d859300ba0f9c02c81d300ba013c02380430a2201e4013808b27320ccc1188309061e04fc04186890cda27c404e407980b2074c027805123ee27c402e8161060e1444023804301160254041866d0125009e02c8333004d016602e83e7009e0d1c0e9805900f602340d98051066601e42bd91f7028a0352046c1d500b901660e9805d009e144402c8c730b260f9402783470666095a028c05d07d2014202cc98918290146028805d0a0a0f4c02780b10a26024404683e7068e0ccc04d80b317ee27c404f81b900b2025404581b3140e087406a80870ca621b446a88e311ae23a409e847302ce12fc34a84e705b6066c31085dd2139027e0278091011a02cc4f8805101360024288805d07ce011c041809f00c2022c5fc81b3140e1a6c7a040b38122014402781e50aae1294064409f80ba144404180510122023404d83e70666027c01480af940e029646a8a691d4a334204fc05d0a22020c0288091011a026c1f38333008e010c10381b1061e04fc336809d893a334405e8ea48137013c288805d07ce14b42948207033606bc042808b03ca27c404a8083012f011c7a080bd0b9a2fe4051409580ba0f9c09d4093817a3d02046c0470d120bc4046409180ba013c288858f0b260bbc3a1808d80a2011c307405181ba0142013c04f0a220174042802700f2163c2c982ef0c0901e6296804f010e15ec03c89c91316235c28e87371a7101e6043852d009e0d1c03c808d11a222641a880651a69023602783470122229c2768065011902461a8851d1a6a019445e408783ca14b40278347122e249448888c90a3a01e66af83bb07723e7a028c05d07d2021c04980510162002403c8125024202cc097809080f3021c04981e500ba141403c8b43008e010c25183f708a64204342804f0632066c5e085610a59024e028805d009e02c40238043001214445fb86fd227e032c1f38081060e049408f83332016072c336809b013a128c05e85d9093a08dc75289311272250c2b788ec810f01e4028804f0162011c02180090a22163c2c982ef0d0e114c251809280f301e403dc3e900b901e602880d104d6017402780b1008e010c004851100f202942c7859304924ad431c812d027a01ec98a80b3024a047c04e83f9094501ee02785110b2601740588009010e09441f380810262402c08f8121211a0c0407d407980a20344135804f008e12940f2807904921a244f88d3d009e158429686b7140e232203cc04f094a02c445985790c460c2c048405180ba013c058804702a203040a980c307d202548fc80a503ca27c47a5804f03ca27c403d820f00a234bc11d80fe80a3013c1a28f2300f2014204ac05d008e17fc3a1868880f724ac612890c80f3013c37984c1047639a202ec05d00f2010c9e9405d812a01e402e80af24fa17dc2fd82eb15f5017603c8043221e025403d8079015e093c93e805d01e2069c17c80970169017602e8079015e49f42e9824f012a0c24138809f034a0be47a740a5809e011c28885930b1e47e4269409586de01e203dc0790086474c03d40939742049203dc079008605240528079009e02c4021800900f617ec2fb826b05d6092c0a88bf7023e289414c813501ca024a03dc04f0162))))) (q (q (q (ReplayFast.packedGroup 6 0x1c2c08a81170cb604f49618e08827b32a40b98cfa822f32d432d81731a2d04564f983b101662862086c3eb1bf226c40868df6810b0214705410b8c1604f40ca4085818a02d402280850216386c2488114810b37ac00c8085022d04f603d89f308aa162c9ab4117821604f2042c1171c36124430593eb0c16042c7048e151c1a403c042819c832b1154984412d81b63962066c035086503167058e0f018a02d406640f5a0564ba2066cdeb01ea384c7e587830f8a3f8400c832101fe0332087c0070cc903360ca8cb302d64a82062c0451bd603140668e0f033638447068e1501cb0edc80940c5808a02d46f580cd018a066c70740c59c1e042c3e28ff10f8e0c8407f80c5027e00647048e1701ca485a062c60b064204fc08580ff0f8e3f3c7e18e0d1c2a031445d913c81cb3f0c7068e15018a0edc0bf810e819b500c70740b59c1637ac09680e5016a033209dc53900321d8490787c70f8a387c1ff8fc31fe23f849618c93230a361c10a91931875033600c8e1102760064066413b81b24cb48f240b5816a0396072813b1bd5068e1a8801903460da491341a3867a032a0cfc0db1c9904b602280e5025a37aa0cec53d147e22ec5664009801241320cdc0090f2d064e00493b8831700248a141738012064a0b5c0091fad059e0048a6082c700248d14157801246820a9c00921c5053e00490ae82970024825414980122e1a0a3c0092111051600490d6827f002428a412d8276006409680d9003204f67e5850d0f9a1da42aa8e12825b384c0968e16827703c41ff840500be385a098c6010b8504b629c8405261a45ba094c35123e24ab43b183b10f8646447b240cba532032a072ce0f025a00249a68321208204a470580d906420e2c7068e15076e0392096d403008904a6004934d1c25048e3e687690aa9043e3ee9392808b37ec0228e1881830ffc80740918d8248a2022c10f008a37ac060854702461f3c39e81251c5648dc72c406d812201b2092c1252101048e9d9811d01e90306022810f1bd6151c8ac8e4b1c92388429f80c0823b002418e8a60821f386402280af00124ffc82591430a660fac3e38a7f1c1a28bc70a40afa2b2383a052c7af0635024e0048aa0808b382c70c8009014a02bc1f58deb0032011470387f70a7e01746ff850d0f0e1c2c65881931a1e00d48778dfc808b37ac05280af02460114087853f09221f14345805d1fe21acc71e8c93031e08548d58d87023a403c0498c3a824b0ffc8f0410f9c9e390c0c78351156a38aa022c0450a7e12443458ff50e7a403402e8e1f0476403c8cc8ba5013e0ffc10a8439187602a406e8d8680bb14fc08740459c86042c21a8b851706145c3e3915d1f9e1fec1a7834d068644f41d883b51cae0114729920f080a100c86d87bf0c02203402e82330c11048e0528117015d04767f8818d023a46bc0b98e22822f386c29f8ff5201a045a08ec18d013e1b9487891af14b208cc11f82a7044607b45c08b7f20d9045e1a4842b174904568bc8e16821f10d42c4410d8a7e45e2057c0af1c3103ee1a8921c81eb14fc29c8e52801b002400640d7830e4e9a057c0a5015e37ec6f58e1b0d161acc704823b01e902be05280af1bf503567de818303a6061c8b591f30ce218042f440af821637ac05780d501f61f1c3e2850d1f861f5c3c38e0d1c26060c1c58187031a4b8c61b8d110a5a01f42cc86f50ab503566f580fb1c1e002408587c71f860c8428a8a6101fe031606a8fd9196502be6f580d7015e383c085850d0f0e1f147f087cf0e7a45c4062810d103a38948d28d88821b00640ca934f2541042e29f8e1a81f708ec70440d79bd602bc7078009063e45c428a8a610a6603163e387fb1c3638246c08e15159a4c1c10c922c815f08ec1208d8322e23882052ce0b015e031405280d71bd5039e1b086a081af08b407d80d701cd03fe1c68b012362165207dcdfb01b21f1c7e180f5a002384206bc65f013a142c19093310941031605280af1c16386406b822d0a720fac6fd87c70a1a1fec07a8a7f018903d6004831f12d64cd206bcdeb01ae039a078c019018d039e00c8e1701b7101406340d781b6384a062d1bb00b902be70580a501ae02bc7078321018903960048a37254a4a847eb8cb281b700249a6865f09420b7c7d340d7849e45c470740d5a75e3852027c04f069102960528e18818f47ec898901706f22a92052c0a51bf6031c6f580d501ae38b47198e1d086a14e411d8acd0f8e3fd435a81751f9e40348f292fb0685035e062850f1c1a10d406c87c71fea1fec80680d71c11036629c8e1281ab382c06a8e0d086a385c7048405043e49ea06ace0d01aa382206bc23b259a2b8206ac3eb00be12841ff827d200d03363b08e0c819738f471f8e1f043e324a063ce0b1bd602bc06283211c7639147108539071608ec4a786b50a1a0ea40c68787187a4b8c03e8d14818b002428a90410a6638347098e1507160edc5a492a5223a30dc659807d2541030610f823b159902960528e191bf637ac18f8e091c2208ec0c7809d0182384a061c42b1379030629c86b4817b063c35a40b18476087c0c78ac8814b386470580a5016237ac6fd8e17080a006405e873b2442409a05ece17246e3822058ce19014a02c470580bd016b384c29c80b50a1902f63d28e011be2391c7248e21043e13f461e834916ba) (q (ReplayFast.packedGroup 6 0x9c02980191e1e00540358cca856f062c797406b863a0ae2029c02700d60adc18e80f3001a014c01f42b9801a014e0298332856f004400c83b909262a5480f842b01e631a46208daa85131e8439e87991f8646bc0ba9198841b0c7c155406b80d6009c14493ff063e006404e820c8563006477d42898a8a00640a58f0c80d701ac01340d580323c32035c01900d60352106ca7d1e25035679193ff1e2901ae249926b03ae0eec29e87810f0e106c3ee85730b01009e1068d3701aa009c1068037051201aa14dc22d1f7a08860e993c70b2e0f841e5406b8d4617743128eff1e5608840354289806e2efc21586ab0e7217743128eff00d619f481f9357045a4494798406b8c0e2efc23286a30d9e40ac3f183b927423cbc7f192eb03ae01aa141d4110a19087619c93a727d6061c13b861f043a060206ac027041a00dc3518fc301aa088e7958eff05063cca06ac03701a90876a09938880d701ac2c183db09121a3206ac3b9204e08742a2814b1dfe3ccc78780d5223a3cb210ec6a31f86088a106c027051200dc351821d041a0a6c8f2853d0a7235cc1108d6a853700dc81587a10d4645048f283ff0a7a017c0ca80b50126063c14d8d54832b35b46a681951af1083601b86ab0dd20dd4813871b0e1e40ac3d08493034e35c45b5818f2002266491281791a9e08bc11a81ed0436083489c8b190ea6042421893ba843b00dc81587a10562087415b85330a7a14e458c814b1ae610ac6ab867d25da4d5c6ba42b7806e479210ec093006e409c39d902b0ff21e848a083ff00be087469942b1806e124c0d38d408513009c0198b9f205e1aac351870f0e761ddc3c486e905622efc1dc86990c0e124c9358375051610ac21885e706fa0e1489883ff064a1bdc15b8289016a063c83f8f8085130f6c019828917fa1e3a15bc05f20fe0adc15c80b5207e063c11691251f090ae67c192191f1d0ade7ae82211eb10ac601380330d561ba481787890eee2efc1dc86990c0e124c9358375051610c42f3837d0a6644c419283ff07b60e1437b814b17623c54789878f0b42010480593c6826304c454240d590021c6c06a42af845a5032145c4931fc5009e013803705160aa63a48f2c854b0d1c04583cc8517009c145429d863e059a145c54300f63c72013c027051649fc01b8aa68517009c145429ba5da35ba145c1031a69009e01380330d5640345cc8033000e1e24145926b063a0a5e1558f22851700cc00387891e423f347864027804e040c14b83a105150a5e01986ab201a45041ff805f1e4a4bb478642939e0e4bb477d428b906e41fa013c027063a03cc01f800c851309fc003878924d63d02142c3ff0b390a0e0c791ae84ff0e3c13f41bb8a7a2a9a013c02703763c320cac18f032902be29e80ae84ff14e47f2420f841e1a7a100c23b271646bc7fb91990bda06240f34027804e06ee079803f008d040e18f809c804f09fc78e82010d56001c3c4900d004e4bb47e68ced19d620dc02f402784021aac3748103000e1e2480690270e361c3c1c68fcd0e164dfc350837d0a7a100420183d7004e138414192251612060415381bb050a060c5b282d304aa207a142c1030f360b4c12a80650eba04241068bd6850713841eb8187031e06341b2877b0f722f9c5f793a717d509fe2498f1c84f708e48bb4275802e2a9a132cacd02ea1ad2070c0e126c60324215822d0509098e11d85be84b708e421b8af284b30ffc02f8a6c84af0514787424d87fe0fb43d442458032167a121c23b220d081e1038cd28047005435186c1004508fe05a8f18846f005465342338032008e0c68353004508c621583ff21c9089605a8f2e84473bfc799938b1e5d08860c780b4843b34c45be8d3e81ab08ec06a421980be3cea107c8271fb508266348f1503c634ca103c05f199d08060178033194d07ee29a914e83e3006478741e38022063492a8c0283bf006400a8cc683b710d494f805e80db01b400641d586ee0dc45c541b5964606d43b741d18832017a0e3d23d256506f60188cb2836b10ac2428486835708f45b641a7886a3faa0d2c5a10ad1068e8a6850c833f087c566419d8c3a41aa0cac21f244904f61c6911e827700ac006412d877214ec08bd15b0d510456554915b010904461a8801924de48241b486a0821b00d455340d9806a49ba065d0df0f8d03061c280c120fd03162a681110b91030e1168acc808b01146fd40b59f863f3c33e85450306060411681d3207e45d42cb40af83ae2962042c3830f061a9a022c085008a02bc18e82ab01264ffc70680d90a1a1e1c8548e131c2a34441db814516ea32ca057c1251c3502160578045808a02d40628085022e032c6f68e391c62387471a853f1ff2087c3e28ff51b0a2b347f8900d045a12f45d280c31871032e0868019022a067c096853f0f8a1f3c0658fe120560ecc1b58b10825b063c7158e591c86101410f81a31499045600c81150259045e06280b5010a011408b8ded1c7238c470e853f031e1f143e38ff50f763f0c80692c3174a361421591cf1c5a400411685fb137a18048cd8c38822f011406280b5010a37ac70d853f092204543e28ff51fe24034708818f192604ec5848ba508560a9c0c7853f0a1a1e1c38587c71f8616e44cc86b503da08b40e085ff0e5219c483190b322250456248853f00321f1c2868fc30f0e) (ReplayFast.packedGroup 6 0x4bc54683ff202e0e1403081b91612063c79593e31e7503a600f80b1004e011401a86a320ea1a7c35f80070eee078c0e88215043e086458b82330856469c6368f31020a037407480d31b5e497c8a98f328433087c0a48f1d27c63c920e8c035000e1ddc3128fdb037208649008b170856469c55f838503a2405a10cc03b157e0e1480b83ff2386011c78e41e3806a196c39d80410c4a078c10a8209951a0ffc06341e3800e3f6c91291070422168c0c48235054207041d6828c82e32a348be8bda803f009c00f8170836f0ee401a80c7000e181c5df8789064a19da0b8ccc7006a05c4665810f0f4a333a0b8c035169e2d4431283eb02e233245df86070e92031c218834d0f1e07420b8c31f0f4e14cc937401f805a02c401386250092009c05881b70e3600b4351801f02e23c44789818f0d5a46bc78c8f15016a14847864171836e1c6c01680070ed60114312838d15a6405c1ff91c303a205c479582231e3a4b0c8e78dae82e300b41c6901707fe1a7c35f81b70e1e10140938171032a1c7c10c8f36832b31c402f8c7482e30e3480b83ff041e023c0b89239042a02ac054911f026603ac3fe8a75275505c60c781711f7236c2093cf2500be3c8200fc027008a06dc38d802d0d46007c78981031e1a0ee45df842b234e3c3c95b8435014f36ac78c804d18d208240c680b4809b446c8c789bc80931a7c36480070fb614e41c781bf0aba3f6c026821f024d007e0138045005a1a7c36486bf000e1dac3c48625071a42e4569901707fe470c0e88195031a48ac00f8049042a029a0e8c1f508d6001c3c483b9177e0d341be84d907da12bc24c8bbd0f6506560ca8c73041a31aa0cac027008a0e3480b83ff238602c410781bf032a3c740818f2c832b405c1ff8405032a3ee40b88a74832b03549128215015602a409980dd01d636b43fe8db481ab061c0b8911b048636e45e28db68163009c02280b105620c740a38015198902c669880d5016234c20b2ca8d020a0e8481840b18162059408e85211df60b2477e40b181623c020b2ce690d02266208ac14b1df502c669880b101ab00d43a48f02816302c43f380d51dfe16842a185490a2e189408a85dd02964f1c8aa8d3117523bec0e98f07080a4f9425c87630fe610b421883310712059208acd310b42045478486990eee1acc10e41158a86017c32f818b07fe159c1c28f091df6431434c40d58162148477e40b19a6200d49d48aa6814b48f434c4097876e4bf204ad2f70ea501ae01b81ba80a70edc92b403f836a3562013c053003200fc01391591a65014e013803f00a600dc8ac8321012a01648138d5902ce01aa04ac03706420164813810f012a059c93f850c812b1e946b9406b9aae14e42864059876e14f408a4053807e009c029818d002234d402c9171006e409c035871b012a45646a292c31aa9025667f8d01235e0292035c323006e00440c690272456043c38d8095235602c4035844f07f2010c04b40b183a21dbc2278d76812b33fc04a821f03a2342a052d21f1a19025e00881bb03290166013803f00a6016469a4095806e34040878d0680b31e9402c8011006e34cc0878d3a80a7014c00c803f004e0c8404b8095001a4d941618d550af6063c9218a58812b006404a40978032025402c8d32812b45646a94053807e009c0298c1b006e025494e9171182229d460b4095806e01643d28c19021e307a035c09500d6409c53a873b031e2b9c6b7409599fe341468680b11a15014e0138779007e014c03cc3470692110c3784053a2b203cc6a38d53006e014c6819027021e1cec6b08ae703a23592035cd4f1a9633fc0c79255235500fe0139159007e0914013803f22b201ac3d2803303c61f9c104810f1e8101ae8ac80330f4a31a40878c7080b31e940a594030a8a029420a840b2722103c2d787b6807f00cc013803f00f2006402c809707720b1403580d5077202540a18239052e2a4421583f90ede09ec0218f831ff23e3a13dcf871ff23e4a04ac3b90ef2372c6e7818f04f610ac222809526460a646e681d30a8a19f42cd93c684f70fe41fe876f008612145ff8dcc80d70ee4019806b1b56035620b903307f241fc242842b0571025e013803f00f2016416291590032035402393651b560a5c78a4059803200cc079915904f60ee402982c705aa050c11c82971522411c21581d307f20ff43b783ff081a1214204805903061c6c36992f280b300640c3817500b21e94a10882d1f1101667c88f93012e016216ad1591b550b1e1dc806b1b5509ee8ac80d5008e0d1c9b283e3079901e601f802701e609ec5df842b00f20b1a168c09d1e250b1e01983b9022a0c8416383b900661a8c36792f284f703cc029827a852f0eec17d427b80661a8c7e1832105a209ec988842b06920a5a168c32100660b1c55342b9870a28a201fc027007e0064165403f804e0ae401f42cba2b23bea164c3b920250ae6019832101e645640298da905721b440b38f04858f14e49d581671b650b16190806c8587105c05242a588a20dea01fc02701e63bf41a3834908861de402387f1054a00fa15ccefb021e3c0a029c7790642003491a803f01160a62013c0531a6e014c01382c1002a329c19990810fd60e141ff82b88583006469942bd866642041c283ff029614cc8a240c181821f2215cd27f228901ae0a192d080a7))) (q (ReplayFast.packedGroup 6 0x36a421b8b6303e201420cec12f007a05445fb81210762020424f80e105310536026801f01eb3bf4075c31f029d035678480b51e09013e00f804d009e3c3c77d80d5006201f466340d5807a011c786806d0d5636ac21b823906561e72036d0270e36054488d918f0da9013e00f804d0486035401e80471e3a03cc031804f00fa332a027c625008200c41c6804f00da1a8c07a8187044a3cca06ac243009a007c312819d018e0ffc20280d501d6017c13d808d229614343e787c50ed21cf43eb814d1b6615546dc414d82a203740a686d484f74f7c29c8db3199e083e09790dc81d701f466940d5818e10141ff803d001a03cc0318031071a1c1c81580f500da409c10793df0eee1c3c38d80d5247249cc0c1821503a608b4054941725f203ac32e419d803e013401e800d008e067412dc07d199106760208031071a4cf409385490339049e1ff8405024d090e00f824300fa3312121ceff04670e3401890170e920ffc2028f0300be3c1a0f8c3ff153d06760df819c83973bf406bc173198901ce29e8072809f0e34018820f01ea1ccc79793a71e590136027804d003e035c8ac801f009e013406b832102d6077a06bc01503e20c740b58cca809f013c8ac804f009a011401b81bb056d013e02780d7008a00dc00383210b460b42087c1671e29013e06b804f008a00dc02c810f0f4a1f9c7a0418186a606345408181042a040438d40d7809a3c3c022804d01ad06761d481cb11ed035e01b82a9006e3bfc11980d70b42087c0ce8f3084674e8493740d781ae48920cec54300be197c1ff92c10acd013e026801f0466090c9a7834706923c3c1e1804f089e0c6c24d8411099a096c0ce912c84b7190c9a4864a84873c34119c01f008a00dc0268233269e0d1c0b983b104861e943918237021e333a119c04d003e3c74190816b0fce08ca121d3a1006e4a5c6654237800e1e241c6870b2362405a119cf23199214f407f40fd86420032026c045057a0134008801918d20134057c01f00fa077a03bc01f00323c340b981de809b01140268ac7228101360578045006e124c03b80fd205645049de9027034e168c215873b009a078c1ff82331e2e087c892922b045a31a44de8daa8467017c3248f8c83c700dc815876b0f121ddc24991e5277e3f02026c03720561e24029914107fe078c02f8f15006e40ac3c48053204e1c6c9de842b0ed61ddc8a083eb23ca10147e0869106a6013465141e3806e40ac3c48053204e1c6c9de842b0b461dac3bb80fd1f1237848f28fc106a601346504077815e011400f82330a8a078c03b934f1e1901de2498077219e10ac9de407787d63c94850821f080a2c342d08077070a193a0f1c545092601ec78682370b42017c32f81e2846f3c34249803716ce3c82119c233046e16dc7864237892608dc29e917921d63c9211bcf231e9205cc586838d19a108ce2dc8037046601ec2998007230108ce78684931e4614f48c4900f07fe049a118c17319b108868408285066502be00f80af0032087600a8efb028a331210cc16b195502be022801f092600dc057832304323bf481580670f421d241ff829300be3c0a10cc0af063e124c01b809d04032d9c78141e387fe460c2b3411588560132057cefb028a331413f81150a863c0a033caa5205644c404287a10ed60fbc19d8312804f10dc5df401f804e011400f805700ce054c160406780ae08dc00f4057803e009c022805700ce054c18e8015199a063c05781d185563342061ccc9199a33542a391cf19a63fe465540b1999a151c0c785ab19a5019e033801f002a006401380c30089019e05881e300ae007c00880190002009c022862503a2019c1dc83391e2231a478c818f015e3c542a2867d044204bc12d93231b5610ac06e90dd150a04142e7804280cf0ee421a86992042019c3b9877709161ce43ff86b3040107460ef801e80af007c10c805707720c74000813f066614cc3b24057803e009c0228057002a0064061c1d1198d015e00f8011003231a40138045003e006410c80b1043a00546638f190772015c06192d91b55030e09780dd21ba04141ff821523b210ac06189bc80af14f429c8f151e2619f42d0916b22aa074c12d8dab01ba041402b93ed03c108761f58339002a00642ee8289047610d49e091ef07ea0ffc2428cc7025e001486e91ed08be3c544ad82aa8433078c00f8015004e011418e93ff028e33220f1c01f0032009c0228f0d027705240ef401f803e02c418e813b063a1c1c074c533027d023621a823b0f8e023406540a786f20ddc810406d8476409c121871b0e76086c8d78fbd1fee062455382cd051a14f40ec872f0e99007e00f80e91a66009c022806d014e34dc69c91a70462470a053c0c707fe101469c8d3f0ec2029a036c027008a01b401d80471a6901b60588d35194e34e418f8031071a063c0738a75182a01b467e40e9803e34cc013804501d2078c0b18d3683c7329c69b8031071a4ac48e140e98162009c02280c707fe10140748a8d042a34fc02f927f1a7614343e28acd0ed21f5c11d85551a8103a60588027018e10141ff8625194e34fc0188049014f017c69d401f804e011400f80e9014e07460b18f0e814f00d432d80070d461c6c3bb81491e1a0ee45df8699256e10ac05340e9804e011400f80b101d2196c38781e3006a00ec0e88215043e) (q (ReplayFast.packedGroup 6 0x1ae1f1918680cf004c08040598ca20312028c53f092e19ca026c23d2589012600f8e70804739d400fc0230092007c19080150032456403b40238092005400c80230126007a024c01f0092055c028404980ce01240268045006e014402c87e71e71019e024804d003e014419080d51e3e05cc01b8007154e168c29e806b22b2023c788405180da0126024801f00c6014419080b900e9014600f8051031e0124011804d00c607d404a8067008a00f40048f0f01363ccc111823b0e3603ec35a409b81ca3cbc1a8818f016a04a43848763071a05ec19781f11995019e01b8066812b063c78e809502e608ec0d486b50e664e842908f2c812b3c7479981732686332c9d08031154d014602880231b5d0156190816a80a30124961871b0db208e441d8215035206e40c78a7500563fe4011801f006e00c40228051234e10ac05f814100aa04bc9f18cd280a33cc46658a8d157e107c212842701020e8c1d24049812a01241908051009a3c0407282ab1e09025616580488127095c665405180920c8400f80930032005409182c300a1024e00f8efd01ae01240c0801f01263bec0188237029a4d949d4408f846e14f4100407782d6331a036c023009a3caa028c16b19b5012677f8023803e014400a80230092000418e816b029e0114249809703a10146028806d00460c7400f8063016e01d6033803701a901b601180090092008c18e804d003e00ac01e902b008a1e2402982ab1e710126011831d00a2013400f8049002a05ac05880c2809302dc024802300a2007c031807700cf063c9129027042e086c387871b0faa45b40bc8999030607b411a81d90e5a0252024c023063a013400f8049002a069a024c01f009a01440118009005600f402293bd08561c1c29e8f1f219e3ce2011c0230022006400f81df00fa31a2011c0670092063c0118051003e331c03a8f0d013636ac0368037008a05440ce81d3180229640dc853906ee2afc78980e1074501b60c790270d4645b4036407582e6007a033c049031e008c03a876100ce0d44063804507fe10141038a8d042a48e4384870f1fe23f3c3b48fc10f8901d6024818f0046014403a82390006031c7fc8ac90d6a01141ff82150a72082410340758092008c00f807502e632ac0ca8c0906c2417406383ff080a081a03ac049031e008c026801f199200e403a81b318d600341b088d280eb096c00f4049809a3c440118051009a0124033809b018e01146d883ff080a333479d812f151a017c86e82151e6e31bc1c580748093007c0268023199a05cc78f402380a2013401180310d463f0c9618fb9043e18947888f3b071a000c99e80490431008e0188051011e40ac3518023031e04448bd806d97c608fc78a4023811e00c4026801f1b623c440338023008a01b4637408f806207e404780e718d23c343378aa7063e06fc29e810f1e25039e018838d0206039c6388c6b24de14f42908c72811f007c0478f0d01d64d3c78a40eb806206ea047c01f03f200c41c6808f02064d3c093933c811f07e402681fb01d6023c6da40eb871a007c25880eb008907ee1c68f230a7a07ec093859484330ffc02f8f3683f3007c0268f1f1e220c7c1c681f904034d3c79c41f9803e12c406a4195809a023a028c01f00a20c8c10e8194834f05ac666419580a2013400f8f010127051466280311fba06fc0498f0280ef00ac004405185620604028801f00ee06543b68cc500fa319a03bcefd01ae0c7c0188fdd037e0274781406b99d233c414e8cf280a3060403b8051063a007c0a28cc5002a00c403580d5829e0112035c18f092601ac0d380d50d45078e21a81f880a33bec03b8067008a00640ca801f198a01f40288c6680cf00642498066832b3bec00a82328303013478040f5803236aa033c03700ce078c7f54077809a007c07a8015002201dc0c08173063a08640478c08830301dc18e80f5002a007c0b58cc880ef01dc07a412384623d5207ac0f51dfa007c0a28cc500620c740a78045204e124c8b68feb26a23c1207acefb003e072c00f812301ea01120a6c0471df9048e1c6803109262c3455283ff1e0e017c10041038a72453a057d0d903b1013e0d6923a809b007c02781570099026e9ef914a812300c4655404f809e007c026808d807a0022027c04f048a02bc027c01f009a013c0a6808d01223c3c079809b1e1a040c663812303020634286809f14b2452c3ba822d03a6505c6d541818a6614f429c80a71e2a3c4c78c85a10cfa298a091c18d091a29d40e9819d1b55040e0c680312416001c2468a750e361ddc0e98dab030608b4a0b409b8c4a05cc66380310092040c7894091809a007c04d818d02463c741a98181199608941c2807515a608543b180910209048e0b981951995026e026801f0136048c1a980c720ba0ffc2028181040e08945468385042a01d204dc18d063e05cc04d819519a601ec04e8533199e2e5c1c5920f013e1f341ff823b0ab233520cac31f00620e34074911e824703cc0918cc9018e0ffc0938a8d0b46085438886e482471894018838d0092049c80b408d98d2090c63680c707fe101463a81950a7202342868fcb024631da121cc6b02e63024018831f26360274638414d9df6013c77f804d18ce01440a64225831a2afc0dc928521e1014600f8051198a0606018802280a306340c081d3033a) (ReplayFast.packedGroup 6 0x39bc0038043045215140a5867d077201a410e8e7100be197c36581b700260ffc3228865188e4764352842b06f6363a034c00700d21214973827d034648345b640698cfa151401a83b906720e0c56c878108563f0c14d903e8087069c111809d1cb639bc1dc8233044608dc00381a70cfa04c402185a122d6074c0344043800e0ee473881b7002639f45368c4709721a9421580431b1d04c601a83b9000e0874354850d154e068c51b83ed0eea04c490083271d31010e542903f008609b40a641319fea42ec3e8845b085604c211bc231044508ce73e82631cfd08c618e82ab000d088e0d3822284530ee401a8a191d0101a601a83b9274601a20d3d159009a39cc7388321000e0ee401a911d034d08960198e0a844700d474084331ce9087629c8e7884334bbc9728f6c842f0e145564117877200d408b81a2842700d41dc84910a7e0212062c3b906a60312106c3b7146d082694d85eb151907e6374873903f1081e22c85fa840320bc31a90390fd1021e0e49291010d07ee18a890680cf085403341f9a01a04261438495039e084c1578108834306841b0850d0f9e1f143b487110f76148a0fbca8d08fe04120fac22913f9065600c819483e3054408f41ef892601120e5c0190395079e113872083b317b43fd87c68397004464241bf876e2dd20dec3a1066d06ae3c286e90499060e0188cc4827f02ac261923e826f0a541598086825b17043e34097806e125c04b409d8046398a003ce7b027e001c09b8e710642027468e803527ce06aa04ec3b71ce20c8404e8e79223a00c4075c16b1971001e09b80eb027e3a04003812d1a39059e0098166800f39c4190816b1972026c018838d000e4ba20b3c3530f8e3f3c1a091a902f504b601a812c827f39ec73a813f1b1e10dc51f413f9cea14f40b381371ce2396c0c18a3f085603744de837b26c608b40a08d1d200a1c5c09f4183a36637aa0b3ce7b026e39c462383b70d8e4aca09bc1371cf504f622983fc826f456473a853d026e0a0c68e41378a7a0edc18e814f008a00dc24986a881e700ec1cf8136819700c413a40b3806e409a03dc03124dd01260c08aa6808f4ffc079804900f602cc18f80470202059c9954047863e051c04d831f028e143432d8047005600f46a180cb194d03ce18f804d009201ec0a380b3001a00ac665938301e501ee03d8044816704f400f807b1bd602cc29c853d003e39ec2908e7881670c7c0a3801f0a1a0c7c0a78d1d0136196a024c18300920c7c0a380b3021e026c5534049809204f20c1c07b1c1504f60c18eba81970e341e0407ba7fe01ec065813d1d46032c03d8e81027a0064249803724ee0d220d9d3690efa368a09ec0bf0cf6013479a40cb80f6032c08790ea80f704f4875853300f506ae04e8e78834f059c73c419d82ce3b0a0adc53d1cf5053606e928e827b013473a801f009a3afa093c1ef03cd032e0268f0e817f013473a40af8032005c65b404da2e2500c0264095806232fa02bc031198d01460df8e5a809b015c0ab804d00a20c7c7048037041a3c2c04a84971df62d9c0a64095a2c602548404079802e08da026c13d00a21f9c02b83c706e6433c215857100c60c7c0b3932b009a01e46c08db9033a36ea03cc23900f238647a992c51e8901e611c8fff01961ad42868acd0f8e1a4c36c8fc3017e3ef416781ef015d01367658d9f1bf63b240268ec280a345640288f05027a014402b83391df638248b691eb039501460288db5027a01446dc8d9f0476360429e8b6d050e36ec00f8d8e80a30144762805702ae049c00f8e7a80a304f429e807900a23b2470c8f5304722a6a028c07900ae05cc028804480f31de403c41279c2a3d347a58101024d04f60ab805681e7005c09e405180a203cc0d5934701fe13ca028c0f30e4a3c6c0288efa82533fec78c4127850e06aa07ad2bd035103a66e780191b39015ea0180f5058603a40ad81b301ea083407481bd00ae049c0d3405781d207640b180450252006402b8eba8253363c0948e5a83b3026c07441d19cbe005466040f5a80603d20dec451054a26f450b911a81eb45c407a41b381d2507c0d4cc69002239c209dd127027503d69ff80f51a3a03d416080e8834f346c00c8d2682570e6414c40f581d204ac07a419d850e3ffa0c0c23b04c903d66c793ff01e9056e1588e6e827745cc72f412ba2b203a409581811df639c411c80011e3604ec0ad4181825603a400c8e6f0032039c73f809b063e051c02293471ffd056e0228143050e0602095c0e9000204ac98e8f5f1d0614fc00a8cd902c601143928143092e40247e5412b81d2060c0ad812b0002026c0b180450e4a050c86992d282b73c64074815b02c6026a0adc23d008a07340ad872502864694524873516061b7c83a8a51149e177c05f4195802a33920c1c32901d1060624b92d282f74c34197414d82ce3c0a09fc03507764cea094c2971cf5049e00f8d1c824707bc16680af853e0974057410f8a7e3c6a081c38b08d9040629e853f1e9903ee29f8f5281d30c7c07480b3154d03ae29e853f1d6d039e29f8e80818b0e2c06240e5806200d465340e18a7e3b2a06bd10b0a19035629f8f0a818b2b7c1964083802e020a061c03b1cc102de0fb92a681630c2425d409b83be4b8204ac40b081d024e01b81bc811f0c8409f40758a864fa2036c53f0735)))) (q (q (ReplayFast.packedGroup 6 0xc3c086c1b1223503de04786b481d309bc0824099811e2962019c0e906120c3c07b807d024a3a2c08e810d04ce09ac04c8033064204142554033824a010c00581eb052a0114019810e823b023c07480f71d1601f4092804306120c8418f800b02461d042fd92a3094619740778029030e1ad411c81eb023a00d4698412381d209ac509410d9d160c8418f85fb02ba116207bc321063e117c127812301ee048c190824f1b5e023c190831f08be04346de8d930476007c5b68acd1bb23fd413e8287042a40340b88044821b10d4086895b003e1852091cdb90642093c18f845f026a048c7b38ea10472007c4ad807d02d104d60478321063a3df4754926f00fa00d46b44123886e256c11c8f08821b10d44ad823b00ba3712074c07d01d103de190831f048228544ad40e9864203dc091824f063e117c02180e912b6043409a8181087610e47b0418186420c7c67f81851b7d0436047831f02d206040868191086a2a9c01a8d0283230c846d7410d811e0604190831f087610e40868d5c82d3023c190831d02d206446b480d91ef90646047831d063e10dc7bd80d91acd05a6190831f1bae34346f480cd1bb503a6190831f01d205a411d82390366375c6868ae31bd105a6190831f02d209048af877d030b36f41c38dc482d30c8418f8f691ece3dd40668d4e81d30c8418e831f072204d411c81b31bae34346f480e9042504d6190831f0322370a08ec321008a12ac0e6810f823a043a091c07d024903de07b807d008503de03e8123001603dc125812f283903de00f812306420c7c3a080f72672049e190800b026a047c09082b50296018207bc321063e1d0400f81230016132417280f6824701f4021812502460c842558045006e073408ec127023a25ea093c08f063a1c9400c87068247043c022411d811e0c8418e926f1485044604481e0821f0c8418e831f006e3bfc77d8da91cde3bf424980191555041e04781848207023c9374101811e46ca07dc3211d7d01a6047803500d101be037926281af023c06b40f5811e1c4a078c08f0f890386047850c807f34c404780f1050e125c01b803f0ae2010c69280c11ffe3f2c96286a922261b9c40a8235076a40f41008106807f00dc07080f5036a00fc0818d7c81eb023c6928043006e038469f8fcb0f0603d4879926f048503d60708d5125ae3532060c08f018103c60708d4281d7023c811403fa2b200fa073c08f168d03860928d2481b7023c55340d5847e3af205ac2670e19023e05a80d5003e39bc04780b481ab02d404780d4818f006402140b5816a036c75f80e10a723b0c0638ebb00be03c472d40db816a0c8429c819c818f14e408e8ec2816b14f4762405f87fe101402f8ec6814f00840478e811fea403405a8e7523c22e941ff84371b1e023473880a72366032c6f5820f197102d6021808f0642031a053ce71188e03d41a9836d0e25008604780a7003e036c73a8007171e0ce401085450ae2010c03186250f8e3fd47e7900d01d639fc33e80b501ce08b411c903f0bf2363c215834316320fd41d88045090a165c76792e702d2077413c866081cf1f1c7e18b6d01ce2b32075cff50e721f1c7e1823b03c610d47ff91af23323ef4245812703b1039e0918fbc81b70c84047801f0086031e0468e7100f203aa053c625008e08fa047c53f0a7a023c00f80a7047e39ec290821c814f023c00f821d014e023c00f8007033639d2053c0a7011e007c11940a7811e029c1f5801f00860c8c12c80c7013601f407a40a7803e0872047d32b0a7e044479f810f01ce00640238f290202023c9c180db1ea2029c11880fa814f029c21a93dc811f14cc0474111821e039c00c80470a7e3ca40ea8110848702346ad421b8502086c108410f811a043a11fce73003e3ca211ec53f236507be6fd8d9f00063aea0e9c7230a1a1e1c0e98d2f1a52014c68741d383de074a11bcedb1dce3b542248d2a83a71c8c286878703a62ba476f4233811a39c2033c18d06a6019c37242318b4245520bfc8db12ae05fc48e42298126055c072422388a61502110d30d15e9076e1a9835c827b013477e41198642003409e845303b604641bd420d8c4604140a092ce83b704f48e38a5483a70ee49be41d187720eec7bc41a7802e409a05dc38d017504ce097803b0e8a2f6a01ed0cd007a07c409984a280ef01dc6994079806201e20d1c08d1a65056e29e820c80d30ee45538a37064e01a2019ccfd00663602016ccc7005a34ca08ac7c71f8604540d140cf819e10a205fcf0d011b02340e8801f00860c740a78deb017e074c05281a702b608820e9c1d1011a007c05f8043063a053c6f5821d044107460e8808d003e39ca0e8c08d003e08c2092c01f008501b60368b330fdd02368ac808c8183005401791e4811b1e34060854721020ffc99593ff0f8a1ef40468f2d1dfe1c9c798821f0b9102367fa900d21020ffc56d8045011a14340e8878703a60ccc1c2812525c6350a0e9c1251e51074678e82831a6d069e9fe87fc8183039c021831d029e26c473a831d001a00ac060414d8062294a079c50101e502be05781d082971314251413184c2198a021cd1d0086011c73940a5873a108c83f4043834e010c73a4069a47a4802021ce5b008608a403483b9029a151c0a5803507720294098414d843a052e0ed8e7e82633a6c88e8eb280d3) (q (ReplayFast.packedGroup 6 0x127c242816300460aec14c81650d5e08241ff809c80e3058c09f803300460aec10a8173025e021c27f81b3254605840ce83ff098601c41288133028e09cc2fd81c7003e0662043c08701020a6208dc5450b25021e0438163027e00cc01190d5057608540b981b9025e0104282846109b605940e186af04a609cc138820907fe10740be8071028e17ec0cc801f0246071c27a811b12ee222c46f885b132612fc151801d803a2ae20ccc163013a0174242873d17b609f40cc417d806605cc0dc8163070a158c298817d090a2f6c13e812301c201743ba90110e7a08447438e831d0a08646c8419f80ba1cf40ccc2111cdd048e00f8199224e367c76981231da905f60be809d821e02720b2d29102a6067a043c16300460aec02dc4a30265008e019812f151a0414011805b209e49f418a830f0392079c14a81b480b72a34011842503ee0414097803b03e2037c15a8295062e1b6c0ce40238046054402d40238066058c0978087038a008c0d981648047054c01d812f020a00cc93e8a8d02c604fc1ff81f702e610a426192a3024204cc03881470bf6071c00f802301f643d473f41c789ea27944d68367138506d60b18bdb0986128a0d9c4ff099614220bec05d01de1c44806817d07e6072a043c1fb010d06c65ed82b3026505de298805d0e223f9c37c8176835b0f9c55f41a59d7a3ae46cf8ec918ae076c75d41a1951a40c4082419f874a06720b0c161006614220cec203157d06460238ebd257e1e1c0df4139863a053c06540ab8272437493a80aa827f04bc01d941d049609ac133810481970604692405b82d604bc09f805a811f023c065407b811e01ea0c3c08f044101e60478078830b023c8554115811e04520c0c08f0505045e047811682f7023c0d040c5811e0312096c08f0259059e0478166817b023c05e4171811e05ea0b6c08f2489021604780848107023c04140ff811e03fa04fc08f013d05a6047870a82bf023c19e415d811e204a0acc08f1635050e04791e4826b023c8a24127811e4b1a091c08f2295047e047924a823b023c5664111811e3fba087c08f201d043604786a881f7023c85d40f9811e1f22077c08f1fe903a60478fca81c7023c54b40dd811e156a064c08f06fd02a604783808147023c1c1408b811e18da044c08f16d901f604781c680cb02540814063811e067a030c00b028d017604787ce8067002c0b5402980160032013c161023d006e692831f07a2028448c400b8a1e006c013807d00c6002c2cb858f03fe078498a82ed0daa009c0058065064201f4031850f0036165c2c781ff262a17fc0f082ed0c660c7c22c400b80fa018c032801b00661a0c33e808900160174128802901ba002a014d1f7024e00a202ec321063e038c0778e8b04d6081a014c321008a12ac02e400b80520224045801b0a1e009c051859300ca1a0c18e80a90b4206b412880c909fe0e94005813913fa0c3403040c980ca006c3418089015206b433e807d00c6032412585f501d203e2064c06500361a0c04480a90a1e009c05185930a4e19f403e80630bf619740648b3901d3048c18681048153006c28780270146164c032807d00c62bfc134827704de17ec054865d01f60322054c26904de4f2c83e40a380360194341807d00c6044203ec03300fa3492032c07d00ca028c013801b0a1e043c05485930b5203a417882eb0da903a606e80e9005103ee0828b3881d30c8418f81ad021a09443b8845680cb028c01983211a4a009c18f845f09ea47dc4e188b700ca2484054c2ef0221028e01983211a4a009c00d831f0a1e165c2c781ff262a078417082ed0c461b540228d9f08be13d40a188b6804f0c7c0458b0e803700cc00d80dd1b3e01f4013405b80162a1a013c31f008634941e881e501b2006405080fb1232009c027c1e91dbd006e019831f0036013c044807d1a4a00a40c381b10a2e016c050c3b907763b7a02dc08f0086036400c831f07a2349407d898d10aa016c1c283db064a26fc0508105126e011412f828b1579028600580410142018483092910b7217442a480a880b7269c02d910d014503660f2831f07a2349418e857b03a22462054c88314be273a027c07d00660c8418e831f0a1e00a4027826f104604140518a1d00b615ac0e9823680bb1fdc6928d9f02b2206a019c07d01d20c840928043063e00cc02e80a91ece3da40668f748153023c190831d063e00d49378f551ebe0e1c7ab405d86420c7c6a38d491aa201746a74033811e010c08e80d901d23504047832101d23fd4806803301ba08ec5668215015200a41ff810d08564a4a08ec31d1a66023c01980e900860c7418f8035009204547bd4049811e0122087c0dd22360434190831f085e02a404492b8821b26f450b837a81d300cc074830706120c2c124810f04561b5417885f90c160432087c0e906120c2c08781b1223600ca087c03301d209241838125021e182c5ee9359280245542fd906f0b5a19b2087c0e900660924190831d01ba02a405193cb24a503a6019808901d2043c0748089024a00cc09a82510576047209ac03301c609bc0144123821e04740278250823b0374190831d0016143c18781f502720afc94780610116132c21483a50c2211340d2816c821f03744fe8251048e3a2c9ec40e9811200cc0878251048e038c064815f01d200a2087c0330112) (ReplayFast.packedGroup 6 0x134004808d1d79002604680cb0f4a00240158ecb02ae37ec24b821701f1005e01b8e08801b051465f4007802e001c190800d005600e48ac8049032a036a00bc023002e001c0ab802114aa0ffc229808d00520c840b5876f0182009a014ce1102be382a013c01f09e6044466940178042295400b84171d75005e011802114aa0ffc1908ec1004e005c0b58cbe804f0d440b84023804e001c01180190052050a016c1d7077a038402e80e9020e026409687750e7a1f7c11d8235045e062434a9115067e06141a784e3087e1ec43ca90d1106a086c1ab402780463b140038019007601941db803300fa315a011c007009e00b40138ebb18ae05140088022804f013c0038085011a31a40c680711e2e087c0134071803e0634010822300e23c62016c0790346013c03c8085011a050c11280010059021604681a880f30214692404fa2b23aec0278021000e007c046857b00f21c9408c812880f3013c046800700c200b40248021003e046478c404f809e00cc003808d03be0272027cebb1d8a0024199802b070a056a014c02b01f90086014804d1d7a008403c80be8043013401080a702b200043e04029814200a40548095009e32fa054c0290152315c0198d2500760064042c1811d7500ee9af80da8053029c0428239004a018c0108f510052023404480ef01c204740228f1704fa1b5c01d8215041a334a035c06b018d02a605380a10152004406d8095006e02ae0008dfa815308e404f8024814f367c053808d1b55029e0508103012200dc03a40a586420234634814f022a34ca051c321001a1064591811321b901e602680791991027602b8142810b02748ac8b230002121404d8001009a0c840a782290d4e02143c180a901460e3469983b91e19028e0268cc90772329a04ec09d008a05b4050c04d1cb60094739409da2b239c48ac80451d763bec6d5801f00523c6a043c1431d85020613e808880ff08e408e817501ed01d6000804480e308ec07b406f847604c2035c13b006602ba034c03300d2349202dc001180d013e00a80da807700c40d34029850e0562013cadd01e100960538e6e8037006c00f80211cdd003e00780da8037000400d80af0047025406d401da792036a00dc01b011a011c75e401b811a04e2002c43701f5000600d8005000206b455f9337003900160b1800500022afc0fb814b003b06c4002c001035a2afc0978005098a0a6426d801d02de058c00081ad157e0014262829903ee0074019812f02a6052410a84db090a04fc01183ff08fa17ec04e801f0349008e0b1813f000206b455f8005098a0a640a983a50d5e04bc00e807f006605240fb821509b64a6c10484810f3e0acc311806f028e17ec0d2801f04b205fa00ec15300022afc00281ad098a0a640fb803b074a1abc9f68029018500160a4801b02a6001200dc001035a2afc54681f713b50016011803b025e04840b1801d00860094002806103fa082c0a3850f00d6164c00d402597b60a44147803b025e048400081ad157e132c01282510456082c03a83a4804b000418a80c30016064a00ec02317b60a44147803b025e048400081ad157e058c020803300fe05440d98147053209440028e2f08c2136c12980ed04de4f2c27a89e511fe222c46f885b132612d4156801c80472f6c13e803b025e048400081ad157e049400f803302a206cc14c81f7042a067a000c023060e00045ed8291026500062428023025e00ec01384ff0a02130c2628a8d01620004030812f007614245fb864680032a3410a929b01a600ec0978023060e0c2c0e48027014a13fca0e830903720ec40278173006605549578509035e188c06893a704fa10ac02d810d000201c46238e77004a39ca038c00101c5016e72d8eb90cea3aea027c501008e0f2a013c023060e0c2c0e4805b0522150c31182f102a62d4c184830702c608ac0d04023809e04bc01d802302c6009c13e82b5052a0494040838526be01c424293ee81030204011812f0076018432340818046058c097803b009e009c15a8295024a09f49f784850c8218f49af8071070a06741f48567039101c605487831d723f7c75f404f8046058c097803b00c205240388141009e0ad40558bdb252a121425181251a4a3af49af83b901464b543c0404f80c2008c02181b902c604bc01d804f042a4354040831501be09cc11381c92536054c94a84290a0a191c2b181768103018402782150046479c0dc812f0456094487e819d040a0204079812a81030524030804302c602041e58299098a04cc092811b0036051a040c385008614041ef805b024a046c692912726be02843bf80c880b7058c02d404f829201840b1802323ce010c097803b151a04140fb929501be0a641288009028e0674102850f07be164c00d812500b5006e69291270036036475f81b7009d01c60b18023025e00ec3118121056a0a54242812500e22a341ff810f1d7d01c601d812f0242188c15a8295093e058c03880df04ce089c94d8153019d01c60118623056a0a540928d25007604bc090849f0c4a052403080430456070c12890fd033a0a641cc8ec3048a035462b80c51d75008e01182bb00e2054405a86ea80e3054c01d812f00e204840198623026e127c31f813f004608540b980810532059404384db0386007c13985fd0349021e01d812f00e204840198623026e))) (q (ReplayFast.packedGroup 5 0x439f4015800e0174359871101c22ef4020800d003e02e404f90f10dca484c15381ed04aa0b4c358872b1dfe070411c821f02f636bc7988f2b00ce042c004400b800e002c79980e11e1e006400a8c6d0066196c69b4015800e003402e86b3031a46bc77f400b801a007c0058f1b1ea600640708f0b0cb608ec6a1809f0051002e005823d00e9002e0208f1901de403400a800b00ee00d40668ba5143243b40044015801a01743598c69031a46bc77d4011811a0036006801d00222e7405c801b1d960054015c0ef201a47841e08a19174a12dc27083d508c61d6c3c5839501b5005600a801d800e3afc00e802b1d7237ec14381111d8e00b465f802f084e41fc1c2806d023e04d40ae8215035500b600681bd1d8500ae75c8dfb003a07bc077803703f100767658045057a124c0068ec31d76017c087401580020252008c0071d7d0036003800d1d8a011c00480151d763afc0708787037e014c65f8dfb028a01849af80110375003600a8ebb003a001c02380091d7e005475d8491019a05340068d24803b062c7654015800e005465f8ebf020202aa00ac32300d601440c8801500120e4c07080e900ba03ac07a86cd0f9a1c4406e817904ba02dc0258196802b0e4c0c380e900ba03ac07a87cd0e2203740bc825d016d0046008805a802708b404040099ce6002466480150039002675e808d0012004c7484009801201d2009c0e1008600cc6268013000202cc6f7402780f6332a011c08d01350086003808d1d7d00260b68f0c800f001c08b8022800f008c0168027000e00fc6888009000207ca004c0a1005a00ac011802700ba1c446988021007e34448788c1500c2329c00480a4804704f4026802b017e00840118a5507fe114c02680d5005a02843b78f25043e0162011c02700560494011402d800e01347908027000e045c69d402b809a3af401381171a49009e02a8027005600b465c8009046500b602a8027006200b40a14031811a077a016c05502ae024a015c0071cf201540038ccf002a00c4043402780aa45640134029806631e2013c0071d863aec0048cbe8047013479380231ce5002600483ff01050026070878707f612140b44007800e00240268e731e1a006407080ff0cb6332402a8d34804703bc39c8021009a08ec7fb8063013e1f0479280a318d5001e05080070f4a066c78280091df63c2c04b8073076e3824662807d00c2319a003c19b004e002401180070172063c05e809900ba03c411a857b0e221eec00c835102be039c64981790a4a118c0f6806e8047008c0038021015a0fac79c80b91e2200b469c402780123aec013816718ad009e03480648013) (q (ReplayFast.packedGroup 3 0x34000801f002a03bc0238009012603940038091086e001411c832a800f001c0a8803d00261b5200ac00d0002000a005c021000e3c3c00080268007008c06d4001801a023400a800b001a007c0018f1b01de00048068e0b092a073c215800d003e03a440a8f1b1df61c74044808b045a19c42ff4003801a007c00a80ef201a017439e86ed0032000c0008045024e005c0198d431a624a840848cfc802f003400f8017003631e200bc017003700dc06b401781d21e0c05c8b41006e3f340154003803600540818001008a000c00b401b801a000402e8045227601fc77d4015800e3c3c00580070032017400a8c6d0066) (ReplayFast.packedGroup 2 0x47001200040128e5a80030044002800100ae000c007400580160004006801f000a023c6628cd70206039404980ef013e40341168239174a171c04840058016000c000800d003e302405d8c78800700340008003000a00040c140058016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42643 : (runProg 6 (evenMask 217) (s42643,get4 s42643 0) p42643).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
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
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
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
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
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
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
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
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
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
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6487 := (m.poolC false [20, 58] [63] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 53] [63] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6675 := (m.poolC false [53, 54] [63] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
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
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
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
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h3 h9 h21 h37 h50 h51 h57 h66 h67 h72 h73 h74 h82 h83 h85 h89 h100 h101 h111 h114 h115 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u80 := (R u112 (R u96 (R u72 Z823 72) 96) 112)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s42643 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3856,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z1238 96),Z4714,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2138,Z6692,Z2138,Z2138⟩,⟨Z3052,(R Z7416 u83 83),Z3052,Z3052⟩⟩,⟨⟨(R u72 Z383 72),Z4158,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1473,Z5430,Z1473,Z1473⟩,⟨(R u112 Z2287 112),(R Z6835 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3252,(R (R (R Z7511 u21 21) u82 82) u85 85),Z3252,Z3252⟩⟩,⟨⟨Z638,Z4350,Z638,Z638⟩,⟨(R u32 Z1638 32),(R Z5788 u100 100),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2478 112),Z7058,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3464,(R (R (R Z7637 u21 21) u85 85) u89 89),Z3464,Z3464⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4546,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u37 (R Z1896 u33 33) 37),(R Z6307 u89 89),(R u37 (R Z1896 u33 33) 37),(R u37 (R Z1896 u33 33) 37)⟩,⟨(R Z2810 u51 51),(R (R Z7295 u21 21) u85 85),(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3663,Z7754,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),Z3875,(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,⟨Z1322,Z4926,Z1322,Z1322⟩,⟨Z2179,Z6744,Z2179,Z2179⟩,⟨Z3103,(R Z7437 u89 89),Z3103,Z3103⟩⟩,⟨⟨(R u74 Z504 74),Z4206,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1521 32),(R Z5547 u100 100),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2340,Z6874,Z2340,Z2340⟩,⟨Z3318,(R Z7537 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R Z666 u73 73),Z4400,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5837,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7089 u82 82),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3510,(R (R Z7655 u21 21) u85 85),Z3510,Z3510⟩⟩,⟨⟨Z1005,(R Z4586 u100 100),Z1005,Z1005⟩,⟨Z1969,(R (R Z6408 u83 83) u89 89),Z1969,Z1969⟩,⟨Z2867,(R Z7323 u83 83),Z2867,Z2867⟩,⟨Z3706,Z7784,Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z247,Z4058,Z247,Z247⟩,⟨Z1380,Z5176,Z1380,Z1380⟩,⟨Z2214,Z6790,Z2214,Z2214⟩,⟨Z3151,Z7459,Z3151,Z3151⟩⟩,⟨⟨Z544,Z4246,Z544,Z544⟩,⟨(R u96 Z1559 96),Z5701,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2364 48),(R Z6961 u83 83),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3352,(R (R (R Z7572 u21 21) u83 83) u85 85),Z3352,Z3352⟩⟩,⟨⟨Z724,Z4458,Z724,Z724⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z5983 u21 21) u85 85),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2708 113),(R (R Z7116 u21 21) u85 85),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3564,(R (R Z7678 u21 21) u85 85),Z3564,Z3564⟩⟩,⟨⟨(R Z1119 u21 21),Z4626,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z2009,(R (R Z6469 u21 21) u85 85),Z2009,Z2009⟩,⟨Z2965,(R Z7350 u89 89),Z2965,Z2965⟩,Z3763⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4110,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1426 32),Z5368,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2242,(R Z6814 u83 83),Z2242,Z2242⟩,⟨Z3190,(R (R Z7492 u82 82) u83 83),Z3190,Z3190⟩⟩,⟨⟨(R u74 Z595 74),Z4294,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1600 96),Z5749,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2406 48),Z6996,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3434,(R Z7602 u83 83),Z3434,Z3434⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4502,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1834,(R (R Z6124 u21 21) u85 85),Z1834,Z1834⟩,⟨Z2775,Z7140,Z2775,Z2775⟩,⟨Z3632,(R Z7698 u89 89),Z3632,Z3632⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z4670,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u112 Z2064 112),Z6549,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3006,Z7388,Z3006,Z3006⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3861,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z1245 96),Z4721,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2162 u10 10),(R (R Z6719 u21 21) u85 85),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3078,(R (R (R Z7423 u21 21) u85 85) u89 89),Z3078,Z3078⟩⟩,⟨⟨(R u72 Z391 72),Z4166,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R Z1488 u21 21),Z5473,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u37 Z2304 37),Z6843,(R u37 Z2304 37),(R u37 Z2304 37)⟩,⟨(R Z3261 u111 111),(R (R Z7516 u82 82) u89 89),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R Z644 u9 9),Z4366,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1644 96),Z5801,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2484 112),Z7064,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3489,(R (R (R Z7641 u21 21) u85 85) u89 89),Z3489,Z3489⟩⟩,⟨⟨Z990,(R Z4556 u100 100),Z990,Z990⟩,⟨(R u37 Z1929 37),(R (R Z6349 u82 82) u83 83),(R u37 Z1929 37),(R u37 Z1929 37)⟩,⟨Z2823,Z7302,Z2823,Z2823⟩,⟨Z3670,Z7759,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z3879,(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨(R u74 Z1352 74),Z4940,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2183,(R Z6768 u89 89),Z2183,Z2183⟩,⟨Z3109,(R Z7442 u89 89),Z3109,Z3109⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R Z4216 u100 100),(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1531 32),Z5563,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R (R Z2345 u101 101) u111 111),Z6917,(R (R Z2345 u101 101) u111 111),(R (R Z2345 u101 101) u111 111)⟩,⟨Z3322,(R Z7550 u82 82),Z3322,Z3322⟩⟩,⟨⟨(R Z694 u10 10),Z4414,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1727,Z5864,Z1727,Z1727⟩,⟨(R (R (R Z2675 u100 100) u114 114) u115 115),(R Z7098 u83 83),(R (R (R Z2675 u100 100) u114 114) u115 115),(R (R (R Z2675 u100 100) u114 114) u115 115)⟩,⟨Z3530,(R (R Z7659 u21 21) u85 85),Z3530,Z3530⟩⟩,⟨⟨Z1015,Z4594,Z1015,Z1015⟩,⟨(R Z1973 u101 101),(R (R (R Z6449 u21 21) u85 85) u89 89),(R Z1973 u101 101),(R Z1973 u101 101)⟩,⟨Z2873,(R (R (R Z7332 u21 21) u85 85) u89 89),Z2873,Z2873⟩,⟨Z3718,Z7796,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R Z269 u8 8),Z4074,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1405,Z5247,Z1405,Z1405⟩,⟨Z2223,(R (R Z6795 u82 82) u89 89),Z2223,Z2223⟩,⟨Z3155,Z7471,Z3155,Z3155⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4258,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1572,(R Z5712 u100 100),Z1572,Z1572⟩,⟨(R u112 Z2378 112),(R (R Z6973 u21 21) u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3372,(R (R (R Z7576 u21 21) u83 83) u85 85),Z3372,Z3372⟩⟩,⟨⟨Z746,(R Z4474 u100 100),Z746,Z746⟩,⟨(R (R (R Z1815 u67 67) u100 100) u115 115),Z6008,(R (R (R Z1815 u67 67) u100 100) u115 115),(R (R (R Z1815 u67 67) u100 100) u115 115)⟩,⟨Z2734,(R Z7121 u89 89),Z2734,Z2734⟩,⟨Z3589,(R (R Z7682 u21 21) u85 85),Z3589,Z3589⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z4634,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R (R Z2024 u101 101) u111 111),(R (R Z6481 u21 21) u85 85),(R (R Z2024 u101 101) u111 111),(R (R Z2024 u101 101) u111 111)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7355,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3769⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u8 8),Z4122,(R (R Z323 u3 3) u8 8),(R (R Z323 u3 3) u8 8)⟩,⟨(R u96 Z1444 96),(R Z5381 u100 100),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2249 48),(R (R Z6819 u21 21) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3205,(R (R Z7498 u82 82) u83 83),Z3205,Z3205⟩⟩,⟨⟨(R u74 Z605 74),Z4310,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1604 96),(R Z5759 u100 100),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2410 48),Z7003,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3446,(R Z7616 u83 83),Z3446,Z3446⟩⟩,⟨⟨Z830,Z4512,Z830,Z830⟩,⟨(R u37 Z1874 37),Z6155,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨(R Z2782 u114 114),Z7156,(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3639,(R Z7716 u89 89),Z3639,Z3639⟩⟩,⟨⟨(R (R Z1200 u83 83) u85 85),Z4682,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u112 (R u72 Z2076 72) 112),Z6580,(R u112 (R u72 Z2076 72) 112),(R u112 (R u72 Z2076 72) 112)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7397,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1279 u9 9) u57 57),Z4732,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2168,Z6732,Z2168,Z2168⟩,⟨Z3086,(R (R Z7428 u21 21) u85 85),Z3086,Z3086⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z4178,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨Z1508,Z5487,Z1508,Z1508⟩,⟨(R u37 Z2312 37),Z6863,(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7522 u82 82),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z652,(R Z4382 u100 100),Z652,Z652⟩,⟨(R u96 Z1649 96),Z5811,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2517 113),(R (R Z7070 u21 21) u85 85),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3496,(R (R Z7646 u21 21) u85 85),Z3496,Z3496⟩⟩,⟨⟨Z995,(R Z4566 u100 100),Z995,Z995⟩,⟨Z1937,(R (R (R Z6356 u21 21) u82 82) u85 85),Z1937,Z1937⟩,⟨(R Z2835 u115 115),(R (R Z7309 u82 82) u89 89),(R Z2835 u115 115),(R Z2835 u115 115)⟩,⟨Z3680,Z7764,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3883,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1368,Z5053,Z1368,Z1368⟩,⟨Z2200,Z6776,Z2200,Z2200⟩,⟨(R Z3126 u57 57),Z7447,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z519,Z4226,Z519,Z519⟩,⟨(R u32 Z1535 32),Z5624,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2350 48),(R Z6933 u83 83),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3327,(R Z7555 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u74 Z703 74),(R Z4430 u100 100),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5870,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R (R Z2679 u100 100) u115 115),(R (R (R Z7107 u21 21) u85 85) u89 89),(R (R Z2679 u100 100) u115 115),(R (R Z2679 u100 100) u115 115)⟩,⟨Z3542,(R (R Z7670 u21 21) u85 85),Z3542,Z3542⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4605,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1977,(R (R Z6455 u21 21) u85 85),Z1977,Z1977⟩,⟨Z2887,(R (R Z7337 u21 21) u85 85),Z2887,Z2887⟩,⟨Z3724,Z7835,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u72 Z276 72),Z4086,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R (R Z1412 u83 83) u89 89),Z5267,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2230,(R Z6800 u82 82),Z2230,Z2230⟩,⟨Z3163,Z7480,Z3163,Z3163⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R Z4274 u100 100),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1576 32),Z5721,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2388 112),(R (R Z6978 u21 21) u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3385,(R (R Z7585 u83 83) u89 89),Z3385,Z3385⟩⟩,⟨⟨Z761,Z4482,Z761,Z761⟩,⟨Z1821,(R (R Z6055 u21 21) u85 85),Z1821,Z1821⟩,⟨Z2748,(R Z7127 u89 89),Z2748,Z2748⟩,⟨Z3613,(R (R Z7686 u21 21) u85 85),Z3613,Z3613⟩⟩,⟨⟨(R Z1147 u82 82),Z4646,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R (R Z2029 u101 101) u111 111),(R (R Z6488 u21 21) u85 85),(R (R Z2029 u101 101) u111 111),(R (R Z2029 u101 101) u111 111)⟩,⟨Z2991,Z7363,Z2991,Z2991⟩,Z3793⟩⟩,⟨⟨⟨(R u72 Z335 72),Z4134,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u96 Z1451 96),Z5398,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2259 48),(R (R Z6824 u21 21) u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3211,(R (R (R Z7502 u21 21) u82 82) u85 85),Z3211,Z3211⟩⟩,⟨⟨(R Z616 u80 80),Z4326,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u96 Z1608 96),(R Z5777 u100 100),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2458 48),Z7022,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3452,(R Z7621 u83 83),Z3452,Z3452⟩⟩,⟨⟨Z894,Z4522,Z894,Z894⟩,⟨(R u37 Z1881 37),(R (R Z6248 u21 21) u85 85),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2787,Z7161,Z2787,Z2787⟩,⟨Z3645,(R Z7727 u89 89),Z3645,Z3645⟩⟩,⟨⟨(R u32 Z1210 32),Z4692,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6593,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3032,(R Z7404 u82 82),Z3032,Z3032⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3871,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1311,Z4918,Z1311,Z1311⟩,⟨(R u74 Z2172 74),Z6738,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3093,(R (R Z7432 u21 21) u85 85),Z3093,Z3093⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z4190,(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5506,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2318,Z6870,Z2318,Z2318⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7528 u82 82),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z659,Z4392,Z659,Z659⟩,⟨(R u96 Z1656 96),Z5816,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2645,Z7078,Z2645,Z2645⟩,⟨Z3503,(R (R Z7650 u21 21) u85 85),Z3503,Z3503⟩⟩,⟨⟨Z999,(R Z4577 u100 100),Z999,Z999⟩,⟨Z1963,(R Z6399 u82 82),Z1963,Z1963⟩,⟨Z2840,(R Z7316 u82 82),Z2840,Z2840⟩,⟨Z3699,Z7780,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4050,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1374,Z5158,Z1374,Z1374⟩,⟨Z2205,Z6783,Z2205,Z2205⟩,⟨Z3134,Z7452,Z3134,Z3134⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4234,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1549 96),(R Z5671 u100 100),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2360 48),(R (R (R Z6947 u21 21) u82 82) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3335,(R (R (R (R Z7567 u21 21) u83 83) u85 85) u89 89),Z3335,Z3335⟩⟩,⟨⟨(R u74 Z714 74),Z4442,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1765,(R Z5976 u82 82),Z1765,Z1765⟩,⟨(R u49 (R u37 Z2687 37) 49),(R (R Z7112 u21 21) u85 85),(R u49 (R u37 Z2687 37) 49),(R u49 (R u37 Z2687 37) 49)⟩,⟨Z3559,(R (R Z7674 u21 21) u85 85),Z3559,Z3559⟩⟩,⟨⟨Z1095,Z4616,Z1095,Z1095⟩,⟨(R u37 Z1990 37),(R (R Z6460 u21 21) u85 85),(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨Z2946,(R (R Z7341 u21 21) u85 85),Z2946,Z2946⟩,Z3759⟩⟩,⟨⟨⟨(R u72 Z287 72),Z4098,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u32 Z1419 32),Z5288,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2237 u111 111),(R (R Z6807 u83 83) u89 89),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3181,Z7487,Z3181,Z3181⟩⟩,⟨⟨Z590,Z4286,Z590,Z590⟩,⟨(R u32 Z1580 32),Z5728,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2402 48),(R Z6982 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3428,(R Z7595 u83 83),Z3428,Z3428⟩⟩,⟨⟨(R Z771 u80 80),Z4490,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1828,Z6084,Z1828,Z1828⟩,⟨(R Z2755 u50 50),Z7133,(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3617,(R Z7691 u89 89),Z3617,Z3617⟩⟩,⟨⟨(R Z1172 u21 21),Z4662,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u48 Z2038 48),(R Z6508 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2997 u114 114) u121 121),Z7369,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,Z3813⟩⟩,⟨⟨⟨Z346,(R Z4150 u100 100),Z346,Z346⟩,⟨(R u96 Z1458 96),(R Z5421 u100 100),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2274 112),(R (R Z6828 u21 21) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3235,(R (R (R Z7507 u21 21) u82 82) u85 85),Z3235,Z3235⟩⟩,⟨⟨Z628,Z4338,Z628,Z628⟩,⟨(R u32 Z1630 32),(R Z5782 u100 100),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2464 48),Z7030,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3458,(R Z7632 u83 83),Z3458,Z3458⟩⟩,⟨⟨(R Z906 u50 50),Z4534,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u37 Z1891 37),Z6288,(R u37 Z1891 37),(R u37 Z1891 37)⟩,⟨Z2796,Z7167,Z2796,Z2796⟩,⟨Z3654,Z7737,Z3654,Z3654⟩⟩,⟨⟨(R u96 Z1229 96),Z4702,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6656,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z7410 u82 82),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3858,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u96 (R u72 Z1241 72) 96),Z4716,(R u96 (R u72 Z1241 72) 96),(R u96 (R u72 Z1241 72) 96)⟩,⟨Z2141,Z6704,Z2141,Z2141⟩,⟨Z3054,(R Z7419 u83 83),Z3054,Z3054⟩⟩,⟨⟨(R u72 Z385 72),Z4160,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1478,Z5453,Z1478,Z1478⟩,⟨(R Z2292 u100 100),(R Z6837 u89 89),(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3255,(R (R Z7512 u82 82) u89 89),Z3255,Z3255⟩⟩,⟨⟨(R Z640 u9 9),Z4354,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1639 32),Z5792,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2479 112),Z7059,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3465,(R (R (R Z7638 u21 21) u85 85) u89 89),Z3465,Z3465⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4548,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u37 (R Z1897 u33 33) 37),Z6345,(R u37 (R Z1897 u33 33) 37),(R u37 (R Z1897 u33 33) 37)⟩,⟨(R Z2813 u51 51),(R Z7296 u89 89),(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3665,Z7755,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),Z3876,(R (R Z164 u3 3) u8 8),(R (R Z164 u3 3) u8 8)⟩,⟨(R Z1330 u10 10),Z4932,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u74 Z2180 74),(R Z6765 u82 82),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3104,(R Z7438 u89 89),Z3104,Z3104⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4210,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1522 32),(R Z5550 u100 100),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R (R Z2342 u101 101) u111 111),Z6878,(R (R Z2342 u101 101) u111 111),(R (R Z2342 u101 101) u111 111)⟩,⟨Z3319,(R Z7538 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R Z669 u73 73),Z4402,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1712,Z5849,Z1712,Z1712⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7091 u82 82),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3514,(R (R Z7656 u21 21) u85 85),Z3514,Z3514⟩⟩,⟨⟨Z1008,(R Z4588 u100 100),Z1008,Z1008⟩,⟨Z1970,(R Z6425 u83 83),Z1970,Z1970⟩,⟨Z2869,(R Z7325 u83 83),Z2869,Z2869⟩,⟨Z3708,Z7787,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z255,Z4062,Z255,Z255⟩,⟨Z1383,Z5189,Z1383,Z1383⟩,⟨Z2217,Z6792,Z2217,Z2217⟩,⟨(R Z3152 u121 121),Z7460,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z545,Z4248,Z545,Z545⟩,⟨(R u96 Z1560 96),Z5704,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2375 112),(R Z6966 u83 83),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3355,(R (R (R Z7573 u21 21) u83 83) u85 85),Z3355,Z3355⟩⟩,⟨⟨Z735,Z4462,Z735,Z735⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5992,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2712 113),(R (R Z7117 u21 21) u85 85),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3566,(R (R Z7679 u21 21) u85 85),Z3566,Z3566⟩⟩,⟨⟨Z1137,Z4628,Z1137,Z1137⟩,⟨Z2010,(R (R Z6472 u21 21) u85 85),Z2010,Z2010⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7351 u89 89),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3764⟩⟩,⟨⟨⟨Z300,Z4114,Z300,Z300⟩,⟨(R u32 Z1431 32),Z5371,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2243 48),(R Z6815 u83 83),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3191,(R (R Z7494 u82 82) u83 83),Z3191,Z3191⟩⟩,⟨⟨Z599,Z4298,Z599,Z599⟩,⟨(R u96 Z1601 96),Z5750,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2407 48),Z6998,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3437,(R Z7603 u83 83),Z3437,Z3437⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4506,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1840,Z6132,Z1840,Z1840⟩,⟨Z2776,Z7141,Z2776,Z2776⟩,⟨Z3633,(R Z7699 u89 89),Z3633,Z3633⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z4674,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u112 (R u72 Z2065 72) 112),Z6552,(R u112 (R u72 Z2065 72) 112),(R u112 (R u72 Z2065 72) 112)⟩,⟨Z3009,Z7392,Z3009,Z3009⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3862,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 (R u72 Z1247 72) 96),Z4722,(R u96 (R u72 Z1247 72) 96),(R u96 (R u72 Z1247 72) 96)⟩,⟨Z2164,Z6721,Z2164,Z2164⟩,⟨Z3080,(R (R Z7424 u21 21) u85 85),Z3080,Z3080⟩⟩,⟨⟨(R u72 Z392 72),Z4168,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1489,Z5476,Z1489,Z1489⟩,⟨(R u37 Z2306 37),Z6850,(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨(R Z3262 u111 111),(R (R Z7517 u82 82) u89 89),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨Z646,Z4370,Z646,Z646⟩,⟨(R u96 Z1645 96),Z5807,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 (R (R Z2487 u80 80) u111 111) 112),Z7065,(R u112 (R (R Z2487 u80 80) u111 111) 112),(R u112 (R (R Z2487 u80 80) u111 111) 112)⟩,⟨Z3491,(R (R (R Z7642 u21 21) u85 85) u89 89),Z3491,Z3491⟩⟩,⟨⟨Z991,(R Z4558 u100 100),Z991,Z991⟩,⟨(R u37 Z1930 37),(R (R Z6352 u82 82) u83 83),(R u37 Z1930 37),(R u37 Z1930 37)⟩,⟨Z2827,Z7305,Z2827,Z2827⟩,⟨Z3672,Z7760,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z194,Z3880,Z194,Z194⟩,⟨(R (R Z1355 u82 82) u89 89),Z4996,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2189,Z6770,Z2189,Z2189⟩,⟨Z3115,(R Z7443 u89 89),Z3115,Z3115⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4218,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1532 32),Z5579,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R (R Z2347 u101 101) u111 111),(R (R Z6920 u21 21) u85 85),(R (R Z2347 u101 101) u111 111),(R (R Z2347 u101 101) u111 111)⟩,⟨Z3323,(R Z7551 u82 82),Z3323,Z3323⟩⟩,⟨⟨Z695,Z4418,Z695,Z695⟩,⟨Z1730,Z5865,Z1730,Z1730⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7100 u83 83),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3531,(R (R Z7667 u21 21) u85 85),Z3531,Z3531⟩⟩,⟨⟨Z1034,Z4598,Z1034,Z1034⟩,⟨(R Z1974 u101 101),(R (R (R Z6451 u21 21) u85 85) u89 89),(R Z1974 u101 101),(R Z1974 u101 101)⟩,⟨Z2876,(R (R Z7333 u21 21) u85 85),Z2876,Z2876⟩,⟨Z3719,Z7827,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),Z4078,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z5248 u100 100),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2224,(R Z6796 u82 82),Z2224,Z2224⟩,⟨(R Z3156 u121 121),Z7473,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4262,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1573 32),(R Z5714 u100 100),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2385 112),(R (R Z6975 u21 21) u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3375,(R (R (R Z7577 u21 21) u83 83) u85 85),Z3375,Z3375⟩⟩,⟨⟨Z747,(R Z4476 u100 100),Z747,Z747⟩,⟨(R (R Z1817 u67 67) u115 115),Z6012,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2742,(R Z7122 u89 89),Z2742,Z2742⟩,⟨Z3591,(R (R Z7683 u21 21) u85 85),Z3591,Z3591⟩⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z4638,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R (R Z2025 u101 101) u111 111),(R (R Z6484 u21 21) u85 85),(R (R Z2025 u101 101) u111 111),(R (R Z2025 u101 101) u111 111)⟩,⟨Z2984,Z7356,Z2984,Z2984⟩,Z3771⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4124,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1445 96),Z5383,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2253 48),(R (R Z6820 u21 21) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3207,(R (R Z7499 u82 82) u83 83),Z3207,Z3207⟩⟩,⟨⟨(R u74 Z606 74),Z4314,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1605 96),(R Z5764 u100 100),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2411 48),Z7004,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3447,(R Z7617 u83 83),Z3447,Z3447⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4513 u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u37 Z1875 37),Z6163,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R Z2783 u114 114),Z7158,(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3641,(R Z7718 u89 89),Z3641,Z3641⟩⟩,⟨⟨Z1201,Z4686,Z1201,Z1201⟩,⟨Z2083,Z6583,Z2083,Z2083⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R (R Z7399 u21 21) u82 82) u85 85),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3868,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1280 u9 9) u57 57),Z4904,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u74 Z2169 74),(R Z6735 u83 83),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3087,(R (R Z7429 u21 21) u85 85),Z3087,Z3087⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4182,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5499,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u37 Z2313 37),Z6866,(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7525 u82 82),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z653,(R Z4384 u100 100),Z653,Z653⟩,⟨(R u96 Z1651 96),Z5813,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2520 113),Z7073,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3498,(R (R Z7647 u21 21) u85 85),Z3498,Z3498⟩⟩,⟨⟨Z996,(R Z4568 u100 100),Z996,Z996⟩,⟨Z1943,(R Z6373 u82 82),Z1943,Z1943⟩,⟨(R Z2836 u115 115),(R Z7311 u82 82),(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z3684,Z7766,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3884,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1369,Z5055,Z1369,Z1369⟩,⟨Z2202,Z6777,Z2202,Z2202⟩,⟨(R Z3128 u57 57),Z7448,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z522,Z4228,Z522,Z522⟩,⟨(R u96 Z1546 96),Z5649,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2351 48),(R (R Z6934 u21 21) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3328,(R Z7559 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u74 Z704 74),Z4434,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R (R (R Z1761 u66 66) u100 100) u114 114),Z5871,(R (R (R Z1761 u66 66) u100 100) u114 114),(R (R (R Z1761 u66 66) u100 100) u114 114)⟩,⟨Z2681,(R (R Z7108 u21 21) u85 85),Z2681,Z2681⟩,⟨Z3553,(R (R Z7671 u21 21) u85 85),Z3553,Z3553⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z4606,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨(R u37 Z1978 37),(R (R Z6456 u21 21) u85 85),(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨Z2890,(R (R Z7338 u21 21) u85 85),Z2890,Z2890⟩,⟨Z3733,Z7838,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u72 Z277 72),Z4090,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1413,(R Z5271 u100 100),Z1413,Z1413⟩,⟨Z2231,(R Z6802 u82 82),Z2231,Z2231⟩,⟨Z3166,Z7482,Z3166,Z3166⟩⟩,⟨⟨Z565,(R Z4276 u100 100),Z565,Z565⟩,⟨(R u32 Z1577 32),Z5722,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2389 112),(R (R Z6979 u21 21) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3388,(R Z7588 u83 83),Z3388,Z3388⟩⟩,⟨⟨Z762,Z4484,Z762,Z762⟩,⟨Z1822,(R (R Z6056 u21 21) u85 85),Z1822,Z1822⟩,⟨Z2749,Z7128,Z2749,Z2749⟩,⟨Z3614,(R (R Z7687 u21 21) u85 85),Z3614,Z3614⟩⟩,⟨⟨Z1148,Z4650,Z1148,Z1148⟩,⟨Z2030,(R (R Z6489 u21 21) u85 85),Z2030,Z2030⟩,⟨(R (R Z2993 u114 114) u121 121),Z7364,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,Z3794⟩⟩,⟨⟨⟨(R u72 Z336 72),Z4138,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R u96 Z1452 96),Z5410,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2260 48),(R (R Z6825 u21 21) u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3222,(R (R (R Z7503 u21 21) u82 82) u85 85),Z3222,Z3222⟩⟩,⟨⟨Z618,(R Z4330 u100 100),Z618,Z618⟩,⟨Z1624,(R Z5778 u100 100),Z1624,Z1624⟩,⟨(R u48 Z2459 48),Z7023,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3454,(R Z7628 u83 83),Z3454,Z3454⟩⟩,⟨⟨Z895,Z4526,Z895,Z895⟩,⟨(R u37 Z1885 37),(R Z6252 u89 89),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2789,Z7163,Z2789,Z2789⟩,⟨Z3647,(R Z7730 u89 89),Z3647,Z3647⟩⟩,⟨⟨(R u32 Z1212 32),Z4693,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6632,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3035,(R Z7406 u82 82),Z3035,Z3035⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨Z141,Z3872,Z141,Z141⟩,⟨Z1312,Z4919,Z1312,Z1312⟩,⟨Z2176,Z6739,Z2176,Z2176⟩,⟨Z3094,(R (R Z7433 u21 21) u85 85),Z3094,Z3094⟩⟩,⟨⟨(R u74 Z497 74),Z4194,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5508,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2327,Z6871,Z2327,Z2327⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7529 u82 82),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z660,Z4394,Z660,Z660⟩,⟨(R u96 (R Z1658 u80 80) 96),Z5828,(R u96 (R Z1658 u80 80) 96),(R u96 (R Z1658 u80 80) 96)⟩,⟨Z2646,(R (R Z7082 u82 82) u83 83),Z2646,Z2646⟩,⟨Z3505,(R (R Z7651 u21 21) u85 85),Z3505,Z3505⟩⟩,⟨⟨Z1001,(R Z4578 u100 100),Z1001,Z1001⟩,⟨Z1966,(R (R (R Z6401 u21 21) u83 83) u85 85),Z1966,Z1966⟩,⟨Z2841,(R Z7317 u82 82),Z2841,Z2841⟩,⟨Z3701,Z7781,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4052,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1375,Z5161,Z1375,Z1375⟩,⟨Z2209,Z6784,Z2209,Z2209⟩,⟨Z3135,Z7454,Z3135,Z3135⟩⟩,⟨⟨(R Z535 u9 9),Z4236,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u96 Z1556 96),Z5679,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2361 48),(R Z6949 u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3337,(R (R (R Z7568 u21 21) u83 83) u85 85),Z3337,Z3337⟩⟩,⟨⟨(R u74 Z715 74),Z4446,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1770,(R Z5977 u83 83),Z1770,Z1770⟩,⟨(R u49 Z2692 49),(R (R Z7113 u21 21) u85 85),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3560,(R (R Z7675 u21 21) u85 85),Z3560,Z3560⟩⟩,⟨⟨Z1107,Z4618,Z1107,Z1107⟩,⟨(R u37 Z1993 37),(R (R Z6465 u21 21) u85 85),(R u37 Z1993 37),(R u37 Z1993 37)⟩,⟨Z2958,(R (R Z7342 u21 21) u85 85),Z2958,Z2958⟩,Z3760⟩⟩,⟨⟨⟨(R u72 Z288 72),Z4100,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u32 Z1420 32),Z5290,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2238 u111 111),(R Z6808 u83 83),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3182,(R (R (R (R Z7489 u21 21) u82 82) u83 83) u85 85),Z3182,Z3182⟩⟩,⟨⟨(R Z591 u10 10),Z4288,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1581 32),Z5743,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2403 48),(R Z6983 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3430,(R Z7598 u83 83),Z3430,Z3430⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4492,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1830,(R Z6115 u82 82),Z1830,Z1830⟩,⟨(R Z2757 u50 50),Z7136,(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3618,(R Z7692 u89 89),Z3618,Z3618⟩⟩,⟨⟨Z1173,Z4664,Z1173,Z1173⟩,⟨(R u48 Z2041 48),(R Z6528 u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2998 u114 114),Z7381,(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z3817⟩⟩,⟨⟨⟨(R Z352 u67 67),(R Z4152 u100 100),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1463,Z5423,Z1463,Z1463⟩,⟨(R u112 Z2275 112),(R Z6829 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3236,(R (R (R Z7508 u21 21) u82 82) u85 85),Z3236,Z3236⟩⟩,⟨⟨Z632,Z4342,Z632,Z632⟩,⟨(R u32 Z1632 32),(R Z5785 u100 100),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2469 48),Z7053,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3460,(R (R (R Z7633 u21 21) u85 85) u89 89),Z3460,Z3460⟩⟩,⟨⟨(R Z907 u50 50),Z4536,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R u37 (R Z1892 u33 33) 37),(R (R Z6301 u21 21) u85 85),(R u37 (R Z1892 u33 33) 37),(R u37 (R Z1892 u33 33) 37)⟩,⟨Z2797,Z7168,Z2797,Z2797⟩,⟨Z3656,Z7739,Z3656,Z3656⟩⟩,⟨⟨(R u96 Z1232 96),Z4706,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6672,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R (R Z3049 u115 115) u121 121),(R (R (R Z7411 u21 21) u83 83) u85 85),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩,Z3852⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3859,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u96 Z1242 96),Z4718,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2144,(R Z6717 u82 82),Z2144,Z2144⟩,⟨Z3075,(R Z7421 u83 83),Z3075,Z3075⟩⟩,⟨⟨(R u72 Z386 72),Z4162,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1479,Z5455,Z1479,Z1479⟩,⟨Z2295,Z6841,Z2295,Z2295⟩,⟨(R Z3258 u111 111),(R (R Z7513 u82 82) u89 89),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R Z641 u9 9),Z4358,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u32 Z1642 32),Z5794,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2481 112),Z7062,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3467,(R (R (R Z7639 u21 21) u85 85) u89 89),Z3467,Z3467⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4550,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1924,Z6347,Z1924,Z1924⟩,⟨Z2821,Z7297,Z2821,Z2821⟩,⟨Z3666,Z7756,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3877,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R Z1333 u10 10),Z4935,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u74 Z2181 74),(R Z6766 u83 83),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3105,(R Z7439 u89 89),Z3105,Z3105⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4212,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1523 32),Z5555,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R (R Z2343 u101 101) u111 111),Z6879,(R (R Z2343 u101 101) u111 111),(R (R Z2343 u101 101) u111 111)⟩,⟨Z3320,(R Z7547 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R Z670 u73 73),Z4406,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1723,Z5853,Z1723,Z1723⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R (R Z7095 u21 21) u83 83) u85 85),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3515,(R (R Z7657 u21 21) u85 85),Z3515,Z3515⟩⟩,⟨⟨Z1011,Z4590,Z1011,Z1011⟩,⟨(R Z1971 u101 101),(R Z6428 u83 83),(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨Z2870,(R Z7326 u83 83),Z2870,Z2870⟩,⟨Z3710,Z7792,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z264,Z4066,Z264,Z264⟩,⟨Z1385,Z5213,Z1385,Z1385⟩,⟨Z2218,(R (R Z6793 u82 82) u83 83),Z2218,Z2218⟩,⟨(R Z3153 u121 121),Z7469,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z548,Z4250,Z548,Z548⟩,⟨(R u96 Z1561 96),Z5706,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2376 112),(R (R (R Z6971 u21 21) u85 85) u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3357,(R (R (R Z7574 u21 21) u83 83) u85 85),Z3357,Z3357⟩⟩,⟨⟨Z743,Z4466,Z743,Z743⟩,⟨(R (R Z1812 u100 100) u115 115),Z5996,(R (R Z1812 u100 100) u115 115),(R (R Z1812 u100 100) u115 115)⟩,⟨(R u113 Z2718 113),(R Z7118 u89 89),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3572,(R (R Z7680 u21 21) u85 85),Z3572,Z3572⟩⟩,⟨⟨Z1141,Z4630,Z1141,Z1141⟩,⟨Z2013,(R (R Z6476 u21 21) u85 85),Z2013,Z2013⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7352 u89 89),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3765⟩⟩,⟨⟨⟨Z320,Z4116,Z320,Z320⟩,⟨(R u32 Z1432 32),Z5372,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2247 48),(R Z6816 u83 83),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3193,(R (R Z7495 u82 82) u83 83),Z3193,Z3193⟩⟩,⟨⟨Z600,Z4302,Z600,Z600⟩,⟨(R u96 Z1602 96),Z5751,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2408 48),Z6999,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3439,(R Z7604 u83 83),Z3439,Z3439⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4508,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1843,Z6135,Z1843,Z1843⟩,⟨Z2780,Z7142,Z2780,Z2780⟩,⟨Z3635,(R Z7701 u89 89),Z3635,Z3635⟩⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z4676,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u112 Z2070 112),Z6564,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3018,Z7393,Z3018,Z3018⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z3863,(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨Z1255,Z4726,Z1255,Z1255⟩,⟨(R u74 Z2166 74),Z6725,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3081,(R (R Z7425 u21 21) u85 85),Z3081,Z3081⟩⟩,⟨⟨(R u72 Z395 72),Z4170,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R Z1490 u21 21),Z5480,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2307,Z6851,Z2307,Z2307⟩,⟨Z3264,(R (R Z7520 u82 82) u89 89),Z3264,Z3264⟩⟩,⟨⟨Z647,Z4374,Z647,Z647⟩,⟨(R u96 Z1647 96),Z5809,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z7066,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3493,(R (R Z7643 u21 21) u85 85),Z3493,Z3493⟩⟩,⟨⟨Z992,(R Z4560 u100 100),Z992,Z992⟩,⟨(R u37 Z1931 37),(R (R (R Z6353 u21 21) u82 82) u85 85),(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨Z2833,(R (R Z7307 u82 82) u83 83),Z2833,Z2833⟩,⟨Z3674,Z7761,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3881,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1360,Z5001,Z1360,Z1360⟩,⟨Z2191,Z6772,Z2191,Z2191⟩,⟨Z3121,Z7444,Z3121,Z3121⟩⟩,⟨⟨Z512,Z4220,Z512,Z512⟩,⟨(R u32 Z1533 32),Z5582,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2348,Z6927,Z2348,Z2348⟩,⟨Z3325,(R Z7552 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R Z697 u10 10),Z4422,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5866,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R (R (R Z2677 u100 100) u114 114) u115 115),(R Z7101 u83 83),(R (R (R Z2677 u100 100) u114 114) u115 115),(R (R (R Z2677 u100 100) u114 114) u115 115)⟩,⟨Z3536,(R (R Z7668 u21 21) u85 85),Z3536,Z3536⟩⟩,⟨⟨Z1035,Z4600,Z1035,Z1035⟩,⟨(R Z1975 u101 101),(R (R (R Z6452 u21 21) u85 85) u89 89),(R Z1975 u101 101),(R Z1975 u101 101)⟩,⟨Z2878,(R (R Z7334 u21 21) u85 85),Z2878,Z2878⟩,⟨Z3721,Z7828,Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z272,Z4080,Z272,Z272⟩,⟨(R (R Z1408 u83 83) u89 89),Z5257,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2225,(R Z6797 u82 82),Z2225,Z2225⟩,⟨(R Z3157 u121 121),Z7476,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4266,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1574 32),(R Z5715 u100 100),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2386 112),(R (R Z6976 u21 21) u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3378,(R (R Z7579 u83 83) u89 89),Z3378,Z3378⟩⟩,⟨⟨Z748,Z4478,Z748,Z748⟩,⟨Z1819,Z6044,Z1819,Z1819⟩,⟨Z2743,(R Z7124 u89 89),Z2743,Z2743⟩,⟨Z3594,(R (R Z7684 u21 21) u85 85),Z3594,Z3594⟩⟩,⟨⟨(R Z1145 u85 85),Z4642,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R Z2027 u101 101) u111 111),(R (R Z6485 u21 21) u85 85),(R (R Z2027 u101 101) u111 111),(R (R Z2027 u101 101) u111 111)⟩,⟨Z2985,Z7358,Z2985,Z2985⟩,Z3773⟩⟩,⟨⟨⟨(R u72 Z328 72),Z4126,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u96 Z1446 96),Z5385,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2254 48),(R (R Z6822 u21 21) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3208,(R (R Z7500 u82 82) u83 83),Z3208,Z3208⟩⟩,⟨⟨(R u74 Z607 74),Z4318,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u96 Z1606 96),(R Z5767 u100 100),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2456 48),Z7006,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3449,(R Z7618 u83 83),Z3449,Z3449⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4514 u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u37 Z1879 37),(R Z6244 u83 83),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2785 u114 114),Z7159,(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3642,(R Z7720 u89 89),Z3642,Z3642⟩⟩,⟨⟨(R u32 Z1203 32),Z4688,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2084,Z6585,Z2084,Z2084⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7401 u82 82),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3869,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1307,Z4910,Z1307,Z1307⟩,⟨Z2170,(R (R Z6736 u21 21) u85 85),Z2170,Z2170⟩,⟨Z3088,(R (R Z7430 u21 21) u85 85),Z3088,Z3088⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z4184,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5501,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2314,Z6868,Z2314,Z2314⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7526 u82 82),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z654,Z4386,Z654,Z654⟩,⟨(R u96 Z1652 96),Z5814,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),Z7075,(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121)⟩,⟨Z3500,(R (R Z7648 u21 21) u85 85),Z3500,Z3500⟩⟩,⟨⟨Z997,(R Z4570 u100 100),Z997,Z997⟩,⟨Z1950,(R Z6377 u82 82),Z1950,Z1950⟩,⟨(R Z2838 u115 115),(R Z7313 u82 82),(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3686,Z7768,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3885,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1371,Z5093,Z1371,Z1371⟩,⟨Z2203,(R Z6779 u82 82),Z2203,Z2203⟩,⟨(R Z3130 u57 57),Z7450,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z531,Z4230,Z531,Z531⟩,⟨(R u96 Z1547 96),Z5662,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2352 48),Z6940,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3331,(R Z7562 u82 82),Z3331,Z3331⟩⟩,⟨⟨Z705,Z4438,Z705,Z705⟩,⟨(R (R (R Z1762 u66 66) u100 100) u114 114),Z5872,(R (R (R Z1762 u66 66) u100 100) u114 114),(R (R (R Z1762 u66 66) u100 100) u114 114)⟩,⟨(R u49 Z2682 49),(R (R Z7109 u21 21) u85 85),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3555,(R (R Z7672 u21 21) u85 85),Z3555,Z3555⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z4610,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨(R u37 Z1988 37),(R (R Z6457 u21 21) u85 85),(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨Z2891,(R (R Z7339 u21 21) u85 85),Z2891,Z2891⟩,Z3756⟩⟩,⟨⟨⟨Z281,Z4092,Z281,Z281⟩,⟨(R u32 Z1414 32),Z5281,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2235,(R Z6804 u82 82),Z2235,Z2235⟩,⟨Z3167,Z7483,Z3167,Z3167⟩⟩,⟨⟨(R Z587 u10 10),Z4278,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u32 Z1578 32),Z5723,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2390 112),(R (R Z6980 u21 21) u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3424,(R Z7590 u83 83),Z3424,Z3424⟩⟩,⟨⟨Z764,Z4486,Z764,Z764⟩,⟨Z1825,Z6064,Z1825,Z1825⟩,⟨Z2750,Z7131,Z2750,Z2750⟩,⟨Z3615,(R Z7688 u89 89),Z3615,Z3615⟩⟩,⟨⟨Z1155,Z4652,Z1155,Z1155⟩,⟨(R u48 Z2032 48),(R (R Z6492 u21 21) u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2994 u114 114) u121 121),Z7367,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,Z3799⟩⟩,⟨⟨⟨Z341,Z4142,Z341,Z341⟩,⟨(R u96 Z1456 96),Z5411,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2261 48),(R (R Z6826 u21 21) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3233,(R (R (R Z7505 u21 21) u82 82) u85 85),Z3233,Z3233⟩⟩,⟨⟨Z621,Z4334,Z621,Z621⟩,⟨(R u32 Z1627 32),(R Z5780 u100 100),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2460 48),Z7027,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3455,(R Z7629 u83 83),Z3455,Z3455⟩⟩,⟨⟨Z897,Z4530,Z897,Z897⟩,⟨(R u37 Z1886 37),Z6284,(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨Z2791,Z7164,Z2791,Z2791⟩,⟨Z3649,(R Z7732 u89 89),Z3649,Z3649⟩⟩,⟨⟨(R u32 Z1216 32),Z4694,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6645,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3044,(R Z7407 u82 82),Z3044,Z3044⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨Z161,Z3873,Z161,Z161⟩,⟨Z1314,Z4922,Z1314,Z1314⟩,⟨(R u74 Z2177 74),Z6742,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3099,(R Z7434 u89 89),Z3099,Z3099⟩⟩,⟨⟨(R u74 Z498 74),Z4198,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1519,Z5531,Z1519,Z1519⟩,⟨Z2328,Z6872,Z2328,Z2328⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7532 u82 82),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z664,Z4396,Z664,Z664⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5833,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2647,(R (R (R Z7083 u21 21) u82 82) u85 85),Z2647,Z2647⟩,⟨Z3506,(R (R Z7653 u21 21) u85 85),Z3506,Z3506⟩⟩,⟨⟨Z1002,(R Z4582 u100 100),Z1002,Z1002⟩,⟨Z1967,(R (R (R Z6403 u21 21) u83 83) u85 85),Z1967,Z1967⟩,⟨Z2865,(R Z7318 u82 82),Z2865,Z2865⟩,⟨Z3703,Z7782,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4054,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1376,Z5163,Z1376,Z1376⟩,⟨Z2211,Z6786,Z2211,Z2211⟩,⟨Z3141,Z7455,Z3141,Z3141⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4238,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1557 96),Z5686,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2362 48),(R Z6954 u82 82),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3339,(R (R (R Z7569 u21 21) u83 83) u85 85),Z3339,Z3339⟩⟩,⟨⟨(R u74 Z716 74),Z4450,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z5980 u83 83),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u49 (R u37 Z2693 37) 49),(R (R Z7114 u21 21) u85 85),(R u49 (R u37 Z2693 37) 49),(R u49 (R u37 Z2693 37) 49)⟩,⟨Z3561,(R (R Z7676 u21 21) u85 85),Z3561,Z3561⟩⟩,⟨⟨Z1108,Z4620,Z1108,Z1108⟩,⟨Z1996,(R (R Z6467 u21 21) u85 85),Z1996,Z1996⟩,⟨Z2959,(R Z7344 u89 89),Z2959,Z2959⟩,Z3761⟩⟩,⟨⟨⟨(R u72 Z289 72),Z4102,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u32 Z1424 32),Z5291,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2240 u111 111),(R Z6809 u83 83),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3184,(R (R (R Z7490 u82 82) u83 83) u89 89),Z3184,Z3184⟩⟩,⟨⟨(R u74 Z593 74),Z4290,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u32 Z1582 32),Z5744,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2404 48),(R Z6987 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3432,(R Z7599 u83 83),Z3432,Z3432⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4494,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1831,(R (R Z6121 u21 21) u85 85),Z1831,Z1831⟩,⟨(R Z2759 u50 50),Z7138,(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3619,(R Z7693 u89 89),Z3619,Z3619⟩⟩,⟨⟨Z1184,Z4666,Z1184,Z1184⟩,⟨(R u48 Z2047 48),Z6536,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2999,Z7384,Z2999,Z2999⟩,Z3820⟩⟩,⟨⟨⟨(R u72 Z380 72),Z4154,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1466,Z5427,Z1466,Z1466⟩,⟨(R u112 Z2280 112),(R Z6830 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3248,(R (R (R Z7509 u21 21) u82 82) u85 85),Z3248,Z3248⟩⟩,⟨⟨Z633,Z4346,Z633,Z633⟩,⟨(R u32 Z1634 32),(R Z5786 u100 100),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2471 48),(R (R Z7056 u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3462,(R (R (R Z7634 u21 21) u85 85) u89 89),Z3462,Z3462⟩⟩,⟨⟨(R Z908 u50 50),Z4538,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u37 (R Z1893 u33 33) 37),(R (R Z6304 u21 21) u85 85),(R u37 (R Z1893 u33 33) 37),(R u37 (R Z1893 u33 33) 37)⟩,⟨Z2802,Z7169,Z2802,Z2802⟩,⟨Z3660,Z7752,Z3660,Z3660⟩⟩,⟨⟨(R u96 (R u72 Z1235 72) 96),Z4709,(R u96 (R u72 Z1235 72) 96),(R u96 (R u72 Z1235 72) 96)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6675,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R Z3050 u115 115),(R (R Z7412 u83 83) u89 89),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),Z3860,(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33)⟩,⟨(R u96 (R u72 Z1244 72) 96),Z4720,(R u96 (R u72 Z1244 72) 96),(R u96 (R u72 Z1244 72) 96)⟩,⟨(R Z2159 u10 10),(R Z6718 u83 83),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3077,(R Z7422 u83 83),Z3077,Z3077⟩⟩,⟨⟨(R u72 Z389 72),Z4164,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1485,(R Z5464 u100 100),Z1485,Z1485⟩,⟨Z2302,Z6842,Z2302,Z2302⟩,⟨(R Z3260 u111 111),(R (R Z7515 u82 82) u89 89),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R Z643 u9 9),Z4362,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1643 96),Z5800,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2482 112),Z7063,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3488,(R (R (R Z7640 u21 21) u85 85) u89 89),Z3488,Z3488⟩⟩,⟨⟨Z989,(R Z4554 u100 100),Z989,Z989⟩,⟨(R u37 Z1925 37),Z6348,(R u37 Z1925 37),(R u37 Z1925 37)⟩,⟨Z2822,Z7298,Z2822,Z2822⟩,⟨Z3668,Z7757,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3878,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u74 Z1349 74),Z4937,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u74 Z2182 74),(R (R Z6767 u21 21) u85 85),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3108,(R Z7441 u89 89),Z3108,Z3108⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),(R Z4214 u100 100),(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1530 32),Z5562,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2344 u111 111),(R (R Z6889 u21 21) u85 85),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3321,(R Z7548 u82 82),Z3321,Z3321⟩⟩,⟨⟨Z671,Z4410,Z671,Z671⟩,⟨Z1725,Z5863,Z1725,Z1725⟩,⟨Z2672,(R Z7097 u83 83),Z2672,Z2672⟩,⟨Z3527,(R (R Z7658 u21 21) u85 85),Z3527,Z3527⟩⟩,⟨⟨Z1014,Z4592,Z1014,Z1014⟩,⟨(R Z1972 u101 101),(R Z6444 u83 83),(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨Z2872,(R Z7330 u83 83),Z2872,Z2872⟩,⟨Z3716,Z7795,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z267,Z4070,Z267,Z267⟩,⟨Z1396,Z5227,Z1396,Z1396⟩,⟨Z2219,(R (R (R Z6794 u21 21) u82 82) u85 85),Z2219,Z2219⟩,⟨(R Z3154 u121 121),Z7470,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z557,Z4254,Z557,Z557⟩,⟨Z1570,Z5707,Z1570,Z1570⟩,⟨(R u112 Z2377 112),(R (R Z6972 u21 21) u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3359,(R (R (R Z7575 u21 21) u83 83) u85 85),Z3359,Z3359⟩⟩,⟨⟨Z745,Z4470,Z745,Z745⟩,⟨(R (R (R Z1814 u67 67) u100 100) u115 115),Z6005,(R (R (R Z1814 u67 67) u100 100) u115 115),(R (R (R Z1814 u67 67) u100 100) u115 115)⟩,⟨(R (R Z2731 u85 85) u101 101),(R Z7119 u89 89),(R (R Z2731 u85 85) u101 101),(R (R Z2731 u85 85) u101 101)⟩,⟨Z3578,(R (R Z7681 u21 21) u85 85),Z3578,Z3578⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4633,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2022,(R (R Z6480 u21 21) u85 85),Z2022,Z2022⟩,⟨(R (R Z2970 u50 50) u57 57),Z7353,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3767⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u8 8),Z4118,(R (R Z322 u3 3) u8 8),(R (R Z322 u3 3) u8 8)⟩,⟨(R u96 Z1440 96),(R Z5376 u100 100),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2248 48),(R (R (R Z6818 u21 21) u85 85) u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3201,(R (R Z7497 u82 82) u83 83),Z3201,Z3201⟩⟩,⟨⟨Z601,Z4306,Z601,Z601⟩,⟨(R u96 Z1603 96),(R Z5757 u100 100),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2409 48),Z7000,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3445,(R Z7613 u83 83),Z3445,Z3445⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4510,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u37 Z1873 37),Z6152,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R Z2781 u114 114),Z7143,(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3637,(R Z7703 u89 89),Z3637,Z3637⟩⟩,⟨⟨(R Z1198 u85 85),Z4678,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 (R u72 Z2071 72) 112),Z6579,(R u112 (R u72 Z2071 72) 112),(R u112 (R u72 Z2071 72) 112)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7395,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3864,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1278 u9 9) u57 57),Z4730,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2167,Z6726,Z2167,Z2167⟩,⟨Z3082,(R (R Z7427 u21 21) u85 85),Z3082,Z3082⟩⟩,⟨⟨(R u72 Z398 72),Z4174,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1502,Z5484,Z1502,Z1502⟩,⟨Z2308,Z6852,Z2308,Z2308⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7521 u82 82) u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z648,Z4378,Z648,Z648⟩,⟨(R u96 Z1648 96),Z5810,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2516 113),(R Z7069 u83 83),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3495,(R (R Z7645 u21 21) u85 85),Z3495,Z3495⟩⟩,⟨⟨Z993,(R Z4562 u100 100),Z993,Z993⟩,⟨(R u37 Z1934 37),(R (R (R Z6355 u21 21) u82 82) u85 85),(R u37 Z1934 37),(R u37 Z1934 37)⟩,⟨(R Z2834 u115 115),(R (R (R Z7308 u21 21) u82 82) u85 85),(R Z2834 u115 115),(R Z2834 u115 115)⟩,⟨Z3675,Z7763,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3882,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1362,Z5039,Z1362,Z1362⟩,⟨Z2193,Z6773,Z2193,Z2193⟩,⟨Z3125,Z7446,Z3125,Z3125⟩⟩,⟨⟨Z518,Z4222,Z518,Z518⟩,⟨(R u32 Z1534 32),Z5597,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2349 48),Z6930,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3326,(R Z7553 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u74 Z702 74),Z4426,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5867,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R (R (R Z2678 u100 100) u114 114) u115 115),(R Z7103 u83 83),(R (R (R Z2678 u100 100) u114 114) u115 115),(R (R (R Z2678 u100 100) u114 114) u115 115)⟩,⟨Z3540,(R (R Z7669 u21 21) u85 85),Z3540,Z3540⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4602,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1976,(R (R Z6453 u21 21) u85 85),Z1976,Z1976⟩,⟨Z2885,(R (R Z7336 u21 21) u85 85),Z2885,Z2885⟩,⟨Z3722,Z7833,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u72 Z275 72),(R Z4082 u100 100),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R (R Z1410 u83 83) u89 89),Z5265,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2229,(R Z6799 u82 82),Z2229,Z2229⟩,⟨Z3158,Z7478,Z3158,Z3158⟩⟩,⟨⟨(R Z563 u67 67),Z4270,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1575 32),(R Z5716 u100 100),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2387 112),(R (R Z6977 u21 21) u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3384,(R (R Z7582 u83 83) u89 89),Z3384,Z3384⟩⟩,⟨⟨Z749,Z4480,Z749,Z749⟩,⟨Z1820,(R (R Z6053 u21 21) u85 85),Z1820,Z1820⟩,⟨Z2744,(R Z7126 u89 89),Z2744,Z2744⟩,⟨Z3595,(R (R Z7685 u21 21) u85 85),Z3595,Z3595⟩⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z4644,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R Z2028 u111 111),(R (R Z6487 u21 21) u85 85),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2988,Z7360,Z2988,Z2988⟩,Z3774⟩⟩,⟨⟨⟨(R u72 Z334 72),Z4130,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u96 Z1450 96),Z5389,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2255 48),(R (R Z6823 u21 21) u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3210,(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),Z3210,Z3210⟩⟩,⟨⟨Z611,Z4322,Z611,Z611⟩,⟨(R u96 Z1607 96),(R Z5774 u100 100),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2457 48),Z7017,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3451,(R Z7619 u83 83),Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4518,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u37 Z1880 37),(R (R Z6245 u21 21) u85 85),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2786 u114 114),Z7160,(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3644,(R Z7721 u89 89),Z3644,Z3644⟩⟩,⟨⟨(R u32 Z1206 32),Z4690,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6587,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3031,(R Z7402 u82 82),Z3031,Z3031⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3870,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1309,Z4916,Z1309,Z1309⟩,⟨(R u74 Z2171 74),(R Z6737 u89 89),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3092,(R (R Z7431 u21 21) u85 85),Z3092,Z3092⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z4186,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨(R Z1516 u85 85),Z5505,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u37 Z2315 37),Z6869,(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7527 u82 82),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z658,Z4390,Z658,Z658⟩,⟨(R u96 Z1654 96),Z5815,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2628,Z7076,Z2628,Z2628⟩,⟨Z3501,(R (R Z7649 u21 21) u85 85),Z3501,Z3501⟩⟩,⟨⟨Z998,(R Z4574 u100 100),Z998,Z998⟩,⟨Z1962,(R Z6380 u82 82),Z1962,Z1962⟩,⟨(R Z2839 u115 115),(R Z7314 u82 82),(R Z2839 u115 115),(R Z2839 u115 115)⟩,⟨Z3697,Z7776,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3886,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1373,Z5137,Z1373,Z1373⟩,⟨Z2204,(R (R Z6781 u21 21) u85 85),Z2204,Z2204⟩,⟨(R Z3131 u57 57),Z7451,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4232,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1548 96),(R Z5666 u100 100),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2359 48),(R (R Z6946 u82 82) u83 83),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3333,(R Z7563 u82 82),Z3333,Z3333⟩⟩,⟨⟨Z706,Z4440,Z706,Z706⟩,⟨(R (R Z1763 u66 66) u114 114),(R Z5973 u82 82),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u49 Z2686 49),(R (R Z7111 u21 21) u85 85),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3557,(R (R Z7673 u21 21) u85 85),Z3557,Z3557⟩⟩,⟨⟨(R Z1041 u82 82),Z4614,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u37 Z1989 37),(R (R Z6459 u21 21) u85 85),(R u37 Z1989 37),(R u37 Z1989 37)⟩,⟨Z2892,(R (R Z7340 u21 21) u85 85),Z2892,Z2892⟩,Z3758⟩⟩,⟨⟨⟨Z282,Z4094,Z282,Z282⟩,⟨(R u32 Z1418 32),Z5283,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2236 u111 111),(R (R (R Z6806 u21 21) u83 83) u85 85),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3179,Z7485,Z3179,Z3179⟩⟩,⟨⟨(R Z588 u10 10),Z4282,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1579 32),Z5724,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2399,(R (R Z6981 u21 21) u85 85),Z2399,Z2399⟩,⟨Z3427,(R Z7591 u83 83),Z3427,Z3427⟩⟩,⟨⟨Z767,Z4488,Z767,Z767⟩,⟨Z1826,Z6076,Z1826,Z1826⟩,⟨Z2754,Z7132,Z2754,Z2754⟩,⟨Z3616,(R Z7690 u89 89),Z3616,Z3616⟩⟩,⟨⟨Z1167,Z4654,Z1167,Z1167⟩,⟨(R u48 Z2035 48),(R Z6499 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2996 u114 114) u121 121),Z7368,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,Z3810⟩⟩,⟨⟨⟨Z342,Z4146,Z342,Z342⟩,⟨(R u96 Z1457 96),Z5414,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2269 112),(R (R Z6827 u21 21) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3234,(R (R (R Z7506 u21 21) u82 82) u85 85),Z3234,Z3234⟩⟩,⟨⟨Z622,Z4336,Z622,Z622⟩,⟨(R u32 Z1629 32),(R Z5781 u100 100),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2461 48),Z7028,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3456,(R Z7630 u83 83),Z3456,Z3456⟩⟩,⟨⟨(R Z905 u50 50),Z4532,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u37 Z1887 37),Z6287,(R u37 Z1887 37),(R u37 Z1887 37)⟩,⟨Z2795,Z7165,Z2795,Z2795⟩,⟨Z3651,Z7736,Z3651,Z3651⟩⟩,⟨⟨(R u32 Z1219 32),Z4698,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2110,Z6648,Z2110,Z2110⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z7408 u82 82),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u3 3) u8 8),Z3874,(R (R Z162 u3 3) u8 8),(R (R Z162 u3 3) u8 8)⟩,⟨Z1316,Z4924,Z1316,Z1316⟩,⟨(R u74 Z2178 74),Z6743,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3101,(R Z7435 u89 89),Z3101,Z3101⟩⟩,⟨⟨(R u74 Z501 74),Z4202,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1520 32),(R Z5543 u100 100),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2331,Z6873,Z2331,Z2331⟩,⟨Z3317,(R Z7533 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R Z665 u73 73),Z4398,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5836,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2648,(R (R Z7084 u82 82) u89 89),Z2648,Z2648⟩,⟨Z3509,(R (R Z7654 u21 21) u85 85),Z3509,Z3509⟩⟩,⟨⟨Z1004,(R Z4584 u100 100),Z1004,Z1004⟩,⟨Z1968,(R (R (R Z6404 u21 21) u83 83) u85 85),Z1968,Z1968⟩,⟨Z2866,(R (R (R Z7320 u21 21) u83 83) u85 85),Z2866,Z2866⟩,⟨Z3704,Z7783,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z4056,(R (R Z244 u85 85) u101 101),(R (R Z244 u85 85) u101 101)⟩,⟨Z1378,Z5164,Z1378,Z1378⟩,⟨Z2212,Z6787,Z2212,Z2212⟩,⟨Z3147,Z7458,Z3147,Z3147⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4242,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1558 96),Z5692,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2363 48),(R (R (R Z6959 u21 21) u83 83) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3351,(R (R (R Z7571 u21 21) u83 83) u85 85),Z3351,Z3351⟩⟩,⟨⟨(R Z721 u80 80),Z4454,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z5981 u21 21) u85 85),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u49 (R u37 Z2698 37) 49),(R (R Z7115 u21 21) u85 85),(R u49 (R u37 Z2698 37) 49),(R u49 (R u37 Z2698 37) 49)⟩,⟨Z3563,(R (R Z7677 u21 21) u85 85),Z3563,Z3563⟩⟩,⟨⟨Z1114,Z4624,Z1114,Z1114⟩,⟨Z2002,(R (R Z6468 u21 21) u85 85),Z2002,Z2002⟩,⟨Z2962,(R Z7346 u89 89),Z2962,Z2962⟩,Z3762⟩⟩,⟨⟨⟨Z293,Z4106,Z293,Z293⟩,⟨(R u32 Z1425 32),Z5309,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2241 u111 111),(R Z6812 u83 83),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3189,(R (R Z7491 u82 82) u83 83),Z3189,Z3189⟩⟩,⟨⟨(R u74 Z594 74),Z4292,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1599 96),Z5748,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2405 48),(R Z6990 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3433,(R Z7601 u83 83),Z3433,Z3433⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4498,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1833,(R (R Z6123 u21 21) u85 85),Z1833,Z1833⟩,⟨Z2774,Z7139,Z2774,Z2774⟩,⟨Z3620,(R Z7696 u89 89),Z3620,Z3620⟩⟩,⟨⟨Z1194,Z4668,Z1194,Z1194⟩,⟨(R u112 Z2058 112),Z6548,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3005,Z7386,Z3005,Z3005⟩,Z3821⟩⟩,⟨⟨⟨(R u72 Z382 72),Z4156,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1472,Z5429,Z1472,Z1472⟩,⟨(R u112 Z2281 112),(R Z6833 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3250,(R (R (R Z7510 u21 21) u82 82) u85 85),Z3250,Z3250⟩⟩,⟨⟨Z634,Z4348,Z634,Z634⟩,⟨(R u32 Z1636 32),(R Z5787 u100 100),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2477 112),(R Z7057 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3463,(R (R (R Z7636 u21 21) u85 85) u89 89),Z3463,Z3463⟩⟩,⟨⟨Z941,Z4542,Z941,Z941⟩,⟨(R u37 (R Z1894 u33 33) 37),(R Z6305 u89 89),(R u37 (R Z1894 u33 33) 37),(R u37 (R Z1894 u33 33) 37)⟩,⟨Z2807,(R Z7294 u83 83),Z2807,Z2807⟩,⟨Z3661,Z7753,Z3661,Z3661⟩⟩,⟨⟨(R u96 Z1236 96),Z4710,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2136,Z6680,Z2136,Z2136⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z7414 u83 83),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩,Z3855⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42643 ok42643)
