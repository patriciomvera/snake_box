import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s14014 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 15973253230) (lf 2113540) (lf 2113540)) (lf 12685107381) (lf 3195139) (lf 90169080446984)) (node (lf 927837191354310794) (lf 113263389532298) (lf 3342667) (lf 76971317035020)) (node (lf 990895282853224588) (lf 8120901719) (lf 8043618180232095678508) (lf 9530130446)) (node (lf 61026049810447) (lf 16644964552) (lf 141297579343898) (lf 1071939182068908054))) (node (node (node (lf 1122313) (lf 5503336490) (lf 1122313) (lf 1122313)) (lf 466993) (lf 3244303) (lf 84671522357256)) (node (lf 46732801155093) (lf 61028197556239) (lf 3473761) (lf 90169349718028)) (node (lf 1319069) (lf 104576584825608357357961242) (lf 9372026952319524274228) (lf 11006197780)) (node (lf 11879686313) (lf 1648386740367253550) (lf 2105508) (lf 84665751126042))) (node (node (node (lf 13624254603) (lf 671794) (lf 13624254603) (lf 13624254603)) (lf 630857) (lf 3424553) (lf 74772293959688)) (node (lf 963870386017198226) (lf 7583965257) (lf 3244411) (lf 9395912716)) (node (lf 11678318759) (lf 16980353229) (lf 9372026973210245202010) (lf 5503336468)) (node (lf 30239992635415) (lf 16711868599) (lf 1157536168196784198) (lf 91270471303206))) (node (node (node (lf 112710479093893) (lf 13556990026) (lf 112710479093893) (lf 112710479093893)) (lf 4899528713) (lf 3375425) (lf 74774978641928)) (node (lf 1270064576834289691) (lf 12544200349672429731860) (lf 6862972507520915324956) (lf 90169483345934)) (node (lf 163830319906859) (lf 17114587295) (lf 1157516373229092878) (lf 90170020216854)) (node (lf 12416524441) (lf 1711438235534327868) (lf 738667313829609480) (lf 11006525490)))) (node (node (node (node (lf 9799024772) (lf 11140415526) (lf 9799024772) (lf 9799024772)) (lf 16980091061) (lf 3293443) (lf 891787497707831304)) (node (lf 26939175854089) (lf 5167996941) (lf 3227987) (lf 8781325796003048243212)) (node (lf 86441664369572614550765582) (lf 14564384969) (lf 7600896323561772761134) (lf 9530458126)) (node (lf 131403384938639) (lf 136355549610152) (lf 141298385584166) (lf 10067329046))) (node (node (node (lf 9740205152083657170948) (lf 13288128554) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 1564833) (lf 3277077) (lf 90169080692744)) (node (lf 10182981059645553156100) (lf 131405666967751) (lf 3244399) (lf 76974001569804)) (node (lf 95119098552453) (lf 122060556427466) (lf 9372062982216054931510) (lf 11006525460)) (node (lf 168228903354419) (lf 139654084813006) (lf 91270270042150) (lf 84667898675226))) (node (node (node (lf 1155085) (lf 999474) (lf 1155085) (lf 1155085)) (lf 630789) (lf 3309867) (lf 909801896485994504)) (node (lf 13745439023113) (lf 14027448521) (lf 3416479) (lf 90169483100174)) (node (lf 26940786663433) (lf 6376054863) (lf 725157614459142152) (lf 108859839004692)) (node (lf 3825655849) (lf 139654621479094) (lf 1157555959674814538) (lf 91270471630886))) (node (node (lf 7527046280383705464964) (lf 14564270279) (lf 3178821) (lf 738668413609689100)) (node (lf 6862900449933387776138) (lf 1761367) (lf 9297996768450533867548) (lf 1071946880798015502)) (node (lf 26941055131661) (lf 1827033) (lf 5503197204) (lf 11007082518)) (node (lf 34638576115755) (lf 1153061708313116862) (lf 630578720125583368) (lf 909835987386449990)))) (node (node (node (node (lf 73733) (lf 108862791794726) (lf 73733) (lf 73733)) (lf 12819325111) (lf 3416479) (lf 74774978134024)) (node (lf 97316511015053) (lf 14832738507) (lf 3424597) (lf 693631311784656908)) (node (lf 8191210140627843104918) (lf 14564270233) (lf 9150422825756193669166) (lf 10066509844)) (node (lf 3288719405) (lf 16107798700) (lf 11006910514) (lf 891802896508174362))) (node (node (node (lf 110511187435657) (lf 15972810794) (lf 110511187435657) (lf 110511187435657)) (lf 2105533) (lf 3277083) (lf 1071946880395362312)) (node (lf 100615582834835) (lf 131406606491851) (lf 3457393) (lf 1071933684510507020)) (node (lf 98967322140804) (lf 122060489179290) (lf 8855364999165921312826) (lf 91264968343572)) (node (lf 31339638579221) (lf 139654017433774) (lf 10805198890) (lf 108861986488346))) (node (node (node (lf 42334217805837) (lf 1071965570347974726) (lf 42334217805837) (lf 42334217805837)) (lf 179225630408775) (lf 3162419) (lf 74774978379784)) (node (lf 972878685320454280) (lf 14027399313) (lf 3383707) (lf 675618012786769934)) (node (lf 11342766245) (lf 14967070935) (lf 10805641224) (lf 671764)) (node (lf 8120639529) (lf 69827377979483) (lf 10805526610) (lf 108862657577002))) (node (node (lf 1216014782356914191) (lf 1663051) (lf 3227975) (lf 78074720927756)) (node (lf 8043618171440365453450) (lf 12617996333166656798742) (lf 9372026939125384740892) (lf 78068681359374)) (node (lf 12684992677) (lf 2105565) (lf 2105364) (lf 82466727870486)) (node (lf 67623924949019) (lf 1056889) (lf 639585915219591176) (lf 108862658003014)))) (node (node (node (node (lf 9463472261) (lf 91267653058598) (lf 9463472261) (lf 9463472261)) (lf 12819292319) (lf 3211529) (lf 675614716399370248)) (node (lf 10403111059) (lf 1695823) (lf 3539291) (lf 90169349062668)) (node (lf 270365) (lf 67626072694859) (lf 9371873826633658515502) (lf 84667898478612)) (node (lf 7583703057) (lf 69826572574799) (lf 111061680865313) (lf 11007115290))) (node (node (node (lf 900812294652502148) (lf 111056177938482) (lf 900812294652502148) (lf 900812294652502148)) (lf 1450145) (lf 3522847) (lf 91268592222216)) (node (lf 100615985488019) (lf 8781650092566125297862) (lf 3408249) (lf 891789700221157388)) (node (lf 161631296618535) (lf 8389369885) (lf 9371927876426256826426) (lf 5503270932)) (node (lf 12617973941) (lf 1974449) (lf 111061479538738) (lf 10335436826))) (node (node (node (lf 86321394720901) (lf 13288554566) (lf 86321394720901) (lf 86321394720901)) (lf 13826064583) (lf 3309875) (lf 111059801817096)) (node (lf 50031738724379) (lf 185823505596499) (lf 9371765728147973521432) (lf 84671925010446)) (node (lf 11342749833) (lf 14967038159) (lf 76974471659532) (lf 738675011350642710)) (node (lf 16711622839) (lf 1702429936701104186) (lf 2105466) (lf 1343530))) (node (node (lf 113811198828687) (lf 181425459019851) (lf 3195211) (lf 76968632680460)) (node (lf 33537051025429) (lf 122609976533143) (lf 9371927861033094037534) (lf 78073513263118)) (node (lf 1433647) (lf 1777825) (lf 10805755926) (lf 10066739222)) (node (lf 4094124085) (lf 2105593) (lf 639585919380340744) (lf 111061681258570))))) (node (node (node (node (node (lf 1138821) (lf 130852890558574) (lf 1138821) (lf 1138821)) (lf 12685107357) (lf 3219847) (lf 747672307484491784)) (node (lf 1187857) (lf 119860459298954) (lf 3457359) (lf 9395404812)) (node (lf 1302559) (lf 8120901717) (lf 9372026947921477763116) (lf 78073513525262)) (node (lf 61026049777679) (lf 16644964520) (lf 10805788698) (lf 10067001366))) (node (node (node (lf 40134926082057) (lf 130849266090026) (lf 40134926082057) (lf 40134926082057)) (lf 96718788214909369626001440) (lf 3408145) (lf 693629117593239560)) (node (lf 46732801187861) (lf 61028197523471) (lf 3514795) (lf 91268860657676)) (node (lf 1319065) (lf 104576584825608357357895706) (lf 9371846809433940754486) (lf 11006263316)) (node (lf 11879686289) (lf 1648379043718479918) (lf 11006853153) (lf 84667898609690))) (node (node (node (lf 10403045515) (lf 8187953202) (lf 10403045515) (lf 10403045515)) (lf 696393) (lf 3195179) (lf 9127149576)) (node (lf 963870386419859607) (lf 5436416017) (lf 3309947) (lf 76974001897484)) (node (lf 12215189671) (lf 14832738461) (lf 9372063014101892137072) (lf 409620)) (node (lf 12416639143) (lf 2089175) (lf 1157555959406379078) (lf 91270471368742))) (node (node (node (lf 112711552835717) (lf 130850071887954) (lf 112711552835717) (lf 112711552835717)) (lf 5436416009) (lf 3408193) (lf 1071931486293049352)) (node (lf 120407060603027) (lf 14765719765) (lf 9371729701549977747484) (lf 891802895702867982)) (node (lf 163831125213227) (lf 778329) (lf 141296773971982) (lf 909817294749253654)) (node (lf 16711622809) (lf 140754468700348) (lf 630578717441228808) (lf 130852890460210)))) (node (node (node (node (lf 1089541) (lf 909818389160411174) (lf 1089541) (lf 1089541)) (lf 4228341815) (lf 3318163) (lf 909801896485748744)) (node (lf 82209907429036952849072140) (lf 5436448781) (lf 3277139) (lf 82472767504396)) (node (lf 87421577519247) (lf 16711885015) (lf 7822257252446690033710) (lf 90170019987476)) (node (lf 855780697969049742) (lf 16174915757) (lf 11007172650) (lf 747687708432056346))) (node (node (node (lf 92918464454789) (lf 13556596778) (lf 92918464454789) (lf 92918464454789)) (lf 2105535) (lf 3293461) (lf 891802895300214792)) (node (lf 1237015) (lf 122609439695047) (lf 3285391) (lf 891789696731332620)) (node (lf 99517413499013) (lf 122060556427418) (lf 9372080996614564446262) (lf 130852890460180)) (node (lf 168229171789875) (lf 139654084812974) (lf 1157555957258895398) (lf 1071941381091901466))) (node (node (node (lf 24740957921293) (lf 909835981883523142) (lf 24740957921293) (lf 24740957921293)) (lf 696325) (lf 3326251) (lf 74772294025224)) (node (lf 84628054252200188107210772) (lf 14027448465) (lf 3473789) (lf 909805195020632078)) (node (lf 31338833174537) (lf 8523604055) (lf 747686057956655112) (lf 111056177938452)) (node (lf 8120639543) (lf 1693423836756377656) (lf 111059332448330) (lf 11141414950))) (node (node (lf 7527046286980775231620) (lf 13490512009) (lf 3342661) (lf 639588116256112652)) (node (lf 8043492070650799079562) (lf 48934106587207) (lf 9371783744745506291740) (lf 11007016974)) (node (lf 33538124898317) (lf 1827025) (lf 10805198868) (lf 90170020806678)) (node (lf 34638576050203) (lf 2105473) (lf 8781280757807751200776) (lf 108862657675334)))) (node (node (node (node (lf 1409392645) (lf 891803993872318502) (lf 1409392645) (lf 1409392645)) (lf 12819325103) (lf 3482023) (lf 738672811387830280)) (node (lf 7674638256168252850316) (lf 13758980237) (lf 3424599) (lf 8781343810401557757964)) (node (lf 8191210140627843104910) (lf 16711884953) (lf 9297996778346138517550) (lf 82471559544852)) (node (lf 3288703017) (lf 16913105068) (lf 108862657576993) (lf 909817295017689114))) (node (node (node (lf 110512261177481) (lf 999466) (lf 110512261177481) (lf 110512261177481)) (lf 1515697) (lf 3293467) (lf 11006967816)) (node (lf 118207768879251) (lf 122609439694991) (lf 3482023) (lf 9395650572)) (node (lf 98967590576260) (lf 6241869909) (lf 9371873833230728282170) (lf 11140382740)) (node (lf 33538661834773) (lf 13577380161132323012656) (lf 141303216980010) (lf 891797396802551834))) (node (node (node (lf 9887797112474236461060) (lf 13288226886) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 179226167279687) (lf 3195187) (lf 108860778528776)) (node (lf 1269787) (lf 50033618231379) (lf 3539327) (lf 82472901722126)) (node (lf 11879653543) (lf 14967070927) (lf 88519813840904) (lf 8187953172)) (node (lf 8120639513) (lf 69827377979451) (lf 8658042962) (lf 111061680865322))) (node (node (lf 1216014783430656015) (lf 50033081294923) (lf 3260743) (lf 675616911396077580)) (node (lf 8043618172539877081226) (lf 14564384967) (lf 9297996769550045495326) (lf 9529802766)) (node (lf 11611185293) (lf 1810593) (lf 8187551764) (lf 10066673686)) (node (lf 67623924883483) (lf 1056881) (lf 738668413341253640) (lf 111061680930890)))) (node (node (node (node (lf 11074084997) (lf 130853024677926) (lf 11074084997) (lf 11074084997)) (lf 12819226783) (lf 3178765) (lf 82472499068936)) (node (lf 10335994003) (lf 44535523139655) (lf 3318163) (lf 909817294078165004)) (node (lf 270361) (lf 50033349713947) (lf 9371927869829187059758) (lf 10334978068)) (node (lf 11879702701) (lf 69826572574767) (lf 111061681315914) (lf 90170289242138))) (node (node (node (lf 900812294652559497) (lf 13556596786) (lf 900812294652559497) (lf 900812294652559497)) (lf 2105521) (lf 3211559) (lf 747672313121783816)) (node (lf 118209782210711) (lf 8781650092566125297806) (lf 3449251) (lf 909804096046317580)) (node (lf 161631833489447) (lf 14832853197) (lf 9372026963314640552008) (lf 344084)) (node (lf 1499191) (lf 2089209) (lf 1318962) (lf 84670583291930))) (node (node (node (lf 112709673787525) (lf 13556662346) (lf 112709673787525) (lf 112709673787525)) (lf 14362935495) (lf 3326259) (lf 909801899707416584)) (node (lf 50031738740763) (lf 5704933397) (lf 8043618169236979400728) (lf 693632416128122894)) (node (lf 6789194545579406164104) (lf 14967038111) (lf 76974471987212) (lf 693636809342795798)) (node (lf 12416622761) (lf 1702428837122097210) (lf 630578715964833800) (lf 11006853162))) (node (node (lf 783713206245908618) (lf 120410416455883) (lf 3244363) (lf 76969169551372)) (node (lf 51129237069845) (lf 14430036119) (lf 9372026940224896368670) (lf 891790799732785166)) (node (lf 26941189349415) (lf 2105553) (lf 10067386390) (lf 108861718052886)) (node (lf 4094124077) (lf 2105585) (lf 78074452492296) (lf 130852890460242))))) (node (node (node (node (node (lf 1204357) (lf 1343610) (lf 1204357) (lf 1204357)) (lf 12685058221) (lf 3227907) (lf 74769609424904)) (node (lf 9346855575561) (lf 119860593516682) (lf 3162451) (lf 76974001389580)) (node (lf 17044242358287) (lf 8120901705) (lf 6862999539014284247086) (lf 130851414065166)) (node (lf 97318524477583) (lf 16107765928) (lf 17248239642) (lf 82471560036374))) (node (node (node (lf 9740205143287027277828) (lf 409642) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 1564861) (lf 3490065) (lf 747687707224096776)) (node (lf 10182981046451145187332) (lf 100949364644900102929465358) (lf 3539297) (lf 76969169731596)) (node (lf 1319057) (lf 121510733373595) (lf 9371900852629469298742) (lf 108862657576980)) (node (lf 11879653521) (lf 1648386740299874350) (lf 91270269976614) (lf 10335109146))) (node (node (node (lf 13624270987) (lf 15972810802) (lf 13624270987) (lf 13624270987)) (lf 598021) (lf 3244331) (lf 74774978314248)) (node (lf 963870386419851410) (lf 7583965201) (lf 3342715) (lf 1071933685316304908)) (node (lf 12215238823) (lf 6376087639) (lf 9372081028500401651824) (lf 8187691028)) (node (lf 12819292311) (lf 1761463) (lf 13288874054) (lf 891803996690890790))) (node (node (node (lf 112711552966797) (lf 999506) (lf 112711552966797) (lf 112711552966797)) (lf 5973286921) (lf 3440961) (lf 9127804936)) (node (lf 120407194820755) (lf 14765719765) (lf 9371765730346996776988) (lf 909817294212382734)) (node (lf 163831125229611) (lf 106390194915959185433296928) (lf 1157536164438687758) (lf 90170020478998)) (node (lf 1531963) (lf 2089087) (lf 630578717978099720) (lf 1343538)))) (node (node (node (node (lf 872488965) (lf 91264968441894) (lf 872488965) (lf 872488965)) (lf 4228309023) (lf 3326211) (lf 74772293779464)) (node (lf 82209907429036952849072136) (lf 6241755149) (lf 3293523) (lf 738675010679554060)) (node (lf 105014032031887) (lf 14564384921) (lf 8043618181331607306286) (lf 82468875190292)) (node (lf 1071961176731410598) (lf 16913400012) (lf 17248321578) (lf 90170288586778))) (node (node (node (lf 92919001325701) (lf 671786) (lf 92919001325701) (lf 92919001325701)) (lf 1548465) (lf 3408153) (lf 909817293809729544)) (node (lf 47832447049751) (lf 131405532717255) (lf 3309935) (lf 909804095509250060)) (node (lf 98967590600869) (lf 999920078253801626) (lf 8043699252721969889338) (lf 1343508)) (node (lf 168229171806259) (lf 131957436039342) (lf 141298385240102) (lf 10335174682))) (node (node (node (lf 42333143965709) (lf 111063962566726) (lf 42333143965709) (lf 42333143965709)) (lf 1459212463857270788) (lf 3391789) (lf 1071931485487251464)) (node (lf 972878685320454294) (lf 14027432137) (lf 3506557) (lf 9529622542)) (node (lf 1333096279248805896) (lf 6376054815) (lf 88519813185544) (lf 13556596756)) (node (lf 3825639449) (lf 1693423836756377656) (lf 1318994) (lf 91270471958566))) (node (node (lf 1171471) (lf 14564270217) (lf 3162439) (lf 639588118403596300)) (node (lf 8043618172539944263826) (lf 52232641470535) (lf 8043699236229295472668) (lf 90169483935758)) (node (lf 1351112876781576204) (lf 2105567) (lf 8657715220) (lf 747680004871340054)) (node (lf 32439015923739) (lf 1056895) (lf 76974940848136) (lf 1071965573972082758)))) (node (node (node (node (lf 106501) (lf 111061815083046) (lf 106501) (lf 106501)) (lf 12819325087) (lf 3547567) (lf 675614713715015688)) (node (lf 7674638256168252850312) (lf 14832738445) (lf 3391835) (lf 84671790792716)) (node (lf 8191210140627843072142) (lf 1794139) (lf 9371783754641110941742) (lf 90170288455700)) (node (lf 3288702993) (lf 138554572898476) (lf 108862658060358) (lf 90170288914458))) (node (node (node (lf 110512261243017) (lf 13288128562) (lf 110512261243017) (lf 110512261243017)) (lf 1515681) (lf 3490077) (lf 90169081282568)) (node (lf 118208171548823) (lf 131405532717199) (lf 3506545) (lf 76974001635340)) (node (lf 1368103) (lf 6241869901) (lf 8855419042361449857082) (lf 91267652698132)) (node (lf 1387141674337476628) (lf 1657395039200477232) (lf 2105386) (lf 111061009776666))) (node (node (node (lf 9887797121270329483268) (lf 130855172161606) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 179226167328839) (lf 3227955) (lf 891787501197901832)) (node (lf 32437673631771) (lf 185823237144659) (lf 8043618164838932889616) (lf 738675010813771790)) (node (lf 12416524455) (lf 17114587355) (lf 1157507577001721868) (lf 130850071887892)) (node (lf 12416639157) (lf 68727731871803) (lf 17248927854) (lf 11006525482))) (node (node (lf 1216014783430770703) (lf 181424653697099) (lf 3293511) (lf 693631310173995020)) (node (lf 1286173) (lf 119311441649815) (lf 9371783745845017919518) (lf 909805195020877838)) (node (lf 12684992653) (lf 1777873) (lf 8658042900) (lf 909809593067388950)) (node (lf 12752224443) (lf 2105599) (lf 639585917232857096) (lf 1071967772995338314)))) (node (node (node (node (lf 11074117765) (lf 11141070886) (lf 11074117765) (lf 11074117765)) (lf 17114325167) (lf 3244301) (lf 738675010411118600)) (node (lf 29139004497941) (lf 61028197556295) (lf 3408225) (lf 90169349390348)) (node (lf 270353) (lf 67626072694811) (lf 9372080992216517935150) (lf 84670582833172)) (node (lf 11879702697) (lf 62129856700463) (lf 141300801503306) (lf 747682203894595610))) (node (node (node (lf 9597722763) (lf 111058862293042) (lf 9597722763) (lf 9597722763)) (lf 2105505) (lf 3309863) (lf 74770146476040)) (node (lf 819742003801809042) (lf 8781650092566125265038) (lf 3187075) (lf 111060070252556)) (node (lf 161631833538599) (lf 16980353243) (lf 9372026969911710318676) (lf 8187625492)) (node (lf 31339772796967) (lf 2040023) (lf 2105394) (lf 130852219371546))) (node (node (node (lf 112711552868493) (lf 111058862358602) (lf 112711552868493) (lf 112711552868493)) (lf 14362984647) (lf 3391797) (lf 1071931485487513608)) (node (lf 1270064574955225115) (lf 5973385237) (lf 9372026936926361485336) (lf 747687707626749966)) (node (lf 32438747504683) (lf 17114587343) (lf 693632410155433998) (lf 747687708163620886)) (node (lf 12416622745) (lf 1702429936633724986) (lf 5534653800828964536328) (lf 108862657577010))) (node (node (lf 927828394321764490) (lf 113813212455051) (lf 3260747) (lf 891789696731086860)) (node (lf 85837127663781805736230924) (lf 1777753) (lf 9371765736944066543656) (lf 909805195557945358)) (node (lf 25841409253391) (lf 9445732885817342951584) (lf 141297311498262) (lf 891795197779296278)) (node (lf 4094009373) (lf 3162371) (lf 675614712372822024) (lf 1343570))))) (node (node (node (node (node (lf 1204363) (lf 91264968376358) (lf 1204363) (lf 1204363)) (lf 12685058205) (lf 3260675) (lf 74770146295816)) (node (lf 26939175854093) (lf 1679437) (lf 3195219) (lf 675616915422625804)) (node (lf 86441664369572614550798358) (lf 8120901657) (lf 7600878309163263246382) (lf 1071934784827932686)) (node (lf 105015105872015) (lf 16644636840) (lf 141297579933722) (lf 130851950936086))) (node (node (node (lf 9740205152083120300036) (lf 8187691050) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 1564849) (lf 3178773) (lf 90169080627208)) (node (lf 10182981059645284720644) (lf 114912858300615) (lf 3211631) (lf 9395585036)) (node (lf 99517413531813) (lf 122610245001371) (lf 9372026953419035902006) (lf 111061680865300)) (node (lf 32439284441139) (lf 140203773255855) (lf 141298384584742) (lf 909811792090644506))) (node (node (node (lf 13624369291) (lf 130850071887922) (lf 13624369291) (lf 13624369291)) (lf 696397) (lf 3260715) (lf 891787497708077064)) (node (lf 1253401) (lf 14027448525) (lf 3391869) (lf 9396240396)) (node (lf 1384489) (lf 6376087631) (lf 1157502079175065608) (lf 13288128532)) (node (lf 12282290327) (lf 17114521783) (lf 108862456676422) (lf 909818395200405542))) (node (node (node (lf 6346382602072256233604) (lf 15972909166) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 14027399367) (lf 3522881) (lf 639588114242846732)) (node (lf 120407194820747) (lf 14765719765) (lf 8043618171436002656284) (lf 90169483608078)) (node (lf 1417261) (lf 1827037) (lf 1157555955648282638) (lf 1071946881334886422)) (node (lf 33539064422427) (lf 14093889002893577273406) (lf 7453115184498247565320) (lf 11006853170)))) (node (node (node (node (lf 1409359877) (lf 11140481062) (lf 1409359877) (lf 1409359877)) (lf 8523341879) (lf 3350935) (lf 9126969352)) (node (lf 79724190736521) (lf 14027432139) (lf 3342675) (lf 693631311247785996)) (node (lf 122606218043535) (lf 16711885001) (lf 8855274920576303972398) (lf 1071939182068416532)) (node (lf 1071961176731410574) (lf 16913399980) (lf 11007172658) (lf 90170288652314))) (node (node (node (lf 92919001391241) (lf 8187953194) (lf 92919001391241) (lf 92919001391241)) (lf 1548449) (lf 3244315) (lf 90169080954888)) (node (lf 87421443301523) (lf 113813078204559) (lf 3408241) (lf 76971317280780)) (node (lf 94569275629700) (lf 120960977551514) (lf 9298077849736501100602) (lf 11006853140)) (node (lf 1482805) (lf 1144046262788145326) (lf 17247387690) (lf 84670583029786))) (node (node (node (lf 42334217707533) (lf 909835984567877702) (lf 42334217707533) (lf 42334217707533)) (lf 47834058006599) (lf 3457325) (lf 9127215112)) (node (lf 7969822190145161576584) (lf 14027432081) (lf 3359103) (lf 78073513017358)) (node (lf 92919941079177) (lf 8523603999) (lf 88519813513224) (lf 111058862293012)) (node (lf 8120639541) (lf 2040025) (lf 8187953185) (lf 11006263338))) (node (node (lf 1215997190170869775) (lf 972891882211819656) (lf 3211591) (lf 8781289767206029213708)) (node (lf 8043618172539944263818) (lf 47834326425623) (lf 9371927859933582409756) (lf 91268994875406)) (node (lf 11879686309) (lf 1826977) (lf 1318932) (lf 91269531746326)) (node (lf 67623924949035) (lf 1056893) (lf 630578722809937928) (lf 13288898630)))) (node (node (node (node (lf 172037) (lf 11140743206) (lf 172037) (lf 172037)) (lf 12819292335) (lf 3178761) (lf 7453160220494521352200)) (node (lf 7674638256168252833928) (lf 990906280989769868) (lf 3440987) (lf 693631316616495116)) (node (lf 270367) (lf 67626206978131) (lf 9298086850338686091310) (lf 84665750994964)) (node (lf 3288670225) (lf 1957999) (lf 141300533067846) (lf 1071946881603321882))) (node (node (node (lf 756688309946753156) (lf 108859839004722) (lf 756688309946753156) (lf 756688309946753156)) (lf 2105529) (lf 3408159) (lf 747672310437429256)) (node (lf 118209782161559) (lf 131405532684431) (lf 3252619) (lf 108861046964236)) (node (lf 30239724216359) (lf 6241755165) (lf 9298140900131284402234) (lf 3355787284)) (node (lf 103366442524836) (lf 1974511) (lf 17247977514) (lf 1071941381092163610))) (node (node (node (lf 112711552835723) (lf 1071965571153510470) (lf 112711552835723) (lf 112711552835723)) (lf 117661570236615) (lf 3277107) (lf 909801897023062024)) (node (lf 50029859676187) (lf 185823505580115) (lf 9372026932528314974224) (lf 693632411296284686)) (node (lf 11342766217) (lf 14967070879) (lf 76971317141516) (lf 999444)) (node (lf 12416639129) (lf 69827243499579) (lf 1319034) (lf 130852890460202))) (node (node (lf 113811198713999) (lf 181425459003467) (lf 3342663) (lf 90169348882444)) (node (lf 15944730714125) (lf 14967038151) (lf 8043699237328807100446) (lf 9529868302)) (node (lf 846773498580074636) (lf 2105561) (lf 10066599958) (lf 1071939182068645910)) (node (lf 104466222637210) (lf 2105597) (lf 7453124191697502322696) (lf 13557334090)))) (node (node (node (node (lf 90169349832837) (lf 108856349179946) (lf 90169349832837) (lf 90169349832837)) (lf 516145) (lf 3211535) (lf 693629112224530440)) (node (lf 46731190542357) (lf 43435743043599) (lf 3440993) (lf 11007000588)) (node (lf 1319071) (lf 67626072629275) (lf 7822257255745224917044) (lf 91270471270420)) (node (lf 11879702673) (lf 69826438094895) (lf 1343649) (lf 91269800181786))) (node (node (node (lf 10403029131) (lf 130849266352178) (lf 10403029131) (lf 10403029131)) (lf 9445588753034933305504) (lf 3326247) (lf 909801896485928968)) (node (lf 963857191877664914) (lf 5436465229) (lf 3219847) (lf 1071933684510769164)) (node (lf 100617059377319) (lf 14832853149) (lf 9372026971011221946454) (lf 111055640870932)) (node (lf 34638307680295) (lf 17114800311) (lf 17247977522) (lf 10335764506))) (node (node (node (lf 95118293049477) (lf 1071967770176766026) (lf 95118293049477) (lf 95118293049477)) (lf 1646665) (lf 3350935) (lf 9127477256)) (node (lf 1270064576834273307) (lf 6241820693) (lf 9371657643955939688476) (lf 90169483280398)) (node (lf 1342104577880981547) (lf 14966972575) (lf 693632416597884942) (lf 90170020151318)) (node (lf 16711622837) (lf 14020102025499227422780) (lf 5682227753418909384712) (lf 111061680865330))) (node (node (lf 927837190414786698) (lf 981897982156300426) (lf 3293515) (lf 909804095509004300)) (node (lf 990895282853224602) (lf 5973401685) (lf 9372026945722454507560) (lf 909805198242299918)) (node (lf 61026049810471) (lf 16711753897) (lf 141297579278362) (lf 111060741341206)) (node (lf 8389107741) (lf 3187075) (lf 693629111150739464) (lf 11006853202))))))
set_option maxRecDepth 524288 in
private def p14014 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x142428c85170a0e0f4c10f85ac860f1014000423d847a0db4115811301320452182c307060a170a19bc33702fa060c2d943378b0a169a183c2a105461702182c29f0b910c06454813c858712dc25442558632223413c4221863e09e210fc5bf038215f2106c13d03fb102421e41d380020594222840483a3026408580c48397042c079402d805a0fec1fa8531073614ca0d1c255032f000423784bf080103be25f80ee832b042c0404127897e129a084c3d107ae14ba080c8b302c500b61cf839d005903f6082807580ea000444584208127068c04940e790de057a06dc2cd06760df206cc3f30765033e0908100816f02dc0eb80ce809b0474026833701f9012e08c81fd009603f2067c30d019902360bb808c819712d4251842481170664162808a816b128c21a4089811213bc27580db09bd022604484f501ae14e2057c0af016a07c40f985ae816b16dc0f685be8163105421c40af8afe161c0f78580811b0a5c1ca408981b2035427c408787ea138c1fb83f50a3a146c1ea8514805b0fec1fa8371047a08c4058802d020213c2016c3f707ea0fec2a283f90a860fac01684d909b900c616b848507fe11a4126402d805a02ac294402f83fe0ce41ef85d9079500b61fd83f5005a104426383f70a8a07fc19c83eb07c100b61fa83fb07f2150c1f584b9005a137418381d3079900b61bb823d046e033405883f507f20fec1bd823d047600b426b8097005e00c41c4402d87ea0fe41fd8543011214fc0438521019602340e8802d09fd02361fa83fb011214fc25c83f507f20fec2a18301113100b611e823706ee034401083f507f20fec2a18301093a108c1fb8545067204641f58035005a14ec161836507e202341a6854100da13ec05788ad01ce0022044c3f507f6118c1fb854503fe04641fc854307d602d405b84fb0442072c106822307ea0fec043852107f20ddc11e823701a2022406584d7005e0e22065c0b107f60fd40cb819509fe049c281408987f60fd4018803509ae065c27f408788c610dc21683f707ea0fec2a281ff023202c41fc854307d60dec11e823b039e032c26e84fd06c60c04182853f0a7614a405a80b709f608841068223021201b404984d701120fec1fa8377046e087c0cb808709fe042401a84fb016a033a044c3f507f60fe42a184fd060a14ec180853f06c610b406584dd039e118c21b83f70a8a07fc08c80b107d6155405a80b709f6088410682230212065c04484ff006a151a27ec3f507f60fe42a181cf09f9032e0e78119060e02740654571813214f601f800881630fd41fd80b109ba0fd41fd837706e208dc11881b905ce14f42b8852091330fac1e6452b856e0ea2196c37706f609ba07fc3fb07f20e0a058c52901fe0fd41fc80b301620f2207fc52b07f60fd4004803d007e010407f832d09e116160c085aa865b0fd41fd823d115a13ec1b8836d0b0a035c19685408a570ddc11e82370032034207fc371047a08c407f4529847a08dc1bb80cc8a4f0114004452585aa22640d4452387f60fe40ab838281ff00fc07f44fd87d62302272c37b047a08ec019809689630fec1fc81510705104e20984b089b30c1c0e988d0876b007400442e5808e0022110c3f507f214a41bb837104420c0c17285248583066416283b484430fec1fb838d071e0fd41b8823d046208842728065020108861fa83f90a520fec29383f70a560fac1bb823d046e0ce40ff83e111a2131c11081d103a6104427e84d9095e03441da80350582148a468c1ff06720f341f085d9897216f626484c687ab03641ea85868b6b17642da81ef0b79233e1b8823d04620402466c04301e5232e16c848b8002122c2558406897b042c0754417897a105a464c31905ad231e1fa835d06f90fc61f88301068a0d92456c22b06da044a071c2070242038c07f40ef88de094a076c0ef000e03b2268c4630445112e22588ad04a111862308222899f07bc0d644a5882a1292226c4c90899113e22784b30995118623084d1099d23163ff831b0ff11176264845c918706d4111845d0992118a460c4b9079522fe16b80e1085f12240d0c4b7085d049e0d08205024e05da0dbc127040a06da2d2c5a50b4e08fa45ec4ab088d22ee1438274910b09d44428162819f048c06748b988f6122245bc4b70841100e128846f080611e413a48b58912130625b84c09167221413b487982fa21e40b0456382fe060c2b148a99152094223ac49b08e922c60be8164881f103c225440b88921026000840b081122be13c888502c910fe207843e915b103c23b441f897e107a21dc43b027922ae1fd83f907020e0c12f814704a204e4454c475093610f2453c25505b2229623784bf090d11ee25b847a884f12f421348a381ee037a450c1ab11320b5a246c49b0919227e255848a913b05fc0b0489b85b206b444cc48d0936116244bc1830279225607b8013015110ee21d840308a606b22b8c0a10ae1224e0d48453080610ec09d441b897a106a448c4ab08ad223e13b888d800211ec445c4b7080922260478887807a01fa442c44908ff126c23f4883853a09e412a887308f1220625e846890ff07b40d6487d82ce058243dc147027121e62218403087604e243bc03d001121d6224816490e712fc2374445896e1112438c17f10d604f4437c44310db12fc21d486b82fe0592434c17f0279) (q (ReplayFast.packedGroup 6 0x55c0a18039070e075c06643f9862a0a121fbc2db0e590b2612d82c904b90fd6002800309790fae16d82d687b7006443b43cb85ae22d41ed407d824a047c157807c878f104408e43b383b607540a143af803a05cc099433f81d20cfc06742d184d60962049c38303be06e201bc03700720b4404943ad82e205bc0f0439d840e019a1cdc045055e0a021ccc25d078e0eba1bec2b505010dee17782d486ef051c0134371829e006c26f8131011600b60a1821703aa00b20ecc15103b2050a1b6c76d01321e721b0c25904ba09ee1a8827a86bb0c6425a43438686033a1adc13303b604ba19bc01b029e0c4a196c18902890c4e097820502610c2617d80c0860705440a142d986320b62171c35d07d10ae60648028852b0c641e6427d82ae050213dc30901b502ee10c80bb06b60452137c35f06c20ec211fc1250246006c0a78036847b0bbc453423b83820ae2066c313019908de17d825c84630edc1d6422b852a087e1db839082ab05540e18142805b00b427840db805a036a10dc02d06f90786016823e839f0a6414241b7891a0b5a06bc0d709d1057e250815e82ef12fc0d640d589da13dc06a852c82b705e41d9412982f20ffa088c1f302c903fe02183ea819707bc1ff4069803201a2057c31b05ad022e00d814f025d00b6016817907f60fe41bd8377047608ac1c1838101160e74137818d02b202bc14c85891156165a05cc48310e9022e04584b10b4102be1fd83f5075102360a384ea811700b41fd83f5047608ac0c6852b0315021e0b3815e80cb060c09c40638172044202ec47f04ed015e16080cb011500be02180e900b201ea016c5a100ae0fdc1fd838d005a0a4c0ad838f011a0ddc1b88231045607d407f81b700ba04a4171802f04ba0f1417d8145043e16d41fd83f5066e1452017c231045607d41fc83f704f609f400488cf047a03b404380af0a1a141428585130a2213840e7830307a200ba02bc3f707f60e34016829302b60e3c04680ff00ba08ec11881770962015a02ec045055e01fc272825880af08ec11b82310456158c1cd85a4805b078404683f707f60e341bd8371052e0e3c02e806300ae0024032817302b6059c143836d046208ac19481f504360cb415d811504ba03b41e280af028a00b410f8087066f0e64287432d910e0a642ce85b5110a163210dc3f907ea0dec1b682fb0792097405c807b0575056e0f085d4811b086c0ad808c860b0c641e542b983fa04ea0adc15b03c2086c2e1839d0b560c142b383f907f60e041bd836d057222241964305860a0cda0adc21b02b6023219bc33711550e6e0c0817f0ac102361fc83fb07060e041bd837704de0564046415b87f20fec1c1838104360dec0f0836d05720cb40ac88890736158c0ad859687370fec1fc838107060e7419681590b11056e1fc83fb070608ec11b81351156056c444839a8a1300342044507829e0502046c3fb07ee0dec1b8823b04620232281c04105260a0210dc3fb07f20fdc1bd8377047608c41c0838f071a0e0c137829302b205da0f0c3fb07ea0eaa089c21b022500d601a81e101a1065e0cb8250870b097c1c244ff810201f40cfc19f012d13f60bc846e89f70a7413a44f9825e04c40b381af07e10c3605e830d01a113d620581628943059c25044398872058a278c205033608fa271c4e302c113be205816089d706bc09844e382ce04ba26fc15102811376224845908ad136600e887689af097c174825a87670ecc0a244c983da0ffa263c011060d12fe44883948553004400b860084cf0aa4133825887e3058c1f881aa8977005c39144b9819204742088024896f003c1ca44b584f212ce45c82d6895312a413a415382a60502257c48b05a912ae0cf818c895311f444f82d487970f2c13b4429862a0f521b2c42906c9129e2de84ae894b079407444a382fa0582250c147025d127e12988a505a9127620484590351126e2008495890209d2249c00f080112460d480a105a9121616780948907003c204446f83760512234c27908cf0ba4232c29904b9118e18d825904b60a641748279117210ca22fc17902c1105618d843303da122444d8445037605940bc814480ab02140068307082a015222dc1ed080d115e0f684418356058c0d7843982ce04ca21bc04301320022077c0ef023910d618d81ed04f206b4218848088670c6c16c402f87de00ba1cdc39707350f9e1f683e687c30fbc1f0440188be1002218c45f08b510b624d84328857126c21544298966120a212c4bb0925108e25d84908843132424a441d895610c220cc4ab0851105625b841c882312fc20c436589420d92206c49f06c90ff624e836480030ff40004401881a000208ec4010001041e08b810681270494049408b823a022a160c3f3058106de0ed81b6812f049404b4095824a025208ac11f0229044608f811081a3048c06840cd82460332089c11f02250fa61fa83e887c70fdc1f140b7824602da071c33f01c5088e111846509761102203c1ad07e2058a202c22306ca129423343ff835a05941f8c8bd08ad0fae085807c87bf0adc12e4069807a023c03443d581320f4e08588cc832b010c0ca43cd84f20f2e45c82d8876706ec0d6439d87f60fe41bd83770702148c137439b860a0a742b24395880e0002039c08500e50e2600c857086c70c7416b434d863a0b6210fc3f707ea) (ReplayFast.packedGroup 6 0xb6c18c81ef07d6228424481af088a10e2155c0170156033415586390c86199428985fa8a630bdc15c8032845705cc115452d835e0ebc35344d78066135c17b4523800a0edc29844d7857200140458551005908360e0817f04190ae616d8017000a032415c84b7028e10642958130857312dc000889f082e0b5426b82b88a17004420442f785ee00cc055850b00221ca4066860c8a170bdc39c82f70ea607bc01987290ad613943988005005912ce18d84b3066113de263883289cb07040bb44c783e2121618e80ad898e0e5446581a1112202b217bc03301560bdc008852309090c960c0816485ef0bcc01980ab01361d5c2b780db08d21d32155c2b707be0edc1e183a881b7001c153825904ba0a1414082f701b50a9e15382ab04360a44192828288d30c641cfc401073d04a60ab8128873f232c240846883ff07040ff439d85d2232a1cdc1ef02ed08861cf83dc83ff07bc1cd4033800a001c0ff8015002e004411087290d0205cc02683af06b61e0c11a860d037200cc1ce422183fe005c00a82210eae092c0f184850d0606bc1d7422183fe005c1f441ff8a5a07fc11b829909ee139443282210a0220b428987008443216c446822089ef07fc11b82990a5a13dc28082ad0a1614fc18e85390d9a144c39d453f800a201443385071065142e28080990a161b6428987a48a1702643df44f789ee142c0f8831d0a7e0b6c1f581e3091206bc0d0847b1146088435e83af0fed14fe3a6800504421cb423e84811122103c22b873a8a171d5c286886089ef02643df83e90a161ed20ffc78303fe14b427b87890a021b4c3b9851383de144a27bc78907d2100427b453b863214e624583ea8a6f05fc29ac1ef03a514b62968535102e1ccc16d881d03e20c741b181e3091206bc0d087cb11460ebc35145358a6a0264296879e8a170c6428545358ede14b629a852c83ff034c04d41f784520dcc11781f703fd14d604c809e8a5b00142bc802d0ed113de24783eb06321dfa1f4c3e90e21041618e81f1020a13dc1ca42398302044203ec005000e00b426f8229047201f4296818e8a6706040e94531805a05441178093026114be01684df045208e40c743998bfa02642ff423f872a10241cc408b847e022a269c0b109a5141e0bf8409087a1124283418b855a0cbc12e8229047201f40c583c3076114b6156833d04b910c62448431091d14ae0d780a6827704ec294c08d0351148e066860e8a4305fc283c161094204e2241c1f30a2d03360ac826b019a00e21fdc4830892116422043b38906056e224845902b50cde40385b10059066e2a7802d0c6d056e0ad8164829f09ac1fd40cd819a0e1a045c3370a0e053c04581430262066c10b83b303c1147e15b82d089c70abc168402d89be0544098802d025d0e9e26f815102f2138a1ccc8910892115a043c13302f2021a061c2b703120e64196409f8186027c1d3823706be044a218c4450862115a28ec1ed03e21f6a28dc1ed038221c228cc1c10419145e205886a874f08dc0618079013d0b8e17d83de843b08741d382e289d313a43b445158f0202643db441583da0c6c20a82e904ba0a6421a84fd115d144e20588b08187071c17d8235028600d4061451183821272287c0150d39117e0b3845e88670c6c247848108d210ca286c31b0a1709e445c83ea8a0b03d4054408f8812023a280c007039913be0c084ee815b038405681ac89ef107407044f383da21aa278c105117d073603e81cc8877070444b439b82fe10ea179c26905e6096a0e6c39b055e09640e6825c89db1dd404c87a689d71dc404c87a089d302643cc442383de0592170c42305c1139e00a869a89b7005426d44e58f0602643dc44e18e1a026438c44db802e19da26ac77901321eb2266c351114a0dea228c42708a1132e00a86988963005400b8684894f0b6c39d44a38ce6026433a4071883e01c207ec29901f9121600b872c811f11242514067811e019a094c143028206ec09444138e16026438a43e981321c6a1c5c38b0f1d0f8e3d580990eed0e2e04c876087070984128437985de03ba1b8c31b01b10d860bf84ee86a30bbc129433d850a0a041a8833b06550816033848500d500e6002826b007102561038205067a08b41038205012a019a071c0e300d50cf603582cf00cd084610881e0824b04943804339863607b44504331863609da197c2ad050a0d8414042f583e621aa173c26905ea096a162c0c700510b06135825a84f70c6c447423585f6096a0ffc32b0095078e0f8831d1141073613d828483330ab4168412585b61b32091c2ef095d036624582d680fb011403e40d7847e0dc2066c1e3019900d6188803481ab0edc1c140b586620d9c197409f838e051204ec33d07c5022608d81cd09a1013600e8173025d012e2eb822f06e60f8c25885bb03e2012c1cb83b7009a0c742e6404d824a048427384d50a6e14d40ff833907c2066416284a701b1012e2eb84b10b7607c4117837307c60dbc092811f024208a409183e90112035c27384db09aa14dc0ff833907c2132c2668413016a0b0429a809d00960134280838b01a902761bc8235045e0dcc04f809d03720b9c28f44bd912a109c00043ab876e0eaa25ac2b5050912c608f812101da160a1e8c04105260a0a084c159025d035e08f812107a2035c27940d5823e048408480d487f7))) (q (ReplayFast.packedGroup 6 0x66406b84df070a05e4285808b089213dc08888608333022c3fb4177815605dc42640ad85ee02ac05687f7102a218408281f1047e1af2055c087015503f60a8804c815700e40cc80ab0016004412585270bf6068433240ab833202ac0cd81cd02a2137c0a18179029e0f141cc80fd04b9073640286330a3a12120cdc859098e194a055c087033202ac00a80110bda18e4319810583820eca055c19901a602ac1c58243020a07340cd41998332035c0ab814106f605e40dd851d07fe1f620ccc2b90016092c0cc8159026204bc0d7816703c6207441981c108b5066601081990fdd0ae601083cb02b2006c09881af0a2202ac1c5881d020a0ae21e5c021015606641c5439983361c221c2c643082a19621bdc157028509460bc829904610666319819904a10ae61bd82b90c72138c377437b8c86138c37940ad86e202b416d8756815b0c6c0f884e5015a18e41b6c26b08c505de1b6831b02ed0db617b8011002a1fbc35b836d0ca505de42c81f1015a194c0ab8143037605da17bc85905ee204219ec159003604c2128c7d90f96146c4004243903a19944198011057108fe00a84e4839b0114157833d02bd06860f8831d09e1066e0f8831d015a17ea0afc2af04b9053e02281cc8277123c08d4065876e0e02003c005000e019208dc31507d503ee15a87ec81f321cc4368251070a04e2059c2db095d021e11f82ef01f612ba01cc087007203e43df80990f1100e604380b30e8a0b6c00b8039024620da059c0b30236005c16d8122823702cc04380050e5e090c21e844908b204ec39e814f0e6902ce0438039000a171c3a480170fe200b40598812810f021c0088017002a03e408d84130732056402684a28237021c0088017002a00e41258245099a1c94304836d0cf9021e07c819b010e1352073c17b0809029608c811b0149021e0cd808701f20684073837b013213a40af87b486f7039c0d0819b010e03e4274877f02bf001421c40e78342066c07c815f0132039c27480050f3e160c01640e783de001428984e901ce05e40bf87bd07961b620afc19b034203e4274815f000a15e4016876e82bf07bc002851301ce05e40bf878707961b4a073c0e7035e06ac229845510da11140af813881cf04c4099814702ce039c09c41a1833603e43b980990f49066e04382db0246066c01c88348337021c16d8123007200140d08039033620a20d0c8110fde1714016408781f20fa43a181a104861164224873b03de06b40d581bb038206bc0028733028a021c396435187da0fbc1ec413b838204ea121c475091a0d44121837a834300e43a340f981f2068400b801109621cbc02681590c21068607c884901f20684002839508122244224845710090f2e15a8230847f092c12284cc834320cc07cc1a1047e03e43a1423f83420c741c8873681f30b6c07c41a183420c7411f872d0723005c29c423f863a001421882d7049608fa0d0c1f1063a1f6439d82db07d6078c24481a1114614b21c5c8290ef60ae440840fb84860de207cc31d06c607cc24483cb0342111445180df0222058c07d80f903220f84227816c86db0564026436185b60dc2115c31b04f1038e28b87c6811710042194039806600e4412406587a20a4c0b980e3075d00e6115808b00ca00cc3a182db002e001c4228039072a0004257889f11020ba41f5825b062a097c1418287049900e600b800507161f7c405803906c20e54324816708320324295813284d30fac249848e845700cc3a18017072a227c1f583191091022e019808b000e08ac0c5883a845700cc003850c811700cc41280330e86005c16d8267076e100420484af091e120422482e907d6097412d831506320a641348275050e0a241c8816702c2058c0bc81e50756012c46387e704561ad203ec31907d50196019882501160fec0198743002e01941b6807d101e1f94002850680fb034c019838b00fa1f921c5c0050b7200b43ef436d80662112032c03301160fec3a18017000a13ac27683e30a020e2c297836d00ca1b5c04c86d080cb0014047840902ce10f4097814700c9022e019842f026a0fec045883a87f700cc1fd82db002e0dc426a442f8066001c21784d70a1b148c2c7832f0fbd135e00385a9065e202a217c3fb006610bc069809b085e143414c8236885f0e2c291836c87f700cc3a14385828e0e121d9c3af009a0e9e0d7814711250cde245836285ef07c427242b983da13920dbc247036d0aae00a840081870edc06140cd885e228a059c1c1000a0e544488529047500e606682c102b202cc01c414f800a0e9a06dc151025d00ce0a78033066d022e003818a8067022c01980ab01360aac0a7808b006602ac17b809b002e140417980cd01b60ae42a5854d0a92144c2a9414f811600cc055809b05561404002814e85570bcc2cf80da829f148c297408b81160aac3ea814f01160aac17b801700661ffc0cd87c8829f022c15587d501160aac17b8033015600140a787ff0c5e07bc1d9408b8556022c19bc82d00660bdc00b8865102e066e0f784e481170aac17b8005026a0cdc002808b026a00b40cd85d1000a07bc1fd42ab89ae0aac3fb453f85820ba42574531891a0faa26bc2ab05ee005c2348804855700cc17b84d70a620aac05580cd0cb10aae15580170156033429f84690c8914fe00b80050872198c106863a8873) (q (ReplayFast.packedGroup 6 0x1b943e987f907cf07bc29943e5802e1c9a1f1c0110c510f8621e84490a41023e04784a1066901c6081807084670afc119425b86d2096a1c5c29907150d960dd836487bb155c2ac84d087b31d0c16d884087ab0b9c17d81d68797079421442cd846220fa14fc23108be087a13ac29f076e05f407c844308f20584166827484570a74115435383760d4a1e4c0170e4901d60be8074878f1f4405587d6878b07b428b43c38016149a0a9c18502a50b6623382d8877b07bc1cd83b389fa074a00cc019001102b60ab80ac87230a1c10f42f985f21e5219fc48b11910be60e683910e290b3614382cc858b03040a382c4859b059c10f41c185de070429242ad838e0dea136c2eb043908b61e7826d0701089e113822d03e903ce19f80f2834b22e4464418d84260632068c195095603fa062c1f10355025e06880c480b71414078402b834a0b3c02d802b012d096602381a10501086e148828f043504be008862e821f096412e82f9059902ae1568399078602aa06dc00b025e04c40b381af01b50206022822906de0ad419d81950102043c19543a78fbe1e4c3f9808b0ec50d9606380bc86b7006411d41c383860c0a1a5c231043e0d1e14c88ba86730a4c114433582fa047a12bc25f0532095a199c2a3032d07de0fb8422863f0ccc421831f10710cce18d831d10790c3e14c83a485a7004c1ca421988de133a064c4b708320322031c21900c508fe169823f0d4a07c435442bd838e031212dc30f04b501c6006807083af02640eb40bf813202fa107c20f05790ade15b8258858f0cec163430d802e12e2184c0050059037e0f680df02c90a960f681d2849705fc36e424984c203ba119c347054a0cd41b240cd866608ca020c31d019a0d8a003c041003a001c004419d8066002209fc19d042e04fc0c642038e220b6c3c14119894e20b208bc3a707aa080c06740dd8232045c06e419b85d20b02089c249049612ca06dc1ef07e100d615480350016044c0b980da806b004400b8605016a005c00886030072044c00580350476182a01ac1130552004400b804d02e6181c01c800b020a066c2fe81bb061a182411a803506110c3600880170c0e0aa4005811302e6066c0dd81050bfa0ebc0d7835b00720ce42ff830d0be20a7c1a5430d82160c340e8433984960ce2089c017002a00442ed40b5802e0044306407986ae044c19580b5008a01e419d828082270d5c0894071810a01c408e435382060ba4062404b8402012a163c353058e086a1d6c013097906a60d4845101910d2e124824508050d0e07980eb04060d0a15cc07b05720202185c00d07290af61a583e684b70dd4185825b05790896112822d031d08fe347823f0d2d0ea600a80d8874f0fd421b42cd859a086a1d0c201042607821ccc3b707510b2e14e817f115d0ae616582b8871f004400a85e087170f740b283e502f20ec2110c31903de0d7416b8489088a13041108164869f07a41a781ed03de041c26983e686ff07c40a442ff87ee1ff206fc449085a037a152c2bf04e60a92170c26b04690b4e11f86b503da1a5a11fc1f303de1a42119c34505a60bfc170840c843b0d1c15f823e828b08b411981b8817f042c05f4143838e0bec12e825b028a050c1bf821d07910e16229848709210df63dd81ef0f510dce13084cc84230a7c14a404b80960842016c04b0059068602581a086e3012c1d6421b8096086a0f0c04b03c10dbe02284b48683006429e41d782160744068c0bf03ae0342197c31904ed0ca623f84fa845f051c43c410980360422114c04506f907f6130819680e701cc183404b809600e42e641f789fa133a090c2990651009e1e38026823f07f409c411188160442025c1f7023e04841178229009607d402380e883ef0dbc0fb432984be065a025c36f045e0dcc11481f50652012a17bc04501010ae60d28096854f07cc0f7878e852f0a5c1a0838e847f09cc19a83fd08420c8a11dc0410011037618d80dc842b004c08e421183aa08420fcc17f0271078e0e3814282ef0b041de8176839b07343cd879506321e4a0e6c8c5063e0c743f9418b8e660b6c40b40c98192003c0534183851209da0a5c21503e9052625f81aa826b05f40c1882280e722dc03940fb826a041407d80150116005c0a480470ce9052601c80fb0016002209ac03901f6002c045801500120104023868c81f7021c0a4814b01f613940f7885881f703ec09a823b0a22051c0d781310006062a0a5c1490296083442a414b8292053c28c820d02fa1c120a4c1491052022c09a87a5008e062a0a4c829029e20c40f186f2811b08ec046851081f7021c0a587ef01f6000c09a814f0316052207dc135010e03ea0d0c047054d00be002802e81f7052c07d814f02920ab428c817904610526106851902fa1ba207dc08b0f22011c2c98595029606840e6851109ca08ec07d81f903d20b6c0a4414b8fa2022c11f414982960524461424387e60fb41d0423f8f1a162c023832f0fae053c36f81e3830614620d0c08b0342011c022878b0116047443687910daa187421d82d1055a1e5a0e6c6e30fa205f428c41a18072002207dc401091e0b5c3e28315041a03ec142419b82660e9c09740ab855a0972045c0870156022c00a80110496092425986bd0fee01340ac865883330dc4123827a82ef0564056c26b070d022e05681770156) (ReplayFast.packedGroup 6 0x26c00f40b7825e007c01787950e2a005c0b2409b89c6006200fc02f003e1f8439187e707c61e3c18e8538803f007c017809b0e5218bc3738795001e0fb43ea409b803e00bc04d80b7063a0aa429c872107da1b2205bc78d0daa187438a82a7030202e204dc19b0f361bb41f687da803f04bc01780c5003e1f8439183e30f1e026c1b087de81371f843c7831d055e0e7412e401f8ffa0314017801f05f207c40e682a9025e008404d80df029a1c84134862681370be404f80b7074d007e09782af005e140c1578045003e002411b809a81bf02b407187d2818b066c3f387ff005e1e6c09780210fb6147428b87cd082a049c3fc40a3863a08e40c08449088e037c246889105ae028c062402f804200bc0ab82a901fd05de390800f0c4d055e13880190e4a1f743f887eb0fa20b6c110414d844214dc16d871e81ff03fc017814d0fc211a43f3414d805e1f643fe880505fe088207fc0210fba1fc43e880ff00420ef43f8402f804200bc00580ad07920b9401984ba815b1fa43938019001e18b2048c725001e18aa017c021029a0fa40568157005e02443f0872302cb0b6c29f40918fb200840ab80910ffe1f3407d82e10ed502460f7809082af1f743f887d10f8a144c37140ad8042055c01782d1015a096c0d0402f808e05943f08723007200bc0044165808e00840ab819d003e140c17981a0805f007c200848f005d055e3ee87f10fa20f9c371414d8fee053c097c0210fdd049e0a787f08237055c0ca40ff8fba1f4429b87c481c30da41ac835f012d037616d872e8043008401c87fc81a300e43ea40c7801621dc1c740bd850e0a6413f409187ce092c0e940838f9a0f143cd4021900200843fe402588420c82010c021010e1da2010c021004a1fcc14e8729002e015a012c0210fc21f54012835b0a1e020c3e4817f0a6a1ffa041c021004a01f63ea806d8ffe01660f7812880431f64010829d04e201b402c82f904560c6c23c847d090221b4093841d081e03740cf81ed086a0f3403dc35301c10166012802100b20e2426d406d855a0092010c7d900f601b43ef83e500420092036c7e5004a0d6c036801507861a3433481ed054602f203dc02500f6002c00b82e50e4d00862cc859b00420c1c08e844510da0ab43e3817f10d207e444e81d3041606f40c9814d03f6088a03dc7e500db0084183811d088a0b0c43682ad0f9605fc44e886903f2090c0e981fb041606f40c981ef029a168c111402590021f6401282a900b30a7402bc1970482126a012c02500da015c3f980590c59015e02b862f025e1e541308333032e047437382990822011403d87c909061ffa03dc7e1054a05e403f814101060dda02bc05700f601f4314808b0c2501f6008807c80f71d643c780fb0f15015e01a8057012101b601287f700f601b431485f30c3a07b415183ed017b0c94122844a80db0984008811d01de1044174806d00f901ee0228009001601ec048c6290c3a07b420482a508b205e40bf81ad08de189203dc0450012002c03d807d860e111403e878f0f860bd43f3407d860e11143e5817f09e605dc3cd407b808a0024005824905d20984022800900160474208806d838e0b140f14025804a1fcc316801104c20ccc372806d00b31d8c02c837280db009431682610fe601ec316826100d901ee08582e903d607443e381bb038a05fc180829901a101b61298473113e0b5402cc2db0e4d0096012806d00b21f843e4876503fe1ffa02cc07b071e0164130807d06f21d8203ec3790eba14dc3b5406d80da1ff403dc50307a20a6418a823d0ed101b601a806d0fc218bc34e8509089205943ff406d806a015c02cc0870c25015e1308379060e1d843b5844502c9012600881fc804b0094172800b0092140c14c81fd0c6a17cc1f386288093007c1724025834601f402c829900fa1ff43198437008e09841c1846d08e211cc23b8873082e0b0c448889f087e0094391802f82360f42012c0490016042c036802f02f20e8c02b8025018e02fc05e82e9037621a41c2871e805f002c085807b005e020c0f2802506ca06b202cc4370216011c17b80ff00b202440c680e8834701f421b800b0216079c14c81a303d70ba415e41e7886e002c085804705ee03fc0bc8059094a074a0e4c2cf058e03fa0cfc29d0b221f0c0bf82cb10d207e417a889d11060e940f381eb0392064c230820e80e70034039419b8c6a003c3974199889205960f78165072a05e4448821882ef0a9c0e9404183e601020abc19f01fd02ce1db8297043d01f600f8436803305dc00c87e105820ba425d80b30e4500660bb815700fa1ed40cd82950066006418281990582083417d8762860b144c3fc429580fa1f4a0cdc07d07821f1a03ec177060a066c0ab830506820a5400b848b00f90a5616082d105d20a6414a8684868300cc1a082f8860b05dc01983050a1e1a741f882d0860b055c1a083ee83370a241fa819b06090fd639782db05820b441748299095101f633b807d0d410fce18c818287e31004144829909290fbe0bb82f887830b041bd83c101590db616d826b83e201020abc17702ae034c17083a683331fd428f86e482af0db40bb87fc80770b0413582d100760dea089c113033102de04584150ebd01de0dd81d08077055c13e80b700ee00ea00cc4e7002200fc00c862c87db07b429943e98fbe)))) (q (q (ReplayFast.packedGroup 6 0x10641f5824d014a0a2414580e30b960872034c0cd0cfe01a434240cd84c20aac02480ef090211ac26280890e9e15d42b98289017f0a6c13b80cd0499022608e8411081211640f784cf06a205240e984f5037e06f40bd813702d606d4014845d0111019606180650bda00d4023860f01f60aac24783eb062a0a14141829905220d0c0818075017d038e204845903de133c18b81d306a206fc07340bf8c36045c2fd406581f6011c01a826101c60b6c24f82e9017a1b1c34585130ce2042c0eb80bf03a20f3c03240bd85b60aac09d80bc81c71a0c01a804704c203ec155804908d60a641408287051e093401a82030eae046c2898124818720b406186a701c602ba03fc64500fe18fa071c73b006a011c16d82d3113e0fac18a8643017b10042358261009202f41264065862201941c3813f05710166147811a806306bc018805901a300d406880e3029207b41be40e3806a210c32587a903e601240e9829902f205fc16640df863e1ebc18c87b481a300d40688401072a123c20c874305b602a43d680f706c61ad2068c035029207b40f787be80b300c402c8841035e00d403dc14903de219202cc031006a037c02c874305b601ec04dc6ad067e1ad203dc07b0006010c04d4059835e00d4068805b00b2052202dc05b0292000c02181ef011e1c22068c1af01a1037e0188035008e037c07186b300f70b6c0d782ab072a123c20c83eb01520c5407a807b01e1038e018874301bf011c0d7803501a20b6c02d80df00b206bc0d588a108b20c5421580a901ea03c40758201021a07d206fc6c70a2619c202dc2db05560e540a4848f0832079402d83ea81a300d40a481ef0ead031633385130d0900c60d780350062030c417882106fe1e8a061c0c30e6e209c31e86a50f420b6c1b1889f0615030e3d288330d4e0db439d40c18f4a0cdc41940b985b601fe18c83a8806302e40958003104a20b408c81af03821dcc01a8031037207740ea80c105d201fc24f40318412081c100839301e20a1c18a807f006102e617280ae816f0e5418381ef1122111422040b3863207bc0b18101036e112202ec09909ba0c6c123805c815f20cc416882b0d4e02b61448319002a223a051c32907c1027e00c8648813b004404dc08f0ded01be098806f0265026621880ae812300442834083802a141a03ec21706e1003635c86550efa215c006820c80f703ac100814a80df059c117401f8132007a036c3750391003e007801280571bac01587fc80d30c64183840108f6123c13b824711910156150817d0a6608342048075095a0d3c1d2402b80aa1fbc015880505fe23241ae848f0532100416882a880571fdc02a87ef015600aa02ac0130f96004c034802100aa1a7c00a8409087a01b414c839904620eec0bc887b01a901b608e83b7032e097c07c806502f20eec1d540698f9600843ec82750fed01561db829300aa0f42030c16709dd017e1ab811480271f943758061006a01f402f8061002e00d4009837b04fa06ec0bc82ad00d21cbc10880cb05de1d7a034c7f901961f4a02fc061006a017c0368061006a017c00a800b00720b9411d823f025101863ec83bd1009017e068835b099501660f786c680ab087c1c681750139004e00980550fba1fc402c87d080ab004c3ee87f10fa202441de405384ce02ca009c0530fc21f9c00987df0632006405b401380a602ac00940538782014c02f87fd00c20c6402a844908b207dc0bb839e80c302b403d405f80a600bc15483bd078d014e02987ff0fb601a43fc809b0f3600fc051819b08120e7c0ad831503ca00e400480f100c2017c10f40698156028a029c3c1071e01a43fe846900a5015618c847f091a0b6413c4053871e01a43fe82710dda1a8431a84090fb6026c0ad839f05f20794029815d05120152029c3150002106c08e841f010a01cc03782730206014c07a80ec80d30e3c03480ab0ff201ee20484590fa607bc1d984ce80d30e3c0178803081206643eb4063883a2244031405b862a016a031c89f03e20c741a6807b035900ae0178800803f042c0744013805e1f8a007c09f001e030c01787fa801f007c04f87290ffe00ac3f087d503120cb403181ef03761fcc0d6808308b2003c009840708fe18bc34e816711120d1c03440b787c60e7a051c02f1005027e01c801e80c70624196836f056a0bdc072826f00c5026e3ed87e7082a1fe203fc2610c8500ae01087ea803f1ff400f80c3005e1cac401814f00321fd43188319001e0e7a00fc07f0fd601fc01587f10fa2007c3f487dd065a0c640dd81ef099e116422a847f088a13041c582788117218c330829d0705020e1de87e080ff0084196818904fa0aa41d583b704620efc09083808057149c015801f0a4e00ac010401f803e1fb2015c045056a0624114807f0056050201dc32b008a0dac15984fe805f0e5c00fc02f01061c8c3f3801f0f861f3c3c787e1063a022c17a401f81061f9c017878f0fc20c74391812f003e1f3c01d86e10472022e2988448810704bc00f8019016e026c041809f01161ca437387d50f92005c289408b80660d6c26d808b0e421b24289871e813f04bc05b808303e2026c00f8019013e04a43ea409f83e200cc1ad808b02521c82045c2db04d61a640518668810700bc397808b0fb6005c041408b816e1ffc097802f0116027c3b5409b825e) (q (ReplayFast.packedGroup 6 0x12ca01bc0010036013c0ac8109067a0c4c0dc81dd006d013e01380010036010c02b8008808b07b40a4403180721452013c027000200c4000801b016e10241f080250d89009e0008027006312c40ac80da804f000400d80830002006c01280b710cd009600d8159067a0c4c0dc81df01a9008e15a822906de01b408d400d8812112420084c503de0c641c5825480030004012800d0ca218f42f286070c8e192c05c809f015619340bf86070c9600d40a780230be9003600080250ca6003432086450c0a178c1b682db0c3e01fc07d80450c29003601280010ca6003401a86650a26053c2fd400d8002009c2f485db0bde179c16d80b3001a08840b38287043e17aa013c65f0c1e196405c8664801b0b6c0d2832e8003009401a80310002003435a867b0d561abc16d809b01561ac40bf814f0cd6008e0328532801b00d435b800d00461a0406280fb055e08dc33940238d8e02ac01180fb05b6144c0f784090802074c2578459091e05fc17484cf06c61a4c33780770d11008e28980ab0cda1afc15781ff046e1a1a006c035001a1a0434284690cfd003601a86c70d7a07bc1cd814909ea074c0df81bd036606440b6844d0a760f72000c031004a00d402c8001106a1004240800d0e821d141f9873e801b1004235884105b612bc174883b0512126c12b824c800300d400680010802120420484490046016c3aa874f02fe083427980550306074c389871d07961b3a011c7570802120420484c303de144c04484f503a6097c0b38179056e0d2c36540018002109c200846b0812112421e8033004e01a402782db095e0ba4011817f10be0a24232849a809f1004240840908922174431818302fe024410684f300aa0c540e980030f0a1eec38181e50395009e0008427080211ac2048449087a009c43282db095e0ba41ef804f0047074c09c813d02c2069c05380a900460144126404f82f205f437f83f10461009e200846b090207bc289804f004e13d40e9825f02ce05e415b834b0df900363a3800d10b200d4200848103de013c27a81d302ce05e41a5884a801b00d43a3840109021024224806f109e003442b818302fe02442798055062a074c00287b30df607941e9406f806a07bc02781d302fe214202cc03500b220d40558401091e1d0c0378843108e0fac0a7817f01220c5437c8003039e01ca037c0ab108a05fc0e9884100cb10042478409095a0b6c1f584af05d20f5c187825c80b300d402c8065015601a4432840108d6123c2048449015603ec16d83eb095e0ba40af878900de074c458817f0e0d01be0f681e905d2057c1a28271046e08d414c825f049a0a341918499092e02c4212810705e201d417e81a10db501a6200846b03de009c02784e503a6097c0bf82350f010116173804480cb02ac3ab805b8812130c0f7808909ca074c12f817f046a1c3a02cc853006a1d1c42c804f8802123c1f582db05aa0d140008427014a11ac20484c308b207bc2678027062e06ac27a8351037e06f41318265036605a420240318d4e02bc0128035006220844138737103e0b6c055814f0de20b4c09a8337113e01cc3d083eb0532011c1fc4031905200cc018882d01f61dca018c829046e0bec1738299012e01c4018404584b20684148810e80631bcc0a78828805306bc0964025806200e4014804f0cbe00d401c8261008a0094420404f815e00a6018803900ae2104014804f0c1900a6018803900ae2104014804f0d0100a601c8005006a102404684dd0052138202bc03910590116340856d0ad21d2c155828900ae03bc240846b017d00c601880451081012602380590501011601880c3006a011402780250cc2195c0f7853700ae074c128865c804b009436186bb03de14dc02b81d304a21afa012c261042a0aac02480ef10e6120423582990692009c2e785d310ba0a24045829b04ee093411882dd05be05e41fe82a50049009e0f780270291013e01a804f0cc207bc28985f909ca074c30c817902fe020432e404f8d8200a613082ab00f611ac43280278812116410a841103de133c0e984f5026e00a401380a1009e0932022c0350d0218343a982610556131404440318062030c01a874305b6011404d82ab091e016c1f586510632192202dc2db04c20aac024848f08d60fac12682731075011601a864f00b6000c022809c80b702f4359403180b6030c018803501a2019416d81b3036201a42008395091e10641f580a500de02b419f83630f6902b631181130cb501be25782ed05d610242248401098a11ac1308049049a09cc15f87b501c607b428b85cb116208ca034c065006a03ec034806f0bde177c03185dc80df18841b6866480d30b6c130849f05d601a411f8695054a100428b8395009211ac247817d083209341f58363014a156c119406985b6098424f82eb055602f42048049091e11ac001804507d60934037808309ba157c2ae823280cb00d403280690159019601a80fb0c1e019433a86850ce6018e031839480cb098415584c501121d5a02dc0c300ca00d402d80ad05b603342f3833f0bdd033616d82ab0812048c257846b08b20ba4066865b0512015c127824c819b144c19f84cf0bee01dc30b40ad8c16184405685da80b700d403482db00b61b1c01a833f0d79016e13082db093e0bb417580d30556016c1ca8049091e11ac26281b30362) (ReplayFast.packedGroup 5 0x140314049800a0122022c00501e5010e00280c68083001443b403b800a149a01cc00507b5009e00280f0803f010c00f401784c202141864009800a010c004400580721ff401380010e62005c02280270002203400280b71031009e184800e802b04541b380ce8023004440b801510362024028802680232074407880903de005440d88150156204401d86390022098420084f508d6059c0c58391049900ee3e588090036013a013c027103900563e58817002a004c40e803b102a1ccc01c80b909b21a8a01dc015002600ec3b780390a4e006c31c8055029e204201dc733002a004c40e8809031600e426c85270d46006c01d80410f3d00ee31c8733002e0f5440882610076065a02ac18b06e5005600a881680a3005c3994015903a005440a82a103160d7200ac81d00a218e440480070d460054030810880a3202400883e7101d013e0ac84f8809303c402f80e88027012400986f70606137c37981bb02f2032c38440498dde0004375403f807e0ed2023c0010ece03ec3fd40458072201a01ec00f0f8100de00080ab0056006431a87ff07be0ba40088401091e037416a40338562011c1938284806300043f2402784aa1004204829909021124028829e804b000417c401d812604b2000c01d0002001c0134001904a00740038000803b00c441580310e76009400e8031075e01340b98033020a076c0dc8207040200dc0ac882d012a044c01f87a4806f00f40358287105a1dcc027801f0f4900ce4128031804a007401883af009a05cc0d78145028e076c0dc8207006600dc0ac8035040a011401f87b4806f1cfc37a8017066900ce1d7804d03b606e41008207035e05cc00e803d009200d441d8105008a1ed400f877e8063009401b804d02b20ebc02681db037200740188095007e00d404781250e02026436c4031875e01340ed81b9006208040828207003a00f402a801f00661ec402e8852806700cc43b40558f0600e443b4031875e01340ed81b9035e00740188095007e015401a808f0db1015601a804480630ebc02681db037208040828207028e06bc0b9801d007a01ac14380a300aa00d4200811f090205e413b834b062a00c407887bc80ab1374022847f066202d201bc025009a056401b4049807a019a01bc01d006a193c04e83af009a076c0dc8207028e05cc00e803d00d60a1c08e8409093621b41f08299027205e41188844804b00040138824800300040138037004a006c2834025804e0004012884480770a64024402380460dbc1148081067601e401d4051850e0cba01bc015002e19ea013c027006e005400b8678806f00dc013873b105a0b6c060404f85b6))) (q (q (ReplayFast.packedGroup 4 0x138c015812f045200cc10d83b70459001e006803101f600ac0a780510042001c0118768801b00343fb4019801a006402887990fee002401080310056015c15a822906760cac1aa83b102f20a94005803a803300c40158019004a03ec15782370eb1006600480310056006401d80ab055e002c168801b078a011a00dc009006207b401585170052200a00cc009006207b4015800d074e0064021851705c61fd2006c02b001a0aa401c84da801b002400d8031001a2012014c043009d006e00480310042014400d81ef005e00da00dc0090042014401582710032010c00d817f1001006e0e980098036002401680010013006c416803d005600ec00480410fa6009402a8699051209ea00ec14f0156063c11283b902de007200dc7d9003600060008010803720b4253806300a21cec412801b0c860c0c26f8217037605440a181550ee60dc401481a880c720b425381510036190c13081e3105a13343b9405180a21fba030c0610605014603188351052014442c406380022042030c1bb02f2017202fc00f02a2076406a405d893a10240d7844910fa04b202dc171025900de00080371005015600084ca800f001c02a4059830a061c0f0405780560dbc010405580560ce4010405182a2036c1de400584ba0b2415d800501c100fe002803e809f) (ReplayFast.packedGroup 3 0x85c00e4019800e0c0c00040158002001c18180150386137c02c80d701fa06ec0d7802d000605e40a983a1040e006400f80350036009c18a802107b21de406480d90e81006e011801b07b21de400480c902221d12011c02107b21d6c0648716804300240a8805c803f002426f817902a206ec01a801f0042008c02e87ac8047006c1ec83ad0e85008626f81790d2a1acc00dc4c90011006601a864f00120ef433240158386054426f812d030e0dc2008c87f0011002e016800b0012054403084de801f089c0a884df0606084c025805b03e900360228015009100060008007800e003c00840078ffa00340158019000e)) (q (ReplayFast.packedGroup 2 0x7f416a80d9049a0ef4008826c800b002401a840908b2210432f87510f06133c0a8804d002e1b1a001c00100320054003800300162102001c01d007e035c00d802d09be003c00f8003042e089400680450176001200fc4df00be01f4029401d803a002c3a1401d8016006c06b803501be14e200dc15109be) (ReplayFast.packedGroup 1 0xe000400a80190006014400981bb038e002406b80350812100422c848f08d60014043861b040615dc2bd877904c2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14014 : (runProg 6 (evenMask 217) (s14014,get4 s14014 0) p14014).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 60] [63] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 60] [15] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 60] [63] 0 0 (by decide))
  have Z6281 := (m.poolC false [10, 57] [15] 0 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6283 := (m.poolC false [10, 57] [63] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h34 h50 h67 h74 h85 h98 h116 h118 h121 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u52 := (R u50 (R u49 (R u34 Z2525 34) 49) 50)
  have u54 := (R u50 (R u49 (R u34 Z2528 34) 49) 50)
  have u58 := (R u50 (R u49 (R u34 Z2530 34) 49) 50)
  have u18 := (R u50 (R u49 (R u34 Z2532 34) 49) 50)
  have u122 := (R u123 (R u121 (R u113 Z2921 113) 121) 123)
  have u125 := (R u123 (R u121 (R u113 Z2930 113) 121) 123)
  have u105 := (R u123 (R u121 (R u113 Z2933 113) 121) 123)
  have u89 := (R u123 (R u121 (R u113 Z2934 113) 121) 123)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s14014 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R Z7561 u18 18) u58 58) u122 122),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,(R u96 Z1546 96),Z3319,(R (R Z6750 u18 18) u74 74)⟩,⟨(R Z352 u67 67),(R (R Z1920 u97 97) u117 117),Z3670,(R (R Z6910 u74 74) u105 105)⟩,⟨(R Z723 u74 74),(R u48 Z2248 48),Z5459,(R (R (R Z7155 u58 58) u105 105) u122 122)⟩,⟨Z1164,(R u116 (R (R Z2675 u114 114) u115 115) 116),(R Z6308 u89 89),(R Z7379 u105 105)⟩⟩,⟨⟨⟨Z141,(R (R (R Z7636 u85 85) u89 89) u105 105),Z141,Z141⟩,(R u32 Z1636 32),Z3385,(R (R Z6790 u58 58) u122 122)⟩,⟨Z475,Z1993,Z3761,(R (R Z6958 u18 18) u125 125)⟩,⟨(R u112 (R u96 Z819 96) 112),Z2318,Z5649,(R (R (R Z7203 u18 18) u74 74) u85 85)⟩,⟨(R u96 Z1238 96),(R (R Z2809 u51 51) u53 53),(R (R (R Z6392 u18 18) u58 58) u122 122),(R (R Z7423 u85 85) u89 89)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R (R Z7715 u58 58) u89 89) u105 105) u122 122),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u50 (R u34 Z1724 34) 50),Z3510,(R (R Z6822 u85 85) u105 105)⟩,⟨(R Z562 u67 67),(R u48 Z2047 48),Z3869,(R (R (R Z7019 u58 58) u105 105) u122 122)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R u112 Z2388 112),Z5865,(R (R (R Z7241 u74 74) u89 89) u105 105)⟩,⟨Z1374,(R u123 Z3035 123),Z6572,(R (R Z7489 u18 18) u85 85)⟩⟩,⟨⟨⟨Z291,(R (R (R Z7816 u58 58) u122 122) u125 125),Z291,Z291⟩,(R u34 Z1822 34),Z3614,(R (R Z6868 u105 105) u125 125)⟩,⟨(R (R Z644 u5 5) u9 9),(R Z2159 u58 58),Z5104,(R (R Z7084 u18 18) u89 89)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R u112 Z2437 112),Z6120,(R (R Z7309 u18 18) u89 89)⟩,⟨(R u96 Z1456 96),(R (R Z3184 u54 54) u58 58),(R Z6717 u18 18),(R (R (R Z7515 u18 18) u89 89) u105 105)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R Z7575 u58 58) u85 85) u122 122),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,(R u96 Z1558 96),Z3325,(R Z6755 u74 74)⟩,⟨Z359,(R u34 Z1931 34),Z3701,Z6928⟩,⟨Z749,(R u112 Z2273 112),Z5534,(R (R (R Z7171 u58 58) u122 122) u125 125)⟩,⟨Z1193,(R u116 (R Z2680 u114 114) 116),(R Z6352 u18 18),(R (R (R Z7396 u58 58) u122 122) u125 125)⟩⟩,⟨⟨⟨(R Z165 u3 3),(R (R (R Z7657 u58 58) u85 85) u122 122),(R Z165 u3 3),(R Z165 u3 3)⟩,(R u96 Z1646 96),Z3417,(R (R Z6795 u18 18) u89 89)⟩,⟨(R Z484 u9 9),Z2009,Z3821,(R (R Z6981 u85 85) u125 125)⟩,⟨Z921,(R (R Z2342 u105 105) u125 125),Z5706,(R (R (R Z7208 u18 18) u74 74) u105 105)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z2834 u115 115) u117 117),(R Z6406 u89 89),(R (R Z7437 u89 89) u105 105)⟩⟩,⟨⟨⟨Z247,(R (R (R (R Z7731 u58 58) u89 89) u122 122) u125 125),Z247,Z247⟩,(R u50 (R u34 Z1731 34) 50),Z3524,(R Z6831 u89 89)⟩,⟨Z567,(R u112 Z2061 112),Z3875,(R (R Z7039 u18 18) u74 74)⟩,⟨Z995,(R u48 Z2406 48),Z5958,(R (R Z7264 u74 74) u125 125)⟩,⟨(R u32 Z1418 32),(R u123 (R Z3050 u115 115) 123),Z6616,(R (R Z7494 u18 18) u105 105)⟩⟩,⟨⟨Z296,(R u116 Z1852 116),Z3632,(R Z6887 u18 18)⟩,⟨Z665,Z2189,Z5146,(R Z7091 u18 18)⟩,⟨Z1098,(R u112 Z2473 112),(R (R Z6205 u74 74) u105 105),(R (R (R Z7317 u18 18) u58 58) u122 122)⟩,⟨Z1477,(R Z3261 u125 125),(R Z6724 u105 105),(R Z7531 u18 18)⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R (R Z7602 u58 58) u122 122),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,(R u96 Z1599 96),Z3331,(R (R Z6763 u74 74) u125 125)⟩,⟨Z382,(R u118 Z1958 118),Z3710,(R Z6935 u89 89)⟩,⟨Z773,(R u112 Z2286 112),Z5539,(R (R (R Z7185 u58 58) u74 74) u122 122)⟩,⟨(R u32 Z1203 32),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R (R Z6359 u18 18) u89 89),(R Z7402 u18 18)⟩⟩,⟨⟨⟨Z185,(R (R (R Z7682 u58 58) u85 85) u122 122),Z185,Z185⟩,(R u96 Z1651 96),Z3446,(R Z6802 u18 18)⟩,⟨Z541,Z2017,Z3829,(R Z6988 u89 89)⟩,⟨(R (R Z933 u81 81) u114 114),(R (R Z2347 u105 105) u125 125),Z5728,(R (R Z7220 u74 74) u105 105)⟩,⟨Z1310,(R (R Z2839 u115 115) u117 117),(R (R Z6466 u85 85) u105 105),(R (R Z7458 u58 58) u122 122)⟩⟩,⟨⟨⟨Z267,(R Z7778 u105 105),Z267,Z267⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),Z3553,(R (R Z6838 u89 89) u125 125)⟩,⟨(R Z617 u74 74),(R u112 Z2074 112),Z3881,(R Z7057 u89 89)⟩,⟨(R u116 Z1019 116),(R u112 Z2428 112),(R (R Z6018 u58 58) u122 122),(R (R (R (R Z7275 u58 58) u74 74) u105 105) u122 122)⟩,⟨(R u32 Z1431 32),Z3108,(R (R Z6650 u105 105) u125 125),(R (R Z7503 u18 18) u85 85)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z1871,Z3645,(R (R Z6898 u58 58) u122 122)⟩,⟨Z669,(R Z2214 u59 59),Z5189,(R (R Z7107 u85 85) u89 89)⟩,⟨(R u118 Z1139 118),(R u112 Z2479 112),(R (R (R Z6224 u58 58) u74 74) u122 122),(R (R Z7332 u85 85) u89 89)⟩,⟨Z1485,(R u48 (R u32 Z3283 32) 48),(R Z6731 u74 74),(R (R Z7538 u18 18) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z7617 u105 105) u125 125),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u96 Z1604 96),Z3352,(R Z6772 u105 105)⟩,⟨(R u65 Z443 65),Z1977,Z3741,(R (R Z6947 u18 18) u85 85)⟩,⟨(R u48 (R u32 Z793 32) 48),Z2312,Z5565,(R (R Z7195 u74 74) u105 105)⟩,⟨(R u32 Z1221 32),Z2795,(R Z6369 u18 18),(R (R (R Z7408 u18 18) u58 58) u122 122)⟩⟩,⟨⟨⟨(R Z191 u67 67),(R (R Z7705 u89 89) u105 105),(R Z191 u67 67),(R Z191 u67 67)⟩,(R u96 Z1655 96),Z3467,(R (R Z6815 u58 58) u122 122)⟩,⟨Z550,Z2024,Z3859,(R Z7008 u125 125)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u48 Z2364 48),Z5746,(R (R (R Z7231 u74 74) u85 85) u105 105)⟩,⟨(R (R (R Z1356 u74 74) u89 89) u122 122),(R u118 (R u116 Z2879 116) 118),(R Z6502 u89 89),(R (R (R Z7471 u58 58) u105 105) u122 122)⟩⟩,⟨⟨⟨Z284,(R (R (R Z7795 u58 58) u122 122) u125 125),Z284,Z284⟩,(R (R (R Z1814 u67 67) u97 97) u115 115),Z3560,(R (R Z6860 u58 58) u122 122)⟩,⟨Z628,(R (R (R Z2109 u9 9) u33 33) u57 57),Z5001,(R (R Z7079 u58 58) u122 122)⟩,⟨(R u116 Z1031 116),(R u112 Z2432 112),(R Z6075 u105 105),(R Z7293 u18 18)⟩,⟨(R u96 Z1446 96),(R (R Z3127 u53 53) u57 57),(R (R (R Z6708 u58 58) u122 122) u125 125),(R (R (R (R Z7509 u18 18) u58 58) u85 85) u122 122)⟩⟩,⟨⟨Z346,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3663,(R (R Z6905 u74 74) u85 85)⟩,⟨Z677,Z2233,Z5306,(R (R Z7127 u89 89) u125 125)⟩,⟨Z1148,(R u112 Z2483 112),(R (R Z6282 u58 58) u122 122),(R (R (R Z7350 u58 58) u89 89) u122 122)⟩,⟨(R u32 Z1520 32),(R u112 (R u96 Z3309 96) 112),(R Z6741 u105 105),(R (R Z7545 u18 18) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7563 u18 18) u125 125),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u96 Z1548 96),Z3320,(R Z6751 u74 74)⟩,⟨Z353,(R (R Z1922 u97 97) u117 117),Z3684,(R (R (R Z6914 u58 58) u74 74) u122 122)⟩,⟨Z724,(R u48 Z2254 48),Z5505,(R (R Z7157 u105 105) u125 125)⟩,⟨Z1167,(R u116 (R (R Z2676 u114 114) u115 115) 116),(R (R Z6338 u58 58) u122 122),(R (R (R Z7380 u58 58) u105 105) u122 122)⟩⟩,⟨⟨⟨Z161,(R (R Z7639 u85 85) u89 89),Z161,Z161⟩,(R u32 Z1642 32),Z3393,(R Z6792 u125 125)⟩,⟨Z478,Z1996,Z3763,(R (R Z6968 u58 58) u122 122)⟩,⟨(R u112 (R u96 Z822 96) 112),Z2319,Z5671,(R (R (R Z7204 u18 18) u74 74) u89 89)⟩,⟨(R u96 Z1241 96),(R (R Z2810 u51 51) u53 53),(R (R Z6397 u18 18) u125 125),(R (R Z7427 u85 85) u105 105)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R (R Z7717 u89 89) u105 105) u125 125),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u50 (R u34 Z1726 34) 50),Z3519,(R (R (R Z6826 u58 58) u85 85) u122 122)⟩,⟨(R Z563 u67 67),(R u48 Z2048 48),Z3871,(R (R Z7021 u105 105) u125 125)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R u112 Z2389 112),Z5870,(R (R (R (R Z7245 u58 58) u74 74) u89 89) u122 122)⟩,⟨(R u123 Z1395 123),(R u123 (R u121 Z3037 121) 123),Z6588,(R (R Z7490 u18 18) u89 89)⟩⟩,⟨⟨⟨Z292,(R (R Z7829 u105 105) u125 125),Z292,Z292⟩,(R u34 Z1831 34),Z3615,(R Z6880 u125 125)⟩,⟨Z651,(R (R (R Z2183 u98 98) u105 105) u122 122),Z5114,(R Z7086 u18 18)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R u48 Z2457 48),(R Z6124 u85 85),(R Z7312 u18 18)⟩,⟨(R u96 Z1458 96),(R (R Z3207 u122 122) u125 125),(R Z6719 u85 85),(R (R Z7518 u18 18) u89 89)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z7580 u89 89),Z35,Z35⟩,(R u32 Z1573 32),Z3326,(R Z6756 u74 74)⟩,⟨Z377,(R u34 Z1937 34),Z3703,(R (R Z6929 u58 58) u122 122)⟩,⟨Z761,(R u112 Z2274 112),Z5535,(R (R Z7174 u18 18) u74 74)⟩,⟨(R Z1195 u85 85),(R u118 Z2776 118),(R (R Z6354 u18 18) u85 85),(R Z7398 u18 18)⟩⟩,⟨⟨⟨Z179,(R (R (R Z7664 u58 58) u85 85) u122 122),Z179,Z179⟩,(R u96 Z1647 96),Z3418,(R Z6797 u18 18)⟩,⟨Z512,Z2014,Z3823,(R Z6983 u89 89)⟩,⟨Z926,(R (R Z2344 u105 105) u125 125),Z5707,(R (R Z7211 u18 18) u74 74)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z2835 u115 115) u117 117),Z6436,(R Z7440 u89 89)⟩⟩,⟨⟨⟨Z261,(R Z7769 u105 105),Z261,Z261⟩,(R u50 (R u34 Z1732 34) 50),Z3525,(R (R Z6832 u89 89) u105 105)⟩,⟨Z588,(R u112 Z2065 112),Z3877,(R Z7045 u74 74)⟩,⟨Z997,(R u48 Z2407 48),Z5978,(R (R Z7265 u74 74) u105 105)⟩,⟨(R u32 Z1420 32),(R (R Z3075 u58 58) u59 59),(R Z6627 u125 125),(R (R (R Z7498 u18 18) u58 58) u122 122)⟩⟩,⟨⟨Z298,(R u116 Z1854 116),Z3641,(R Z6890 u89 89)⟩,⟨Z666,Z2191,Z5147,(R (R (R Z7092 u18 18) u58 58) u122 122)⟩,⟨Z1103,(R u112 Z2474 112),(R (R Z6206 u74 74) u105 105),(R (R Z7319 u18 18) u125 125)⟩,⟨Z1480,Z3264,Z6727,(R (R Z7532 u18 18) u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z7604 u125 125),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u96 Z1600 96),Z3335,(R Z6765 u18 18)⟩,⟨Z403,(R u118 Z1960 118),Z3719,Z6942⟩,⟨Z774,(R u112 Z2287 112),Z5540,(R (R Z7187 u74 74) u125 125)⟩,⟨(R u32 Z1212 32),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R Z6365 u18 18),(R Z7403 u18 18)⟩⟩,⟨⟨⟨Z186,(R (R (R (R Z7686 u58 58) u85 85) u122 122) u125 125),Z186,Z186⟩,(R u96 Z1652 96),Z3447,(R (R (R Z6803 u18 18) u58 58) u122 122)⟩,⟨Z542,Z2018,Z3830,(R (R (R Z6989 u58 58) u89 89) u122 122)⟩,⟨(R (R Z934 u81 81) u114 114),(R u48 Z2349 48),Z5731,(R (R (R Z7224 u58 58) u74 74) u122 122)⟩,⟨Z1313,(R Z2865 u52 52),(R Z6480 u85 85),(R Z7460 u125 125)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R (R Z7779 u58 58) u105 105) u122 122),(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),Z3555,(R (R Z6853 u58 58) u122 122)⟩,⟨Z618,Z2084,Z3886,(R (R Z7065 u58 58) u122 122)⟩,⟨(R u116 Z1022 116),(R u112 Z2429 112),(R Z6026 u125 125),(R (R (R Z7277 u74 74) u105 105) u125 125)⟩,⟨(R u32 Z1432 32),Z3109,(R (R Z6651 u105 105) u125 125),(R (R Z7504 u18 18) u85 85)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z1873,Z3647,(R Z6901 u74 74)⟩,⟨Z670,(R u123 Z2223 123),Z5266,(R (R (R Z7115 u58 58) u85 85) u122 122)⟩,⟨(R u118 Z1140 118),(R u112 Z2480 112),(R (R Z6229 u74 74) u125 125),(R (R (R Z7340 u58 58) u85 85) u122 122)⟩,⟨Z1486,(R u48 (R u32 Z3284 32) 48),(R Z6734 u18 18),(R (R Z7539 u18 18) u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z7627 u58 58) u122 122),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u96 Z1606 96),Z3372,(R (R Z6776 u58 58) u122 122)⟩,⟨(R (R (R Z455 u74 74) u89 89) u105 105),Z1978,Z3756,(R Z6951 u18 18)⟩,⟨(R u48 (R u32 Z796 32) 48),Z2313,Z5580,(R (R (R Z7199 u58 58) u74 74) u122 122)⟩,⟨(R u96 Z1229 96),Z2796,(R Z6371 u18 18),(R (R Z7410 u18 18) u125 125)⟩⟩,⟨⟨⟨(R Z192 u67 67),(R (R (R Z7709 u58 58) u89 89) u122 122),(R Z192 u67 67),(R Z192 u67 67)⟩,(R u96 Z1656 96),Z3500,(R Z6817 u125 125)⟩,⟨Z557,Z2027,Z3861,(R Z7009 u105 105)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R u112 Z2376 112),Z5785,(R (R (R (R Z7235 u58 58) u74 74) u85 85) u122 122)⟩,⟨Z1360,(R u123 (R u121 Z3026 121) 123),(R (R (R Z6522 u58 58) u89 89) u122 122),(R (R Z7473 u105 105) u125 125)⟩⟩,⟨⟨⟨Z286,(R (R (R Z7800 u58 58) u105 105) u122 122),Z286,Z286⟩,(R (R (R Z1815 u67 67) u97 97) u115 115),Z3561,(R Z6862 u125 125)⟩,⟨Z634,(R u34 Z2145 34),Z5007,(R Z7081 u125 125)⟩,⟨Z1036,(R u112 Z2434 112),(R Z6099 u125 125),(R Z7296 u89 89)⟩,⟨(R u96 Z1450 96),(R (R Z3130 u53 53) u57 57),(R Z6714 u74 74),(R (R (R Z7511 u18 18) u85 85) u125 125)⟩⟩,⟨⟨(R Z347 u67 67),Z1899,Z3665,(R (R Z6906 u74 74) u89 89)⟩,⟨Z678,(R u123 Z2235 123),Z5309,(R Z7144 u125 125)⟩,⟨Z1149,(R u112 Z2484 112),(R (R Z6283 u58 58) u122 122),(R (R Z7367 u58 58) u122 122)⟩,⟨(R u32 Z1521 32),(R u112 (R u96 Z3310 96) 112),(R (R Z6745 u58 58) u122 122),(R (R Z7548 u18 18) u105 105)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z7565 u18 18) u58 58) u122 122) u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u96 Z1556 96),Z3321,(R (R Z6752 u74 74) u85 85)⟩,⟨Z354,(R (R Z1923 u97 97) u117 117),Z3697,(R (R Z6916 u74 74) u125 125)⟩,⟨Z735,(R u48 Z2259 48),Z5510,(R (R Z7167 u58 58) u122 122)⟩,⟨Z1180,(R u116 (R (R Z2677 u114 114) u115 115) 116),(R (R Z6340 u58 58) u122 122),(R (R Z7382 u105 105) u125 125)⟩⟩,⟨⟨⟨(R Z163 u3 3),(R (R (R (R Z7640 u58 58) u85 85) u89 89) u122 122),(R Z163 u3 3),(R Z163 u3 3)⟩,(R u96 Z1643 96),Z3397,(R Z6793 u18 18)⟩,⟨(R Z481 u9 9),Z2001,Z3764,(R (R Z6971 u85 85) u89 89)⟩,⟨(R u112 (R u96 Z823 96) 112),Z2330,Z5692,(R (R Z7206 u18 18) u74 74)⟩,⟨(R u96 Z1244 96),(R (R Z2813 u51 51) u53 53),(R Z6402 u85 85),(R (R (R Z7431 u58 58) u85 85) u122 122)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z7727 u58 58) u89 89) u122 122),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u50 (R u34 Z1728 34) 50),Z3521,(R (R Z6828 u85 85) u125 125)⟩,⟨(R Z564 u67 67),(R u48 Z2050 48),Z3872,(R Z7033 u125 125)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R u48 Z2402 48),Z5871,(R (R (R Z7247 u74 74) u89 89) u125 125)⟩,⟨(R u123 Z1405 123),(R u123 (R u121 Z3041 121) 123),(R (R Z6590 u58 58) u122 122),(R Z7492 u18 18)⟩⟩,⟨⟨⟨Z293,(R (R (R (R Z7831 u58 58) u105 105) u122 122) u125 125),Z293,Z293⟩,(R u34 Z1833 34),Z3616,(R (R (R Z6882 u58 58) u122 122) u125 125)⟩,⟨Z657,(R (R (R Z2184 u74 74) u98 98) u105 105),Z5137,(R Z7087 u18 18)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R u48 Z2471 48),Z6140,(R (R Z7313 u18 18) u105 105)⟩,⟨Z1466,Z3211,(R Z6720 u89 89),(R (R (R (R Z7519 u18 18) u58 58) u89 89) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z7581 u89 89) u105 105),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u32 Z1578 32),Z3327,(R (R Z6757 u74 74) u105 105)⟩,⟨Z378,(R u34 Z1942 34),Z3704,(R Z6932 u18 18)⟩,⟨Z764,(R u112 Z2275 112),Z5537,(R (R Z7181 u74 74) u105 105)⟩,⟨(R Z1196 u85 85),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R (R Z6356 u18 18) u85 85),(R (R Z7399 u18 18) u85 85)⟩⟩,⟨⟨⟨Z181,(R (R (R (R Z7670 u58 58) u85 85) u105 105) u122 122),Z181,Z181⟩,(R u96 Z1649 96),Z3433,(R Z6798 u18 18)⟩,⟨Z531,Z2015,Z3824,(R Z6984 u89 89)⟩,⟨(R (R Z931 u81 81) u114 114),(R Z2345 u125 125),Z5720,(R (R (R (R Z7212 u18 18) u58 58) u74 74) u122 122)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z2836 u115 115) u117 117),(R Z6448 u125 125),(R (R (R Z7441 u58 58) u89 89) u122 122)⟩⟩,⟨⟨⟨Z262,(R (R Z7773 u58 58) u122 122),Z262,Z262⟩,(R u34 (R Z1734 u33 33) 34),Z3528,(R Z6835 u89 89)⟩,⟨(R Z614 u74 74),(R u112 Z2067 112),Z3878,(R (R (R Z7050 u58 58) u74 74) u122 122)⟩,⟨(R (R Z1015 u18 18) u52 52),(R u48 Z2408 48),(R Z5982 u85 85),(R (R (R Z7269 u58 58) u74 74) u122 122)⟩,⟨(R u32 Z1425 32),(R (R Z3078 u52 52) u58 58),(R (R (R Z6642 u58 58) u105 105) u122 122),(R (R Z7500 u18 18) u125 125)⟩⟩,⟨⟨Z300,(R u116 Z1864 116),Z3642,(R Z6894 u105 105)⟩,⟨Z667,Z2200,Z5160,(R (R Z7094 u18 18) u125 125)⟩,⟨(R (R Z1121 u18 18) u54 54),(R u112 Z2475 112),(R (R Z6207 u74 74) u105 105),(R Z7321 u89 89)⟩,⟨Z1483,(R u48 (R u32 Z3274 32) 48),(R (R Z6728 u58 58) u122 122),(R Z7535 u18 18)⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R (R Z7609 u58 58) u122 122),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,(R u96 Z1601 96),Z3339,(R Z6767 u85 85)⟩,⟨Z404,(R u118 Z1970 118),Z3735,(R (R Z6943 u58 58) u122 122)⟩,⟨Z775,Z2295,Z5541,(R (R Z7188 u18 18) u74 74)⟩,⟨(R u32 Z1215 32),(R u118 (R Z2786 u114 114) 118),(R Z6367 u18 18),(R (R Z7404 u18 18) u105 105)⟩⟩,⟨⟨⟨Z187,(R (R (R Z7702 u58 58) u89 89) u122 122),Z187,Z187⟩,(R u96 Z1653 96),Z3456,(R (R Z6805 u18 18) u125 125)⟩,⟨Z545,Z2019,Z3831,(R (R Z6991 u89 89) u125 125)⟩,⟨Z936,(R u48 Z2350 48),Z5743,(R (R Z7226 u74 74) u125 125)⟩,⟨(R (R Z1333 u18 18) u58 58),(R (R Z2866 u52 52) u54 54),(R (R (R Z6484 u58 58) u85 85) u122 122),(R (R Z7465 u58 58) u122 122)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z7791 u58 58) u122 122),(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),Z3557,(R Z6855 u125 125)⟩,⟨Z621,(R (R (R Z2107 u9 9) u33 33) u57 57),Z4854,(R Z7068 u18 18)⟩,⟨(R u116 Z1024 116),(R u112 Z2430 112),Z6040,(R (R Z7289 u74 74) u125 125)⟩,⟨(R u96 Z1440 96),Z3115,(R (R Z6692 u58 58) u122 122),(R (R (R Z7505 u18 18) u85 85) u105 105)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R (R (R Z1894 u5 5) u33 33) u53 53),Z3649,(R Z6902 u74 74)⟩,⟨Z671,Z2224,Z5267,(R Z7120 u89 89)⟩,⟨(R u118 Z1141 118),(R u112 Z2481 112),(R (R Z6231 u74 74) u125 125),(R Z7345 u89 89)⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),(R u112 (R u96 Z3300 96) 112),(R Z6737 u89 89),(R Z7542 u18 18)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R (R (R Z7631 u58 58) u122 122) u125 125),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u96 Z1607 96),Z3375,(R Z6779 u18 18)⟩,⟨Z471,Z1989,Z3759,(R (R Z6952 u18 18) u105 105)⟩,⟨(R u48 (R u32 Z797 32) 48),Z2314,Z5586,(R (R Z7201 u74 74) u125 125)⟩,⟨(R u96 Z1232 96),Z2797,(R Z6372 u18 18),(R Z7412 u89 89)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z7711 u89 89) u125 125),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u96 Z1657 96),Z3505,(R (R Z6818 u85 85) u89 89)⟩,⟨(R Z559 u67 67),Z2028,Z3866,(R (R Z7013 u58 58) u122 122)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R u112 Z2377 112),Z5849,(R (R (R Z7237 u74 74) u85 85) u125 125)⟩,⟨Z1362,(R u123 (R u121 Z3028 121) 123),(R (R (R Z6524 u58 58) u89 89) u122 122),(R (R Z7483 u58 58) u122 122)⟩⟩,⟨⟨⟨Z289,(R (R Z7802 u105 105) u125 125),Z289,Z289⟩,(R (R (R Z1817 u67 67) u97 97) u115 115),Z3564,(R Z6865 u105 105)⟩,⟨(R (R Z640 u5 5) u9 9),(R u34 Z2151 34),Z5053,(R Z7082 u18 18)⟩,⟨Z1044,(R u112 Z2435 112),Z6109,(R Z7307 u18 18)⟩,⟨(R u96 Z1451 96),(R (R Z3131 u53 53) u57 57),Z6715,(R (R Z7513 u18 18) u89 89)⟩⟩,⟨⟨(R Z348 u67 67),Z1901,Z3666,(R Z6908 u74 74)⟩,⟨Z697,Z2242,Z5362,(R Z7145 u105 105)⟩,⟨Z1160,(R u112 Z2487 112),(R Z6292 u125 125),(R Z7369 u125 125)⟩,⟨(R u32 Z1533 32),Z3317,(R Z6748 u74 74),(R (R (R (R Z7549 u18 18) u58 58) u105 105) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7571 u85 85) u105 105),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u96 Z1557 96),Z3323,(R (R Z6753 u74 74) u89 89)⟩,⟨Z356,Z1924,Z3699,(R Z6925 u105 105)⟩,⟨Z747,(R u48 Z2261 48),Z5524,(R Z7169 u125 125)⟩,⟨Z1191,(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z6348 u125 125),(R (R Z7392 u58 58) u122 122)⟩⟩,⟨⟨⟨(R Z164 u3 3),(R (R (R Z7642 u85 85) u89 89) u125 125),(R Z164 u3 3),(R Z164 u3 3)⟩,(R u96 Z1645 96),Z3412,(R (R Z6794 u18 18) u85 85)⟩,⟨(R Z483 u9 9),Z2004,Z3820,(R (R (R Z6979 u58 58) u85 85) u122 122)⟩,⟨Z920,Z2336,Z5704,(R (R Z7207 u18 18) u74 74)⟩,⟨Z1255,Z2833,(R Z6404 u85 85),(R Z7436 u89 89)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z7729 u89 89) u125 125),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u50 (R u34 Z1729 34) 50),Z3522,(R Z6830 u89 89)⟩,⟨Z565,(R u112 Z2058 112),Z3874,(R (R (R Z7035 u58 58) u122 122) u125 125)⟩,⟨Z989,(R u48 Z2403 48),Z5956,(R (R (R Z7262 u58 58) u74 74) u122 122)⟩,⟨(R u123 Z1406 123),(R u123 Z3044 123),(R Z6598 u125 125),(R Z7493 u18 18)⟩⟩,⟨⟨⟨Z294,(R (R (R Z7850 u58 58) u122 122) u125 125),Z294,Z294⟩,(R u116 Z1850 116),Z3619,(R Z6884 u74 74)⟩,⟨Z659,(R (R (R Z2185 u74 74) u105 105) u122 122),Z5143,(R (R Z7088 u18 18) u105 105)⟩,⟨Z1095,(R u112 Z2472 112),Z6156,(R Z7316 u18 18)⟩,⟨Z1474,(R Z3234 u59 59),Z6723,(R (R (R Z7521 u18 18) u89 89) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R Z7585 u58 58) u89 89) u122 122),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u32 Z1579 32),Z3328,(R (R (R Z6761 u58 58) u74 74) u122 122)⟩,⟨Z380,(R u118 Z1953 118),Z3706,(R Z6934 u85 85)⟩,⟨Z768,(R u112 Z2285 112),Z5538,(R Z7184 u74 74)⟩,⟨(R Z1198 u85 85),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R (R Z6358 u18 18) u89 89),(R (R Z7400 u18 18) u89 89)⟩⟩,⟨⟨⟨Z184,(R (R (R Z7672 u85 85) u105 105) u125 125),Z184,Z184⟩,(R u96 Z1650 96),Z3445,(R (R Z6799 u18 18) u105 105)⟩,⟨Z539,Z2016,Z3827,(R (R Z6985 u89 89) u105 105)⟩,⟨(R (R Z932 u81 81) u114 114),(R (R Z2346 u105 105) u125 125),Z5723,(R (R (R Z7214 u18 18) u74 74) u125 125)⟩,⟨Z1307,(R Z2838 u115 115),(R (R Z6452 u85 85) u89 89),(R (R Z7443 u89 89) u125 125)⟩⟩,⟨⟨⟨Z263,(R Z7775 u125 125),Z263,Z263⟩,Z1770,Z3531,(R (R (R Z6836 u58 58) u89 89) u122 122)⟩,⟨Z616,(R u112 Z2071 112),Z3880,(R (R Z7052 u74 74) u125 125)⟩,⟨Z1018,(R u48 Z2411 48),(R Z6002 u105 105),(R (R Z7271 u74 74) u125 125)⟩,⟨(R u32 Z1426 32),(R u123 (R u116 Z3086 116) 123),(R (R Z6649 u105 105) u125 125),(R (R (R Z7501 u18 18) u85 85) u89 89)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),(R Z1866 u98 98),Z3644,Z6897⟩,⟨Z668,Z2204,Z5186,(R (R Z7104 u58 58) u122 122)⟩,⟨(R u118 Z1134 118),(R u112 Z2476 112),(R (R (R Z6222 u58 58) u74 74) u122 122),(R (R Z7329 u58 58) u122 122)⟩,⟨Z1484,(R u48 (R u32 Z3280 32) 48),(R Z6730 u125 125),(R (R (R Z7536 u18 18) u58 58) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R (R (R Z7615 u58 58) u105 105) u122 122),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,(R u96 Z1603 96),Z3351,Z6771⟩,⟨Z405,(R Z1972 u98 98),Z3737,(R Z6945 u125 125)⟩,⟨(R u48 (R u32 Z787 32) 48),Z2301,Z5564,(R (R Z7191 u74 74) u89 89)⟩,⟨(R u32 Z1218 32),Z2787,(R Z6368 u18 18),(R Z7407 u18 18)⟩⟩,⟨⟨⟨(R Z188 u67 67),(R (R Z7704 u89 89) u125 125),(R Z188 u67 67),(R Z188 u67 67)⟩,(R u96 Z1654 96),Z3462,(R Z6811 u105 105)⟩,⟨Z548,Z2022,Z3854,(R (R Z7006 u58 58) u122 122)⟩,⟨Z941,(R u48 Z2363 48),Z5745,(R (R (R Z7227 u74 74) u85 85) u89 89)⟩,⟨(R (R Z1355 u89 89) u122 122),(R u118 (R u116 Z2867 116) 118),(R (R Z6492 u85 85) u125 125),(R Z7470 u105 105)⟩⟩,⟨⟨⟨Z283,(R Z7793 u125 125),Z283,Z283⟩,(R (R Z1812 u97 97) u115 115),Z3559,(R Z6856 u105 105)⟩,⟨Z622,(R (R (R Z2108 u9 9) u33 33) u57 57),Z4900,(R Z7071 u89 89)⟩,⟨(R u116 Z1025 116),(R u112 Z2431 112),(R Z6073 u105 105),(R (R (R (R Z7291 u58 58) u74 74) u122 122) u125 125)⟩,⟨(R u96 Z1445 96),Z3121,(R (R (R Z6706 u58 58) u122 122) u125 125),(R (R Z7508 u18 18) u85 85)⟩⟩,⟨⟨Z336,(R (R (R Z1896 u5 5) u33 33) u53 53),Z3651,(R (R Z6903 u18 18) u74 74)⟩,⟨Z676,(R u123 Z2232 123),Z5280,(R (R (R Z7125 u58 58) u89 89) u122 122)⟩,⟨(R Z1142 u85 85),(R u112 Z2482 112),(R (R Z6281 u58 58) u122 122),(R Z7349 u89 89)⟩,⟨(R (R Z1515 u89 89) u125 125),(R u112 (R u96 Z3306 96) 112),Z6740,(R (R (R Z7543 u18 18) u58 58) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),(R (R Z7634 u85 85) u89 89),(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,(R u32 Z1629 32),Z3384,(R Z6781 u85 85)⟩,⟨Z472,Z1990,Z3760,(R (R (R Z6956 u18 18) u58 58) u122 122)⟩,⟨(R u112 (R u96 Z813 96) 112),Z2315,Z5601,(R (R Z7202 u18 18) u74 74)⟩,⟨(R u96 Z1235 96),Z2807,(R (R (R Z6390 u18 18) u58 58) u122 122),(R (R Z7420 u58 58) u122 122)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z7714 u89 89) u105 105),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u96 Z1658 96),Z3506,(R Z6821 u85 85)⟩,⟨(R Z560 u67 67),(R u48 Z2032 48),Z3868,(R Z7018 u105 105)⟩,⟨Z967,(R u112 Z2378 112),Z5859,(R (R Z7240 u74 74) u89 89)⟩,⟨Z1371,(R u123 Z3032 123),(R (R Z6532 u89 89) u125 125),(R (R (R Z7487 u58 58) u122 122) u125 125)⟩⟩,⟨⟨⟨Z290,(R Z7814 u125 125),Z290,Z290⟩,Z1818,Z3613,(R (R (R Z6866 u58 58) u105 105) u122 122)⟩,⟨(R (R Z643 u5 5) u9 9),(R u34 Z2154 34),Z5072,(R (R Z7083 u18 18) u85 85)⟩,⟨(R (R Z1064 u17 17) u53 53),(R u112 Z2436 112),Z6111,(R (R Z7308 u18 18) u85 85)⟩,⟨(R u96 Z1452 96),(R Z3181 u58 58),Z6716,(R (R Z7514 u18 18) u89 89)⟩⟩,⟨⟨(R Z349 u67 67),(R Z1919 u97 97),Z3668,(R Z6909 u74 74)⟩,⟨(R Z720 u74 74),(R u48 Z2243 48),Z5414,(R Z7151 u125 125)⟩,⟨Z1161,(R u116 Z2674 116),(R Z6304 u85 85),(R (R Z7374 u58 58) u122 122)⟩,⟨(R u32 Z1535 32),Z3318,(R Z6749 u74 74),(R (R (R Z7551 u18 18) u105 105) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14014 ok14014)
