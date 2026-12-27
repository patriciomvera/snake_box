import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s29160 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 9371765723749927010320) (lf 1204363) (lf 1204363)) (node (lf 15906250925) (lf 7822347324439237607470) (lf 15906250925) (lf 15906250925)) (node (lf 7315628109) (lf 81372987424776) (lf 7315628109) (lf 7315628109)) (node (lf 69276682272814) (lf 130855977467986) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 10035389090458612408328) (lf 6715326497336932417564) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 33538661834773) (lf 9150512912042392404040) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327135158293) (lf 130851414065166) (lf 64327135158293) (lf 64327135158293)) (lf 66528440295481)) (node (node (lf 101715094462601) (lf 8043744272225569259548) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416639157) (lf 1098966828892192776) (lf 12416639157) (lf 12416639157)) (node (lf 16711885001) (lf 9224137731262988501014) (lf 16711885001) (lf 16711885001)) (lf 3547567)) (node (node (lf 3691372583) (lf 981871588507598878) (lf 3691372583) (lf 3691372583)) (node (lf 17114325167) (lf 1157522972178006058) (lf 17114325167) (lf 17114325167)) (node (lf 1827037) (lf 97867943788586) (lf 1827037) (lf 1827037)) (lf 3473761))) (node (node (node (lf 92919001391241) (lf 9372026932528314974224) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318524477583) (lf 9372026949020989390894) (lf 97318524477583) (lf 97318524477583)) (node (lf 12322920488879407095822) (lf 7748434226463977652232) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 111225898279994892218925104) (lf 137455329034356) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 29139004497941) (lf 756690507627036700) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702322573461) (lf 1144026463994871884) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311307415701) (lf 7231871355800711905300) (lf 119311307415701) (lf 119311307415701)) (lf 68727731871803)) (node (node (lf 6241361941) (lf 7895963155152276619294) (lf 6241361941) (lf 6241361941)) (node (lf 8254873643) (lf 1157552657113350158) (lf 8254873643) (lf 8254873643)) (node (lf 137453853434066) (lf 135249997512726) (lf 137453853434066) (lf 137453853434066)) (lf 3440925)) (node (node (lf 89462576903014139050622984) (lf 9371765736944066543656) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 2105535) (lf 1157559256599134258) (lf 2105535) (lf 2105535)) (node (lf 2023657) (lf 134151828045866) (lf 2023657) (lf 2023657)) (lf 3506553))) (node (node (node (lf 13758603403) (lf 711652312329994264) (lf 13758603403) (lf 13758603403)) (node (lf 3288703017) (lf 9150512902146787754038) (lf 3288703017) (lf 3288703017)) (node (lf 7583965257) (lf 137448081276936) (lf 7583965257) (lf 7583965257)) (lf 68177774944308)) (node (node (lf 117110136348821) (lf 9371756723147742019612) (lf 117110136348821) (lf 117110136348821)) (node (lf 65425170161715) (lf 8855401042256591503444) (lf 65425170161715) (lf 65425170161715)) (node (lf 65427317907479) (lf 9224254823753788719124) (lf 65427317907479) (lf 65427317907479)) (lf 114852675792889672658288700)) (node (node (lf 105014031999119) (lf 8043600158137004769310) (lf 105014031999119) (lf 105014031999119)) (node (lf 8389107771) (lf 1157559254585868308) (lf 8389107771) (lf 8389107771)) (node (lf 1826911) (lf 107763145932836) (lf 1826911) (lf 1826911)) (lf 3424565)) (node (node (lf 8560118009301034123428) (lf 954855488301465640) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 117111747322053) (lf 15973228654) (lf 117111747322053) (lf 117111747322053)) (node (lf 16175145161) (lf 9224254840246463135794) (lf 16175145161) (lf 16175145161)) (lf 5756068777307456864272))) (node (node (node (lf 5301985295) (lf 8043618169236979400728) (lf 5301985295) (lf 5301985295)) (node (lf 1466419) (lf 9371864826031473524794) (lf 1466419) (lf 1466419)) (node (lf 6040502355) (lf 8781397854696597929998) (lf 6040502355) (lf 6040502355)) (lf 65978684325942)) (node (node (lf 118208171548823) (lf 7896107269240841109532) (lf 118208171548823) (lf 118208171548823)) (node (lf 135801968418967) (lf 88520216551438) (lf 135801968418967) (lf 135801968418967)) (node (lf 5973401673) (lf 90170020102166) (lf 5973401673) (lf 5973401673)) (lf 140204578693311)) (node (node (lf 1351717) (lf 8043699237328807100446) (lf 1351717) (lf 1351717)) (node (lf 4228341791) (lf 11006910500) (lf 4228341791) (lf 4228341791)) (node (lf 17114587351) (lf 8781451911086266007590) (lf 17114587351) (lf 17114587351)) (lf 3490121)) (node (node (lf 1417261) (lf 1144008871808827436) (lf 1417261) (lf 1417261)) (node (lf 119310502109321) (lf 1157555961956515948) (lf 119310502109321) (lf 119310502109321)) (node (lf 61579966644268) (lf 9224471013028577312818) (lf 61579966644268) (lf 61579966644268)) (lf 9371648630159615164432)))) (node (node (node (node (lf 319497) (lf 7896107262643771342864) (lf 319497) (lf 319497)) (node (lf 15906349229) (lf 9150512897748741242926) (lf 15906349229) (lf 15906349229)) (node (lf 15906513101) (lf 7748308125674411048968) (lf 15906513101) (lf 15906513101)) (node (lf 140203907735759) (lf 129757942218856) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 11879456905) (lf 7895918118056491204636) (lf 11879456905) (lf 11879456905)) (node (lf 64324987297813) (lf 8855401035659521736776) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 8560235084195285319694) (lf 64327135043605) (lf 64327135043605)) (lf 113643749955257345633878072)) (node (node (lf 7969822190145161576596) (lf 9150566931048665137180) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416622761) (lf 1157506477624295438) (lf 12416622761) (lf 12416622761)) (node (lf 6376087635) (lf 9002812831175090257942) (lf 6376087635) (lf 6376087635)) (lf 3375377)) (node (node (lf 12282306727) (lf 1144001175227432990) (lf 12282306727) (lf 12282306727)) (node (lf 516145) (lf 17248370730) (lf 516145) (lf 516145)) (node (lf 1826977) (lf 9224173771055123808298) (lf 1826977) (lf 1826977)) (lf 3375473))) (node (node (node (lf 92369178460297) (lf 6862891440528599253016) (lf 92369178460297) (lf 92369178460297)) (node (lf 105015105872015) (lf 8043618184630142189620) (lf 105015105872015) (lf 105015105872015)) (node (lf 122059751022734) (lf 8560172030501967134728) (lf 122059751022734) (lf 122059751022734)) (node (lf 132507057856721) (lf 9076843034835289964626) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 28589181566997) (lf 8043555121041219354652) (lf 28589181566997) (lf 28589181566997)) (node (lf 103915996881045) (lf 8855401038958056620110) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002018649834406084) (lf 9002758786880050085908) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 69277487677498)) (node (node (lf 1302559) (lf 6862963501421172195358) (lf 1302559) (lf 1302559)) (node (lf 138001394393259) (lf 1157560353694859278) (lf 138001394393259) (lf 138001394393259)) (node (lf 6241869853) (lf 9002956946363166375958) (lf 6241869853) (lf 6241869853)) (lf 3490079)) (node (node (lf 101716168335525) (lf 8855337967672552390696) (lf 101716168335525) (lf 101716168335525)) (node (lf 2105533) (lf 13154656324) (lf 2105533) (lf 2105533)) (node (lf 2023591) (lf 8707809052178392956970) (lf 2023591) (lf 2023591)) (lf 3416479))) (node (node (node (lf 13758734481) (lf 8855193843688383250456) (lf 13758734481) (lf 13758734481)) (node (lf 7583703081) (lf 8855392018564662329398) (lf 7583703081) (lf 7583703081)) (node (lf 14027448521) (lf 9076743914961557405704) (lf 14027448521) (lf 14027448521)) (lf 16645005524)) (node (node (lf 954862087519273109) (lf 7896026204447548293148) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 65424633159703) (lf 1080980467123880020) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748119) (lf 130851816718356) (lf 119311441748119) (lf 119311441748119)) (lf 69827243729007)) (node (node (lf 999903581619609750) (lf 7600896314765679738910) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 8389107757) (lf 10805755926) (lf 8389107757) (lf 8389107757)) (node (lf 6376087583) (lf 130852890460196) (lf 6376087583) (lf 6376087583)) (lf 3522871)) (node (node (lf 8560118009301034107016) (lf 9371909852132142661672) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14228717765) (lf 16510099574) (lf 14228717765) (lf 14228717765)) (node (lf 136905372803273) (lf 130853829984306) (lf 136905372803273) (lf 136905372803273)) (lf 7379382255796850196496))) (node (node (node (lf 96217938911371) (lf 900803496679899160) (lf 96217938911371) (lf 96217938911371)) (node (lf 3892756531) (lf 9371873833230728282170) (lf 3892756531) (lf 3892756531)) (node (lf 120410953375891) (lf 97866064740366) (lf 120410953375891) (lf 120410953375891)) (lf 140204444672183)) (node (node (lf 118209782210711) (lf 9371846795140289593372) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925158) (lf 134151224172660) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901717) (lf 6272640665065582018582) (lf 8120901717) (lf 8120901717)) (lf 2105473)) (node (node (lf 2953117733) (lf 8855364983772758523934) (lf 2953117733) (lf 2953117733)) (node (lf 8523341879) (lf 1157555957124677668) (lf 8523341879) (lf 8523341879)) (node (lf 17114587295) (lf 115459861659686) (lf 17114587295) (lf 17114587295)) (lf 3359055)) (node (node (lf 11068316686594672508964) (lf 7896026214343152943150) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 972891882211803272) (lf 1157559260625666158) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16108069036) (lf 130855037943876) (lf 16108069036) (lf 16108069036)) (lf 7822131135164449013776)))) (node (node (node (node (lf 1179963994568507400) (lf 9371864802941729341456) (lf 1179963994568507400) (lf 1179963994568507400)) (node (lf 34637770743847) (lf 8855392014166615818286) (lf 34637770743847) (lf 34637770743847)) (node (lf 15906611405) (lf 90169080578056) (lf 15906611405) (lf 15906611405)) (node (lf 17114718383) (lf 130857722298476) (lf 17114718383) (lf 17114718383))) (node (node (lf 10134659219) (lf 711654511353249820) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740197) (lf 9372062992111659581512) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771155) (lf 9224317870850037137422) (lf 134704738771155) (lf 134704738771155)) (lf 9445854497302812360920)) (node (node (lf 6107160605) (lf 9372026939125384740892) (lf 6107160605) (lf 6107160605)) (node (lf 16711622825) (lf 747686058359308302) (lf 16711622825) (lf 16711622825)) (node (lf 8255135827) (lf 8560172038198548529174) (lf 8255135827) (lf 8255135827)) (lf 3490065)) (node (node (lf 22542605918217) (lf 7895990182247599030312) (lf 22542605918217) (lf 22542605918217)) (node (lf 1056825) (lf 1157559256062263338) (lf 1056825) (lf 1056825)) (node (lf 1810593) (lf 8707746001783609655338) (lf 1810593) (lf 1810593)) (lf 3482023))) (node (node (node (lf 900812294652559497) (lf 8855139800492854706200) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8781505959783715651750) (lf 9371909858729212428340) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130856783569038) (lf 9076680864566774104072) (lf 130856783569038) (lf 130856783569038)) (node (lf 9445818464106941382832) (lf 9076870056433054236754) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 99516071190675) (lf 7822203199355556839452) (lf 99516071190675) (lf 99516071190675)) (node (lf 6936804533563976614036) (lf 8855419053356566134862) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002017000365523092) (lf 8560054943508725055508) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139654822838458)) (node (node (lf 4228112399) (lf 7822203200455068467230) (lf 4228112399) (lf 4228112399)) (node (lf 138001260109995) (lf 1157532866306408468) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241755165) (lf 9003056025554968707094) (lf 6241755165) (lf 6241755165)) (lf 3457321)) (node (node (lf 101716168335497) (lf 7822347321140702724136) (lf 101716168335497) (lf 101716168335497)) (node (lf 1450145) (lf 1157554859760517188) (lf 1450145) (lf 1450145)) (node (lf 66528037642281) (lf 9003074050948594499626) (lf 66528037642281) (lf 66528037642281)) (lf 3539325))) (node (node (node (lf 112161729937546) (lf 7895990173451506008088) (lf 112161729937546) (lf 112161729937546)) (node (lf 11879702673) (lf 9371927874227233570870) (lf 11879702673) (lf 11879702673)) (node (lf 14027432081) (lf 8781316789903305113614) (lf 14027432081) (lf 14027432081)) (lf 136355885252788)) (node (node (lf 47830836387863) (lf 9371765730346996776988) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107957911) (lf 1080981566635507798) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568621101266) (lf 8707809040083765051412) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 115457138711704186634616894)) (node (node (lf 270367) (lf 8855274911780210950174) (lf 270367) (lf 270367)) (node (lf 12685107357) (lf 1157552657650221078) (lf 12685107357) (lf 12685107357)) (node (lf 8523604047) (lf 8707809048879858073636) (lf 8523604047) (lf 8523604047)) (lf 3440961)) (node (node (lf 3892674603) (lf 9371765739143089799212) (lf 3892674603) (lf 3892674603)) (node (lf 57729259970569) (lf 1044950573076250706) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117024664621220008) (lf 8560235103986494619698) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 684626316519211024))) (node (node (node (lf 927837191354318991) (lf 963853891463200792) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 102816619585683) (lf 9150566947541339553850) (lf 102816619585683) (lf 102816619585683)) (node (lf 119861130453138) (lf 8560172033800502018062) (lf 119861130453138) (lf 119861130453138)) (lf 17114783959)) (node (node (lf 963870386419859607) (lf 7896134290838605381660) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 3825655833) (lf 747686057956655112) (lf 3825655833) (lf 3825655833)) (node (lf 8120901657) (lf 8707610882799672016918) (lf 8120901657) (lf 8120901657)) (lf 1056881)) (node (node (lf 98967590600869) (lf 8043735266125826129950) (lf 98967590600869) (lf 98967590600869)) (node (lf 12819325111) (lf 11141128230) (lf 12819325111) (lf 12819325111)) (node (lf 778273) (lf 134151559610406) (lf 778273) (lf 778273)) (lf 3424597)) (node (node (lf 130304007577771) (lf 8855274920576303972398) (lf 130304007577771) (lf 130304007577771)) (node (lf 639052) (lf 1157560360539963508) (lf 639052) (lf 639052)) (node (lf 1957999) (lf 8560235113882099269700) (lf 1957999) (lf 1957999)) (lf 8855193839290336739344)))) (node (node (node (node (lf 22541666230281) (lf 8855391997673941401616) (lf 22541666230281) (lf 22541666230281)) (node (lf 61026049810447) (lf 963865986091106350) (lf 61026049810447) (lf 61026049810447)) (node (lf 7449862223) (lf 93467615510536) (lf 7449862223) (lf 7449862223)) (node (lf 1974385) (lf 134156391448686) (lf 1974385) (lf 1974385))) (node (node (lf 14161207443) (lf 7600815248872875294748) (lf 14161207443) (lf 14161207443)) (node (lf 103915996995733) (lf 9371909871923351961676) (lf 103915996995733) (lf 103915996995733)) (node (lf 121510330785941) (lf 7748308132271480815636) (lf 121510330785941) (lf 121510330785941)) (lf 9445854496202495295672)) (node (node (lf 6040272924) (lf 6862945487022662680606) (lf 6040272924) (lf 6040272924)) (node (lf 8254906427) (lf 9529729038) (lf 8254906427) (lf 8254906427)) (node (lf 122060556427474) (lf 127553416003606) (lf 122060556427474) (lf 122060556427474)) (lf 3473689)) (node (node (lf 57727649128485) (lf 7822239234749645635624) (lf 57727649128485) (lf 57727649128485)) (node (lf 1564861) (lf 11946696754) (lf 1564861) (lf 1564861)) (node (lf 2105553) (lf 115460130095146) (lf 2105553) (lf 2105553)) (lf 3408249))) (node (node (node (lf 10537279627) (lf 7379409281792660979736) (lf 10537279627) (lf 10537279627)) (node (lf 3288719405) (lf 9371846809433940754486) (lf 3288719405) (lf 3288719405)) (node (lf 7583965263) (lf 129751499767816) (lf 7583965263) (lf 7583965263)) (lf 68727597867061)) (node (node (lf 117110136283283) (lf 783712105391308828) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857884217955877012) (lf 9150666037728258162766) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106587159) (lf 107762072190996) (lf 48934106587159) (lf 48934106587159)) (lf 68727329366109)) (node (node (lf 52228882882575) (lf 6863008537417445982238) (lf 52228882882575) (lf 52228882882575)) (node (lf 1126004373065261226) (lf 945837291111456788) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 14832853149) (lf 93469494558756) (lf 14832853149) (lf 14832853149)) (lf 3506477)) (node (node (lf 128105521160357) (lf 927833890537193512) (lf 128105521160357) (lf 128105521160357)) (node (lf 1613893) (lf 15570575464) (lf 1613893) (lf 1613893)) (node (lf 65978214719528) (lf 8560172053591711318066) (lf 65978214719528) (lf 65978214719528)) (lf 3441023))) (node (node (node (lf 25840603766799) (lf 7822239225953552613400) (lf 25840603766799) (lf 25840603766799)) (node (lf 16174686381) (lf 1144014369366966326) (lf 16174686381) (lf 16174686381)) (node (lf 1728595) (lf 90169483231246) (lf 1728595) (lf 1728595)) (lf 66528440148023)) (node (node (lf 5838921751) (lf 8855274910680699322396) (lf 5838921751) (lf 5838921751)) (node (lf 105015642841239) (lf 1144034160576266330) (lf 105015642841239) (lf 105015642841239)) (node (lf 1108007568621101206) (lf 9003056024455457079316) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 140204578889951)) (node (node (lf 1319071) (lf 7600959365160463040542) (lf 1319071) (lf 1319071)) (node (lf 851282596235411612) (lf 1157560354231730198) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 14967070927) (lf 7748398214159633039398) (lf 14967070927) (lf 14967070927)) (lf 3547567)) (node (node (lf 102266259734699) (lf 7896161321232462676012) (lf 102266259734699) (lf 102266259734699)) (node (lf 99135754527527676485861384) (lf 1157555961688080488) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129722466349) (lf 9076743938051301589042) (lf 62129722466349) (lf 62129722466349)) (lf 7895909104260166680592))) (node (node (node (lf 10035244966473436872712) (lf 9372062965723380514840) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 102266662445202) (lf 9372062984415078187066) (lf 102266662445202) (lf 102266662445202)) (node (lf 51132995625029) (lf 9224254820455253835790) (lf 51132995625029) (lf 51132995625029)) (lf 1144050661371592886)) (node (node (lf 84628054252200188107210772) (lf 7896161312436369653788) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8120639541) (lf 1157540562082611208) (lf 8120639541) (lf 8120639541)) (node (lf 14564384921) (lf 7748398205363540017174) (lf 14564384921) (lf 14564384921)) (lf 3416479)) (node (node (lf 1368103) (lf 963857189998084126) (lf 1368103) (lf 1368103)) (node (lf 12819292335) (lf 1157554857747251238) (lf 12819292335) (lf 12819292335)) (node (lf 1056857) (lf 8781596026274342125606) (lf 1056857) (lf 1056857)) (lf 3359063)) (node (node (lf 130304812884139) (lf 7600959373956556062766) (lf 130304812884139) (lf 130304812884139)) (node (lf 5436448837) (lf 6272532570977943535624) (lf 5436448837) (lf 5436448837)) (node (lf 69826438094895) (lf 9003074065242245660740) (lf 69826438094895) (lf 69826438094895)) (lf 783705508321542160))))) (node (node (node (node (node (lf 1196170) (lf 8043618164838932889616) (lf 1196170) (lf 1196170)) (node (lf 12684992677) (lf 7896134300734210031662) (lf 12684992677) (lf 12684992677)) (node (lf 12249124504285802504260) (lf 8781316786604770230280) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 17114734831) (lf 134154512400466) (lf 17114734831) (lf 17114734831))) (node (node (lf 9731956873) (lf 6862900449926877265948) (lf 9731956873) (lf 9731956873)) (node (lf 29140480991253) (lf 927851482723237960) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972254741) (lf 134149948997646) (lf 48933972254741) (lf 48933972254741)) (lf 113643749955258445950943288)) (node (node (lf 119307280507017) (lf 963856090486456348) (lf 119307280507017) (lf 119307280507017)) (node (lf 12416639145) (lf 1157559253780561928) (lf 12416639145) (lf 12416639145)) (node (lf 14564270233) (lf 7231925400095752077334) (lf 14564270233) (lf 14564270233)) (lf 3358983)) (node (node (lf 29689901285415) (lf 9371927861033094037534) (lf 29689901285415) (lf 29689901285415)) (node (lf 17114325151) (lf 11408850977) (lf 17114325151) (lf 17114325151)) (node (lf 1827033) (lf 7748434245155675324458) (lf 1827033) (lf 1827033)) (lf 3490145))) (node (node (node (lf 110511187435657) (lf 1143993478646038544) (lf 110511187435657) (lf 110511187435657)) (node (lf 105015105904807) (lf 9372062977818008420398) (lf 105015105904807) (lf 105015105904807)) (node (lf 131405666967695) (lf 8707664918298619166728) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192107241) (lf 137455463252086) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 46731190542357) (lf 9371702679952213475356) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716973625493) (lf 7896161339924160348238) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771093) (lf 91269397528596) (lf 134704738771093) (lf 134704738771093)) (lf 69827243499579)) (node (node (lf 10478164998020239958036) (lf 8043537107742221467678) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 94905178124558541550665770) (lf 1157554856136638478) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241869909) (lf 137449020801046) (lf 6241869909) (lf 6241869909)) (lf 3473693)) (node (node (lf 89464347826477860678582280) (lf 8043618178033072422952) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1548473) (lf 1157560356110778418) (lf 1548473) (lf 1548473)) (node (lf 1908903) (lf 135251339690026) (lf 1908903) (lf 1908903)) (lf 3539321))) (node (node (node (lf 13758734475) (lf 9371657641756916432920) (lf 13758734475) (lf 13758734475)) (node (lf 3288702993) (lf 927841587118587958) (lf 3288702993) (lf 3288702993)) (node (lf 5436416017) (lf 8560235080896750436360) (lf 5436416017) (lf 5436416017)) (lf 65978550091828)) (node (node (lf 810733705035423890) (lf 6863008536317934354460) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 30239992635415) (lf 9150548947436481200212) (lf 30239992635415) (lf 30239992635415)) (node (lf 12617996333166656897046) (lf 115458653700116) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 114852675792889672121417788)) (node (node (lf 122606218043535) (lf 819742001921966110) (lf 122606218043535) (lf 122606218043535)) (node (lf 4094074909) (lf 1157515274254319638) (lf 4094074909) (lf 4094074909)) (node (lf 6376087639) (lf 115459727441956) (lf 6376087639) (lf 6376087639)) (lf 3359031)) (node (node (lf 8560081976655523119240) (lf 9371900844932887904296) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 116561924391109) (lf 17248927854) (lf 116561924391109) (lf 116561924391109)) (node (lf 16712016073) (lf 115460666966066) (lf 16712016073) (lf 16712016073)) (lf 5829855753602429288464))) (node (node (node (lf 43433863667727) (lf 7822320290746845429784) (lf 43433863667727) (lf 43433863667727)) (node (lf 32439284441139) (lf 8043708259921224646714) (lf 32439284441139) (lf 32439284441139)) (node (lf 120410953392339) (lf 93468018163726) (lf 120410953392339) (lf 120410953392339)) (lf 69277219209270)) (node (node (lf 118209782161559) (lf 8043681221830785957916) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642742935) (lf 141302814277665) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901719) (lf 8707601875600417259542) (lf 8120901719) (lf 8120901719)) (lf 9445881521099733975230)) (node (node (lf 29140078370853) (lf 9371864810638310735902) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341883) (lf 17248321572) (lf 8523341883) (lf 8523341883)) (node (lf 14967038111) (lf 107763280150566) (lf 14967038111) (lf 14967038111)) (lf 3539273)) (node (node (lf 59926672416811) (lf 6863008546213539004462) (lf 59926672416811) (lf 59926672416811)) (node (lf 128106595131529) (lf 1157559260491448428) (lf 128106595131529) (lf 128106595131529)) (node (lf 68177036410924) (lf 115461874925636) (lf 68177036410924) (lf 68177036410924)) (lf 6198817656675055681552)))) (node (node (node (node (lf 188431) (lf 8043681215233716191248) (lf 188431) (lf 188431)) (node (lf 8707709976289488486564) (lf 927837189072076846) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960629957) (lf 8559964864919107715080) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203907735727) (lf 130857453863016) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14026940553) (lf 8043492070646436053020) (lf 14026940553) (lf 14026940553)) (node (lf 93091568025198314593337380) (lf 963880279742267464) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726248130400632852) (lf 8707809036785230168078) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 136905775554793)) (node (node (lf 7969822190145161576584) (lf 981870488995971100) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12416622745) (lf 738668406630522894) (lf 12416622745) (lf 12416622745)) (node (lf 778331) (lf 9224173760060007530518) (lf 778331) (lf 778331)) (lf 3408145)) (node (node (lf 12282355879) (lf 6715398561528040243240) (lf 12282355879) (lf 12282355879)) (node (lf 516129) (lf 1157552658992398378) (lf 516129) (lf 516129)) (node (lf 1810649) (lf 107763548586026) (lf 1810649) (lf 1810649)) (lf 3408241))) (node (node (node (lf 109961364504713) (lf 7822122132363240767512) (lf 109961364504713) (lf 109961364504713)) (node (lf 131403384938639) (lf 9371864822732938641460) (lf 131403384938639) (lf 131403384938639)) (node (lf 130855844044942) (lf 8707745983091911983112) (lf 130855844044942) (lf 130855844044942)) (node (lf 132507057856689) (lf 8781713144053909782610) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 46182978224149) (lf 774704906136551452) (lf 46182978224149) (lf 46182978224149)) (node (lf 134702859460773) (lf 9150548944137946316878) (lf 134702859460773) (lf 134702859460773)) (node (lf 8117540287063797563540) (lf 7231889370199221420052) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 140204578660539)) (node (node (lf 2080563215) (lf 8043555122140730982430) (lf 2080563215) (lf 2080563215)) (node (lf 105015911276715) (lf 1157562552718147598) (lf 105015911276715) (lf 105015911276715)) (node (lf 8389369941) (lf 9076743922658138800150) (lf 8389369941) (lf 8389369941)) (lf 3522847)) (node (node (lf 92919941079177) (lf 900812292772921384) (lf 92919941079177) (lf 92919941079177)) (node (lf 1515697) (lf 13154394180) (lf 1515697) (lf 1515697)) (node (lf 135255904026790) (lf 8781596028473365381162) (lf 135255904026790) (lf 135255904026790)) (lf 3441021))) (node (node (node (lf 13758734493) (lf 756688308603781144) (lf 13758734493) (lf 13758734493)) (node (lf 7583703057) (lf 954863184882860086) (lf 7583703057) (lf 7583703057)) (node (lf 16174948559) (lf 9224434961141814099976) (lf 16174948559) (lf 16174948559)) (lf 16645005492)) (node (node (lf 1237015) (lf 8043600157037493141532) (lf 1237015) (lf 1237015)) (node (lf 93694038668630720082395158) (lf 9372026969911710318676) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804653068499) (lf 134150351650836) (lf 135804653068499) (lf 135804653068499)) (lf 69826975227999)) (node (node (lf 999903581619609742) (lf 7822257243650597011486) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 8389107741) (lf 10067386390) (lf 8389107741) (lf 8389107741)) (node (lf 6376054863) (lf 134151425392676) (lf 6376054863) (lf 6376054863)) (lf 3359035)) (node (node (lf 1400875) (lf 1080956277868068904) (lf 1400875) (lf 1400875)) (node (lf 14228750533) (lf 17248993398) (lf 14228750533) (lf 14228750533)) (node (lf 136905372803241) (lf 134152364916786) (lf 136905372803241) (lf 136905372803241)) (lf 7600743184681767469072))) (node (node (node (lf 783713206245908618) (lf 9371864807339775852568) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 102816619602099) (lf 8043735281518988918842) (lf 102816619602099) (lf 102816619602099)) (node (lf 119861130461395) (lf 7748434229762512535566) (lf 119861130461395) (lf 119861130461395)) (lf 16712130775)) (node (node (lf 819742003801809042) (lf 8043699236229295472668) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 9076653869361651925142) (lf 725157614459142152) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385241) (lf 6567788570245471715350) (lf 5973385241) (lf 5973385241)) (lf 1056895)) (node (node (lf 3489988645) (lf 9150512888952648220702) (lf 3489988645) (lf 3489988645)) (node (lf 4228243487) (lf 1157559255659610148) (lf 4228243487) (lf 4228243487)) (node (lf 778333) (lf 127554489745446) (lf 778333) (lf 778333)) (lf 3457359)) (node (node (lf 11068532865974057410602) (lf 9150404811357684154414) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 1044953874766045320) (lf 1157560360137310318) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 131957301805228) (lf 134153572876356) (lf 131957301805228) (lf 131957301805228)) (lf 8043492064049366286352)))) (node (node (node (node (lf 1122313) (lf 7822347307946563190800) (lf 1122313) (lf 1122313)) (node (lf 25841409253391) (lf 954858786836348974) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062970472298815684) (lf 91268592222216) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 16040714415) (lf 134156257230956) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013707411) (lf 9371657643955939688476) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740181) (lf 1144024264971616328) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311307530389) (lf 6051207677487115059220) (lf 119311307530389) (lf 119311307530389)) (lf 9445854497302812360888)) (node (node (lf 6107389981) (lf 1144000075715805212) (lf 6107389981) (lf 6107389981)) (node (lf 16711622809) (lf 1157516373229092878) (lf 16711622809) (lf 16711622809)) (node (lf 1007707) (lf 8707745990788493377558) (lf 1007707) (lf 1007707)) (lf 3522833)) (node (node (lf 57727112241189) (lf 783718702461075496) (lf 57727112241189) (lf 57727112241189)) (node (lf 401441) (lf 1157562554597195818) (lf 401441) (lf 401441)) (node (lf 1777873) (lf 9002893906963499352106) (lf 1777873) (lf 1777873)) (lf 3506545))) (node (node (node (lf 1171595) (lf 6198817661073102192664) (lf 1171595) (lf 1171595)) (node (lf 8781505959783715651726) (lf 9372026952319524274228) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1712209) (lf 9224254817156718952456) (lf 1712209) (lf 1712209)) (node (lf 9445818463007429755056) (lf 9076897078030818508882) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 117108257235091) (lf 7895990175650529263644) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857885867424759972) (lf 9150566958536455831630) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834291348) (lf 9002776801278559600660) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16846110906)) (node (node (lf 6375596047) (lf 8043564129339985739806) (lf 6375596047) (lf 6375596047)) (node (lf 855787295844221098) (lf 10805739540) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 8389369885) (lf 9003074039953478221846) (lf 8389369885) (lf 8389369885)) (lf 3506473)) (node (node (lf 128104447402121) (lf 7896134297435675148328) (lf 128104447402121) (lf 128104447402121)) (node (lf 2105521) (lf 1157559257807093828) (lf 2105521) (lf 2105521)) (node (lf 62129453998121) (lf 9224434979833511772202) (lf 62129453998121) (lf 62129453998121)) (lf 3359103))) (node (node (node (lf 112161730035850) (lf 783709906368053272) (lf 112161730035850) (lf 112161730035850)) (node (lf 16174686383) (lf 1080963974449463350) (lf 16174686383) (lf 16174686383)) (node (lf 16174948553) (lf 82472901722126) (lf 16174948553) (lf 16174948553)) (lf 2023543)) (node (node (lf 47832447000599) (lf 7379535384781250838556) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669491) (lf 9372026971011221946454) (lf 135802102669491) (lf 135802102669491)) (node (lf 999917878962176150) (lf 9076743921558627172372) (lf 999917878962176150) (lf 999917878962176150)) (lf 115457138711704186097745982)) (node (node (lf 270365) (lf 9150422816960100646942) (lf 270365) (lf 270365)) (node (lf 12685058221) (lf 1062938032812687382) (lf 12685058221) (lf 12685058221)) (node (lf 6375989279) (lf 8781596025174830497828) (lf 6375989279) (lf 6375989279)) (lf 3473729)) (node (node (lf 3892690987) (lf 8043618180232095678508) (lf 3892690987) (lf 3892690987)) (node (lf 12101532535098593321028) (lf 1157552661676752978) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1941613) (lf 8707809056576439468082) (lf 1941613) (lf 1941613)) (lf 5829873768000938803216))) (node (node (node (lf 927837191354310794) (lf 9371909843336049639448) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 837769598330101906) (lf 981886981670387770) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 1744981) (lf 8707745986390446866446) (lf 1744981) (lf 1744981)) (lf 17114783927)) (node (node (lf 963870386419851410) (lf 8043708243428550230044) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8120639543) (lf 1157532865501102088) (lf 8120639543) (lf 8120639543)) (node (lf 14564384981) (lf 6567806584643981230102) (lf 14564384981) (lf 14564384981)) (lf 2105599)) (node (node (lf 11544101029) (lf 8855392005370522796062) (lf 11544101029) (lf 11544101029)) (node (lf 12819325103) (lf 17248337958) (lf 12819325103) (lf 12819325103)) (node (lf 761945) (lf 135251071254566) (lf 761945) (lf 761945)) (lf 3473749)) (node (node (lf 103915460059301) (lf 9150422825756193669166) (lf 103915460059301) (lf 103915460059301)) (node (lf 737356) (lf 1126035157578367094) (lf 737356) (lf 737356)) (node (lf 69826572574799) (lf 8707809066472044118084) (lf 69826572574799) (lf 69826572574799)) (lf 7379481334988652527632)))) (node (node (node (node (lf 40133852274697) (lf 954842294161932304) (lf 40133852274697) (lf 40133852274697)) (node (lf 61026049777679) (lf 9371909855430677545006) (lf 61026049777679) (lf 61026049777679)) (node (lf 6375989263) (lf 9002776794681489833992) (lf 6375989263) (lf 6375989263)) (node (lf 62129856946281) (lf 135255903092846) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161436819) (lf 7822176177757792567324) (lf 14161436819) (lf 14161436819)) (node (lf 134702859460787) (lf 9371927886321861476428) (lf 134702859460787) (lf 134702859460787)) (node (lf 134704470319301) (lf 8707538824106122330132) (lf 134704470319301) (lf 134704470319301)) (lf 2056315)) (node (node (lf 6040272926) (lf 7379454321087469649950) (lf 6040272926) (lf 6040272926)) (node (lf 3959840811) (lf 10805690382) (lf 3959840811) (lf 3959840811)) (node (lf 1126021967399051474) (lf 129752439291926) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3490073)) (node (node (lf 57727112224777) (lf 7896026211044618059816) (lf 57727112224777) (lf 57727112224777)) (node (lf 1564857) (lf 17248436274) (lf 1564857) (lf 1564857)) (node (lf 1712289) (lf 127554758180906) (lf 1712289) (lf 1712289)) (lf 3424633))) (node (node (node (lf 11611021451) (lf 7600770210677578252312) (lf 11611021451) (lf 11611021451)) (node (lf 3288719401) (lf 9371864823832450269238) (lf 3288719401) (lf 3288719401)) (node (lf 5436465169) (lf 130851011411976) (lf 5436465169) (lf 5436465169)) (lf 66528305913909)) (node (node (lf 99516339658901) (lf 9371729701549977747484) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857885867424645268) (lf 1080977168588996686) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65427317907539) (lf 7748515297854340235284) (lf 65427317907539) (lf 65427317907539)) (lf 68727329366077)) (node (node (lf 52231030431767) (lf 7379517371482252951582) (lf 52231030431767) (lf 52231030431767)) (node (lf 4094124085) (lf 1157540562887917588) (lf 4094124085) (lf 4094124085)) (node (lf 14832804045) (lf 97867541135396) (lf 14832804045) (lf 14832804045)) (lf 3359023)) (node (node (lf 128104447385737) (lf 9371873823335123632168) (lf 128104447385737) (lf 128104447385737)) (node (lf 5100863557) (lf 17248878696) (lf 5100863557) (lf 5100863557)) (node (lf 61579698176040) (lf 8707746006181656166450) (lf 61579698176040) (lf 61579698176040)) (lf 3473791))) (node (node (node (lf 43432789811215) (lf 7896026202248525037592) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879653521) (lf 8043681238323460374586) (lf 11879653521) (lf 11879653521)) (node (lf 50033618231379) (lf 8781388847497343172622) (lf 50033618231379) (lf 50033618231379)) (lf 69826975031351)) (node (node (lf 87421443301523) (lf 9150422815860589019164) (lf 87421443301523) (lf 87421443301523)) (node (lf 135802505322675) (lf 9372063014101892137072) (lf 135802505322675) (lf 135802505322675)) (node (lf 1108007568553951382) (lf 9003083046053221351444) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 140204578889919)) (node (node (lf 1319069) (lf 8043681222930297585694) (lf 1319069) (lf 1319069)) (node (lf 1564735) (lf 1125988427595989014) (lf 1564735) (lf 1564735)) (node (lf 17114587355) (lf 7231925408891845099558) (lf 17114587355) (lf 17114587355)) (lf 3375433)) (node (node (lf 95669055742090) (lf 963864886579478572) (lf 95669055742090) (lf 95669055742090)) (node (lf 128107132035269) (lf 1157559260223012968) (lf 128107132035269) (lf 128107132035269)) (node (lf 68726792233005) (lf 9224317890641246437426) (lf 68726792233005) (lf 68726792233005)) (lf 8043483056850111528976))) (node (node (node (lf 10035389081661512728584) (lf 1143997876692549656) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 102266796662930) (lf 1144016568390221882) (lf 102266796662930) (lf 102266796662930)) (node (lf 51132995624981) (lf 115458251046926) (lf 51132995624981) (lf 51132995624981)) (lf 2039929)) (node (node (lf 84628054252200188107210760) (lf 8043735265026314502172) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 3825541145) (lf 1157552656710696968) (lf 3825541145) (lf 3825541145)) (node (lf 14564368585) (lf 8560054944608236683286) (lf 14564368585) (lf 14564368585)) (lf 3449251)) (node (node (lf 30239724216359) (lf 9371909846634584522782) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819292319) (lf 1157555957258895398) (lf 12819292319) (lf 12819292319)) (node (lf 1056849) (lf 9002956955159259398182) (lf 1056849) (lf 1056849)) (lf 3375457)) (node (node (lf 15906218155) (lf 8855337970971087274030) (lf 15906218155) (lf 15906218155)) (node (lf 7315529805) (lf 78074452492296) (lf 7315529805) (lf 7315529805)) (node (lf 69276749652046) (lf 9003083072441500418116) (lf 69276749652046) (lf 69276749652046)) (lf 7379517363785671557136))))) (node (node (node (node (node (lf 122889) (lf 7600959357463881646096) (lf 122889) (lf 122889)) (node (lf 130304812884133) (lf 8043708253324154880046) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323589) (lf 9002677715489687502856) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175194319) (lf 135254024044626) (lf 16175194319) (lf 16175194319))) (node (node (lf 11879456911) (lf 7600770212876601507868) (lf 11879456911) (lf 11879456911)) (node (lf 64324987412517) (lf 7896161336625625464904) (lf 64324987412517) (lf 64324987412517)) (node (lf 51132995510293) (lf 135249460641806) (lf 51132995510293) (lf 51132995510293)) (lf 113643749955258445950812216)) (node (node (lf 101715094446217) (lf 9371909845535072895004) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416639129) (lf 1107974028146950152) (lf 12416639129) (lf 12416639129)) (node (lf 16711884953) (lf 97866601611286) (lf 16711884953) (lf 16711884953)) (lf 3383707)) (node (node (lf 100617059377319) (lf 1080950780309930014) (lf 100617059377319) (lf 100617059377319)) (node (lf 516157) (lf 11409825834) (lf 516157) (lf 516157)) (node (lf 1827025) (lf 8707664936990316838954) (lf 1827025) (lf 1827025)) (lf 3514795))) (node (node (node (lf 110512261177481) (lf 5829873772398985314328) (lf 110512261177481) (lf 110512261177481)) (node (lf 96218744414351) (lf 1144009971320455214) (lf 96218744414351) (lf 96218744414351)) (node (lf 131406606491791) (lf 107761266884616) (lf 131406606491791) (lf 131406606491791)) (node (lf 132507192107217) (lf 8707908153360427843666) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 46732801155093) (lf 6862963500321660567580) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702591025317) (lf 8855392031758801862734) (lf 134702591025317) (lf 134702591025317)) (node (lf 134705007206597) (lf 7748380189865518874644) (lf 134705007206597) (lf 134705007206597)) (lf 69277555056730)) (node (node (lf 12684861589) (lf 8855193846986918133790) (lf 12684861589) (lf 12684861589)) (node (lf 103916399648939) (lf 1157555955648282638) (lf 103916399648939) (lf 103916399648939)) (node (lf 6241869901) (lf 8560235088593331830806) (lf 6241869901) (lf 6241869901)) (lf 3490077)) (node (node (lf 89464347826477860678565896) (lf 7600959370658021179432) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1548465) (lf 1157562555134066738) (lf 1548465) (lf 1548465)) (node (lf 2023663) (lf 137450362978346) (lf 2023663) (lf 2023663)) (lf 3375485))) (node (node (node (lf 11611119761) (lf 6715371531134182948888) (lf 11611119761) (lf 11611119761)) (node (lf 7583703085) (lf 9371873831031705026614) (lf 7583703085) (lf 7583703085)) (node (lf 7583965201) (lf 8781596009781667708936) (lf 7583965201) (lf 7583965201)) (lf 68177573347380)) (node (node (lf 954862087250813074) (lf 7379517370382741323804) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 65424633258023) (lf 963886876812034132) (lf 65424633258023) (lf 65424633258023)) (node (lf 12618104422856315822102) (lf 127553281785876) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 114852675792886373586534460)) (node (node (lf 855771900802154638) (lf 9371765731446508404766) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 8389107765) (lf 1157516373765963798) (lf 8389107765) (lf 8389107765)) (node (lf 6376087631) (lf 127554355527716) (lf 6376087631) (lf 6376087631)) (lf 3424567)) (node (node (lf 8560118005452542083208) (lf 8855401018067335692328) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 116561924391109) (lf 16375881844) (lf 116561924391109) (lf 116561924391109)) (node (lf 16712016041) (lf 127555295051826) (lf 16712016041) (lf 16712016041)) (lf 6420151563962208682000))) (node (node (node (lf 87420906365067) (lf 7896107267041817853976) (lf 87420906365067) (lf 87420906365067)) (node (lf 3624304691) (lf 8855364999165921312826) (lf 3624304691) (lf 3624304691)) (node (lf 118211795902611) (lf 7748398200965493506062) (lf 118211795902611) (lf 118211795902611)) (lf 17114800375)) (node (node (lf 100615985488019) (lf 8855337961075482624028) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968320663) (lf 141303082745889) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401625) (lf 8781388851895389683734) (lf 5973401625) (lf 5973401625)) (lf 9445881521099197104318)) (node (node (lf 28590255439909) (lf 7822347315643144585246) (lf 28590255439909) (lf 28590255439909)) (node (lf 4228309039) (lf 1157552658589745188) (lf 4228309039) (lf 4228309039)) (node (lf 17114587343) (lf 7748515307749944885286) (lf 17114587343) (lf 17114587343)) (lf 3391821)) (node (node (lf 59926403964965) (lf 7379517380278345973806) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035209) (lf 1157560360003092588) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507057627309) (lf 127556503011396) (lf 132507057627309) (lf 132507057627309)) (lf 6862900443329807499280)))) (node (node (node (node (lf 319503) (lf 8855337954478412857360) (lf 319503) (lf 319503)) (node (lf 1433647) (lf 9371873826633658515502) (lf 1433647) (lf 1433647)) (node (lf 14832738501) (lf 8707538817509052563464) (lf 14832738501) (lf 14832738501)) (node (lf 132507191861423) (lf 135255500439656) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 114910844559497) (lf 8855148809891132719132) (lf 114910844559497) (lf 114910844559497)) (node (lf 93091568025198314593337364) (lf 1080973870054113352) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400518164) (lf 8781596013080202592270) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 136905775554777)) (node (node (lf 7969822190145161560200) (lf 9371927859933582409756) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16711622837) (lf 738678859104550926) (lf 16711622837) (lf 16711622837)) (node (lf 8255135827) (lf 107762206408726) (lf 8255135827) (lf 8255135827)) (lf 3440913)) (node (node (lf 100067236446375) (lf 7379481348182792060968) (lf 100067236446375) (lf 100067236446375)) (node (lf 499761) (lf 1157554858015686698) (lf 499761) (lf 499761)) (node (lf 1810641) (lf 7748515309948968140842) (lf 1810641) (lf 1810641)) (lf 3441009))) (node (node (node (lf 109962438246537) (lf 7895909108658213191704) (lf 109962438246537) (lf 109962438246537)) (node (lf 131404458745999) (lf 8855364995867386429492) (lf 131404458745999) (lf 131404458745999)) (node (lf 1071978771065200782) (lf 8781532959386884407304) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 9445818464107210014928) (lf 9076861049233799479378) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 46182978256917) (lf 6715398554930970476572) (lf 46182978256917) (lf 46182978256917)) (node (lf 134702859460757) (lf 963883578277150798) (lf 134702859460757) (lf 134702859460757)) (node (lf 9003002018649834406036) (lf 93468420816916) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17047707866)) (node (node (lf 4228112407) (lf 7379481342685233922078) (lf 4228112407) (lf 4228112407)) (node (lf 138001528610995) (lf 1157507577538592788) (lf 138001528610995) (lf 138001528610995)) (node (lf 6241820701) (lf 9224317875248083648534) (lf 6241820701) (lf 6241820701)) (lf 3408169)) (node (node (lf 128104447402149) (lf 9371846801737359360040) (lf 128104447402149) (lf 128104447402149)) (node (lf 1515681) (lf 17248583748) (lf 1515681) (lf 1515681)) (node (lf 1908841) (lf 9002956957358282653738) (lf 1908841) (lf 1908841)) (lf 3473789))) (node (node (node (lf 94568470151306) (lf 6715398552731947221016) (lf 94568470151306) (lf 94568470151306)) (node (lf 11879702701) (lf 9371900852629469298742) (lf 11879702701) (lf 11879702701)) (node (lf 14027432137) (lf 9003083039456151584776) (lf 14027432137) (lf 14027432137)) (lf 136355885252788)) (node (node (lf 2080579607) (lf 8855256896282189807644) (lf 2080579607) (lf 2080579607)) (node (lf 93696104730989123407757334) (lf 1144030862041382996) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 122609976631447) (lf 135249863294996) (lf 122609976631447) (lf 122609976631447)) (lf 69826975227967)) (node (node (lf 8191210140627843072142) (lf 7896044219945569435678) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12685107381) (lf 17248206870) (lf 12685107381) (lf 12685107381)) (node (lf 8523604055) (lf 135250937036836) (lf 8523604055) (lf 8523604055)) (lf 3375425)) (node (node (lf 32438747504683) (lf 9372026945722454507560) (lf 32438747504683) (lf 32438747504683)) (node (lf 1646665) (lf 16778535034) (lf 1646665) (lf 1646665)) (node (lf 132506789159081) (lf 135251876560946) (lf 132506789159081) (lf 132506789159081)) (lf 7822104113566684741648))) (node (node (node (lf 927828394321764490) (lf 7896134288639582126104) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 100617462112403) (lf 8043744288718243676218) (lf 100617462112403) (lf 100617462112403)) (node (lf 117661972979858) (lf 107761669537806) (lf 117661972979858) (lf 117661972979858)) (lf 16712130743)) (node (node (lf 963857191877664914) (lf 9371864809538799108124) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 9076653869361651826838) (lf 1157506477221642248) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901705) (lf 91269531746326) (lf 8120901705) (lf 8120901705)) (lf 1056893)) (node (node (lf 3490021413) (lf 9371873817837565493278) (lf 3490021413) (lf 3490021413)) (node (lf 8523341871) (lf 11140382753) (lf 8523341871) (lf 8523341871)) (node (lf 778329) (lf 129753513033766) (lf 778329) (lf 778329)) (lf 3375445)) (node (node (lf 11068532865974057410596) (lf 7600896323561772761134) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 8560262142083443753096) (lf 1126030759531855982) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906472108) (lf 135253084520516) (lf 15906472108) (lf 15906472108)) (lf 7379454313390888255504)))) (node (node (node (node (lf 1677860873) (lf 8043708236831480463376) (lf 1677860873) (lf 1677860873)) (node (lf 61026049810471) (lf 9371900848231422787630) (lf 61026049810471) (lf 61026049810471)) (node (lf 1695823) (lf 7748380183268449107976) (lf 1695823) (lf 1695823)) (node (lf 140203773255855) (lf 135255768875116) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14161191059) (lf 6715371533333206204444) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025331) (lf 9371873843126332932172) (lf 134702591025331) (lf 134702591025331)) (node (lf 121510330785989) (lf 7231799298206673846292) (lf 121510330785989) (lf 121510330785989)) (lf 9445854497302812229816)) (node (node (lf 6107389983) (lf 6420223629252828135454) (lf 6107389983) (lf 6107389983)) (node (lf 1531963) (lf 1157518572252381198) (lf 1531963) (lf 1531963)) (node (lf 138003542139091) (lf 9076680872263355498518) (lf 138003542139091) (lf 138003542139091)) (lf 3408153)) (node (node (lf 26940786663433) (lf 9371729708147047514152) (lf 26940786663433) (lf 26940786663433)) (node (lf 1056817) (lf 1157532868319674418) (lf 1056817) (lf 1056817)) (node (lf 2105561) (lf 9076680883258471776298) (lf 2105561) (lf 2105561)) (lf 3539313))) (node (node (node (lf 1400971) (lf 6420178589958019465240) (lf 1400971) (lf 1400971)) (node (lf 8781505959783715618958) (lf 1144013269855338548) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436465229) (lf 115457848393736) (lf 5436465229) (lf 5436465229)) (node (lf 2007157) (lf 9224471044914414518380) (lf 2007157) (lf 2007157))) (node (node (lf 99516339626131) (lf 8043564128240474112028) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424759956) (lf 981897976786665550) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 7231925398996240449556) (lf 1761367) (lf 1761367)) (lf 139654822838458)) (node (node (lf 6375858207) (lf 6862999530218191224862) (lf 6375858207) (lf 6375858207)) (node (lf 9224227824150620029098) (lf 9933168660) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853205) (lf 91270471270436) (lf 14832853205) (lf 14832853205)) (lf 3522857)) (node (node (lf 97318121808009) (lf 8855364989270316662824) (lf 97318121808009) (lf 97318121808009)) (node (lf 2105505) (lf 14094180434) (lf 2105505) (lf 2105505)) (node (lf 66527500509225) (lf 107764085456946) (lf 66527500509225) (lf 66527500509225)) (lf 3383707))) (node (node (node (lf 112161730035856) (lf 7379517368183718068248) (lf 112161730035856) (lf 112161730035856)) (node (lf 11879686313) (lf 9372026953419035902006) (lf 11879686313) (lf 11879686313)) (node (lf 14027399313) (lf 7748308128972945932302) (lf 14027399313) (lf 14027399313)) (lf 69827109511255)) (node (node (lf 5838725143) (lf 7822257242551085383708) (lf 5838725143) (lf 5838725143)) (node (lf 101717107859607) (lf 1144031961553010774) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571222) (lf 8707908119275567382548) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 115457138711701987074490430)) (node (node (lf 270361) (lf 837756400431480862) (lf 270361) (lf 270361)) (node (lf 12685058205) (lf 1071945232067444758) (lf 12685058205) (lf 12685058205)) (node (lf 8523603999) (lf 7231889380094826070054) (lf 8523603999) (lf 8523603999)) (lf 3506497)) (node (node (lf 102816082665643) (lf 9371864818334892130348) (lf 102816082665643) (lf 102816082665643)) (node (lf 12101460473106039078920) (lf 1157555960211685458) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 68727060930637) (lf 8781596032871411892274) (lf 68727060930637) (lf 68727060930637)) (lf 6862891436130552741904))) (node (node (node (lf 1187857) (lf 1080947481775046680) (lf 1187857) (lf 1187857)) (node (lf 102266796671155) (lf 9371927876426256826426) (lf 102266796671155) (lf 102266796671155)) (node (lf 48933972369477) (lf 8781532962685419290638) (lf 48933972369477) (lf 48933972369477)) (lf 140204310192311)) (node (node (lf 1253401) (lf 8855364982673246896156) (lf 1253401) (lf 1253401)) (node (lf 3825639465) (lf 10805641224) (lf 3825639465) (lf 3825639465)) (node (lf 14564384969) (lf 7231889371298733047830) (lf 14564384969) (lf 14564384969)) (lf 2105593)) (node (node (lf 12080971941) (lf 954849990743326750) (lf 12080971941) (lf 12080971941)) (node (lf 12819325087) (lf 945847192018108454) (lf 12819325087) (lf 12819325087)) (node (lf 761937) (lf 137450094542886) (lf 761937) (lf 761937)) (lf 3490133)) (node (node (lf 11611234469) (lf 837765196524503086) (lf 11611234469) (lf 11611234469)) (node (lf 737358) (lf 1157562559697469558) (lf 737358) (lf 737358)) (node (lf 69826572574767) (lf 9076743947946906239044) (lf 69826572574767) (lf 69826572574767)) (lf 7822203192758487072784)))) (node (node (node (node (lf 40134926016521) (lf 9371900831738748370960) (lf 40134926016521) (lf 40134926016521)) (node (lf 91276186993368266130636814) (lf 9371927869829187059758) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7449731087) (lf 7231925392399170682888) (lf 7449731087) (lf 7449731087)) (node (lf 111225898279995991998988336) (lf 137454926381166) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 945853788350218387) (lf 7895963154052764991516) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 99517816152213) (lf 9372026965513663807564) (lf 99517816152213) (lf 99517816152213)) (node (lf 117112149942421) (lf 6125057704176870785044) (lf 117112149942421) (lf 117112149942421)) (lf 69827377979483)) (node (node (lf 1286173) (lf 7600815249972386922526) (lf 1286173) (lf 1286173)) (node (lf 67623924949035) (lf 9530515470) (lf 67623924949035) (lf 67623924949035)) (node (lf 137453853442267) (lf 130851950936086) (lf 137453853442267) (lf 137453853442267)) (lf 3522841)) (node (node (lf 57727649128457) (lf 8855256902879259574312) (lf 57727649128457) (lf 57727649128457)) (node (lf 1564849) (lf 1157552659529269298) (lf 1564849) (lf 1564849)) (node (lf 9445732885817342951584) (lf 129753781469226) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3449251))) (node (node (node (lf 13758505099) (lf 7822131139562495524888) (lf 13758505099) (lf 13758505099)) (node (lf 3288719377) (lf 7822347328837284118582) (lf 3288719377) (lf 3288719377)) (node (lf 7583965261) (lf 134149546344456) (lf 7583965261) (lf 7583965261)) (lf 68727329169461)) (node (node (lf 117108525703317) (lf 6862999529118679597084) (lf 117108525703317) (lf 117108525703317)) (node (lf 1499191) (lf 9372062995410194464846) (lf 1499191) (lf 1499191)) (node (lf 52232641470487) (lf 8560172037099036901396) (lf 52232641470487) (lf 52232641470487)) (lf 114852675792889672658419804)) (node (node (lf 52231030431759) (lf 7600878300367170224158) (lf 52231030431759) (lf 52231030431759)) (node (lf 4094124077) (lf 1157552657516003348) (lf 4094124077) (lf 4094124077)) (node (lf 14832803997) (lf 7748434241857140441124) (lf 14832803997) (lf 14832803997)) (lf 3457327)) (node (node (lf 128104984289417) (lf 7896161319033439420456) (lf 128104984289417) (lf 128104984289417)) (node (lf 5637734469) (lf 15839010924) (lf 5637734469) (lf 5637734469)) (node (lf 65977744687144) (lf 8781532982476628590642) (lf 65977744687144) (lf 65977744687144)) (lf 3506559))) (node (node (node (lf 43433863553039) (lf 819738703387082776) (lf 43433863553039) (lf 43433863553039)) (node (lf 16174686377) (lf 8043699252721969889338) (lf 16174686377) (lf 16174686377)) (node (lf 5772050515) (lf 91268994875406) (lf 5772050515) (lf 5772050515)) (lf 69277286588502)) (node (node (lf 100615582834835) (lf 837755300919853084) (lf 100615582834835) (lf 100615582834835)) (node (lf 100617327796375) (lf 1144046255204171888) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777753) (lf 6125057705276382412822) (lf 1777753) (lf 1777753)) (lf 140204578824415)) (node (node (lf 1319065) (lf 8855337962174994251806) (lf 1319065) (lf 1319065)) (node (lf 4228341815) (lf 1157532867380150308) (lf 4228341815) (lf 4228341815)) (node (lf 14967070879) (lf 97867675353126) (lf 14967070879) (lf 14967070879)) (lf 3408201)) (node (node (lf 102266125508746) (lf 981879285088993324) (lf 102266125508746) (lf 102266125508746)) (node (lf 114912455598217) (lf 1126027460996972648) (lf 114912455598217) (lf 114912455598217)) (node (lf 68177238007884) (lf 9224434984231558283314) (lf 68177238007884) (lf 68177238007884)) (lf 8855139796094808195088))) (node (node (node (lf 10035389090458612408334) (lf 6346391615862070296604) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 1482805) (lf 9371864833728054919240) (lf 1482805) (lf 1482805)) (node (lf 64327135158341) (lf 127552879132686) (lf 64327135158341) (lf 64327135158341)) (lf 66528440393833)) (node (node (lf 84628054252200188107194376) (lf 8855392004271011168284) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8120639529) (lf 1157554855733985288) (lf 8120639529) (lf 8120639529)) (node (lf 16711885013) (lf 8707628897198181531670) (lf 16711885013) (lf 16711885013)) (lf 3482023)) (node (node (lf 3154452519) (lf 8855419026968287068190) (lf 3154452519) (lf 3154452519)) (node (lf 17114325175) (lf 1157559255793827878) (lf 17114325175) (lf 17114325175)) (node (lf 663585) (lf 9003083055948826001446) (lf 663585) (lf 663585)) (lf 3408225)) (node (node (lf 11879686309) (lf 900815591307804718) (lf 11879686309) (lf 11879686309)) (node (lf 6241755205) (lf 9002650693891923230728) (lf 6241755205) (lf 6241755205)) (node (lf 69276749652014) (lf 127557442535506) (lf 69276749652014) (lf 69276749652014)) (lf 7822239221555506102288))))) (node (node (node (node (node (lf 188425) (lf 7822320286348798918672) (lf 188425) (lf 188425)) (node (lf 15906218149) (lf 8855364992568851546158) (lf 15906218149) (lf 15906218149)) (node (lf 14027432133) (lf 82472499068936) (lf 14027432133) (lf 14027432133)) (node (lf 16175194287) (lf 137453047332946) (lf 16175194287) (lf 16175194287))) (node (node (lf 97316511015049) (lf 7822131141761518780444) (lf 97316511015049) (lf 97316511015049)) (node (lf 64324987412501) (lf 954873080487510088) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327672045589) (lf 137448483930126) (lf 64327672045589) (lf 64327672045589)) (lf 113643749955258445145505848)) (node (node (lf 6789122479188201341064) (lf 8855419025868775440412) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711622839) (lf 1125988426656464904) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 8707664925995200561174) (lf 1794139) (lf 1794139)) (lf 3424519)) (node (node (lf 11745435815) (lf 9372026940224896368670) (lf 11745435815) (lf 11745435815)) (node (lf 516153) (lf 11409563690) (lf 516153) (lf 516153)) (node (lf 2105567) (lf 9002812842170206535722) (lf 2105567) (lf 2105567)) (lf 3539297))) (node (node (node (lf 110512261243017) (lf 6715317487938654404632) (lf 110512261243017) (lf 110512261243017)) (node (lf 131403384971407) (lf 9371765743541136310324) (lf 131403384971407) (lf 131403384971407)) (node (lf 130856783577295) (lf 7748515291257270468616) (lf 130856783577295) (lf 130856783577295)) (node (lf 132507192107185) (lf 8781695129655400267858) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 46732801187861) (lf 7895981168451274506268) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025301) (lf 8043744299713359953998) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470204565) (lf 8781397857995132813332) (lf 134704470204565) (lf 134704470204565)) (lf 68177976049722)) (node (node (lf 990895282853224596) (lf 756691607138664478) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 138001394393267) (lf 1157559254183215118) (lf 138001394393267) (lf 138001394393267)) (node (lf 8389369947) (lf 8781596017478249103382) (lf 8389369947) (lf 8389369947)) (lf 3359007)) (node (node (lf 97318121824421) (lf 7896107275837910876200) (lf 97318121824421) (lf 97318121824421)) (node (lf 1548449) (lf 13153894433) (lf 1548449) (lf 1548449)) (node (lf 1958055) (lf 8560235099588448108586) (lf 1958055) (lf 1958055)) (lf 3391869))) (node (node (node (lf 13758603409) (lf 7895963151853741735960) (lf 13758603409) (lf 13758603409)) (node (lf 3288670225) (lf 7896161326730020814902) (lf 3288670225) (lf 3288670225)) (node (lf 14027448525) (lf 9002956938666584981512) (lf 14027448525) (lf 14027448525)) (lf 136905641074869)) (node (node (lf 954862087519248530) (lf 7822239228152575868956) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 65424633258007) (lf 9371909876321398472788) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804250415315) (lf 129752305074196) (lf 135804250415315) (lf 135804250415315)) (lf 2089087)) (node (node (lf 999887088878010510) (lf 7379535385880762466334) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 4094009373) (lf 10066599958) (lf 4094009373) (lf 4094009373)) (node (lf 8523604059) (lf 129753378816036) (lf 8523604059) (lf 8523604059)) (lf 3473719)) (node (node (lf 8560118009301034123400) (lf 963862687556223016) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 13691846853) (lf 17248977012) (lf 13691846853) (lf 13691846853)) (node (lf 15638012073) (lf 129754318340146) (lf 15638012073) (lf 15638012073)) (lf 6715299469142098378768))) (node (node (node (lf 96217938927759) (lf 8855337958876459368472) (lf 96217938927759) (lf 96217938927759)) (node (lf 3892740147) (lf 927843786141843514) (lf 3892740147) (lf 3892740147)) (node (lf 120410819158163) (lf 7231925395697705566222) (lf 120410819158163) (lf 120410819158163)) (lf 140204444672215)) (node (node (lf 118208171532435) (lf 900805695703154716) (lf 118208171532435) (lf 118208171532435)) (node (lf 7010591510958326464662) (lf 141303619682337) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973385289) (lf 9002749780780306956310) (lf 5973385289) (lf 5973385289)) (lf 9445881518900173848766)) (node (node (lf 28590255439909) (lf 8043708244528061857822) (lf 28590255439909) (lf 28590255439909)) (node (lf 4228309023) (lf 1157554857613033508) (lf 4228309023) (lf 4228309023)) (node (lf 14966972575) (lf 9002893904764476096550) (lf 14966972575) (lf 14966972575)) (lf 3457357)) (node (node (lf 59927477723179) (lf 7822239238048180518958) (lf 59927477723179) (lf 59927477723179)) (node (lf 1044953874766045380) (lf 1126029660020228204) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 16108069068) (lf 129755526299716) (lf 16108069068) (lf 16108069068)) (lf 7379409277394614468624)))) (node (node (node (node (lf 319511) (lf 900799098633388048) (lf 319511) (lf 319511)) (node (lf 61026184060971) (lf 7896161322331974303790) (lf 61026184060971) (lf 61026184060971)) (node (lf 15906480325) (lf 8781325793804024987656) (lf 15906480325) (lf 15906480325)) (node (lf 17114718415) (lf 137454523727976) (lf 17114718415) (lf 17114718415))) (node (node (lf 7674638256168252850312) (lf 9150296715071022415900) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 93091568025198314593222676) (lf 9372026963314640552008) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311307530437) (lf 9002956941965119864846) (lf 119311307530437) (lf 119311307530437)) (lf 136905641238745)) (node (node (lf 3959676957) (lf 1080949680798302236) (lf 3959676957) (lf 3959676957)) (node (lf 12416524441) (lf 1157515273717448718) (lf 12416524441) (lf 12416524441)) (node (lf 745555) (lf 7748515298953851863062) (lf 745555) (lf 745555)) (lf 3457297)) (node (node (lf 1384489) (lf 7822203205952626606120) (lf 1384489) (lf 1384489)) (node (lf 466993) (lf 1157555957527330858) (lf 466993) (lf 466993)) (node (lf 2105565) (lf 8560172049193664806954) (lf 2105565) (lf 2105565)) (lf 3457393))) (node (node (node (lf 109962438312073) (lf 8043483061248158040088) (lf 109962438312073) (lf 109962438312073)) (node (lf 7010555477762724118670) (lf 9150539922645040398388) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071978771065200782) (lf 9002893888271801679880) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 9445818464107209818288) (lf 9224435001823744327762) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 86321931657363) (lf 6862972507520915324956) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702322458773) (lf 9371909873022863589454) (lf 134702322458773) (lf 134702322458773)) (node (lf 9002984002601856041108) (lf 7748398204264028389396) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17047707834)) (node (node (lf 6375596055) (lf 7600842271570151194654) (lf 6375596055) (lf 6375596055)) (node (lf 138001528610987) (lf 1157515274120101908) (lf 138001528610987) (lf 138001528610987)) (node (lf 8389369933) (lf 8707908120375079010326) (lf 8389369933) (lf 8389369933)) (lf 3424553)) (node (node (lf 97318121824393) (lf 9371864816135868874792) (lf 97318121824393) (lf 97318121824393)) (node (lf 2105529) (lf 1157552660737228868) (lf 2105529) (lf 2105529)) (node (lf 66528037642313) (lf 9076743933653255077930) (lf 66528037642313) (lf 66528037642313)) (lf 3506557))) (node (node (node (lf 112160656195722) (lf 7600842268271616311320) (lf 112160656195722) (lf 112160656195722)) (node (lf 11879702697) (lf 9371909859828724056118) (lf 11879702697) (lf 11879702697)) (node (lf 16174948557) (lf 81373390077966) (lf 16174948557) (lf 16174948557)) (lf 16443408564)) (node (node (lf 30238650343447) (lf 819740902410338332) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107957927) (lf 9371927891819419615318) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116164759) (lf 137448886583316) (lf 135804116164759) (lf 135804116164759)) (lf 115457138711704186634747966)) (node (node (lf 1318945) (lf 8043618172535514284062) (lf 1318945) (lf 1318945)) (node (lf 12685107373) (lf 1044923634303172630) (lf 12685107373) (lf 12685107373)) (node (lf 6376054815) (lf 137449960325156) (lf 6376054815) (lf 6376054815)) (lf 3408193)) (node (node (lf 3087368235) (lf 1144006672785571880) (lf 3087368235) (lf 3087368235)) (node (lf 57730333745221) (lf 17249026170) (lf 57730333745221) (lf 57730333745221)) (node (lf 136904835670185) (lf 137450899849266) (lf 136904835670185) (lf 136904835670185)) (lf 7895891089861657165840))) (node (node (node (lf 927837190414786698) (lf 7896161310237346398232) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 102816485367955) (lf 8855419042361449857082) (lf 102816485367955) (lf 102816485367955)) (node (lf 119860996235410) (lf 7748515294555805351950) (lf 119860996235410) (lf 119860996235410)) (lf 136905775308983)) (node (node (lf 963870386017198226) (lf 7822347314543632957468) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 3825655849) (lf 738665108095639560) (lf 3825655849) (lf 3825655849)) (node (lf 5973286937) (lf 7748380190965030502422) (lf 5973286937) (lf 5973286937)) (lf 1056889)) (node (node (lf 99517413531813) (lf 7896161313535881281566) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341855) (lf 11141390374) (lf 8523341855) (lf 8523341855)) (node (lf 778321) (lf 130853024677926) (lf 778321) (lf 778321)) (lf 3391829)) (node (node (lf 97318390292645) (lf 8043618181331607306286) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107553869) (lf 1157562559160598638) (lf 6107553869) (lf 6107553869)) (node (lf 131957301805228) (lf 137452107808836) (lf 131957301805228) (lf 131957301805228)) (lf 7600815242275805528080)))) (node (node (node (node (lf 4899151881) (lf 927820696397660176) (lf 4899151881) (lf 4899151881)) (node (lf 61027123585067) (lf 9150548926545760272430) (lf 61027123585067) (lf 61027123585067)) (node (lf 7449747535) (lf 7231889363602151653384) (lf 7449747535) (lf 7449747535)) (node (lf 1144046262788145326) (lf 137454792163436) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 12013723795) (lf 6862945485923151052828) (lf 12013723795) (lf 12013723795)) (node (lf 103915996995749) (lf 9371900864724097204300) (lf 103915996995749) (lf 103915996995749)) (node (lf 134705007206611) (lf 82473304375316) (lf 134705007206611) (lf 134705007206611)) (lf 9445854497302006923448)) (node (node (lf 3892559900) (lf 6715371534432717832222) (lf 3892559900) (lf 3892559900)) (node (lf 4228341803) (lf 1157522970298957838) (lf 4228341803) (lf 4228341803)) (node (lf 138003676356819) (lf 115458787917846) (lf 138003676356819) (lf 138003676356819)) (lf 3424537)) (node (node (lf 31338833174537) (lf 7379517376979811090472) (lf 31338833174537) (lf 31338833174537)) (node (lf 96718788214909369626001440) (lf 11945787425) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1777825) (lf 9224254835848416624682) (lf 1777825) (lf 1777825)) (lf 3375481))) (node (node (node (lf 11476787339) (lf 6862900447727854010392) (lf 11476787339) (lf 11476787339)) (node (lf 1450033) (lf 8043618185729653817398) (lf 1450033) (lf 1450033)) (node (lf 5436465225) (lf 127552476479496) (lf 5436465225) (lf 5436465225)) (lf 68727597867093)) (node (node (lf 117108525670547) (lf 8855220867485170778140) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002839869819446395028) (lf 9371927887421373104206) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426915254355) (lf 97866467393556) (lf 65426915254355) (lf 65426915254355)) (lf 68727732084845)) (node (node (lf 34636696838159) (lf 8043591150937750011934) (lf 34636696838159) (lf 34636696838159)) (node (lf 1126004373065261234) (lf 17248190484) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14832853197) (lf 9002758795676143108132) (lf 14832853197) (lf 14832853197)) (lf 3391789)) (node (node (lf 101716168319113) (lf 9150512894450206359592) (lf 101716168319113) (lf 101716168319113)) (node (lf 9445588753034933305504) (lf 17248698450) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 65978214719560) (lf 7748515314347014651954) (lf 65978214719560) (lf 65978214719560)) (lf 3408255))) (node (node (node (lf 1171471) (lf 7600878297068635340824) (lf 1171471) (lf 1171471)) (node (lf 11879686289) (lf 9372062982216054931510) (lf 11879686289) (lf 11879686289)) (node (lf 16174948497) (lf 8781325797102559870990) (lf 16174948497) (lf 16174948497)) (lf 69827109511223)) (node (node (lf 47832447049751) (lf 8043618171436002656284) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015642841255) (lf 9372026973210245202010) (lf 105015642841255) (lf 105015642841255)) (node (lf 1108004270019068054) (lf 8781695095570539806740) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 140204578889967)) (node (node (lf 270353) (lf 9371783745845017919518) (lf 270353) (lf 270353)) (node (lf 12684992669) (lf 1157559254720086038) (lf 12684992669) (lf 12684992669)) (node (lf 14967070935) (lf 93469628776486) (lf 14967070935) (lf 14967070935)) (lf 3522881)) (node (node (lf 837765199746654346) (lf 8043708252224643252268) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12101532535098593320968) (lf 1157554862176436328) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 68727060930605) (lf 9002956961756329164850) (lf 68727060930605) (lf 68727060930605)) (lf 7822122127965194256400))) (node (node (node (lf 44531361898505) (lf 9372026936926361485336) (lf 44531361898505) (lf 44531361898505)) (node (lf 100067639189650) (lf 9372026955618059157562) (lf 100067639189650) (lf 100067639189650)) (node (lf 48933972369429) (lf 9076680867865308987406) (lf 48933972369429) (lf 48933972369429)) (lf 16577650871)) (node (node (lf 13745439023113) (lf 927827293467426844) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825639449) (lf 17248092168) (lf 3825639449) (lf 3825639449)) (node (lf 16711885015) (lf 93468555034646) (lf 16711885015) (lf 16711885015)) (lf 2105585)) (node (node (lf 12081004709) (lf 8043744273325080887326) (lf 12081004709) (lf 12081004709)) (node (lf 17114325179) (lf 1157540564095877158) (lf 17114325179) (lf 17114325179)) (node (lf 729169) (lf 8560235097389424853030) (lf 729169) (lf 729169)) (lf 3539285)) (node (node (lf 130303739125925) (lf 9371783754641110941742) (lf 130303739125925) (lf 130303739125925)) (node (lf 1679437) (lf 5460875831733246869512) (lf 1679437) (lf 1679437)) (node (lf 62129856700463) (lf 9224317900536851087428) (lf 62129856700463) (lf 62129856700463)) (lf 8855220860888101011472)))) (node (node (node (node (lf 40134926082057) (lf 1080943083728535568) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318524510375) (lf 1080959576402952238) (lf 97318524510375) (lf 97318524510375)) (node (lf 61029271330831) (lf 97865662087176) (lf 61029271330831) (lf 61029271330831)) (node (lf 111225898279995991730552880) (lf 135256305746036) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1220629) (lf 8043537106642709839900) (lf 1220629) (lf 1220629)) (node (lf 134702322573477) (lf 9372062994310682837068) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704470319253) (lf 90169885884436) (lf 134704470319253) (lf 134704470319253)) (lf 69827377979451)) (node (node (lf 4093878293) (lf 7822176178857304195102) (lf 4093878293) (lf 4093878293)) (node (lf 8254873651) (lf 17248141326) (lf 8254873651) (lf 8254873651)) (node (lf 137453719216338) (lf 134150485868566) (lf 137453719216338) (lf 137453719216338)) (lf 3391773)) (node (node (lf 57728185999369) (lf 819747499480105000) (lf 57728185999369) (lf 57728185999369)) (node (lf 1564833) (lf 1157554858552557618) (lf 1564833) (lf 1564833)) (node (lf 1958121) (lf 130853293113386) (lf 1958121) (lf 1958121)) (lf 3473785))) (node (node (node (lf 11611119755) (lf 8043492068447412797464) (lf 11611119755) (lf 11611119755)) (node (lf 7583703087) (lf 7896134305132256542774) (lf 7583703087) (lf 7583703087)) (node (lf 5436448785) (lf 135249057988616) (lf 5436448785) (lf 5436448785)) (lf 68177774944340)) (node (node (lf 117110136316053) (lf 8043591149838238384156) (lf 117110136316053) (lf 117110136316053)) (node (lf 65424767508531) (lf 1144027563506499662) (lf 65424767508531) (lf 65424767508531)) (node (lf 65426781003799) (lf 9002893894868871446548) (lf 65426781003799) (lf 65426781003799)) (lf 114852675792889672658419772)) (node (node (lf 86441664369572614550765582) (lf 7822239229252087496734) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4094124061) (lf 1157554856539291668) (lf 4094124061) (lf 4094124061)) (node (lf 14832738461) (lf 8560090981101837107236) (lf 14832738461) (lf 14832738461)) (lf 3391797)) (node (node (lf 6789194545579406164104) (lf 8855392010868080934952) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5637767237) (lf 17248911468) (lf 5637767237) (lf 5637767237)) (node (lf 16712081641) (lf 9002893911361545863218) (lf 16712081641) (lf 16712081641)) (lf 3539327))) (node (node (node (lf 5301854223) (lf 9371765728147973521432) (lf 5301854223) (lf 5301854223)) (node (lf 16174686353) (lf 918836586887086138) (lf 16174686353) (lf 16174686353)) (node (lf 6040485971) (lf 7748380186566983991310) (lf 6040485971) (lf 6040485971)) (lf 69277286588470)) (node (node (lf 118207768879251) (lf 9371783744745506291740) (lf 118207768879251) (lf 118207768879251)) (node (lf 135801968418983) (lf 1144050653250683000) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973401685) (lf 6272631657866327261206) (lf 5973401685) (lf 5973401685)) (lf 140204578824383)) (node (node (lf 1319057) (lf 900806795214782494) (lf 1319057) (lf 1319057)) (node (lf 4228341807) (lf 11006148641) (lf 4228341807) (lf 4228341807)) (node (lf 14967038159) (lf 7748434242956652068902) (lf 14967038159) (lf 14967038159)) (lf 3457353)) (node (node (lf 102266259726474) (lf 9372026947921477763116) (lf 102266259726474) (lf 102266259726474)) (node (lf 128107668906181) (lf 1157562558757945448) (lf 128107668906181) (lf 128107668906181)) (node (lf 68177238007852) (lf 9003083062545895768114) (lf 68177238007852) (lf 68177238007852)) (lf 702640715028725776))) (node (node (node (lf 82209907429036952849072136) (lf 6420178592157042720796) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 33538661834789) (lf 8855365006862502707272) (lf 33538661834789) (lf 33538661834789)) (node (lf 46734814781461) (lf 129751902421006) (lf 46734814781461) (lf 46734814781461)) (lf 66528440295513)) (node (node (lf 84122774184073) (lf 9371900838335818137628) (lf 84122774184073) (lf 84122774184073)) (node (lf 8120639513) (lf 1071945231127920648) (lf 8120639513) (lf 8120639513)) (node (lf 14564368537) (lf 9002776802378071228438) (lf 14564368537) (lf 14564368537)) (lf 3514795)) (node (node (lf 3691323431) (lf 9150566932148176764958) (lf 3691323431) (lf 3691323431)) (node (lf 12819226783) (lf 1157560355305472038) (lf 12819226783) (lf 12819226783)) (node (lf 106390194915959185433296928) (lf 7231925411090868355114) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3440993)) (node (node (lf 130304007577765) (lf 9371864819434403758126) (lf 130304007577765) (lf 130304007577765)) (node (lf 7315497029) (lf 7231790284410349322248) (lf 7315497029) (lf 7315497029)) (node (lf 61580100878382) (lf 129756465823826) (lf 61580100878382) (lf 61580100878382)) (lf 819734305340571664))))))
set_option maxRecDepth 524288 in
private def p29160 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xed41d7853306961b1452787a7071e0bf417f86f91342217c3c5810d0c42009c2208a3895db1bcc37a8a5714b216542c786350c6e12b45264a4f869614cc34486c50f321cc63d487a682cb1bdc2f385e91dfa174c37986f514ae2954374816513420bf41248731149e3b043444a4f8dee179c2f486f30dea295c27184e9149e29342328efe8e631cc404f81650dee17a40f085e71dfa1bcc37a8a5714b216542c783af075218d431b8639149a289c25982b505760f0404d827b1cca174418a81d117151cc637986f514ae05944d082fd08b21bdc2f385e91dfa29643748595076a0ebc5d78a4d16c63c0478286890c72289c3988aed0092200400c885f017e0432576caed15f6127473747318de61bdc52a82490dea295c17e8efd0ba61ba400981a50e5e1cc437d86fd0f1a1c64310857d0882111407e8a391002008c42f4f058dd21bcc52c86f514ae3bf422c816513420bf45d78b63149a1bdc52a82490bce174c2cc85950aee13b43108a390f1a0f0437d872f034a004c1f44f018de61bdc52a82490bce17a477e85d30dd23b063cd86fb0f1a18842228bb3809220025d7c63709d214ac344848b1d821e625b1c1650dee179c1fb85e903c23bf43798a4d16c62cf424e83bf175d2d8e3798a4d0dea295c1fb8a590dee17441e683c102da09f431c864b1765059637b85e903c21bd40c78f010c9609f40b7816516c53c0637986f514ae3c0451c84ed0dee063c2f481e11dfa29641d783a91e0a289c0b782bb013e2f1c31b8a4d017e030442f88d11e12059e0b38b649e131bcc52c834b0a661bd452b82ff02aa1bdc2f483af0b4622ac0098f0781fa1c5437c871f02453c1637986f514ae3c1452c4f018b8e1bcc37b85e90bce3c1c77e86f514ae29641d78bdb0c72289c757809b1e013c1e37a85990b2a19241e085c707cd3c1631c8bc69e031bdc2f485e71dff010c0014efd8de61bdc52a86f514ae16bc51c8efd0bce3bfc1e08f009e071e743d54f018de6296437a8a57149a18dc5e34eff8de61bdc52a86f514ae16bc51c85ad1c6d3bf637986f714aa1bd452b85af147216b42cc859507ce1bdc2f386f314aa1bd452b85af14720f043244efb855e192a77cc53302452ece1dd8bb29def1bdc2f44ef587520e8459783369de72e345f0821516f13bc6144816c9ddf07840e74eed8dee179a775c6f30aca1672774c37502953b9e2e586989d9f05bc76748ab84aa05bc0df48a5914a0d0419e88aa914b22941a488dc9dcb1bbc27185430afd3b662268ed89d8b3b140914ee38742161c0a54ee18afe1b443d9877a9dbf0d540ad80b5024d3b7623685189db7017402d88349db30f041f44ed789f612b2319c6f708a618ca76ac6f70c653b4e29a85370795213e41d8059109d3b463a7839692b3186c2ff492d92b2017402d892c92b3256402c89f89d9f06fc2d181c89d7f3afc1cb4ecd82de0722765c7010f0d3b260c282e69d8f1bec3cd4ec58afe1c7c3d4877c931726841b6898a9d871ea439b4ec18f521dba3c1c6ff0f0615fa75fc74d0f671ed43d94ebd8a021a5a75dc31f1afd3ae619682d704e93ade25382b29d6b0cb416b827a9d67173c34c4eb182ba3a942ca83b68e83048c14787210f3a1d02757c16f06a60aca6adc35304aa0eda083c15d020d35566ad831b1aa93ab61b883329d570a8c754c1a902e93a9e14e80c29d4b05740854ea3840607f41db414582b20dd40a244bd86963a7a25cc4bd097215fa3a5c7b50e953a8619881de8dab1bac36a4e9f8dda14cc1cb81230e9e1ea438f4e9d8de2187c74dc3970f1e1e443a94e998dda1bc42ef4e97893a11ba74ac7a90f153a4e04980028ef31ed43bc4e918f123a3e3da87689d1b0abc0bb4e8b842a086c58a4e898426074a741c12902352cbe7418b2f0de61abc19883150d5a141c37b8b8903a60834743c6171d0b10541fa4e83965e16945cd86f30d5e0c545ae8bca965f1bcc59786ac9d030a140b64e7f87ee0efa73ec47d08bd399637b8e649cf702e40014b2f965e39d273cc27d04cd39de31c82669ceb163c2c385189ccb07dc2f44b95842a073a5b4c09100052d9e0c9816a965f1bcc3578b690662141c37b8b2f16ce2e7c72b85e696cf141c01a83f307ee0ffc5ca83cb08ce000a597c6f30d5e2da4198850716ce174c18a8e65165d39ce0528b409ce302642364e6f8dee1bd42cc859507d21742736c00d163d39ae1618b589ccb1bd42cc858f075e0ea401a8e6503ea104c0bb8e67056a39a624d86489ccf02540014b2f9cc62cbc5e34b5d858a09a2597c3f307ee0ffc72e8e61165e39345ae4b67862a1bdc1f983f70bce2d9c732c58f076a0ea401a81f502ee014c09380b500052d9e5b38e631cc22f8a731c6f5075e0ea43258e5f0561398614282669cbf1bd424f86489cbb0a1c1334e4d893a0f2a5b4c3150a0e1bdc1d483a1066639345c78e570bce2f845b48e5b83c2074272cc03300dd2da60e8858f076a0ea40f28b6902ee0a740938053006600345924e5787ee0fca726c3151c9939562f38e5387ee394628383f29447196c5114abd8cb22af2727c6f5053e192a726ce3d1711392e04183ea9c930ffc1f94e47863609a2722c033010601ba721c09700053906019800297ab143c5ea4e3f801e2d3271ec21503a538ee135864a9c73110412485b30c3d38de2cc859507cd) (ReplayFast.packedGroup 6 0x161c1da83a1051e1cfc37c870b0e2a1d3c03e80f9072e015c0658137029a258a528c10d10d528e651c8b78947709841d783a10b4616845be8bf114730ba4513c2c5027527465f48b910de60ecc1d0823116fa08544ff48c18dea1bcc54f8aa1075e0ea431a86390c6e28ac54b82bb013e030405f88ed10d6054c299834b024613c417f80fd10031c7c3d487148f1f1bf43c7476f8d361bcc550858f0b0e0ea41d083390a3a29843508a9a8ecb000c201816f007600b2201c3b3075200d410541678f221d7a0b2c6f50c95029605280a31181019e0338a2482771bcc37b8a55080628e422086f514ae16bc52c876f13a2175c37482450c421e3c37e87810ea61e3437d87170f161be439b816702ca2f8c31c8a270692294442f82ff02aa1d9427683af075207b40b082bb013e030407c813b11a11dbe37981670eca1bdc52a86f514ae100c51c85af02ca29641d983af07521dbc31c8a27100228ec2ea8bd715da0aec10580b9167f00d40014aed8dee1bd40b785d090031bcc37a8a5714a2217c17f8155080628e427686f714aa1104576804b00922344400824b1e121c3438786fb0dfa1c5c3a98781027603ea39ac7010e691dbe3798a5110be059c37b8a5502ca29645f185d514761dbc576c6f314a2217c2018a3900362eca528c167178e29440b3876508061bcc37a8a5714b216542c783af075218e451380bf09660ad43b38043078d29460b387650de61bdc52a86f514ae100c51c85af02ca29642ca83b5075e0ea44e885d717ae2f8c31c8a27017e0aec08689a1837605ca0b3c7650de61bdc52a86f514ae100c51c85af08822964374858f076a0ea431a864b02ce274412285d7069218843c586f90f4e1b1429988d1128b0304093416782ce1bd437b84030c96168c2e886350eca059437983b3075e0ea4455816f0026082c01a876f10be02fc3b382b08edf1bcc37b8a550dea295c2018a390b5e13b422086e905fe1a243cd86fb0ede055438688d1008a200412580808edf1bcc37b8a550dea295c2018a390b5e13b452c86e9149e25142ea8801009228ea3b3c595076a0ebc721810882cf18d437986f714aa1bd452b8403147216bc276816514b22f5c2eb85d513a228ec024804b100223444a282fd05f22684513816f02cd1d9637986f514ae296452686371e162f1a201c1650de61bd452b86f714aa29643b78a3b0baa100c5268637167d100e2cc8a51002616541f585ad15da0ee437986f714aa1dbc51d843d14b2175429786f514ae1ba41da83b3075e0ea420187650ece1be437e878b0f5a18841c682450492092c36289d11342200431a8639011e289c72080b902de0aea576ca51002616542cc83e88edf294400985990b2a2bb43b783c11cde0fb23b7c6f30dee295437a8a5715da26842d882fd14a2004c0b28a590dd216642ca858f076a0ebc526863709d214ac34487990df21dbc5b185d713a20124400801910be043404f848d0772104a5b1c6f314b21bd452b8a4d0c6e059459fcf0b17c52bb6528801302ca1bcc37a85990b2a163c1da83b3075e0ea45768b6317c62ebc2d683ed03920f045268651055e2cfc086885f01463bf2785c6f50c912ebe0b28aed0b8e2f5a5b1c1650de61bd452b8a590b32163c31b8a4d0782104a576c1650b32163c5768412928b1bcc52c85330dee2954222824b02ae1bd452b86e9076a1a243cd86fb0e1a1dfc03e857f0266015c771894495db1bcc37b8a5514b2175c4e88f0d14a2004c37a8a570dd216541da83af07720f04526863709d214ac57685ad0d121e6437c876f091a027c086885f01462eba576ca51002616642ca83ea94a3059437986f514ae1bdc52a8a590b3216541d983af14a216b42d889a115da2bf41f681c90bae17544e88a3b02de0f0451386510c722c0a576c6f30dee295437a8a5714a216c44d080251002009c42f8b6315da1bcc37b8a55088a1bd452b84f102aa163c1da83a901021c3438786fb0dfa1c5c3a9878101fa03ec04f813b1dfb049c468413b81961bcc52c86e90b0e0ed41d08533069615fc1cb813b02922512528c1650de61bdc52a8a590b32163c77e85d514763c347858a5108253c3637986f714aa29642ea8a3b0bae274437a8a570b2a0ed41d782ff16c6217c0868ea501223bfa785c6f30dea295c5268a590c6e3c2c3248b029e171bcc37a8a57149a13a452c86370dd21a243cd86fb0e1a1bdc52a8efd0baa28ec2eb89d115da3c26024880107a7055c1e94efd82ca2efa5b1c2fd05fe2684013885e95db092412589a1004a2002528c1650de61bdc52a8a59078228ec2ea8afd07c62f5a3aec24b07a7111404041658de61bd452b86f70b2a163c2f3816507a613a427684f1149a28e442f83c1095212ac05f864a87a7059437b85e71dfa174c37986f514ae296437485950b1e161c5768b630c6a18dc31c8a4d144e12a406083b90782234451c853306960f4c37c87a70d8614642898a5087a71bcc37b8a5508821d741e94b6395da027c2e986f314b21ba45b188d11e0b054c299834b1e031b143d786ff0e4a048a5b1caed0dee179c2f48efd0ba61bcc37a8a5714aa1ba45b186890f361bec3c6804910023b0612584450c412d8e17f82f910be02ec5134aed82ca1bdc2f385e90de62bb45b18baf809623425b1cefd0ba61bcc37a8a570dee295452c86e90b2a)) (q (ReplayFast.packedGroup 6 0x1bdc09b8bad1522179c2ca859907d223b409b86f507660ebc4d68efb03912a4657b83d1177504de2ca859907d21bdc37a85d11df604da476c6f70de62a4c2ea8a8e81ef1bdc37980f711da2b7253ec6f50542192a51ccb9f17ca0ebc1d08a38935b16642ca83ed0dee1bd437989ad17ae2b6c54785b5139926b62cc859507da1bd43798bd717622bf41e88a910b6226b251dc6f5017a02ec328487990f219644394a2b93aa175456d89ff8cb22b4a4eac6f50de62b7c32c8ad492c71bd432580c10c9123b62ec89e081ef1bdc37980f690d716bc5dd46838dee1bd42e886f315b621dc4e68a8f0b6a007c57d4403974639ac5bf40f78baa176c4ef40758dee1bcc54e8aa11dda01d44ff85d713aa100c001886b013e28ac51d863501ee16b437a86f3153e2a8437485950b0e0ed41d08095012205244b18151016a23b4299834b02461c7c37c87990d121a0c271865309aa2a6205ac6f5016e02d4328413787660ebc09b4a61894e3c2a435c0f7147601d477686f30dee2a7455089ff0bae275420186f5153e16542c383b5075e0ea41d080030b42192c158826d0ece025c04d813b10d6052426989631532295e0678a518cb22d62515c0751dda1bcc37b8a9d154227fc2eb89d508061bd454f83af07520bfc17c82f310d628ac09d8003016209b41584a3b80ea3bb437986f7153a2a844ff85d713aa100c51d8e9314a228ec03a8eed0de61bdc54e8aa113fe175c4ea84030dea2a7c2ca858f075e0ea415d8767095a28ac4358a970c7239ca528ca3b00ea3bb437986f7153a2a844ff85d713aa100c3a04a3b8de601d41d783a9056628ac37a8a9f154218e407b8a3b174127fe7768bbe93a30ebc1d48eb7056126be1f183c691830b0c09d48118e021c4a09bc5a3037d03de07b80751dda04dc3b7c403000503de37a86f3153e1bdc54e876f135e16c4571824905fa04dc5508587076a0e8407b88c1013e02445a8814912c604b425e88ed008a02bc408802910d6006457d48c18dea1bcc54f86f7153a1dbc4d785b1173a01d45b283af07522cf415889d081ef1bd43798a9f0dee2a743b789af0b6201d4776813708060ea42c78587076a0e8404980970ece2cf40938b51029221ac02780f712c627fc57d476f80ea3bb409b840307661bcc37a8a9f0dee2a742c383b5075e0e840e480030ede29f42d788c1173a024c04b876716a20524015896313ff020c0958b2091831bd43798a9f0dee2a7409b807507660ebc0e4876f14fa16bc571844109da3bb41d4840300062a843748587076a0e8413088c1056202c404f80b9016a02440158a9711da2d440a480830a5a0d2c762896302722c82460c0751dda0ecc09b83af0392004c46086f50de62a7c37b8a9d0ede29f42d78bdb15c62d94276840300062a843748a2b0ca20d1417c82830d122cf43cc80b70df223b438f8ef893a30a0c515476f9dda0ea403a84030de6004c37a8a9f0dee2a742c783b5004a009c408804f10d6055c1258445010213c417f870d0df61c5c07e828b813e049a09bc0751dda1bcc37a8a9f15421bdc54e83b3075e27542eb8bd70b5e16c453e89af0392004c01286f70de62a7440884451dda2a844ea85d715ca0d2412280750dd201444608081006a1c2c3b786f90f4e1afa03ac07502e61bcc03a89af07660ebc1d081f5026e393c14585a30b3e168411882e913fe04ec0bd8b72851704dc72781f50dea1bcc54f86f7153a01d44d785b107520e8414583330d5d0a2e5ce8b8b0de60ea41d08bdf066a0c74530413783ea078437a86f3153e1bdc54e8075135e16c47768aa1051604dc5c58bd70d6e2f7c37986af128b0c540e841378de61bd454f8aa1051618dc54b813703ea1bdc54e8075135e092417e8eed07660ebc1d085a30b3e168411889ff1de61aec4a2809f053a030417488ed0276054c1b28e9e928b1bcc1d085a3076608c44ff86f70dea01d42e88137153e2a744d785b104920bf42ca858f076a0ebc1d484b3056a12b41f1809b021a21ac0aa89450bee2dec5c7821108723a724a2c6f30b32161c54a8e41085d0a2e0fa86f50de62a7c37b8a9d00ea26bc2d88bdb0b46167c4e8413782ea01d60b086f30dea2a7c55086f7153a1ba403a8a7d09da11042d7813713aa05bc5158639068a0be434487990df21cfc145816514762f6a09bc2450bae0d240f686211d2a1cda03ac1610de62a8437b8a9d00ea004c012881102ae092c22280810e161be439b8137145605bc4ea85d7069207b209bc6f300ea009c435802510221bd454f8aa10c7204da03ac6f30dea2a7c550858f076a0ea403a86390c6e28ac54b816f128a0a3a3a0c09b00050a3e2cc83b5076601540298033011d01d60b086f50de62a7c55085990b2a0ed41d983af00ea20440478033051e23b40298533069605bc51582f90e82027c0508a508e83054c3a0428f876a3bb43798aa10dee2a742c783a9008a27542eb8be314ae05da03aceed0de62a8437b8a9d0b1e0ed41d48075051e05bc4ea80550bae2f8c52bc2af024d0a3e37b86f3153a1114125815702c21bd454f8aa10dd216541da83af14560d1417c813710d6043404f828f0e7e1be4385874f00fa0e5c02b86f3076a3b8c0988962826f1bcc2c783b5075204dc04f80a1024e23b209bc6f50de62a7c27882f915420d1437b8a9d088a092c0ab81610dd2) (ReplayFast.packedGroup 6 0x1ba41d483a1030a28841b58239072e1d3c37c873703d2072c0e6833314ed2a4637986f70b3216541f68a91151d1d0e3ce8716814b067405280030e4b161c1da83a1012e0522052c19d075e0e8405286ff05d60394001470596d62d041418ba08dff16a40b140a582760674052800289c7244429980a11536200407c40e78ea20e5a052c6f30dea1bdc56d8587076a0e84052865915a6039c0a4419d876a00cc77140a58b0e0ed41d081490196058c0bc86f30dea1bdc56d80af10ee0bfc2788add0dd2163c1da83a90742024405281270c6a2444342853306961e5c3cc87050df21d0c3d382cd0d820d7434d8165866e29da0b1c6f70de61bd456d816302ca000c04b819d130e0394073813b15a619e432c8b7f17462cbc77a8bf5063e29da0cec6f30dee2b741d4816302ca000c2c783b50122049c488834b015e21dc0528635012e032c37a8adb05fe13c40aa86e907660ebc1d084e30df21c543a7879901f61a2434280130b5a194c0e382e9139a04ec0ce8a9c89c71bcc37b8add0752058c0b280030b1e0ed4048812712220d2c29980af10ee029431a80990dd2161c3d386c102221a6c28d8ad682cb1bdc37983b507660e8401a80330e4a08bc7718a21130e0164410803d007601d42f780f7171a138c5bc40a58de61bdc56e86f515b616542c783b5075e0ea4048809701320ad4256812714662b2c05286391681058e37986f7015e21dc2c383b5075e0ea41d081630dfe1c940018b4502ca2df45c58b6505692e2e37b86f50de616542c383af0742393c17386490276034c569846509a52df65a286f70dea1bcc519864b0de61bdc56e86f515b618e42c783b507522df20b2c6f30dee02bc43b81630dfe1c940018b4515ba1bd456d858f076a0ea45bd8a330c7205945becb410142049c4884165815e058c37986f710ee1bfc3928003168a05945bdc6f70de6161c1da83af07520e841588b6584da04ec0a480cf130d2d1637b86f30b0e0ed41d783a10126052417389870eeb033c09d4749875e0ea4159809305751c9637986f715ba163c2c383a9074200d40198b13165e0ce428e8b2b14ee1a8456b46ff82c61bcc37b8587076a0e8402b814d0256261a271c6f70de60ecc1d08057042608bc510448d81360ad20b1ce3f1689037e0aa80fd0102037638b879d0e19036e37f8774817b027c37986f50dee2b6c057887705fe13c40aa8add16ae03e431b86390e2a2b2c51986f901821c7c54d8910815f058c05780cb0dee1bcc56e86f515b61ba42cc858f076a000c5b28035006602f404f8ee31222261c0a9853306962a6c39087250df61bfc3b887af01b62d8c57d86c5027604dc2e980e308262b4c1dc84a709c6123456540db8de61bdc56e86f515b618dc31c8acb017e28ca057c0cb0dee1bcc56e86f515b61ba406d80af01be037404b898712222b4c09d867909c6196417983671746043c73b8a770d0a3bd43d182cd0e021d225b2c16301961bdc37986f5076a0ea41d08003006a00cc05e8ee31222261c51d8afb16c604ec0878a771c760cca5b1c3670de61bd437b8adb05e62b741a585330dd2163c2c383a9074204440878ad714ee1474199869b165e098436082cb0f4a2bf63da874295f71bcc37b8add069614cc1da8ee3130e032c37a8adb0dd2163c2c383a907422c9c088810f02622b5c53b851d06661a6c59782610d822df43d282dd0e0a04ec3a182f3059528ee37986f7076a3b8c4c38add0dea2b6c2ca858f075e0ea431a86370c722b2c51984ad056a28ec0798ae784d6043c53b4a3b8de61bdc1da8ee3130e1cb6231865182222b5a0b1c3b3075e0ea41d081631d6102be2c783b5075202bc09340bd8de61bdc56e86f515b6163c1da83a9008200fc09380750bde04dc4ef80bd0bb62b2c31b8be282c7058c00183b5075e1654084809f0de61bdc56e86f515b61ba42c785870742025405980b1015e05245658a330ca224444c3852b0c6e0d145738a9b0e4a044437f8ad70f5e146c34d86c082c70ed41d785950212027c37986f715ba1bd456d8587074200cc0a6898702c6244405e8a3b008200fc56580750bde277c31b81a18bb62f8a0b1c151006600d400986f30dee2b7437a8adb0dd20ecc1d483a10a660d2c54d871f0df21cb43a78afb13be2bf44e682fd04820e5c1b5836706c2288409d8a77045e3ab40bc826b0342058c5194afd8de61bd437b8adb004e00845478821048604f257dc6f30dee2b74299815115361c7c37c870b006600d400983b307520e8401d8043104201d421f8081047a091c51089cd045e06ac776820a827b1bdc3798add0a66110c37484ed02a61df42bf854f15a61d3c385834b0b2a0ebc040807d0026006c09e8877072e3a9417980e302752bde38f8a9a95db1e84572c7850e352b8e11f8620953f2dcc5c4821517852a761b3839695370d2c0914a99812a11b2548ca91175923065d08b7d075e0e845ab82e711812a5e393877a952b1c5c3ce877e8dfb1bf43874a618f121c9e3da8726945716542c380950122134a476cf030ee104de09b8f0a8ecb0c7c1344403835605d209bca610b3216543b283e70b4229f453081370b46127c03a86f70b2a161c1d783a109a20ba409d89ad080623b42f38a38935b03fc04880ee91db1bdc37a86f314551d9603a8a61026e3bb40b280b90eca03dc5df413780ea))) (q (q (ReplayFast.packedGroup 6 0xfc12286f515be21ec27882ff02aa1ba41da85990b2a161c1d980cb01f6006c411808f007a011c001891301320d1c26880af00ce03c225cc3a90086163c1da812709721bcc38044b98de61d3c25c8a93007e1bcc37a8adf0b5e2f4c2c785870a32143c56c44b98de6244c2cc859507d61bcc37a8adf09720bf417f89cf004e21ea25cc0130e9e010c31a86f30dea2b7c01f86e90b2a161c328887b09e212e42d889cf004a208c12584450df61a1432984d115aa130455083c1159a028c59b44c182a614c404087130e1e1d643c887870e3215fc26080fa8df700fc222824b02a61e6c3ce870d010112e637986f515be194443d84f100261d3c0a980430c6a00fc37485950b0e2cf45e9868901461e6c3d08acd0f3a1e141e0877f0e362a8407d843d0a62032c25c84d315a9194637986f515be00fc01389cf0b622eea09bc2eb0df5010e0218a7d1d1a398c37986f50b1e161c09b8963033a244c28c86508e031bd456f803f0b3216541f3886b15251bfe25383c88df707a452c46838162000a09bc64b1cf61922021c6f3026e012c48980430d051be604a8091029226242d084d48d071bcc1da858f0b0e0e840018095012214640a4865195b204444c444d58de61bd456f85950b0e0ebc1d084d505d62b5409d865901ae2d62271c22500e50bce2998f0083d31bcc4ea81e915a90ace0aa82ff09e203e45768688851b1bd4379887883d3034c5ac40bd817a243446f8115112502f605e8957022229d20d0c1a1063e0c845c041a197260c6c5d241658e021caa0b1ce9b0c4102f6089810f130502d637980b5117502e619081d0816b1bcc50e811313ed02be1798365072d029601b800280830cdc0ee403f8de61bdc56e86f515b602bc43b815509e20bfc05c8a330082138c2c783b50752049c02086f30dee2b7437a8adb017228cc31c803f0006024405a8b5680831bcc37b8add0dea2b6c05c8a330c7202944c380af10ee0bfc27886e9075e0e8406580cf027602f417586530d0a1e6437c871f027a0104488413d82aa14cc0508a9a80831bcc37a86f715b602bc43b82ff09e21ba456e80b9146618e406580a5130e033c09d83af074202f417586530d0a1e6437c87a70e7e0d142c783b50752049c04f828d007e000c05b8acb0a561b0434d831f02c900fe37986f715ba1bd456d80b9146618e401f804113be17bc03a8137034102f637b86f3015e21dc052898701a22b4c0658add0dea2b6c05c8a330c72058c2ca858f0b0e0ed41d485a909aa026c0018033017a244401f81270082277c2f78e5f034201d205ec11d0142030c0958b0881731bcc37b80a5130e058c37a8adb015e21dc17f84f115ba16542c78587076a0ea405c80bd027a16a41598e4f0ca2000c01981e9024e2444299834b051e028c565868301960344569872d09a91a0e37986f7075204f42c783b5015e21dc05c81630b520acc72786510006049c48880350c6a02944c38b6315ce04ea328c097013609b45bd89ff02750ace09e80b90de61bdc0528987015e21dc15986510006025c136877516ad194637986f7014a261c2c783b5075200d40198b27024e04ac4888afb16ad0ace0b180b90b5204f437986f7014a261c057887715ba1bd456d85950b1e0ed41d48637159612b404d8e41024e244451d810f022229dc56b826b08c604ec52b8ad2827b02f405c86f30dea1bdc56d80af10ee0bfc278815515ba027c049829d027a000c01981e901fa1c5438b86f90df61c7c3868a9b122200fc01c804113be208403a8243087e02020f4c6f70de616641da83b3075e004c0e4808f139a006441040bd8b46058a05cc1630b4602e42cc81e90b2a0fac15980b9015e00a405e89d10e9e02e437986f7014a261c2c7858702e6011448885190ca10ace05c8e3703d10a3e0aa8f06817b1bcc37b80b9139a02944c386f515b602bc43b83af07520ad405e86ff153907a6057802f0d0504f637986f715ba14cc295891101822b2a05ec09f0de61bdc05289870dea2b6c057887705fe13c40aa8add0dd20ea41d080cb012203e40018717006a1bec199875114ee0d041b08397048e0904410803b13bd02e637986f7014a261c0b186f515b602bc43b82ff09e2055456e86e9075e1cdc04f8a511d5e277c1a480b90196024407c80eb0e2e061437d8a210ea20dac11c839681731bcc37b83af14a23abc4ef816307520acc0d585a302c21cdc0528987015e21dc56e8a9101722b2c29580bd03d21dd205cc6f30dee2b744ef8349013e02944c380af10ee055437a8adb017203040018911051e00f429981230782208438f8a8f04861ea409e4a9d875e0e84175813b019e2d5c5a8867d16b1294639b809f031e09f437986f7014a261c37a8adb015e21dc17f84f102aa2b7437483af074218d41578a9d15ee033c09d82eb0ca61a143cc86f912c6294257bc16b1685274637a89d10c912a7609b809f0de61bd437b8adb015e21dc17f84f102aa2b74065809101f2000c38a80410df22946488853315ed1cde37986f702c60ebc1d482b1056a05842d181ab02de277c54881e90e6d27fe37986f50dee2b6c2ca858716b213544ff474f8dea39a239bc6f30dee02944c380af10ee04ec06781630dea2b6c2ca85870b52192424d84d115a603c452841e98de61bdc56e8349014a261c0b186f515b602bc43b82ff02aa) (ReplayFast.packedGroup 6 0x2be37980430b2a00e42c784b3159a1bd456f83af07522d04598863b08fa28d42468b3a8073008c01c803702721bcc1d983a10b46167c1188a9f144900e600181390de60ed42c383a10072024c37c4039807204e402186f30dea2b7c1da8595075e0ea40d28b4107c6043443d80af159a18ec51a82b504da025c3928a59165a033c4c4403982721bcc1da8595075e027c0d283e3021a21ec0578acd014600e448940af808616542c784ad0136119404c85a1015d069609c80430de60ed42ca858f075e0f2425685a10136119404c80af021221ea09cc02300ae1bcc37a8adf007e0ed42cc85950b1e0ea409c8acd09d22eec2d785b11526273c1f58025004e004c0f4882310f6055c222807f05fe1c3c3c8871901fa027c0df4139977604e4011805700861bcc37a8adf007e16642ca858f0b5e16c454989cf07d60f04012801303d2009c5508003104621ec21e815705fe13c403f87130e1e1d643c887870e3203f404f84ad08ca119c56a8ad90a4a3b9209cc033004503de11281de811f2bcc0218b030de616542c78af9095211f4566404585fa0692011c6f3076a161c1d080450de616641d983b50046023c411858708522afc02d8b1e808f1c4c3ac8762808b052c4c4403d876a163c1d4812680730ed42c783a90515008e37986f515be00fc1da85990b2a163c1d48013004616b42d785b11526273c0f483e7004e009443d882305fe13c422280df013e049c04f80430de60ebc1d48913014602845668a3507820aec0b78054804703dc0f48bbb07c6091437980231046055c00980390f0a1c4404040398de6008c41180f717760f8c12281e900261bd456f803f0dd21ccc3c9861f0be204e40bc81b3139e0bf40d1402381ee2eec1f181e90026010c37986f515be009401189cf10f60bf40aa84f1007a00e4566804713c2011401d89130006028c15980fd06861c6c51a87850e921ccc0b081a4808f1bcc550803f0dee07842ec85ef177d00e6379803d15421bd456f84f1008616542c784b30952027c04a8003007200ec48989e10a620d1c147403d8de61bd456f84f1008616542c7803d0092011c00189e112260d1c1598acd0966025425442b3814614b414742458026010c37986f515be00fc2ca858f0aee15d4222843d10462a8401280230092011c4e7887b13c2244c17e8347051e028c12241e9807e1bcc124824b139e009441140f797761bcc07b887b0dea1bdc2e881b30042208c2cf81398b32161c1d983a103d103de37986f515be0bfc54984ed002603dc065815501f600fc220871d0eb21d8c1eb40f78de62a4c0098043076a161c1d0814d131212e443d80f717b62c8409c8b5081ef1bcc25c887b1526004c37b86f50ba206cc0dd82b3005603dc00142b38de6161c1d083b5029a2624021874907b228d424382b3168604e45874487808616542c388c116ae026c269848685671bcc2c383a1076a05344c48289165a2c2409cc139056503de2cc83b30dee1bcc2c383a1007a00ec01a8aa11dee10a411780f7144a185c77944b98de6161c1d083b5029a26240a8803f1526110400986f70dea1ba42ca83af02122eec2e881b303760084411824b07b212e403f87110f0a1e4c26085d31d81130658786f300061dbc4f08b2303ca00d458a44b98de616642c3805b08522afa243c6f3075e0e8456a80d714b2168417643d98dea1bcc1d783a1012a024c51582e70cf21352159c1510de61bd456f84ed007e16bc22080430dd216542c7858705fe034456a84d90ca61a1c3cd879f0f421e743c887850efe1d7c38d857f07b203f424383b9048b027c2598acc83d310bc11a86f3157e00fc51285f70de62afc37b8a250c2e0174592419d8f2604de3c2871080cf092c222807c808712e4033813707c6168c00985ad00861bcc37a8adf007e1ba41da85950b1e0ecc1d783a1033a21ec0848023004e208c4e7864902ae092c22282fd0956020404c871100061e1401a80330e661e4c11781a30c3e3a2c512419d80ce004c25c85ad0c6a1bcc37a8adf007e1ba40aa82ff09e21a243cd879d0e1a06743ae8822833b1bcc37a8adf09e20bfc033801302aa18d425c85ad0dd21a243d087850e3603ec06583b50b2a161c1d08083029a26242d080d109b22b5209bc4b900ce168c2d680430c6a1bcc37a8adf007e1bdc37485990b0e0ecc1d783a907422a4c2e8844109da06ec2cf864b056204dc43d802b05fe020c344842f046a1e6c55f8a250f3a17dc11f878d0c3d04de379803f0b32161c1d983a10ece008401a819d0066208c213822f13122afc51280590bee2c92033c5990b2a019c1f486f30dea2b7c1da83af00861654086887b09e20bfc31a84b90b5a1ba4344815500ce1e6c3ce877f0e9e04dc1e08aa1007e10f437986e9076a163c2c383a9024e244c298857f0a32142c56c41378de61ba431a84b90b5a0ed41d780430b2a043443d86f515be04dc06582b30b1e0ea456681bf8146049c489413780ce1bcc1da83af00861654086887b097216642c383a107d21d3c26985a103d229642d182ec815f1bcc1d783a1026d019e37986f515be18d41da83af00861654086887b05fe12e42d686e909e21a243d087850e361e6c3ce87510dee161c1d983a1152617442d085a30c9606fc4558e4f13c23bdc1748a3914b203dc550806709b207a2033c6f314b2)) (q (ReplayFast.packedGroup 6 0x186c5df451b8e3607521d9c67d0cc10a3637b828d076616d42d88a7e87671bdc37a8ab90b662a020eac023043a169c2468023043a169c5e181d5171208642d18bbb07660e8402b82330b0e166421786f70b2a281c328861b07ce0fa45df42fd8b52169c2d186f70dea1bcc5548aaf155617bc5f58bd90cae16c451f8189136507562c386f30b1e00fc0ea4245875e0ea415886f70dea2ae455d8a2d0c721c120eac21d179e07542c385990046015c2d3842f0de6163c28d848d0a260bf20eac587043a16a42cc802300ae169c21785a30dee163c28d848d048a17d40ea85e90e562eec5e78bbf0a261cb22fac6f3141a282c502869d179d09162c3858f0a36165426886f70dea1bcc1068245179e144c5598ab1156e19542fa8bea848b17bc1228bee851b1bdc37a86f8848b163c2c3851b0e490876011800d16e501d60f281d080472c7c26080030df601d411284c1076a161c1d080230132187c0a48072807f146435640238de6008c73a86ac8047087401186fb0b52169c2d180750dee1bd45958b17164a2c8459486c9007e186c59185e91cca0784587816d04fa0a143258b26843b008c37d807509820ea41d082250e21008e38d8b1f0df601d411284d3098201d40ef86fb0b5216542c384d104c2169c0bc81cb04e209bc0498767179609145e180230d922f3a011c6f30dd2008c01f813b051a08fc1b2815505e2087439e87910ea61d1c1cb82cb068a034c51846fb8e2e1bec5b984d3012e38fa396c61b15611cae37b8bd517c22ad455885d713ad1c963798aad155e1a74553471f8d921aa2387c51307e91bee37a86f30df61c3c38f8679057a2e6c3b28bce8e3f12d45db8bcf0e331444230470f96e6134c04c8e3e8df71bec1d083af05d22f0c5e78bcb16e61c3c5cd46fb87421bec03a84c10752089c388c33703bd17be37b86f30bde280a03ac0750e2216a438b47118de601d435786f50b2a163c2c387190b461c4438d84d109a6024c13780970c9612b45e58bbb176e2d345e38b37097e120433e8ac28e3b0b74079471b8136134a388c6f30e2201d238cc0750e2f2cbc5b947138de61c4635783a907420cca387c6c9144d135626a86f70de629942fa8a688e031bdc37a86f313da27dc4f989f113c6195c2f98bea8df739b458946f9936a26dc2d789a48d070b0c13446598d921802122c6f50de60912328c6f70dea282450385af13f117be55785f51551091612285ef0cae19544f445ef8de61bd4122813b0cb2286a298c65b0d51134e260800280eb01d42698b8885fb0bf455b869f1569134e5e780b58642074a03ac20d00ea2e4c28980b5171e13541fa40b58dee1bcc7434075841a0ea41d083390dee01d426985e70bd20fdc02580b489a701d42c785870a3a0ea41d083390b3219445e7832109a6135421382fc89a71bdc5f084d313a629bc2eb8a7285fb1bcc5318a690d3a299a03ac20d0dee1bcc30b84150bde167c10686f70de6185c20a83a907420ce417e86510aee163c2c3851d0b32165434183e70a622f3c03a86f903a101d603a8a5f0d3a297237cc6f70dea144c5378a7114b617642d78bd68d0713042cc8595078e392c028465183c20744298c321179d13b620a83f0898313b402b803505fa14c45c486f309821ab4283848d07e913061d98057074208cc2c7858707520ce428e84c10ca227b4531821909a519462c785870a3a0ed402b8ee3083a134c4a7806313dd13062c785870a3a0ed402b8ee30982086420e8465022a281230fc5990b0e169c2134531806a00cc29845ef8bce15de1fb83f08a6316642c382fd085914960d581728a17274c34f89dc89db00cc58f40b58b1e161c28e83f307e2134c05a84d58bf217dc01f40b58dee02d42f989f1022622da269c51317dd13061908bee897308340e7448d883a2f0a243c05b00ba24ca232c6f70de625b44b485f5125d10f628983f287d31bdc20785e685fb16642c3842905f90f66496880485fb1bdc37983b30742185c2d3822e85cf1bc412485b30c410ace2ad86e685171584268424593d6288c50b4105820a03120f4c2d904f60dd407541bf8de2187a0d9c09b08e106961a586c282731c9c3d240e38ad20e0c2d086e68073038c18280388217054421a8063015f15fc54b813e814f1bbc274857e811f055c298812280870a141448cb6807b15fc54a80f8807313e40844023807a1bcc047887b004600e4053803700861bd456f83b50b0e0e8407f8683000628d404a80b301262b340a4863b131223042d484d4811f008c01c8013014e00dc02b86f30dea2b7c01f86e9076a161c1d0815505fe13c404780fd0e361c5c3c2879d0f421c3405780030122025404981491312135432986870b5e16c454989cf03d20094411844500fd02be01180a7006e02bc001408f813e00f201cc023014e00dc01c86f3076a16642ca8587075e0e8401e809f0006024c048809502160524047887b13121354329813907d22a4a09cc6f30dea2b7c27882ff02aa029c0e5802300ae00fc37483af074216bc00f8687139e1e5c3d087b50f0a1cec38d80f9019e296476482e7144a05e411f836b0439029e01e802300661bcc1d483a10272000a01ec6f3004600cc01e8913014e000a09cc093066629ec35781a0814f00e402186f30b2a163c1d783a909662b3405780a7014628d443d87670569) (ReplayFast.packedGroup 6 0x74410782171d32067c0b4816d031e0bd419d892f03ca073c0e88315041a1352497c3fb08020c5425b84bf0a362d1c3ad831b172d16ee30d85ba91bf0b1c0be477180221b923a2c3e307911b363b880a6891b143c22f40a78f0e1b34053845b87fe3502053c74503ca073c0e8831511be0fcc28386b10d8e12343a281e5039e085436680a708b5237e0f28745039e0854109820d13ae1b3405383ff18ea30b4019808300de105439946cd814e1b344db89e1125e237c3c3492f925e1e1a4f1c61b0bfa0fcc0e9890d8d8e2432497cb6116be12ec25b83b907ee059c6a289af125d237e10a81cf0bb2237c2ff49e19a9226de0f289d7039e08544db8c3b13bf26bc4eec3f70f0d275e0c88168936f07940e78215066a382a3dac219039d1b3605387b51a69067e284841907e9059e30d819f07aa078c0f3840102cd0f5610b86cd0bf9067e30d81d1039e177c2f0835f041e14bc1a0816787f6146c37b868102ce16dc2dc819f07a91ed64db898907ee1ed422e49d59ad61da460949d187e217dc2f049b783ca042e0e584b7097e12ec0e78d6f19da087462e8e410216025c6ae498983ca1d424b4c703072d258e0068c58925f0024608448d891a198a380c4210e021bda486c3150981237e1f7846091830ffc1f846578cae1b04398878a814f167c053476781fe00ba0bec28504c9029e2e987590be2174c22c817d0ece1cac19a85f10ede025c7208c590426029a45dc31504e91d9e2f885d308b205f439587671a8a025c0f281cf042622de7208c7c915707940b6487b8cc2197437583690ea61b4a43cc0830059116e22d8de890ef0744435c3150d65213e287882387e6117c410c3f70f6b11cc1e547a983c21ea40c781728f530fdc2ec83c7079a16ea3d3c3f707960f1c23983cd0e7d1e7e0d581708f3b19f4321479b853e1e1475c8ea302ed1e6619382788f2337943c6c3ff0f0f143c1f94785854a3aa23c0c28704c91dfe28280c485530aa40bb477d881a0f2a3bdc27d02e11dc62d387708ed307943b447718ee235223bac27d0c991dc60f281d10e560c5425f8d1d06361d6c6e444d589aa06323b7c4bf19c11dae1ff847f077d1da60cd81688ecf12fc68c445b87fe116c1df472d83a205b418a872c8ec708fc0734761850609923afc48108b91d7618a875b812e0b7413d47598e8a35b23abc31b0e911d5623e845c8e8b143c3a2410b96e2143c18d83f307ea046c0e9840106d6042a3a9c7830f791d460e8874f87e60c543a6c5070d65116e22d83f28e93099c0e8827d03c205da3a3c3ff077d1d161f9845f07ee0ffc23983cb1ac51cfe33e863f0baa16da39ec3f7078d1cee1ff83ba89ab0af426a4737812e09ea399c50f07e91cbe0b6872d84fa09e2395c50f08c11ca63c786f68e4b054c76242f382a60bca38dc6ed149d1bce0a98e9e81c71bcc07147179db6213a25ec153097907a604b81e8834b1bb40d247138de22b8a37ac6f51dcd1c461848d5a8e0f1bd475946898dde1a22343c6ef0d0d048e0a981228da31bac36846d38dd61b4a367c6eb0d9d01e60ab807880f7055c03d46858dde1a1235fc6ed0d7d02060ab808080fb055c03e46218de2188207ec15501f903e60aa80f881f7055407d46c18dda1b02362c6ed0d891af637686bc8d871bb4361461d8de21872382c7850ec11c0e3c287288e031e443b544418f3a110237dc79d0ee11be63ce874480231ed4008457f8f0e15fa37bc7810afd1ba63bf857e8dcf1df42bf46e58ef615fa1cbc755072d1b8e3a9839680231c0c00844418e0e004203fc15700fd04fe0a8813e85cf110417342b38de60aca34cc6f51d79019e0ab80668d2f1bc4760469589f63b62349c1591dd11a461848eae824f056c093414d82b205320a4c159029118c637b86308c5f1bdc317462d8dee18b232bc6f11c7104360ae810c8213057408446558dea1a62328c6f30dcd187e37a86968beb1bd434a45ef8dea1a4a2ccc6f50d21051e0ac8146829705640a545958de61b922c7c6f30dc504ee01a813a8073057401c4587879a16da298c79d0e5d146e1cb857f1d961d5a271c4a707951356331846109a71b1c260c5070d6905f61da8dc702fa374419a8d3c82fb05f426081e5039d130669f80a7839e0034004850f014d05f60be8d3a891b05ec0b4417d83ca05f2232c74d072d10c61cb87590ead10ae36386b4814f0784230845f07e60fd425d84b707ee0fec20083ff0bb210843b587690f221ed43c0875b07aa16dc0538aef16160fa6019808300a10ed618d8b5c875f020c03643a983ca0e860e7817d82fa05a219ac19305fb07940b4428d84d214c423042458a1a0fd210ec21b0432355a0eac4310b0a10aa0d0c03709c5061e01b80f6827707ec0ee402387520e8428d813b0e260cd42c385990046015c10e85a7085e09140c481870b52068438084d5178504ee10e8245030e13040ef8023043a169c28d84c10de60ea41d083370d5a123400185870b32008c02b821d0b4e10bc1228189030e16a40ea809908d20bf4146813b17d50a361da80571dc6119409d812b16b104ee37a86f3051a2af409d428d8caa196c5204245843a168c5dd821d0b0e166401180570b4e10bc122848d0519091610e851b0b0e166401180570b4e10bc2d181d50b2a0ebc1d483e709a61d3c04a82b502ea0fa424682451786)))) (q (q (q (ReplayFast.packedGroup 6 0x11c425a865d0cfa35c2518c5a7144727a4510c09b146127a63ab8d5c916f17644f482130e9e029c0e588b70e5f0ffc1f9850710ee07840bb86ad0dbe27b404d872e93db1acc1a68332916f31c40198003076a026c6dc475188ae021476a474f814e1d4445b81cf03a61ea43a7474d8e9a0fca45bca750ea2074c18a86af0c221b7436f860f001a22da4f4c5a71ad51d4610680a70ba6194c5108a7504261d440f0817302ee18cc18486170d8e1b7436f8a69116e1ea41f9850713da1274359834d056a026c4f484708ea3083453a8213014e28842d380230ca6074418a86af0dba1b7c51188b70ea229941848a691906391472c8a81810a071a532c17704aa080c5328c831636126c1db83110c9929f604c8e409447029c109820d0ca605d453488b70ea2288a53dc14900e529de1858301029603aa511cc831c8a002461e48b798fa288c45b4a75814e169c3298a7503c205cc0bb818f04fa29a46b58d710cfa295c2eb85b894eb029c2d386531ad61d446b8849b14d2193a3a8c7a70ea129a624d82a514cf0f2434c864894cb3904511c03300e602640a4470186a609341db45d98e021764700473798421cdc60447019446063c53285d90e02003c0e98183062a0af41628dc30e6e345a511c0a702e607845114a658bb2297e2d38d6894471c040e745d98bb2288a527c5a31add28e633e85bc8bb3167c2ec477b8012307a2ecca390e02213c05381cf0ef617643c3477b839e0784053878d149e05dc0c7829f03060b146da45d983c20ffc2ed85d91bca37ac33e85b90c82063c3bd4a59858a099252bc67d0c81294616281828c6718cc12e83c7089e3b52527ceef02e5290623e8ca8947f0a5c3cc4a3b84fa099251cc5d30b4e1d6251ac2590c5d28ce0048c3494630a7c5064a2781fe0312380c7011c021c045134a2d9a4a322451680971c8128b63ab8dd0945733bc62f8e41012e1d5c6af4a27841a169c6b4821318f628840048a259c8a30d2380c7011447213c3c68de88e03213c2e985a70eb2084c39584b70976143c1f983f508020ffc1fd8ba717561c02510c4150c1e0fd450ec5070d59285e75f86d28e770f4439d4a0d82ee09e40f08944940f0c240e34a03853e09da319c63304ba09640b949f1800a304a497c1b9054a05d21e1c4890e8d0b2633d8648814f0b2449780a713e2073c1e189f387e217642ff43c3883a31641e18e4093e324bc05389f10787026404d83c293e30b2410c80a71c8231624eac09b04f524be4ea80a7859207940e789d107fe029c49789f10132026c04a89f293e30b2449781e5039e27441ff821913c339046364989842a358a497c0a7059207940e789d107ee074418a892f0796119c359492f83ca073c4e883f7043208340e883150be2194c4c485a3116e0f1c4fc83cd125e06324c4c219042a1b367208c5c814f0b240f281cf042a029c3298d6903ca073c10681d1062a17c40b4818f09ab27e40c642c9859227c46a443c399c2148c69d42c98592168c26a433587860cd226ac9f103ca278434d84d51bd207940e8831513120fdc1e583c709360f343668ef102da09f414189eb1bbd1b3624d849d0d9a336a4ffc5610ca127e635986af06fa0aca4f9ccb91a1a36d43b0c2c70ec1130618385f4878b11bc23683c50a2e13024f8c5a7059127ae04d827893c30b24053873f8b4e38021e1c46f08da13d41ed886a85930b244f0433588de394c1e142c98e7e0cd44f580990136338469d82c91c8d27ae720896293c30cd44eac0a71a851cfe19a8d348e7b0fcc283872f88de11cc1df4657858e09a2291c2c71c8d126604a849908dd0cd634d81e5066a13561ff83f30bc617841dd83bf02da05a429183450c7a195a19ac0a7066a1354397873d0b3e37a239ec1e513ae167c39e83f713111cf64d783cb093a126c6018ef118991cbe053833509aa1cf40e581e503a227ac18a872f1aa91cf60f2859f13c207444ea84ed88de141c1f983f7079513566f181e5039e08342cf8d7913ae084c6228c8d07c61cf42768e44866b194c26a873f066a16aa4f6c46f08d602642b083c9098313d426c433583ca073c109820d03a20c544c483f713da130428383f5082a27c419a8e4518e127c60f289d7066a30a2260c1e5039e084c10681d1062a275c35a86c70dba1b7c4f884c113e611c40008099029201cc19a8c7093e7194c25a84f30cc6136415e82c50e6e30747228c6693e311bc2358099013612d433182c9058a340a4f6cb2f13ae1acc1e383cb09f6127424d846713da0f74435815d0762057c1d681c1005127b67208bfd1de22fda4f4c4b50302198a4f0c49d093627a24eac09b06363582435c5150a2e167239fc4d51ac626241fb8023078e26241fb81e503a221ac28a8517079613ec2e981cb0e7e16741ee89d48e7f0ec41d3815b02be082c02a44c1882a183c26083f489ab029c26a8df1066a359226ac0a709aa1cfc19a8dfc8e7f07940e883151aee2dd45bb89e113120fdc1e383cb079a0f741f084730e7e35ec252859d0dba1aba4f5c09b1aa927a66be8ef1194d27866bb876918291b36239849d0d9926de24d83ca8d9b1cfc66b44d5814e35e419a8e26814f029c3c3445b800a3162053c0a709aa116a053c0a70b4613541dc86cd0e5612dc25d8d4516be2d840b38786925f063c2dd44d5814e1b340f281cf13a2) (ReplayFast.packedGroup 6 0x89c0ef4b6386a60ac2225c605089618c25acc207081e17b25abc28316a305b413381e1062a0772569c37102ee2b4c0ba4b4d891e0f225a2c47f08bd2d0e19682db13a92d0635986af070218441594b3d862a099a59dc29f02e92ce60af815900d92006345864a870b0e141c3880102452cde1a586c0966307840b64b2f87a22bd200bc0ab002e0ef2596c3d107792cae103817688c714d42ab846296530c040ba4b27849611140df44db85fe13c407d80dd81ba01fa26bc4db0b06135a592c05906d604fa374c3f907fa1ba2591c303049e06140e349f1801a27c2074c09b01d209ec0a2c14506ea052c2668b2281d3026c1bd80e902962c8e2ae847083ff08140ff82b8964307f410182b8963f31a458bc41d1b912c561c1856902952c4e0ee81df03e607bc11182b8961f07d457d4b0b83ee17aa57cc55b0d56163a577c50109fa0f224ffc1f513fe2bbc57c8176961319fc3604b038a1a117a57dc1dd03b605cc0bb8af7069a2bea57cc34d15f12bee1b98af9849e0ae257bc177061205ca579c1b702e90eee1e883ba95df07d44ff830902ed2bb627984d888a7114c3184ae7824a014a571c17306a605d256fc4f70ca92b6e0d8818c95b3077c1a781da95af10741fa41f983f20ca40ee4ad386062b0a0a6c1df1586076a074c37b01d2158c0a64ac384aa0d3c15c4abf8a261aa255ec18d06e2077a55cc1ef03b52ade0af815d156d28960ac815d14492ade0d58028956b056c0ae80931d4d2ace112806a956317b42f48aab889e18c2554c3750aba0522553c29f04e90d5e019808307d2013c1ab8126954319b42604a9f89ee187a54ec099099e11b2383c3110e0d07ae29987311d861b0c19081ea85f30be431c868495371414189810c90d7141408445c18b823b52061c1250185200640080f88d27158c3494711881e0f1a380c5370a7611ba011c0230e011676011886a876f008c38843a38046167215cc023076d0ade15c83a3056d18b6318862d04a62a5e0f881da952b11cc22f4a93945a26024fbc11111b927d64fa89f70d3a27ba548c31d04cd2a3e0f081da94f7120422f4a758aaa0dbc7704a6986de1b4a4b0c55506de146a495c889019e20b2413c88101a2209a494c8eb12c2043c52e487d90fa24ac089892888c7118c28c4a65810600aa527c18f0b7928c60e885db0d4d28b6539810f121528ae04a8e96944b0b74075471d812e1c72510c4bf08c1283610c81d292af1a744ab49ff83ea05ca4f9c2c70cc1274632986d0931306ac017465d8d92197245bc31d03a51e9e144816a8f370af44ea479187de18723a8c67d0cb91cde0f081688d0307ec01a81da8cff1cc437344b7863a2d721f7c78f0f750f5618e8268860f0c1c30f421782ae1bdc37486fd0e8601fc1c780fc83cf14d428e41e3804e0c3c086419f8c36178208bc67d0b71042e08b85a3014e045c01c810b1ad208540e781e102e606ec519410b8f1a042a0b3c009001e301a085c0a7022e042c0b381cf03c2358c0b98009037630920b3c0390216262208bc039022e067c1ff816711821054397820d1bfa1cec5128c7a833f042c08b8de282cf278c6fe4117821600e43c3873307fe067c1f78791174e2eac23084b702cd042e05380390e5e045c08581e102e6063c0d681bb109e1d5c0f18a2b000e3052085c5f1039e08544e885a307ee0f2c2398d69021611720f1c21503a6060c004800f062a0af439b411780721cbc053821703c2078c0f38173031e213c3a8861b0f5216e44f183d50bba0fc41f986ef0d0219fc0e685270832105c28d815102a6045a3a8ca2d000e310c0d5800f1aed085e45b80010ea200e4053869b1d3207440e78315042a085c10789d107ee10041e583c708e60f34427879b0c3616ec3d385b70bbe063c34083410d8205d43d8827d1cf610c40a980ad16711e6e6e88d7717a22f4c049879b1dae3b4c35948b78ea200e439780a7000622dc0f0817702e6063c019884f191231ac30d85b9053e19f464748b780061d4401c8033039e274439780a7109e322463587a7141a0a7c64747518eae029a3a6c7311da11cf625f845c8e5f107410c89f3039d17661ff873c80731d34053872f0bb2194c527800d0eae00e44ff88b68073029c3a68757007207440f0817303761d34397875093ff0ffc6de8c7513db026c7204039814e1d3439780390bb10cd602e807e80730c544f683f707e6141c6e48bc11786026c4f5829d04f60cd42388751078200e40dd802e93db26bc3a8c751149d27862e7864c8ea3002461d474d8ca6029c2ec872f1c161d340e881e102ee09f44f08751116f0fcc2838dc9013622dc23886ad065a27fa3a8c3ff0ea21ea42ed8a2114ae37ea4f0c0a70e921d362ec872f1c160c5418d88b70e9a1d461ff8750916f194c04d887793f209ea3a8c3f71b7a1e9c1e5849b1bbd1d3e0f0817704fa0fdc2ed83cb08e61912397c59f0e5e176405381cf03a6078418a874f02e60034007818f03060af416289d518d229f4682474f862a1d3c2d38d6307fe1d32397c5d9116e21dc109820d014e072c397874f0ea2026c4f047518e9e174c4f68033000602645188a650a0e0fd420a8e590ea2185a532c6b5062a2d746da4a318dba1b7c3078a7a93db0ed463348778e9e029c0e58a310b4e358c1ff83f30a0e1ab443b86c70dbe07840bb89ed0136)) (q (ReplayFast.packedGroup 6 0x28a45c0866914de02f422285550bae17d43838a2d0ca6296c29984ef14e9175e0ae886102b6235c0ac894f029e18d43238a6b145a14b42758b088af301140ac815b0b360ec437886eb14de02f41e9c6030c5d0be602286cb0cce0be40ae886102b6235c0af880302b2253c03d8597075a053c1cb8ed1026e16c43988a5b0bae268c00c85790caa17241e98a6e8baf0114365866705f201ec2eb46cb82b2253c0ad836f06ce02f43348a368ccf056c02288d702b2253c1a58a2c8baf0574430815b11ae057c4018159129e165c0a783971da21cc42d88a5b0af21c1a2d8c1370b5d15e631a8a2d0a661b0217cc15f1006091c12589a3170229ba022c07b02be05640a7815b0a160be4087833f0fd601142b685790ae613ac27284ef09e225c44bb895b12fe0c8c27480bd0a6215bc21882470496248c2ea897c8adf165c0ac82fb05ee248c49b86470e0d14c62cb83ad02b21efc3d886d10ca617d431a85d689d3165c2c483ad073e199c348432382b2056c1ae8363128219a405e404582b20be4087815f0fd60cfc285807b075a053c0ad83a70646248c00c824705f613a405e856f12fa1bc4222867506ba2504334897f0b62037c040809f01421c3449b8ec70a621a24022863502c20aea33ac2fb048e00641cb8137010115be0af81590fd6053c2cd83b10c5e1824342896700e224cc21d848706be2b845bf44e98a160bec0af8159021e1fac1238019067e053c2cd83b10dd60d8c21883970f7e04dc040856f088a1b4c4be85f10c5d0c8e0ac82f9021e057c3f5850b00f6053c0ad84e906460e1c17882ff128225fc5c0897d088a19a405e84c10ca619bc4bb854d0cea1b42260c15902b6043c33480bd02be1fac222833f0b2e0eb40a7861f09821a744c086b10b5a18d45f986c10f5a1ebc3c787830d962c9a334c5970b120eb41cf86690d232dcc30f432385f2043c0ac815b06460d7c1ae83631266250434880bc8d7316241cf86868d2316241cf86110ce61942343c6b30b291a162cd83b10c1618ba191c2f9021e13a40af81590fd601ec0a7815b0b360ec4191823d049624cc4be862f0baa17c4306860b12b6259c05e84430aa21b4c33ac69d0ea50c8e17c810f09d2057c0ac87eb067e142c03d8597029e10c41cb87b1026e16bc4ad832312fe1c1c31a869d0baf1b044c0432385f2043c0ac850b02be1fac0a784e9067e0e5c09b85af12b617544be84650e9610c43d882f9067e043c03d815902b60e9c1d8869d1302069436086390bae18d449b887d0d2205bc130820b03960c8a2eac59b0762173476a45af8036110c04044e982b21bc4377897d170225fa17cc15b05f2242a254c589073e16845b942f982b2056c44583610a160d044fb890905fe13c435986ed02b6057c3ed8159111601ec2c4814f0b360ec41cf8be705f2163c05e8555095216b476a89070496186c50b44a982b2056c44585550dda057c3ed814f0952241c12584450862146c3d186b90d1112a60ac815b11161554376815f0fb6053c2cd83b10c5e17c436987b90f7a1efc76384310d1208f435c88b50f06183421d88f285f31bb40ad815f0fb601ec0ac814f0b36194c17c85ad0d0e1e5c3d187b30862090c11e824b115222d44838a350c1617c436780bc85f3194c03d8be70dda056c0af87db0b2e05640a7859b0b220ec476a8bdd120e186c12585af0b6217542eb843111c6227c49488a90f7e1e8c367868509d20be405e863511f622fc34883c10952026c13d8675036527de1a086ed02b2056c445836102be1f6c285807b0b2e0eb40a7859b076227dc35880bd17ce2e2476a861f0caa2f7448386530c6a186c12586cf0f6e1efc39884310d820bdc29588bf1717191c47d4b8980f6056c0af87db16fa2c1c00d801911c6173c44f4b7d82be05745be85cf00512df60af815d005527de2c4839f13ee1acc2c749f782b2056c445850b00f605743348667119603c406786b316b501ee2c4839f0d3601ec4fac58f0b4a16524a9c15f02b21f94125895091b705640ad89530222236a41bc15902b627da414c15902b605744148111106d20fe484810f12fd1a7608785331301142e0ac815b02ba20fc087882e80f7057c0ac814f02b6166c1d8815d017a1bac5bd869d129e200c53988d710c215542998b7d1712090c1258247047a142c53789a313ea28d476a85cb0b9a18345388a5b14c613c400d844300b61bdc37e807a9713056c46b8a730a660d2c0ac894f0aaa0dbc0ae886102be200c375814f0b360ec45c484310f7e1e8c36a8653171629bc76a85ad171a29c42e48a5b088613bc28d4b8d94e6057443084f10d121adc5de4b8b829e10c43ca815d10c2057c4018597075a1114593851b0b5a13c430f8a70971305644a7855506de0574430815f10061bac2cb83ad029e0bec17882ff05ee268c51b8a7114522e0453784451712187c5b586530cde29ac36a8a6d09be1d4a5c4c5ad0b9e06fc52d879309de1e0a5c0c59b0762172c76a4b7d82b2056c5be80bc96ff01fc37e86e296fb2dec34e86c90be2166c1d8862f14de2ef430d8bb90b422f224b4c0cf05e225a409f4b7b82b2056c351869f15251a760ac815b0d3a27de4fb8954816702cc0844b7986020bb229cc539024d2dde1928279000207725bac4ff021913a627486370d092dce2cf865096d70c34323865496cb) (ReplayFast.packedGroup 6 0x13c417f80f9013e12f4096838481f3048c293863714d618e4514815d10c203e40af8803011e274c12186350b8201142e98597075a0e9c2c882bb096605841e081ed14b616c439c41238c6a057c401808f13a6090c09a8a6f0dda17040ae88610b2e0eb40a786550d961bd42e489a314b60bec2d8839681f3057c047815b00a9023e31a85c102be200c0ae886102b2253c0228597075a0e9c29486ed0a66023c1c782470496268c53786f50bca149c52e863909e210fc514816f0576027c09187250e4204bc3a180f8811f14a40af880302b2253c02285890b3604d453785e514ba10fc04786fd00fa015c02c805b13de298c306842c811f057c40180450a5204d453785e514ba17040ae8861075a0e9c391808f027a027c5148207057504d629986ed0b82057c401815d10c205644a780450ba6165c1d6814f02b604d422285270caa1b2c2d686970f261e543c78137086215fc17889a302221c1c3348a5b017a13bc2aa86f68b830d2c5394163849611140b145af888a1ca434b458f82b2056c483810f12f915260ac815b0b120e7c2c780bd0b2e0eb430f850b008a057c0ae86230b96172401885af0a92006400f880a8b5f05640ad889f021e248a2bcc5470af115fe00c80808af3165c1d6861f02be200c0ae8861008a188c2e585c9134600c400c8549960e2c143648afe8a8f166c1d8868b0a87169431845278a4e29c2294c15902b62a4a293c15902b620fa088c15902b628dc49c811111850f4e1f3802a871316a42d3865086c7185435c434582be05644b3881500b22812117c3b1073e08bc2d382328687166c1d8839f0c0e18c42d1823085f3092c30e41338d92198a095c589073e27d2090c473022b09f432740cd8a1a0fca050c41d07e101ee03d86a10d3e260a03dc957129d01162cb83ad02be05640a7815b02ba01ec02280a1022a044c41287d302562234378824b088a033409085f1026602f41b186d311221edc3dd87b30a4e0d04398878f0dca1b040df84f10c6a16b432a888e8267048402280a1022a044c0ad815f02b21f4c308860f10fe01c4442805d163504860ac815b008a028408a8113025622340ae88250b120e7c09086510ce2168433980f1111222040698b5516a6186c5a7412180f61ad45e640cd808a028408a815b02b2044c2c4839f0a86151c44480bd05f2056c02280a1022604540ac8545110a151c30780bc8143057c0ac859b076203343f280a1088a110c4a885c1128d028602288290142236c278813302b2056c06688830a52057c3f2807b029e166c1d88121017a151c3c1857f0f7a20441a1862f0be21b4c1c485af068a251c00c85d512310d0e02288290142236c278814f02b2056c06688830a5204cc09080bd0a8e1522090c0451052028446d84f1026605640ad80cd110614a40af87e5029e166c1d883430afe048431783d28243166c1d8812102b2033409980451052028446d84f102b6220c294814f068615262bf815f0fca0f4e4a98015068b20440404343808a056406685430a8a25344a4860f0b120e7c17cc6710ca1037e2d08650814304cc0ac80cd008a056c17c80a101be150c2a3894d09d202f2099c159019a056c2cd83b10de21bac4a880bd09523b52050c159019a056c4418045105201ec2cb83ad09d61394277894b129a251c27480bd0266254c1a1861f16d619bc49a8939106e0d1405082f706d21bca1a1c15909d2057c3f2815d0b9e246400c86b500522c1a099c59b076204ca17cc15902be1f942cd83b1088a110c4a889470267172476a40df808a05640ad80cd110614a40a787830f5e01140ac815b019a220c294807b0b2e0eb406f86350caa16842fa40df82b2056c4418b3712a90336099815f02b6011408887d502562364222824b02b2033405e86eb01be1524414807b029e20dc358852717ce2fb430d8bdd05f2236c17f84f10a361e0c35d87a10d110be60af815b0faa2df4583801b0032234c2e788968267057c0ad804502221f5409588d9088a092c0ac80cd017a1bac06f8549105201ec2cb83ad029e17c436987bb0f7a1e3c0df85ad106e149c3c184f111b6195431a87b70e621ef40a7815b0a4e1b043c1834509d622f432388d48257166c1d8812a819b056c02281110b360ec406683d311b103360ad8045022220a403d85970b120eb40ac839f02ba0be435c80cd11b619a427488c301e2033c5ad86d70d2103360af815b02221f5445784450de21524414814f09e204cc3728727019a2c92099c15b02650be62c4839f0c221a1a099c52711b9037e0af815b008a04443ea882902b20e241b78131025a0dac1b380bd115e230c342866911b2236c222801509b50116022859b0762037c537812b8c5e04862cf8ed4823f155453440df82ba011443082f914e213c417f857902b6235c0af880302b2253c1d6814f0762092c222812100ce0d0c1a3811f1452274c06f801300323b3c4d1412182ba21840af880302b2253c0ad836f026204b41b58367017a136c4f78a370952004c00c8b231345019e09984450496146c1cb8121026e2b94033812b01f104ce1258132826b092c17f834b0bae04ce09a8133072e04dc03345d7869614cc222824b09e20bfc28d857f0262204403342f98af201140ae886102b6235c0af880302b2253c03d8597075a053c33382f905f60bc417b89a3146e))) (q (q (ReplayFast.packedGroup 6 0x19f463e4305860a0422260c46d08e214d425944b18412080415c444981361122257c16b077a16d432144878636099a224c2df04ed10fe16e810e885f003c62b442d813609da20fc3211c790f7e1428a58872f00245fd438d899211b21c3c33113d50e1628381b286c712c42c584ae86c305ac31d85bc86bf0efc32285db02d90d7604a8b3e868714347244341863a01d219fc3151cc10c8e1428319863e099a17fc00f18a50be60078c5485ef02b4778811d03c2014a179c19318f90bb6375896084871bc42d7423f82a229d211ec37313fd0446223811081f3092c07c4067847e019a0f6c303165107ae1118abc838b087c55c40b389fe02ca0e1c1c50756070a0f1c3df1699069604b8a24830b00dc55941638a660692047c097011d01161bb8044829f13f45b5413d806e2d92098c09b08d904be189886a825b0ddc57c412b8a06078a091c30f0211044622483c6821f025c13b40f9888a01f40ce82f881bf14842c0851e817b000407f89ad0d2603aa047c2e104ed01ee18580bf056901e6103817280cf17dc0df40458d56156c2ca4015802a1acc2898bcc802b165c1d6815f02b6019c46b87db002a091c125889f0b1e011429386f50b96151c30f4045808a019c00a815b11ae057c3ed824b0b1e01e4123889f047a22d41c781591116057441783ad073e13c403d80fb0196033c06888cb1202061433b82ec80f7019c00a852902b6057c3ed82431152011446b824b0b1e1794475852f071a174c38a8731011e1b0a03cc15b02be1f6c123889f048622a40ae882f075a0ec4009801b11c6173410381c8802b01e40ad806711ae0564445836102be1f6c03d856b011e037c05e80f9002a01fc384810f0f66274200ac15d02b620bc0af80150fb5043e047815b00ce235c29483410dda0564445836102ba20bc02285d30b2e0eb40a7870b026e1cc41cb86bf05fe18d42fa852681f305640ad80671116057c3ed85890b36015c02d88f3085e019c0ad81591116057c3ed805b11e6016445a80df017a023c03c88d7008a174c2f8860d023e1e442c740df82b60564033888b02be1f6c07c88f301be01641b188b481bf019c0ad852900f614ac47d81590a5e24a42b588d706821bb403c888b06c20574417815f0fb6053c06f40f982b6019c294807b0a5623ec0ac852f125215ac46b83410dda01e4445836102ba20bc0af87db029e016c06fc969119619a429382ff0dc61bf403f801300361a54471407b8a5201ec047c69b0b120e7c0ac815b0a52019c46b869f13ea02f203dc15b00ce235c1a086ed00f20564445836102ba20bc02285d30b2e0eb40a786c30f4a1ebc3d887b308620bc417f82f71196149c45f8669017a155436887830ca613ac5c585f480f3056c03388d702b2222c1b0815d105e057c3ed80450ba6053c1d8857b0aea10fc222843b1252163c47985e50a52229403c86c30f6210c417d82ff113e149c2e5844a80f316240ac815b073e1a6c34f80bd0c121652033c0450ba6057c0ac80670a16043c3f5808f01be01ec1c383190646149c27885290d3a06943d587ad0e861bf407c80fb001601e207cc067021e05640af87eb0a16023c06f807b008a174c18c869d0a5206943d785b112b61eb43c7835f12660d744a080130032248c59185ad0b9a1a5c2c740df82b2019c08786ed1301023e0af815900ce043c3f5824b0b1e011411e893302760d0a03dc15900ce043c19f850b029e056c03d856d0ae6139427584f109de25dc4b8852712b613a42b780bd08622dec298407b82b2019c087850b008a174c0ad807b05e20bfc4a085270cd202f4294869d0d622dec0d287af0f4a1ecc047854d12ee19bc2a484c10b1d023e0af815900ce043c3f5814f0f061114368858f0ca6152203dc15f02b2019c08787eb067e142c0a786e308623b441cb878f0f6216c406f8675011e01ec34e851a80f7019c08781591246256c0af87eb067e01142e9859b076215ac07c861d0b1e173431885290d8601ec304860b090e259a07cc05702b2019c08785890b3617c420f842f12cd023e0a78067067e3b4406f815f02b2043c04787ea81bf057c0ac8067021e1fac19f80450ba6056c21f84451252163c2f2852903d621f2047c6e30dfa01f2033c15d10c2048c29384f10dde03e42e0815f100605644a7814f011e29bc125844500ce04c4096836b06ce136c4f781110026006400d89a314b6171c591408f82b2253c2c4815b0b360ec41cf808f06de0dac05e89ef0c16037c318408f82ba2184091852709e21bbc07c808f0b8201142e9814f0b360ec409585ad0c6204bc21887b10a5204d629986c4825f057443081230a4e13c4377808f0b82057c4018159129e01142e9814f02b6090c11e89d313de1794305852914ba02f429986c5087e155433f412b8ba61c6c539412381f2023c2e0815f1006057443080450ba6165c1d6814f0d96048c57486550b5a058c53786f50b92268c01880191601048e36580f9011e17040af880302ba21840ac894f008a174c0a7815b0d6604ac05e86eb024629bc1258067086215cc3d886c514e5048e0ac815b0d6604ac2bc80bc81f3023c2e0815d10c201142e9839105fe0bdc2938a2901f2191c2948a6b01460bca07cc15d10c20bfc29382f10222165c550408f94e6057c401808f13a6090c0ae886102b2253c29981230a4e) (ReplayFast.packedGroup 6 0x32b46648723199a1bd4484427f80821a1440a851104fe18b434588618b523482345c68500822054288827f0d1621846d1468b80821a1440a85a90c5b18b467688611aad1a0e34586488c5b1a0c37a8cf68083240434280410b4e18b46ae8cb71233024444fc00f1a0918b618f8115822a02446518b5d0b4a333208ac5a5063e14443168a2116ba33b2020c9010a221a140208115196e34ec73e845f1b9611cc157864e822b01044808511063e04540488e7d08be332c348c4730da9045618f851104fe045400085a91a9a2f2458741158a220c7c73e845f08e6099c08a86be8c5b34840078d728083010448085110d0a227c65b8dc71b9202446828a211b9a24646e28e7d08be372c348862c9233144465b80911a0a28842d08dcc913f010448085110d0a0c8c44f8091198e332c6648723199a2464662845f0d2224262d48ca291b7063c0c6489f8646144422f8473126604543ea47258b46383213fc71f14423472020c9010d0a174c020827f0e4a23cc04889230b4a236a392c27f12021a143928cb70122227c2d28dcc913f341425f87188e4b09fc48489010a22227c04885a5199a1c942d38ca2913f16942d3889f001e28846b9489f9a4233b4392c193113d09fe34280410ba6240413f8d3b11e6352418f80910e46338434188db0b5223aa13fc9010a221a1413f8cb7012234145108dcd001e18b62d48d5c84ff2404288831f160611e423a862d01222cd466483f507e61f5421a8419023209fc392462d921216b43428459013a00040fd8929081218b42f44933863e386468f87230d06387c2d48d709217167c6a2490992122404288890b198a02442d28d1914423832485c59f12131a144808909123202442d085a31216341443f8dcc9253000409d868103f60dcc573833692471dbc38c4919996e33242d087231999242e288831f1216348438f8d1c92170c7c288800f1ae61c7c6b746bf8d7e35c43418d1e921314446e28cc51c160c7c048871f1a3238342d4800f1ad5241e0058ce0920314445a248fb801a355a40ac31f06423602020c001102a07dc02048f39666327c40a8cc691d735b45b788151a69236e5e488db1c2923562d08e1a8d0b237446a85a90126025c3428c9691ab235446e88e38126333246ec47f0919236e40a8d4c91ab235443f88d691ab025c23f873d08fe235246cc5a71991235e0498097192d23565818d2291a704f462e48cb801e3482461c4bf026522fe14f8b3b02ee06dc590832d05b62a9a45ec3f70bd922d61038e8c915f16341ab48ab8d661abc558839d056522063258af3110122a6244879c914b001c624489f80022d7418a873703b915963a985650d59225e44783150cad223e0008b4103bd0486287845f02421f523cbc73d058e12fc3cb488b83c217aa442c37706651d4e3a986b2910711cc32747918f223aac15c488189fa187a43fc50f144121f6000881503ee1522435c519002901061cf83a7008121862908718907f0c7c6d945bd84fa16f43264837831e01e2417c779098920a610383e8902b00040fb8afa9017143473e48039bb2025c69547eb8ca21ab23f2c00f19f11f6e39b81d68fab00045a847bf80022d5a3ddc1e517291e8e190871e8f431444190871901aa046a3cbc26513e61a2623986888d23064c34847958d1209923b2c2c70ec91c8e28887228f2307cc15446d59cf2193a0b2c6d5027e05943df477583ea05da3a9c6ad0e970ddc3284739855605da39ac00d18d51ca61868a9e8e470c7c38f47218cf6192a38dc00d189d1c5638a80910132330a38acd17012a325a386cced001a314a385c00d18d11c261438d4a8e0f003464146f78326182a37ac31b04d206040e9421b84362562379cdc30126330a2b7c4090add12be2448289095d1bbe2448cae8dc7066c30540d9863609a406c845c8d9f116408546cb995a024c6c046c58cde16ba361c083009d1afe6e5809319951aee18d8e3c8d7319f425f89f28d63002c627469d857a28ea34ac00f1aad1a4e1fb819e8d2311cc30d85b902d61a2633d87748d0f0c7c6d24685801e328a33ac6750126025c64a46759a06024465a466f8b16164c20983568c2b19bc04d86148cdf36dc04a8cb48cd3342404c8dd68ccf0fdc1ab466387ee0fa2322ccff013236b231cc41500e518de04181068c5f11fc1de46239aa20264671461d88fa123230ac0931975183e2b381488c1b11fc30641a383461cd43ca460d88fa32ca27dc4fb09fe2992305c28302d516f633d85bc8c13365c18d8dc08bcb0a0c45545db810600a22ebc08300991756658809119f5173e698809119b103d618d81d0815703d405545c99a5e024466a45c783261e9a1b0c19b06c117060038bfa8b6b165468b45af810616ba2d8c33103b916be5328123824600b2083c107005116560038c348b1f343c0038c268aff003c604457b89120efa2bcc007187d15d6000857485ef000414482f68aeb020c722806d06ff0dfc0a445738a1e29ea083c1070212140c016453f809a014429f81268adf10441d1454982b6057c02645478d6e1912298c18f02d50bb60a882ec8a5f1adc3534529856e0aec198830113a9149e1bc80228a430c6c06c82688a3f320c23e8c7a8a370c6c03a450b86e20ae21a8c351024d13c6163826489d30c6c73044b38b02160c25944e58b1a164c25944db990a)) (q (ReplayFast.packedGroup 6 0x2f04213806d09521cca0adc5970b1205640ae80eb01da19dc268401582b616a44eb87eb02b6005455b85970b120e9c55a81a5013613640d9850712fe0f6443584c0874f056c2c483a7073e0ccc2d386510d5d1fae2c485910a32275c0ad8589073e169c3f5497f8136056c00a8b3b053e25824becaf5000a2c6a214c00b1635056e4be842902b600041d68159073e057407580ed0cee0ba24becb49001e2dba214c01502b610a45b7486b9cae0f1a214c001170a10a4309c00915e910a60f0815f02ba00a40b783ed928a09e20adc15f02b2056c1f6806b0c262ce2209c00f16910fb658d83d3801a2dba0adc15f02b6013c1fb85890b36109c59c897c841702642c483a70b220e7c04b886a802b07840af815b074e0ec41058413002a1c44027803307a60f644d1897e87b3165c2cd89d287a7057c38883ad0b360ec40ae83e3005207042d386310bcd08be33e8a08802b2ea4209859702be056c2cd815d009e00cc00a83d3045e165c2c4859b07da260c21483d892ff25fc58640158826057c0ad804f0066167c00a850717820fd4254c41d1635005600a84a90d59275e2c485910a3a0052209c41307620e9c105840f175121ae199886a93a7168c1f543d987b22c6a4e8c01f0f99268e002800d15e10f660af815907b1005600a83a7073e0ce24c1cb2f17710f6649683d90fe6018c3f343d982be05641ec4981874e0e7c1998014882716442cd83b9082607ec0f083f7170a074418a8e51002925fe57589d7162125f65e080a1163525de188897184aa071a256c53b095925a60d4829102e9259e577861e92c3062413b495b853e19324aac4f9021124e60ba8ac302ed112604d857d0892053c14f8adf026115f630f8a9f09fa11b22b8c30b085913e627c84ff08d90fbe27f895487270f2c1f3437b82de193a0a3c37b01de051a0a4c93901de05221c5c50f0a26381a0dfc57d07260e2c2b885f3037e0fbc3694959800209e24abc1b502e524a614f89288a6b125c237450b8602142a293c3010b62149c75041bd8d661abc2ad85350a31023604681bd07ca00c24aac0bf0211254e2898c9092a3143c2898df6929f1dbc6a6494d813611ba169c29105a610b24a5c09b099e0b840794941859e025c4a0810e929327545bc89ea928f251c6b28d67090232824a3c947148232924a3c48908fe35ea4a0c2d1061603aa49cc097029124de0008ea0926707cc0ee460f834e24ca19dc06b0c1e01ba17ac33b05e914f622b863088cb14f409342f585ea119249ac2dd031924ce0f7817292532b4c13c4923893611b23bfc77f0c99084e10982191af11bbe23e86ee92330abc0ba424382ae090a11fc6eb047d236e3768f0480cf10e4033434f869e0cca34ac9230d2a236c18a831b1252002c48c492990fe368a48cc1871231248e2d4869492331e3409d8c7e8d2b246434a88da9233236c18a878d001e04ec6b648db8a1e046c06a8460823b047446d48f3806a2c3a34ac31b0d2923ae0dd817491bb00dc0ee48db84fa031a44bc5a71b9103660028c1e8083010406c88dd112d235e0fd85ec91a73604461c09719ed225e46b8d05012232da447c1ab00f1220e2d38d9e8f2f179c30186ac8f230a9457947258b4e3522020c8dd00811afe13482bd0593236c0b4404181b2010409082c90eae14c228fcc0701223002164c0410d7d04866708091193d010606c81210a62147c29080410a1e1b3c16483f307ee238c07a45219a420244666451f81b2148428f86bf81b21afc3c682c88d7f174c43e88f301223382290c0d90242147e29886f50b521482090c0d90a1e39f4090851e8a6333dc0488cac8a4333b40488ca28a3f347c0488cca8593346c0488cc6854f09f429841c58c360b242db40d981b207142d4848d08fe21fc46141c5801e03646ae809311ba328a06cc2a7038a0364239847d0a3e0b1c29086859476193a290ce471b41147e6d18e1f06361b5206cc73d038a0a9c06c8da2854f0714065845904c2027404f800f0b52355c18d87571a6a398435f82670a4209f4441845c838b003c065845904c20274153868500820004392847d0f22225c00587971a962f1428f81c5111e061a3c8cd730f2e35c2392c0cb08b2098404e80010e4a225c32b800b062a077c0c3821f04462c6c3c88c58912f2f246a68eab038a2c4c447c32f0f211c9639e8d728d0b072c2d4878d0d090a9e15385a5001e169c6b9865700160c5446942a7891a246439285ad008223ac2d580cb08b2098404e889708e601045e482a70f1a3852153c001111e07e4197864f054e0ae410f8a9691d723ac48cc00f0b5218740908d708e4b003c39248eb801e248c48c4725808223ac44b87251ae5248e14287d4923335c470f865700160c540c38c8291d716842d48d6a91c707842f648c391c637323d0c5a91c451a164758d5684ff0b1c4614041808209fc3428dcf0f42348c0488ccf102a1d5c6a74909801a321a40ac283090d1e86020800f1aea16a443f8e2284ff01046d2804104fe348c04888dd199d09fe0208685001e35d40058c871b9e061c2d483150cae388a020c685120209fc0208cb71232169c6ae404184fe169c0204723800e306208ac69108bd010613f86850082205448081148d171694690462d800e307a13fc68504fe01046c08901196e02443d08d0484ff0104480827f0122) (ReplayFast.packedGroup 6 0x21bc47c8aa3148e25bc1a582390a660bb208fc8ab023e0a3c481890511c220b445388b311e22324444834904720bb621b82f105d90a3e0a980a310ca21cc438886d0dd61af433f87ae810308dc12e825304be1b7445580811516276c43889c712060bec00f834701460a3a040c6ed0d7a1eac3d687b10df61bf42458081105a229c44e88b302aa0d2417d843106da2412040c0a310ca1f3c423844301011b7656286dd158e27644de8a0f10de23e4376834905f60db43a6816295430c3435686b306ee0d3415c862b0c4e199430f85830ea52a7e32782a1055a2a7c2f685e9089e19245508537074613dc559ca990a3122ae296852b1205047e245876d01b61ecc3d786bd12f2047c56a412d8bd204b430188aa9543193c15685e90c920c3435686b306ee0ae431386650ca12a7e2f685e9089e1924327830d0b062a7c35686e10db218ac15c4a9f8b0617b42f4844f0c92193c186855b0d5e16fc30f8543073a2a5e12983338d020cca549c00f1a2d0e26049838894eb0f8c3a288eb037602fc01844ff87c20f2427f802a85c30b84267842d036604c402285a1029d17762ab84d90b16147214dc15d0a4e0e1a14ac29505360ae20a4c55d02910e4e150849f0189030630d85dc804b1c442078b2b040e01e41ee83e10726009402a8355018211920b8c2b9085206d40b8423d827608f43404a738066020c19d4a7182be114c58549d193ae24d24acc33112b23a821d8c3c70bda0ec42f346a38d4618021bfc0ff005501be036837f00dd217e00085969087217c06b8842932b110c373498b81a2034c49f4863918e23e432d88fe8dbb055c0a987d68db31b6436e861f075618c240ec36b02c90cd611d80190669201e6148041188515362a5854d13750c4e28283130c3d1ff64c5836906ca2652309c61313a2201a309c01d0032218a067c81d0fd21f343fe836d019e0592306c6130c1a36b21b7c36f0da129be2b086ac94d70a243ce4a69801a2fe2022c9d50cf216940224a65893611ba4bbc2af1d1a24644bb864c85330a643cc4a63892a0e8a530c207081217b252ec0ff01d524a614e892894b70d540934a418542023a51dc2a104ed28de14e8b2a945b0a7413c841304ed28a614e843e944b144c7244a1781260052504c31d03a1281622885ea93ff026c00a42eb85d60e6415a49f798e631dc3678c6e93eb36646d089ef8c3a362a4ebc2910045274e09484b501e523b60ff8ab08d831b04476848a8a170d3428544c38dca1de426145718ab2111c1d143c187820d5a09cc13f027204d2182c95509fe0c142b84493881e26ba1c6c49307191a662e1869887df09ac4fc424f82ea00bc1f783c883bb07dc0af81dd03b605dc57b824f1271252e18781c691e70f4461a45fd863a28c22e5c0e9129516ce12e85cb0a850b36177817b059900f60aa852d014600f20d1c2e7003a16cc0d141658aaa018c2fc816480cf019c031836b11e513be21c85f700ce3a44210439586ce154c09f401b80360bc427780fa872312541e54217801231020cecb27033a17f200ac015140503f610b8391072a037606e80fc93470c4415c499b893e2a6209ac34b026919fe2a884370f0517360a985330cfe058a229c25d0b9a114a4c1cdef063a362a4c0c0911c8125fe0a8843b00b625f62a980ae922f0c4c2828ea4908b11341d145f58a0a0c4c2fa48339066245c42380d71089245e06780d1133520ce490883301a6245a3b1c6f10ec517f622285fc8cab366c6ce861b1b3d070e32a81c3038e0954746421398be084c6ac4939869a0dcc15c492992c205d231ec26708be18f435346a18d420742479ca61027d22fe60f888b9b8a21ae1e88db48fd7158c26846ef8ac603ac26b4677881e0f2a0a3c1470295184e3778d8d090232aa306c60d1b25020600e80808bfb092c03f449d812a0e2624e84ec870715a41c183888b3b186c2fe459b812203fc07641b1835e06c415c43db87b60f1a2cbc49b09d916460068c628b130d3415c4015802a24a2293c0150a4d142e00a850a8adf005449c4549802a22fa260c0150add12c600a88f2895300542584429802a2c820ffc01503fd104e00a8ad2829b00540a6423d802a08f2011c01500450f6600a859c87a7005477543b7802a0eda1d1c01507450ae600a82b88763096422943ad85c209ea1d3c25d02e5056e30c888a82b324ac464401582b610a40198159002a15221a2c49f0542193a0adc15b1691057e0fb817282b3057c0ac818516de056c20942e5850a05aa0d2c33104f5057619889d482b7056c04b81a502ba2dbc052800d1635082e20e873282bb05744c0820b00660b92105c20b0005060e4c989b900c6249a0aec3a702b2056c0ae8097068a03ac15e850702be3a14038820d0c26057c0ae8029031e060a1d3c15b034a2dba1cfc2bd062a27521a2c15b05cb2c6c0d283d282b72e641cf834502b602640ae815901d6057c172439f82b602640ac815d068a03ac15e839f000a2bd21cfc15f02b22c6c0c28e4717090d160ad809904c20eb40ac839f02ba03b407584cf05d10b960c4802882b709840ad8bb500020eb40af8159073e05741d380f105ca0ba40c4818b005201ac4be42e582ba05641d380f10b12057c2cd859107620e7c17285a517821464213850f00da2c6c11a84a906890e9e2cb858902be05642cd84d10b4a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x265c176899886db0db44e141bf936627244d389bd138e27140df85510497139c109406381a2167c06780630bce1a0c0ac864f0c920c342d183470d1e16b402c85d30c6a1a6c1d185410ab61abc02582b10ffa0d24254804904720cb4038809f088626cc4908991138a2c7c125806688870e9c46d88a30cb622521d3c9cf0cb6267a031c64f0c920c3402c86ad00c61aca067c0d10bce038c35786ad019e39c4554434787de27e41b882e885630dcc01140d18c9e19241a38729074e0ac4068425384aa3b3206ec1550a96084c4878a1f0a5a028c02e80fc81a3193c324830d00b2094c031c3770951006629680a3003220345448a8d14fe27ec4ae86ed06d603444bf40198de200643f988050fce10e41b58063101205542a580d1015d006612482fb003224b422280dc8563193c324830d00b20a8411c864f0c920d1c394830d0c3e160c2c584430d650a3e3e787c10f961f2414787d084a7193c02c83530c920c3410382b11532094a221c1310a3110ee462865b11d10e9e3278649061a01641a387290c3e162c2c183658d5e04fc356424b858e1a1209fcab3047104be26f82cb0f4a1ecc3bc86d1025e04fc06b84c4827f1bb4449898706ca25b2097c6ed148a23441b28a5481630d4c18682b906b618d405880cb025e0b2c3d287b30e4e1b44557897b1436018c09f412f943225e456a881d155902c609780b11dfd0426125810880fb0b2c46d87ad11e222cc3ec888911c21bf4031823b088601f21b7c353061a0ae41ad8635059a0dbc4b78ac51582291c47c81510dda04d412482ef06961d32166c3a705de10ec36888ff142a2b34565834b059a1be40a9876288771edc3dc87310df20b34458816314250e9e526893f13ce207451e436f86a60c3415c835b0c6a032c097809f00920dbc46388db14950dbe06b82ef0fd2221c4ba8973049612f21a4c36f137a266448f80d706910dbe1b686d10f6e1ef439887030596271c4cf8927030626e406b839486db27244e789bb139a228c26f86ed06cb10e42e643499386247c4c7881d13610d1e327864900b20d4c18685e7068e0ae436d8e530d590d1e10080588667137c10942ed89ce1732165c52b0d79084e376852b0425094e35986af0ab614642c5858d0a6e187c2f386d7047f0964318423986a6081c254832d0561084e37387310d79068e0ab84e1132905662c085370ea5052606b8066825b0bbc0bd83650595047e1c0802282130bbc0bd81a2819f1ab429b855d0a31020629b8557074501de35686b30dc2162202cc5e90c9216fc2f681090d5a14dc32786af010217a42278649061a174c31a869b023e187c2b883a30ca6150c2d9866d0cd615042ae823704a6097c0388149054209bc1a8823901e6084c0ac8c5302ca01640aa847708f6028c09686ed0d7a1e943d587af0f661d0c3c180770fa60dbc3f0407780ee10ec07d82fb11310166067823f12ca0164500423f80b6017449840cf9026033c3fa41658e2e1f2c3e180630f8905660b2847708f6034c051823f10e621c443687cf0dd6056211fc8430dd60bb406b823f0f8e10ec42b42ed8f86210441d815988761732069c159104e035c0698824842701c43588c9682cb1b744c5883d01ae21620a4c5ed0212047c2f4844f0c92193c186861f0a86094c1ce86af069a0cca096c8f71226224445c88cf06d2059208fc5ed02121ab404085830a6e116428c41098bda17a422786490c9e042429b855b07461a3c346812c821317b42f4844f061a1acc1a68377057218ac31381090cca1d4a084c5830db102062f486490b7e020435986af0cca04b2040c081096a042454c864f0c9217a42df85ed089e0c3408f839d06ee150c356861f0a6e160c28c411f8c9e0a841a686490bd20c3454b82b88213193c1a683150c9217a42df8081096a17b4227830d0ba61a6c55085370d560d44084813104d609bc198832d0572189c12e825304be08e40a480f1068e01c4109811f1a4e33e45068c54823f12d441982ed01ae034c30f88350b52047a109c4b5029204c432485d30d36084c41382ed074615046618349108621643e3885710ba1bac21d84df0b990d26051898a85db137428082ec868f14dc2ac85188473141409780f30aba0e8a109c131029201c40788c551932349c67c8219109a279c05188ac821317b432786490bd22a8429b83510d560d342df8081096a0c342e9869b056204242c184dd0a0a140410986270c0a169c15c850b06ea03c40b981c7047211b42ba870d05db0bb406b80d3107620e4412828f10810bb641382ed0a9e0344421885510ae217437584370b990bb649e893b12860a3e2a584370dda173211cc5370a31084e22783a70c6104262f6864f0c9217a42df844f061a187c2d98172810317b42f4844f0c92193c18685d3153e2a8429b80810ae20f641d1855b0aba155c357834d06a216fc30f86530b5216942a185b30cda08dc129825f021205cc158410980e21a6c137833101e6042436e8cc30426028c48288b311e22324444836d12560592109c85110b6211c08fc17b042502062f685e9089e1924327868f01020e941a686310c061aba040c64f0c9217a454f8aa10c921a3427b85010a0a1a3c26e85ed0a6e17a4227864f061a174c31a869b025a1abc1a880810572112c28589390c620dd42f8811f158a2b1c4ec8a0f150a) (ReplayFast.packedGroup 6 0x179c06885ad0d061a3c031803d0b8a006c2cf85a30b860d1c01886b30d5e055c071811f05660e8c024835b0866006414584d908b2032c0258077008e054c00f809f014602c40b2805b01c2058c1c782ef0f5a00743e3405b81f2210443a80cf10a5007e296801f01f2019c245876d0ee61c9c3c7807d130a294c1ca805b103d019e2b684e712be2a3403389fc803f14b40a980e10696058c17786c10f4a15b427387270ff624ec59289e48033193c324830d01a21a0c2d1859f068e179c031868f0062055c1d186b308661abc159835b00b200f408f804901c6170c2e2801b0b5a174c34d8019156602c200cc0710c6a012c03f815505f6034c07080f901b603f4051801902b2007c40f80dd15a10386376834b02c61eb43d8878f086201f411d82470fed034e069807680ff0594070807f048e00743d682cb026a20aa070c0f9108221d442e887110a6035c067c55300cd01fe14787cf09be1f3200ec6fd0f1e01fc03e801d10cd02c60168a9a8063193c324830d00b200c404f8238808f036c0b187a50f5a1c9c3c7807d008d01de03b80b111ce1f7c48788b90212233a02ec5610e9500c6068859f0d0600c402e80818d5a15843a9405d80621924327830d00b20d4c2f380d10d1e1a0c031803d056201242d1859f068e170c2e2801b0b5a174c31a869b0102155c355804b0866134426c845908d2032c06780f101f2036c296805d01c203f424587770ee620443c7807d103e287c19a887481fb13ac273886880bb01c402e40db950e2b24525881b0212284a02ec1530c6a14b407e824902921e4c06d848b09ce27f402e880e81fb2614546881f143e2b741b5805b09ce1bac4be40f18196174c29981630f4a1eac3d6872715fa1bec3c780f100fa011c245856d09ce20344fd8b2512b9011e55289731492011c40c40f18196174c0708375057208dc0f88621069e09840788a11025a2922078c48b09d6139c43340cf819618d406780e106ea051415c8057046e03c447a890f122223943ee88fd10621544273801d0a5603f2078c6210f121e4c3c587b3026e1cc409782cb01e203e2097c7d70c2601fa078c913119e0da42a885f30da5033e31a807100ee02c407c87df121e017445c40b18d7a0b2c2b588fd11de22c4033888680ef1e943d687270f1e01dc03ec2490c4101de47a88cd111a1f74023c05b072900c6324864f061a01642f380d10d06018c02485a30b3e0d1c2e185c5006216143a980cf0096011c28c8edd15320264016891701a6325a023c5e70c920344347868300c600f4327830d00b20ac4024859f0062033c03885850ea6011c37685c30b46171400d83f70ba61a6c0a9834b02c61ec428c813115322d8c01681ff03060d6c6518197032a10c2018c6490c9e0c3402c85e701a21a3c3418063007a0ac402480470b46167c1a385c30b8a006c2e986350d360e8c2a0817b00ee156c02580b1006212a4100835b01e20dbc097807c81e3236c37680f0816301642f380770096034434180630c921a3c1d1855b02f61504327830d007a0ac402480470dda168c2cf83470b86171400d85d30c6a1a6c254820111b60d6c0588c3f01e3218c165852b00fa1eb4398843b0f1e0b9c0d187dc816318d40c880cb01e20674166812f0161067646d8863059601f43d6843b0f1e0b9c00e87dc8323236c038891701a6184c629807d025e059400f843a80ef179c32480d10d1e1a0c031864f061a01641d1820100ed060e60180a117ed05ee2cf80e30aba1ab2023c64f0c920c3402c82b101a21a0c2d1859f068e170c2f3868f00c600f42e2801b0ba6011c07c4159849205ec31087930e0a056402ec5f700ba060c0ce8c61055e064462d40f99506290c505881702122aea023c0d10c92170c2f3868f0d06018c01e85c5003616b407c8a8d103e2b2450f84e7086e0074123805d07ae011c03f40f98c9e192418680d10d06168c2cf83470b86179c3478063007a171400d85ad0ba603e40bd41838bee0174628417b8ffe1fe40bd85f71add03e612481490f261c1421c80f902b3284c50c89fd09be00741eb40f98bee017407c41578d66156c357414988721882031c59f02b100f6223857107a61ab200dc64901a21a3c34185ad0bce193c02c8353061a174c31a869b00c6167c2d185c3068e05640ab86af0d5a0ac402580810aae10cc22884d9019605240708375057208dc00d81831382273c4d5899f1142212c37584e705e226e42a8803c83070b2c09a889a80371eac3d687430f1e18844d488490fe2006c4ce41578b5a174c34d80e3023e15841d184d908661144065804b029305242b581570f161cc435e89b90aa6249a0abc1570aa61fbc34b89b482af249438989148293052444c89a50fde26d44d889b90a66139c121414982ae05244e5899300ce249a0abc91f131e019c4df414982ae0b2c10987a509ce1c9c48d898d164a1fb2031c0d10c92170c3278649061a034434185a30b3e0d1c2d685e700b2174c31a869b019e018c2198451037e047c0ab8149136624844d389bd138e154c12541498292152c2a7891c8293052419989b91396264c0c184ee8293266448f898f136205244df415782a2055c3f141bf80c610cc068859f019e193c324830d0d06168c1a385ad0bce01642e986350d361abc158804b0ffa06fc2a68349074e1bb41b6865b112a)) (q (ReplayFast.packedGroup 6 0x14ae720807c89bb002460043e580661b0a1d6ce491b610e9e2878e7d1b410e560048c2286af00dc1ab437f86fe09920bfc2830c1605fc132437f82fe05aa1b5c5e90c3217fa17fc68103f6181c2f541e398d2024c627407d80fa078c00682ff18fa064c0078c530122137217fc00f18d2025c62941e380fa078c006800f0132314a0f1c07d001a00240f18c7b17f6277c63641e9812e114a0f1c04108ad0236276848f04bd01f6004807c80ff0064641407d801a2fec006839503c601fc03e8c6918fa064c0078c5301fe05ac13e8285018a127c641407d872a003403e82fe80ff02341ca800d02f231f40c9800f18a60dac170807f079a321451c8c82811b0e5400680e9011a0bfa0f1c00d072a07a40f183a70e8a31a4627849b0506320c132817f0f4d078e1ca800d03d2078c1a78c4f18fa171c64141e383c60bfa0f4c1e9001a0dfc1d3cc69189e1bdc63e437f83d200346348c4f0506168452c8c8483d30034636800d072a07a41bf8c4f18fa320c2448a6b001e32141708c5286ff0b2c12d817918fe0064248800f18a60b8412f85ab0c4a10242f341e9801a0e541bf8c630b4207a21bfc59f0b42320410a81d3062a21da0f1c9af0e02078c203825e83d3167c1d3407d875a01f412f83e501160dfa046c3ad01fe07a4046859a8a4f0a840848a3a86d70dac5b44499857a274a1cac00d18f60e540068b3f18fe318c29384990e15149e00786cf18a63214033831500e90e56006850f072a149c6364395881e0e52293ce7d1906142e54a80188a0b002460b423f8b0a08fa280c67b0cf113de0028c1889e70a5431385e889cf002453444dd8c16313a268c67304e913160078d1a8987003c46944bd80123062256c0411c811266631851b18fd122e0068c7e88f730641da8c3e88ef024459f4469801230921cbc00d072d115e0068c7a88a7003417f4451801a31b2227c6710d59112e0078cf6844f00dc11381da889307843494447850a1e72222c40f0761110e106893488770834153c43f054e24d221cc33102ba0e1c0c5827d16620762219c49f0031097e04c825e8863086456b8a0d121a1802213c0371c85109620783e886cb0a141b244238952198a1c8c0e1062a0e42205c41d0489101638f83150fb50f5e16f81a487a708645068ad7083a1a8a1d6c51509310e9e1c383ef02b90e5654a83ca86af0d5c0d24393880e0f1a017c3e3005d0e4600c8473077e0fdc47181d0871f09f4400438d812202921b7c0931c8629744d6836b09ea1faa1b5c1c106d50db6066882116050dae52e89ad0ac601921b4c47309d90d96239879c86c3085445b435b806a390a12dc3ff04b50d5e198852704f1096e1df83f308e6141c4a6423b879a21e20e1ceb50385040e1de84730b7a05aa013c2af1d1a1bfc013804a805f1d9c01781030475012e253804b079507061bf876704b60c0c0e04353853a0d2a158c1ab0a4a0ac40c6434f90be1d02046c09b0992097c03880ff0119079e25981e6869710b420989ea85470a8c57942cb8a2a14d214cc41d118106be1f082ca82470a64176402b824600aa044c089035e00a21a4c31d1d11051e207835681db051c0764347868e0c6c41f43479b0a0c846ee433580823092199c47d0c850c360358567084d0c1e1ec846a85df0bbc3438d8085df0bbc1908dce86030c8470342fb893611aa178c44d07cd0bbe18f831b1b490bb62798a6285d7387470886b71c310b9e24d89b7059a21141e442cd892a1df2165c3dd0745091e15e82470b310ace24d801885330f741e3428f88160e42145c1e304be10141ed425f87460f64266847080ff03fc03f4259899e3944238425384f60d3413b42518c120c8475d424d834e06a415c424b81263902124c2a104f1091e2fa84f701dd090e669810b19a108ee1e484ad078d08e612a89a2846f002460e421f864a0d4c0ec4213843e0c9415c41f18d9216720a5c3d106c22cb2032c0ff06fe00bc12d806503820e6c0a541c3852a06720dfc14d0656061a05dc0bb14b5008601080ea837b152c27084c28147028c13b404f9cae013a0d1c67d0cbd06763cc8277059e0ae2038c07105720a4c1688276832f025c69d41959a76064604b817a830702640bdc00f19c10596190852e82c7002c68b4159801e34620aac00b19ed054e0058d1c829302440058d0c827f001c6864137812e04d60078d0c825f07943da412d9a1a025c6da411f8002020c53980c986ea01aa025c04b01910426325864f09fa0c1a07ec00101dd03e612682510a7d03c631285e681c7024c51640e1837a006206ec4a30efd0096249802481b70c0417540d38622070a068c86b183d033e065894e816325a422440a38612094a03fc095072501f604a838c80ef0c94499407181260a62033c0970759018e388840f040e01e422985ea80b729c41e3404388ae281200dc06d084a006a018c0311b96010c69d405984be14f2023c10b1bfd00f66768d73097e35a2018c03105060a1466540318e12327a00fc3d908e1007641786e48037108c1d1401980b2006432783530c920c3412c82b9003a0ddc356801f0036169430f87290b16160c09f401f8c9216fc00c401d8d5e1b6c36f85bf0c62164c30f401b80b2006432783530c920c3412c82b90b7e18c42c685850b26187c36d866b06c9006632780590c920c342e986350d36) (ReplayFast.packedGroup 6 0xe2c11a40d79c82010402b884f1bde362c5d58db5130614347238b03023604641f983f50e5602be2a783670a5a10d406b84df015d116e72080411bdd113e2d48dec888316a46d14411819602442908cc90a221c7a12bce230a46348a11aca21046906fe60c83bb1b3505a60b4818f031a0af41348dc2814700dc11281bf0b46061c0ed8ad906560cec12b82b9059e2b6c051818c837f00dc112893512c20c240df43b78b4e38721d5c9011b690ca6177826680d7088403540cf819e35220fcc1e50e5906561418c9a830b0aac327414d806a0a6a02ec05d1a6a06144b1412d88ca253202ec12d029a06540c28c5901d2241c2f8875b0b521c7402e8a1d15ad065e18481c9076e09742f441958756061609689ed029904b60968185032e34d20c2cd430b1a053472080971a8608d43b7872a825b05341308d4f019e34d44b1841f1a7200dc0ca8002819f350c6a7814d019e102c62c40cf9a86353c28681851a7216a46a686c901be04b406580cf09ae06860d08244825b09840968e40830b1434190871f0469060e22d8c10829b07e40a68c59030a060c14acb3f1a71060e0a685891a7505360fc814d1a6a34ec35d81831a710a0624d83c907ba0f841ec844f060d053614a8d3b029a0a040c38225062a0ca419781b1031a0af41344281993e34ec14a817900ae004c5b08b5f1a7208d4107c31b0a4609a40e982bf0582083c22082670502039a15dc0990afd0a56608845b057607e614a814d1a860f6c6a084110b1a327c01b876b1a8e07e4041851e88230a541ed8c9f1a86350469d8d3908221bd469a44119a72138462c8219083a230420844e182f211fc5b08b5f0026015c1de845f08ba138428483bf0dd211042d480ce8b1b082c62c458b84321cbc208c4111a8d16262938c5886a30104052429598220d446a18c11193e0f6c6a0847f05290f6e4278d42852b2cb414a414d829a0eae62c819b1a9d061604c8906829b0eac69d83db0b1234e40a68d35030700dc0c18002829b00dc69d8d4f063e089413482bd031a2b6c2d4814d030e35341ba82c7030a338404c80208b13162435d8d348b1316a47208d4d0132148c670456d801a34d21edcc1107b6116a1f7ce491a8d0f6e1d582bb857630421ebc5130ad90aee53e82ba8757350c6a78c9f0a220e645a28d408733350c1b68d4e86af27741e54351801234d215dc00719c10a562d18d44846b16a46a6421f86ae0e641d2821f046a0f5c1f741fb87360a520a2c389013610fc16e89d504a605144a0834f057504ee01a82cd081e07ec09d835100a50e0e20383da852b0eac16882948343105456783830341140628086408b03020423841b3929a2bb40d944998932046a05ec0bd0eb50a5614a827684670d3c21f82dd04a60e2415d839b07562b6c72082328aff133c23844438886074a2bac3c90d3219322b8c6b70bbd0f5624083d48adb0c7438f4411883a056e3da815b07e10f56143879c809b0004041820716560fa402684111dbd060645b818107a915ae289805f87ea017c08d4567801230ca192c96905ae0c9221bc1d307ea083431c41f783ee0a0c21b45618d922afa0cfc3ff033d01ce106841500e5155e1aa82b48aa7122431f45438e020e8a298c283063114ae18e8a0c8a4f0c6c50641658a2605920f3c1b303ce04c221bc2871a6d07de64e82851951057e0ba897102ed016e0fb805b02be0f462f4825d15550e7e1f7819c864b183c15c8297064a27aa0cdc51315ad040e0cd83d102050e16163879513e504ce09984b5070a2b5a145c099051506f621b81bc871f024c29340f9874a03e2025c04b1d19084e1118212833b3ad40ce4071812e01c2022c04503650c1604d8304804f009c48c430d81222972124c09314750546049824880fb058403e40af82a202ba099c133073e2832178c5130f45065e0e681971c81086e20e821a839b01f44b14197832e010403e884f1a81065e03e8d42825b065c67040ef85e222bc1f340ab899e2a740778473015501f60e6812d071e01f400789811a310736096830d071e05fc66240878326021a096c12d0a55021e5ae83a1039a2942035c08700d504b6007812d0e2a1bdc186c00f025a156c29540f19cfe03c2096c00f02590446088830c825b04b4298852b00022d5c295850f0082208c23d45318a86064c096852b0dea182c2984543825a14ac1c785430506121c6cd45438a861754274851b0b9e172400c84a71989150e0208d111b1e024440a8cbc80e73a0c039412d8a56213c020812c8a3f07ec29f401d8832137c00e438f871e14ac2ab817f0a3d14ce70080991a39147e0078714871f155c295838f000214cc28f809f13be154a28fc5330a56277c004800f0a3d14ce2ab852b071e00040078b57008211ee65c80911a190ed627d85ae871f155c295838f08f6026400783b50a6511ee04c844a871f14ac2ab8543071e00244ef847a871f01042cf838f1b15155e2ab852b001e156a0adc5ff07ee056a2adc55b0abb026c04b8d168ab7370c04c8d048aaf003c2958041025a00244ef8c07012e307a2a9cb5709b91546004857e8a9b14ec255447b8b4211ea2a5c28506fd150e6cc831b16ba1684702454187ee238a1c7c31b071e398471e8e18871f0c6c71e8b5d1c360e3c1bf453d801230ba29bcd130d9e345229acc2b0d9e30c2299c5a11a41))) (q (q (ReplayFast.packedGroup 6 0x16a4642415589d2320a090c109024205540ed85a70636074c00582190a65076e2d38041047e213c0ed41558b4e077a090c5a70212055418d812103ca38042d485810a0e017a0f2c1cb0432107456b836b0a0e082435988850d59077e18d84e903a6086470c41558b4e04240aa831b047e143c56b8e611c31076e6f3872f1bd105562d38120829338040978dfe82430c6c28d8a0d1c21042608481210b4e31a458b87330016156a090c109167e3602084c109029231642d38169013e002c09041498212052463181db1b1601040aa41db98c6213c0aacd99013205520a4c1090b52076c0a480950132079422c8234829305240ef42358faa0a0c11541498faa0a0c0a480410457002c38a4149829232e2112c0411bd5077e63d804118d9076e08485a903be127404c81db03cb3214627876118a5077e0cc81db8faa0a0c00581c9909e1c520cac19518fd051e002800b180d042614a85a3167e042463181c90b52169c0a38d9e839316a46cc8cad03b6362c141800b0ed633dc6ce81c90b4e08aa0edc84f1b3211042cb8da10b46366c1b484468393368c6568d8b1b3211fc6cd82b71b420d8c33e8781048e28ba0d0c5a7190106664278c7a832b001461c414795ae141c2c0410982122cfc0a34187841634720a3cd990b4e051a061c2ad0185051e63181298416367a08fc00b0b8104262d4849d0b4e168c1ae8d9f1b46362c6318d9b0bb22b5c6ce8507086611bc1b28da081cb16a4035c01108b2039472080950b4e05a4084855b00d6001c60f811f1b6a02542d18dc5196e12bc6e5801908e6125c33383be823f0254147814680d700440728e41021211642ad8dcd1b8e001c60f806b014e3602084c01101ca39042d381090b46047c04a81690252061c7068ccd1bda06542578e1e832b000400c84670d5a15943a98569075d061e0088e410b4e02540b481870329042609480e5021239020cac0111c82169c04a81690132116438a8283046a121c67b41878a4613c411a82831959047e08f801101ca39042d3809502d204a408482b3006213c411a8e1f09d2368a08fc01101ca39042d3809502d204a408482b30132347c274823519ed042600885a7012a05a404c806b03420a0c08f8265058e042467b4129802239042d3809502d2168c0948579002239042d3809502d2168c0948523046a1c8a094c09908b21c5460386e31a31047e6d1851b1c2901ae000806a82130c6c28d819504cd01ae11281df15b20cbc03540e58022047c09485a7044a00dc69d8dcf1b9a37240c380950a260394202827d0062063c2d18108830f0294094c11f1b02373c6e682f1112d047e0088199013204a401b82250b46061c56c833707360e740f5811f039106660528129833200447208095013204a46d18cad0ec233da094ce4100220264000831b04ae144c08d8129086d06660088199014a169c6a48d4d1a9e0f5c69c4199812a0e420b4c05d1a91039601b8225151e05b2067c0071a5102be042853e802300441128037019e061c0ed80af1a863a840f0831502d101ae0d8818d023e0b54072806b057102be2d480af008206640578041019e004411280371d42061c18a85a703ca213c6da865716ae11ea0f2cd3b1a92017404f8657024102be05280118022350c0f280af04c239042d18dfd0ab61bcc17a8e03051205b400384af03c230d42128de285eb004472080af04c207942ad80cf0b52168c070801904de192c18984fd0c3e0c442ed859483cb00446cc80111bfe16a470280a7019d01d603a83b4838b01d41e54011815e39042d380110b52168c02081c51bda143c72b83b0838b21fc0208097109e3432008c0af1c8200446cf8d9d088201046c5826111a61b2c25f873d0ebe11cc6d083c90b460f340e28d9a802316a47208011008206664278dec80eb12941e040119c8202bc222805702f2168c43f80971a3634645a38b4b03ca01d43b482fd02da0c5c008819905e9116e3ad8443887e0c5413e816b031e110a222c0af1c82024c1c8c05d0e4902be0578dc30b4e02bc6a18d99019e146c6ff84e91c060e442d184451bc502be0578e41086b01044278db4882300646e540af815e39040208367909e362a057ce410082015c4278bab0636143c723811902361e1c399872b015e117a1abc5770bd90b2610684d484e30794740423f8a1e142a115c01908e6117c1df850707ee1d4c2f6823f0bcd06866568cc7014e3332084c1090319033e06781a10b4e39041ab809304560894000818703b609c40f082c886af033c6e180cf0342350c11ace41000208940c381db062a078435f41a18b4e033c6cc80cf1c0e0684700422b80ba354a0d0c2f10b52381206fc40f09c5033e7208041019e025c06f80d712a208ac2d385a909ae37bc6868de9034237b2115ce410082033c06b895101be025c6f78d8b1a1a0c842d48ded09ae12fc3d1800714da37a4612822b023d068625f86c90341035e1c58822819f390402080cf1b6a033c06b8e410082000411a8d410a1a2d5c65c80911a1a2884227423588b6033e06780f786da373a067c0cf1c82035c11a850d063e099c14280f706ce104451085a91c3e129c1ab44118122347c25383cb07ee10f21b3c31f0b4e02742d48410846b39040008b57199e02441c58d2314421e8207bc00105062cf407b40cf8b4e3904067809f0242) (ReplayFast.packedGroup 6 0x5840a4814e82b707546ce81d51b320754109839902b6138c1fb80cd1b49056e6d2850d1b0236841ef817d02b6368a109c1d5012639042c841d584260e641d4821f09c60fdc0ea822e843f0e6410983a9043d08be6e981811c5d087e10f81811b8d087e6ee84e91c69084e1cc83a9012600340edce4118fd07560668e1683873904273419b84fa0c620c5cda506da36620c3c7571b85054e6cf80a118c5053e0718153029d058e20f8dd482a70db46d487571ba5053e4278e2e829305e4006839902a6009c0a4814e82a7054c4278163109e054c23b82f882c70e34549415d83760f8c127415b857a1adc29784610d4a098c25a86c70a01054e0a9816301c605740ad416382a60db40b1415d82ba05520b1c00f1a45054e0b180e31302054a0c1c7571bb5058e1b68981190d00be0dd802e82bb1d5c3f2415b801e34b20aacd8302ca375a0a9cc6518d63244647831d12a614ba0a7ce8d1232012c12a894a829b26bc4d0804914e9052625386ff12320abc4f04145851e0a2a022c0450859012e157804a81cb0394021406b80d6010a008c011008502ae04c80aa821b026412c40bd817a3162084c3310d5d035e20788d681ab169405d40bd808615b205dc49d02d1017e2868a7a8087169c0218c590086017c0b481090126010c001800b19c20b7405e405f8086060a02ec05d19c9010e2d4804301aa0434084805f01d2026c62982dd128227541298153054d010e2d3805f021a035c08480d501d2026c75a8c5318da0b7421f871d128203ac0a4825b099a132428a8c7f07b2130405d84a90086015206ac10900be03a40a2810d190a03540ed8c8681ab017c086810901ae31b42d3825b18fe168c63e8c8501960754640811f029a0354641414d81360d140e18019060a022206ac09b1d6a21dc33e8315064e074c0d8820d031a0af41678661034615f406a85f912d5051602f810d0212026c098cb3f18c5035e2d38131039604340a2810900be03a4629809b01ad05160a2814d0261051602f8109028a1274086809b0b460acc0658c8518fa313c64182890f3a11cc20783c4828b04c40a2814d821a321464082f1190d05160868131190a029c63f413182620434084805f028a314a098c10d18c6042402f85a70196043404d81310b4605346428c81190e31f464185610d920c543cd81a2826312742d3809b070e165c0ae821f0a510116098814f0089054e1b982130671053653285dd12450526040871c821b169c086412f813607e2094c58509b1043602f81090252002c0a9810900be04a4005810d03360532094c10d0212017c094800b025e34746cf82dd08862752097c41d025e0b744ea8315054e083432c81488253002c086810900be03a409482dd1282275410982a6821b043402f810901d20554005825b0b52026c75a8e1b1a42385420e894109520d5a0aac09b1d6a002c0aa8d1d0e3a250412d84c9099a384425484c10bd90556329843902aa1c7456b85070101055667b825b02aa346a0a9cd1d0b96386a0a6ce230b96348a086c00b0212017c0868de9028a34720a4ca0d1b4904be691813319ed0436086812f033637ba097c05f021a042400581450253348c2898152821b017c08480e9001604342d4814d013637b406b8d20821b042402f80e90016026c0a6810d1bd2035c68e410d80be042407481d5001605340868129025e05546f341298432107409489d5062a2832094c65301360b3c16e85a3069e34642be8d1f031608ba086c09b19ee362c06bc23305ba1c744a080eb093a1324086405f80be31ec02f8129056d017e02f81090b52321406b8149190e14342d38c810e3e240473e8315189e0544641414982b6017c06b80410212314c16e875b034a0c540a48c6282b716a402f887f1909017e2d381090016143c0a9875b062a017a0a9cad71a39052621d81d281af035c2d385a9190205246438c8518f604242868a210e3e1d74629414998f63214084814918c621fc22d8c528293042463d83310eb621fc62940d78b4e04a406b8def1bd2102c6f140d78252091c06b81298b4e042409481531c02086420e815b0291054e005845b030d04a60948d9906621d6c0b14129801604a4198875b030d047618d8119023a099a084c1530212353c62c819b0e49054e0a98c690212169c6e78513162e0fd20edc2f10341054e0a98109190e144c18f85a703b6321a104c11f18a5076e640871f03b5054e0a98109041208d40cd8513052a220a11ac10902a608246d282ef141a0eda104c209063e15aa104c23501322cfa0a9c25702a608246cc852b0e7d082612b82090a1a0a5618e805e8413054c12b840b1105054e12b829502a600d410441538b4e0ab420580350b4e054a15bc5a7048f091c70042ad8816332214ac53104af04242d38e1d048f0e2c56b42358016348a115ccc3008232e2112c041167d083e1128e02841308ac001415396d2054a090c31f0a221c6424c82688213169c090810918d2372458b843083bf11cc23e841082ab107410c815a8243169c0908c590212162c6a44121821204840aa81df18f62c6458e81790a3631fc2d180190b4e10cc15985a918fa11cc6408c4f18da3214596820e83bf168c0ef8c7f0b4e0064239845f0a0e1acc18a81d303a209a410681e1057a06340f2c3d10bd9077e05381da82ab04840aa810883b7)) (q (ReplayFast.packedGroup 6 0x26c028815500421dd41ad81f5006a0a5c14d853f025a079c0d9808b00a6131c2658542804305544ff805103860b8402280791656081c0db8297039204b402c8020808b05540e1804502f2362c0b88da5144a36720b8c2e1013628fc02c81df02e207f20e1c0450895016604d82d9065a09ea022c09b02aa390402289ff00a201640e180791656081c0da81b7052e0ae40968021065a275416c84528043026c72080e903ce06cc26684c905b2008426080548387026c72089ff00a2070c0068c7f19060f0c62741fd93aa252416881c882e30b44135817083bf026c51f8277052207220e1c09b1c820114228405982aa01144ff805103be079c0e184c7099601e459582070b4a13040dd8297025a015402c85e883bf0b4c04d81de8387070c04d8e41001a321c5128c7e83870b4c04d81551c8201140e181df947e2d0c0e441c3801a31e463983210a2628c421e412d8a7204b20d9c1b30bba079a0d9c94d096606ca057c033085202bc15c417d859a145c1ec81af072501161a58291052e026c276817d02aa39040e181c905b6011426581238246101c17641c9857210a44ab41c3869609f404d84ed08e627fc383800d0307136c321417d813605544d08eff135d055604d8e41072d031606283ea822b15cc6e140c58b0613d428e82fa80a301441a980c481a71d5c6c540c5818a014404a8212818b014404a8b3f03bd014625880508173104c13c405180a2285c06280b901a60144746820703c2009408a8db71bb6374c1ff8e490d42178a08ac757018b02e40128d8d00a23a34103824a8173034c0288e8d040e078401280b903a209443c683468173034c0288e8d040e009405c8d7f1b120d0c6c240b980a23a3405c891904aa0abc0bc800f022a0104062830f038e03fc67b40c5843e031208ac0d300a200946cb81fd0a1a045205cc0d300a23a3410381e1055e16b447580b902aa08cc0be850d1c920e520bec1c91bb9055605c80d300a23a3410382af11d616b40f08a09048e00240e48c4a8173014415788eb017201040e140b9855e23ac0be40518172014414e817703c2024c1f64051849e01440c181551ba6081c12bc8bd0879093e05c8183046f0c743a4405180a202e40c1880b0302372a0c1c0b9046e034c0c1423781720144069861d0eae378205cc0e3017208dc6c1819b00a208dc125c0b9144a36a211bc0b900a208dc286819b1cfa361a0cdc19b165508de2868e7d075902e60698da480a3095c012824b046e02e41038b2b00f209f414e80510eae36da028caf702f22a4400680cd18ce0fdc01983e91502014205cc025013e003405c8c6f0eae00cc30a800281730094069850d019a02e412c42378496095c11b80250eae02e46db42378496095c012850d04ba081c59589a1053a098c127823684c7268429e425d8496095c12e80b9853a05dc0f080b884bb092c2868257004a034c066825984b236fc2fe8df884b3093c6dd82510a5d092e12b802501a6003463c824b0eae370212bc0251b1a034c6cb850d1b2607f4297863d1b2228dc6bf41fd804a0c5412b8093053a05d40bb827303fa080c181800f05720b6467a4257804a034c128424f863a18f2123c0d3004a159a119c025046d034e0698353046508e66ce83ff037d08ce2588232846b1b7c357423381a602540ef82139c821c2a0efc757001e33dc00681de840b1d5c6da41df9302318a069c0e303be034c6e141df81c60814069821303be1232109c20501a61e346e3420581c6034c0128db482fb0094282415d885205ca069c15d15260574069838d08ad0576069815d004a05f409a823d0f1a1a5468d417d840a05e4109817d043f11cc2464213871a003430e8c82840b00941c684508317186c0c5417d81220abc513897682b30cbc0a6c6db0d5d034e0a6817902ba084c069821f004a081409a8159001e34840be8d1e840b05e40ae821301a6087c3ab820482fb0b145ae831502f90816130802502f2362c6d080090eaa306425a85910546166c4d6814105d103760ff89570571034e3ab821302ba00940bc8d991b1601041198e8d12320abc06e82050c9608e406986db0d5e104c1ba830d0d2a33da119c44b004a05746cd82131b1636646d0847d0eaa2cb425a8c1916561a744d6422f83fe05ca10fc919055e006432584a31102034a109c757004a36746cc878d1b1507261ff800d118239242a281cf09de17820c5c7210b7105f673e84d303450576258815d12320abc2e2864a82c7002461c86cf186905763ab8d991b4200944f740b798c6367c031cd9d0532362a012c49d016e01f41ed802501c6213c6e14025813e00940ad800f03920292012c063004a0e5a031c0b700c612c40068c7b190a318c3678c7e81bf213c6cc40638b4a037c2588063001e05744c0884f1a2d05763ab8d9d1b3e318c10d8d9a81bf037c4c0884f1525056e427814d8eae3662017c02f02b9052612e81c6816f127405b40df829a0e5a05bc0df016d019603281c10619037e04f800f03922cfa05bc0b716b2052205bc18b02b60e640a4884f02fa037c10980b71302381c0b1831d04d239841618d28816f02dc109ce0703021cd205bc7110cee103c25085e70c4a0fac72080b707c907560e0836e82b705240498e4102b6115a0bec14902fa124c519417d8292056e33b814f88e60e2c22f414982b6) (ReplayFast.packedGroup 6 0x307c385802102f2014402284b10066006c04180751b86013c0078d050e6603e420a8231028201b203ac02100bd013e04180330222391200dc08309fe00cc05589b709360b341738407060e158c00d402f8962013c0178909046e1642027c4b1005e0114028804f015e03744d0807503c2081c07a80c481bb00bc02780dd02122cac13e802106510426234800914661dac61c40dd94fa059a057c04f006600bc0228051015e020c01580dd1656081c155853e81bb008408440af808a01440bc816714fa0374595807905560a94503839d015d042606280ef85de1d22070cd9b1b160eec60c40dd818a08dc10b40c59b3a36643b58d8a809f00bc022804f125e16840ad849b07921a64324404f80a200bc022804f01be06044278e06809f013c03ac08300661e4402681bb0056126c0c2837b0a7d013e4db849b059a101c06283c8805f00846e7802f1b8614340108823075500be010802f008a01443858791009a06ec6e78033010600ac53e8075059a144c0278185024d013653e8636805729f4041804d0cde03bc01540ab8066020c00184ff013a02ac0e283c6815700cc203840d0746050c00d408f83fe1ce406e408b8c8e1742033c4730a8d0116258804480a70f8c0dd89a1135e0124016404580ce0144656804500a2019c0458021011e2cac03c820706120ad41aa85910c1a00cc02983f7077e1e1c6c6408f80ce0114028808b011e36c46c9876b1b59023e070815f1b19022e0338051195a022c03385908117019c0108051011e2cac03c820706120ad41aa808b0979023e0338459001e023c3228e40811f019c022808f050e1e0415e82c5015603861e18d9c815736540558cf4808b019c0288cad01be023c5ac80671b42003c3c0828719ee0b146d18009153a0aec60c8473091e05f4022408f80ce00846c040678eae019a045c0330bad019e033802100a2372c08a8cb680cf1d5c033404d809a3902033c0210e16017e53e889e805f1dec010c02100be00bc033829f0c9603841968175062215ba033c1b3005e05c402f80511656081c14b80dd037207d4229404782e203740ff8327052e0d62017c05f005e0cc4357808b00ce011c0ab8650808f017c023802e81170df41c089370349019e198808b0d5e18444ac81d9052207bc033408b852e07cc5bb4067846a0ae2023c331008e00042d88ea10d5e05644eb84d0808f042433981a4805f011c0178067053e23ac25e402f80ce00844fa804700ce0084045802f0979019e023805f0b3e023c4d081e100ce048c04b894510ed019e023808f13420784091894500cd048e0b881bb00a218dc229408f836e1684023c047002a079c023808f0386048c023408f811e05540b1818b00be002429a418b82c6023c023829f00be00840288171001a087c4fb4163808e005404b829f02ee07840478051001a058c0c5817112ce256c03a8b95085d062e14f8015012e05d40c78009001e303c605818b1819058e023829f02ea18cc0bb808f03f90556010808f00be05540b1421f8cde187c3254155808e005404b8021001a01440aa817112ce256c03a82f883fb008402f81b702e215d421484a5065a1b7c35a8aa70a320de42ac8616836f08ec02f408f80be011c2a4829f011d058e6fa810b1be5057e6c985731955011e02f802100a2011c0af816302e205dc21481f5043e1f920b1c15f004201446cc81fd1959057e02f8047036e058c0af817102ee0784214832d03ea09e41198041001e213c29b423380be00845ca82471c61057e023817902bd058e02f8047036e0084119816282bf05dc0ba815f03c20c0c45d81d0846705c41198176847700840b1c00902c508ce119842883fb00240fe41b780be011c0db823b008e023e0478166847705dc0b88428836f0cb416d8274808f011c0288215109e143c0db41f5865a07d210fc84f0c1a123210ac21f029b1874665404783660a4414b827d00be0084028823b039205340238daf1b5a36a46d38dab0c3619f43ce84730c1a161c1e440478522017c0d982970392053411d805f00420144121821500be00840234247807238aa10ac02100be38cc7148e2d1c620f0c10a8b951bea1d3c4f1414d865a053211dc1b305220a5c02f81c904670cb411a41b3801206ca10fc84f197106ce0d98051043e301430e884f17fd087e0d9850f109e15cc5a28c2e83fb15cc60d416382c630fa02fc4b100bd07d604b82d904f5079e13084c283bf01046c541b7968a29ec6f541558042005404b855080bf055402f81b70387010400a41b78246055209bc0971525017e0aa805f026e00520aac15500be06dc30e8e21019a0d0c1fb800d0012384c6418829187906e601980830a7d06de0288cb91bd612045818dee82ab017c010805102aa330a0b8c29115e505560108e03004205542448171036606ec475827d1c0e01e42a383bd001a08ec64541b3804228ca0b8c02102e215ec1fb83ff1bfe081c1f4845682e312241de88f31bf905560108de281170a440dc817480bf0984045805f0986005202fc155011601446568da500be36820aac08b00423662045c84f0116048e00a809700422a4a045cb590042381c6ff8e0307160c0429740459b4a151c6ce402181362cfc010834b05220a5c04d84ed02aa39040e480e9008a070a02cc32d0d65011604d82d901e61334091402193fe)))) (q (q (q (ReplayFast.packedGroup 6 0x169c01e8d630c3a35c201ec03d013e16942cf85a7003602ac6a08de51bda37ac0c9800f05ca343433a846914722da41e68064815702ac0568e0280cb03fc03281c10dde03f2056c0ab0036352c03e8e21016e08946d040ab8c3a00f42cf80ab0b4a169c05640b783020022056c01b1a8638140c98a3916ce003c1e688f3050a345c0ea8dc2815702ac2cf8dfc8157006c2cf847d1a8a01f45818e0e807b16942cf85a7007a02b40558ccb198a006c64f8193001e0b940048c97196e0d6c65640ab8156380c23f801b1a9601f45818e208157167c24480ab016e0a241af80b91c4a0efc2a08ef0817301f42cf89011c1d02de00d890a8157006c2d280ab1a86006c25680bc8157122403e80ab14d629ec2868e22815b167c2d385a5007a006c056403d928e358c6b48d6b1ae635c46518755007a0104257879d07aa34d413e8d5d0172043a05ac01b1ac502b66a08de51972171c6f540ab891229ac70240a999da01be0038c1280bf145c076404d808a317201ac0a90b52357400ecd6f015200746b18083006a02ac676403580be020a00ec0a9006a007434d806f19da01340558d69077e11cc23e807280df02a401a801d009a04343c38d68809b0fdc46b401d803a01bc0268083909e35a2026c01d00de16846b58d6d0106107462e80371cce0132041c61b07e20fd42fd83f70a0e1b1c4db86b5067e35c2037cced1ac602b46b18ced1ada0ffc0058c5d006e16840038c1307e2105473380830d8a19bc037858507cd00766b68b6d16e2194c06580b51ac6017c6b487870e661234395840107f6007202fc16100bd02d66b683ff021a08946b44035806a02a405a8d7519da02ac1b68d68816b358c67680ab015b1a546b440ab8016317401b8b5104fa0a0c1428ca31ae2266c24f866b0c9900d66b780a9006a35d42868ad718ba00dc5ab8b691945017e04c84cf05761274491850715ae07dc05a8c5c806b35a415d80350a0e0a0c56b805f194502a60b0806b1aba05840358d7302c201ac0558d6f0152328c0568ced11be35c424e84a7007a0e12056c38d18ba2b5c20e850714561ccc6b440a996da2dc4141860b02da099427882670482078419e82bf05820c5407387430152237462e40a995ae001408980ad015213ac07d40b5806e2d42055c16100d602ac6518283006b00d45a840ab81560584035835d1ad102ae0b0806b1ade058403580ab1ada1e346b140ab82c201ac055898104163172057c47300e502ae22c803d08ba11cc676827f11be01ce6b880191ae9017e4c08c5c809b2d5c6514045801633b2004c045009a01040048212809b0024055870a80130114026805f0012010422c807d03960e840f0807304920a840a88371029e02dc063407380fa01cc4848217199e0fa423f8e7e80e7240406684dd0cc61c6a02fc045009a002431a8073026e00340fc807d1c0e003c02f4073801218d403e809b04b60034007805f1c82242202fc3210a2602d408c86a902361a9c10885550271002603983a103c20024006807d00be380c7108c3d1906198c066405f87420784004807d00be39f423e850d077e24243318c4080bf381c22b803300bd01ce04d800d0752076c1d081e100fa390412b890880a3078412b404d8036011469d80af1a86006c03980410c3a352c02881f5009a07ec6a680a71a8e12a44ee85ec80e7006c0078ce11a9e14344058d4b001230441f7804103f6072c039824902a203fc16c80c3067101ce05e80830066353c02081cb02d201cc06682d9084502de0928338815f006c69d801b0136390405e404d94820132055c00f0ab63902022c00d011e0114634408f808a1144045c04503d20114045800d0331022e00685971906006c05e8025189e07e40048c7f17f61e9c24982f2808b023c6da8045011e022c03e80f6808b023c0228dc2811f39040228097026a213c09b408b803634ec720801b032101ce13d8253067208b406440678036350a02fc51306421c3c03980b480a3006c0bd404f80fa006c012804d8b4a05a2022c9ed00bd00fe13e8066805f1ab41bb86b280571e4404740218082370a00dc4b100a2006c0108757195900860108051196e006e258802b003600bc03c81bb097900be01784b1003600fc6c58d9d0ed6003c6cc80b714fa33da01fc045096200bc00d802b0706013c25e402f8b3e00ae02284b100a205e4057802f0156006c6c58d9d1b36367c10d8c63047200ac062402f815e011401784b100a205e401f801b1b1636741ff80c500a203840158590807f00645958207009a022c2f6853b05560a9425581c90b061b7c01f40af805e12c405780df00371d5c00d40af82f2011405780dd09360f244db8407059a0f840d78307099616aa06ec0450b2e02640b340af808a165c04c84b1089601142f8859701322d640578039098902be02285a50b2e026446540ab965601e410380750bd20a940a4408b8032081c53085e90922180c1ec86ac80eb01e41038a610bd206d4318406d80f2081c0f2404d965601e410385e9054a189c0e3401b80360084022806d1b6a24bc0288009183e26840dd8207001a371c634804d0f1a370a036c021008a2d642cf83830ef6013e4d081bb11d61d141f18a350115006e010801b1b6a01140178051001a31a40048c1f0056370c3c68dc70032081c2f684fb0a99006e010802f0012) (ReplayFast.packedGroup 6 0x26c0088969012e0f341e480b31312025c04d85b481b7026c6cc40d784c2002426140a9909e358a01ec0831ac6116401e8d6f0082143c56b86cc8107020c05480728107035c06d808281af19dc2398d7501ae2c0c6b440d79aea35bc5ac8d350cee11cc20780451c9a35c406b8ca31aae0f4c62e82f71c81036e0548b591a6a103c72680451ae204ec6ab84e91aba27b462e800b19da0b8406f40a9808a35c45ac8d35081e393465182890cee11cc2d28d730f3a039a050c79d1ad501564118d68809f0cb40b88327039101266c08049008a372c00d8d5d093a168c29281ab080637142d481e101b63732024c01b08b2357460f80071a0a156c2d4800300660152022c49b07960fdc21e8597008a126c04d80e50b461e142d48a66808b01140278d74808b013c24e80a10b2e26dc04c80a9008a010c29281ab0f0a0122022c04f014202a402f859701320112054c49b07920f741f083070b2e026442f828109b2158c2af83ae814326dc1fb80a900be02844f882b30b4e010c2d484b11c22386c01c8d9e814302a4050805e8153126c4db83c907ee113405485a307d613d4728846a815329f405440a799460a0c6ae404f81e6006c03e804f056635346a3834f1a76029c01b40f381e60d3c6e740f3893a333c24d80f3013e1d1410b40f380361bdc6a740c5812e07ea05cc0091ab9016604d84ed091e28fc0b8817d00b20722045c47307920f3413e863b011500fe1a5803f09d902c610e8d6e80ff10746b7407592d2025c16e843f056209ea02dcc7b00b6010c0718c4e80b7016c2b98c8280db062413a405b80860a7c21f8403041100be021805b190601b4017807518d100be05c85a7005e321c05881cb00fd02e602d8c83008603dc06240b1808608f4631407f81f2010a03ac015012e0822036c5a700e9016e31a804300b6313c75585a318fa16a464285ef0cfa01b463481e3125101b602185a9190a01b41048c53080609f4278406d8b4e010c03f8c8101220b8c036805f190e197436484b501e62c541ba831f14f101b663d806d0242321a02dc5a30b52169c642804300b631a40588c7b00da12045818c8680b731f414383d50f3a22a463d847318da017c1e5805b190e0fdc548815280ff3aac0ff80b902e501b6039802f98f6010c0178b5918d900be1dc802f00ea168c03640758086168c03a402f88e611f403f402b805e00aa07cc23718c503de05885a301ee3172058c0fb0162317400d80bd01f2009404d859719061e9c38d40fb8162317400d82f3017902c62d4804301f20d2c13e809b09da11cc0588183190503e607b8c5d0162320c02f8c6d190e31f407c82bd05be32140d186c9034103e60588c83008625a421689d505620a745fd8c4f09122cb2058c043013602c41928a0281ef03dc04d8b3e81ef098407b40b184c202c462e80f78012318a058c0430b460a7c058864a818b031400d8c5d013216a402f8c87190a31a43b28c52818b31a400d8c5d0b46017c00d8c5d0b2e321c18f831904fa100c348806c811b0c544f589d504fa0af452b869f0345017e076805f0086317202fc0ed18ba12c40468c6300be14940f085a90806168c0d585a700f2031424e8c7d190a314c06d852319060d3c63440c598da31f4640819f18fd023602f852503c206ac2588099000600ec014810108520b8c0c6820d039e318a036cbfb18da2cb463e405f8412168c2d480550b4e01b463f8bfb18da1cec63e4055813212742cb84ed092a02342c28407078e115402a820300be05bc0628eb513a1017e04c84ed092a023420383c70b4e12740ba812b00be118c04040c5856a0e6c53b405582ee05cc57b8055018a155a02fc09900be11c206dc27d0c6a1e7423981cf09da083404c809b01b60632076c01b0399031e4b485a3018e08ba073c59f1ad5023604c808c81c3069c0b940df828a16aa06ec30b061e05d2066c37d0d5d03262d38d6280e307d403840498092041a063c1a711d903160fa875b087e0d3412640c383da0b8c0ff40b9849a07fc15440a380220394021809b014502be08f8d16814b0a7c2d187850b52259c3254037803601f405e80a5006e02e40b48e670186006c03e869b015e01946a180c50c3a352a062c07d003608fc6a140af803601f405e8025015e05a2061c0b900fa006c6a3869b02d2009403281690f1a350c04a85d88173006c03e80bd015f04f418a85a516ba3532052c69b014902b659e813c80e700f442780728117293c0ba40738b4e35a401e859f00e600940338dfd0dee330a039c03d1b860ee4039808b1b3101ce6e1800f08ae109c68b40658036350403e8dee807b00f400d859f00e637f422b8d4300fa064c70380b700ca3662039c03d00e602ae37a8008813f006c0568d4480e7169401e8073013e02aa056c07d1c1d02ae020800d1c82321204fc073008200f40068131007a003404f8351014b006c69c807d1b49027e02085f10a1a2c0c066824508f211d41fc84610976108474780a5170e2e0c3724073807a003400d859f1a823794636807d032637bc05b8d8b00cb1cdc113403d94be169c2d28d731ac6167c032803d00e61444190845f051a11fc6ae838f194501ce52f85a71ac600f431a850f0f1a117c0578d6c80cb297c2d38d631aae00f42d386350a1e1e346b68065152a01ca032c43d07ee0bfa01ec03d14be)) (q (ReplayFast.packedGroup 6 0x19201ac0290356069c0d4849d015a2dd40c488ed02820192016c24d02b900a601a801d023e015408681ab0006168c20185250b5200ec016802901ba029405180bf093a0f9c094807e821b0154085c01d008502ee05d8d4080ab007402a4035821a194c130810b19da01ac00780348217003c0858cf6821b003c67b886119da042e00d8ce100fa02dc69141099a6a00946a041079aba006c3ab8101801e355a015c5070055032600d80c8818b01142d380c5001e362c0108d62818b04042d380c505c2042401089ed04b603dc6b6859f0136041c0858d74820f03140fa84a9020d042e190856a8213003c07c8d56820f13cc325410593da0152080c01d0b4e015207fc00f0172360207ec00f1a7103ee07b8c6881f3007400680f681e70b5c02e403f803a3172000c001007d03ae00081da81cf000408e40df8002160206dc00103f10356000839e81a7000416540b38002094a00fc001003d02be000819c802b000400a40ad800213b2052c00112a9028e00084f8813b00044b0409b800215f204cc0010e01025e0008a3e812b0004082408780023ad203fc00108d901de000846e80df00042384065800203aa02ec00104f5016e03f8c5c80ab114c02640418692002201bc0870011008e07b805a80430984004401d80023902001c0010005003e59f8001801e00dc0008041109e3792000c01d0042003c0208d63089e003c0118459000212fc35c84f113e61cf4344820e806f000401085a300de00dc3a284730042168c00780010e7a015201bc5a3004202940074023804610d4007401d909e003e000800f00ba007401180651aba34ec2588d8100ee0bbc01b8c1f0123396c29240778046000431680230b52169c29281e1035612c46c081d1039e0c5416440678eae355a032c09500ce0e443ab806480cf01943ab8d3480cb0004032827d00ce355c69c84030e45019e04a80670b4e1dd40b440678eea34d2032c06500ce12c469a4067812a169c258816880cb00046ab85a909e2368a00ec02302c2039400e80231ab90076032805d012a0004011800b18ba029c6ab80ad0039019602e831b012a008c053826680bb01740108d6880bb16a400880231b86000470284f104fa100c2ca4037800e0002010c00f000300dc000809900ba019c0108001013200dc6b4405d806e008400080991ad201740bf80370e2901762ad80378082008400080910132008c4278db50456358c00d80650a623502010c02100ba000404c855b006e3662010c84f004601dc6da800100460264010807780ee000404c8011006e12c402080010132366203bc05d00020264069801080bb0174000406d8ae637aa02ec0990962004201bc00101321d5c0084001806e026c00080358eae33da000c0351a1a010438a8037003633b42d18d19168e2d2c00085a703ba14cc68d83ff05320fc43a383bb082e106424284830ee100de01a8d0d0136008c0208ce10e2a0a0c1bf80e519d900d6011803500ba1164022806d006e33cc057866901ca05940598d0a806f00d467b806d006e008c3ab851b01ca3372036c037006a02740118d0719fa1d5c03b403780ba011422c8035013a008c0bc801b015e00dc3118cfd09d234ca01bc05d0036008c01a8179015e00047338045006e0c6c28d8c931cba339a01bc05d0036008c01a8179015e011422c8645006e337c1918d0080bb008c036809d1a3600d467b805d012e042c690405d9a2e0db4691403589623384011803519da0094682817f192d00d6011800102f200442d380351cce017204ec09d19da035443e80a281ab008c04e8ced01aa035e0b080e481ab33dc011809d19da03543ab809a81ab0044067c0d500d502760118179019e02bc04e80250036017403e8d1d1a460d8467b40cf8046341404e8025003601743df8c968167008c02440af99d60024679409d800202740ee801b0046169c675875719d1027604e8ced00e61164022868b0ab633841ef8d1e813b008c2d2806a8137008c68240978b5233b2049c147041101de0728cf080db009404e4023812e008c0368041026a213c036c06d0ab9008e0368023012e33b2036c023001e01b404d8d6880db003c011884f014901562d08d728047008c04d80010022183c4b4807705720cac16b822303d609d40b781d680470154427802280ab015404d80110046010404b806d053e100c09f833480db008c02080971a1a01542d48023008237b401184bf00aa026c02085a30126117438c84610a0e01b413780af0902083a057ccc1197e32f4215875080db02bc04d8055002205dc0ba81e103a20c5403640af815e077c01140af9186015404d80110b52168c4b489670046024c6d18cad097e1d7c22e8da108e6256a02ac0d7015e008c04d850f00a902be06b8023014b01046b1402381ae026c6b4809b04c200444b485a9014a200c057817302ea09b40c680230452002c02d40af802206ac45240a58136036c04b80a500220a7c20185b4814b168c05280df015e063c059809b0b46025c6fe88f30b1d02be04d801112d2025c0b9817504da06340118229015d02ce04d80cf0165037e04d8011080614940d580f28167037c40340a5813600442d180a5016603e40c781ab01cd03e604d801102e605d4079c1e104da12e40c640e7819e310c06fca39188d033e04b809b019e28e40038d248167) (ReplayFast.packedGroup 6 0x1e00080071ade006c0048d4900fa387418e8b5d11a9001e001800700360024014803b001a1eec0754007800635b4397803e8003000c00c8045003e0094010802d069602b413e8473005e35b46b58d7100021e746ba8d7305c233b40038059182500be00f8261003a03ec00c8025008a000c018802f1c321cbc7094031803e098400e80fb004a000c704872f1c1500be00c801f005a0d2c13e85a9015a11cc130801d01f60094001879d1c361cbc70a402d8032007c012802d071200e2016c01f004a0084001810b1ad900960018019008a003c32a8d9f1b3636840168d570036009469c85c7195900b6022800f1b42000c6ce85a91b4619f408b818f0b6e0f34017810a803f000c00c8045001e007c6c086551b3a367c6cd8da1005a355c2d4806b1b4619f408b85b7031e0f34017c17308920f1a016c00f0036009469c86f71959007e0018019008a007c6e38e13005a35b400d854b1a8d00b6001801f006a371a00fc003003201140168dc91c16386401881790b5200bc0358e1b1c3a0bac33e801f152100c66b7801b004a35242f28cc8805b00b407f87570032011401680ff006200dc1388d7100fa388201bc019077204240b4403181fe01141dc8a9100620d04084402d803200b401a8dc4805b00b401ac5a90eae01aa016c61b008a003c6e580e50092373c35b85710f52030200cc02d006a00646e28dc90006371c30d801d01f6086458f85fe8033006401b800304b6384201bc037006a00b400e80fb0086038c4b48a0d062a27ac4ea80f3052e0b7415c80a50112024a01cc0db02d1006601b8035005a379400c801d01f500662d48ded1bd2000c6f380570432010c0f880191bdd00de0168035006e29f402a4037800600246b68d6f0e5e03ea01ac02d001e007407d88fb003a003c6cd802d1b02010c00785a91b46362c0018d9d003200540718da51b4232b435b867d0aa500b600e802d01da00bc02f8003001e018c293805e805f000c0078d9f1c2235bc2d480391c3500b6007802d1b3e3874640831d005e010c0028091187500be0208d6e805b000c007802d1b4a19546cd8c6311f6003c63180031b3a16a46d186c903e201842fd402d805a0c740018a910a5609f46368c7d18fe38f41a081d10e76317405e81e10f3e2fea016c0031c2e1cbc643401f811618fa00cc969010e025c0164003803203e400140198032169c02d810b0033006403280028033000c00f859f1ade35cc0078d57003235d4099803e803f35cc6b5800f1aae000c00c8d7513da03dc1e98d6f018a35c4046805103a1000e00c800f003e03fc001801b006a35d2001c01f01fe000c00c800f005e355c69c8d8b006e011c2d08da2808f003c1778b5c806f00a40078d9b032605ac13e828505063684656849f02062a743268c19012a026a017c02f003e03fc00c804f008e00dc6ba831d152239840538d71093e1b5201bc0b71c4600dc04f404f803e03fc00c804f1aea007462e852b0b4a35ba027c019016e003400e8c86808f34d46a784b71a9900be00f80190b3e00ba01dc0bd130205a2017c00f003a0bbc0e980ab0162317200fc0e50032003c00f8da50336360200fc01f040e007429280d9005d007e00c800f01dd000e022800302c2007c07f8083004a00c41bf8082803f035c001c01f019e007c02380190076168c2d38003005e013c00282371881013e00784f6808f007c2d48dcd112e00646e7800f05e2360201dc01f0772223c2d380ba803f006400780ff003e35d469a8035846e355a00fc0ff008a006400d80251a9e03f40188a908033007c00c80e5006a03f40558d348033006400f82610772003c01d80351a72023c69a4035806a00ee00f810a806b01f40418018806702846b9401f96b2006600c8033003e169c01a401f803200cc00d801f002a35c200fc03b003200cc071801f0036328c2448c13165609f400b403b803200cc04b80e3025a011c02780cd00b900ce00c801b001e00ec2d3803280cf37346e28dcb01a220dc51c403b803200ec02dc5a3040e0384558403b8036041a019c06701fd007e0198019003e00d4102800f1b1500d604380c6806702d400c401f8192006600f807d006600646b1401f9a82006600c801d01790066019807d007600646b8801f00de01fc283847300d2032c03e83f307fa0fe434d800f08b22db45b88d571ae613a405c89ed07ea0ef402f841d0836016c0de859f1ad619f41e7887a803f01a401984c9003e00ec00c807d006635c4038803513da3572038c4b500fa00cc6b8800f00be01c403b85071aae35cc27480b901d22b5c6b7859f1ad612bc1d9814b19460af41868c1280e3102403e80331ae2139403885eb0c4a18a42d5407183c208040388e8101fd007e01d83d9003e01ec1d180990f2e020203dc4cd00d1006600c80d3092201ec1d183d914de007a03dc01908e603c42d580df0c52395201dc03b00fa00cc00c849101a601a4170825f081217b40f0800f1aae03d46ae40698066015201dc03b006601961708104807700cc03e803b1ae100ce2d4806b010e010c2d18065074a0214019809d0362065a019c06b010e010c0328221126a00cc19d40658b4e01ac04385a3015e035413e80b305720a4c0b48b31156100ee6ae8035801e13a46ab4003805209840228003006a05cc0ba8ae3015a030c03d818d00d2))) (q (q (ReplayFast.packedGroup 4 0x6e0a68cb880070034010801f0036000c00e8027189e1cbc46c40278096138c37f80270a06101c1f54003803600540068021000600946e28dc9196e24640c781ab117e16ea012c757003d006e4278015003e1d5c3b58db4801b000400d8d690152000400d8d690c3a00346b840218036168c003401f8002003c6cc83670002003c1dc89f50002003c00f8d9d07fe006c6ab8d990ed632b448c81ab035a06fa00fc001001e36641d38001001e366400f847f116a32b200fc001001e366400f8d9b165a2c0c22f8c190056369200fc00f0036168c6ab400d801e355c00a89e880130004008829d0805001e0008d69007a1d62001c0730003000c010800101da001c007800d18c60024643400d801a0002001c0210002000c24540018002003c6ab80031ada001c00f851b1ab9007e000800f1aae000c6b6812f000f00940008021017a006c65180071ac6000c6b6801f078635c200fc001004202f400d8a23003d001e01080bd000e00a400d834b04fa02b4239802d0002008400d804c805b00040228d710042172c01940298002008405e801b18ba014c4f840078042001c05e4025804202f41a98007803e1d5c003401f8036007a004c3410011008653e800100a9007e0008100800f03fc000c5a70002168c00780071aae0066006801d18c5) (ReplayFast.packedGroup 3 0x22d45ac85a900cd002600b8003004a00340048079165606ac14e8c00801330e40048cc6802f000c0068021003616a400a80170046382461c8e151c26100c33e848104fa190a011c015001a16a4010807916562d640d5827d004630dc61f8c3d08fe1e7200bc0030026009c5958b5904fa008c23f8016804f004c00e81948037006c012c003003e1d5c0068dc7111e307a00dc003004200946e38b591b6a222c3174003909e006c0018026804700346128005003a008a013c76b00d9006e001801f109e009c014801b0a1e123423980e680531e346da4027909e00342d4802714521e343958ded097e3432013c0030429)) (q (ReplayFast.packedGroup 2 0x2001c001001e0062000c0010006004400340038002000c006801f003a31ec002800b186a345c03a81868007000c0068017001216a400a80e30042331c6628ccd19962cac5ac867d04fa0ccc65c40098012005c00180210026331c662820716b232e445e83ba802700240098003003e1d5c00680211b8e) (ReplayFast.packedGroup 0 0x30156))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29160 : (runProg 6 (evenMask 217) (s29160,get4 s29160 0) p29160).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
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
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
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
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h13 h35 h37 h50 h51 h53 h57 h66 h70 h77 h99 h101 h115 h126
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u6 := (R u70 Z247 70)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s29160 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z4848,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u70 Z1137 70),Z5559,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u37 Z1932 37),(R (R Z6755 u35 35) u99 99),(R u37 Z1932 37),(R u37 Z1932 37)⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R Z7778 u35 35) u99 99),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R Z379 u6 6),Z5061,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨Z1313,Z5765,Z1313,Z1313⟩,⟨Z2146,(R (R Z7141 u35 35) u99 99),Z2146,Z2146⟩,Z3061⟩,⟨⟨Z599,Z5178,Z599,Z599⟩,⟨(R u96 Z1440 96),Z6018,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2285 112),Z7342,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3339⟩,⟨⟨(R u3 Z953 3),(R Z5305 u126 126),(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R u96 Z1607 96),Z6452,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2472 112),(R (R Z7634 u35 35) u99 99),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3761⟩⟩,⟨⟨⟨Z184,Z4900,Z184,Z184⟩,⟨Z1180,Z5583,Z1180,Z1180⟩,⟨(R Z2002 u35 35),Z6832,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨Z2866,(R (R Z7795 u35 35) u99 99),Z2866,Z2866⟩⟩,⟨⟨Z471,(R Z5086 u126 126),Z471,Z471⟩,⟨Z1343,(R Z5816 u126 126),Z1343,Z1343⟩,⟨Z2177,Z7217,Z2177,Z2177⟩,Z3115⟩,⟨⟨(R u13 Z678 13),Z5202,(R u13 Z678 13),(R u13 Z678 13)⟩,⟨(R u13 Z1486 13),Z6148,(R u13 Z1486 13),(R u13 Z1486 13)⟩,⟨(R (R Z2347 u77 77) u101 101),(R (R Z7368 u35 35) u99 99),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,Z3454⟩,⟨⟨Z1010,Z5362,Z1010,Z1010⟩,⟨(R u96 Z1647 96),Z6524,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u115 (R u113 Z2603 113) 115),(R (R Z7657 u35 35) u99 99),(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩,Z3863⟩⟩,⟨⟨⟨(R u70 Z282 70),(R Z4935 u126 126),(R u70 Z282 70),(R u70 Z282 70)⟩,⟨(R u32 Z1212 32),Z5684,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2047 48),(R (R Z6855 u35 35) u99 99),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,⟨⟨Z504,Z5126,Z504,Z504⟩,⟨Z1373,Z5839,Z1373,Z1373⟩,⟨Z2208,Z7256,Z2208,Z2208⟩,Z3181⟩,⟨⟨Z767,Z5253,Z767,Z767⟩,⟨(R u32 Z1523 32),Z6224,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2401,(R (R Z7522 u35 35) u99 99),Z2401,Z2401⟩,Z3566⟩,⟨⟨Z1037,(R Z5401 u126 126),Z1037,Z1037⟩,⟨Z1749,(R (R Z6586 u35 35) u99 99),Z1749,Z1749⟩,⟨(R u115 Z2660 115),Z7696,(R u115 Z2660 115),(R u115 Z2660 115)⟩,Z4733⟩⟩,⟨⟨⟨(R u3 Z319 3),Z5007,(R u3 Z319 3),(R u3 Z319 3)⟩,⟨Z1254,Z5724,Z1254,Z1254⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z7103,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,⟨⟨Z545,Z5151,Z545,Z545⟩,⟨Z1402,Z5883,Z1402,Z1402⟩,⟨(R u48 Z2247 48),(R (R Z7311 u35 35) u99 99),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3253⟩,⟨⟨Z883,Z5280,Z883,Z883⟩,⟨(R u32 Z1575 32),(R (R Z6367 u35 35) u99 99),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2433 112),Z7584,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3658⟩,⟨⟨Z1095,(R Z5508 u126 126),Z1095,Z1095⟩,⟨Z1859,Z6676,Z1859,Z1859⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),Z7731,(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,Z4767⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z4862,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨(R u70 Z1141 70),Z5563,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u70 Z1966 70),Z6772,(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨Z2821,(R (R Z7782 u35 35) u99 99),Z2821,Z2821⟩⟩,⟨⟨(R u70 Z391 70),Z5067,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1327,Z5775,Z1327,Z1327⟩,⟨Z2156,Z7152,Z2156,Z2156⟩,Z3078⟩,⟨⟨Z614,Z5184,Z614,Z614⟩,⟨(R u96 Z1450 96),Z6104,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u37 Z2306 37),Z7350,(R u37 Z2306 37),(R u37 Z2306 37)⟩,Z3392⟩,⟨⟨(R u115 Z971 115),(R Z5312 u126 126),(R u115 Z971 115),(R u115 Z971 115)⟩,⟨(R u32 Z1629 32),(R (R Z6460 u35 35) u99 99),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2476 112),Z7642,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3826⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4910,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1191,Z5603,Z1191,Z1191⟩,⟨(R (R Z2025 u99 99) u101 101),Z6842,(R (R Z2025 u99 99) u101 101),(R (R Z2025 u99 99) u101 101)⟩,⟨Z2878,Z7821,Z2878,Z2878⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5097,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨Z1350,Z5824,Z1350,Z1350⟩,⟨Z2183,Z7224,Z2183,Z2183⟩,(R (R (R Z3131 u53 53) u57 57) u189 189)⟩,⟨⟨Z724,Z5211,Z724,Z724⟩,⟨Z1501,Z6164,Z1501,Z1501⟩,⟨(R u48 Z2352 48),Z7380,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3465⟩,⟨⟨Z1017,Z5378,Z1017,Z1017⟩,⟨(R u96 Z1651 96),(R (R Z6534 u35 35) u99 99),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u115 (R u113 Z2616 113) 115),Z7668,(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩,Z3875⟩⟩,⟨⟨⟨(R u70 Z289 70),Z4948,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R u32 Z1219 32),Z5689,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2061 112),Z6867,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R (R (R Z2993 u114 114) u121 121) u126 126)⟩,⟨⟨(R Z511 u66 66),Z5132,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1380,(R Z5848 u126 126),Z1380,Z1380⟩,⟨Z2219,(R (R Z7261 u35 35) u99 99),Z2219,Z2219⟩,Z3222⟩,⟨⟨(R Z773 u77 77),Z5260,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u32 Z1534 32),(R (R Z6258 u35 35) u99 99),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2405 48),(R (R Z7535 u35 35) u99 99),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3579⟩,⟨⟨Z1041,Z5407,Z1041,Z1041⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R Z6594 u35 35) u99 99),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨Z2671,(R (R Z7701 u35 35) u99 99),Z2671,Z2671⟩,Z4741⟩⟩,⟨⟨⟨Z340,(R Z5019 u126 126),Z340,Z340⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5731,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2122,(R (R Z7119 u35 35) u99 99),Z2122,Z2122⟩,Z3032⟩,⟨⟨Z557,Z5156,Z557,Z557⟩,⟨Z1408,Z5943,Z1408,Z1408⟩,⟨(R u48 Z2254 48),Z7320,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3264⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5288,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1579 32),Z6388,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2437 112),(R (R Z7598 u35 35) u99 99),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3680⟩,⟨⟨(R Z1116 u6 6),Z5526,(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨(R Z1866 u99 99),Z6692,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R (R (R Z2782 u114 114) u117 117) u126 126),(R (R Z7737 u35 35) u99 99),(R (R (R Z2782 u114 114) u117 117) u126 126),(R (R (R Z2782 u114 114) u117 117) u126 126)⟩,Z4777⟩⟩⟩,⟨⟨⟨⟨(R (R u3 Z113 3) u35 35),Z4875,(R (R u3 Z113 3) u35 35),(R (R u3 Z113 3) u35 35)⟩,⟨Z1159,Z5568,Z1159,Z1159⟩,⟨(R u70 Z1970 70),(R (R Z6797 u35 35) u99 99),(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨(R u115 Z2831 115),(R (R Z7787 u35 35) u99 99),(R u115 Z2831 115),(R u115 Z2831 115)⟩⟩,⟨⟨(R u65 Z434 65),(R Z5071 u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1335,Z5787,Z1335,Z1335⟩,⟨Z2165,Z7157,Z2165,Z2165⟩,Z3099⟩,⟨⟨(R u13 Z622 13),Z5189,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R u96 Z1457 96),Z6118,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u13 Z2314 13),Z7356,(R u13 Z2314 13),(R u13 Z2314 13)⟩,Z3397⟩,⟨⟨Z992,Z5334,Z992,Z992⟩,⟨(R u32 Z1638 32),Z6484,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2480 112),Z7647,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3830⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4917,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1196,Z5642,Z1196,Z1196⟩,⟨(R (R Z2029 u99 99) u101 101),Z6846,(R (R Z2029 u99 99) u101 101),(R (R Z2029 u99 99) u101 101)⟩,⟨Z2891,Z7828,Z2891,Z2891⟩⟩,⟨⟨Z488,Z5108,Z488,Z488⟩,⟨Z1354,Z5828,Z1354,Z1354⟩,⟨Z2187,Z7232,Z2187,Z2187⟩,(R (R Z3155 u117 117) u126 126)⟩,⟨⟨(R u13 Z738 13),Z5228,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨Z1510,Z6196,Z1510,Z1510⟩,⟨(R u48 Z2363 48),Z7385,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3512⟩,⟨⟨Z1023,Z5390,Z1023,Z1023⟩,⟨(R u96 Z1655 96),Z6552,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2646,Z7679,Z2646,Z2646⟩,Z3879⟩⟩,⟨⟨⟨(R u70 (R Z296 u66 66) 70),Z4973,(R u70 (R Z296 u66 66) 70),(R u70 (R Z296 u66 66) 70)⟩,⟨(R u96 Z1235 96),Z5701,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2071 112),Z7049,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R (R Z2998 u114 114) u126 126)⟩,⟨⟨Z519,Z5137,Z519,Z519⟩,⟨Z1389,(R Z5858 u126 126),Z1389,Z1389⟩,⟨(R Z2236 u99 99),Z7273,(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3234⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5264,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1548 96),Z6272,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2409 48),Z7547,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3616⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z5453,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1834,Z6630,Z1834,Z1834⟩,⟨(R Z2680 u114 114),Z7712,(R Z2680 u114 114),(R Z2680 u114 114)⟩,(R Z4749 u126 126)⟩⟩,⟨⟨⟨(R Z351 u67 67),(R Z5045 u126 126),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1292,Z5744,Z1292,Z1292⟩,⟨(R (R Z2135 u97 97) u121 121),Z7131,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,(R u115 Z3042 115)⟩,⟨⟨(R Z563 u67 67),Z5166,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1419 32),Z5978,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2261 48),Z7327,(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5293,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1599 96),(R (R Z6415 u35 35) u99 99),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2460 48),(R (R Z7602 u35 35) u99 99),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3710⟩,⟨⟨Z1125,Z5538,Z1125,Z1125⟩,⟨(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165),Z6704,(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165)⟩,⟨Z2787,Z7748,Z2787,Z2787⟩,Z4795⟩⟩⟩,⟨⟨⟨⟨Z158,Z4885,Z158,Z158⟩,⟨Z1164,(R Z5575 u126 126),Z1164,Z1164⟩,⟨(R u37 Z1991 37),(R (R Z6820 u35 35) u99 99),(R u37 Z1991 37),(R u37 Z1991 37)⟩,⟨Z2840,(R (R Z7791 u35 35) u99 99),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z447 65),Z5080,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1339,Z5806,Z1339,Z1339⟩,⟨Z2169,Z7181,Z2169,Z2169⟩,Z3104⟩,⟨⟨(R (R u13 (R (R Z643 u5 5) u9 9) 13) u141 141),Z5197,(R (R u13 (R (R Z643 u5 5) u9 9) 13) u141 141),(R (R u13 (R (R Z643 u5 5) u9 9) 13) u141 141)⟩,⟨(R u13 Z1482 13),(R (R Z6133 u35 35) u99 99),(R u13 Z1482 13),(R u13 Z1482 13)⟩,⟨(R (R Z2343 u77 77) u101 101),(R (R Z7364 u35 35) u99 99),(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,Z3436⟩,⟨⟨Z1002,Z5356,Z1002,Z1002⟩,⟨(R u96 Z1643 96),(R (R Z6498 u35 35) u99 99),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2484 112),(R (R Z7653 u35 35) u99 99),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3859⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4927,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u32 Z1203 32),Z5671,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2038 48),(R (R Z6851 u35 35) u99 99),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z2959⟩,⟨⟨Z495,(R Z5113 u126 126),Z495,Z495⟩,⟨Z1358,Z5832,Z1358,Z1358⟩,⟨Z2193,(R (R Z7248 u35 35) u99 99),Z2193,Z2193⟩,Z3175⟩,⟨⟨Z742,Z5247,Z742,Z742⟩,⟨(R Z1516 u77 77),Z6205,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u112 Z2378 112),(R (R Z7503 u35 35) u99 99),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3533⟩,⟨⟨Z1030,(R Z5395 u126 126),Z1030,Z1030⟩,⟨Z1712,(R (R Z6578 u35 35) u99 99),Z1712,Z1712⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z7691,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z3883⟩⟩,⟨⟨⟨Z308,Z4995,Z308,Z308⟩,⟨(R u96 Z1242 96),(R Z5707 u126 126),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2083,(R (R Z7086 u35 35) u99 99),Z2083,Z2083⟩,Z3009⟩,⟨⟨(R u3 Z532 3),Z5144,(R u3 Z532 3),(R u3 Z532 3)⟩,⟨Z1398,(R Z5868 u126 126),Z1398,Z1398⟩,⟨(R Z2240 u99 99),Z7280,(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3249⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5269,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1570 u126 126),Z6288,(R Z1570 u126 126),(R Z1570 u126 126)⟩,⟨(R u112 Z2429 112),Z7571,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3620⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z5488,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1844,Z6660,Z1844,Z1844⟩,⟨Z2750,Z7716,Z2750,Z2750⟩,Z4762⟩⟩,⟨⟨⟨(R Z374 u6 6),Z5055,(R Z374 u6 6),(R Z374 u6 6)⟩,⟨(R (R Z1305 u81 81) u121 121),Z5751,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨Z2141,Z7136,Z2141,Z2141⟩,(R Z3048 u121 121)⟩,⟨⟨Z588,Z5172,Z588,Z588⟩,⟨(R u32 Z1426 32),Z6004,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2275 112),Z7336,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3331⟩,⟨⟨Z936,(R Z5301 u126 126),Z936,Z936⟩,⟨(R u96 Z1603 96),Z6432,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2466 48),Z7614,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3716⟩,⟨⟨Z1130,Z5543,Z1130,Z1130⟩,⟨(R u37 Z1925 37),Z6736,(R u37 Z1925 37),(R u37 Z1925 37)⟩,⟨Z2807,Z7760,Z2807,Z2807⟩,(R Z4824 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z4854,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨(R u70 Z1138 70),Z5560,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R Z1950 u6 6),Z6760,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨(R u115 Z2818 115),(R (R Z7779 u35 35) u99 99),(R u115 Z2818 115),(R u115 Z2818 115)⟩⟩,⟨⟨(R u70 Z380 70),Z5062,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1315,(R Z5766 u126 126),Z1315,Z1315⟩,⟨Z2151,(R (R Z7142 u35 35) u99 99),Z2151,Z2151⟩,Z3074⟩,⟨⟨Z600,(R Z5181 u126 126),Z600,Z600⟩,⟨(R u96 Z1444 96),Z6020,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2286 112),Z7343,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3340⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5306,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1608 96),(R (R Z6457 u35 35) u99 99),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2473 112),Z7636,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3762⟩⟩,⟨⟨⟨Z185,(R Z4903 u126 126),Z185,Z185⟩,⟨Z1185,Z5585,Z1185,Z1185⟩,⟨Z2013,Z6834,Z2013,Z2013⟩,⟨Z2867,(R (R Z7796 u35 35) u99 99),Z2867,Z2867⟩⟩,⟨⟨Z472,Z5087,Z472,Z472⟩,⟨Z1347,Z5817,Z1347,Z1347⟩,⟨Z2178,(R (R Z7218 u35 35) u99 99),Z2178,Z2178⟩,Z3121⟩,⟨⟨(R Z697 u6 6),Z5203,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1488,Z6152,Z1488,Z1488⟩,⟨(R u48 Z2349 48),(R (R Z7369 u35 35) u99 99),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3455⟩,⟨⟨Z1014,Z5368,Z1014,Z1014⟩,⟨(R u96 Z1648 96),Z6528,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u115 (R u113 Z2605 113) 115),(R (R Z7658 u35 35) u99 99),(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩,Z3864⟩⟩,⟨⟨⟨(R u70 Z283 70),Z4936,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨(R u32 Z1215 32),(R Z5685 u126 126),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2048 48),Z6863,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,⟨⟨(R Z506 u66 66),Z5127,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨Z1374,Z5840,Z1374,Z1374⟩,⟨(R Z2211 u35 35),(R (R Z7258 u35 35) u99 99),(R Z2211 u35 35),(R Z2211 u35 35)⟩,Z3182⟩,⟨⟨Z768,(R Z5256 u126 126),Z768,Z768⟩,⟨(R u32 Z1531 32),Z6240,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2402 48),(R (R Z7532 u35 35) u99 99),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3572⟩,⟨⟨Z1038,Z5402,Z1038,Z1038⟩,⟨(R (R Z1759 u97 97) u114 114),(R (R Z6588 u35 35) u99 99),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u115 Z2662 115),(R (R Z7698 u35 35) u99 99),(R u115 Z2662 115),(R u115 Z2662 115)⟩,Z4734⟩⟩,⟨⟨⟨Z320,Z5014,Z320,Z320⟩,⟨Z1255,Z5727,Z1255,Z1255⟩,⟨Z2110,(R (R Z7109 u35 35) u99 99),Z2110,Z2110⟩,(R (R (R Z3025 u51 51) u57 57) u187 187)⟩,⟨⟨Z548,Z5152,Z548,Z548⟩,⟨Z1403,Z5930,Z1403,Z1403⟩,⟨(R u48 Z2248 48),Z7315,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3260⟩,⟨⟨Z894,Z5284,Z894,Z894⟩,⟨(R u32 Z1576 32),(R (R Z6368 u35 35) u99 99),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2434 112),(R (R Z7588 u35 35) u99 99),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3660⟩,⟨⟨Z1099,Z5521,Z1099,Z1099⟩,⟨Z1860,Z6680,Z1860,Z1860⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R Z7734 u35 35) u99 99),(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,Z4768⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z4863,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1143,(R Z5564 u126 126),Z1143,Z1143⟩,⟨Z1967,Z6773,Z1967,Z1967⟩,⟨Z2822,(R (R Z7783 u35 35) u99 99),Z2822,Z2822⟩⟩,⟨⟨(R u70 Z392 70),Z5068,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1329,(R Z5777 u126 126),Z1329,Z1329⟩,⟨Z2159,Z7153,Z2159,Z2159⟩,Z3080⟩,⟨⟨Z616,(R Z5185 u126 126),Z616,Z616⟩,⟨(R u96 Z1451 96),Z6113,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u37 (R u13 Z2310 13) 37),Z7352,(R u37 (R u13 Z2310 13) 37),(R u37 (R u13 Z2310 13) 37)⟩,Z3393⟩,⟨⟨(R u115 Z980 115),Z5328,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨(R u32 Z1630 32),Z6472,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2477 112),(R (R Z7643 u35 35) u99 99),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3827⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4914,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1193,Z5624,Z1193,Z1193⟩,⟨(R (R Z2026 u99 99) u101 101),Z6843,(R (R Z2026 u99 99) u101 101),(R (R Z2026 u99 99) u101 101)⟩,⟨Z2879,Z7823,Z2879,Z2879⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),(R Z5100 u126 126),(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨Z1351,Z5825,Z1351,Z1351⟩,⟨Z2184,Z7228,Z2184,Z2184⟩,Z3147⟩,⟨⟨(R u13 Z735 13),Z5217,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨Z1503,Z6168,Z1503,Z1503⟩,⟨(R u48 Z2360 48),Z7381,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3467⟩,⟨⟨Z1018,(R Z5380 u126 126),Z1018,Z1018⟩,⟨(R u96 Z1652 96),(R (R Z6535 u35 35) u99 99),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u115 (R Z2626 u99 99) 115),Z7669,(R u115 (R Z2626 u99 99) 115),(R u115 (R Z2626 u99 99) 115)⟩,Z3876⟩⟩,⟨⟨⟨(R u70 Z293 70),(R Z4950 u126 126),(R u70 Z293 70),(R u70 Z293 70)⟩,⟨(R u32 Z1221 32),(R Z5691 u126 126),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2064 112),Z6877,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R (R (R Z2994 u114 114) u121 121) u126 126)⟩,⟨⟨Z512,Z5133,Z512,Z512⟩,⟨Z1381,Z5849,Z1381,Z1381⟩,⟨Z2227,(R (R Z7262 u35 35) u99 99),Z2227,Z2227⟩,Z3228⟩,⟨⟨(R Z774 u77 77),Z5261,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u32 Z1535 32),(R (R Z6259 u35 35) u99 99),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2406 48),(R (R Z7536 u35 35) u99 99),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3589⟩,⟨⟨Z1042,(R Z5413 u126 126),Z1042,Z1042⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R Z6596 u35 35) u99 99),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨Z2672,(R (R Z7702 u35 35) u99 99),Z2672,Z2672⟩,Z4743⟩⟩,⟨⟨⟨(R Z347 u67 67),Z5028,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1281,Z5733,Z1281,Z1281⟩,⟨(R (R Z2130 u97 97) u121 121),Z7121,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,(R u115 Z3033 115)⟩,⟨⟨(R Z559 u67 67),Z5160,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1409,Z5958,Z1409,Z1409⟩,⟨(R u48 Z2255 48),Z7321,(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5289,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1580 32),Z6392,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2456 48),(R (R Z7599 u35 35) u99 99),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3684⟩,⟨⟨(R Z1119 u6 6),Z5529,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R Z1869 u99 99),Z6696,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R Z7738 u35 35) u99 99),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z4779⟩⟩⟩,⟨⟨⟨⟨Z141,Z4876,Z141,Z141⟩,⟨Z1160,(R Z5570 u126 126),Z1160,Z1160⟩,⟨(R Z1971 u101 101),(R (R Z6809 u35 35) u99 99),(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨(R u115 Z2832 115),(R (R Z7788 u35 35) u99 99),(R u115 Z2832 115),(R u115 Z2832 115)⟩⟩,⟨⟨(R u65 Z440 65),Z5072,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1336,(R Z5788 u126 126),Z1336,Z1336⟩,⟨Z2166,Z7174,Z2166,Z2166⟩,Z3100⟩,⟨⟨(R u13 Z628 13),(R Z5192 u126 126),(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R u96 Z1458 96),Z6120,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u37 (R u13 Z2315 13) 37),Z7357,(R u37 (R u13 Z2315 13) 37),(R u37 (R u13 Z2315 13) 37)⟩,Z3399⟩,⟨⟨Z993,(R Z5338 u126 126),Z993,Z993⟩,⟨(R u32 Z1639 32),Z6492,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2481 112),Z7649,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3831⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z4921,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1198,Z5649,Z1198,Z1198⟩,⟨Z2030,Z6847,Z2030,Z2030⟩,⟨Z2892,Z7830,Z2892,Z2892⟩⟩,⟨⟨Z489,Z5109,Z489,Z489⟩,⟨Z1355,Z5829,Z1355,Z1355⟩,⟨Z2188,Z7235,Z2188,Z2188⟩,(R (R (R Z3156 u117 117) u121 121) u126 126)⟩,⟨⟨(R u13 Z739 13),Z5230,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R Z1513 u77 77),(R (R Z6198 u35 35) u99 99),(R Z1513 u77 77),(R Z1513 u77 77)⟩,⟨(R u48 Z2364 48),Z7389,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3514⟩,⟨⟨Z1025,Z5391,Z1025,Z1025⟩,⟨(R u96 Z1656 96),Z6560,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2647,Z7681,Z2647,Z2647⟩,Z3880⟩⟩,⟨⟨⟨(R u70 (R Z298 u66 66) 70),(R Z4977 u126 126),(R u70 (R Z298 u66 66) 70),(R u70 (R Z298 u66 66) 70)⟩,⟨(R u96 Z1236 96),(R Z5703 u126 126),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2073 112),(R (R Z7059 u35 35) u99 99),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2999⟩,⟨⟨Z522,Z5138,Z522,Z522⟩,⟨Z1390,Z5859,Z1390,Z1390⟩,⟨(R Z2237 u99 99),Z7276,(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3235⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5265,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1556 96),Z6274,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2410 48),Z7548,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3617⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z5459,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R Z1839 u35 35),Z6632,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨Z2734,Z7713,Z2734,Z2734⟩,Z4751⟩⟩,⟨⟨⟨(R Z352 u67 67),Z5046,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R Z1301 u81 81),(R Z5745 u126 126),(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2136,Z7132,Z2136,Z2136⟩,(R u115 Z3043 115)⟩,⟨⟨(R Z564 u67 67),Z5167,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1420 32),Z5992,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2269 112),Z7332,(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5294,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1600 96),(R (R Z6416 u35 35) u99 99),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2461 48),(R (R Z7603 u35 35) u99 99),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3712⟩,⟨⟨Z1126,Z5539,Z1126,Z1126⟩,⟨(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165),Z6710,(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165)⟩,⟨Z2795,Z7749,Z2795,Z2795⟩,Z4816⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z4887 u126 126),Z159,Z159⟩,⟨Z1167,Z5576,Z1167,Z1167⟩,⟨(R u37 Z1992 37),Z6826,(R u37 Z1992 37),(R u37 Z1992 37)⟩,⟨Z2841,(R (R Z7792 u35 35) u99 99),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z452 65),Z5081,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1340,Z5810,Z1340,Z1340⟩,⟨Z2170,Z7183,Z2170,Z2170⟩,Z3105⟩,⟨⟨(R (R u13 (R (R Z644 u5 5) u9 9) 13) u141 141),Z5198,(R (R u13 (R (R Z644 u5 5) u9 9) 13) u141 141),(R (R u13 (R (R Z644 u5 5) u9 9) 13) u141 141)⟩,⟨(R u13 Z1483 13),(R (R Z6134 u35 35) u99 99),(R u13 Z1483 13),(R u13 Z1483 13)⟩,⟨(R Z2344 u77 77),(R (R Z7365 u35 35) u99 99),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3437⟩,⟨⟨Z1005,Z5357,Z1005,Z1005⟩,⟨(R u96 Z1644 96),(R (R Z6500 u35 35) u99 99),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2485 112),(R (R Z7654 u35 35) u99 99),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3860⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4929,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u32 Z1206 32),Z5679,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2039 48),(R (R Z6852 u35 35) u99 99),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2962⟩,⟨⟨Z497,Z5114,Z497,Z497⟩,⟨Z1359,(R Z5833 u126 126),Z1359,Z1359⟩,⟨Z2201,Z7250,Z2201,Z2201⟩,Z3176⟩,⟨⟨Z743,Z5248,Z743,Z743⟩,⟨(R u32 Z1520 32),Z6208,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2385 112),(R (R Z7513 u35 35) u99 99),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3536⟩,⟨⟨Z1031,Z5396,Z1031,Z1031⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R Z6580 u35 35) u99 99),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7692,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z3884⟩⟩,⟨⟨⟨Z309,Z4996,Z309,Z309⟩,⟨(R u96 Z1244 96),Z5712,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2084,Z7091,Z2084,Z2084⟩,Z3018⟩,⟨⟨Z539,Z5145,Z539,Z539⟩,⟨Z1399,Z5870,Z1399,Z1399⟩,⟨(R Z2241 u99 99),Z7287,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3250⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5272,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1572,Z6290,Z1572,Z1572⟩,⟨(R u112 Z2430 112),Z7578,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3652⟩,⟨⟨(R (R Z1091 u81 81) u117 117),(R Z5497 u126 126),(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z1856,Z6664,Z1856,Z1856⟩,⟨Z2754,Z7717,Z2754,Z2754⟩,Z4763⟩⟩,⟨⟨⟨(R Z375 u6 6),(R Z5056 u126 126),(R Z375 u6 6),(R Z375 u6 6)⟩,⟨(R (R Z1306 u81 81) u121 121),(R Z5752 u126 126),(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨Z2143,(R (R Z7138 u35 35) u99 99),Z2143,Z2143⟩,Z3052⟩,⟨⟨Z590,Z5173,Z590,Z590⟩,⟨(R u32 Z1430 32),Z6008,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2279 112),Z7337,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3333⟩,⟨⟨Z941,Z5302,Z941,Z941⟩,⟨(R u96 Z1604 96),Z6436,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2468 48),Z7615,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3758⟩,⟨⟨(R u70 Z1131 70),Z5547,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u37 Z1927 37),(R (R Z6739 u35 35) u99 99),(R u37 Z1927 37),(R u37 Z1927 37)⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),Z7763,(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩,Z4839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z4860,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1139,Z5561,Z1139,Z1139⟩,⟨Z1962,Z6761,Z1962,Z1962⟩,⟨(R u115 Z2819 115),(R (R Z7780 u35 35) u99 99),(R u115 Z2819 115),(R u115 Z2819 115)⟩⟩,⟨⟨(R u70 Z382 70),Z5065,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1316,Z5768,Z1316,Z1316⟩,⟨Z2154,(R (R Z7143 u35 35) u99 99),Z2154,Z2154⟩,Z3075⟩,⟨⟨Z605,Z5182,Z605,Z605⟩,⟨(R u96 Z1445 96),Z6022,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2287 112),(R (R Z7344 u35 35) u99 99),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3341⟩,⟨⟨Z967,(R Z5308 u126 126),Z967,Z967⟩,⟨(R u32 Z1627 32),(R (R Z6458 u35 35) u99 99),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2474 112),Z7638,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3763⟩⟩,⟨⟨⟨Z186,Z4904,Z186,Z186⟩,⟨Z1186,(R Z5586 u126 126),Z1186,Z1186⟩,⟨Z2023,(R (R Z6839 u35 35) u99 99),Z2023,Z2023⟩,⟨Z2869,Z7818,Z2869,Z2869⟩⟩,⟨⟨Z475,Z5091,Z475,Z475⟩,⟨Z1348,Z5819,Z1348,Z1348⟩,⟨Z2179,Z7220,Z2179,Z2179⟩,(R (R (R Z3126 u53 53) u57 57) u189 189)⟩,⟨⟨(R u70 Z714 70),Z5204,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1497,Z6156,Z1497,Z1497⟩,⟨(R u48 Z2350 48),Z7377,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3456⟩,⟨⟨Z1015,Z5374,Z1015,Z1015⟩,⟨(R u96 Z1649 96),Z6532,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u115 (R u113 Z2612 113) 115),(R (R Z7659 u35 35) u99 99),(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩,Z3873⟩⟩,⟨⟨⟨(R u70 Z287 70),Z4940,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R u32 Z1216 32),Z5686,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2050 48),Z6865,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,⟨⟨(R Z509 u66 66),Z5128,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1375,(R Z5841 u126 126),Z1375,Z1375⟩,⟨(R Z2214 u35 35),(R (R Z7259 u35 35) u99 99),(R Z2214 u35 35),(R Z2214 u35 35)⟩,Z3184⟩,⟨⟨(R Z771 u77 77),Z5257,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u32 Z1532 32),Z6244,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2403 48),(R (R Z7533 u35 35) u99 99),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3575⟩,⟨⟨Z1039,Z5404,Z1039,Z1039⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R Z6590 u35 35) u99 99),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u115 Z2663 115),(R (R Z7699 u35 35) u99 99),(R u115 Z2663 115),(R u115 Z2663 115)⟩,Z4737⟩⟩,⟨⟨⟨Z328,Z5015,Z328,Z328⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5728,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2113,Z7111,Z2113,Z2113⟩,(R u115 Z3030 115)⟩,⟨⟨Z550,Z5153,Z550,Z550⟩,⟨Z1406,Z5934,Z1406,Z1406⟩,⟨(R u48 Z2249 48),Z7316,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3261⟩,⟨⟨(R (R (R Z904 u2 2) u17 17) u146 146),Z5285,(R (R (R Z904 u2 2) u17 17) u146 146),(R (R (R Z904 u2 2) u17 17) u146 146)⟩,⟨(R u32 Z1577 32),Z6380,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2435 112),Z7590,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3672⟩,⟨⟨Z1102,Z5522,Z1102,Z1102⟩,⟨Z1863,Z6684,Z1863,Z1863⟩,⟨Z2776,(R (R Z7735 u35 35) u99 99),Z2776,Z2776⟩,Z4773⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z4864,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1148,Z5565,Z1148,Z1148⟩,⟨(R u70 Z1968 70),Z6774,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨Z2823,(R (R Z7785 u35 35) u99 99),Z2823,Z2823⟩⟩,⟨⟨Z398,Z5069,Z398,Z398⟩,⟨Z1330,(R Z5784 u126 126),Z1330,Z1330⟩,⟨Z2162,Z7154,Z2162,Z2162⟩,Z3081⟩,⟨⟨Z617,Z5186,Z617,Z617⟩,⟨(R u96 Z1452 96),Z6114,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u37 Z2312 37),(R (R Z7353 u35 35) u99 99),(R u37 Z2312 37),(R u37 Z2312 37)⟩,Z3394⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5330,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u32 Z1633 32),Z6476,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2478 112),Z7645,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3828⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4915,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1194,Z5628,Z1194,Z1194⟩,⟨(R Z2027 u101 101),Z6844,(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨Z2887,Z7825,Z2887,Z2887⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5103,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨Z1352,(R Z5826 u126 126),Z1352,Z1352⟩,⟨Z2185,(R (R Z7229 u35 35) u99 99),Z2185,Z2185⟩,(R (R (R Z3152 u117 117) u121 121) u126 126)⟩,⟨⟨(R u13 Z736 13),Z5225,(R u13 Z736 13),(R u13 Z736 13)⟩,⟨Z1505,Z6172,Z1505,Z1505⟩,⟨(R u48 Z2361 48),Z7382,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3509⟩,⟨⟨Z1019,Z5381,Z1019,Z1019⟩,⟨(R u96 Z1653 96),(R (R Z6536 u35 35) u99 99),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2628,Z7670,Z2628,Z2628⟩,Z3877⟩⟩,⟨⟨⟨(R u70 (R Z294 u66 66) 70),Z4967,(R u70 (R Z294 u66 66) 70),(R u70 (R Z294 u66 66) 70)⟩,⟨(R u96 Z1229 96),Z5692,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2067 112),Z6878,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R (R Z2996 u114 114) u121 121)⟩,⟨⟨(R u3 Z517 3),Z5134,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨Z1385,(R Z5852 u126 126),Z1385,Z1385⟩,⟨Z2228,(R (R Z7263 u35 35) u99 99),Z2228,Z2228⟩,Z3229⟩,⟨⟨Z775,Z5262,Z775,Z775⟩,⟨(R u96 Z1546 96),(R (R Z6260 u35 35) u99 99),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2407 48),(R (R Z7537 u35 35) u99 99),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3614⟩,⟨⟨Z1044,Z5414,Z1044,Z1044⟩,⟨Z1818,(R (R Z6598 u35 35) u99 99),Z1818,Z1818⟩,⟨Z2673,(R (R Z7703 u35 35) u99 99),Z2673,Z2673⟩,Z4744⟩⟩,⟨⟨⟨(R Z348 u67 67),Z5030,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1283,Z5738,Z1283,Z1283⟩,⟨(R (R Z2133 u97 97) u121 121),(R (R Z7128 u35 35) u99 99),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,(R u115 Z3034 115)⟩,⟨⟨(R Z560 u67 67),Z5164,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1411,Z5964,Z1411,Z1411⟩,⟨(R u48 Z2259 48),(R (R Z7323 u35 35) u99 99),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5291,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1581 32),(R (R Z6413 u35 35) u99 99),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2457 48),(R (R Z7600 u35 35) u99 99),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3707⟩,⟨⟨(R Z1121 u6 6),Z5534,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1870,Z6698,Z1870,Z1870⟩,⟨(R (R (R Z2785 u114 114) u117 117) u126 126),(R (R Z7739 u35 35) u99 99),(R (R (R Z2785 u114 114) u117 117) u126 126),(R (R (R Z2785 u114 114) u117 117) u126 126)⟩,Z4789⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z4878,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨Z1161,Z5571,Z1161,Z1161⟩,⟨Z1977,Z6811,Z1977,Z1977⟩,⟨Z2833,(R (R Z7789 u35 35) u99 99),Z2833,Z2833⟩⟩,⟨⟨(R u65 Z441 65),Z5076,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1337,Z5795,Z1337,Z1337⟩,⟨Z2167,Z7178,Z2167,Z2167⟩,Z3101⟩,⟨⟨(R u13 Z634 13),Z5194,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨Z1466,Z6124,Z1466,Z1466⟩,⟨Z2327,Z7360,Z2327,Z2327⟩,Z3433⟩,⟨⟨Z995,Z5339,Z995,Z995⟩,⟨(R u32 Z1640 32),Z6496,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2482 112),Z7650,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3832⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z4923,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1199,(R Z5652 u126 126),Z1199,Z1199⟩,⟨(R u48 Z2032 48),(R (R Z6849 u35 35) u99 99),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2946,Z7847,Z2946,Z2946⟩⟩,⟨⟨Z491,Z5110,Z491,Z491⟩,⟨Z1356,(R Z5830 u126 126),Z1356,Z1356⟩,⟨Z2189,Z7238,Z2189,Z2189⟩,(R (R Z3157 u117 117) u121 121)⟩,⟨⟨(R u13 Z740 13),Z5236,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨Z1514,(R (R Z6199 u35 35) u99 99),Z1514,Z1514⟩,⟨(R u112 Z2375 112),(R (R Z7492 u35 35) u99 99),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3515⟩,⟨⟨Z1027,Z5393,Z1027,Z1027⟩,⟨(R u96 Z1657 96),(R (R Z6574 u35 35) u99 99),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2648,(R (R Z7688 u35 35) u99 99),Z2648,Z2648⟩,Z3881⟩⟩,⟨⟨⟨(R u70 (R Z299 u66 66) 70),Z4992,(R u70 (R Z299 u66 66) 70),(R u70 (R Z299 u66 66) 70)⟩,⟨(R u96 Z1238 96),Z5704,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2074 112),Z7061,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3005⟩,⟨⟨(R u3 Z530 3),Z5141,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨Z1394,(R Z5862 u126 126),Z1394,Z1394⟩,⟨Z2238,Z7278,Z2238,Z2238⟩,Z3236⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z5266 u126 126),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1557 96),Z6278,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2411 48),Z7568,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3618⟩,⟨⟨Z1070,Z5480,Z1070,Z1070⟩,⟨(R Z1840 u35 35),Z6640,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨Z2748,Z7714,Z2748,Z2748⟩,Z4757⟩⟩,⟨⟨⟨Z353,(R Z5052 u126 126),Z353,Z353⟩,⟨(R (R Z1302 u81 81) u121 121),Z5746,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z2138,Z7133,Z2138,Z2138⟩,Z3044⟩,⟨⟨Z565,Z5168,Z565,Z565⟩,⟨(R u32 Z1424 32),(R (R Z5994 u35 35) u99 99),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2273 112),Z7333,(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R Z5296 u126 126),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1601 96),Z6422,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2462 48),(R (R Z7604 u35 35) u99 99),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3713⟩,⟨⟨(R u70 Z1127 70),(R Z5540 u126 126),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165),Z6712,(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165)⟩,⟨Z2796,Z7752,Z2796,Z2796⟩,Z4819⟩⟩⟩,⟨⟨⟨⟨Z160,Z4888,Z160,Z160⟩,⟨Z1169,Z5580,Z1169,Z1169⟩,⟨(R u37 Z1993 37),Z6829,(R u37 Z1993 37),(R u37 Z1993 37)⟩,⟨Z2864,(R (R Z7793 u35 35) u99 99),Z2864,Z2864⟩⟩,⟨⟨(R Z455 u77 77),Z5082,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1341,Z5813,Z1341,Z1341⟩,⟨Z2171,Z7202,Z2171,Z2171⟩,Z3108⟩,⟨⟨Z671,Z5200,Z671,Z671⟩,⟨Z1484,(R (R Z6135 u35 35) u99 99),Z1484,Z1484⟩,⟨(R (R Z2345 u77 77) u101 101),(R (R Z7366 u35 35) u99 99),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,Z3439⟩,⟨⟨Z1008,Z5359,Z1008,Z1008⟩,⟨(R u96 Z1645 96),Z6512,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2487 112),(R (R Z7655 u35 35) u99 99),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3861⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4930,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u32 Z1209 32),Z5680,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2044 48),(R (R Z6853 u35 35) u99 99),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z2965⟩,⟨⟨Z498,Z5116,Z498,Z498⟩,⟨Z1360,Z5836,Z1360,Z1360⟩,⟨Z2202,Z7251,Z2202,Z2202⟩,Z3179⟩,⟨⟨Z744,Z5250,Z744,Z744⟩,⟨(R u32 Z1521 32),Z6212,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2387 112),Z7515,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3540⟩,⟨⟨Z1034,Z5397,Z1034,Z1034⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R Z6582 u35 35) u99 99),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z7693,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z3885⟩⟩,⟨⟨⟨Z310,(R Z5000 u126 126),Z310,Z310⟩,⟨(R u96 Z1245 96),Z5720,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R Z7098 u35 35) u99 99),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,(R (R (R Z3020 u51 51) u57 57) u187 187)⟩,⟨⟨Z541,(R Z5146 u126 126),Z541,Z541⟩,⟨Z1400,(R Z5871 u126 126),Z1400,Z1400⟩,⟨Z2242,Z7307,Z2242,Z2242⟩,Z3251⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5273,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1573 32),Z6364,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2431 112),(R (R Z7579 u35 35) u99 99),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3653⟩,⟨⟨(R (R Z1093 u81 81) u117 117),(R Z5501 u126 126),(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z1857,Z6670,Z1857,Z1857⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),Z7726,(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩,Z4764⟩⟩,⟨⟨⟨(R Z377 u6 6),Z5058,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨Z1307,Z5760,Z1307,Z1307⟩,⟨Z2144,(R (R Z7139 u35 35) u99 99),Z2144,Z2144⟩,Z3054⟩,⟨⟨Z591,Z5174,Z591,Z591⟩,⟨(R u32 Z1431 32),Z6012,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2280 112),Z7338,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3335⟩,⟨⟨(R u3 Z942 3),Z5303,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R u96 Z1605 96),Z6440,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2469 48),Z7627,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3759⟩,⟨⟨(R u70 Z1133 70),(R Z5549 u126 126),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u37 Z1929 37),Z6745,(R u37 Z1929 37),(R u37 Z1929 37)⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R Z7776 u35 35) u99 99),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,Z4842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z4861,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨(R u70 Z1140 70),Z5562,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u70 Z1963 70),(R (R Z6770 u35 35) u99 99),(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨(R u115 Z2820 115),(R (R Z7781 u35 35) u99 99),(R u115 Z2820 115),(R u115 Z2820 115)⟩⟩,⟨⟨Z385,Z5066,Z385,Z385⟩,⟨Z1317,(R Z5772 u126 126),Z1317,Z1317⟩,⟨Z2155,(R (R Z7144 u35 35) u99 99),Z2155,Z2155⟩,Z3077⟩,⟨⟨Z612,Z5183,Z612,Z612⟩,⟨(R u96 Z1446 96),Z6026,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2295,Z7348,Z2295,Z2295⟩,Z3343⟩,⟨⟨(R u115 Z969 115),Z5309,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨(R u32 Z1628 32),(R (R Z6459 u35 35) u99 99),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2475 112),Z7640,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3764⟩⟩,⟨⟨⟨Z187,Z4909,Z187,Z187⟩,⟨Z1190,Z5597,Z1190,Z1190⟩,⟨(R (R Z2024 u99 99) u101 101),Z6841,(R (R Z2024 u99 99) u101 101),(R (R Z2024 u99 99) u101 101)⟩,⟨Z2870,Z7819,Z2870,Z2870⟩⟩,⟨⟨Z478,Z5096,Z478,Z478⟩,⟨Z1349,Z5823,Z1349,Z1349⟩,⟨Z2182,Z7223,Z2182,Z2182⟩,(R (R (R Z3130 u53 53) u57 57) u189 189)⟩,⟨⟨(R Z720 u77 77),(R Z5206 u126 126),(R Z720 u77 77),(R Z720 u77 77)⟩,⟨Z1499,Z6160,Z1499,Z1499⟩,⟨(R u48 Z2351 48),Z7379,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3460⟩,⟨⟨Z1016,Z5376,Z1016,Z1016⟩,⟨(R u96 Z1650 96),(R (R Z6533 u35 35) u99 99),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u115 (R u113 Z2614 113) 115),Z7667,(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩,Z3874⟩⟩,⟨⟨⟨(R u70 Z288 70),Z4946,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R u32 Z1218 32),Z5687,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2058 112),Z6866,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z2988⟩,⟨⟨(R Z510 u66 66),Z5131,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1376,Z5842,Z1376,Z1376⟩,⟨Z2218,(R (R Z7260 u35 35) u99 99),Z2218,Z2218⟩,Z3211⟩,⟨⟨(R Z772 u77 77),Z5258,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u32 Z1533 32),(R (R Z6257 u35 35) u99 99),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2404 48),(R (R Z7534 u35 35) u99 99),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3577⟩,⟨⟨Z1040,(R Z5406 u126 126),Z1040,Z1040⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R Z6592 u35 35) u99 99),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u115 Z2664 115),(R (R Z7700 u35 35) u99 99),(R u115 Z2664 115),(R u115 Z2664 115)⟩,Z4739⟩⟩,⟨⟨⟨Z334,Z5017,Z334,Z334⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R Z5730 u126 126),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2116,Z7118,Z2116,Z2116⟩,Z3031⟩,⟨⟨Z551,(R Z5155 u126 126),Z551,Z551⟩,⟨Z1407,Z5942,Z1407,Z1407⟩,⟨(R u48 Z2253 48),Z7317,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3262⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5287,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1578 32),Z6384,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2436 112),Z7594,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3675⟩,⟨⟨Z1104,Z5525,Z1104,Z1104⟩,⟨(R Z1865 u99 99),Z6686,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R (R (R Z2781 u114 114) u117 117) u126 126),(R (R Z7736 u35 35) u99 99),(R (R (R Z2781 u114 114) u117 117) u126 126),(R (R (R Z2781 u114 114) u117 117) u126 126)⟩,Z4774⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),(R Z4866 u126 126),(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨Z1152,Z5566,Z1152,Z1152⟩,⟨(R u70 Z1969 70),Z6775,(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨(R u115 Z2830 115),(R (R Z7786 u35 35) u99 99),(R u115 Z2830 115),(R u115 Z2830 115)⟩⟩,⟨⟨Z404,Z5070,Z404,Z404⟩,⟨Z1333,Z5785,Z1333,Z1333⟩,⟨Z2164,Z7155,Z2164,Z2164⟩,Z3092⟩,⟨⟨(R u13 Z621 13),(R Z5188 u126 126),(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u96 Z1456 96),Z6116,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u37 (R u13 Z2313 13) 37),Z7355,(R u37 (R u13 Z2313 13) 37),(R u37 (R u13 Z2313 13) 37)⟩,Z3395⟩,⟨⟨Z989,Z5333,Z989,Z989⟩,⟨(R u32 Z1636 32),Z6480,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2479 112),Z7646,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3829⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4916,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1195,Z5635,Z1195,Z1195⟩,⟨(R Z2028 u99 99),Z6845,(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨Z2890,Z7826,Z2890,Z2890⟩⟩,⟨⟨Z486,Z5104,Z486,Z486⟩,⟨Z1353,Z5827,Z1353,Z1353⟩,⟨Z2186,Z7231,Z2186,Z2186⟩,(R (R (R Z3153 u117 117) u121 121) u126 126)⟩,⟨⟨(R u13 Z737 13),Z5227,(R u13 Z737 13),(R u13 Z737 13)⟩,⟨Z1507,Z6180,Z1507,Z1507⟩,⟨(R u48 Z2362 48),Z7383,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3510⟩,⟨⟨Z1021,Z5389,Z1021,Z1021⟩,⟨(R u96 Z1654 96),Z6548,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2645,Z7671,Z2645,Z2645⟩,Z3878⟩⟩,⟨⟨⟨(R u70 (R Z295 u66 66) 70),Z4971,(R u70 (R Z295 u66 66) 70),(R u70 (R Z295 u66 66) 70)⟩,⟨(R u96 Z1232 96),Z5697,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2070 112),(R (R Z7044 u35 35) u99 99),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R (R (R Z2997 u114 114) u121 121) u126 126)⟩,⟨⟨Z518,(R Z5136 u126 126),Z518,Z518⟩,⟨Z1388,Z5856,Z1388,Z1388⟩,⟨Z2231,(R (R Z7264 u35 35) u99 99),Z2231,Z2231⟩,Z3233⟩,⟨⟨Z777,Z5263,Z777,Z777⟩,⟨(R u96 Z1547 96),Z6270,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2408 48),(R (R Z7538 u35 35) u99 99),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3615⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R Z5417 u126 126),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1832,(R (R Z6600 u35 35) u99 99),Z1832,Z1832⟩,⟨Z2674,(R (R Z7704 u35 35) u99 99),Z2674,Z2674⟩,Z4745⟩⟩,⟨⟨⟨(R Z349 u67 67),Z5036,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1286,Z5743,Z1286,Z1286⟩,⟨(R (R Z2134 u97 97) u121 121),Z7130,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,Z3035⟩,⟨⟨(R Z562 u67 67),Z5165,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1418 32),Z5973,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2260 48),Z7325,(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z920,Z5292,Z920,Z920⟩,⟨(R u32 Z1582 32),(R (R Z6414 u35 35) u99 99),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2458 48),(R (R Z7601 u35 35) u99 99),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3708⟩,⟨⟨Z1122,Z5537,Z1122,Z1122⟩,⟨(R u37 Z1873 37),Z6700,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R (R Z2786 u114 114) u126 126),(R (R Z7740 u35 35) u99 99),(R (R Z2786 u114 114) u126 126),(R (R Z2786 u114 114) u126 126)⟩,Z4791⟩⟩⟩,⟨⟨⟨⟨(R u3 Z150 3),(R Z4881 u126 126),(R u3 Z150 3),(R u3 Z150 3)⟩,⟨Z1163,Z5574,Z1163,Z1163⟩,⟨(R u37 Z1980 37),Z6819,(R u37 Z1980 37),(R u37 Z1980 37)⟩,⟨(R Z2837 u117 117),(R (R Z7790 u35 35) u99 99),(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨(R u65 Z446 65),Z5077,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1338,Z5801,Z1338,Z1338⟩,⟨Z2168,(R (R Z7179 u35 35) u99 99),Z2168,Z2168⟩,Z3103⟩,⟨⟨(R (R u13 (R (R Z639 u5 5) u9 9) 13) u141 141),Z5196,(R (R u13 (R (R Z639 u5 5) u9 9) 13) u141 141),(R (R u13 (R (R Z639 u5 5) u9 9) 13) u141 141)⟩,⟨(R u13 Z1480 13),Z6128,(R u13 Z1480 13),(R u13 Z1480 13)⟩,⟨Z2333,(R (R Z7363 u35 35) u99 99),Z2333,Z2333⟩,Z3434⟩,⟨⟨Z997,Z5353,Z997,Z997⟩,⟨(R u32 Z1642 32),(R (R Z6497 u35 35) u99 99),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2483 112),Z7651,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4926,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1201,Z5658,Z1201,Z1201⟩,⟨(R u48 Z2035 48),(R (R Z6850 u35 35) u99 99),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z2958⟩,⟨⟨Z492,Z5111,Z492,Z492⟩,⟨Z1357,Z5831,Z1357,Z1357⟩,⟨Z2192,(R (R Z7239 u35 35) u99 99),Z2192,Z2192⟩,Z3163⟩,⟨⟨Z741,Z5242,Z741,Z741⟩,⟨(R Z1515 u77 77),(R (R Z6200 u35 35) u99 99),(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u112 Z2376 112),Z7498,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3528⟩,⟨⟨Z1029,Z5394,Z1029,Z1029⟩,⟨(R u96 Z1658 96),(R (R Z6576 u35 35) u99 99),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z7690,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z3882⟩⟩,⟨⟨⟨Z300,Z4994,Z300,Z300⟩,⟨(R u96 Z1241 96),Z5706,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2076 112),Z7064,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3006⟩,⟨⟨Z531,Z5143,Z531,Z531⟩,⟨Z1397,Z5865,Z1397,Z1397⟩,⟨(R Z2239 u99 99),Z7279,(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3248⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5267,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1559 96),Z6284,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2428 112),(R (R Z7569 u35 35) u99 99),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3619⟩,⟨⟨(R Z1089 u81 81),Z5483,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R Z1843 u35 35),Z6656,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨Z2749,Z7715,Z2749,Z2749⟩,Z4761⟩⟩,⟨⟨⟨Z360,Z5053,Z360,Z360⟩,⟨(R (R Z1304 u81 81) u121 121),Z5749,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨Z2140,Z7135,Z2140,Z2140⟩,(R u115 Z3045 115)⟩,⟨⟨Z567,(R Z5170 u126 126),Z567,Z567⟩,⟨(R u32 Z1425 32),(R (R Z5996 u35 35) u99 99),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2274 112),(R (R Z7334 u35 35) u99 99),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5298,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1602 96),Z6424,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2465 48),Z7612,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3715⟩,⟨⟨Z1128,Z5541,Z1128,Z1128⟩,⟨Z1924,Z6731,Z1924,Z1924⟩,⟨Z2797,Z7753,Z2797,Z2797⟩,Z4822⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z4899 u126 126),Z161,Z161⟩,⟨Z1175,(R Z5582 u126 126),Z1175,Z1175⟩,⟨Z1997,(R (R Z6830 u35 35) u99 99),Z1997,Z1997⟩,⟨Z2865,(R (R Z7794 u35 35) u99 99),Z2865,Z2865⟩⟩,⟨⟨Z459,Z5083,Z459,Z459⟩,⟨Z1342,Z5815,Z1342,Z1342⟩,⟨Z2172,(R (R Z7206 u35 35) u99 99),Z2172,Z2172⟩,Z3109⟩,⟨⟨(R u13 Z677 13),Z5201,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨(R u13 Z1485 13),(R (R Z6136 u35 35) u99 99),(R u13 Z1485 13),(R u13 Z1485 13)⟩,⟨(R (R Z2346 u77 77) u101 101),(R (R Z7367 u35 35) u99 99),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,Z3452⟩,⟨⟨Z1009,(R Z5361 u126 126),Z1009,Z1009⟩,⟨(R u96 Z1646 96),Z6516,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u115 (R u113 Z2602 113) 115),(R (R Z7656 u35 35) u99 99),(R u115 (R u113 Z2602 113) 115),(R u115 (R u113 Z2602 113) 115)⟩,Z3862⟩⟩,⟨⟨⟨(R u70 Z281 70),Z4932,(R u70 Z281 70),(R u70 Z281 70)⟩,⟨(R u32 Z1210 32),Z5681,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2045 48),(R (R Z6854 u35 35) u99 99),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,⟨⟨Z501,Z5122,Z501,Z501⟩,⟨Z1364,(R Z5837 u126 126),Z1364,Z1364⟩,⟨Z2205,Z7254,Z2205,Z2205⟩,Z3180⟩,⟨⟨Z749,Z5251,Z749,Z749⟩,⟨(R u32 Z1522 32),Z6216,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2389 112),Z7516,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3564⟩,⟨⟨Z1036,Z5399,Z1036,Z1036⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R Z6584 u35 35) u99 99),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u115 Z2659 115),Z7694,(R u115 Z2659 115),(R u115 Z2659 115)⟩,Z3886⟩⟩,⟨⟨⟨(R u3 Z318 3),Z5001,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨(R u96 Z1247 96),(R Z5723 u126 126),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z7100,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,(R (R (R Z3021 u51 51) u57 57) u187 187)⟩,⟨⟨Z542,Z5147,Z542,Z542⟩,⟨Z1401,(R Z5872 u126 126),Z1401,Z1401⟩,⟨(R u48 Z2243 48),Z7308,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3252⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z5275 u126 126),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1574 32),(R (R Z6365 u35 35) u99 99),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2432 112),Z7581,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3656⟩,⟨⟨(R (R Z1094 u81 81) u117 117),Z5505,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z1858,Z6672,Z1858,Z1858⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),Z7727,(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,(R Z4766 u126 126)⟩⟩,⟨⟨⟨Z378,Z5059,Z378,Z378⟩,⟨Z1312,Z5764,Z1312,Z1312⟩,⟨Z2145,(R (R Z7140 u35 35) u99 99),Z2145,Z2145⟩,Z3060⟩,⟨⟨Z593,Z5177,Z593,Z593⟩,⟨(R u32 Z1432 32),Z6014,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2281 112),Z7340,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3337⟩,⟨⟨(R u3 Z944 3),Z5304,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R u96 Z1606 96),Z6444,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2471 48),Z7633,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3760⟩,⟨⟨Z1134,Z5558,Z1134,Z1134⟩,⟨(R u37 Z1930 37),Z6754,(R u37 Z1930 37),(R u37 Z1930 37)⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R Z7777 u35 35) u99 99),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,(R Z4847 u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29160 ok29160)
