import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s28587 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342715) (lf 90117) (lf 90117)) (node (lf 11879702697) (lf 9298140892434703007788) (lf 11879702697) (lf 11879702697)) (node (lf 64327672045637) (lf 115459526344786) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104664330421) (lf 1107970178647932954) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 81605370723237347941498886) (lf 1135020368882270286) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 94905178124558541550665754) (lf 9371873843126332932172) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52232909905947) (lf 74774173073416) (lf 52232909905947) (lf 52232909905947)) (node (lf 114852675792889672658288700) (lf 115454224449586) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 32437673631771) (lf 6862900447727854010392) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548465) (lf 88520216100878) (lf 1548465) (lf 1548465)) (node (lf 761937) (lf 9076536752677232869390) (lf 761937) (lf 761937)) (node (lf 3211543) (lf 1099008059235991626) (lf 3211543) (lf 3211543))) (node (node (lf 1315079681447624741) (lf 7527046288075924013086) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1486230763086635018) (lf 4966465569) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 1639378441600868396) (lf 882787994900512790) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3408201))) (node (node (node (lf 13745036271621) (lf 878296495001272336) (lf 13745036271621) (lf 13745036271621)) (node (lf 64324987412517) (lf 9371873826633658515502) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106587207) (lf 141304022384750) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204444672243) (lf 9224480007033692536858) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10035389090458612408328) (lf 5829873768000938803216) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 4094009373) (lf 9298239990318203011150) (lf 4094009373) (lf 4094009373)) (node (lf 138003407855771) (lf 9002902895471056437256) (lf 138003407855771) (lf 138003407855771)) (node (lf 69826975227999) (lf 891820483325509700) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 837756402579759242) (lf 7526983236581629083676) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 46734143692805) (lf 738675003700289562) (lf 46734143692805) (lf 46734143692805)) (node (lf 1777873) (lf 9224254820455253835790) (lf 1777873) (lf 1777873)) (node (lf 3408159) (lf 1108019656671527022) (lf 3408159) (lf 3408159))) (node (node (lf 1384489) (lf 7600896314765679738910) (lf 1384489) (lf 1384489)) (node (lf 15906611405) (lf 1157540566109143108) (lf 15906611405) (lf 15906611405)) (node (lf 9298240007368016167116) (lf 9076689879462610255894) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3277139))) (node (node (node (lf 1812062219) (lf 878288799225069596) (lf 1812062219) (lf 1812062219)) (node (lf 12819292311) (lf 9372026952319524274228) (lf 12819292311) (lf 12819292311)) (node (lf 135804116164759) (lf 9224011622776840503304) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712130777) (lf 7748524313849688014884) (lf 16712130777) (lf 16712130777))) (node (node (lf 17044108140551) (lf 6862900443329807499280) (lf 17044108140551) (lf 17044108140551)) (node (lf 8523341883) (lf 9372081032898448162936) (lf 8523341883) (lf 8523341883)) (node (lf 8389369885) (lf 1107960283043577864) (lf 8389369885) (lf 8389369885)) (node (lf 2105597) (lf 9224317900536851087428) (lf 2105597) (lf 2105597))) (node (node (lf 17044242358287) (lf 6862972507520915324956) (lf 17044242358287) (lf 17044242358287)) (node (lf 5302198343) (lf 1062934183112704026) (lf 5302198343) (lf 5302198343)) (node (lf 1876133) (lf 9002956941965119864846) (lf 1876133) (lf 1876133)) (lf 3326251)) (node (node (lf 163830319906826) (lf 8043744273325080887326) (lf 163830319906826) (lf 163830319906826)) (node (lf 5436465225) (lf 945864778902454305) (lf 5436465225) (lf 5436465225)) (node (lf 1974385) (lf 7748371185964799000602) (lf 1974385) (lf 1974385)) (lf 3514795))) (node (node (node (lf 13758603409) (lf 900827138461597726) (lf 13758603409) (lf 13758603409)) (node (lf 16711622839) (lf 8043708259921224646714) (lf 16711622839) (lf 16711622839)) (node (lf 5973286937) (lf 9076491713382424199176) (lf 5973286937) (lf 5973286937)) (node (lf 139105067163867) (lf 1107975676206366756) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 117658348617879) (lf 8043681215233716191248) (lf 117658348617879) (lf 117658348617879)) (node (lf 516157) (lf 74771757015048) (lf 516157) (lf 516157)) (node (lf 6375989279) (lf 7231817309306648477710) (lf 6375989279) (lf 6375989279)) (node (lf 3457285) (lf 9002956972751445442630) (lf 3457285) (lf 3457285))) (node (node (lf 8191075032088930599054) (lf 9371783744745506291740) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12101460473106039095304) (lf 141298250629156) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16712081577) (lf 693636810953408534) (lf 16712081577) (lf 16712081577)) (lf 3359035)) (node (node (lf 7449468943) (lf 9371729710346070769708) (lf 7449468943) (lf 7449468943)) (node (lf 8855378520966094717072) (lf 1126008767151816774) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2007157) (lf 7748515301152875118618) (lf 2007157) (lf 2007157)) (lf 3539313)))) (node (node (node (node (lf 2483101701) (lf 3441021) (lf 2483101701) (lf 2483101701)) (node (lf 11879686289) (lf 9372080991117006307372) (lf 11879686289) (lf 11879686289)) (node (lf 119311307530437) (lf 1126015366369067090) (lf 119311307530437) (lf 119311307530437)) (node (lf 9150688575524852891828) (lf 9002956948562189631514) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 96217938927759) (lf 1135039060579942512) (lf 96217938927759) (lf 96217938927759)) (node (lf 137451705696443) (lf 9298140910026889052236) (lf 137451705696443) (lf 137451705696443)) (node (lf 67626072694859) (lf 7305793433487435923464) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067245789) (lf 137447141359666) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 50031738724379) (lf 9297996766251510611992) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515681) (lf 725164212468531222) (lf 1515681) (lf 1515681)) (node (lf 1056849) (lf 78070292037646) (lf 1056849) (lf 1056849)) (node (lf 3490073) (lf 135247849963594) (lf 3490073) (lf 3490073))) (node (node (lf 99517413531813) (lf 7600842271570151194654) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535388921925) (lf 7382384673) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057873069) (lf 1062931982679687190) (lf 132507057873069) (lf 132507057873069)) (lf 3195211))) (node (node (node (lf 79791760605864921497911300) (lf 981891930814890000) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 134702859460773) (lf 9372026949020989390894) (lf 134702859460773) (lf 134702859460773)) (node (lf 47834326425623) (lf 1157562559697469558) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775308983) (lf 945846087204618276) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14026940553) (lf 7526974222785304559632) (lf 14026940553) (lf 14026940553)) (node (lf 12685107373) (lf 9372026969911710318676) (lf 12685107373) (lf 12685107373)) (node (lf 1126020867820241050) (lf 1062924286098489352) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 140204578889951) (lf 9002902928456405270596) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 981886983952621706) (lf 8043492070646436053020) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1459212463588810756) (lf 141297579343898) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1712289) (lf 891790798927478798) (lf 1712289) (lf 1712289)) (lf 3178789)) (node (node (lf 11879653513) (lf 8855274911780210950174) (lf 11879653513) (lf 11879653513)) (node (lf 43435743043599) (lf 107762944950340) (lf 43435743043599) (lf 43435743043599)) (node (lf 9298226494919463764140) (lf 1107967979624677398) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3424597))) (node (node (node (lf 5033385995) (lf 900827138327379996) (lf 5033385995) (lf 5033385995)) (node (lf 3825655861) (lf 9371846809433940754486) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061571270) (lf 7231799291609604079624) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302812229816) (lf 9076689887159191650340) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 30238650327047) (lf 8855148803294062952464) (lf 30238650327047) (lf 30238650327047)) (node (lf 8523341871) (lf 141303082745889) (lf 8523341871) (lf 8523341871)) (node (lf 14832853149) (lf 6051207674188580175886) (lf 14832853149) (lf 14832853149)) (node (lf 3187075) (lf 1107993268392411204) (lf 3187075) (lf 3187075))) (node (node (lf 52228882915343) (lf 6863008536317934354460) (lf 52228882915343) (lf 52228882915343)) (node (lf 5302181895) (lf 1098966830100152346) (lf 5302181895) (lf 5302181895)) (node (lf 16443547845) (lf 9003074035555431710734) (lf 16443547845) (lf 16443547845)) (lf 3457327)) (node (node (lf 3288703013) (lf 9371927861033094037534) (lf 3288703013) (lf 3288703013)) (node (lf 5436448785) (lf 1157554859894734918) (lf 5436448785) (lf 5436448785)) (node (lf 13577380161132323012656) (lf 9076536759274302636058) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3178861))) (node (node (node (lf 112160656195722) (lf 1135014319085289502) (lf 112160656195722) (lf 112160656195722)) (node (lf 12416524441) (lf 8855419042361449857082) (lf 12416524441) (lf 12416524441)) (node (lf 14564384969) (lf 7305649318299359805448) (lf 14564384969) (lf 14564384969)) (node (lf 9372081034555501134010) (lf 945863679390810162) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1253401) (lf 9372026932528314974224) (lf 1253401) (lf 1253401)) (node (lf 499761) (lf 141296371875848) (lf 499761) (lf 499761)) (node (lf 17114587355) (lf 693632415322816526) (lf 17114587355) (lf 17114587355)) (node (lf 3383707) (lf 9003074066341757288518) (lf 3383707) (lf 3383707))) (node (node (lf 1318945) (lf 8043708243428550230044) (lf 1318945) (lf 1318945)) (node (lf 110514274869385) (lf 90170758905892) (lf 110514274869385) (lf 110514274869385)) (node (lf 136355549839528) (lf 9002704744784033169430) (lf 136355549839528) (lf 136355549839528)) (lf 3440961)) (node (node (lf 104465417232526) (lf 8043618180232095678508) (lf 104465417232526) (lf 104465417232526)) (node (lf 185823505580115) (lf 129749620441121) (lf 185823505580115) (lf 185823505580115)) (node (lf 68727329169461) (lf 9076680874462378754074) (lf 68727329169461) (lf 68727329169461)) (lf 3342709)))) (node (node (node (node (lf 1006706695) (lf 3359103) (lf 1006706695) (lf 1006706695)) (node (lf 1378133375436881971) (lf 8855274920576303972398) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 134704470319301) (lf 1126029660020228204) (lf 134704470319301) (lf 134704470319301)) (node (lf 8523817079) (lf 9003074042152501477402) (lf 8523817079) (lf 8523817079))) (node (node (lf 783713206245908618) (lf 5829855753602429288464) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 137451705688218) (lf 9372026965513663807564) (lf 137451705688218) (lf 137451705688218)) (node (lf 104576584825608357357961242) (lf 882780301137838088) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104664527037) (lf 1126015363751493682) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 50031738707979) (lf 9372080980121890029592) (lf 50031738707979) (lf 50031738707979)) (node (lf 2105505) (lf 882794047717539862) (lf 2105505) (lf 2105505)) (node (lf 1827033) (lf 1098956382189010958) (lf 1827033) (lf 1827033)) (node (lf 3293467) (lf 1126035154961088586) (lf 3293467) (lf 3293467))) (node (node (lf 125355869667493) (lf 6862999530218191224862) (lf 125355869667493) (lf 125355869667493)) (node (lf 59929625469003) (lf 141303619682354) (lf 59929625469003) (lf 59929625469003)) (node (lf 139104396091621) (lf 8707745990788493377558) (lf 139104396091621) (lf 139104396091621)) (lf 3342667))) (node (node (node (lf 110512261177481) (lf 878294296514854936) (lf 110512261177481) (lf 110512261177481)) (node (lf 1499191) (lf 8043618184630142189620) (lf 1499191) (lf 1499191)) (node (lf 135804250415315) (lf 7231763262812585050120) (lf 135804250415315) (lf 135804250415315)) (node (lf 1117028513516011702) (lf 1107975676205875236) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 14295670937) (lf 8043483056850111528976) (lf 14295670937) (lf 14295670937)) (node (lf 12685058205) (lf 9372062999808240975958) (lf 12685058205) (lf 12685058205)) (node (lf 6241869901) (lf 1125974681821200392) (lf 6241869901) (lf 6241869901)) (node (lf 1153061709118423230) (lf 1062957271447322692) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1279072875734892573) (lf 9371657643955939688476) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 125908377247941) (lf 891801247240732698) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876163) (lf 945833992576909326) (lf 1876163) (lf 1876163)) (lf 3326245)) (node (node (lf 1384585) (lf 8043681222930297585694) (lf 1384585) (lf 1384585)) (node (lf 114912858267791) (lf 1126007667169984545) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826572574799) (lf 9224434968838395494422) (lf 69826572574799) (lf 69826572574799)) (lf 3391835))) (node (node (node (lf 10403045515) (lf 981891931620196380) (lf 10403045515) (lf 10403045515)) (node (lf 3825639449) (lf 9371909859828724056118) (lf 3825639449) (lf 3825639449)) (node (lf 5973401685) (lf 9076473698983914684424) (lf 5973401685) (lf 5973401685)) (node (lf 68727731871803) (lf 1098968476817113124) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 10256632915856673923078) (lf 8043555114444149587984) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12819325087) (lf 1157507576733286408) (lf 12819325087) (lf 12819325087)) (node (lf 1826911) (lf 675618014397382670) (lf 1826911) (lf 1826911)) (node (lf 3260675) (lf 945864778902487110) (lf 3260675) (lf 3260675))) (node (node (lf 52231030431759) (lf 7527109337371195686940) (lf 52231030431759) (lf 52231030431759)) (node (lf 963883583378350274) (lf 1157562553523453978) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 909383) (lf 1107963581578461198) (lf 909383) (lf 909383)) (lf 3277107)) (node (node (lf 15906250925) (lf 9371765736944066543656) (lf 15906250925) (lf 15906250925)) (node (lf 14027448525) (lf 141300532625478) (lf 14027448525) (lf 14027448525)) (node (lf 16174948529) (lf 84667361804314) (lf 16174948529) (lf 16174948529)) (lf 3309935))) (node (node (node (lf 1171471) (lf 1144021519950659638) (lf 1171471) (lf 1171471)) (node (lf 4094124059) (lf 9372026955618059157562) (lf 4094124059) (lf 4094124059)) (node (lf 14564368537) (lf 738665113061720072) (lf 14564368537) (lf 14564368537)) (node (lf 9372076526007534436538) (lf 1126007667169984562) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 84628054252200188107210760) (lf 6346382606463792283672) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 401441) (lf 725164211931660302) (lf 401441) (lf 401441)) (node (lf 14967038111) (lf 738668407570071566) (lf 14967038111) (lf 14967038111)) (node (lf 3244303) (lf 1126008766681956422) (lf 3244303) (lf 3244303))) (node (node (lf 270353) (lf 9150566931048665137180) (lf 270353) (lf 270353)) (node (lf 13490512009) (lf 1157560355171254308) (lf 13490512009) (lf 13490512009)) (node (lf 1117024664285675688) (lf 7231862349700968775702) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3547567)) (node (node (lf 7583703087) (lf 9150503889449974857772) (lf 7583703087) (lf 7583703087)) (node (lf 1089988771796639938) (lf 134151224066122) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 1675407238955171892) (lf 8707755000186771390490) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3449251)))) (node (node (node (node (lf 4764852231) (lf 878285499884830736) (lf 4764852231) (lf 4764852231)) (node (lf 1482805) (lf 9371864819434403758126) (lf 1482805) (lf 1482805)) (node (lf 134705007206597) (lf 141303619682414) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528440148023) (lf 1107970178648227866) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 927837191354310794) (lf 7526956208386795044880) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8389107771) (lf 8855392031758801862734) (lf 8389107771) (lf 8389107771)) (node (lf 138003542139035) (lf 891787497976676360) (lf 138003542139035) (lf 138003542139035)) (node (lf 2089087) (lf 135247849963570) (lf 2089087) (lf 2089087))) (node (node (lf 10404369013426501148682) (lf 6641539521041959993372) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1728707) (lf 1062938032812687382) (lf 1728707) (lf 1728707)) (node (lf 1810649) (lf 882783597256802318) (lf 1810649) (lf 1810649)) (node (lf 3440925) (lf 1108000964973805650) (lf 3440925) (lf 3440925))) (node (node (lf 12215238824) (lf 8043600158137004769310) (lf 12215238824) (lf 12215238824)) (node (lf 15906513101) (lf 1157533969039278148) (lf 15906513101) (lf 15906513101)) (node (lf 139104127590605) (lf 891795194558070806) (lf 139104127590605) (lf 139104127590605)) (lf 3539277))) (node (node (node (lf 109962438246537) (lf 927848735823216664) (lf 109962438246537) (lf 109962438246537)) (node (lf 93696104730989123407855638) (lf 9298113875234985246772) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122609976631495) (lf 8707502788712033533960) (lf 122609976631495) (lf 122609976631495)) (node (lf 113643749955258445950812216) (lf 7748515306650433257508) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 116560313417880) (lf 6198817656675055681552) (lf 116560313417880) (lf 116560313417880)) (node (lf 1564735) (lf 9372081016405773746266) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 9076743914961557405704) (lf 8389369941) (lf 8389369941)) (node (lf 1056893) (lf 1126007667170033732) (lf 1056893) (lf 1056893))) (node (node (lf 12684861595) (lf 7527046286976412385308) (lf 12684861595) (lf 12684861595)) (node (lf 1026937276696404162) (lf 945844442769276954) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 133056612303042) (lf 1107963581578166286) (lf 133056612303042) (lf 133056612303042)) (lf 3195179)) (node (node (lf 12416524425) (lf 8855364983772758523934) (lf 12416524425) (lf 12416524425)) (node (lf 122059751022734) (lf 108856617779233) (lf 122059751022734) (lf 122059751022734)) (node (lf 8523735087) (lf 738675004639838234) (lf 8523735087) (lf 8523735087)) (lf 3408225))) (node (node (node (lf 11611119755) (lf 878294296917508126) (lf 11611119755) (lf 11611119755)) (node (lf 8120639513) (lf 9372080996614564446262) (lf 8120639513) (lf 8120639513)) (node (lf 5973385289) (lf 7305604282303086018568) (lf 5973385289) (lf 5973385289)) (node (lf 1702428837122097210) (lf 9076743930354720194596) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 100615985504407) (lf 7600896307069098344464) (lf 100615985504407) (lf 100615985504407)) (node (lf 17114325175) (lf 1157532865501102088) (lf 17114325175) (lf 17114325175)) (node (lf 6376087583) (lf 9002686725987477143566) (lf 6376087583) (lf 6376087583)) (node (lf 3326211) (lf 1107994367903744070) (lf 3326211) (lf 3326211))) (node (node (lf 87421577519247) (lf 8043618171436002656284) (lf 87421577519247) (lf 87421577519247)) (node (lf 1646665) (lf 1157532867380150308) (lf 1646665) (lf 1646665)) (node (lf 16711983305) (lf 9224480000436622770190) (lf 16711983305) (lf 16711983305)) (lf 3424565)) (node (node (lf 1433647) (lf 9372080988917983051816) (lf 1433647) (lf 1433647)) (node (lf 14027432137) (lf 1157559257941311558) (lf 14027432137) (lf 14027432137)) (node (lf 16443662547) (lf 1107970178647736346) (lf 16443662547) (lf 16443662547)) (lf 3441009))) (node (node (node (lf 43433863553039) (lf 1135017070347386952) (lf 43433863553039) (lf 43433863553039)) (node (lf 3959840795) (lf 9298086864632337252424) (lf 3959840795) (lf 3959840795)) (node (lf 51133398278219) (lf 891787497708077064) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366109) (lf 108859033698354) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14563877001) (lf 7526974227183351070744) (lf 14563877001) (lf 14563877001)) (node (lf 1564849) (lf 882794047180668942) (lf 1564849) (lf 1564849)) (node (lf 778333) (lf 7748371179367729233934) (lf 778333) (lf 778333)) (node (lf 3440913) (lf 115456103563338) (lf 3440913) (lf 3440913))) (node (node (lf 1319057) (lf 9372080982320913285148) (lf 1319057) (lf 1319057)) (node (lf 14027399305) (lf 141300398063666) (lf 14027399305) (lf 14027399305)) (node (lf 68727060930605) (lf 8707601875600417259542) (lf 68727060930605) (lf 68727060930605)) (lf 3293509)) (node (node (lf 3288670225) (lf 9298086849239174463532) (lf 3288670225) (lf 3288670225)) (node (lf 48933972369477) (lf 141304022384714) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104933028053) (lf 9224263834251578359834) (lf 139104933028053) (lf 139104933028053)) (lf 3219847))))) (node (node (node (node (node (lf 141837671120900) (lf 3375485) (lf 141837671120900) (lf 141837671120900)) (node (lf 11879702673) (lf 9298239971626505338924) (lf 11879702673) (lf 11879702673)) (node (lf 12544200349672429731908) (lf 141301337931858) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 9298276040563618513108) (lf 1125984577425850394) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 81605370723245044590043146) (lf 963886881576763476) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 138001394393243) (lf 9371900864724097204300) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626341195851) (lf 1098953083654127624) (lf 67626341195851) (lf 67626341195851)) (node (lf 114852675792889672121417788) (lf 129749620441138) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 50029859676187) (lf 8043492068447412797464) (lf 50029859676187) (lf 50029859676187)) (node (lf 1548449) (lf 1157554856136638478) (lf 1548449) (lf 1548449)) (node (lf 729169) (lf 9224110705267177717774) (lf 729169) (lf 729169)) (node (lf 3277079) (lf 1108015258624950346) (lf 3277079) (lf 3277079))) (node (node (lf 1315075283132653572) (lf 8043555122140730982430) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1486237360156401674) (lf 17247584306) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1639371844329504812) (lf 891795194289471510) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3457353))) (node (node (node (lf 22541666230281) (lf 878300893047848976) (lf 22541666230281) (lf 22541666230281)) (node (lf 64325524299813) (lf 8855419035764380090414) (lf 64325524299813) (lf 64325524299813)) (node (lf 48934106587159) (lf 1157560360539963508) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905775538359) (lf 882795691481907236) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 9731956873) (lf 6346382602065745772560) (lf 9731956873) (lf 9731956873)) (node (lf 8389107757) (lf 9372062995410194464846) (lf 8389107757) (lf 8389107757)) (node (lf 1126021967399051474) (lf 9076689871766028861448) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 115457138711704186634616894) (lf 7748524331441874059332) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 981871590655615114) (lf 7600770212876601507868) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 46734412128261) (lf 738678859909857306) (lf 46734412128261) (lf 46734412128261)) (node (lf 2105561) (lf 891790796511559694) (lf 2105561) (lf 2105561)) (node (lf 3440927) (lf 1126034055449444462) (lf 3440927) (lf 3440927))) (node (node (lf 1333096279248805896) (lf 7822257243650597011486) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 1062970472298815684) (lf 1062957271447273505) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 9298240007368016167084) (lf 9224263832052555104278) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3293523))) (node (node (node (lf 122891) (lf 878297595318222876) (lf 122891) (lf 122891)) (node (lf 16577454263) (lf 9372080995515052818484) (lf 16577454263) (lf 16577454263)) (node (lf 135804653068487) (lf 5682272789415183171592) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712130745) (lf 8707755005684329529380) (lf 16712130745) (lf 16712130745))) (node (node (lf 30238650343447) (lf 7526983229984559317008) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228309039) (lf 141296773898254) (lf 4228309039) (lf 4228309039)) (node (lf 14832853205) (lf 9076897037348888281096) (lf 14832853205) (lf 14832853205)) (node (lf 2105593) (lf 1062957271581818948) (lf 2105593) (lf 2105593))) (node (node (lf 34636696870935) (lf 8043564128240474112028) (lf 34636696870935) (lf 34636696870935)) (node (lf 5839069255) (lf 1157554856941944858) (lf 5839069255) (lf 5839069255)) (node (lf 16443613413) (lf 9076743918260092289038) (lf 16443613413) (lf 16443613413)) (lf 3391789)) (node (node (lf 163831125213194) (lf 8855419026968287068190) (lf 163831125213194) (lf 163831125213194)) (node (lf 7583965263) (lf 945864784204152902) (lf 7583965263) (lf 7583965263)) (node (lf 62129856946257) (lf 8707601877799440515098) (lf 62129856946257) (lf 62129856946257)) (lf 3539297))) (node (node (node (lf 13758734481) (lf 954870333990141982) (lf 13758734481) (lf 13758734481)) (node (lf 12416622761) (lf 9298086856935755857978) (lf 12416622761) (lf 12416622761)) (node (lf 8120901657) (lf 9224065665972369047560) (lf 8120901657) (lf 8120901657)) (node (lf 139105067163835) (lf 1125990074984284196) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 117659959230615) (lf 8043699229632225706000) (lf 117659959230615) (lf 117659959230615)) (node (lf 516153) (lf 88519813447688) (lf 516153) (lf 516153)) (node (lf 8523603999) (lf 7305604285601620901902) (lf 8523603999) (lf 8523603999)) (node (lf 3482023) (lf 9076743949046417866822) (lf 3482023) (lf 3482023))) (node (node (lf 8191210140627843104918) (lf 8043681221830785957916) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 114912455614661) (lf 945846087204503585) (lf 114912455614661) (lf 114912455614661)) (node (lf 16174882985) (lf 7748326147769501958166) (lf 16174882985) (lf 16174882985)) (lf 3350935)) (node (node (lf 11142328850567662002190) (lf 7527082324569524437036) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 1728595) (lf 1157562556476244038) (lf 1728595) (lf 1728595)) (node (lf 68727597867093) (lf 8707745992987516633114) (lf 68727597867093) (lf 68727597867093)) (lf 3178869)))) (node (node (node (node (lf 4630585349) (lf 3473789) (lf 4630585349) (lf 4630585349)) (node (lf 16174686381) (lf 9371765740242601426990) (lf 16174686381) (lf 16174686381)) (node (lf 14564368595) (lf 141303082762348) (lf 14564368595) (lf 14564368595)) (node (lf 9298262528114529304756) (lf 9076743924857162055706) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 113811198713999) (lf 1144046259834699888) (lf 113811198713999) (lf 113811198713999)) (node (lf 1126004373065261210) (lf 9371927886321861476428) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 50033349713947) (lf 882780298721918984) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067245757) (lf 1062964968028782642) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 32437673615371) (lf 9371783742546483036184) (lf 32437673615371) (lf 32437673615371)) (node (lf 2105529) (lf 738672804677034006) (lf 2105529) (lf 2105529)) (node (lf 663585) (lf 945833992576712718) (lf 663585) (lf 663585)) (node (lf 3522841) (lf 137447141654602) (lf 3522841) (lf 3522841))) (node (node (lf 125905692598437) (lf 8043564129339985739806) (lf 125905692598437) (lf 125905692598437)) (node (lf 59928820162635) (lf 10805428274) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104127639757) (lf 82470754467862) (lf 139104127639757) (lf 139104127639757)) (lf 3244363))) (node (node (node (lf 79791760605869319544422404) (lf 1135014318145765392) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16443220149) (lf 9372062977818008420398) (lf 16443220149) (lf 16443220149)) (node (lf 65426781003799) (lf 5534662808028219293704) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204310192311) (lf 1062939679261081636) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7674638256168252850312) (lf 7600761199080276983824) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685107357) (lf 9372081013107238862932) (lf 12685107357) (lf 12685107357)) (node (lf 1126021967331868826) (lf 74774173270024) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 140204578693311) (lf 9076689904751377694788) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 1286173) (lf 8855148809891132719132) (lf 1286173) (lf 1286173)) (node (lf 1459212463857246212) (lf 882794047985975322) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 9445732885817342951584) (lf 9002902898769591320590) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3227941)) (node (node (lf 1450153) (lf 9150422816960100646942) (lf 1450153) (lf 1450153)) (node (lf 61028197556239) (lf 141300398407748) (lf 61028197556239) (lf 61028197556239)) (node (lf 9298240007367613317292) (lf 8707809041183276679190) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3539285))) (node (node (node (lf 614411) (lf 927848736091652124) (lf 614411) (lf 614411)) (node (lf 3825655833) (lf 9371864823832450269238) (lf 3825655833) (lf 3825655833)) (node (lf 8191327264458147414166) (lf 7305586267904576503816) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056315) (lf 9224263839749136498724) (lf 2056315) (lf 2056315))) (node (node (lf 47830836371463) (lf 9297870661063897497616) (lf 47830836371463) (lf 47830836371463)) (node (lf 8523341855) (lf 134151224172660) (lf 8523341855) (lf 8523341855)) (node (lf 14832804045) (lf 675618012786769934) (lf 14832804045) (lf 14832804045)) (node (lf 3195139) (lf 1126007667170328644) (lf 3195139) (lf 3195139))) (node (node (lf 52231030431771) (lf 8043600157037493141532) (lf 52231030431771) (lf 52231030431771)) (node (lf 5839052807) (lf 1157559254988521498) (lf 5839052807) (lf 5839052807)) (node (lf 16443547813) (lf 9076861011850404134926) (lf 16443547813) (lf 16443547813)) (lf 3162419)) (node (node (lf 7315234853) (lf 9298239963929923944478) (lf 7315234853) (lf 7315234853)) (node (lf 7583965257) (lf 108859033698337) (lf 7583965257) (lf 7583965257)) (node (lf 13577380161132188794928) (lf 9224110711864247484442) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3244397))) (node (node (node (lf 112161729937546) (lf 927848737299611694) (lf 112161729937546) (lf 112161729937546)) (node (lf 16711622825) (lf 9150566947541339553850) (lf 16711622825) (lf 16711622825)) (node (lf 16711885015) (lf 738665110645800968) (lf 16711885015) (lf 16711885015)) (node (lf 9372081034555501002938) (lf 1062957271447273522) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 48929945346057) (lf 9372062961325334003728) (lf 48929945346057) (lf 48929945346057)) (node (lf 466993) (lf 1098966828892192776) (lf 466993) (lf 466993)) (node (lf 14967070879) (lf 9002704740385986658318) (lf 14967070879) (lf 14967070879)) (node (lf 3178761) (lf 9076861042636729712710) (lf 3178761) (lf 3178761))) (node (node (lf 270367) (lf 8043735265026314502172) (lf 270367) (lf 270367)) (node (lf 14027399367) (lf 141298250924068) (lf 14027399367) (lf 14027399367)) (node (lf 131956697792680) (lf 9076491721079005593622) (lf 131956697792680) (lf 131956697792680)) (lf 3473729)) (node (node (lf 3288719405) (lf 7600977387255553949740) (lf 3288719405) (lf 3288719405)) (node (lf 185823505596499) (lf 141303082745930) (lf 185823505596499) (lf 185823505596499)) (node (lf 1675407239156768852) (lf 9224254827052323602458) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3252619)))) (node (node (node (node (lf 1543577607) (lf 3383707) (lf 1543577607) (lf 1543577607)) (node (lf 168228903354419) (lf 9297996778346138517550) (lf 168228903354419) (lf 168228903354419)) (node (lf 14295916741) (lf 1157562559026380908) (lf 14295916741) (lf 14295916741)) (node (lf 69827109511255) (lf 9076861018447473901594) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 927828394321764490) (lf 6346364587667236257808) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4094124085) (lf 9298276018015710412876) (lf 4094124085) (lf 4094124085)) (node (lf 104576584825608357357895706) (lf 9002893888271801679880) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872513900345000124) (lf 129749754937394) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10404224882845128286218) (lf 6198817663272125448220) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 9445588753034933305504) (lf 1157532866440626198) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827025) (lf 1107963581577969678) (lf 1827025) (lf 1827025)) (node (lf 3326235) (lf 1062964968163213394) (lf 3326235) (lf 3326235))) (node (node (lf 125356406538405) (lf 7600869293167915466782) (lf 125356406538405) (lf 125356406538405)) (node (lf 12249124504285802504266) (lf 135250735710258) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 139104396091597) (lf 882787997719232534) (lf 139104396091597) (lf 139104396091597)) (lf 3391821))) (node (node (node (lf 110512261243017) (lf 878296495538143256) (lf 110512261243017) (lf 110512261243017)) (node (lf 31339772796951) (lf 9371783757939645825076) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804250415303) (lf 7305550239107557474312) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144050661371592886) (lf 1125990074983792676) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 14295670941) (lf 8855139796094808195088) (lf 14295670941) (lf 14295670941)) (node (lf 16980091061) (lf 9372081014206750490710) (lf 16980091061) (lf 16980091061)) (node (lf 8389369947) (lf 8707809033486695284744) (lf 8389369947) (lf 8389369947)) (node (lf 1153061708849987774) (lf 107759522103364) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1286299) (lf 6862945485923151052828) (lf 1286299) (lf 1286299)) (node (lf 8412670172896167502018) (lf 891797397272313882) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990891) (lf 1062927584633372686) (lf 1990891) (lf 1990891)) (lf 3424553)) (node (node (lf 11879653541) (lf 8043699237328807100446) (lf 11879653541) (lf 11879653541)) (node (lf 122609439662223) (lf 1126007669787672644) (lf 122609439662223) (lf 122609439662223)) (node (lf 69826572574767) (lf 1098960780236013590) (lf 69826572574767) (lf 69826572574767)) (lf 3539291))) (node (node (node (lf 10537279627) (lf 1080971123422527516) (lf 10537279627) (lf 10537279627)) (node (lf 8120639541) (lf 9371927874227233570870) (lf 8120639541) (lf 8120639541)) (node (lf 5973401673) (lf 9224047651573859532808) (lf 5973401673) (lf 5973401673)) (node (lf 69827243499579) (lf 1107975676206071844) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 10256777031044749778950) (lf 9297933711458680799248) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 17114325179) (lf 725164211529007112) (lf 17114325179) (lf 17114325179)) (node (lf 6376087639) (lf 7748308128972945932302) (lf 6376087639) (lf 6376087639)) (node (lf 3285391) (lf 1062958370958950470) (lf 3285391) (lf 3285391))) (node (node (lf 86441664369572614550798358) (lf 7600896313666168111132) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 113263121064130) (lf 141298250432548) (lf 113263121064130) (lf 113263121064130)) (node (lf 974919) (lf 1125977980356378638) (lf 974919) (lf 974919)) (lf 3309875)) (node (node (lf 15906218149) (lf 8043618178033072422952) (lf 15906218149) (lf 15906218149)) (node (lf 14027448521) (lf 1098987168514752545) (lf 14027448521) (lf 14027448521)) (node (lf 1153054011597390000) (lf 945840589646479386) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3342703))) (node (node (node (lf 17043571204103) (lf 927848738104918074) (lf 17043571204103) (lf 17043571204103)) (node (lf 67624059232283) (lf 9372062984415078187066) (lf 67624059232283) (lf 67624059232283)) (node (lf 16711885001) (lf 9076536749378697986056) (lf 16711885001) (lf 16711885001)) (node (lf 2072701) (lf 108856617779250) (lf 2072701) (lf 2072701))) (node (node (lf 10330573028833030774792) (lf 6420169582758764707864) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 96718788214909369626001440) (lf 738668406630522894) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587343) (lf 7231862345302922264590) (lf 17114587343) (lf 17114587343)) (node (lf 3293455) (lf 9076897071433748742214) (lf 3293455) (lf 3293455))) (node (node (lf 1319071) (lf 9298140883638609985564) (lf 1319071) (lf 1319071)) (node (lf 14027399365) (lf 1125990077601628196) (lf 14027399365) (lf 14027399365)) (node (lf 16846266603) (lf 7305649325995941199894) (lf 16846266603) (lf 16846266603)) (lf 3178821)) (node (node (lf 3288703017) (lf 9298077842039919706156) (lf 3288703017) (lf 3288703017)) (node (lf 1089990970819895490) (lf 141303619682378) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 139104664576213) (lf 891797395997245466) (lf 139104664576213) (lf 139104664576213)) (lf 3506553)))) (node (node (node (node (lf 4764917767) (lf 878287698908119056) (lf 4764917767) (lf 4764917767)) (node (lf 31339638579237) (lf 8043708253324154880046) (lf 31339638579237) (lf 31339638579237)) (node (lf 16443416773) (lf 135250735710318) (lf 16443416773) (lf 16443416773)) (node (lf 8523800663) (lf 1125984577426145306) (lf 8523800663) (lf 8523800663))) (node (node (lf 1187857) (lf 7600743184681767469072) (lf 1187857) (lf 1187857)) (node (lf 4094074925) (lf 9298140911126400680014) (lf 4094074925) (lf 4094074925)) (node (lf 138003676356819) (lf 7748524298456525225992) (lf 138003676356819) (lf 138003676356819)) (node (lf 69827243729007) (lf 137447141654578) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 102815008792731) (lf 6715326497336932417564) (lf 102815008792731) (lf 102815008792731)) (node (lf 1613893) (lf 1157554856673509398) (lf 1613893) (lf 1613893)) (node (lf 1810641) (lf 7748515294555805351950) (lf 1810641) (lf 1810641)) (node (lf 3473693) (lf 1126015363751723090) (lf 3473693) (lf 3473693))) (node (node (lf 1425576) (lf 9371765731446508404766) (lf 1425576) (lf 1425576)) (node (lf 130306960629957) (lf 107762944655428) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127590573) (lf 7748524306153106620438) (lf 139104127590573) (lf 139104127590573)) (lf 3162451))) (node (node (node (lf 109962438312073) (lf 963877532842246168) (lf 109962438312073) (lf 109962438312073)) (node (lf 11437512784544570728470) (lf 9150566944242804670516) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 135804653068499) (lf 639585921259388936) (lf 135804653068499) (lf 135804653068499)) (node (lf 13872528070710259286072) (lf 882795694300626980) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 14228553880) (lf 6346391609265000529936) (lf 14228553880) (lf 14228553880)) (node (lf 4228341815) (lf 9298276037806919712880) (lf 4228341815) (lf 4228341815)) (node (lf 6241820701) (lf 9224317867551502254088) (lf 6241820701) (lf 6241820701)) (node (lf 1056889) (lf 8707809066472044118084) (lf 1056889) (lf 1056889))) (node (node (lf 1548445) (lf 8043555121041219354652) (lf 1548445) (lf 1548445)) (node (lf 1026937276964839618) (lf 1157540563290570778) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1941733) (lf 1125977980356083726) (lf 1941733) (lf 1941733)) (lf 3244331)) (node (node (lf 3959808045) (lf 9298086841542593069086) (lf 3959808045) (lf 3959808045)) (node (lf 999913480378695822) (lf 108862456283206) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 7449731119) (lf 7231862351899992031258) (lf 7449731119) (lf 7449731119)) (lf 3440993))) (node (node (node (lf 13758603403) (lf 878296495940796446) (lf 13758603403) (lf 13758603403)) (node (lf 12416639157) (lf 8043681238323460374586) (lf 12416639157) (lf 12416639157)) (node (lf 8120901717) (lf 693629114372014088) (lf 8120901717) (lf 8120901717)) (node (lf 1702429936633724986) (lf 9224317882944665042980) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 118209782161559) (lf 8043618164838932889616) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819226783) (lf 891787497707937800) (lf 12819226783) (lf 12819226783)) (node (lf 6376054863) (lf 9224047654872394416142) (lf 6376054863) (lf 6376054863)) (node (lf 3350935) (lf 1126008766681661510) (lf 3350935) (lf 3350935))) (node (node (lf 105014032031887) (lf 8855274910680699322396) (lf 105014032031887) (lf 105014032031887)) (node (lf 40136939708425) (lf 891802890870751265) (lf 40136939708425) (lf 40136939708425)) (node (lf 16711983273) (lf 6051225692985136201750) (lf 16711983273) (lf 16711983273)) (lf 3359031)) (node (node (lf 3288719375) (lf 7600842279266732589100) (lf 3288719375) (lf 3288719375)) (node (lf 16174948557) (lf 1107994367903711265) (lf 16174948557) (lf 16174948557)) (node (lf 16846348531) (lf 1125984577425653786) (lf 16846348531) (lf 16846348531)) (lf 3457393))) (node (node (node (lf 43432789794823) (lf 963882483530252364) (lf 43432789794823) (lf 43432789794823)) (node (lf 8254873651) (lf 9372026963314640552008) (lf 8254873651) (lf 8254873651)) (node (lf 51133398278171) (lf 74771757154312) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727329366077) (lf 1098987168514752562) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 7969822190145161576584) (lf 7600761203478323494936) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1564833) (lf 891790796242821134) (lf 1564833) (lf 1564833)) (node (lf 778329) (lf 8707601871202370748430) (lf 778329) (lf 778329)) (node (lf 3457297) (lf 1098993765584617546) (lf 3457297) (lf 3457297))) (node (node (lf 1351717) (lf 6862945487022662680606) (lf 1351717) (lf 1351717)) (node (lf 14564270217) (lf 108856349179937) (lf 14564270217) (lf 14564270217)) (node (lf 62129722466349) (lf 738672809643114518) (lf 62129722466349) (lf 62129722466349)) (lf 3342661)) (node (node (lf 7583703081) (lf 9371873825534146887724) (lf 7583703081) (lf 7583703081)) (node (lf 51132995625029) (lf 1062964968028782625) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104933028021) (lf 945840589646675994) (lf 139104933028021) (lf 139104933028021)) (lf 3244411))))) (node (node (node (node (node (lf 1597579) (lf 3391869) (lf 1597579) (lf 1597579)) (node (lf 16174686383) (lf 9372026947921477763116) (lf 16174686383) (lf 16174686383)) (node (lf 12544308438262711230546) (lf 1157559258746617938) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 9298276040563618513076) (lf 8707809043382299934746) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 81605370723245044522893318) (lf 1135023667417153620) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 138001528610971) (lf 8855401037858544992332) (lf 138001528610971) (lf 138001528610971)) (node (lf 52232909840411) (lf 1107960283043086344) (lf 52232909840411) (lf 52232909840411)) (node (lf 114852675792886373586534460) (lf 7382581298) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 32437539397643) (lf 9371765728147973521432) (lf 32437539397643) (lf 32437539397643)) (node (lf 2105533) (lf 141296774529038) (lf 2105533) (lf 2105533)) (node (lf 1056857) (lf 882783596854001678) (lf 1056857) (lf 1056857)) (node (lf 3408153) (lf 1126029657402867786) (lf 3408153) (lf 3408153))) (node (node (lf 1315079681179164676) (lf 9371720695450234617886) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1486237360290619402) (lf 141301337702450) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1639378441399271468) (lf 82468338548758) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3490121))) (node (node (node (lf 40133852274697) (lf 954870333050617872) (lf 40133852274697) (lf 40133852274697)) (node (lf 11363716799950966136882) (lf 9371927869829187059758) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 52232641470487) (lf 1157562559563251828) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204444672215) (lf 891802890870865956) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 114908697059465) (lf 6715317483540607893520) (lf 114908697059465) (lf 114908697059465)) (node (lf 8389107741) (lf 9372081009808703979598) (lf 8389107741) (lf 8389107741)) (node (lf 999920078253867162) (lf 9224263824355973709832) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 115457138711704186097745982) (lf 8707755023276515573828) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 981886983952629915) (lf 7822131141761518780444) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1459212463857270853) (lf 738675009941438490) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1777825) (lf 7748524301755060109326) (lf 1777825) (lf 1777825)) (lf 3490079)) (node (node (lf 11342749833) (lf 7896044219945569435678) (lf 11342749833) (lf 11342749833)) (node (lf 1695823) (lf 1062957272856887364) (lf 1695823) (lf 1695823)) (node (lf 8855504637150434525356) (lf 82470754664470) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3342675))) (node (node (node (lf 5033287691) (lf 878301993364799516) (lf 5033287691) (lf 5033287691)) (node (lf 16577388695) (lf 8043618185729653817398) (lf 16577388695) (lf 16577388695)) (node (lf 135804653068439) (lf 6051207670890045292552) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712114393) (lf 891802893555384356) (lf 16712114393) (lf 16712114393))) (node (node (lf 47830836387863) (lf 7822131135164449013776) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228309023) (lf 88521021857818) (lf 4228309023) (lf 4228309023)) (node (lf 14832853197) (lf 9224470989938833129480) (lf 14832853197) (lf 14832853197)) (node (lf 2105585) (lf 9076861041537218084932) (lf 2105585) (lf 2105585))) (node (node (lf 52228882915351) (lf 6862999529118679597084) (lf 52228882915351) (lf 52228882915351)) (node (lf 4899528711) (lf 88521021702170) (lf 4899528711) (lf 4899528711)) (node (lf 15906676933) (lf 9224317870850037137422) (lf 15906676933) (lf 15906676933)) (lf 3457325)) (node (node (lf 163831125229578) (lf 9150566932148176764958) (lf 163831125229578) (lf 163831125229578)) (node (lf 5436448841) (lf 945864782056669254) (lf 5436448841) (lf 5436448841)) (node (lf 62129856946225) (lf 738675008666370074) (lf 62129856946225) (lf 62129856946225)) (lf 3359079))) (node (node (node (lf 13758734493) (lf 963877533244899358) (lf 13758734493) (lf 13758734493)) (node (lf 12416622745) (lf 9371873833230728282170) (lf 12416622745) (lf 12416622745)) (node (lf 103972048106303450790821912) (lf 738665109035188232) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 140204578791643) (lf 891820483057057842) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 963870386419859607) (lf 9371864802941729341456) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 516145) (lf 1157554855733985288) (lf 516145) (lf 516145)) (node (lf 14967070935) (lf 693632412906897422) (lf 14967070935) (lf 14967070935)) (node (lf 3514795) (lf 9224317901636362715206) (lf 3514795) (lf 3514795))) (node (node (lf 8191210140627843104910) (lf 8043699236229295472668) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 119310502125765) (lf 1157540563961659428) (lf 119310502125765) (lf 119310502125765)) (node (lf 16711753897) (lf 8707556839604143472662) (lf 16711753897) (lf 16711753897)) (lf 3375425)) (node (node (lf 11879702671) (lf 9371765739143089799212) (lf 11879702671) (lf 11879702671)) (node (lf 50033618231379) (lf 115459526115402) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867061) (lf 882790196742488090) (lf 68727597867061) (lf 68727597867061)) (lf 3277173)))) (node (node (node (node (lf 4630814725) (lf 3506557) (lf 4630814725) (lf 4630814725)) (node (lf 11879653521) (lf 7600896323561772761134) (lf 11879653521) (lf 11879653521)) (node (lf 121510330785989) (lf 1157559260491448428) (lf 121510330785989) (lf 121510330785989)) (node (lf 9298276040562678857908) (lf 9224317877447106904090) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 113811198697611) (lf 1144052856904466556) (lf 113811198697611) (lf 113811198697611)) (node (lf 1126004373065261210) (lf 9150666036628746534988) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626072694811) (lf 7748515291257270468616) (lf 67626072694811) (lf 67626072694811)) (node (lf 139105067180221) (lf 115456103563314) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 50029859659787) (lf 9371864807339775852568) (lf 50029859659787) (lf 50029859659787)) (node (lf 1450145) (lf 1157515274254319638) (lf 1450145) (lf 1450145)) (node (lf 106390194915959185433296928) (lf 1062927584633176078) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3244315) (lf 1108019656671526986) (lf 3244315) (lf 3244315))) (node (node (lf 125906229502117) (lf 9297942726354516951070) (lf 125906229502117) (lf 125906229502117)) (node (lf 51132458688581) (lf 8657944626) (lf 51132458688581) (lf 51132458688581)) (node (lf 139104127639725) (lf 1125982378402398230) (lf 139104127639725) (lf 139104127639725)) (lf 3260747))) (node (node (node (lf 92919001391241) (lf 878287699444989976) (lf 92919001391241) (lf 92919001391241)) (node (lf 16443154597) (lf 9372080992216517935150) (lf 16443154597) (lf 16443154597)) (node (lf 65426780905495) (lf 6051171642093026263048) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144050661371822294) (lf 90167335862308) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 12147990681) (lf 7822122127965194256400) (lf 12147990681) (lf 12147990681)) (node (lf 16980091067) (lf 9298239994716249522262) (lf 16980091067) (lf 16980091067)) (node (lf 1810525) (lf 1098953083654324232) (lf 1810525) (lf 1810525)) (node (lf 1153061709118619870) (lf 9224263857341322543172) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 10478164998020239958042) (lf 9150296715071022415900) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 117111747322053) (lf 1157532866709061658) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925349) (lf 9076689875064563744782) (lf 1925349) (lf 1925349)) (lf 3260709)) (node (node (lf 12416524425) (lf 9297996769550045495326) (lf 12416524425) (lf 12416524425)) (node (lf 61028197523471) (lf 1157559257807093828) (lf 61028197523471) (lf 61028197523471)) (node (lf 8523751535) (lf 945838392502534166) (lf 8523751535) (lf 8523751535)) (lf 3178841))) (node (node (node (lf 1171595) (lf 954870333855924252) (lf 1171595) (lf 1171595)) (node (lf 8120639543) (lf 9371873831031705026614) (lf 8120639543) (lf 8120639543)) (node (lf 9076798002144061571222) (lf 8707538817509052563464) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69827377979483) (lf 945846087204814884) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 47832447049751) (lf 9371657637358869921808) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819325111) (lf 137449759055994) (lf 12819325111) (lf 12819325111)) (node (lf 16980353237) (lf 7231799294908138962958) (lf 16980353237) (lf 16980353237)) (node (lf 3227907) (lf 9224471022924181962820) (lf 3227907) (lf 3227907))) (node (node (lf 34636696838159) (lf 9371765730346996776988) (lf 34636696838159) (lf 34636696838159)) (node (lf 12027664488512367419398) (lf 1107974029354909722) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 15369543845) (lf 9224434964440348983310) (lf 15369543845) (lf 15369543845)) (lf 3195187)) (node (node (lf 7315365933) (lf 9372026940224896368670) (lf 7315365933) (lf 7315365933)) (node (lf 5436416017) (lf 108862456578118) (lf 5436416017) (lf 5436416017)) (node (lf 16175177937) (lf 882790193923768346) (lf 16175177937) (lf 16175177937)) (lf 3342701))) (node (node (node (lf 112161730035850) (lf 927848737702264884) (lf 112161730035850) (lf 112161730035850)) (node (lf 1531963) (lf 9298140900131284402234) (lf 1531963) (lf 1531963)) (node (lf 14564384921) (lf 7748371176069194350600) (lf 14564384921) (lf 14564384921)) (node (lf 9372081034554964132026) (lf 107759522054194) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10330428900450345598984) (lf 9372080975723843518480) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 466977) (lf 1107974028146950152) (lf 466977) (lf 466977)) (node (lf 14967038159) (lf 9076491716680959082510) (lf 14967038159) (lf 14967038159)) (node (lf 3211529) (lf 9224434995226674561094) (lf 3211529) (lf 3211529))) (node (node (lf 270365) (lf 8043744272225569259548) (lf 270365) (lf 270365)) (node (lf 114912455614601) (lf 1098968479837356068) (lf 114912455614601) (lf 114912455614601)) (node (lf 136354744303784) (lf 9224065673668950442006) (lf 136354744303784) (lf 136354744303784)) (lf 3506497)) (node (node (lf 3288719401) (lf 8043699245025388494892) (lf 3288719401) (lf 3288719401)) (node (lf 120410953392339) (lf 7382581281) (lf 120410953392339) (lf 120410953392339)) (node (lf 1675407239156768820) (lf 891797393581326362) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3408249)))) (node (node (node (node (lf 4764803079) (lf 3506559) (lf 4764803079) (lf 4764803079)) (node (lf 168229171789875) (lf 9371783754641110941742) (lf 168229171789875) (lf 168229171789875)) (node (lf 16443416787) (lf 134148204118049) (lf 16443416787) (lf 16443416787)) (node (lf 8121147479) (lf 9224434971037418749978) (lf 8121147479) (lf 8121147479))) (node (node (lf 927837190414786698) (lf 6420151563962208682000) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 4094124077) (lf 9372062994310682837068) (lf 4094124077) (lf 4094124077)) (node (lf 138003542139091) (lf 9076680864566774104072) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445872513899808129212) (lf 1099008059235991602) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10404369013426501156891) (lf 6346391615862070296604) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1614019) (lf 88520752971798) (lf 1614019) (lf 1614019)) (node (lf 2105567) (lf 1125977980355887118) (lf 2105567) (lf 2105567)) (node (lf 3375389) (lf 9076861049233799479378) (lf 3375389) (lf 3375389))) (node (node (lf 125356406571173) (lf 8043591150937750011934) (lf 125356406571173) (lf 125356406571173)) (node (lf 12249124504285802504260) (lf 141303753916466) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 139104396091565) (lf 9076680872263355498518) (lf 139104396091565) (lf 139104396091565)) (lf 3457357))) (node (node (node (lf 92369178460297) (lf 878300893584719896) (lf 92369178460297) (lf 92369178460297)) (node (lf 34638307680279) (lf 9371864822732938641460) (lf 34638307680279) (lf 34638307680279)) (node (lf 119311441649815) (lf 639585918843469832) (lf 119311441649815) (lf 119311441649815)) (node (lf 1144050111280234678) (lf 7305793448880598712356) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 12080873624) (lf 9297861653864642740240) (lf 12080873624) (lf 12080873624)) (node (lf 12684992669) (lf 9298239996915272777818) (lf 12684992669) (lf 12684992669)) (node (lf 6241869853) (lf 945830695921139720) (lf 6241869853) (lf 6241869853)) (node (lf 2105473) (lf 1098986069003157572) (lf 2105473) (lf 2105473))) (node (node (lf 12684861595) (lf 8043537106642709839900) (lf 12684861595) (lf 12684861595)) (node (lf 954875284611965122) (lf 84667361665050) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1925315) (lf 78072708153358) (lf 1925315) (lf 1925315)) (lf 3506473)) (node (node (lf 12416524453) (lf 9371864810638310735902) (lf 12416524453) (lf 12416524453)) (node (lf 122059751022790) (lf 1126007667640188996) (lf 122059751022790) (lf 122059751022790)) (node (lf 62129856700463) (lf 1107967979624972310) (lf 62129856700463) (lf 62129856700463)) (lf 3318163))) (node (node (node (lf 11611021451) (lf 1135014318951071772) (lf 11611021451) (lf 11611021451)) (node (lf 3825541145) (lf 9372026953419035902006) (lf 3825541145) (lf 3825541145)) (node (lf 8120901719) (lf 6051225685288554807304) (lf 8120901719) (lf 8120901719)) (node (lf 1702429936701104186) (lf 1125990074983989284) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 10256777044238889312262) (lf 9371765723749927010320) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12819292335) (lf 1157515273314795528) (lf 12819292335) (lf 12819292335)) (node (lf 6376087631) (lf 8707538820807587446798) (lf 6376087631) (lf 6376087631)) (node (lf 3293443) (lf 108859033731142) (lf 3293443) (lf 3293443))) (node (node (lf 86441664369572614550798350) (lf 7822257242551085383708) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 117661167575234) (lf 882795691481792545) (lf 117661167575234) (lf 117661167575234)) (node (lf 196820501119046) (lf 9076897040647423164430) (lf 196820501119046) (lf 196820501119046)) (lf 3326259)) (node (node (lf 15906349229) (lf 9371783751342576058408) (lf 15906349229) (lf 15906349229)) (node (lf 16174948559) (lf 1098987171535028294) (lf 16174948559) (lf 16174948559)) (node (lf 16577896691) (lf 1062934181702942746) (lf 16577896691) (lf 16577896691)) (lf 3375473))) (node (node (node (lf 25840603766799) (lf 981891933633462330) (lf 25840603766799) (lf 25840603766799)) (node (lf 4228341811) (lf 9372080998813587701818) (lf 4228341811) (lf 4228341811)) (node (lf 14564270233) (lf 9224110701968642834440) (lf 14564270233) (lf 14564270233)) (node (lf 68727732084845) (lf 945864778902454322) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10268893321) (lf 6862891440528599253016) (lf 10268893321) (lf 10268893321)) (node (lf 1564861) (lf 738678859104550926) (lf 1564861) (lf 1564861)) (node (lf 14966972575) (lf 7305649321597894688782) (lf 14966972575) (lf 14966972575)) (node (lf 3375377) (lf 9224471024023693590598) (lf 3375377) (lf 3375377))) (node (node (lf 1319069) (lf 9371927859933582409756) (lf 1319069) (lf 1319069)) (node (lf 14564270277) (lf 1157562554194542628) (lf 14564270277) (lf 14564270277)) (node (lf 1941613) (lf 738672807227195414) (lf 1941613) (lf 1941613)) (lf 3227973)) (node (node (lf 3288702993) (lf 9371864818334892130348) (lf 3288702993) (lf 3288702993)) (node (lf 1089990970954113218) (lf 141303753916490) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139104664576181) (lf 9002902905366661087258) (lf 139104664576181) (lf 139104664576181)) (lf 3539321)))) (node (node (node (node (lf 1122313) (lf 878288798419763216) (lf 1122313) (lf 1122313)) (node (lf 33538661834789) (lf 8855364992568851546158) (lf 33538661834789) (lf 33538661834789)) (node (lf 9003002018649834406084) (lf 141303753916526) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523800631) (lf 9076897047244492931098) (lf 8523800631) (lf 8523800631))) (node (node (lf 10035389090458612408334) (lf 8043465042451602014224) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 4094074909) (lf 9371927887421373104206) (lf 4094074909) (lf 4094074909)) (node (lf 122610245066907) (lf 8707754990291166740488) (lf 122610245066907) (lf 122610245066907)) (node (lf 69827243663455) (lf 1108019656671526962) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 102815008776331) (lf 6862900449926877265948) (lf 102815008776331) (lf 102815008776331)) (node (lf 46734412161093) (lf 1098966829831716886) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105565) (lf 882783599672721422) (lf 2105565) (lf 2105565)) (node (lf 3490077) (lf 1099008059236008044) (lf 3490077) (lf 3490077))) (node (node (lf 1491112) (lf 7379535385880762466334) (lf 1491112) (lf 1491112)) (node (lf 14832738501) (lf 141300398112836) (lf 14832738501) (lf 14832738501)) (node (lf 130307497500845) (lf 8707754997987748134934) (lf 130307497500845) (lf 130307497500845)) (lf 3195219))) (node (node (node (lf 900812294652559497) (lf 981891931351760920) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12416639127) (lf 9298140896832749518900) (lf 12416639127) (lf 12416639127)) (node (lf 135804116164807) (lf 9002650693891923230728) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872528070710125068344) (lf 9224254832549881741348) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 14228553884) (lf 6420178585559972954128) (lf 14228553884) (lf 14228553884)) (node (lf 4228341807) (lf 9372063014101892137072) (lf 4228341807) (lf 4228341807)) (node (lf 8389369933) (lf 9076861008551869251592) (lf 8389369933) (lf 8389369933)) (node (lf 1056881) (lf 945863681269973060) (lf 1056881) (lf 1056881))) (node (node (lf 1810589) (lf 9297933718055750565916) (lf 1810589) (lf 1810589)) (node (lf 1630279) (lf 1062934181702803482) (lf 1630279) (lf 1630279)) (node (lf 2007269) (lf 8707809036785230168078) (lf 2007269) (lf 2007269)) (lf 3260715)) (node (node (lf 3959791627) (lf 9371873817837565493278) (lf 3959791627) (lf 3959791627)) (node (lf 122059683840142) (lf 108860308799558) (lf 122059683840142) (lf 122059683840142)) (node (lf 69826438094895) (lf 7305649328194964455450) (lf 69826438094895) (lf 69826438094895)) (lf 3473761))) (node (node (node (lf 13758734475) (lf 878300893987373086) (lf 13758734475) (lf 13758734475)) (node (lf 12416639145) (lf 8043699252721969889338) (lf 12416639145) (lf 12416639145)) (node (lf 5973385241) (lf 7748326140072920563720) (lf 5973385241) (lf 5973385241)) (node (lf 140204713140467) (lf 1062939679395774500) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 118209782210711) (lf 9297996761853464100880) (lf 118209782210711) (lf 118209782210711)) (node (lf 17114325167) (lf 891801246032773128) (lf 17114325167) (lf 17114325167)) (node (lf 8523604055) (lf 6051225688587089690638) (lf 8523604055) (lf 8523604055)) (node (lf 3416479) (lf 8707809067571555745862) (lf 3416479) (lf 3416479))) (node (node (lf 122606218076303) (lf 9150422815860589019164) (lf 122606218076303) (lf 122606218076303)) (node (lf 48933166948361) (lf 1157533966891794468) (lf 48933166948361) (lf 48933166948361)) (node (lf 15369576617) (lf 693636809342795798) (lf 15369576617) (lf 15369576617)) (lf 3424567)) (node (node (lf 4228243471) (lf 8855220876281263800364) (lf 4228243471) (lf 4228243471)) (node (lf 14027432081) (lf 1107994370789785670) (lf 14027432081) (lf 14027432081)) (node (lf 16577880275) (lf 7305793443383040573466) (lf 16577880275) (lf 16577880275)) (lf 3482023))) (node (node (node (lf 43433863667727) (lf 1144026468625399884) (lf 43433863667727) (lf 43433863667727)) (node (lf 67623924949019) (lf 8855365009061525962828) (lf 67623924949019) (lf 67623924949019)) (node (lf 67626206978075) (lf 945830694041829384) (lf 67626206978075) (lf 67626206978075)) (node (lf 114852675792889672658419804) (lf 1107994367903711282) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1269787) (lf 7895909108658213191704) (lf 1269787) (lf 1269787)) (node (lf 2105535) (lf 891790800202547214) (lf 2105535) (lf 2105535)) (node (lf 778321) (lf 738668411596603406) (lf 778321) (lf 778321)) (node (lf 3490065) (lf 1126015363751493706) (lf 3490065) (lf 3490065))) (node (node (lf 29140078370853) (lf 8043537107742221467678) (lf 29140078370853) (lf 29140078370853)) (node (lf 7969930299079227113608) (lf 108862456250418) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 68726792233005) (lf 9076536757075279380502) (lf 68726792233005) (lf 68726792233005)) (lf 3211591)) (node (node (lf 7583703057) (lf 9371900847131911159852) (lf 7583703057) (lf 7583703057)) (node (lf 64327135158341) (lf 1062964969438281810) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641074869) (lf 84669777920026) (lf 136905641074869) (lf 136905641074869)) (lf 3277179))))) (node (node (node (node (node (lf 1589386) (lf 3416479) (lf 1589386) (lf 1589386)) (node (lf 11879686313) (lf 9372062976718496792620) (lf 11879686313) (lf 11879686313)) (node (lf 12544308438262711230532) (lf 1108000967859552338) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 9298276040563618382004) (lf 945840591525789722) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 87420906365067) (lf 1135024766928781398) (lf 87420906365067) (lf 87420906365067)) (node (lf 104466222637210) (lf 8855419052257054507084) (lf 104466222637210) (lf 104466222637210)) (node (lf 67626341195803) (lf 1125974681821003784) (lf 67626341195803) (lf 67626341195803)) (node (lf 139105067245805) (lf 135247849668658) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 50029725442059) (lf 8043618169236979400728) (lf 50029725442059) (lf 50029725442059)) (node (lf 1515697) (lf 1157562552718147598) (lf 1515697) (lf 1515697)) (node (lf 729121) (lf 891790796242960398) (lf 729121) (lf 729121)) (node (lf 3424537) (lf 134148204118090) (lf 3424537) (lf 3424537))) (node (node (lf 1315079681447600132) (lf 6862972508620426952734) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1679437) (lf 141303082745906) (lf 1679437) (lf 1679437)) (node (lf 132507057873101) (lf 945838390623223830) (lf 132507057873101) (lf 132507057873101)) (lf 3162443))) (node (node (node (lf 40134926082057) (lf 963877532305375248) (lf 40134926082057) (lf 40134926082057)) (node (lf 11363716799950966136868) (lf 9298239972726016966702) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 65426781003847) (lf 1126035157578367094) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204444672183) (lf 90164919943204) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 11879456905) (lf 6862891436130552741904) (lf 11879456905) (lf 11879456905)) (node (lf 12685107381) (lf 9298140914424935563348) (lf 12685107381) (lf 12685107381)) (node (lf 1126021967399051418) (lf 945830694042025992) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 115457138711701987074490430) (lf 891820485741428804) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 981886983818403978) (lf 7895918118056491204636) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1459208065542299652) (lf 88521021210650) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 2105553) (lf 8707754993589701623822) (lf 2105553) (lf 2105553)) (lf 3522847)) (node (node (lf 1384613) (lf 8043618172535514284062) (lf 1384613) (lf 1384613)) (node (lf 61028197556295) (lf 1157554859760517188) (lf 61028197556295) (lf 61028197556295)) (node (lf 9298240007368015970476) (lf 1098960780235718678) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3391829))) (node (node (node (lf 221195) (lf 878304192388087836) (lf 221195) (lf 221195)) (node (lf 1107989974287310998) (lf 9371783759039157452854) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 135804116066455) (lf 675614714251886600) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712114361) (lf 9002902910864219226148) (lf 16712114361) (lf 16712114361))) (node (node (lf 47832447000599) (lf 8043492064049366286352) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228243487) (lf 141301337702433) (lf 4228243487) (lf 4228243487)) (node (lf 16980353243) (lf 5682272792713718054926) (lf 16980353243) (lf 16980353243)) (node (lf 3162371) (lf 1098986069003452484) (lf 3162371) (lf 3162371))) (node (node (lf 34636696870927) (lf 8043591149838238384156) (lf 34636696870927) (lf 34636696870927)) (node (lf 5839118407) (lf 141297579835418) (lf 5839118407) (lf 5839118407)) (node (lf 15906676901) (lf 1062927584767868942) (lf 15906676901) (lf 15906676901)) (lf 3506477)) (node (node (lf 1417261) (lf 9298140884738121613342) (lf 1417261) (lf 1417261)) (node (lf 7583965261) (lf 1062958372368515142) (lf 7583965261) (lf 7583965261)) (node (lf 111225898279995991998988336) (lf 9002749782979330211866) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3424615))) (node (node (node (lf 94568470151306) (lf 1080971123556745246) (lf 94568470151306) (lf 94568470151306)) (node (lf 16711622837) (lf 8043735281518988918842) (lf 16711622837) (lf 16711622837)) (node (lf 14564384981) (lf 7231862342004387381256) (lf 14564384981) (lf 14564384981)) (node (lf 9372081034555501134042) (lf 107757106135090) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 117659959279767) (lf 8043708236831480463376) (lf 117659959279767) (lf 117659959279767)) (node (lf 499769) (lf 88519813742600) (lf 499769) (lf 499769)) (node (lf 14967070927) (lf 8707556835206096961550) (lf 14967070927) (lf 14967070927)) (node (lf 3547567) (lf 1062958371093446726) (lf 3547567) (lf 3547567))) (node (node (lf 8191210140627843072142) (lf 9371864809538799108124) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13490512069) (lf 1157554857613033508) (lf 13490512069) (lf 13490512069)) (node (lf 136355549839560) (lf 693636813369327638) (lf 136355549839560) (lf 136355549839560)) (lf 3408193)) (node (node (lf 12819226767) (lf 7527109346167288709164) (lf 12819226767) (lf 12819226767)) (node (lf 185823237144659) (lf 141301337702474) (lf 185823237144659) (lf 185823237144659)) (node (lf 66528305913909) (lf 9002893898167406329882) (lf 66528305913909) (lf 66528305913909)) (lf 3309941)))) (node (node (node (node (lf 1170973288927657989) (lf 3539325) (lf 1170973288927657989) (lf 1170973288927657989)) (node (lf 16174686377) (lf 8043618181331607306286) (lf 16174686377) (lf 16174686377)) (node (lf 14832804051) (lf 1157560360003092588) (lf 14832804051) (lf 14832804051)) (node (lf 2023543) (lf 1062934181837635610) (lf 2023543) (lf 2023543))) (node (node (lf 113811198828687) (lf 5756068777307456864272) (lf 113811198828687) (lf 113811198828687)) (node (lf 137451571470490) (lf 9298239989218691383372) (lf 137451571470490) (lf 137451571470490)) (node (lf 67626072629275) (lf 8707745983091911983112) (lf 67626072629275) (lf 67626072629275)) (node (lf 139104664527069) (lf 1108000964973576242) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 50031738740763) (lf 9372026936926361485336) (lf 50031738740763) (lf 50031738740763)) (node (lf 2105521) (lf 141297310908438) (lf 2105521) (lf 2105521)) (node (lf 1827037) (lf 78072707956750) (lf 1827037) (lf 1827037)) (node (lf 3277083) (lf 1126034055449444426) (lf 3277083) (lf 3277083))) (node (node (lf 98967590600869) (lf 9371729702649489375262) (lf 98967590600869) (lf 98967590600869)) (node (lf 59928551710789) (lf 17247879218) (lf 59928551710789) (lf 59928551710789)) (node (lf 130307900154029) (lf 7305793441184017317910) (lf 130307900154029) (lf 130307900154029)) (lf 3293515))) (node (node (node (lf 110511187435657) (lf 878288798956634136) (lf 110511187435657) (lf 110511187435657)) (node (lf 1098981675520925860) (lf 9371765743541136310324) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 119311441748167) (lf 639585917232857096) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144050661371822262) (lf 1098968476816916516) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 14295474329) (lf 7895909104260166680592) (lf 14295474329) (lf 14295474329)) (node (lf 12685058221) (lf 9372026971011221946454) (lf 12685058221) (lf 12685058221)) (node (lf 6241869909) (lf 1107960283043282952) (lf 6241869909) (lf 6241869909)) (node (lf 9445881521099733975230) (lf 945863679390859332) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10478164998020239958042) (lf 9297870667660967264284) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 125907840344261) (lf 891797393312587802) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990885) (lf 9224263827654508593166) (lf 1990885) (lf 1990885)) (lf 3309861)) (node (node (lf 1515689) (lf 9371783745845017919518) (lf 1515689) (lf 1515689)) (node (lf 61029271330831) (lf 1157560357318737988) (lf 61029271330831) (lf 61029271330831)) (node (lf 7584210991) (lf 1062931982814380054) (lf 7584210991) (lf 7584210991)) (lf 3359067))) (node (node (node (lf 1269899) (lf 963877533110681628) (lf 1269899) (lf 1269899)) (node (lf 3825639465) (lf 9371900852629469298742) (lf 3825639465) (lf 3825639465)) (node (lf 9076798002144061472918) (lf 675614718278418440) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69827377979451) (lf 90167336058916) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 47832446984199) (lf 6862963493724590800912) (lf 47832446984199) (lf 47832446984199)) (node (lf 12819325103) (lf 725162012505718792) (lf 12819325103) (lf 12819325103)) (node (lf 16980353229) (lf 7305586271203111387150) (lf 16980353229) (lf 16980353229)) (node (lf 3252619) (lf 9224480030123436720196) (lf 3252619) (lf 3252619))) (node (node (lf 52231030431767) (lf 7379535384781250838556) (lf 52231030431767) (lf 52231030431767)) (node (lf 118211393167559) (lf 1125988427864424474) (lf 118211393167559) (lf 118211393167559)) (node (lf 974959) (lf 1098956382189502478) (lf 974959) (lf 974959)) (lf 3227955)) (node (node (lf 11068532865974057410596) (lf 9372080983420424912926) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 7583965201) (lf 108860309094470) (lf 7583965201) (lf 7583965201)) (node (lf 16175177905) (lf 891797393312727066) (lf 16175177905) (lf 16175177905)) (lf 3285391))) (node (node (node (lf 112161730035856) (lf 1135014320695902262) (lf 112161730035856) (lf 112161730035856)) (node (lf 4094124083) (lf 9371927876426256826426) (lf 4094124083) (lf 4094124083)) (node (lf 14564368585) (lf 8707601867903835865096) (lf 14564368585) (lf 14564368585)) (node (lf 9298289549712696230074) (lf 1107993268392067122) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10330573028833030774806) (lf 5829873772398985314328) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1056825) (lf 1125988426656464904) (lf 1056825) (lf 1056825)) (node (lf 17114587351) (lf 9224065669270903930894) (lf 17114587351) (lf 17114587351)) (node (lf 3211535) (lf 1098987168515080262) (lf 3211535) (lf 3211535))) (node (node (lf 270361) (lf 8855419025868775440412) (lf 270361) (lf 270361)) (node (lf 14564270279) (lf 1157559255659610148) (lf 14564270279) (lf 14564270279)) (node (lf 136355549610152) (lf 738672805616582678) (lf 136355549610152) (lf 136355549610152)) (lf 3522881)) (node (node (lf 3288719377) (lf 8855355984270085161004) (lf 3288719377) (lf 3288719377)) (node (lf 981902380739748034) (lf 17247879242) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1675405039931916340) (lf 7748524308352129875994) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3424633)))) (node (node (node (node (lf 1543626759) (lf 3539327) (lf 1543626759) (lf 1543626759)) (node (lf 168229171806259) (lf 8855355985369596788782) (lf 168229171806259) (lf 168229171806259)) (node (lf 134704738771141) (lf 134149076582510) (lf 134704738771141) (lf 134704738771141)) (node (lf 8121147447) (lf 1098962979259269146) (lf 8121147447) (lf 8121147447))) (node (node (lf 927837191354318991) (lf 6862873421732043227152) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4094124061) (lf 9372081008709192351820) (lf 4094124061) (lf 4094124061)) (node (lf 121510733439131) (lf 9224254817156718952456) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445872510601273245884) (lf 134148204118066) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10404369013426366930954) (lf 6420178592157042720796) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1630403) (lf 945844442500841494) (lf 1630403) (lf 1630403)) (node (lf 1826977) (lf 7305793436785970806798) (lf 1826977) (lf 1826977)) (node (lf 3391773) (lf 1098993765584846930) (lf 3391773) (lf 3391773))) (node (node (lf 12282355881) (lf 6863008537417445982238) (lf 12282355881) (lf 12282355881)) (node (lf 14027432133) (lf 141304022384690) (lf 14027432133) (lf 14027432133)) (node (lf 132507057627309) (lf 9224254824853300346902) (lf 132507057627309) (lf 132507057627309)) (lf 3490125))) (node (node (node (lf 109961364504713) (lf 918841536568459288) (lf 109961364504713) (lf 109961364504713)) (node (lf 65424633258007) (lf 9371873829932193398836) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804250415255) (lf 7748272096877392019464) (lf 135804250415255) (lf 135804250415255)) (node (lf 2039929) (lf 882795691884707876) (lf 2039929) (lf 2039929))) (node (node (lf 14228357272) (lf 9371648630159615164432) (lf 14228357272) (lf 14228357272)) (node (lf 16980091037) (lf 9372026973210245202010) (lf 16980091037) (lf 16980091037)) (node (lf 6241820749) (lf 9002956938666584981512) (lf 6241820749) (lf 6241820749)) (node (lf 1056895) (lf 1107993268392116292) (lf 1056895) (lf 1056895))) (node (node (lf 14832345243) (lf 6862963500321660567580) (lf 14832345243) (lf 14832345243)) (node (lf 1026932878649893058) (lf 88521021407258) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1990851) (lf 1098956382189207566) (lf 1990851) (lf 1990851)) (lf 3162411)) (node (node (lf 11342749833) (lf 8043708244528061857822) (lf 11342749833) (lf 11342749833)) (node (lf 114363102445710) (lf 1157562556342026308) (lf 114363102445710) (lf 114363102445710)) (node (lf 8523735119) (lf 1125982378402889750) (lf 8523735119) (lf 8523735119)) (lf 3375457))) (node (node (node (lf 13758505099) (lf 1144021518205829148) (lf 13758505099) (lf 13758505099)) (node (lf 8120639529) (lf 9372062982216054931510) (lf 8120639529) (lf 8120639529)) (node (lf 5973401625) (lf 7231817306008113594376) (lf 5973401625) (lf 5973401625)) (node (lf 13946306041455445753914) (lf 945846089083928612) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 10256777044239291965446) (lf 7527109330774125920272) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12819292319) (lf 882794046778015752) (lf 12819292319) (lf 12819292319)) (node (lf 8523604059) (lf 675618016813301774) (lf 8523604059) (lf 8523604059)) (node (lf 3318163) (lf 1098987168514785350) (lf 3318163) (lf 3318163))) (node (node (lf 86441664369572614550765582) (lf 7896044218846057807900) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 117661570228418) (lf 882795697723179044) (lf 117661570228418) (lf 117661570228418)) (node (lf 16175112361) (lf 9224470993237368012814) (lf 16175112361) (lf 16175112361)) (lf 3391797)) (node (node (lf 1062952877965025444) (lf 9372026945722454507560) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14027448465) (lf 1098987169387544646) (lf 14027448465) (lf 14027448465)) (node (lf 16846332147) (lf 84669777723418) (lf 16846332147) (lf 16846332147)) (lf 3408241))) (node (node (node (lf 43432789811215) (lf 1135014320964337722) (lf 43432789811215) (lf 43432789811215)) (node (lf 4228341787) (lf 9371864833728054919240) (lf 4228341787) (lf 4228341787)) (node (lf 1794139) (lf 882780298319118344) (lf 1794139) (lf 1794139)) (node (lf 68727732084797) (lf 1062958370958917682) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12416393353) (lf 7379400274593406222360) (lf 12416393353) (lf 12416393353)) (node (lf 1564857) (lf 1157515273717448718) (lf 1564857) (lf 1564857)) (node (lf 17114587295) (lf 738668409180684302) (lf 17114587295) (lf 17114587295)) (node (lf 3408145) (lf 1062964968028782666) (lf 3408145) (lf 3408145))) (node (node (lf 1319065) (lf 9372026939125384740892) (lf 1319065) (lf 1319065)) (node (lf 13490495625) (lf 107762944606258) (lf 13490495625) (lf 13490495625)) (node (lf 68727060930637) (lf 7748371183765775745046) (lf 68727060930637) (lf 68727060930637)) (lf 3260741)) (node (node (lf 7583703085) (lf 8855364991469339918380) (lf 7583703085) (lf 7583703085)) (node (lf 1744981) (lf 137449758998602) (lf 1744981) (lf 1744981)) (node (lf 139104933028069) (lf 9076689881661633511450) (lf 139104933028069) (lf 139104933028069)) (lf 3187075)))) (node (node (node (node (lf 13745036271623) (lf 878294295977984016) (lf 13745036271623) (lf 13745036271623)) (node (lf 64325524299827) (lf 9298086850338686091310) (lf 64325524299827) (lf 64325524299827)) (node (lf 1761367) (lf 137449758998638) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 9224470999834437779482) (lf 7986667575) (lf 7986667575))) (node (node (lf 82209907429036952849072136) (lf 8855121781696298680336) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8389107765) (lf 9150666037728258162766) (lf 8389107765) (lf 8389107765)) (node (lf 138003676356763) (lf 891787500392595464) (lf 138003676356763) (lf 138003676356763)) (node (lf 69827243663423) (lf 1126035154961088562) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 120407194820747) (lf 7379409283991684235292) (lf 120407194820747) (lf 120407194820747)) (node (lf 42336097181701) (lf 1157560354231730198) (lf 42336097181701) (lf 42336097181701)) (node (lf 1810593) (lf 9076680867865308987406) (lf 1810593) (lf 1810593)) (node (lf 3359007) (lf 1108015258624966764) (lf 3359007) (lf 3359007))) (node (node (lf 1491118) (lf 7527109338470707314718) (lf 1491118) (lf 1491118)) (node (lf 15906480325) (lf 945863684692525124) (lf 15906480325) (lf 15906480325)) (node (lf 139104127393965) (lf 9002902903167637831702) (lf 139104127393965) (lf 139104127393965)) (lf 3227987))) (node (node (node (lf 1138699) (lf 1135014318682636312) (lf 1138699) (lf 1138699)) (node (lf 16577405111) (lf 9371927873127721943092) (lf 16577405111) (lf 16577405111)) (node (lf 118211661586583) (lf 9076437670186895654920) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130805) (lf 891802891139465252) (lf 16712130805) (lf 16712130805))) (node (node (lf 1237015) (lf 6641539514444890226704) (lf 1237015) (lf 1237015)) (node (lf 4228341791) (lf 9372081028500401651824) (lf 4228341791) (lf 4228341791)) (node (lf 6241755165) (lf 1098953083654619144) (lf 6241755165) (lf 6241755165)) (node (lf 2105599) (lf 9002956971651933814852) (lf 2105599) (lf 2105599))) (node (node (lf 1302559) (lf 9371720694350722990108) (lf 1302559) (lf 1302559)) (node (lf 47834058006599) (lf 1062938033081122842) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876165) (lf 945833994456023054) (lf 1876165) (lf 1876165)) (lf 3309867)) (node (node (lf 163831125229612) (lf 8043735266125826129950) (lf 163831125229612) (lf 163831125229612)) (node (lf 5436465229) (lf 141300532330566) (lf 5436465229) (lf 5436465229)) (node (lf 13503584177088541343790) (lf 738675006250450970) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 3490145))) (node (node (node (lf 11611119761) (lf 878304192522305566) (lf 11611119761) (lf 11611119761)) (node (lf 12416639129) (lf 9371864826031473524794) (lf 12416639129) (lf 12416639129)) (node (lf 8120901705) (lf 693629116787933192) (lf 8120901705) (lf 8120901705)) (node (lf 140204713140459) (lf 1098968476817408036) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 100066162573463) (lf 9371783738148436525072) (lf 100066162573463) (lf 100066162573463)) (node (lf 17114325151) (lf 1157533965012746248) (lf 17114325151) (lf 17114325151)) (node (lf 6376054815) (lf 693632411296284686) (lf 6376054815) (lf 6376054815)) (node (lf 3449251) (lf 945864780781600838) (lf 3449251) (lf 3449251))) (node (node (lf 7010483411371519295630) (lf 9297996768450533867548) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12101460473106039095364) (lf 90170758610980) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16712081609) (lf 7305604289999667413014) (lf 16712081609) (lf 16712081609)) (lf 3522871)) (node (node (lf 7449600047) (lf 9297942734051098345516) (lf 7449600047) (lf 7449600047)) (node (lf 16174948553) (lf 1126008766681628705) (lf 16174948553) (lf 16174948553)) (node (lf 16846315731) (lf 882790194326568986) (lf 16846315731) (lf 16846315731)) (lf 3506545))) (node (node (node (lf 81605370651179753903570950) (lf 963883583041880142) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8254873627) (lf 9298086866831360507980) (lf 8254873627) (lf 8254873627)) (node (lf 52232909905995) (lf 1062924286098292744) (lf 52232909905995) (lf 52232909905995)) (node (lf 114852675792889672658419772) (lf 1126008766681628722) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 17044376608779) (lf 8043483061248158040088) (lf 17044376608779) (lf 17044376608779)) (node (lf 1548473) (lf 1157533965415399438) (lf 1548473) (lf 1548473)) (node (lf 761945) (lf 9002749776382260445198) (lf 761945) (lf 761945)) (node (lf 3522833) (lf 129749754937418) (lf 3522833) (lf 3522833))) (node (node (lf 10773132750418941878276) (lf 6862963501421172195358) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 50033081294923) (lf 108860308766770) (lf 50033081294923) (lf 50033081294923)) (node (lf 1639378441600868428) (lf 9224110709665224228886) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3342663)) (node (node (lf 11879702701) (lf 8855419034664868462636) (lf 11879702701) (lf 11879702701)) (node (lf 64327403610181) (lf 1157554860700041298) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664461525) (lf 1098962979258974234) (lf 139104664461525) (lf 139104664461525)) (lf 3309947))))))
set_option maxRecDepth 524288 in
private def p28587 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x295c3608a590d6a18f431d85e5085a28bc07880b11209282e35f86c514aa1ad429385150b960f0c1e78a4d11aa028c1dd478183f607f44e8803111a910b605f860f06be1afc291851506e22f24227842d14a11d161e780a086bf14ec3a285750d7e1b0c52b86c514aa1b0452c86b50a4614742d185a114160d7c27f850308b6117c2318a4f14922414196841d0bc202bc4a682a50d0a201436e80630fae23540fe85ca86bf282c36286c10e8a16842ba86bf0d86295c52c86b50a46147428a902f0bc2178c2f28a4f145e107405880b306360cb4482894d149205bc26082a506be1b7438b8805025a1a0c07e84a514a612342478be686bf1afc3628a5507961b0c52b825902de1ad429185150e0a1e043f680ef06be18ec05f842d0c1e1134528502f8aea1afc3608a590d6a40bc4a6903582da130415290338d0a2034372871d026140be36286c10e8a16842d185750d7e1b0c52b8a550d6a40bc31e87ef0dbe1f6403188d5206307f41e785caa05f09641298905015a28ba816c2a5098218f434287ed2057201c4024a0b9416409a814c00d20460caa813c6c30d8a15a2811c77b0e62061a5c8c72f148f1ed43bc4a0b8d8a1b043a285a30d7e1b0c52b8a5910e20c2c18282fd141614e42ef8fbf145e17945c88a469417176429c470b8dce1c2a3a2ca0b20461d12812c1890ad1408e299852d0d861b041168604948f0a245234a0b8d7e1b0c52b86c114b2282c51785e50a5a14cc302862f2045282e299852d0d7e21c436186c1204a180c8138c191e5e282a812c5730d821afc52c851d0a2a0c1417e80b3129a409414684a7148e294c084865116a1409e35f86c314ae1b0452c830b060a17941178a2ea04b1afc4388ff68e8b15cc29685750d7e1b0c52b86c514aa1b0452c830505fa05ec0e989e5032a07dc15181cf0e8a0a243718a470e362e442f18a4f016202cc482894d02de309626081309723309413d8b90a047308c2a78c1894171afc3628a550a4e145418782fd03d20ee450585b5149940860228380a03f2f8c1d38c20a03b09ec7af501b80a204a280cc3eb0f43000c3d087cf0da1405e0e28f2b0f3d1bae001802b0d8e1fdc3755015887e0d5a809c051000d0b4624483e8858709ec10a411d85a204740b2424985860924179493da0260a6414a893ca02724dc151895ea0233f8c3b4500f9fc204c2806c2fd0a2a0592805c5410321402629f833aa00f013c0354747852a1d1a800c50d20021eea7efc50d1fbe101a802c50d0d4620443db4ff582ea13247fa500385e61da4800c6df0fde18ea7ffc17505560b341894ffd80b206527f8cff109493fee2a081929ff30a9c1434ff7809e001a7fac4e70a553fce3b382f29fe30fbc1f885df094d3fbe18a83389fdb04dc2954feb809e019a7f4c5db0c593f9e13d82169fcb1b9c3e14fe38dbe1fba7f0c50d0e2e201c3dc4403895e134c22883e50a1a100c7efc7b91fbb201c3d347bf8dca1efc2864fd985463f623a3c4b70af61d1a7edc05b000d3f6625e857d0e8f073c1ca87470f2f1f043cb481190262042380c7f90e013f5e72d848b1ca93f5640387569fa70fa408c879f0e1b1fac3864fd196b22d5c1894fcf8a7e0ce27e6c45b080d3f2e2b985a89f93106c1174b7396e62dd41894fc782ee3e8c29183129f8b04c411387190fe21d627e1c5db0a713f0602e80069f7f06247dec2af045d3eee2b98fb98a7614e27dbc2af040e0c4a7dac5470a9a0e8a0afc17302bd3ece16682869f630c5c0034fab816a3eac05e4f8d862a3e327d7c7cf0e793eb6729854f1c9d3eae2388fa29f530e1c1c04fa787023d1e7a381c29f4b151429c447582ee11d407d4fa382ee03ea7d0c315000d3e7e1f48f9d87063e6e3c5879e9f331ed43ff4f93854a3e4a7cbc7eb0de11d86409876087b71b142cb83db0416174a1a8c31706a13e561c383828d4f1adc3534f938d72130417981310ece3e4640387169f1f0bcc3ed87dd0ed53e3620983f28da7000408c870f0da61e341c24f8b900e1f5a7c4c79f0ff71fac3fd4f878a1a1ebc40987b69f0b152c29c4357862e0d5a3d1c7a30be21b5c3f347c98fee1f227c1c5411f0515fe36487c90afd3e0e11681948e071f3c3814f818d8a1b0435f8aa50b662a827bfc6c50d821afc5168a290aee28627a7cf4f07091b3636680029efb012c7bdc3851ef33d1c0e247419e9a1c3236dc6db0e813dde39f86d580061b5c36a4f75870a3d1c79646ef8ff21bba7b9c43f01cd1e2e3f5878a9ee300340c3473b801a1b3e39d81830d9e1caa398c6db0e613dbe7ac87369edb3cfc3cd4f3380063ccc0c34f6b8bca178c7b4c2151ecf3d741f44f658f6a1e8a7b1c7cf0f413d861b385669ebf0fac10b8f5d8f461ed43a94f5b8e963d663fb87289eaf088410a4f558d861b0420a86029ea71f3c3a84f5187063d3e001878b1e9b1fac3664f4b80960e0a79bc00d0305277e36286c11e6e277a7a4cf41064d3d1e39f8f458f6a1e3a7a1c38f07053d063c38f3f8fee1dca79ec6c30d7e10f43164f3b809a028c04a4f39865a0e8a79bc6c50d8215ec2be8a2693bf277c2bb89dc94471b1435f8a23144a16c41c24f3580063cce39487f70d8d3cc629a8f2f809a001a796c04703891df63fc877c9e571fac39d4f298a6a14cc793c43f07e92ad62bd857d15693c961e581fb0b91) (q (ReplayFast.packedGroup 6 0x15dc2be8a048b571b1436185270a460df42b341cf88361e4a0a6c6bf0d822a5c0a685ab0d8a2a440e785790c1a27d20e7c14d0b561b0c35f8a950d822a5c1858305039e08bc4388c0c839f1d640d081ce90fb14f42b447598b5605345b386bf10fa1b0c54a86c1152e1d6454185e3181a10b43c98a0b04322e9c1ac800d044e0c9a3acc5ab170e05345b386bf0d862a543608a9707ee1d645d3800d06560f2c3b982190bca1b24606874b0f3614f430284150baa175c5ff8c0f18260f9c1f486190ca2085a3acc5ab029a1b0c35f8a950d822a5c3a18a350bca106c606474386160c147e446ff86ee0cda1e5c32b044f2e440c241cf8a7a409a0c6c6c50d8606c42b4418b8dce1bfa0a6c14d2016062c0a686c30d8a06320c5cffb029b05ec35f86c30d822a5c3628a910d6a053453b83cb039e27d40c58566839f07dc2bc82a3039e172c7c58742829b05ec35f86c1152e1b145488227003a00c4472817103fa0f3c05086f70dba1d0c0a68a35031227d42bc82a3039d053635f82270066243401888e50d862a543608a970bca0532113c6bf0d862a543608a97044e17942f18a351506062405987578a4e0c44187806f00da0134055422782f61b0c35f8a950d822a5c2938311061e089c47280ab009a1d5c4b3806d09820a940c48a3504a605b47e247578b561afc3608a970d8a2a4402f89f50af23e0c60642278b561afc3608a970d8a2a44113818913ea15e41168c0c844f1b1435f8a91079e07f40b8817b0d862a543608a970d6a28d414f8253029a243411387570eb21b7436f86f70ece1c6404e82f3120a30944b3490580e21b0c36086bf062204cc057900d085a26d40a38b4a829b1b0c35f8a9508c6094c3608a97053e1b1454883cf03fa05c40bd86b50a2a0c4417e82270eae1b7437b87050ece027407782f300e202fc0a68167136923562a086c50d86069c2b448718bca28d20c6c18d0ad11fbe1938b9103051f6e36286c30d82150c30285330b411f6638b88070e0916ae36186bf152a1b0454b87d90bca16ac51a47d98d821b142d385750d7e2a4435a85270a2a0c3c17e853b0b4215cc3ec896700be23940b881fd079e172c3ef86e50dfa027403881e90772286403c8a808fb31afc3608a970d6a147428a830505fa05b426082a50d0a2034372871d025e03f414684a714be042454547838dc61f6a3c0c055000d16ae35f86c1152e1b0c54a85e3150602cc4b382a50aea130435a816d02621c74372880d0d0621f47fb864b0d7e1b0454b851d0a2a0c1417e828d094e297c3288a8a8b4f16ac29685a68c1b0c3c18281d68c0f1b0c35f862e8ae31f743c1442d8c1a14bc303435f8a76159a0a7c6bf0d8a29542168a4907961b0c52b86c114b215c44f285790d6a07dc2e587db0dc61ef43b587d90dbe1c1c3eb86dd0e2e266c1af8c0d0bca28bc3c0890504b205bc438845f016603bc0a7894c8ae31afc3618a57085a0d7c3608a59061e0c143f785e5145e075c36286c3031a06242b847ef8d7e1e04482899b0d8a29541af86c114b230342bb8a4b0fde1afc3c08905085a2924012806311a91e0643886bf0d86295c52689d1016202bc517894d04a61e024e8c8710d7e1b0c52b86c113a22962526c99b10e21afc3628a550d86295c1af86c114b227942bc8c0d13a317940588a2e93371b14361842d13a11fbe35f86c514aa1b0c52b842d1492117c1e586b504b218f43f786df0f0205bc37c894d00be23540fe80a08f031afc3628a550d86295c2168a4908be1b0452c86b5205a1e042bb88d500c6292a438c6bf085a21c47e786c10d7e296452786c514aa10b4524835f0a4e14744cd83a31495282e36286c313a314f42b3499b8aee0c745d347938a920cea216c527085a00744cd831b0d7e1b1452a89d114960f1c3608a590aee12f443886b506220c3c1ca87930dba1f5c2e581fd11aa3cbc055499b885a0074291852706fa40bc35f86c514aa1b0452c89d1149615dc216801d06be149c188830f009e01348068b4301562c0c4cd88d5028201dc58d8a4d069e039a4e8c35f0a4e147479c86bf0d86295c50589d104ae0d7c3608a590d6a149c28e8a4f0bc6116c25c863d0fda1b743d3840706360e8a505ca0b06be294c60683870aba40dc216835906be1afc36186c10a4614543068603043217542ec8c0f17fe2e1c109874b0d921dcc81c8ba706ce2f24224842714a140e60058326a06f0d7c293851d1e7140be35f8871000d294e1af86bf0d86295c3608a590a4e14742f18f39149d1e0636086bf14b20a9426086c514aa0f3c0fe81710d86295c35a83110c7a1fb43f786dd0dbe1c5c37c87bb025e027428680fd029201c4806899a829f02fc36086bf14b21ad428a831105fa1304152850d025e0bcc0a780fd02c6266a216c6bf0d8a29543608a59085a15e42bb89e51496018c03288d5129a05c40fe84c1054a1e0437b86dd0e2e04c2505c6bf0d8a29543608a590aee292c2bc89e510e23f023c0c06311aa1d160b88744885b0d7c35f86c314ae1b1452a86c114b21ad457283710f02282c3ec86df0fde294c2168a4f0bc6116c31e442d8d7e1b0c52b835f15ca294c1b886c514aa1e0450587d90dbe1ccc2168463120a00cc0d189d094a7095c12c89d100662412216c35f15ca0dc435f86c514aa1e0450587d90dbe1fbc3838ac90d86) (ReplayFast.packedGroup 6 0x5fc18b8ff71f62016c02b82a302fe1b1436186c10d7e149c28e830505fa14f42b38367050e0e8c53a87290f4e1c5a151c5e100661afc35a86df127e22dc15186dc8dbf05fc2f080330d861afc35a85270a3a05b426082a50262239438c85750af21b7c1d18a070f520c6c20d8fcd13f923962609032911710fc070487d862e0da419b48718a9223a23f6c6c10d7e21c43f68ab28ee717543b983f70c051c763e0871c900b175429c47ed818e2c7a3b3d02b0ecd1b5e36b897512c2043c49846d78dae26bc0818a6e8faf0c5c29c47a78d821afc2eb866a8ef30c5c2ec8f268e2f1c5c13f8279172d1d0e0878b508e531b0435f851d0a2a129c25285730bbe19a2373c6e70e4d1c5e5a8827b16511c262a185a28dbb0f3c0fe85790e12201436e87d70b951c2636086bf12f21ad428e85150d0a19fc259864b094e25d2372cf8f0b951b5e08481011391101613f81c282a31b7c3d48404829f153419c40b382da04c2019c6c10d7e1b1455f86c3157a00cc487816f08c60964059815111c902ce36086bf0d8a2afc3618abd016629042f286d7139a00cc487825908c61ad418582fd017e030c0a782470c1e18e43f686dd0e2e1b240a889768d9305bc26089f482a31afc362888b000e1b0435f86c5157e1b0c55e80b31482179402c805b140a169c0a6817f02a102ce36286c306160c1405988d510fa08ba30cc16f0ef102ce18580b3060a235411740b38342086435f86c50dae27343618abd0066243c12c846302de1b0455f86b506160bf42f0822d02fe0e1c50c87430c32030c0a782470c1e175431c87ed0dba14f405989d68c331afc36186c5157a0964231816f0d822afc35a80ef161e2c3458987050e1200341e586dd0dca061425c87a70fe61ca420286390d920f8c307874b0c32084a3a1c6bf0d8a1b5c4e68033121e1b0c360830b05fa15243a188e90c061754123814f0186186250cc17f0d7e1b0c3628abd0066243c12c846302de1b0455f888b017e03bc003870500b61b744ebc9770982286230cc6bf0d861b1455e85230a2a2c7c226861891d31b0c36084110bb2180a383c7f10e0d1b5e36b86bf0d8a222c00348e592ee13044fa87d901dd1da63b482f28daf0c4402686d68ebf14fc2b3471fa0220bca0f9c16f01e60284097c7070fe21be2019c033017e1b1435f86c1157e222c3618abd0d6a149c28e8311000e013402781f3201a25dc4e6816d09820a944fa87190e3a1b7c37287a9101a1c7c09788e90d0a053c0bf857501b60e8c557831b083611542038aa88e3f1b0435f86c5157e1b0c55e85e30bca2aa40588a408dd31fd411d86e70ebd04be36086bf0d8a2afc15284c102da1ad428e8515058a239409787150e3a1ba4372871f101a054c34084d90c96129c55b48e58d7e1b1418282fd11c91d6e409875a91d31afc3628311201a273418282fd16962396080828714e100ce187830b060a0bf40198fc683e71b0435f86c5157e1b0c0f98abc80671b1435f888b000e0c4436086bf0d8a2afc3618abd0a2a0bf40268167139a00cc4bb81f3815e239402d8059155205342d38a050bc605462be8c0c806705ac02786c10d7e1b1455f86c3157a1ad418284c1054a27d438b86dd0ece28a4502803313ae095c0f982f3058a0afc0a78fb314e100ce35f86c30d8a2af4019802d14f623a40fa815094531b0435f86c5157e13040b589f50e2e1b7437b804d003a0c3c17e805500ba23a40a683c9014207bc0f48a2882a31b1435f86c1157e13041e686b508be05b43dc850d09be2abc3b386f7054a148c18580a1013a00740128151121e0bcc7d1824d01b6053a517c16d020613647f0812e94331c5c4fa4a0b8f821c224fac2a50261279636286c30d82150c30185330b450d7e36286c306bd27463ed87b69337143437dc7070fe21eea371c6e30df51ece37387b2921b1f543edc8130e3d047e08f80068f270c542a2833a8ef303cc3ec813082ff073c0bf853d03191dce36186c10d7e1754316862f0c0a107c11882190eb30f9c3abcf5d04251b5e027900c839f0c540e7417f82fe0a2a161cbc917fe109c607428b8a46149c1be8a0a82ff053436286c3062e14f42b4856706b224340bf87db051623545d3860d0d8a1b0435f87590f262afa145c53d0d861b04145860501661d5a145c1a1029a1b0435f830505fa175c36b8219045a0b0c1c78007009e18341458bf90eb209ec53a42c395ca304c5b3800b030a1ca4364874b05851b5e2ec85d70a7a068436186c1085a0fdc36b8ae517fe304c00583290ee61b243cd83e909122faa36bc14d0d8a1b0435f838f13a2003419487790dae1cbc4cd818293a3001c05a8ffd16c11f6e0a68b870fb62de24cdc57b0afa2afa3edc38f170505fe18781a1062e1b1436186c10a4e145417e85a70fb616842b981c7043208b42998f550c060fdc003804f009a0ee40f48357033e107c118899b16a605fc5bc499b933605fc5ba8b6116ca26d6244901c93372e845968bb712cf123480e417f801a05fc5c88328921b14f436286c30d8224343ed85a1016225362998602921b1b0c362853d129a15a23abc90d0ead253647281a70c1a1d5a486c22d0c1924165d7838f17e9239636186c1015e02b421646198c322aba438c6c30d821afc5608619156502ce36186c10c0a02cc30147938af628223acc6c50d7e))) (q (q (ReplayFast.packedGroup 6 0x1eb22f3c16b0bcd1d1e0b6900e83ef07dc3a345ff879a17fa145c16f05151f160b688e48f871ae481647c1896a28ba3dac16d1f251b7625b86dc8dff1ae437f478584c63eda31ec6bb0c7918ee35d863a825b05b409646a38d6e1a8a352c6b70d4918e635d86388cff1ae433f40a182e2028204ec1710139172e35e85ca81e705bc07940ef82de03ba076c16f01d903c60b780f08d031ae434046858d721a1233ec6b90cf91a0e35c86828b8f1af42e347638f821e12392c7c10e491b663b186d88eab1d8c3aa47138ec61c4a388c7b50e21003e3ee800e8f2b1f743ca47498fba1d223dbc7f10f6d1d763f8875c8f63201c3d84555902615523d7c8130f5d1ef63e787e48e1f1f3c38747bb8fd61f2a376c7f90dd911963fb84648f731fdc3f145558f8a15523dbc7c70aa914363e1850c8f5b1ef4286476d8f7614323b5c7b90a191b863db850c88cb1eb423242f38eda0bca363c76b05e5003e370800e80071b1c00146d98db2000a365c6cb000528a618a8f2e82a705ac0a9415582d6055204fc171013d055e0b581568ecf1afc3b3440382e2100a512c6bd2061288618a9008823b05cc08e4a1f862a3f3a50dc2631f7d28664878f80815705e40554337862a0cda0b3c17302cd058e0b981628ba71b142e94335862a0cd219dc31506750fc618c83f087df0c641f74a0d8d7a3c92199c31506650d5618b835486a70c5c1a943f386320fca1fac31907e91a5e36086968d671afc35946498d8619220b0c17302c105960b981648d631afc35846af8d7e1aba356c6bf0d591a5636086948d271b0434946fd862a1bf2399c7f10e651dbe10b875103851d96179850d1fca1dba3b0c3f707cd0a0617982810ec21d92504c76505e51dc617987710edd281e10b81c50ea33ebc3a84a05809a028c03543bd82b2406a1dbc3bd0a260eda378c0410de116ae0c685aa93d714ec29e89eb179125de11882168f1f196c7cc878e8da31b4400148e991d225e436086bf12ed1bce3da86f28ffb1f3c3fe49e593ea27945e849fd8d8a1b0450e8579143d27d61d583ad177d27ae33a8bd893cb0ea45f749dd8aee05324edc04913b3123c1c249d780963dd24e8c65b1f120faa4e6c15901cd26f602586c10d7e288450f89898c9e19347bd49798ca6194407d497791d22a743278a9a92eb302c1d38bc891d31b0435f8a6114ca1934531488d80963e9a438c6bf01f628943288a148e8727742d889da86230c3c03882fd03d2147428a8305051a129c3a18311141a29840f088e88623147428a84a7062201c480683ab11d2269c03e8a0e8e87147428a84a7062201c480686c10d7e22340f083ab10e2288450f8a1b0c9e1d0a488c9e90c9e2802487c5bd0b6a00ca474cb47091e3082446cb4704fe3082438c6c50d7e26f44dc85b313111fb65448a870af227b23d9c14d0d8a1b0453e87a98b6227ac2bc8a7e8de3050400b808500063d3437845ff804a07d40f945f38be617fc29c476789d21aca3afc4ef08911d061ec84c50a550b0e29a852d0585172635e85c88e4f1b0413385fb0c911bfe15286828dfb14fc37f46fb88d213b41e9852a8dbb0c741e2839488ab14344e8815684930a7c35c81eb0afa09243b384548bcf054c24887b30e4d04c60b884bf0261140e0b682a10261115635c84b90bd21a12089c0030e82044a19cc5d9063210541f9428b84b2118c28686fb01dd03ee07d804d0db907ee36286c306ce1d7a07dc1fb0d821afc1888527061e03ec47680ab06e2140a07dc0fb11aa2b0c01986b511d215d420187a9206103ee36086bf111a0c4428a82fd01f63fdc0b240fb8d821afc4e7850303f6149c187831106e202ac4768077154a0d3c55984df0d862b0422a88d506ce0c2c291833901f6039c03a8a2d00660f3c0b8828b0d6a14741828197045e27648138a430a76179c0578979053a403c1d184bf152d179e46a86bf0d820a2c3618ac11556179c5b7817d0c1a282219cc1fb0a060d9c46a828b0a46147418583050672107411780ba86731b0435f891103f6149c28a83390772405219cc6bf0d82149c187831103f6140c1b880ab11da145417e8167139e01d403b8a2d154a0d3c5598339018a1fb45688a590046065c4ec45038d821afc0fd888d06a6149c28a83b88673177419c42578bba3cf20fdc30f05fa1afc3608527062207ec05588ed0a2a0eec0f4887083f7243c0fd85030d7e1b044ba88ed02e2007412b87c10dfa028212bc6bf0d82243c0fd801d0d862b0439a81b113b2095c0d14975921e007436086bf0d862b04018802f13b2244412b86bf0d8225d454b86c31582118c446800700a601544bc8a09097e24fa4bac6c10d7e22344b0c057000d140e00e86c10d7e1b0c56080330a0614041e783c711da2a5c018802f00c601844ec8911141225e412b893f854218620fdc0330d821afc0fd81fd13b200c4476490f8d861b140d8856e91d32bdc36086bf0c1a28240e58b0290e31b0435f8aa5006628b42da86c10d7e2a94516807916091ea63ef86df8f821bf2201c1fd079e027219cc6c30d7e18b2145c53d031a0a2a161c41b06710a2e36f82a30d7e1b0401986c30d6a148c28e851505160c6c438841b1556279430185d70baa112455982c309462ae41f28ac70806170c60147a78baa1ca629e85388dbf05fc02e86dd8d821afc44680068547) (ReplayFast.packedGroup 6 0x6bc324504395120f4419950418016004c3664abf802a2afa81ec38f065540ce1aa8f9306de3f32205c40f081640fa807c6cd1f7e1e2c7e7500d842e3c967a986d09513177c1f983f1085e3f32541c3970aa6072c2ef804b0c1e2a0c7928ea7071e00345218f4b08ee0fcc1fb8a8906553c962a9841317a22f340258f25148614fc2ef900f20193c960048a1f06ee327a541c1cb0bbe012c792903307ee40f452f90410396012c1c7832b1fc22a0c3bd504197522eac20a840f08163ea481f836b06a60d541ea83b1087e15bc68e8d930342005c79acf35030540fe7e6852b08723e4a81ec00d0012324481dc371036200e40cd819d014e028c81cc2d503d140ce0e5804b2066290c81bc5df07e20fcc217847707060e141c783a517522eac1a9836b1f9940ce2ef800d00122ea45d58c9107e20dc40d8803907e610bc0548fcc9e4b072c025853f17220d9c2178f24a06319bc33482d90ecd40be3388667055a1a5a367c0090d9d3ea61308648941b08dc10b4397941a0e5c72b4a918a7e0d9c7d48352872f012c0e583971d7a0e3c006855315223b7a1cbc5531dbe2e441b3835309da14fc6018c01066e0e5c5ba42c386ce0b0a816c751042940461b48354a01f0fcc1f8846906e63f32806c3f30666402e23b83871e9540262088fee8bcf13642f34ffd86ce0cda7fdcb4b06553fb625083f29fcb103c1f94fe18e7e291c7a283271f9f29541c04fcd892a126c2954f2586a60e94792853f07021e1c7ac87c90b0a160c33985c10ad6159c0d0826b0302192410c84110c153ea61d28fa9066d3f26337869705ea1aca7e2c41107e13e4e2ef83f4941b153c5064a81835e066a506ca0d15023e4c2a98a7b1f8a37127e3c3e70f3e1e6c3c58f3f070229541924fc58fca391253bca7707d53efe5a583269f6f06bc11e819c9f5f04e40904a818a9e2a027d3c21904252a062138a0d1502391255fc01119e92a067c9841f15022834025835706aa0e941ac837107021e1c79f861f1f4e1f8c7118abf18c93e9e025841f06ae0e941c087871e7e0d541b883590fca36ec55f8c549f27153c5068a81071e38ea540c54f15013e3e1ea85d29f0b0e14554cf9b07d12a2e18382469503012c5068a8106ce2a5c3f28dc49503154c7224a0d8a9e2832538c00d1f2528360e58a81141a154c5458aa90096290c53887cb1d4e2f3c5e58df3071e3e141c18f8184da3e027aac1ab03352aa60068ea695172a0450681cb00960c5c5548f8f14860e041d2835306b22a2c53d8f549f1f012c0068f8e95530c5c54081cb00960e3c5548f8f862e00246488ff706e22a5c6f24abd80223332555c12302ea3fb2394c5d70e512a562458a94941b109c7c781cb00963a9c5e78bcb001a3e145068a4303822aac0ec877b0e622af27c7cf8f083e072c025835706aa0e941b88a4d0702290c7c9c00919213e3e213841f03960e3c753831706aa0dc4648800915532aa47aacff71bc91bce379873e968f15740ce4a819eaa2a0418a8553168e29ec7c74b478a7e012c1b38353074a0e043c68f63168d2a060e58427083e2e4418a8a811f1f3fdc6f94a81950239e27aac1cb1f1e0e1c37e853f0396154c7aa8c9f00120cec1fb8f929f331e841f34f9380963e4a7aac3671ea93e4e53883e69f1f0e1c37e853f062a012c20f84271722327c004833b1fee0fdc6f9848b14e20fa27c5c3f707d12836006838f0e7e1cdc5238f451eb21f241958327141a0e027c2c00d071e072c02581c3111a1cfc39b8a471e8a3d643e4832b064e28361c181830b060fe41fd83c1141a11fc3e34f8188ee1faa7bdc6db03813dd61b183528cdb0d9c1a9466b8cda14cc3354f558a7e3c927a6c1e103813cf61fb8f6307cd3c9e0048a629e4b0e1c19b4c258e02035a5ecc72505e52e461b3835496eb14fc50f833708ce132c2954b6f88d619225a9c3150a7e14e25a8c22104252d2e79f8002968f1d847f74b43883e0d5c1d283850702122c1c787e51bc92cb611b8212965306840ce4b1f8e7e070258dc2d506252c4e06a8b0f8e061b42586c0110da92c0e36a875304252bde36c879107012b460cf819b02b62b1e12e8246850b0a0c14243dd87ba02aa142c28506252b0e32e8538873b0e7419d4ac18eaa084a55fc38f20712af60cd81a11cf2060c13c800d1be6204c7534ab9988a002c6b84ab7884e10ac6b94ab38012060a557c231033d2aae1c7800d06560f941c14aa98916012c5388a430f962a961c28a9d883e2a6e1d28356952f122c1a98355074a107c54ac3851f361f2a548ca4d074a0d4c1ac8a8b864e2a263ba877b1e562a0e3988a409503012c13c8a570c3e1dba53dc48b0f9629de7cd8f4a94e31e7c3cd8f2b1eb22902532ca2f0305298e00986d494bf067c0ce86cf83b206843674a5994a2061c118872b033e3cac0ec81c094af012c24587cb04f21e7c7af8f2b046207140ec819e94ab0d641d283528d9f1b3c0e04a53844229461098a4f9eb6061a526c1cb00960e3c0068a4307011f8e02587e2949709e43b74a498eea1eec2c24a438f0e1e447ac86db1483060c51ac1c1145f0684472c1d90335204e0278fa0900f09e410a81c30432071c0ca47f987fa0f9a3fbc54d06751fc62eb8f848fd7013c09981268fcb0c5c7fb47e3891609e41c287dd842e1f3e3aa87908f97122c1f547c78f06)) (q (ReplayFast.packedGroup 6 0x14ec2b4817f032e23542b3837103421b0435f8a3d038e168c29985730c5e21c400683270eea3cac3c58989144e28fa51ec17f03b21fbc5b08ad50096002c0e083271e7e1cda3f7c00d0fdd169e36186c50a7615a40bf819711aa068436086bf0b4e16840e385330c5e23a451e8a3f97ea153c5f74a3d82fe076402581c10e6e3d6479b887091d323a45d74a3b9eda0f9a4fac6c30d821afc51d8a3d13ea28fa519c04b14652c160068f4895ff150c29c4a339ef60e02513c17f03b21b14360804b038207140e389791f2a169a511cf77038921c64388b6a943b00341e54a11848e06724c4cb07184123a62a78baa90e3153c5b8473b9ebe2de238bc0410da90c462d68a1c82ff05fc2b98aff11d20c5c7dc417f862205fc474831717f2067c1188b97171e3fdc38b431182fe2efc57f88e9062e1b0435f8bef18422eac2b9866904da0c445b585470a710c46025831110e2071c39d81c290e31b14360853b0b45116e0258f370e5e3d9c39543118342116a0bfc5270a2a05fc43883b882ff192c0bf8bef10e22c1418887e511d121c64f288e88c0f012c4c4458fa0561daa0bfc64b060a0bf41448aff11d21b1436186c10d7e147428a854f02fe163c12b86070c5a128c118841f14462e0c5f3901d0c9a16bc2d68a268b1f05fc5ca827b0b5e1b142d68a1082ff235432588e90a3a14540bf8257094616bc438417f8d7e0c2c1828b9502fe2dc413d8c23054708bc1108a3282ff2bfc2a188e9062e14e40bf858f05452e3e02586c50d822e3a511caff11d2181c35f86c30c5a107c11882570d8a1b040258a2318062e1413d8b8f940e1dbc10b890f038e1d4c2d38f45070e2f8a511c04b091240745c783eb0f3e1e2c1c2890f14453dae24483ea9ecf3d14795838512f2070a5f1c04b070116be2dc85af00652efe0fd88e8960f153c6144aff8d8a1b0429785330b46168447483171f8129de7b3821293eb193c7b549e5862e3cba4dec48914ed23a64de88e913ca2c1429d8a290b5523a64de853b0b562fbc36285270a2a0ed4360839f0b420cec514857311d126f64fd86c50a76149c28a83b50d8216ac1cf85a1067615cc5148b0715fe2f8c4fa81e113792c1e2938515076a0e9c474c8130a2a0c1417e9071051a23a450bc311160d27ee2a88bbe89071b1435f848293c306940cd47439e56071235ac5b1142d120e22f874313c1117e48786c50d7e27dc2d989fa88b714ec8134395897a1ad4326848300660f1c1ca87bf001a117c22d8328a0ef07f41e790758fbe172a839c5190a2211c42368ff0a0e3130c253408f811e41a2837c1af033941b610285d2a0d707a4100819ca0d30b6c0b24fed8bbe3fb2833c1d9155d415e16a8246a06f1e2c1c04ffd89e60ed27d3c15b03ce0262794c54f029d2ea63408b8ba0563fca5a1c2311f4d2c6e1c7832b07060fdc23b83f2893708c40ce440b9eee070a1d8c1a70339053e1d88ba9072e053c83485751e522d0c58d804b09361e2c1c083a506a60dac81b8b8b171e102a24dc3190a82177c29c8ffd0936414618c8f2e8937126c61d904119ad3ff618c85410bbe14e4038849b1ff93ca62a081b706e241440c8835304163e3a24dd0151e5210fc24d835506d60ee27fecd8b208232025d4c397175241a21d8c3970762012c7f0c1a7208e067465ac1d90462281a1d8c279072e15040a78cb5034e23548238191033a0b5415781ff04b607a418983b1168932d62a081a703252c6e2a08bab034e064458d8192975315045bac66d17220d9c276833707a228a41dc4b438a820e1c1c781a711aa06440c98ffd16352cee18c8ff687630c64809414f872e415c0a783b08b070abc0ff8312876315040d38b75180630042a98edf07623af41c7804b03821cdc7f087c90016160c59d8cb48763411c0d3819d05aa15041d8819103fe07a259dc5c120a12ce659d8b390625053e82b8553072e419c0d38317029e150402590270322064c0e381c10e7e1cdc7a28f650f922d0c3e58b1b071e160c7f085c1001641447fb8c5e96370abc5d49047033a07fc58d414f8096053c834c55320cf15045e68bd1034e411c0c88193033a07fc1578b1b84b62c6a832c5d70c0219ba831c3fd0be1414e22480e09f8f414c3ba878b07020e947e38356a0c3000c79f903ca0bf064c0c88219038e084c3a881c0a0bb082c2e9505b9fc618f27c3cf8709213cf633d84b30ec92dd60e38190876319b45c8836707620ecc5ba4a9187aa0d4a0a7c31717222a441b3841f0f1a3cf40a750598f160e0a82bc1d9208e0e5a82ac3f708ee0fa2829c32506b20d547e3c41f1f8d41462a081b706e215aa824c3e706b2107c1aa5047834e066a822c3d107713dee7bd879092ef25dc0cf503f84f2281a1cbc54f072d2a0e1bb8a1e872f2a0c1cb860f0aa639145b58b690aea012c81f8e3b071e4114824852d208e31c4827c37103620d4c0cd904d8ad6412e1028f8ea08f0fdc5b48b6b2066411c6bd504980962da45b5903f208a0fdc8198d7b1c76177c18c85750e524124638837103620d4c1aa819b033a13b41f682d50d6619c433382ad099a1a5a824c38f0096411e009800b1ff541165b48b6b206635ec71d8a89206e0dac3c5835307ae41046389043836200e2819c43f202a0d541e99032a07f14fc5c88367085e0d4c821840d082240fc1ea856b0ace) (ReplayFast.packedGroup 6 0xcc0c686c50d8615a407d804b062225d422d857b074e072c56f86cf0905116e188817f01f625d401986c50d86063446a804b0ad206845e88ae916d600540e580091e690c4601986c50d86063446a80fb060a0c3c0bf81d70ad20684360831115d2302c5b581cb001227dc4fc81830aee116a188c0fb02fe2b6401985ab063623540c686c30d8a15a40d083110e56154456f8b5d03962aca188c04b060a0c3c0bf81d70d821afc795878b17c60e141c58477062209b44bc866b144e117c0e04311838a070c0f58a1903963f6207dc0fb17de05fc5f586c10a461474185830511aa07ec5b08b9d0622153c5fa82570bb617545f3841d17062fe45f9822f0cea08841fe8a388623149c28e817f03f60e8c01986c50d86159c2b48bef17d61afc2a785af17ea18bc3168197069e3dfc2db83108b4f29b40808972872b10fc1fa4331891e09fc4eb41bf8d8a1b043f64033837e15742a0817f00662fac5b081cb17de06fc0d0853f0a7a2e745f98f370e5e1cb47b28f5301f60d5420f854f17ea095c3fc8b8481f727ec5f74033837e06840bf85270a3a14fc29e8541074600cc07d8305061e05fc0eb86c30d8230645b58bab071e072c4f985e313e103ee2a08305061e05fc0eb80330a4e147429f83a301f60e3c198839506a5116e5f18f450e5d0e562938515077201345724331829a1b1436085270a2a0ed43d987a913d615ea07dc541060a0c3c0bf81d70066149c28e853f074614f418582fd1fa2072c19880fb0aa22e6207dcb9706160c1418782fd1fa2072c5d686c50d822efc33a8a9f0e762eda019c1bf072a05fc605853d0a7e1b042938515006603ec1da8a7903622b5207dc0fb02fe2e9c60686c10a46147428a8a0318261a6c6078257083a2ffc25183fd09122a9a1cac17f074a0d4c4ba403382fe302c0df81a10a82149c28e853f074614f46068ba700662d9c4f785af02fe302c30383890096003456481bf034214bc29685a71826116c0e485cb0fbe1b7c3cb86130bca06143978a471e8a0e541c246138d861afc18782fd14562a8c0f480710116100c47546078a5e14b40bf85b30b62181c309403382fe302c019817f0b6e16bc5018607182527be36286c30d8205342d68a8f0bc62a32309c5a71825178e00685e50bc60f2a198c14d0d8a16b44f7432f89160fa20dfcc2114fa03ec2d68a7d066206fc29786c50d861b0435f8aa1065e3074316432f8d821b1453e8331154206fc5ca86c50d820cbc547853f0d821b0c3628abb01f624142b78613069e2ab2197c17f0a4e14741974a7d866206fc5ca8c210a5e05fc36286c30a4e147429f83a31ef214f42b78f7b00662a6454f8a8d14fa0d3c5428613184619d45018c28953f153c4824a998d8a1b0c35f85230a3a18b412b834f083a2a7c53e8a99071e178c5d64f7b8a4e14740bf83a30aee16b40a64f79837e2e547bd8f7917f219d429e8bf29ef730842a78bf49ef31afc360852d0a5e19a4136866708ee1b0c316862f04ae107c1188be71ebe2e0a53fc0490709280e296852f0b5e169a198c53f066127ae0e589ee93bb003419343318a4e14740bf83a3172a30844f589dd066127ae2db80fa93bb16c44ee43318b6e00ca0dfcb950a823084297852d0d821afc4f586670cd211dc1368331121e15ec0e581bf0e7e3d144fd8f4b0b6e2e5a2bdcb61074e2d72198c541060a0c3c0bf81d70a4e14541da8b950d8a1b0428e833113f22a842bd832f14fd0cc62a08305061e05fc0eb85270a2a0ed45ca8c210a3a3dec2a08305061e05fc0eb85270a2a0ed45ca8c210d8a14744fb8577066127ae61089fb0a820c14187817f03ae2e5461086c50d823de41d3901f16ba072c4f580fb0b62280a7bcc541060a0c3c0bf81d70a4e14541da8b95184214747bc845f14323dee2be83318f660cbe1d1832f0662287a7bcc541060a0c3c0bf81d70a4e14541da8b950d8a1b047bc8a2713f227dc2bb8a329ef3149c28a83b5172a15046108305061e05fc0eb855116ba1b042a889eb039627e25cac17f18422b640bf854116ce30845c7817f17d614bc36286c30d7e18b43178257083e08c45ff8b95182612241f5879b1e7e14fc29e856f174e30341ac800d1eef0ff41944b9582fe2ffc297852d0d821afc333866908ee09b45ca4f679ea6084a39dc6bf0d8214b4297866904da199c23b86c30c5a18bc12b841f04621cec5d04f4780963d1c7a54f49809e04cc0364c218a7e2eac36286c30ade0d642a08b6b001a2fbc0bf8c0b071e0c9c3ba8f2b0096072c47281c0983b0d3c2b74c0582fe302a040c0430101300e10c8bc9826602f25c2c6c30d7e14bc3178231170a14f42a08213180a08845b24bbf8b5a280a5cbc0330aee03ea5cacf5f170d2e3e2a78c0e8de71bcc0424b7983961fba5b9c9a5132e031c4804b078c9a26ba572c531000d2b662a88bc895ab05fc5e48ba706b62b924fec5af13f92a5e60e8257180528fe2be81c0947b012454b4a2782fe0c3c185830505fa304c0e58b729313183c35148e9801a0caa2d3c6c10d7e169a438c04b1ef22f8a2d3c6670cd211dc1368f7c86bf06940c8417f82fe0d641af417f8b4e05fc18782fd145207a22d3c53b0b56169c1c386c30d8a14ec2b4817f032e23542b383710d821afc4388b9d16b22b64025800914be071c2d185330c5e23a2438c6c30d8a)))) (q (q (q (ReplayFast.packedGroup 6 0x269c27182cb02ee241c0bc88db0d6e05a45c78771102e1a9c5ca8a690c2229ac2af8a5b079a11843b24b9582d21dc43f08179151a236a5c7c173134e138c0bb890702f2236c35b816904aa09644e98a6b0ac229a41e785650b92296c3ef84610f7d2e1e0b981750dae147c181864b0d2a2e0c4ec8529061a174c2d68a68970b030c1258bd902ad2e0e0b981750ca6193c18749d982e605d43268305860a26b23c7c04904fa123c4ec869b0f1d2de60b6817102d62284017891e8833010436c4417882e10641894a4f8396293c0e14b71808e1b6254ac04915290f4e1aa83d306ad2dae7b7818695ff175457f4b678bb615cc33846f38de607125b2c04b20c12d862b985d70d0e19ba5aec01107563d3a5acc79107092c063a7879f042a0fa410c83f701792ba621e835695bf0fa47c4865895b30d9c29f856a95ab14a428f83a3159305e40ba806893f300044fc4abb82e605dc12280de956b05e40b9809295672d342a78b44955b012c0218b00949f00045278214911705cc0bb888a9557012c0238b36954f18fc3024aa3825a054c3ed8714954305cc0bb804f01c22c2254fc7070ed11b0617082e30d8202ca54ec4e30596055254cc2a50d012a5e0d689ff0079098e131825b03392a4e24683ea951f0dc41a9497580320ea44ba86cc812b0014106820101291afe10082050d7d2a360fe83cf0b912a2618b83d5076904be12c846301e204bc04f4a8787120e343b64a85862a133c34383a294fb096431c44f789ee059a53cc48d07d128e6237846706a928ae25484a709ce10e41ab4a278a1e146c1dc4a1987ce285e7b68328942b09040cf4a1388520f9a507c1a50a82411c0c9835f1407067416a825b006528062a6819293ff097c0ce49fb93f627f64fe83ab075a39ca4fece85075239e24fdcd0f1a0e0e9c68449f987fa23aa4fbc2dd13cd27d633586710bae1a5a293c4e50a4d27ce278906893e312247c249ef8b1e1a02389c7130f2127b60d28191055e064a4f5c4f30d61279e27986b293bf09a406f4983891225e24c0c1b10335149e234852692ff0eac1c24979870a3e6c1f549778eea25d63c5902081bb0b5c06e84f102cd24e616b84f5076e0ee40b383d301ba0d52487c1a70ad924160bc8177034a00d2475c7d9065523563d283e68fdb010c36c47d99eda0fa23d9c4f102c11ea61c78be28c473ea43118fba8f2f18a47d4478589fe1414283864f05822ea23b9c4410bba0fc23a0c4c120563e44341827f02591cee12985e50c711bee2ae85388d9f1ca434b46c5827602d2361c44706ad1b063ec80ee8d7f14c42b446b5873e0cda33ac4c509960fca309c06d00d20824055460d8a3204f420780bd016e09947d14607802e1bbc3808085153a035a2c1c1af047e0672019c0330b05178e01990328b5f00cc55545ab80662a22295c0331f990a1601982848a4f00cc3a0451d80661bea28ac0331fe9120e019878488bf00cc7ff4313806614aa148c03306250a3e14782f505210c460e58310861f169c4e343058206257a17eca13142a19345074227a04a075a0fdc00d044e0ca20dfc4e3059640120c6c5b10b6628ca019c03308bd05fe4b289b3020229720a6c9e7127204044c040fb922a260c084897e8067013402780fb006606340bf81bf029a16ba0dfc17f0a2a1b0435f851d060a0bf41f184a5050e19aa0bfc5270a2a0ee40df8a1701f50536026814d02fe07ec46a860c83f70c3c17e81e90a4e14541dc8033031a05fc28e84830bc607ec2d545e3861e0bf40f485270a2a0ee44fe80328b57243c4ef85aa8b5f053c54b45ab8d8a243c35a457b80ee01d45194523814600da22fcfb103190c2e09684030dc61c6a0a6c18d0a4e14740bf8033029a07ee0fd83a284af07644bb403382fe00cc607854f181500ce35f86c1037e05fc60980330a3a063412b85150cd61f94252403382fe063412b8bff037e304c2ed80fb00961b0c35f862d083e302c01981fb174d00ce136803307ce16bc80b4033806605fc36186c107ee0ff43018c0c837f05fc0c681bf08be192c28e85150616148c251430b81f606340bf81bf08be0c2c2448bff0a47095c5c7430b82fe06340df845f06160c1446a8b670a9e303c12b8bff170e15ec2d58c0c837f117c293851d02fe06340fd83a3029a1a6c362864b01f6145446a81bf16e22d6412b838f09462d9424485ad150d05365cb814c837f2354293851d02fe06340fd83a300661b14361856706b215a40d0864b0a2a0c3c182852303ae06fc2518257120a2de45d741bf8d8a1b040df89ed140215dc4ff45ab845e08844fa452388be149c28e817f031a07ec1d186c501f61b0424485e304ae148c2d545e388be149c28e817f031a07ec1d186c50d8224142d5c14d0c9a16b454741bf838e1b143608ab5037d117e293851d02fe06340fd83a300661b14361856706b215a40d0864b01f6145460288d508be16ac1c78b6b152e1fbc1f18489038e128c0df45ab831a07ec5d5445f831a07ec5d586c3031a3014293851d02fe07ec1d180fb0d820e3c0a6845f0a4e14740bf818d03f60e8c07d8c05071e053436186c5006615a42b388d506b206845b587ef0af21844546457b80661b0c36087728a4705fc5ff838f1741117e3088a9288b709fc0e2418d8a4e14541da818c8623002452f418d860a0c3c0bf88d503ae) (ReplayFast.packedGroup 6 0xa745db840681cb04140ba83030a3e05dc0df869701ca2a7c5cb40e582ea04140818bab09b205cc07286d70d6e147c18181bf0d2e178434a89f5172a0964231852d0c6e05e40ba88a712b60f3c0b485290a3e159c31e87f30f7e12c425789511e7225520dfc17902ea041408188a71756256c1e781fd02e6039436b86b7037e13645ca86a702d20c1433584b318220b945cb825908c61d943df867b0fe618f2172c17902ea229c5ce8aef004a008c4a78565126503960ba8105020614a418680e50ba6256a072c1bf020a040c28b817505f61acc358860f01ca2e5c2d384b312be197c17245a7820a2e540bc81750206229c1e784d902d22442072c51705f61acc0bc81750206229c1e781fd0d7a13645ca817302d20c0c28f817713162ebc4a480e512ae030c1258b1908ae18fc34b8b1d1e7a0c12172c175108e0c0c28f84b3095e257c4aa85f30d2d06fe0bc8175020a040c4538b9502e60b94165814702860b1c16286d7128225245d5898b12b62e5c1e7812f0046065c4994105820a14a418681bf0ba629a20dfc177020a241c0df8a6b08c60964367817512b205e446d8173134e05a4181851f061a07f41e7814b0b4e1a5434b8745044e0a741508a3113d207cc0118bbf13a51d1643a8173134e05d416586790dad089e0fe82f30dbe282c201814101dd052e0fe846304b20a94113814b028a0bcc50580ee844f0a9426083cf03fa118c12c876502860a2a0dfc6cf020a05dc483817512b205e446d8173134e1a9c292830902d20c0c28f8bad044e0954125825113a629145188561131629a436b83cf09c61d1434b86490aca169c3078a5b098211840df474582ee241c0ba895902e6269c0b485e10bfa17ec53385a7097611744f746cf820a21d40b989a70d4e05d4181851f0d6e1ae456686d70b4e197c3674227820a2f645d6822702ee241c0bc88db02d20bcc36f897114b627144e980230abe1d1453449c5820a2f645d6822713892f660b989a702ea0b2c16286d7131629125d6c175020a25640b989a70606147c14e82a514622eb42d349c582ee241c0bc88db02d20bcc4b8856514b525c65058461176d089e0bc88db03f207f44e9856114d10416353817902e605a40ba8903044e040414b88c7020a13ec28284ff08ba115c2308463137e27044d889c512e22ebc36b87ab17a21dc40fc81fd12fa158c4e14bd182e609542b2897c8f5714941848173102e203c351860f0c9217842fc87aa975f145c17d86250d6525c60b9817505760b044cc881593161b5a082c173044e04040bc88c7120604144be802303f209545d589c3079e07ca171c25512e104160b98227020205e446389030d4e05a40ba83030a3e2ebc08282e3049609641288999138a26542b089c3079e262c36b86a10c1e18a44e084dd0d4620543df8b87175b17ec34b46a182e605d4080898b0dae05e446383cf052e14940b487271f522e1c4e3866b0bc2309c340880b101a1e0c3df86a11519262e28b82fb0c4f189c3594105844e04040b98105057a0aec4c5819713312ea633c8696820b089c080817902e6231c294830d020a07f45d64105844e04045d7817902e6231c14b890302d21da43838bb7136204142b289c48f571a044e34105844e04040b98ba9132a240c0bc88c702d22ebc14b87690e0e0bcc5db89b10ac6270c38e87710f56203c08283030a3e2f4434b85e10c0226fc25d8406975305a41138101175e0a5c3b4870712062ea4079440781e604c4203801f00423efa5e8c227052e0404353817302ea0c0c1868b87138e1bfc34085e50af2265407d8bbf8312075a5dbc02501e52ebe0b986bd0d76270c2b089c4975305cc11381010a520c345d486bd175b174c4e14ba9844e05cc080890302f2231c01289b104320a5c0b481750a52147c179871d026205fc4b98f39137d25ce0ba817707ee02e211cc42907d5089e0ba83030a3e05dc11c89730d2e089c54fc5fb0bf202e24b8c02303f22a7c079422782ea08e44b9890312e20964231822697431844351422782ea25c435d851f06061a5c2f0817312520afc0bc88b102d214a4186853d0c7a174c3fa896f03fa1dc414a82931276089c4a346798a2e0bec32f87a70d6508e60b9817512520afc0bc88b1120614a414c823912e209642318679174219cc335846304b21ae428b816905f61dc43fa863b0c1e1aca33cc17502e61a9c28b82fb18222ea435786d702e605d449484e30d7205e44588169175625bc0fe83cf0ee21d943fa86790c792eae294830d0ba52ea635c817502f222c40b485290c1e18ec3fa8771174307d40fe893b20ba25ba11cc673120608e43358ba0974f17f44b54ba18d4e05d40bc88b1173a2bbc012802312c6159449a4b9d82f205dc5ce856500692e760bc8177006d08e628b82fb0d660a6435c817302ea24a415f81791162240c0b48529061a183c313894b0186092c2e9896f03fa09e4504875b04711a9e28b82fb0c961ac43534b9982f205cc46081fd13512e5e0b981751356040c4ae430582e605d41824b9582e605d40bb88f5020624025c7c971020227125c3c1010982271a481c17302ea05dc481810111fd244635d825908c64002353c51f0606192c34a817902e605d429486d71706276446d8b870d4e07d40fe891120ba29a2353c17512b2147c181864b0d2a29b426082a502e6)) (q (ReplayFast.packedGroup 6 0x1bc46788d111460e1c15f84d9020e12d414b812d0c9615fe38a87db0f5e0554249857b8af22d12083c1790606147c34a8b4f0ca2234a039c0e502e605d4092808d020e2cdc1c38b3f02f205d4181830d00960e3c595806f038e075c034854d009a0cdc578807503821ce43be8b27009a2bc403b807300ea0d642a6836716620d3420f8aa1034e033482f410782e605d409280e5167e05e4294851f020e071c0e58b2300de3ed40d38190820f03940b98175024a02340bc8b370af6041a2bbc1550e423e4409644078a2e0bec358430b8a7a18fc2b342c38a7a18fc2b441058a9e2d32046c105011a16fc2bf817302ea0494072865d0cbe147c18186970b822cfc28b817902ea14a417d86b30a7a18fc2b3830b0586071c0e58b230fe22a14037430b966e2cfc1c78b5316550b0e5a28b370a5215e4578804d156a2b541b38ffc820b041416182970afe05cc0ba812501ca2cfc0bc8b45166e101c18585770af2041e578804d156a0e940838a328af30eac0f08a328617145c0bc81730a52271c46584b5061601c41d583b91375101e14b817902e60c3417d85790376271c465898d096a16b2172c25908c6400a161c10502e6269c25a81791182217c04685bf0afe05d409280e5167e145c17d8b450d660b0c32f8b37135a0a942bb8579111a0eac18542c38bb60c0c28f82e4811b16fc2bf80e502e605d409283030a3e27d43358b45058626bc2d9808d130d0b0e0b98175024a03942bf810502f20c3417d82970bee12d416188cd080e16b60f480710615101e0b98303061a263c0dd8985208e075a161c5ad1689023618682fb03d2101c18682fb03d2147c18186970a2e14a41da808d05862b522fbcb4502e616b44e445bf81ca05cc0ba81250a2e0bec5a785bf0d6217ce2f986510c9e27222f9cb07134d16fe0b98175024a03945a7851f06061a5428b82fb138e26b432986b1139d15fe072817302ea049418185290a3e0c342bf8695169e174c4d489c30ca2272a2bfc17302ea04940728b3f090215fc34c85f703b22d142f985bf0fa21f4c7a286db15562cdc51f83808bef12040b9851702f214a418685d3137217dc1dc457f890203940b98175024a145c0bc8529061a19ac2e9867313722aac1dc857f0bef0134048457f966e2cfc0bc8175011a15fc1c380688aff0e042bf87868be714a418685d302e60c0c28f88671752272a240c3a501ca05cc0ba8125168a2cdc1d58af1080f013455a410582e605d4294830d020a174c495410582e605d409280e5167e2d14082892f0aee15e44908915166e017420383a507562ad457844078a2e05e40b981750a52248c51983b9020f0764048410582e605d409280e5168a2104181851f0d2a1a5c33c85ad126103960838175020a0394087817902e604244508bab12560f3c0fe86bd02ee23bc35383030a52147c2038697125e12cc14c84810dae19ac1608c110aee24842f9845d08c2249479c891e8be705cc0bb817511de14940b486e10eca204412582590d46246c496860f1f5112060ba810501ca043c0b981090902246428f83030d2e24bc14c84b3020e05e44508bab12560f3c0fe86bd02ee23bc3538169061a169c3b587ad20561b8c341857901f6075c0c480a10046244a240c0e502e60414087810902ea147c1818697125e0a64259810702f222845d5892b079e07f435e817711de145c0b482fb04a21204359860f0b4e1db43b28fe305761cec48d898b1259169e0ba817302ee23bc22b8463124e2ebc4964481820a0394087817302ea042428f83030d2e2eac49586a70dae19ac2d68c1e880f041c0ba810501ca043c0bc8173021222845d5892b079e07f435e817711de1a9c0b485e1080e24bc25982990d0220343df845d08ae118c4928927125a17f45d789190dae09443c244078bc2041c0ba810501ca043c0bc8173021222845d5892b079e1af40bb88ef02d2101c2fd8601125a249412c8463095e416c3b64407820e05d408280e5021e05e40b9810911422eac49581fd0d7a05dc47786a702d20c3417d89190526094420386d705820bcc3b886df102e1a942d9891703d201c4201440782ea05cc28f83030d2a175c0bc88a1079e21040bb88ef0a2e05a417d86b30cbe183c29c85f30bee249449684af1221041e08280e5021e05d40b981090a2e0bec26984d7090a120426a89270dae101c49140e582f205cc294830d01ca230408383cf0ba626a2083c529061a174c0828b95020e2e5c231816902e605d4072891d096a169c33d86d709ae1efc3ef8179118226a42d68a8c8cf704145ca8107172e05cc0ba80e5123a12d428b816905f619ec359860f12211b2638580f28cf704140b980e509a6121424084d5134a268428b82fb080f1acc28b8529076a10f45f242e58f4e1a5c33741078b4e05cc072810502ea0b94203810709a6135c4d28baf0dad169e0b980e510be1a9c0ba83030a3e1adc35c8acd0dae2ea44d6440782e603940828b9508c226742af8b9902e60b940bc88c10aca25ec011825501421be439981a285cb05cc0bc88c1037f0f3c1e689a90abe2672083c10502e605d4072891d096a05a43df876b0a1a20347c88fdd0e1604140b9817501ca247408384b5172a1a9c181851f037e178434b86c9060906fe0b98179118205d448e83030a3e2a644d686970bf217ec4d1899104a2) (ReplayFast.packedGroup 6 0x138c3d6418981fe003c2ca859f14d2297425f81890e3602ca0c4c17911b60f3c0fe800f0aea145c29486e30f2a1e0c20183930b8e01c41d581818772298207fc07302e6269c07f817911b605dc483800f05d20a8414e82a513d228c4536859514d20624011818113a6178450d418982f2236c1e7800f0aea028436f9074830327a4007858d146205e446d8177120e21d401180250042007c4e98a5b0daa062439781810df617d45b642e58d0a0f242c742c583fa0f3c37242a382ea05e4458895900e6003c0fa81fd127616540aa426f8b262762112c3cf0f8e28920bdc073044a003c5b085e10aea05cc0ba8177080e1b5c54f817302ea247416584d902f2229c5ca8177060a2764259867d1006202c40887830d46183c512895b0ac2157c0bd8932844b003c5b085e100e615d40bc817302ea05dc084810f114223bc20386d70ca6135c1608225125e0a6433f8803101620443c186a30c1e289449585610abe05ec489422582ee05d454f421f82e605d4039800f16c2101c36b8929057e240c2f0816904e62e0c13e85fb128e09447f98fd5044905560b9817512de04044e1402782e605d4039851705f61abc36b890302f205dc2b0855f007a087c0aa8023004e238210fc17302ea24d4080897c831b18fc0c641cd804602820c6c17911b605dc48385610abe274c0bdc03d004605565778aed0d362b9a072c07301ca29aa096c07302e605d4187412585821a8a083c101128d03960b98175171d0306039817302ea29144cb8103129101ce00780730ae603042ed866f020a05e40ba800501c904162ed8fba81d708843d183e681cb019c2cf8068812f05cc0bb80e08123003c2b9866f0ce202362b985991585020632e8b5280e702340b98175024a2d3c28b83030a3e0bec358808100e61a4c04880c1012e0bf432980e4812f2d1428b830902f205cc1818529061a0bec0f08af1012e2cdc1da84891672177421e83f481cb0bf43288a2c818305cc0ba8125156502460b98175024a2d14082817302ea04945a48b45158a05a40bb860f164e09ec17e890714da29bc16481ef0b6619dc534819b05ca1584535408d8606147c20380730d2605cc0ba8125169e02340b98175024a2c9c13d8b4903b214941848b4d0c92024453a8a730182179439e8f530c2e0842048c17302ea04940488b4c811b05cc0ba8125169e2c9c13d840700e62d24181851f0d2602040ec830d05f605dc3078b4503d201c404680e509ae193434f895f121226b40aa84b501821c84391873d1f221d747a980eb0422087c09640eb8186092c11d40e582ee242c072890515a6008c0d389d481cb2c9c5a4830906060a8c59140c195560712046c40714de05cc0ba8125169e0c0c28f869900e61a4c0c6817302ea04945a489a712b229b416584e3098219dc2bb407382e605d40928b4f00e602342ea8b27169a09ec53780918d362d12046c073001e150c0608875012214e42c38589011a27a2060c17302ea04945a7817302ea04940c6409182e605d40928a6f14d22cdc5a285b30b623df2039c17302ea04945a7817302ea04941848303061a0bec039408d838e05e40ba806e810302040b98175024a09bc5a7408182e605d40928b4f061205e4181851f061a0bec2bf869300e72cdc24483391671003e294817502f2003c0e38067009a145c24083b902ea003c0e3817902e604940728b3f00ce00fc59b806f070e0e043c486ef009a2bc40e68073011a05dc47388d91156226c26c82bf037612d4096871501021f6c0608152801f01cc046817302ea04940728b3f158a05e40b48303061a05dc08381d701220e1c564804d166e2bc41c58391071e2cac2a6800f1162227446d8297057e0b1409688e70e2a3e4427083a90fb61dac598815310fa03ac569400f860601cc28b81790a3e0bec007864b0d2a1ac42bf400f81ca05cc0ba812506060c3408381d701220e1c5648b3706fe2cfc1c78b2b0fee0fdc1c8838b007e05ec039808d158a05e40bb82c51156226c00788d8858b02441c38ac9009a145c29483b8801f0afc26c8297025a1f0438a871b08ae1f6c3d7815309220304075800f1f31024603980e502e605d409281790122235c47188a90b5a2cda048c30300e603940b98175024a05e428f80910d2a2d3c16284070aff15fc328864d11bd15fe46e865311d915ee294851f062a0e8a162c0e502e605d40928b4f00e609be0bc88db031b09ec593409182e605d40928aab031a041c02e817302ea04940728b371e961e4436d81c1168a07640bc81730af20244578418d80e605cc0ba812501ca02340c68aab02f205d44538b3f03861cdc3e4826f054a1612137c17902ea229c25a8177112e1364593876f058a030c551418d811a1364325807301ca05cc0ba812502f205dc15f818d111e12d414b857f02590636072817302ea049459b8303061a01cc072817302ea049418481790a52147c17d83a30b5a09bc0c684b3095e11e445a88ad1672104434b426f84de2c9a0c6c5ad011a136404682bf00e603940b98175024a2cfc562851702f205a4294830d05f615ec3ed85d3168a22cc2bc818d0b8617145c288b70dc2229435984570c5622ba2bdc0e502e605d4092857b011916b604682bf09b203940b98175024a12d414b812d0e2a1f6c2bdc57b02a9041e03980e502e605d4092808d02f2))) (q (q (ReplayFast.packedGroup 6 0x2b3414982f2825f05d40bc80271162052c0b9892902ee23fc18482fb025e02fc0618147848e252a062c17502f2009c458814b013e1bd440886df12b205cc49482bf02ee23fc039860f028e039409780c3018a05144a5896d0d4618ac36b4147812205d4013895902e624a415f8851001e05a40bf818905e60a54149893b128e16342cd81470c4214e20c4c175004e25644288073001e05cc35e86b7159a055436b85730cba164429c417f82ee05d401388ff049609444a589471316051a048c14b02ea009c4ac807302e624a408582bf02f222c4096818909f212f425c817f12d603fc04886d70cd6063414e809f0dea07344088988853b05dc0ba88ff02f222c40128021003e258c7df8227865a2eca0e6c0ff02ea009c4ac812d05321ae40b98929057e05dc47f800f0aea149418481690dee1b7c81582f30cfe09642f0864901c906360b98175004e0276494817911620c3417d807100ea07a44a1409182ea05cc039812d031212f40bf802710a2145c17d809d12d2279c35885db012102760ba8027025a06240b984f912b20a6435c814b12520afc0bb88ff02f222c40b48077170a252c4c580e504b202720c4c12d031203fe325851705f605cc0ba8073025a009c07f8958831305d4013895905321ae40a5817312520afc0bb88ff00e6003c2ba8525061205a43418803101a203c408877104960964128894b01ca251c4c586d709c61a8c3df860f08ba2e9c324414b82ea009c4ac817312520afc0bb88ff02f222c4039800f0aea05a4284850107920f3c0bf81550b2e164c096893d02961a0c407877104aa096449a81818ac203920a5c0730a2e05cc0ba82fb0c9603fe32780ef8d621b5a013c07301de03fc0a58277004d052e0bc817300e603bc080800f02ea1af435c8155138e164c2ca806e81ff05e40b9807301de0404463800f0a2e05d417d81f503fa03ec0aa85890b2a03fc35886b30263176c33740ff82f205cc03980ef0202231c0fe8155001e05d40fa80fb0b2e26cc2ca8b87025a0a5c2ba85f30dfe203438e8130804f05cc03980ef02020a5c481816902ea0c0c28f802709f613fc22b845d08c611844e089bf01ca26c45d78bd10dae1dc43d5864b170617e4349402782e601cc07781011206003c2ba817501fe092c12c8251133203944ca898b0dae051c0968b870cd62e0c37f880d100620440a584dd138218a401386a102a9052e0bc817300e603bc08088c702d21efc1e786a302aa183c0134147801e1494181851f0e4e17ec5b3869281ff05e40b9807301de040446382971206003c2ba816902ea1b1c7f982f30f0625c407f82e3028e052c3b28b87097e05fc2c982c502a9052e03980ef020205cc4be89b1001e15d40a585c70ac605520a5c07102e601cc07781010a2e14a41d783b9136d051e0b480ef052e3fcc07f817902e601cc080809d118d03fe0bc817300e603bc08088c7052e003c2ba817507920f3c0bf81550b261d0409640ef80e6003c0bc817302d205d40bb89a7120e236c07f80ef0302062407286bb08c6051c5b084070dae0b2c113818d14d1027636386e30139051e0bb89070312039423186bb030203fc0bc88db02e6269c43a8073001e05a40ba83030a3e0734534814b03fa0f3c1138a6d0596051c0a186930dae04bc2b9865d004600944e986fb14b507360b989a710ea01cc007851702ea0bec0e682cb0dae07ce35881050d6507360bb890703120394231818101de03fc0bc88db001e05a40c6c6bb0aea1f0c31e8a6d0fea16543b881f513d106260c080ef01fe05e446d8177120e01cc007857502d22f640c48acb058a29a42b0855f13a600f40118aea831301cc5ec818101de03fc0bc88db02ee241c0b989a7001e15d40b4817516c2101c36b86b7031229a40fe82270ee213fc22e880f14ce1a142fc8a6c831305cc0ba8073001e2d84203818d0dad060607780ff02ee241c007857505de096412880e5146206042fd87c5025906060bb890704b2039412580c104aa274c1758875001e1494181851f0ac2188c5348693039a04b2077c177120e21d400785250606147c2f0818914da1a4c077824b04b2030431180e481df05e446d818113d207d407f8177120e01cc0b480ef0a0a13fc231850301ca1c745ec82f281df003c181851f0bc2062453686930ae605e446d818113d207d40bb890710ea01cc292817302ea17fc52d80ef0a0212fc25d81f302fe299c011832d13a610742ef86fa81df05e446d8177120e06044f485ff14b607d407f8173134e01cc0b485030c321c6438e80230e0e274c07785650286039435d82f2831305e446d818113d207d40bb890702e6269c03984c10312039423182590f6a050c360418982f2236c0c089e903ea073453486b901fe05dc483807302d22f642b0855f13a6296c12a897105e5060607f817911b605dc4838173134e01cc0078189025a1ae4260818105d607e40fe89d314d215842cb80e514ba118c1e480b30e8e1c640a2870701dd06060c4812d02f2236c0b989a7001e145c29481cd14d2165c52e83c9053a1b8c04e807100ee060214ec17911b6003c0c4812d039a29a42cb8a5d01fe1c6c09841cd89821ae407f817911b605dc4838173134e01cc007857502d205d40a583cf01ca2f6451287df0fc21e0c36f8771039a092c4e980c10aca262c52d86d708c2) (ReplayFast.packedGroup 6 0x12c4257847d12a23efc1138954813f009c039817302ea24740bc88a7172a003c03a8b61080e1b5c16584d90bc200f412c84630d7605a404f80e50fe61fd43df877107920f3c4a8895b0b2e164c49e40e588c603063088a7c813f05d40bc88a700e6009c5ca8077004a253c011893303fa158c4ad407782e605d4039800f00ea2d8420386d7004e247426c8179114e178401e8b9504b2118c35d857502d201dc04f895b01820ba40fa89370b2e16544a882e5060903060ba8169172a05e44538173123a136404f895b059603941e480c104de254204fc1fd079e039203bc073001e01d45b0802708fa11ec19c8c0880eb05e40ba802700e601dc08188a7021a2e5400783030a3e03bc25984b1095e11ec182895112aa1a4c2c58075004603c44994075801e01cc0138077020605d40bc88a701da256c2ba809f00e201d4062894081e305d44a8884702f2229c0128021003e253c7df86fb065a177c5cf409f82f205d445383cf03fa027c36f907681df05e40ba802700e601dc08188a701da256c26c803d172a118c35d800f0aea05a411240ed82ea009c03980770206136401e8b9508c61aec0078169024a03b449980f10a1a1c2c0bc8175114e2e5412c846301e6009407740f1804e01cc03b810302ea03b44998179114e0f34077c563129d03b60078073004e040c092817902ea229c26c803d172a096423186bb0a2e05cc0b482fb01da0f244a88593060a03c4325864d01dd03c6081817502f2229c0b48b9509b2049407683c912a2164c1828597127a008c0fc857501821a0c0a188090e0e03c2092c175096612c4182859312a103b601181f901cb0394286818b013d03060bc8175114e15d40b48501079225442cb8593127a0c143b8880f0d0501de01e8073004e2e5412c8463001e05e40b981751182247425a807712f6008c07680c107920f3c4cf89a901ff165c49f80fa81db05cc03b897b02f2230401e802700e6003c28b82fb01da0f241e7899f13521acc35885870b2604c2076cb9502e605e4460802302ea247425a885f04b2118c35d857502d20c0c28f86c9101e143424386ff060a1a4c32e8fba80ef009c0b98175123a12d40bc88c1007a01cc5ca825908c61aec007857502d201dc36b84d7014202444ce40c180e6009c0b981750dae030426b891d096a00f45ca84630d76003c2ba85250a2e0c240b483030a3e0bec0bb87bf101a1bfc18286930ae62d9c33885df051602fc123844d16e50306181851f0c961a4c4ec409182e605e446081690ac60242050c025079a0276364850c80ef05cc42f8077001d024611289a880ef145c17d81f2807b009c039800f0aea05e40b9816902ea05dc01e8103096a04244608901135601dc2b28561133a06fc4d484610d7a28943ef89710f7e092c26b8815018101de0138073007a040c0b9810912f601cc013803d021205dc0b98103120205e4460802303f226ac0078575037e02840b98179118206fc0bb8901004607e412a86f90dbe1c1c3ef85cb1352157c096899c807b009c039800f0aea05e40ba80ff013a02440928b95114e00f403b83cf079a256c2af894e80ef05e40ba88a71266008c0fc812f013d00f60bc8175114e24cc011825502e624742ba8071028201dc4a9803d12b628943ef8a0b01d900f628b81790a5205dc2af803d07762b3c0a3c44706a904be0bc8175114e24cc01181f904aa1be436f87070fbe172c4ad855f129e04b623080f2824b009c04e860f00e605e40b9817502ee043c45088ef025a244c12a81f900460494495855f007a247c573812f0e6a068a097c17502f205cc45083cd02ee23bc23085170a521b7c3b1809f06c201c419e83ad0776248a092c17302ee05d40398027021e23bc0bc88a10046003c2ba8a250faa1f7c408812f0b4e1b5c3298124825f282c12a80f2812301cc01380ff001e15d40488565028e05e40ba8b95114e256c097894e828f009c039800f0aea05e40b9817502ee043c45088ef1256247c097c1fd079e289401287df0dbe0282096c02700e605cc0ba84d709a61b5c5d7892681ff05cc0ba8b97021e24b204ec0270a4a0c240bd8648812305d4048856112b90246013807302e605d408785611259009e039817902ea009c4ac88b1012207e40fe893502aa0604013809100e605d44ac8179116207f40aa809d03f224d40f7894305d605cc494817711fe118c07f80f10186065c4a540ff804e0244151812d02ea05e445881f51276003c039895903fa05542cb8965097a0ba42ba8705205603fc34140e5828205244cd80f0813b05d40bc88b103f224d40bb88ff004a158c4b1409182e605d4013809d0121031618682fb03d102460488175004e2564039817312520afc0bb88ff02d20c0c28f80c50c9609cc34985e1080e1b5c35b821f01ca118c12c905b0ed103160ba802712b201cc138817702ea009c47f809102f222c40628023126a00944b1856501ca096435d895902e624a415f8851001e05a417987690e4a3f8c0978573028e197437d4147801e05d4013895902e624a415f817711fe01cc184816905f61b5c5b384e302ae2e1405f8146825f05dc0ba802711fe24d44b1856501ca096423183030a3e1a4c2f0863c818b02440a58175004e25640b98929057e05e4458800f0a4a0c240b4809f0dbe031409780e50c9205fc3938b61128e)) (q (ReplayFast.packedGroup 6 0xf24397818b0312291c11b843488fb08c41e481a103360b5454581e8879300341e4818b079511c6238854f08f911860bb846088fb343c1108d4e88e335541108d1288c305d405a4393869e0e4c23044638a5e0fc41ab83d307ea103c51c84e70a2a0c4c0bb80b488c30d3c7c7856e88bb10bc1b78354886b352c81e8d3888630aa403743cf9a02153c67e42738a7609ca1ddc20303d109ce139800d077634ac6a482fd8a62001c01f82fd1a6d0eee13b8273001a0eec18783cd079e0884203c1cb204640f21ddc531000e00fc2978583072206740cf81ab0ab606c4318862f088210c416e8fa30d8a02d40ba829087230034118843504420e442f883bb001a0ca410984070ea6349c1a286d4886b341c68682fd1a111076187800d0a62001c01f83cf207a1dd479581cb0385101e006821314a21d4c2be81f0880704e414843cf9a46154c69c43cd9a0e154c68943c9801a0f1e0c28f670e590eee560877a875f154468743ad85ba1ac21c9c2050add0e463f387e9148e1d54474821303150e2e0ea81d105210c3e69385531a950c260ec874285fb0e3c81e8b650eea0d2481b42e38d3218ba13bc2e30a760bf413b8d311a8234f4685822105390c163988755057d0bf613b800d0a620bf469b8ff719d6122c51e83e906b2285a14ec00d207a0e3c3bd829d07950bf613b85310a763fdc17e877b0eee1d547b183e907ce107c1aa855d033a08c45a88d090916337a17ec00d11d20ca40c5835906aa0d4c20f83a501d634cc54a8ce685df088415f42eb833a156c318429d8eaa0a72171c2e31a4a154469f42e385c609da174c48b04f23da2171c00d0a6214ec1718d231a4e0e3c81e87750f162b947fb803f19c60b96245838285c714ec006853105c634dc6a4903d0eee3d8c1f4848b1fee33aa171c00d0a7614c47fb82a504420b2e12c82c58e5e0b063a982bf853a0612152cd090316343466f8a4d068e29ea151c7771ec6284a075c221001a0f9c075879b1eb23cfc0c3857d11d109665238f6504b10a760d0849b04250a565948184851715446a7427799ee33e42988ff719ba122c02483e90f3e1e2c1c1838f0a7633ea0a3c147048a2d1a139ccf504e3154467e426f8f4a1dec12cc3e706860ca212accff07fa33e2128cd4f07fa34fa125c36f086a0d52113c72f0309089620e84710169087e0fc87a50f9507f607b803a83f3012436c41f7891629fa0fac6150bdd00ae074802a83e7130c18941f1948e23a20f7cf590e963d5a0e6c37106a906fe24580491ea106360e38f48831734241c78d0c831333441c78cd4830309ec0bd417f808e09e47928f5682f7072c5b58a4e82ab107c11886370c61052e13c8f5682930e1c4744131844204be13e848d1ed104b60e58d3c824b3e8c23a846d06a103fe00d842916e2235207dc7a107d103ce023880681e31af411240ef859a091a076c04512e9039602186f28183013c2d740a1878e07da04fc5d91f89007e0f8801e813b152420d8fee81231504487408d89821bfa010c547004101de2798a8880eb0b7c27b4073920a283a01ec46b0f2d009e2a286b4804b12ac28784a8804709140cf402183a6064200fc5b50b91003e28b817302ea0bec007807300461b5c00f86b10d6615cc098401f82e605d403980230dae009c00f810f0212003c0128021090a13f427c803d02ee23bc12c81791142210435d857502d2101c2b9865d011a14e4490859b01f60e4c3cc827700e900963258406804301cc00f827702e605d403980230dae00f4013801f021205dc08788ef08c6210435d800f0a2e0bec012807701f60a5401084b3096224bc490808d0d610086407857502e605a40ba850d0d060084497407782ea05e40b988a102d201dc28683c9079e24842cb892a80ef05cc0ba8076804b00f40398027003e04240b9817702ea043c477825902f2228435d800f02d201d407d802500ef12cc258892f0b3e2482012c07302ea05cc013801f021e05a401e86bb021205e4450817711de096403a80fb00461b5c420800f0a2e0bec012892f0b1a166c56186b080eb0a540fa8770804b00f40398027003e04240b9817702ea043c477825908c605e445086bb001e15d40b482990d061dc440681fd03ea1efc49580fb0792165c4904023807a01cc013801f021205cc0bb8175021e23bc12c846302f2228435d800f0aea05a432984d70582008c49784b305321a0c406880f0f7e1dc41e483cf03ea2484495859701f5008e00f82c1004e00f4039810902e605dc0ba810f11de09640bc88a10d76003c2ba8169004612c449085930b3e24ac07d82950589008e0078073004e007c084810f00420b0426b8653007a05cc0bb817511de118c35d81690dc220445d0402182ea05e40b988a107920f3c49085931255007e01e86bb004e01cc007817902e605a40ba8b9508c6096403a8b61003e040c25a88c1080e1b5c26b80a1004e05cc0ba8073001e01d45b0801f0206101c36b84d702f2230425a85e1007a2e5423186bb02d200841e487bf0fe60302010c02700e6007c081817302ea003c03a8b61080e1b5c26b84b5007a2e5412c84630d7615d44cf802101fe05cc0bc88c102d226a41e7809c804305cc4ce81791182118c35d8023012225ea00fc00f00ea2d840398027172a05e40b98175114e24740868077004a008400f894f013e) (ReplayFast.packedGroup 6 0x3d2a34bc6730432182a349c3ab0c9d172e2a085ca8d0b321433fc54f190119ee689854f1a1d19e616e89ea8cef0ff4174467584f2122c52b841f06ae0e943f1906713ad155e13c80470aad0f2611e83c88aaf1b6c3aa85568ce309e42ab425980960962314c04b0c5103960a0827901c9051e1cc8146825b04b42a3465d83960702329c7310eaa0bba328c43d0399193e0f086f0825b0e3c096463d83c207121d9c44307660d5a315c3ab1dbd18a67a587130231033e06782128aff15fc10b40db81b60caa1f0c48b07c117ee24580490db20f863d287910f96107c1f0412b87fa17ea05cc21902560f9405c80e901a5188e29d8ed28c4314ec72145158396145230cc013185918360518068807b00f40e646018e921c6a2ffc119019a085a2fec70f023117ee3f685f98f4a1dec1c845f78a9e37222fac017083117ce29e8ed68b9714f472345c9839613fa2e3c0170fd9171616c89ea86df0dbc21983548b8701242458f4285cb012417245c1871e16522dfc049075214045ac45b38a7a3c1a1a3c7cb068e0e122d8c1cb0b5f09e427f87511ead16b62a88eb28b4f09ec0e2458d8a8216322cfc5410a7a371a27fc04709fd06f60de82148b37011c13c840a8b3314ec29e8f008b2b01242458f9d065f0ff419745938aa23c1a2c8c5511b89163629e8e50868b0ff41a2434b8aa239b21a2c34b068a28622c4c2210589161e0ec89808aff046438887528aef15446f2455d8aa2381a2adc5511d1913de33984f68aaf095c0e2454783961cbc39f8515946a3cda286c1d90045142600c87168a0b37ac13c8e708a0730943a645018032106227fc279038513f60d88462896b09e4259c1b1033a32d40cd449b947623a2075c3fd01d500de01b8485806a0d640d087ee82171e747af87010216035a231c2450339113e2a88d1c886b06c424d441d8eaa2002203c7a507d1089e793822687bb006c214821e87430d6c1fe82a385460ca21c9c48b009203ea192c50f0a360ed2158c5511d790a562a88f1a84e71544763418980361e8450940dba0b21dd2036c27301b614ec036414787420c4a036c06d0a5e13ec158814707ee0fc421f803d03030a7405b414780da13ec18182f504c608642988ff7031200340a383250302091c14a43258a5e405421f83950bc60fc412ac4e720e1051e2988ff7020e14bc21e8147039a0fd41e9860d0a5628aa0c4ccfb19ba33dc6788279071e08543a98a471e8a0c9452a87a880db14ec10c8255001a2b9401f806d096a062c259838f030e1cbc096ca471e8a3f3c4ee406d95ca013c01f8255001a08641ee806d06aa0d5c1ac83a506521dd43c58381070a06241c7848b19cd01b610c825515ca013c1ee841f001a01b40968329207a06241ac8a3d19cd00f654781b10336067401e839287bb00346988d330396061c39783cd948e3d941c8d0490651095667d825519f233dc1c78ae5009e3374187c48b15523d2a17ec43f06a90a9609980b684b30e3c807418b9a6e0ff469841899a7a0e3c69841818e5a3d4c3978a47001a23a421a8189165a062a096c00d11d201b63bd87770e623d8c0c383e70259019e03383dd00d9052e15781d681b709cc29d814b0a5e09641fb83f308ee2b9401f80db19ea349c691817b801a072c1c7814d94863d2a06dcae504c6013c0a5852f04b20fdc1f883f309ca08642a8855319fa003406d822f056202dc2278773079a0c3c0bd8cec81b7052c297825907ee0fcc572804f0aa233f40068263007e0fc4272841f043214c40d880a9033606748348231045e0c0c15882af054e02dc074907301b60c4c2958675029a339c677818119bd0536006846319aa06240e5814c853b09942368fa284b314ec12c427182ea05e40334259843209642a88d4f0aa62b9401f804f04e20a741e68ced04f2107214ec3910909094600d86d48297094429d82190296096667a8d231a4e0034203414b843214c41388ff70296342c69e829d1a61052e006825902960bf212ccd331a1a0ba4673414b801a0a9412c829d0ea6052c67244fb84c608ba27cca1300160d6c50b44f7830e16143dd872a89bb3d741f342f786b607ea139c2730a760bda254c2790eaa2dc4067821687c32a6c53f42f792e60fdc297852d179212a409e83f107e602f405d846d09ca04ec189869707c210f421f80a9094e3e8c1e782f709b31d9c33443e1827a11b427283e1062512fe2a88ce887c314c400380a900a6016c22780db033a155c2ae83b707c1113e236844f0b063e8a254c255097e12a226bc35b1f7d12fe1fb80bd096a2f24298800700b2016c25984bf1a8234dc675848b071e09e47a344bf87fa0884698838f13c512ce0e584b484a312cc2a88250896b34f41fe8d48896734ac1fe8d248957011c13c81cb14be08c43b744a99a160ff4688417b84f205ea248c2a9079d0c1e17c830703562842054c1b10152121e1bc8038890b14bc0ce819f0356156c0f4848185ba18ba23ec2cd052111c60cf8ac703350f2e0d8819c82130b341e541078a5e11c2081c103020e24640848994820f043c0834103928a28c4081899088e310bc51c83f088c7006c589440f847a277c0ce43cf9f660a1c1e5c2cf033d0f260d6819c84ef01a415a806a84e709dc139853b079104f6207813d01790f26231843f087a0f3c006847108fa06740d081850796))))) (q (q (q (q (ReplayFast.packedGroup 6 0x391c77a8ca104fa06dc0c88021038e174c77443098166122c024800d0cee032c29e85d506160fdc2168219021a09e42ff8215194a1d3c0d883090335043629e810c8617122c02483e9046709e43cc8a5683d7088417440cb9dea09f42ff8ca1036206741188967042e1d4c38880cb0da9043613e8424816702cc2ed81eb062e08cc7dd810d0a8214f401e858d18d60ff4005801316e217e2086c3170bb63eec119810d0016001c8278c6b009a1b3a086c3170bb61f5c7dd823306160a6c2028c6b008e09e400987410db21d4c3d2810d0429101631f9047034e0244161836b20d90c2e02382791fc239441fe85570bf10b8e36c82c9807e001a119c3170bb600347dd8653059214f411942c98ca6160c1b783170bb63eec00687d7046618fc14d82c907ee1ed432f86610d161a24331862d0c5e003c221824306260a442e8836b06150b2600685f909562dc40098ca885372a3c1b886e6846712ac78041eb83d615042f986230b6238fa0f5c1eb1c7e01cc64c800b0026011c13c86cd1e563cb40ec904683d702cc05f83e3001a07ac76b84ab1da61a1c0ef83f70f69077e2b981de83d7003413c83fd04423d5c0bf87530e96004c52387b919320ca42f781b10c6d05561fe82210bde0f9c0aa821283bf18fc29e85db0d0e1ed43ef8219031608c431786310d52119c225418b801a084c5288753038e291c0a485a881d703ac0a1c63f0baa09f42468a79025e1e7c3d282190ff61d543ef82170ce608c4171865681d70fdc21240b3828602cc29d853d0a823b6c7878e551e0a03ac20f852f06aa15642e24143816615040a185b30e2e393a0a1c0b30a7614f42a08143007a062c1fe85990b1a011c00686f90a8d062e08a86de828738fc38b8ed68167062c785818b04fa1234307814307ee0ff4212827d091a305c60a80b30e7e1d4c3ff87b7080a3cb410a82170cb607ac14d82c904661da20c5c1df07ee0ff40c58edb17ee3c3c18b85d50c7e201421687b50b061d241598243052206ac0cd82050585062e0ef83fd07ee0f8c246827d084a3b5c5f88317000e1a940268e510dbe062c006841f1536193a212c5d5085a1ed410c8673042a107620e865883bf1f8420f811503be00340058423039a1f4c63a44239c9601cc65241df8fce10942118be117be011c13c84a90f4a1dec1f4832b065211ec1e287ad0ae20d843a0873f0ea613fc7968217042a0a6c0f581df0e4504562128423091a09f453c812f15be1e7c3cd87a50d720a7c3868f3f0eaa085c06681148fcf12a42fc41159fa6045400084c106560ca41e287468fc3140c1f340c984fa03223efc5d5154d1f663438fca8ecb109c088471f8eca0caa281cf650ce10fae76c854f1da904460068a18821b086438f410b803610a411b80d70216044408685031419042e00d842902160faa26ec27909b91f562a78eee8c6f0d6431b856c8fa7069457786a48fa31b542a347c78486079c0cf47c582d605bc06847c38aa6154474c47c19c921ade2a78e448cab1adc35c86548edf072c2e947498a660eb60cf862f0c6213bc1d64601834215aa2e9c489071e3d1a150c56d041e174a0f1c7d92079050e0238748816712347b283e907f62a4c02387110232045c0a08143019a281c3b781eb0542078c30080b28c37187c30d8761042d1ed62ea863f0c051ebe2ea86979ea61ff434b82148f57391c5ea86a48d2f1a5c32c4405808e10123d1c54f1dcd1e8673c879d8a9e39f23ccc79f0f4a1c340658b708f2f34b42a88d508f0b109c1d38a948f07123476d45f78bee37123b8c54f1c591d960e3820d870e16a2055c20d01551c562ea87148ec3107432d46b3802e0b7e02286d4821f0b7c35940d7885608dc36890190e063d4c06b810f14191d7613d80170ea307840218a228ce3011c338474d8bae3eea3a4ca791eca19c2329c00d07fa194c2fc47458d0e182a303c1410c0d1d0e252800e8e83002c531473b82820462399c6d50ce11be602387111eca1b5437c801319891cb602384b48ce31d4c39f86708bff004c82086d120321c347a985fe8deb1bd410a472787fa17e2392c4890e431b64390472384661d92390d0190f222a921c8c3fd07211c7e29986f3085a107c3b0471d809609ec80645bd8b7a196a38dc3870b491c66244827b1ef919de11086768e2f0ff409847158c7e17122dbc48907d627443cf878b0b6e0e12389c4890e1f01145ae46398e3e18e222dc04708b51bfe37f8e8c8e173a142a78e868e0f153c746470589de1ac237fc54f1d1d1bee2a78e9e8df3011c246827f1526032e06581188dc7010400b81410dc61b4237bc1cb008e292a096c04b02591bd610c842c8bfb010400b81410bfa1b42379c5330c7e3fa432f860489ef086427b46e78c7e0c2c2b6820f1f1d1b9683685688dc71c0c06b46df84fe123454989d10f3e3cac2dc8f2c8db73cac0e384fe81e71cfc07946cf8d4a031606290468d9310ac80c44dd8856137450641a5920a0692363c5d508591b063738816885b18fc3044193845a3e0c0c981c70b0a19cc2b2842c8d6b175431f862c81e71d4c07946af86d6174a353c2c3048d06964f689e1034a0d7c0ce819303fe0b5413182908d4b411c0d3819314060642064c1190192085a019c26300651716318862d0b8a0d5a350c2d30d651a7e1d590208833004420c46998f22) (ReplayFast.packedGroup 6 0x2152018c05302da05bc0b8888f105a001c018805511e100c60b6816f02e2014c447803b006220b40b588ef00b2001c01f82d704623fdc02b816511f213ac27a88ff11f60dfc59a88e5207e2e0201dc16f02da014c416816b11de016406e88fd000e05c444788f70076065c47981bb11ea047427584f511fe23ec1a88057067e23e41bf8bb880b305b40b7805302e2223c0b588ef010e20b4003405380b20b5c0b4805304be036402d80a3014e100c0af405b80b2014c06c82d700b604cc0b1405b80b2014c06c825f05ae05a40b884eb09ea13c409980ad015e04ec0af83ef05223cbc79d8531104a02544138829104607fc0ca83e5103e0284410405382de05c402980a3009a2064003405380b20b5c0b4805b00be014c053806102360a4409c82b702ca2b9427584f5000e05bc29a8837107a20cc41f88390b5215f41bf8be88237016402d805300be03740b7825b04ba063c08d800716760c5c41d8833106220d40be8b5b16c608fc11e8429156e35f208dc2d7047a057a02dc05905ae05bc0b481711032082401a889304ba065c44a81bb112e046c22f8165000e083c27584f500b6227c44e889b113216d41bf8bec80b304cc0c88059014611f20c8c04d00b101ae2a6819080b301ac029805908ca01ac01680ad031e02bc07a802f02d608c41918007062a218c42c886110ba05f45908af316162d54023832105690c8e42d800680d705c40b5881d00d63f6c46140a182fa2d8a035c16b02e201ac23d88c080d701641c3806b007e05c40b588bb08ca097c0b48231037622f40cb88b901ea02b4057813b117e063c462832f02fa23245798b0b01420c8c15a405980be016423ec17102d62074003446582d605bc0b88891105e014c0034209806a097410442b5802e1192104c2b50522081c104447b85563eca104c2090069119658787c4889b096c23e442d8d0e15cc5b0866909d2130c252442b898613a4189442580821cea211c423084a122c2468eb8884b3b042478eae884737ac6f084891bbd10162028dcb1b8212246df44059fae123c2468e4c87bf24e427a9069033d0f0e7318dc5091e393a149c293049e28221c9c5d907e50cbe16a820505210c7e261846709ca0c4a14dc29b1fdd0c2e11887568613096c130860485370cec29383f284670ff4088421f86d62a442b34213824213ac09341e38266019a0efc53d053503c60b880f0837f1ae481a41938a7a1f7a0c4c53d0f69007e1e1801e828b04cc09041438a7a1bca097c08508ee09b406ac13f0251022e06a808b0425042e1fb8bc881ff04cc05a40e98bae15cc2a187d681af0aa414340918d0e199a010c0910016003401084290e5a035c0d38541033a1a94823823115c6076407540d794ae31aa067c55118e10246010801b085202fc08583dd0122011c07f827904a240641fb83fd0ea612347868217042a3c4429e82310432175c1e586090c8e19147d180ba8193154478440918042024401083dd008e06241fe85928187010469a40b984f208543a78f2b09fd024629e85d5008e03fc13c825107ee1d4c37a408b843203a405d4021817e0f8c010808b001a002c04880b90286032205cc0b90a7a030a064cc7315da02ce2a086a48123022c005800d00420244059853d025e01cc35b40b381ae01cc0648e46812339240398ca28117008405f83e30122022c067853d017202cc0a1c6750a9e32aa067c08b0122008405f83e3018602cc06486751959030e01e853b0171022e0488317004202fc1f1808b0a7a02e40618013019e175c7dd85fb1e06011c13c84ab1fc2394a05cca8f039a0dc40d884ed0ada11ac226408b8122022c0208017028217d436a86d10bf21d4c38183f704f217f408980b90429022e0488021017e050c00980c300e6022c68086531aa9050e33a8b710e4e3c32067c04704f219d42ff848d1e21030e33a8cae81172a3c1b881b103360f2c04582d5152e091a048c021018610ac11b89670122004c06781430bae051452b8c98828b14f405f81b103360f2c16a824704c6191c30483f709b9050e52b8eda81af032465040cf8faa03261fe84dc8187008402382791db2122c2ff8115194502ce0098091808e035a010c0bf0166008406180cf001a002c33a863f0a7a122c0a180c9071e170c065830f0f0e31a41fb87c903260242067c0c30042176c059848b017e033c0a286750285051631f853d0092004c3a0821f07261d4c20f83f70c622d0c21641438192032c64e40cf8a7a122c1c785c303c606fc3c683f71ea63d8c21687cb0432033a065c63f0a7a06c40cd82c30ada0f7c83640c98a7a0f8c34387b501960fdc11881df033a06c409740c38166030c006800b0cea032408a812f95ba1a9463440c3816619d405980c3025e032424580490f5608cc19740c389160124061412f8166045433b8ca0822b06c4086c19b033a076411880eb809240fa065c53d0f6a1f7c1fb821914ed03262a0853b0b96170472140c384f217fa010c0b30cea02cc245860f06120324005842304fa030c2e580eb0041030e245827d00920ff4197859515be04540978fd30f360c7c35c85e512ce16dc0b58145018611943db8a868193122c02480c90b96032c2ea814307ee10b4086822d1c95050e0a183930026108a064c48b00920ff419783930f3e1e94009870d0eaa032421140218016)) (q (ReplayFast.packedGroup 6 0x135e1a683e50709133621e84c187ea12a61f8835707a6139c2618a3904790bae15382ea894b139c1e8823c88e711cc32444978ada1abc2b44303839a2a0c43e8a8f08ce132c27683030479022e3818f5301150dde31f85d50d8e13343024039862a0ddc37e89610071124e021863c8907285412082db01bd11f639780c482af291c0ab447b9e2e088472b42c79c82088477041758a5e11040ba425d870e3d22107c20f1b5210fc76c420f887a11046cc4167882a3fb20abcf451635036606c816680fb083c12e81f2803f007c03e82c702ad0bd617a830103d1119627383b888c314bc1f9426b8a7e3d8456c826b16de2e4222fc4690479089618c8315044a02f2046c16d0982163c046444d88b20c747ef44318c8a08f2215c43f07dd105e296894c88070aac21843b589be033455143a18bba10ec1fa406b9ea63d8c3fe821507d217a432c403383360674500806b05aa00ca1cac48904f627c41f4879f1e561fec2de81c482af24340ab438b9b4e35d41108d8486c303346c7415384ea138c13c827b02a61b04351435f8396160219fc48b04f218a2197c477024d0c8e006903c864337fc70484891c3d054626983e508a205443b6400f8826003a08fc3190bba091422080e7023e0fd218fc12305560a22125d015072a10fc148824b09ce09541e9849704790c6e122844706ae0d540cf819d0aca05cc33c8632862703d407041ad835206b40f9430d98b632a46358cad0b6231ea181c3d106e60cda12ac3f104aa0fd20dbc5d90822003a01bc319006d014e18b8053036e1e041b88038816b02d405b821905f70fdc3ac400f801e0fc214dc2a703e505e62978395087e05e2007c00f053500ce00780328077003c01d42f7801e0cba178c00f08550bb6007831e85d7003c2264061801e01820a3c00f028d02ce00780b2856f003c1c542b5801e105a148c00f0bc50a3600785aa850b003c2954271801e0a1212fc00f0a39096e0078482847b003c18941f3801e0a420c7c9f907fa3e7a0bcc00f06ae139c1e983f1020e07ca0bac24505d505a600583a0823b0c542a48804823715cc7e140c18db21dfc1a640ad8752408204ac1d90026288a007c00f02d2025204bc43d172102560ba8179012a3fac056406f8de2419c37140378bbe3eea007c51f0a5201bc0bc8175012e00dc7f5800f023a063c7dd83a2812f025c23b80c0812f05e40ba811b15f2025c11e8b2a8237013408d409780de0e1c04b8141173618a413c8b76847b02547f542098852006c80c420184da288a0ebc1c703a7150c3ec41bb891e17f2037c17902ea025403741a3838e102a0cbc1e11445065620d833a8323006436a418f800a09c20bbc573062a3e9204bc0970236013c5848b1502f205d404a806f070e05dc05b83f7061e2c5c0b485290a3e0e8c007811d000a3eea0bec1c71e6505ce2ed86308237025413840c5801a061204bc097012a05e40ba8fea812f02b404b888b16fa05cc0bb80e10882031204bc0970236222c0b9817701be09145ee854f1799025e04b811a82d305d40bb8413016d025e04b84410aa2154c60d416587fa0bda0afcf5700123c9208dc11b067a2aec292851702e605dc829411b823605d40bb80b708c20fdc10c817302ee037c0708231083e1d6209dc367143d046e5e1811b180e153c600411b82e605dc22380e0812b0254026809513ca04ea062c553172502560628094815b145c181851f05f602b204ac095061a0c0c0eb817902ea046c0348005009e003c2b98539023b003c28b851f0bbe1294060411b861a0c0c29d81d6801f145c28f84a7001d025601b830d0606075c1cf817902ee025456b81b10069025604a8037061a0c0c0eb839f16ae002401b81c7070e0c0c18681d7073e2c445cd801300961b6436a87910e7e046a04ac0951f8102b61438742812b149428b817302ee0c5c18c80df01c20914224405d8852406201bc03700ba074c2bd8006801f003c292851702e60c0c29482fb015900de02e8095070e0c0c18681d70b3a165c01b40958636071c1c385290a3e0e8c0e9805d1f62047404a813b8a2e05e40b98529076a024a08ecfb10a2e14a418682fb076a2ad455681e90336068479b872f0e563d14795811b9e96070c23b826d001d037600a84d68183149428b8173060614a417d800f01820a1a056c0c1051902860258af6812b2da42bc8af4806f071c5af803716be3ec4571831b0a4a14a41be8bbb06b618043f7403782f205dc01b40878dd218ea03ac7b920c5018602d819f05b60a4202fc4770671016e0ce8201033d01662b9903080af06a40f2819a80ab09fc13d8db880a715041af403b88ce13341894031806237b43c18ed0806300bc772848f1bdd00be24584891bf100b63b587b10925007600e817100a605b4051881b1e5d0076018802f003a0b5c06c84f502cd00760b6805302d600c40b888a1005a2de401d801d02da05ac489850b0a0e0bc417681a30e6a1d8c1a18360805f00bc01dc16d02d6014c0188171007600b40539039033500ee45080dd115d00be20f83570062014c0b6816b005e2de4491833f006205c4029816b02da228401688e5108208c47fb8b2f16f603ac5dc402f883e0d5c018825f00a605b40b4817105ae03640b3807502be13ac3f58ff710ae206c428884b005e029c4248291050a0cfc1568bdf0c9a) (ReplayFast.packedGroup 6 0x88410e86388177105405d4351808a0ea4060434f972219b420f83a513050cd602581c481cf111c073425f88ee1a5a12ac5490822027c12f8332816f104c12a833506d20d942098439087e0cd419d8363069e14bc2ac823d099202da12ac4130a3a0cea080c40d0aae04042e5825506a10d962048365020e0cca1ecc355065b157c1ec832d06ca12741f7446788ce104c26284e71fe1157e26284cb07dd153634d85b28a831a6c13e85b28a6714cc13c827f1cfd14ce6e7827b1bf1119e20983ee88c3119c2a6439d881a1184206839c87030d8c1c0833287a30d8c19a838187a23dd203bd02f00ee3f22103c443040d0d061b3853f04cd0b4e16980d682a71e443bd838106820c9a092c99302a628da05bc0bd024a02da282c50504fe09ec6e64265801a002c636412584ca0492298c0110dd513de16c84f70311144e244827b0c3609ec24489b50c3a27421a2cd9f07fa366a137c3450db209ba288c5d70d161812173c0f5016d0aee1fe8764853f0c8c1c78a48837b003439887550db206f47b8424d8a62404a043c5ef0576093404342538a220e24543876b1fc640ac14f863b05ce094c34185f0853f17bc2f5829f0d05144635c86bb0bd50c7626b831d04dd13be36686d90f161dec58d42cf859e0bd4143409980a20262275c04f004610b426dc1591f5d11a6299852d1f6e06bc3218631050215b4234844a8293150c30585a907ee05220a2c04f028913462a08620899b0eac0f08f7c897b078424985ab0e7112e633a8cf682c31ecc0b084f506ad09a613489fe896f12bc748848f1d0112be245848d1d11030e02480c2895b004416044a583c2039600b80e48583000c36a8f59058111e6765854f1d9d11be24c823c88db0024624446b94ca163222ccaaf1fcd06d602585a68303060405e41b3845206d40d981f2886711bc178442d83ca16d428f43b5848a039a1cac04b07290e66216801e81bb002c06e434780920d1a1bec04b0cb90af628882bc81b30b5c06c43778a7a0dda17cc0431e990bb602581c085d7003419442d98a7a1b1a166c5dd09990af626284a4856718fc2ea853d0c060acc36342818c6213bc317422984521a440c9424f80963d3a111c279042107b600681cb0e5e1cfc79b81870386070412781ed0442088c15e8280853300341c781cb0096036c81e84790eea1dec79587bb0e62070c0e085851e6e061c15e81ed05321a041278b8a854315446eb429b8a260bb214bc5511bf9099e150856684b709e4511420b9eae08842bd874a82a311b40a84207886608f20a8c467016d043e346866882030a147c940f1893e08f203ec2dd059e19a200fc01f0e9901de27786a080c712bc0a8401f8bae1a1c2b885430c06099c03e82af003e082c0f9810900c5019635c83c5097a1dac815867c80c715c403e82af003e082c2eb86870a86180c13381f30572157c2e685970c8a062418c83170ae615d42f0864b0cde19a481884e900ee1d7c0878431095a132425b806310ca21ec443888310fe05ac27086b90899018e25b845300c621040b582cc80c706fc43b886f10d20a5c08083b4803f1a1c2a185d70c0601f42b88267056e175c2a186870c0615cc2d08319062e15c4133807d0c8a0b64103856b06f211ac03285750bc20be4031814709a20a6c35584e709d619a417582cf003e06fc4428889110e20ac22880f0840f01f434385730a86168403285d70c06191418c83170ae2099c2ba85e10aca096c103839900c6051c23584d105361aac27385d309d619a416784b7003e06fc442888910561164078c4bb01e1007e42088531086212c4278845019a007a16cc5730b420b642b5825b028e0424355866885b30c5418b83d906f90b364268855109e212442586b9097219f426d83c10b1d01f62eb85430d0e180c2b985a30ae2099c2f1807d0cde19a427482d90c4d01f615382cd05ee01f40cd446b88d6179404886250ebd179626284e50479178e2b985430d0e168c2eb86030ac2067214dc09116c21aac14d408d8d7202322e9c5730d0e175c2e9849f09d219a41538fb28ba7150c5b082eb0b9e06ac2b545cb8ab2127624e823c89af1b643bf879109ae09ba2dbc48b0e1d16d6121823f03e506060c083f08b671d8450640818cbe02022d5c0410c0d16765238f6507210fd62ee83f48b3304cc7f5458d808619722c5c6870e1106de2a481b68b03002458645118a22146425144b7909206fc43c4213800a084a226c3c5096e11322bec4b708b21eb43ca86dc8af71ee42f64521899e162c34a45138a26148422545718bae150c3a240918bae15cc048439388220e4a2b4c6310c5e0b4c3824263854e042402d8262801f14fc007455987ea0fcc2abc4390a9b103411e452b871e2c141c1426384c607ca294c38703a5149e29f8b74870b1524804434d86b6002c00a834d070a107c23b832907ee0fba292c0f501bd147629783f082df1b6439340d382de05ac00d84290d961c0406940cf8166002c006852518da14740278c5518d6033c33a8c648a4b003400580cf001a002c28e804d0a4a0d5c1e98c7108ca153c1fa85dd18e5149621e8c730a9e31c21a3c48b1e8a3d941a3451f8f8e016c0f9451d801a02cc0058fb1019f033c634451783ce2852285c5511901141e2a88d34807306c401c44ff808a25fa271c4eb20d1137609f841f01cd))) (q (q (ReplayFast.packedGroup 6 0x147c24a868d1bea16a41fe8221070e28720b1c5db062e3eea02ac095040e0f8c0198dbd0636077c01284051b9601540b18cdd099a37120b1cdcb00aa0a3c6dc8b25164201c43e383b302c61ac46e289a714de0e5454e869d07fa0fe41fd87db1b8e1b842ea844707120d420efc095040e00cc1e88dc3071e012c7e383fd03be371a1e8c317020a081e1e8820683cb07947aa43d18aa60f42108c35b09ad081e2fb8207042237da103c20707fd125e00880450e410ffe1ff8de888cf004400484808763088400484ac807b06c44c0803d06e22a3c29e904c873b04b46b24229825a339a103c095040e00cc1148dd91c4209ec24489e519da133470c4229840e0254019854f1bae144c70d4207812a00cc10383b10739081e07482071c3a194c6ec42078a9e081c3298dd6840f03a470b4095812a08a46f08dc108ce00cc24b8dd31c1a04b40c28e050432088429d8e090baa18fc1bb821f040e1712233c4670065125e2ae8dee892b14ec2ed863f07321a1c30281091ff1119e70385db08ce15446f74467862e04b47dd8e04845308a423380948863004c2404349809612ca114c349012a00cc0ba8431092a012c0068229003615446eb8e1b087709ec2404229801a0c646b68d5d04f608a421d8cc7032e359a114c0710451125600682cd006605d418c8d5f009614cc6f9849519c6005c0cb449580e206ca240c04b0e3a419c511425184a20b121a4c0950692119a23ec5771bb9119e6f282cd0aa2377221dc01b0032331a1a4c43100660b34006864b02ea012c21d833303960f3452186d50f520d245998b2f060637d221dc3190bba3eec0068df11baa10ec2a8872f0ea60c8c1778e10887737c41288d6482eb11040ba4431859a0fc62c88dbc879b012c2a343c1892a3f920abc1570a8d0d0611083410589025604a80df81be0fc2108c54f1be5037e2a785531be502561e680df0bee0f046f480331c42003404a8e1d1bb208840c2c00d04f610c411882110e961d3c7ac8f2b030a28bc0da4431833a067c0d081d9018a3dbc0da4095806638842ec824b1ad6012c6ec827b012a08c4503871d03b2004c4c08c60812b0f2c0cf809518c10f061e083fe880300440af43ff8a9e37921e3c12d1ba90f062fb80df00660f042a7804b07fe375c0068e1b1c2e09ec1108a07145e0f1a1ffc45d046206740cf81af0c92375c11b861f0c3a185c6b3843f202a27dc55843c1806600342ec824b0a9e386c6b38dd704f6012c11b871d140e004c0ec898118bd069e022801109dd037e06f83c1034e382a1e0c3c107e337dc1e8c5511c310f0601b83c081bf17dc01980df079b382c2a78e0681bf00dc1ce854f006e037a1e0c0330763153c06f439d9bd204b4709439b887a1c521c2c39f0f2506062ee84131f1a1dcc1f881810876129a0c4c3150f4e073c20d82b30a4206221c0c55118bd0da62a88e0e813f1774208838503120dcc04f83f3098e0da21bac22107fa3da21a8c0551e961e347b18f8b0d2d0d06022819084df0ff413743238666383a071c323148e038a199c1cb053d0c0e1c780e3148e3d1419189dd0f523d2c1ff8401078213547c3429f871e003427b83f7053e40a433982a38432064a14bc01906a1041e05b8413060640441e88107087217941ce823c84b302dc18a843f08ce4052121c381051908b61d4834c84533cbc66341d7887e12a20d9cf2f19c5069e2a98dee834b0e1c0eb41659e5e337a071c04b03d901d60c5874b0ce601d206fc3971c1d01ce06f89f301c500ce0b281a702ca00cc0b2849d1bbe09640d28dff036637b403981a718b6118c0b48d608367377c0d28dff04b20594039831b18b6033c6b08013045106966ef825902ca06cc0d28dec836709640d981648057038c0d0802a834b152c0d28c5b06b6033c24e81a7045a118c1518d608367069c1d88583037a090c0d9416582ca149c14b42b58c7e175429f8b910666087c2c18443035607ec15a82b2866719b45c884ed06ce15240cd8ad90ada412c1ea8431056a0e6c19941659b7e377c12c84cf052e377c1ba81650baa003424e831b0c7e0dbc2c181bd036206ac7d181fb05660fdc1e6872f018a086436241fb8b6a07cc240819e828717541a0863f022207ec20f8219028617121bac165052e06840dec19b058618fc29e8205092d059624e847d034206f46ff83751bda06c462d8165044237421bac49d06ea37420dec29708fa12742a18dd101d2003418d863f03621c546b0821f18b6081c00983770d1e08640c481bd07ee17e223ec47d099f37fc14b849d001a1674397875305de374223ec297062e03a40cd819d1c0607641188dd104f60b24503437587fa003411083cd08f90b8e20d82d881030c5404e841b0f4e0dd41b98a2103120acc2678521047a020422286b484530c5c24e83fd05c617e20d9c229036607cc2e782c2845b0fdc11682d885ff0bfc7d544e987ee0b6215dc35b057505d62ee83190ee609140ba83f50c6a14e4274866520e113ce1ad82ea893b127414bc2971bd9129e26484a689531764254877884b30964700449d9bf609641668e00868314f43eb42598a9e37f20efc1df18aa18fc2238dc30636356c10f8013068236ec00582591b7d117e0ef803c888f17842cf440d814e06a401a436989ca117a18fc31f02510b5e16b814486cb13cc35643638d76) (ReplayFast.packedGroup 6 0x4b46d8853b0446004462981cd06e206c41e58981087a15b41309056844709e40cb8db6827b09e42478153021a13340d88c4e82270a3c0688113012f025c12a4113809604f4690812d1a9a14ec089801318820dc40d883cb130215ac2b6826102db0bd417b411384f205fc36a8d570ea628341cd8d5881a309e4025801705be0504365825b0ea6044c38081d903ba076c506816d0336067c11886e30446034420f845704360d541b18565135504f60dd80df021a06c461881850432088461e813d14560ce21ccc0170c310e563248fa920dd0d9655e8c4883f307e421f8b3b005e0a3c1ca817506ae0f4c1d2836507be1194215843f01c202bc36b86fb0b720cc21cac2cd087e12a41e9901505fa0a3c7db84731d363a641b28465091e09fc535861114dd0e063b88e3083f32cec0178381072a34540fc83070ca209aa0fcc27f091e012c0fc8801049e16f451143958756078434983311b190e066878d8b06ef3a6c0ddc27f03750c1e1838c2f002e311a183c0110026332a135c307079640e44c04255972219b421c8a27208a0ee41ea825504d50dbe13c802e85f728a46c941fd838e09b411341b985f639b20c3c6a90d6904de006818681e301440dc80f703fa00d41bd83790112048480d813701e107f60dc81fc86d301447d04367870e07ba0c3c235030d0d4602881330c190c8e028849f02ba048a190c3f718050bee2a78e6e85e7279473942678146121429141a58daa1cfc1cc801f04da0fdc0e181a51ff5094e34382a280bb088402e4027804e0e7c1b986128487177c00742358e5e00b65238f6511d20bac1f3802d07d108a65e490550fd500b626984b108a60f14016422796c2402c0e9420797122e347498e6d1d2e038e1fe80e283f70e3412941ef97c63d04195407d8ae6175c343807c83bf003c68b41bd9daa092c6d241b39dce13bc7534101806e177c29f809706ce090c208840904d604042e88f8f0cd9058e21f8312824b177c1e040e79e8a07da04fc48b0b7d01d61e2857c80e7175c1cc406b9c6a00846b9405d83de061a02dc41b003d0156004801500b900be02a803300e600bc035812500b6039c04f8075009600e40b184890366006c2a8805d0012317a0d9c27b0072012c62c80090026057c38e8df50462175431f83ac80eb35b46af80750072310a04fc1b3007200cc025816304f6027c03a8380813f37bc62c809f0026057c6fa41b38066012c6b68d631abe09ec01c809f188635a40b2c01502bd039e02d80e682c737e42a88e1a82a709ec233412580d600bc03980550066149c2ed8177007204941c08c58824b012c00481250396054c6af85511acd054e79381438e5e1cfc0c18a2f06f904961b48df0822311dc7c6406b80b60fc2017c07300aa00cc2318245004605d40ec808f024a050c0a98111005e01ac01c802303b2318c38c83a718bd01ae29f804b0012005403a83110daa385439f82ed073e009c0e385650ac61d242d2402f9bf214cc01781b50e7e1cf47b2806b05a237d41fb85490f5d04466f7811100ea38320a9c08f01cd050e047802303b2372c6e08dbd1b721c641d38dc4824b023c12285db02ee0fc4092814300720e020a1c04b06220da2092c04b1be20c4401c8c58822300e462e40e78542373a047c023048a1b0c07384f5011d037e13d8009086101d613d8074812b0054213901880eb002400a848080e7037c02dc52700ab015423e809500aa00cc1f1805b084614144f28ce1099a379202dc0551b9a00cc6dd820707a2016c004845f18ad016e6f181cb0096297c118823f14a2294c10c8de70bb606f431f853d035614440fd405580b6015404a8207006604440198075012a0f8c012805b001a015410380730066012c2a88ce91c360ea400c84891e9d01ce025828f001a01cc2a88e1b1bae122413d88751e622bfa03ac05b00aa081c04a807500660446025800d00e6154419140bf871e054a03ac00d00660f8c24a804b00e715441378e1680b7164402ac0950066015402d807500e637c46fc85330edd01ce0198075012a081c039805480eb0254103805b00aa0f8c012803300ea00bc147853310ea37cc26681b280eb00cc00683e3063601d432980bf1ad20c840258721002e279467540bf806602fc2a1831715fe0dbc38a863f083e110c10f83b9047a0d4c3478359082e0fdc08840bf80ea1f1c18b83b30d62150c57f85d506de1c5431f841f043e18bc11e823106ee1a3c10c82fb082d01d618b800d1bb63574244804b0e42005c0b2405b80aa0254103803300b601d2045c1f30d1608ac0c9407580e6373c6f881cb0096003452f823114a60ccc6fa4073801a0c6c1ce83c700ea01cc0258229002e1b6480787210daa1b442fc838f07120e3423f872f0ea60fdc1fc83e516822cf43df82bf0116087410d8231046a0bcc0e48a5e80eb0f1c329812d1c2101ce3e385830a7a18fc0de821f034206ac13381f306b20acc1fb814280b7025402a820702c6016c6af80331b9e012c2b9800d07c614ec24a8df507fa0884039823100ea2d42039c19d079606841138c5880b7025402a820702c602fc122802303be01cc1348ce300b6373c10385db0c1e02541f1803305ea0edc1678df303d201841cc83ab1f760b746fa822f10e6088409241df801a00cc025824514be071c23181a11b9e15cc1f185830a76)) (q (ReplayFast.packedGroup 6 0x1441de80e0820f004416f40f3809613fc1d581e1025e124a047c7e50a4e00bc024903b007603cc6368e391cae00ec338854f0e8239640478d7681e700bc81d810d025a19c4083802f00920434338803b2076099436a80f30b021d040b189e51a7d058e01d854f02c6023c4f28cd282c700ec4f28d4281e709e402486710e2203cc81d803b062e32dc3a68cbb091e061408c807b13ca30da083c02f009200ec65987411b56023c78a854f020d04360178049207600ec646815b1d7604344f28d1a821b00ec81d8c8d0092054c1d8810c82b71bdc1188310827719640df8116825300ec38341259e8a0b12089c04d098a1324306410d9d8203a475f41078076395c0968f1282073a4c2e08e96807b0c5c7dd803c8203120c20681f281e70884086827903423d5c7ad80c48067012c023803281c3091c0ad8128817702ec639403b93ca00ea05dc12d1979025e1348fa2807702cc04b803a815f09e43a8405384f61d4201dcb3b005e00ec0298317059a001c01f80bb015e13041ab83d30bb20f7c23283ef07ee3eb402980af06aa0d6403780e1001a0bac3bd870b0eaa1cc420c82bf04420e2c0b18cac815f0cf421f80ae81770b3402980bb0202107c260835707a6176423283ef07ee01bc05d8101083e0d541ac801701e617d436a877b05d6399c2c48eb48177393c7138e5304f202ec67b410180de005c07986e30daa08c439f819f03b2040422d8e88820308dc7848f1104fa124a079c00d01c33acc2a78eb6815f083c2a78da4807702bc02982cd167600ec037cd350a9e34e201dc02f0bbe130421c842f083e014c19e80e10dc601bc11883a5033e41ac1a982cf05ba0dac01d40e1841e153c0de403b851a0a1401d866a815f0b342ef824b00a602bc59d802f04d6033c05880b71d663adc13c80bb846e12f2057cd19001a33da029c2cd00a501de71d800b18e1014e029810100ee014c09285df098210bc21c823d06da0d4c1eb904280ff0eac25240778166014c09285df00fe045405b8b3b005e033c260829104f202c40a080af0a5a10bc21c823d0bbe0c5c01b872906d601dc1a98477074a1b4a057c0b7019e0a4413c85df098210bc0928439015e08f2058c46d157102be10f836b072a0d4c19c83a508ee1b4c26681411b25014e1668053087e07340298113016201fc0298179022a03843f280cf1a4202bc67040b1816602c2057c0f31e8a02ba058c0b100a610fc0e640b180a6044c05840b7816e00340058c64816301fc02987e5005e10fc00080cf0a0a02dc1ab83df03ae0e947b980b10462040a05bce23001231da058c0b11c79014e0838053016e02ec03f8c2b0016149c6664107816e02ec03f813b199200340838ccc817702cc05d40e19a0a002c61740bb8276041c05b8b3b005e02ec0708cf0817702dc03f800d1a42123c05d413b816e01fc08a84130275045608a8c2d001a30c208ac009001633ca05bc0b300fe069c05b8d6f001a00246c08107188d02de05b852715722cec08a802e816f003400480b718a6041c6cb40b78012003410680b7020e314205bc00d001208340838c4f016e06e2106cd951b262cec0dcc3ab0f1e00ba05bc413016e2f24152829d07b1069e0d3838100fe069c0dc8009041a041c642420d80fe069c0dc8009020e19fa0dcc381001a06e20d3c07f04aa08340d38e6307562cec252802e834f000459d802f028209f424781a70da608dc1d58e60841b003423c800d00022cec017814104fa123c0d386d3046e0eac76441a7828209f4247857e82270bf4089825882bf0e3c0af4197841a3d2a0c3cb3b005d05867fb802e82bf25dc19340d18a86097a03fc0b300fd02be80a83a513b501fe0578037007a040414885df00fe03440b081871992057c622418780fe03440b08037007a04042ef8399009613bc7114161806e38aa068c07f02020a440688161025a36020b0c03705223622068c037007a040414d807f006e343403f80370fca00bc3498e9280ff00dc01e81010522177c03f80d1199231146bc815f834e35c2068c07f006e00f4080829107c6012c068812d02860d9436a40d1809600f43258c4d1b22335400886cd201e3e5c1c68daf0ea207841d5870f04f209d42f3808480ff00dc01e804b00fe0e643688f53167600bc13c8257032d01fe0258037007a0404148829b0fca00bc0b0827901a21a4c03f8ec281a300dc01e8c391e4e004c0af87531a9228346a5843d15d20f4c0c383b880ff09e40258017028203442fe86cd201e0f3c1bf8f97070e01fc04d84028537012c09681430daa3c9c00b8c308287072c0a1423f847e11a20f1c04f03c5096e2b9858a84470fb414d41f982d611520cbc04704b5040e3ee89da81c3340c6808cfd04fa123c2a640bb9a0a347468f8541199902c664b8e7107623b32057c04b03f202ec21f8357074a2cec017828f04f206140578d03039a31d400881971cc502be21f8b9104f212a41aa835907a60d5c1ef84651ee603842158231016202bc1fb821702061d4c1108a4706523b320c2c9db06621e3409ec1d91ea61162089c43f065a02da05dc1f9167600bc05d81131afe332421d810d002206c462241138226340c21d810d002606c4616411384f217f434983c2817711740b08113012e04f46668cdb021a06140d781b1043208847d180bb19b104f6025813d1b2e) (ReplayFast.packedGroup 6 0x15446558eb31b4a05a427c80f71e0d028e0128257014600bc01984b4814726040f381b1079600e40f28051014602a413a81ad04ee09a414183a30932038212bc257005e0a4406442598aa232aa12bc0c900960da42a985511d923c7c660838f01b9073609a8126837300540bf41a7881e09c20cdc3f709e505762a88d9b1bde19c42598f27193505361cf81cc829700e463c404d8aa23b0a01ac5511d2500964f2802480633bf40478e90804b013401a802f051e0094797814b04fe05340188874829b009413f8875091e0a120a5c2951dc901364f2804c82170d1c3a9404d806a0094147810b006214cc026410b806a0a3c012810b005e123413f804c821700d401785511d360a44785404d809a21d400340f9802a1b5207bc3f7056503be71986751ca9039664f854f1945025e12b8ea680ef00a43e0403593ca00d2034c0e51c5100d601a80511f4201a4003805700ee3a047348e29001a028c09983510b320e1c0e3826701f203dc0a58bc907ee0cac0f78a47074a0f347d382b71d1501de0348051000e015c03b80351f42028c09983510b320e1c0e380d5012e099c00680f901ee052c5e483f709960cac112877b0e623cdc0d0819b033a0f6c0f386a6812f3abc760827b069101a60778ff70266057403487c7012d03be01a810b01dd044e2ad8e7481df097c13240d58052390201ac0511f6201447d0803501de001c03b80a306a216641c381c701aa389473f8e6505e600340a640d5814616640e38351070e04cc02b80511f42044c06a800d04ce03e407b81a70852052c5e483f70935052e157814b03e6051c0848212834f36346c2814d8912012c0a640d59c6635bc06a8e26822739c46c08e6701ab10a44de407781aa01da077c0ef0f8e3fdc099810b012e0572085c2cd034d01a6034815c81df00d4049c2590aa21e7201ac05101de00d4051835102260af40494035806a1f1c077805701461fac2cc82a9035903560ac82450a4900d6077805100ee00d406a810a80ef056403b40ef837203bc3e38ff70266025c166cff70a6e04cc0ac840f004609140a2842d0ad20a9c31f80bc813300a4722406981aa3fdc09980511f4e01a404c41b9834e057609987eb021206e205ec0bd0986089204bc1b90426128c28c84c3012e0a92085c0a30226024e049815d0945035619280d481df0b3408580511fee04cc07781e700d306e40a282130112128c262806883730a2415382fe81df067c540847101de0b5a0d6c1ad037100d602883cb036226040f3831f048e02241348034859b042c02887eb02660424091847105120224154859880ef069c03b83128217056402881e51f6e145c0f981350242048c13682a70552042c1da8445094613147a4410b88ee01dc4e68231042e1d4c7b2810b07d10ace3e381e50b060acc0f9413d8d9a3cac09e425984b239e214eca291cc90a6e2a88e8485230d1c338428d84f21202064c553019102562578e87012a31ea142c5511df1069e0ac8051034e0ef2130c55104c109d6051803482b7011c0ad42659dc6153c76f425f8aa2097a130c5531b69097e2a98f1884b3154c74c42578a9e3aaa052c98103ce0f2c0d8837b014a15b4320824684ab0f2c0d88981014a09841bc86e481332b4404c41a782460aac0d342499c920e5c72141b9806a09a40f94111850e0aa429440e5811e393206ac4e7094502d609f83b480ef13942518519089100a62a88e2d0aa2044405a802920a233f40dc8e4f075201dc06a8d7b167637142c380e480ef38ec03b824918e1092e36c80c6849300542ef8e4f009613bc01b8e5c818f1dfc3c8877b069900a62a88e63022238b413d824919fa010c25980288183010c03cc27b096500a671d807718e20d6c2a98e610086006413d81910d96288c3a986ed03b23f9c01182311af606640d085310052031c03c80c08493414405a41fd84fa10920dec47709420dbc26640d58882008c23183b505b607f205fc441004608dc27183b4810b035404240b5822202fc2a88e57037a35ec1248e2d1c76012c21480211b8a04cc02783cb0966001c054823104da09ec05a81270426398c07c846e837b02fc27e81bc814b0f2c130898103622a5c2b6856f014a14ec836424181ea0f2c0d8898104820eec01a41a981ea091401184630352120c292815903d107f617a81ac817f04442a88e3b1cae01dc638801506b6092402580bf1af6135c06e837f041102fe638835b002a38b402586cd0db23cac3c5877b017e154c7bb8e5d1cc2397c28681b5066a0bb40fe8e6284931544727402b802a1b2c06086ed083e09140158462822300e42a88c71049238b41258d7b04ae00bc13c8e4f04aa28a467e83a90aa6050473086d30bba044212ac0151c9e28a412a8cfc84af2cec12442558752012c36c87912042154c7a783871cc211dc2ee853f07e60fd41d0833706e61182125c5510492092c0ba81b8849715441248553023e3982124c5511c5a154472b8e4f102637141248d7b08522a541d48a2919f909262458279009628a467e83a9013e1f8c4bc820d0da508de22083f4843f13c4091420f809e03ca106c23109b9075e13c848b1ef9071639f813d84f6071409e86d0839b106c3c941bd8aa206e62a98e60834f04241444185842a092432c4179892e122c0b0416387c20582097c08f062e043633a816081c3)))) (q (q (q (ReplayFast.packedGroup 6 0x1560258055056200342a8847b00b209446d640598046118c0ec81a1018a1cac795833504da09e42c184eb005d015e024828480ab022c01240518092099412f804980b20124012805500a201ac73c804b012e39ec0668e650f42015c0178595070e036a02bc7c70bb639941fe800d0ae607942c1805703e609c463c868d021e19bc6c18477002603ea06dc7c70ae6079429d858303e60adc34685a8819b0c542a2811b0f39025e024806b004a022c3d0406b8092014402a8059012e01ac02585511cda06bc74b4097809201640128315011b151408d87c280d70094045804b00d6009400f83f70bae06b401780730916023400681a50aa6036c00a8387190a1244502408d9cda1e14737406b80b60092028c04900a1016602480250c96014402a805900d639dc73d808d005e170414e408d96f62dfc07e836901c63992035c02500d600bc5148551020639b2035c64b01fa0da42a8820680b3012402a805100d600bc02c8e771452399404685c280b30094514805880d7012402a802500a201ac73b8f291cfa0da41998e6480d7012402a806b004902367a283cc80d701441b480598aa239b4749814f03960a7c74c405580523892028c29b1ce501260128051005e01ac02a8059011a176c0bb8049091609e452b86710112107c3888f451eca04640fb83e9027e0ed404b8021019a3a9c2dd80ea812f0d146c7408d804a0144017805900d601543e08049091615d432582790ce202243888f451eca045c08c82e503ee1f2c1f484e1077e11440468a29012e153c30a820b1ddd025e0708eaa8113122c00f83f7061e0fa41c3879f0db6074a02cc02500a200bc03585730aea015471f8ed5006609e43388a470a9e3b6431185db0f8e07942c18b53096607cc0d38ea101ee1a3476b85af07fa1c7a028c06b00aa0094044805900a2025c078800d0223176c02587c70ae6079429d85831f7609c40f9868d0cde11dc0888a59060a071c3c881968223086409a80bc81e3176c0bb8ea90442176c0bb87c70ae6079429d858300ae09c40f982b719121a342d480090cde0e1c18284770d31025e3e381e50b0609c407881f280b3009402a806b011201442ba864b00b20da404b800d01c2153c777822107fa0c143d287e903ea1fe2070c00d17b63bcc11080a587fa0c143d2877b0fd21fe41f48f77065611fc051c45303f501460288fa11c6a1f040458e4707fa1f1c0288fa11c6a07942c18057022209c40f980cf08ee043c09a88eb1f560e1c1578f48811303f43258e3f177a2ee41f585db02ee3a8400680891dae08841fe8305005a1e943f4875302a902262ed81771d4200342b9801f0d0e049a035c055011201aa038ce3f0dee3b4a035c025005e01c4051806b0092122c13c867114ae1c447a2841f023204fc1da8a29014a3a940108d9c814b1bdc2e1836080d7390c52b841f145201ac71a83b5071e04fc19f40a39c7e3b4c2d8815b1dae032c64c407187d628a4024848b00e209e433880a30e223d147b28021022e046417285c30f960fa425d84df07122f1c22881f905c21d1a044c055004a192c052808b01c20da409b87c700a207942c181f304e202247528ee9001a08841fe83050f4a04e419783e88113160c0f282710f8e07cc02580510396044409a847702420564044817b1d523224110800914b104de0288e431c8e3e8471a838f031e11dc088c7c700a207942c181f304e20732070c0fd1c7e2ef45dc8ed31dae072c11083691d420ff409b408b8f8e07942c1808a814b015407083eb009600941248369014602947758ef30a8e0e3c1fe81f081c3009402a805107d6012c12481e50a7a0da405180e107962604259825503ce09b40f984db048d0386006804b004a03840528eeb1b42328c3a08142814b3ca43d140a39d4a0e5c755405582220154148802e80ab028c01280a50222015401441af801a09ba02ac5db02ee1f1c0f2858300ae09c40f9810f00a905ce23b801f0c7e064c1fb822304320fa4185817280ab176c2b9868d0cde11dc02580f10aa20154538820904de364a02accbf00aa36ca087c05109b503c62ed85730d1a19bc23b801f03260fdc15783e91f36089a052c111014600940d6805106d2029429b8006814b012c052810f0796260425981e704da03c4123410f8aa2154c1308f211d9205a466040a583ca15cc7db8517014a09c40f98767021d06b601280598d0e175c2b981e500b2067c0ce81e7035e09c426c8b6080b31a1c2a185d7061209c402c41a780e606b414341118146009406485db02ee1f1c01481a7005e154475980211b4a13f4759803301ee32ac0dc80dd022201ca0dcccab03723c1a0d6c68d00e60a9c0c941a7814600940648057004a176c0bb87c70aa23acc65581e50b0607cc09980e11f56369411581691e0d049e1fb81e50b06064c138821920ca0c1423b840681c307940ac8fb704e20512052c159034e0ef2051c029004a028c052802f006609e4338829101f212cc0708ca881f3002407c40e182b60962052c05701c102260d8898100a2022202bc05700a21f1c2c18981036213f413881f30113093409a80a50646049c09084990112121c11e40f7801a002464540e1945201443e381e50b0609c40f984eb0272049c23b80e10096154407b8a71041103de17d8c4f1b5e0d6c29540e183ca160c13884eb1452) (ReplayFast.packedGroup 6 0xa92002c0bb003a00147208037003a02ec0028e4119ea38fc1248e45037a08dc6b9807f167636f2002c05d0aea007405d80511b7a33d471f83b71c8a07841d584d10a9e392408d800510d6160c17a822f026603fc05e82250246143c06c806080bb007405d8e4300a236f47238e3f19ea39140f083ab00ba38d41c7818f1f0221c202ec01d017601444098dbc80a338fc67a827909161334722401d8176007402e85d71a46012c29e806b1a4e1a1c7dd8177000a345c028816f0432064c071406b80960e5c0e58d2d0666345c01c8c3300122964033c21905c5017605d801d1a56348c57d8afd0c96017469285df006e349c03581de80bb02ec00e8d231a5600b4017822100962bec3258d29009e014452c854f039634b469385db02ee029468b4051801a3e8468b402d844209e42d8848b05d2349c1ba83f7070a345a00ec0bb003a01742eb853d005a019c01c83cb13022cec75182d51da200340388edd0d0e0c2415b80fd00a101c61cb83331dc5019e027808900ce00dc7688c9b0022010c2c086cd0e7e3e5c3c580f31dbd019e0448067009e175c0218071036e028c16f86cd0e7e3e5c3c580f30365019e59d8ed0805b010c01782790966017400e80bb005a00dc3a68073000a042414380d706020aac033402d805e00b40178071036e048404580a3015e3b9a038cc9b1dba0024045402d99320024008802c80bb007405d805d00e200bc0278b3b000e0edc76f80fd0202078417a886a811300240bd4071808609e42598279008604d403280371dc2100464d40659dd2100464e405d9da23b5c01b8ed30b62061a00ec043003a175c29e805d015206c41e589810462076403280eb096600bc1368ff70a6a01c400f868716c219a421982f10c8a15b2038c3cb046226040ec80eb005e3fdc02184b304da14d44c083cb05aa02a42eb81e90196029c0ff9031150a401a032c98107960b5405d80db1fee07a435f863f07d5017600e80bb00ba01c401788130242013c2f080430c960edc04485750e9a007c34383f7020600442c086d10d9a1fb439f8f631f2e1e2c3bd83e901e611fc5e58ea71ff60bac1bf835d00ca2202081c1211912327c0f083ab00a2065c435408982420224051c011193a022e1cb815c8113010c16f86cd0e5e1cfc7cb878b01e63b9c5e58bcf072e072c1be81c31e66060c2aa81db03ba0a4a038c279091602242668c9f02b63b9a02ec0431932002400885810e7e175c76a81e10ea20be406a858d04da071c7698b6103a6096c343808b02e500b60578ed4803b02ec051803907962604118801d05aa076401680eb005e07a44c080a703fe1662016c64b177a3b5c750822116a200341fe83050ea601743f4802d0396418c03886230ce615cc0c540a3808602ec32581030226204c09081590242013c32581370442048402183b1060a327c56d8c890f4a1e443bd87e90a9e0ff43fc869f09fe3ddc26980a2826f010c7778ca103c202140088200804f013c0998026822702ec0818043005e09e42458137024205541ba81130ce1055664484011d5104de09a8155073e1e4c1fb813682ab327400481548207010c0818ed6832f01f40e881e882030b1c27d810082f72cec64d416f803e0fdc343857314b20c140c581c70f221dec118822704c605220aec1cb0086050c52f85810d66328c1228c4a82b3072c52c821904422f245eb8bd31d520fdc14c4155891609e402186710e223d1436a807b823201ec53f41378916140c1f4405d97722ef47508ed704420ff402e8f7104f208d209ac0430b62172465085810e7d043e2c081e103962c7a05dc03b0176043c088c08f1a61043e0878cf70cea1f9466e410fa0760c5c2938115021e03a408683171a6612ac0b0410f862e0434088406f825e01ba05dc03b0086149c81d80bb011e03340348ca701ee004408780e90fa23bda087c03b011e40ec6538069008604d205dc52720760c5c087813701d2043405d801100860c5c71b80cf0daa053a05dc04318ce31ac63780cf072e0e3c05d900f0636005c6224137a076010c18b81370022043471b80cf0db238dc3938e50826f40ec18b810d18d5043e293903b00860c5c0878155026d043e81d8043062e043c0aac581029f19c40b0410f862e04340874147801204e600880af02c104de074831702c219d407b84ab195104d61d88efa824f01040b74121801a002464441139dae041c6504085802201143668f970e1e0eac23b8084822300ec69b8d190ca634c2087c03b1916329c3298cac82070ec464c4101876e21b407ec62b1a4903ee11586c481e303d41e4810081c734a42a78d2c81c3005c0098c3281b712d40174025a0a2009204bc553012d035606483ea819b3abc0478e68804b27940124049801a0122062c1430a8e3aba04bc5511e3d015e00f8e7a80ab15442a98ec8809300246464025809200940894051803e074c1fb8366804b012406a805500a23b7c5148ea3001a3b445e08bc5004a192c02b8ee100d63b74768804b00b200942b987c70bb607942c180db0a7607cc34685a3011604441b7815c8117091423185610c620a0421b814680d716c418140578092015406a805114523a8c0068ed1009600941998edd0ae6150c00f868700b20fdc2d4838706561dec151830480ab014402480d51452015402b4059838e07440ea85b514bd)) (q (ReplayFast.packedGroup 6 0x204c7324017800e000c0028e7f1a0e007463c8489007a399409980171b0603d41e480f105ce03fc07d83f71f7a097447540178086005c2e386c90fa21e4473e8e770706016412e403d9a0e00740a540319cea39fc73984891a0e14cc010401d80120072010c4cd1cf100763898e78800f000c00280311a5e007418c827b0042001c01f84b2804300c400180051a5e007459d8020805b06ac0f1402198660024671802101c2333c05f80e2804309ec023817f0b361b4469581cb0bb20ce420a80d11a4d00760018005006234bc00e827b0692348a00ec003006234940028d2f186609ec6918489009601846928d230912012c13d802f005a00f468b8021199e056c33887111eca045c00e81bf083900f60168d2b029a056c693403180060014018805700a60014001803d0062015c59d803d000a000c2998ef1099a019423b822106723bd2032d02d0925015e0608eda806300c459d803c80630014001803d00ca015c299802f00d604840db8413070a00c2035c48f00d50196652800900220c64032406f88263e34297833a80db3fdc027813300da1fac10984a30a361314309406d82120a24154830103c5014e0228078807b00f4060805280c304cc5808f2b0f16070c0308f4a80d709ec021828d0ce21c447a2807a807b014c0018005007a014c00280031dca00e4756806b002e09046d1406b80863b6c16f86d900ca1cbc39f87530ce21e943bd85350a6e145415f802f1dda086411082291dea042414482ad05520522032cedb05be053a029c065000a000c02b805302a6326a029c065000a000c02b80530012048402b8513194609ec18a8489008a3fdc017867114ae1c4420f81fd023202d46254053891201140298011020e1c4c36c873f0ea61ffc5e587a50f2206d47f3827b05a20e0c0c2840a80cb001400180571dca3294778800900d901861c3818c80af3b6c02b8c9880bb010c09e403d801a00f2029c489008a327c07280530756086411089f109d23282029cc9f024a13fa01ec0391d5900c6020813500c9004e1c381ce8007001401d801300063454685903b1a1230bc02580090e4a0c1c18d867a8007004c00280030076010c2938e81207631f40088e91016e160436586cd0e7e1bbc3c580610636361c0dd8e8d041e00ba001c0050026010c2938031207602dc01e80530022010c01d83170b02000c36687ed0fa21ffc79f870d0f4a0e447fb802f096e09fc09d4053800a004c293803d002240ec05b87ed1d120c5c0b1403d800a004c293903b016e321c63d80430e4a0c1c18d8684806340ec05b803b1ce231dc73480110e4a399a009c03b00620444018803d062e40ec293811500a60b2418b801300de0c6c0868cd080a70c5c0868c348027004c79381c4807b00c401d8317000a35140868d3a806300ec002903b007a00c4029808f194e015e00880090086015a029c005007a00c402180530012004402bc5810389014e01e8317021a40ec655403180760c5c018810d1e1500f681d803b062e015c01e808f028e329a01ec27b09261cf43fe86551ea61cdc7ac873f1eca07840218215140e160410d821d0462067c0ce906b03420ae4293803d001a3cdc2a780530eba072411d83d30eb6107c5048f6b15c1015e002903b00760c5c0188057001a04e418b810d1961015e002803b0062149c18b810d1d71014e13d84930e7a1ff432a8f530a9e010c10a821700a6086c10e8231002e067c0ce906b14be02ac15c810905b6072411d875b141205ac0b888c0803b09f42468a93003a085a01ec12f191500761068118800b001400e8e2519e20c5c01d80431c5200f4711903b016e319400880571c5603a4717812702c1015e713838f201e389a01ec01d000a149c712401d800a00746838043007a39940068e7300ae39d42ef803702ae39da02bc01d000a341c01e8e651ce60034021805d1cee15cc02b853b00d60f2c4c082d513fa07a40f7820503fe1c6a035cc791a0e399402b8e73001a010c73c89fd0b6e07bc6e78387012601647a4405d96f62dfc32581cb071e0e5c73e829f1cf60ff42ca88e9148e07b202bc3f707fa015a01ec005003a341c18a853f007a39dc08d87a0807b00e463c8009039639cc0088e7905f20b7c39f401d800a0074074803d1a1a0174682812d1a1101760748d0d1a120e5c15a8d12807b00742eb80e900760014293803d1d1639a40968e80807b00f405b805d00d631fc749806d802207842db802f009e1d44136808480d700f405b8143025a041c63b405d80863a0c63d8e6700221f4200ec317000a007402e85271a0a04b4686857300da3f0c33d405d803a00ec18b800500ba149c066812d1d1615cc29d8fc302523a3a02ec01d20760c5c002805d0bb6149c05b831b060e0b7c3f681430f4a1dec7dd8e95072239aa02ec01d000a149c81d80b700d63a74737805d190901ae81d80b7062e05e481d867e80c300ec37f401d800a342418b8005003a3a142a781051d0d0176008812a803b010c002903b1d0a31ec0878e82800b02ec00e8cf51c7e001402e8e411c8a06f419c405d9c7e33d41db8e4503c20eac02e854f0e9a3924435863f00fa1afc0f4405d9c8a078471f83ab03ae36f40218e430492017471a838f0f5215e44388789038e09b43778599028a026c09f808280bb0f8c08e841b013a00e4040823f08ea) (ReplayFast.packedGroup 6 0x6a004c039000b000c0058005001a00240184005800600141d78003001e0ea4022800b00320014285801304960d2a009c003000a002c007850b0752011400c803280230d2c001400b9026002a007c00305360016009800f0022002c001801d002a059c00285510aa60cf46a980df004100560368005002a154c2a8804b067a1e5c68e83331a8e094c160401d800600440078013000a0054025833d0aa61e5c03382c08027003c2838002801f00440018013001e006402283a9002f017c7a74013800600440078013002e00642a8843b1e35004e0018011001e005c1d48043003217843f681910142093c3bd838708ee007c00980c519662ff45fd8ebb06b60e242798063052d005e00b80190fda154c1d4824f091211fc05083870f4a010c2f0831d039e2ed47678bb1192e00746cb802b068611341f340178032010c1d480a1070e093c23b8017003f2d840e9826d0345005e021801900260ea405087ed063a154c127847f0f9a1e940c885e1002e007400f824f08fe02840a18ba31d8a3644015807506860f9a00fc143191d007621480d31426113414b40178d7a1ae41af8ba4802700641d480130141003e00180110016008c02181910ea600643f680170ef6007413d8fe70816288c11881c7001d007600e8eb905d60c8416040178aa200643f6877b002e15d400f8eb2802f010c0c8873f0e5e00643f6877b002e3ac465480dd09e60e1c1fb8bc91e9208640be4023800600442a880430322008c02d81890191008e397873f1dfe005e0e58a408023005c00880030a0e0a2c02580230aa2354c61d827b02c9008e1108a590396154401b8d4680431e5c08f8cd6802f000c01083410006004401080190752093c0508477070e01bc00c80450db21dec366878b0d961df42a880168043000c02181910ea61cbc001801b8aa20bbc78340118006002c008850700960a2c00d8021186d006e283828b009609bc0108221186229640e5802718710046001802d0032006c01180450aa2004200dc593050a1544759801b195500b602180030032002c01682211e6615440e58341004e3bfa016c0030086064400585930aa2050c0138f1c80470b7c2c4401b86b6088401f83fd02d20aec119877b0eee10843aa87bd1eae021c5a8400f83b200b40cc400b801e002c004850b0005002e0078049001e000c1d7800b001e000c00d833d0a021e4401180470aa227f474289db1d35011e280877b0f221dfc02380510aa2014c736822d003d014e73680531d09014600c8c7b18ee0ea4050824f0f520e1c23b8c7f03a62d8416980908047006419e855113fa3a1412784770725006e001800b001e006c25b85bf0535006e00d8e85013e3a3200dc5090e7e00640f087510b1a09b403980508017003c00183af001e000c00580230035014e1d4835b02bd008e023850100a60a6c1d485510045014e280879118f631dc1d480070f52321c01b8c7e8037003c00d800b80a6003c00185010f22002c121855300ae05d46c583771d09015e74f80071d0d014e0078003008e140428487a50e7e014c25b85bf1d023a2404a823908b614346c24053862a014c04680519d06027c745401b8006156c00c804700a2154474b8e6d06b6006a029c019008e1b5439f872f039611aa028c047190609bc63b40498542000a01ec3af000500ce2a88e6d04223a32011c0c71cd9006e5a58f76801f000c00d8009005e003c08a8c35004630f40a681b7187230dc2e483470e7d008e13c85b11eae30e43a98385068e104c61b400f80360024006800304f2003c01981b701ee0ce41d484771efa1b4c2a981d90282325401180b0806700cc024829101ed00ce0a68009007a0ea4019854904f2072c4468387032900f60048ca90836072c05c855304320b64657400f8012003400780318aa23242007c031001e104c1c2400f8012003c2ee8553198616c465e403184f200240068001006200f402480f71926042c7ab403d84f20c542a2839f0f260fdc01e811b00a232dc6538cbb1eae1f3c003405180a20ea417489f104423312028ccb1026232b201ec03d0aa632e201ec553195e07ac661403180620c34019c291196500c62ba85b10b920c3465b873f0752039a00dc003007a12fc01e8003006600c400d8732806300c400a8c37052230d2018c0330e65006e00d8015185605d4018401f9dfe32ac0cd801e807b000c01e802e807f0ff4279403d8a1219c201dccd71a7e0f7469a40318aa630fa010c0f90b110076658835b1d71005e7838ec7045a32fa008c0191e0e3b1c78b8cbf07520842005c5510005001e1d489da800b154461d4003800a000c0038cf5001638fc7258e2504f60264266848916763902005c00b0006001c71280051c9633d46de827d008212ca005c011000e000c63480170016204c71a4017800600140038e4b1c4a31a455f805d19e9004600180071c4a00147258c69157e33d402e800b1c6a0044720818100ed004600180071c4a01446de4007800600ec0038e29000a38cc713848919e2011481d8c65092e0d3c05b4007a0760c5c7fb803b000601a401784b9000600bc0238007007601a4293867518d638dc00880cf0279001e01d8003000a0c5c72d80ef1fee372a001c01706323fdc0018007000a14cc6838e731cfe373c2478020802f001400180071cea39cc0188017001a))) (q (q (ReplayFast.packedGroup 4 0x4e0058003067a27ec00480190696156c02186d90aa23a1418e80a08017004c0078003000a006400580450752154400b801905be1d4c39783cb006e0bbc118871d1e45002e00a833d001606c41e5898105aa07a410282c301a9004e009800f000a000c021801d03221d4c3978019058a0bbc10c801f0752154400d8f17027a064c3438f1a803f154478381b1079626042c1816d05850076120826a8037006436c831d01d9004e0078009000a000c02180130432010c00c801b00aa1544759819308761a1c765401b83221cbc3a982ef04e5004e00c84351605003e0078003000a00d4021801a801f003c0018009000a010c00981910ea61cbc2a8809705de032c78e40138026010c00f4013809a00540c8873f0286004a00ac041030d003e0078009000a000c02180151cd23a2c74081cb0752290c3d44015803a010c00c86d90f221f4400a8e82803b010c00e401f80321f4200ece6b0037072c0c8873f0b0e070200ac3a9063a02b2009ceb10b0e1632007c0050006004c00780450509003e0c8872f0ea6154412f800f057d004e004800500060054022855100263acc11083fd059500560018005003200240c886d90e5e1d4c3c8855105de004c1d480ad063a01540658ec68027154419e80d501963c1a007c0cb08f5002e0c8872f0ea6) (ReplayFast.packedGroup 2 0x4cc0d48d93085225e443f847702a2087c225400f801a16b2005c00d00a9001e003803d001600140018b3b005e154406184b48017002c00283cb13020b540f481ff04061662005c007000a000c01785510aa600ec27e8d50800f004c59d80130016003c0018019002a00bc36c8791006e154474d80071d09)) (q (ReplayFast.packedGroup 1 0x240084001800a001c0058b3b005e000425a400b8006001c004800d0562001400180070012002c007800d067a0edc1d48001052200bc02785511fee) (ReplayFast.packedGroup 0 0xb3004a000c0148001000e000c004800d089d0006003800d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28587 : (runProg 6 (evenMask 217) (s28587,get4 s28587 0) p28587).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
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
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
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
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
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
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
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
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6331 := (m.poolC false [12, 53] [63] 0 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 53] [63] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6691 := (m.poolC false [54, 57] [63] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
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
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h57 h67 h70 h73 h74 h83 h85 h89 h101 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u6 := (R u70 Z247 70)
  have u10 := (R u74 Z459 74)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s28587 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3872,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z1232 96),Z5501,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2153,(R Z6638 u119 119),Z2153,Z2153⟩,⟨Z2991,(R Z7466 u101 101),Z2991,Z2991⟩⟩,⟨⟨Z323,Z4644,Z323,Z323⟩,⟨Z1489,Z5795,Z1489,Z1489⟩,⟨Z2308,(R (R Z6835 u89 89) u119 119),Z2308,Z2308⟩,⟨Z3181,(R (R Z7705 u89 89) u101 101),Z3181,Z3181⟩⟩,⟨⟨Z621,Z4926,Z621,Z621⟩,⟨(R u96 Z1649 96),(R Z6138 u101 101),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2462 48),Z7093,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3424,(R Z7809 u101 101),Z3424,Z3424⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5213,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1894 u33 33) u53 53),(R (R Z6501 u89 89) u101 101),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7343 u89 89),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3653⟩⟩,⟨⟨⟨Z152,Z3992,Z152,Z152⟩,⟨Z1316,Z5565,Z1316,Z1316⟩,⟨Z2191,(R Z6700 u119 119),Z2191,Z2191⟩,⟨Z3026,Z7488,Z3026,Z3026⟩⟩,⟨⟨(R Z379 u6 6),Z4751,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨(R u32 Z1533 32),Z5833,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2340,Z6853,Z2340,Z2340⟩,⟨Z3228,(R Z7733 u101 101),Z3228,Z3228⟩⟩,⟨⟨(R Z665 u73 73),Z5064,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1727,Z6293,Z1727,Z1727⟩,⟨(R u112 Z2481 112),Z7136,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3462,(R Z7849 u119 119),Z3462,Z3462⟩⟩,⟨⟨Z989,Z5260,Z989,Z989⟩,⟨(R u70 Z1970 70),Z6544,(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨Z2781,Z7368,Z2781,Z2781⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4124,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u83 Z1403 83),Z5649,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2231,Z6747,Z2231,Z2231⟩,⟨(R u116 Z3086 116),Z7532,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z517,Z4773,Z517,Z517⟩,⟨(R u32 Z1576 32),Z5872,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2364 48),(R Z6879 u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7753,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z735,Z5104,Z735,Z735⟩,⟨(R u51 Z1771 51),Z6331,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u116 (R u113 Z2552 113) 116),Z7155,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3525⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z5298,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨(R u48 Z2035 48),Z6573,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2840,Z7404,Z2840,Z2840⟩,Z3763⟩⟩,⟨⟨⟨(R u70 Z288 70),Z4216,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R u96 Z1446 96),Z5727,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2260 48),Z6791,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3139,(R Z7562 u119 119),Z3139,Z3139⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4863,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1627 32),(R Z5997 u101 101),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2410 48),Z7072,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3334,Z7779,Z3334,Z3334⟩⟩,⟨⟨Z772,Z5147,Z772,Z772⟩,⟨(R Z1843 u52 52),(R Z6372 u101 101),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 Z2672 116),(R Z7299 u101 101),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3589⟩,⟨⟨(R u21 Z1164 21),Z5430,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2079,Z6599,Z2079,Z2079⟩,⟨Z2946,Z7446,Z2946,Z2946⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3876,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z1241 96),Z5508,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2164,Z6650,Z2164,Z2164⟩,⟨Z2996,Z7471,Z2996,Z2996⟩⟩,⟨⟨Z334,Z4716,Z334,Z334⟩,⟨(R (R Z1514 u85 85) u89 89),Z5809,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2312,Z6839,Z2312,Z2312⟩,⟨Z3190,(R (R Z7711 u89 89) u101 101),Z3190,Z3190⟩⟩,⟨⟨Z628,Z5010,Z628,Z628⟩,⟨(R u96 Z1653 96),Z6234,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2468 48),(R (R Z7120 u89 89) u101 101),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3437,(R (R Z7813 u101 101) u119 119),Z3437,Z3437⟩⟩,⟨⟨Z920,Z5227,Z920,Z920⟩,⟨Z1925,(R (R Z6517 u89 89) u119 119),Z1925,Z1925⟩,⟨Z2764,(R Z7348 u89 89),Z2764,Z2764⟩,Z3663⟩⟩,⟨⟨⟨Z164,Z4032,Z164,Z164⟩,⟨Z1351,Z5583,Z1351,Z1351⟩,⟨Z2204,Z6712,Z2204,Z2204⟩,⟨Z3035,(R Z7515 u89 89),Z3035,Z3035⟩⟩,⟨⟨(R u70 Z392 70),Z4759,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u96 Z1547 96),Z5849,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2346 u101 101),(R Z6858 u101 101),(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3249,Z7738,Z3249,Z3249⟩⟩,⟨⟨(R Z670 u73 73),Z5068,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z6308 u89 89),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2485 112),(R Z7141 u119 119),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3488⟩,⟨⟨(R u83 Z1021 83),Z5264,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨Z1990,(R Z6554 u119 119),Z1990,Z1990⟩,⟨Z2785,(R Z7375 u101 101),Z2785,Z2785⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4152,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1414 32),Z5671,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2236,Z6769,Z2236,Z2236⟩,⟨Z3101,Z7537,Z3101,Z3101⟩⟩,⟨⟨Z529,Z4780,Z529,Z529⟩,⟨(R u32 Z1581 32),Z5934,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2378 112),Z7054,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3318,(R Z7764 u119 119),Z3318,Z3318⟩⟩,⟨⟨Z739,Z5127,Z739,Z739⟩,⟨(R u51 Z1784 51),Z6338,(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u113 Z2556 113),Z7164,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3540⟩,⟨⟨(R u21 Z1096 21),Z5306,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u48 Z2045 48),Z6584,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2865 u52 52),Z7409,(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z3810⟩⟩,⟨⟨⟨(R u70 (R Z295 u66 66) 70),Z4248,(R u70 (R Z295 u66 66) 70),(R u70 (R Z295 u66 66) 70)⟩,⟨(R u96 Z1456 96),Z5743,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2273 112),Z6797,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3153,(R Z7690 u89 89),Z3153,Z3153⟩⟩,⟨⟨Z565,Z4900,Z565,Z565⟩,⟨(R u32 Z1633 32),(R Z6016 u119 119),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2430 112),(R Z7078 u119 119),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3341,Z7788,Z3341,Z3341⟩⟩,⟨⟨Z777,Z5167,Z777,Z777⟩,⟨Z1848,(R Z6386 u119 119),Z1848,Z1848⟩,⟨(R u116 (R Z2676 u115 115) 116),Z7304,(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,Z3616⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z5459,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6609 u101 101),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2965,Z7451,Z2965,Z2965⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3880,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5538,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2170,Z6686,Z2170,Z2170⟩,⟨(R u51 Z3004 51),Z7480,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R Z347 u67 67),Z4734,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5813,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2318,(R Z6844 u119 119),Z2318,Z2318⟩,⟨Z3202,(R Z7717 u89 89),Z3202,Z3202⟩⟩,⟨⟨Z638,Z5056,Z638,Z638⟩,⟨(R u96 Z1657 96),Z6254,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2473 112),(R Z7125 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3447,(R Z7817 u101 101),Z3447,Z3447⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5236,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1932,(R Z6524 u89 89),Z1932,Z1932⟩,⟨Z2771,Z7357,Z2771,Z2771⟩,Z3670⟩⟩,⟨⟨⟨Z186,Z4060,Z186,Z186⟩,⟨Z1360,Z5603,Z1360,Z1360⟩,⟨Z2218,Z6738,Z2218,Z2218⟩,⟨(R Z3049 u115 115),(R Z7520 u89 89),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u74 Z501 74),Z4763,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1557 96),Z5861,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2350 48),(R Z6862 u101 101),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3261 u119 119),(R Z7743 u101 101),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z5072,(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,⟨Z1755,Z6314,Z1755,Z1755⟩,⟨(R u113 Z2509 113),(R Z7145 u101 101),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3496⟩,⟨⟨(R u116 (R u83 Z1025 83) 116),Z5272,(R u116 (R u83 Z1025 83) 116),(R u116 (R u83 Z1025 83) 116)⟩,⟨Z2010,Z6565,Z2010,Z2010⟩,⟨Z2795,Z7391,Z2795,Z2795⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4172,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1425 32),Z5697,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2243 48),Z6777,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3115,(R Z7543 u101 101),Z3115,Z3115⟩⟩,⟨⟨(R Z533 u9 9),Z4808,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1601 96),Z5968,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2401,(R Z7060 u101 101),Z2401,Z2401⟩,⟨Z3323,(R Z7769 u101 101),Z3323,Z3323⟩⟩,⟨⟨Z744,Z5139,Z744,Z744⟩,⟨(R Z1812 u115 115),Z6348,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u51 (R u49 Z2587 49) 51),(R Z7168 u119 119),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩,Z3559⟩,⟨⟨(R u70 Z1137 70),Z5362,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u112 Z2058 112),(R Z6588 u119 119),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u116 Z2885 116),(R (R Z7436 u89 89) u101 101),(R u116 Z2885 116),(R u116 Z2885 116)⟩,Z3824⟩⟩,⟨⟨⟨Z300,Z4512,Z300,Z300⟩,⟨(R u21 Z1474 21),Z5749,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u112 Z2281 112),(R Z6802 u119 119),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3157,(R Z7696 u89 89),Z3157,Z3157⟩⟩,⟨⟨Z590,Z4906,Z590,Z590⟩,⟨(R u32 Z1639 32),Z6110,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2434 112),(R Z7084 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3385,(R Z7793 u119 119),Z3385,Z3385⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5184,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u116 Z1854 116),Z6396,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2680 116),Z7310,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3620⟩,⟨⟨(R u32 Z1210 32),Z5478,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2133 u73 73),(R Z6618 u101 101),(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7456,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3976,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1307,Z5558,Z1307,Z1307⟩,⟨Z2179,(R Z6692 u119 119),Z2179,Z2179⟩,⟨Z3009,(R Z7484 u119 119),Z3009,Z3009⟩⟩,⟨⟨(R Z352 u67 67),Z4742,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1523 32),Z5819,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2331,(R Z6848 u101 101),Z2331,Z2331⟩,⟨Z3211,(R (R Z7728 u89 89) u119 119),Z3211,Z3211⟩⟩,⟨⟨(R Z644 u9 9),Z5060,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6274,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2477 112),(R Z7129 u101 101),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3454,(R Z7828 u119 119),Z3454,Z3454⟩⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z5253,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨(R u70 Z1966 70),Z6536,(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨Z2777,(R Z7362 u101 101),Z2777,Z2777⟩,Z3679⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4092,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1383,Z5636,Z1383,Z1383⟩,⟨Z2226,Z6743,Z2226,Z2226⟩,⟨Z3075,Z7524,Z3075,Z3075⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4768,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨Z1572,Z5868,Z1572,Z1572⟩,⟨(R u48 Z2360 48),Z6867,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7747 u101 101),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u70 Z705 70),Z5093,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R Z1762 u66 66),Z6322,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),(R Z7150 u101 101),(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩,Z3519⟩,⟨⟨(R u116 Z1035 116),Z5288,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R (R Z2027 u101 101) u119 119),(R Z6569 u101 101),(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,⟨(R u51 Z2805 51),(R Z7400 u89 89),(R u51 Z2805 51),(R u51 Z2805 51)⟩,Z3759⟩⟩,⟨⟨⟨(R u70 Z281 70),Z4192,(R u70 Z281 70),(R u70 Z281 70)⟩,⟨(R u32 Z1432 32),Z5707,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2253 48),Z6784,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7550,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z544,Z4851,Z544,Z544⟩,⟨(R u96 Z1605 96),Z5992,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2405 48),Z7065,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3327,(R Z7774 u101 101),Z3327,Z3327⟩⟩,⟨⟨Z761,Z5143,Z761,Z761⟩,⟨Z1818,Z6364,Z1818,Z1818⟩,⟨(R u116 Z2668 116),Z7172,(R u116 Z2668 116),(R u116 Z2668 116)⟩,Z3566⟩,⟨⟨Z1148,Z5417,Z1148,Z1148⟩,⟨(R u112 Z2067 112),Z6592,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2927 113),(R Z7442 u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3828⟩⟩,⟨⟨⟨Z310,Z4584,Z310,Z310⟩,⟨(R u21 Z1483 21),Z5766,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2300,(R Z6830 u89 89),Z2300,Z2300⟩,⟨Z3175,(R (R Z7701 u89 89) u119 119),Z3175,Z3175⟩⟩,⟨⟨(R u74 Z606 74),Z4912,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1645 96),Z6130,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2456 48),Z7088,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3394,(R (R Z7799 u101 101) u119 119),Z3394,Z3394⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5192,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u116 Z1863 116),(R Z6496 u89 89),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2749,Z7315,Z2749,Z2749⟩,Z3639⟩,⟨⟨(R u32 Z1218 32),Z5486,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2138,(R Z6628 u101 101),Z2138,Z2138⟩,⟨Z2984,Z7460,Z2984,Z2984⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3873,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u96 Z1235 96),Z5504,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2158 u10 10),(R Z6640 u119 119),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2993,(R Z7467 u101 101),Z2993,Z2993⟩⟩,⟨⟨Z324,Z4652,Z324,Z324⟩,⟨Z1502,Z5801,Z1502,Z1502⟩,⟨Z2309,(R Z6836 u89 89),Z2309,Z2309⟩,⟨Z3182,(R (R Z7707 u89 89) u101 101),Z3182,Z3182⟩⟩,⟨⟨Z622,Z4932,Z622,Z622⟩,⟨(R u96 Z1650 96),Z6152,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2465 48),Z7094,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3427,(R Z7810 u101 101),Z3427,Z3427⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5217,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R Z6504 u89 89) u101 101),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7344 u89 89),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3656⟩⟩,⟨⟨⟨Z158,Z4000,Z158,Z158⟩,⟨Z1325,Z5577,Z1325,Z1325⟩,⟨Z2193,Z6704,Z2193,Z2193⟩,⟨Z3029,(R Z7512 u89 89),Z3029,Z3029⟩⟩,⟨⟨(R u70 Z380 70),Z4753,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u32 Z1534 32),Z5836,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2342 u101 101),Z6854,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3234,Z7734,Z3234,Z3234⟩⟩,⟨⟨(R Z666 u73 73),Z5065,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1730,Z6294,Z1730,Z1730⟩,⟨(R u112 Z2482 112),(R Z7137 u101 101),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3463,(R Z7850 u119 119),Z3463,Z3463⟩⟩,⟨⟨(R (R Z1014 u19 19) u52 52),Z5261,(R (R Z1014 u19 19) u52 52),(R (R Z1014 u19 19) u52 52)⟩,⟨(R Z1971 u101 101),Z6549,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨Z2782,Z7369,Z2782,Z2782⟩,Z3704⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4136,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u83 Z1404 83),Z5652,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2232,Z6764,Z2232,Z2232⟩,⟨(R u116 Z3087 116),Z7534,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z518,Z4775,Z518,Z518⟩,⟨(R u32 Z1577 32),Z5882,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2375 112),Z6881,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7759 u119 119),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z736,Z5110,Z736,Z736⟩,⟨(R u51 Z1773 51),Z6332,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u113 Z2553 113),Z7156,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3528⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z5303,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨(R u48 Z2038 48),Z6574,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2843,Z7406,Z2843,Z2843⟩,Z3764⟩⟩,⟨⟨⟨(R u70 Z289 70),Z4228,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R u96 Z1450 96),Z5730,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2261 48),Z6792,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3140,(R Z7563 u119 119),Z3140,Z3140⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4871,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1628 32),(R Z5998 u101 101),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2411 48),Z7073,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3335,Z7780,Z3335,Z3335⟩⟩,⟨⟨Z773,Z5152,Z773,Z773⟩,⟨Z1845,Z6373,Z1845,Z1845⟩,⟨(R u116 Z2673 116),Z7300,(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3613⟩,⟨⟨(R Z1173 u19 19),Z5434,(R Z1173 u19 19),(R Z1173 u19 19)⟩,⟨Z2083,Z6600,Z2083,Z2083⟩,⟨Z2958,Z7448,Z2958,Z2958⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3877,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z1242 96),Z5531,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u74 Z2166 74),(R Z6676 u119 119),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2997,Z7472,Z2997,Z2997⟩⟩,⟨⟨Z336,Z4720,Z336,Z336⟩,⟨(R Z1515 u89 89),Z5810,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2313,(R Z6840 u101 101),Z2313,Z2313⟩,⟨Z3191,(R Z7713 u89 89),Z3191,Z3191⟩⟩,⟨⟨Z632,Z5011,Z632,Z632⟩,⟨(R u96 Z1654 96),Z6237,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2469 48),(R Z7121 u89 89),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3439,(R (R Z7814 u101 101) u119 119),Z3439,Z3439⟩⟩,⟨⟨Z922,Z5230,Z922,Z922⟩,⟨Z1927,(R (R Z6518 u89 89) u119 119),Z1927,Z1927⟩,⟨Z2768,(R (R Z7349 u89 89) u119 119),Z2768,Z2768⟩,Z3665⟩⟩,⟨⟨⟨Z165,Z4044,Z165,Z165⟩,⟨(R u74 Z1352 74),Z5585,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2205,Z6732,Z2205,Z2205⟩,⟨Z3044,(R Z7517 u89 89),Z3044,Z3044⟩⟩,⟨⟨Z404,Z4760,Z404,Z404⟩,⟨(R u96 Z1548 96),Z5852,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2347 u101 101),(R (R Z6859 u101 101) u119 119),(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3253,Z7739,Z3253,Z3253⟩⟩,⟨⟨Z671,Z5069,Z671,Z671⟩,⟨(R (R Z1737 u33 33) u50 50),Z6310,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2487 112),Z7142,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3491⟩,⟨⟨(R u116 (R u83 Z1022 83) 116),Z5265,(R u116 (R u83 Z1022 83) 116),(R u116 (R u83 Z1022 83) 116)⟩,⟨Z1993,(R Z6556 u119 119),Z1993,Z1993⟩,⟨Z2786,Z7378,Z2786,Z2786⟩,Z3715⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z4160,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u32 Z1419 32),Z5679,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2237,Z6770,Z2237,Z2237⟩,⟨Z3105,Z7538,Z3105,Z3105⟩⟩,⟨⟨Z530,Z4782,Z530,Z530⟩,⟨(R u32 Z1582 32),Z5943,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2385 112),(R Z7057 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3319,(R Z7765 u119 119),Z3319,Z3319⟩⟩,⟨⟨Z740,Z5133,Z740,Z740⟩,⟨(R u51 Z1785 51),Z6340,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u113 Z2557 113),Z7165,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3553⟩,⟨⟨(R u21 Z1102 21),Z5308,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u48 Z2047 48),(R Z6585 u119 119),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2866 u52 52),Z7410,(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z3813⟩⟩,⟨⟨⟨(R u70 (R Z296 u66 66) 70),Z4392,(R u70 (R Z296 u66 66) 70),(R u70 (R Z296 u66 66) 70)⟩,⟨(R u96 Z1457 96),Z5744,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2274 112),(R Z6798 u101 101),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3154,(R Z7692 u89 89),Z3154,Z3154⟩⟩,⟨⟨Z574,Z4902,Z574,Z574⟩,⟨(R u32 Z1636 32),Z6018,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2431 112),Z7079,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3351,Z7789,Z3351,Z3351⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5173,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u116 Z1850 116),(R Z6388 u119 119),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 (R Z2677 u115 115) 116),Z7305,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,Z3617⟩,⟨⟨(R u32 Z1203 32),Z5473,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6612 u101 101),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7452,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3881,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5540,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u74 Z2171 74),Z6688,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3005,Z7481,Z3005,Z3005⟩⟩,⟨⟨(R Z348 u67 67),Z4736,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1520 32),Z5814,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2319,Z6845,Z2319,Z2319⟩,⟨Z3207,(R (R Z7723 u89 89) u119 119),Z3207,Z3207⟩⟩,⟨⟨(R Z639 u9 9),Z5057,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1658 96),Z6256,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2474 112),(R Z7126 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3449,(R Z7823 u119 119),Z3449,Z3449⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5239,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R Z1948 u6 6),(R Z6526 u89 89),(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨Z2774,(R Z7358 u119 119),Z2774,Z2774⟩,Z3672⟩⟩,⟨⟨⟨Z187,Z4064,Z187,Z187⟩,⟨Z1363,Z5607,Z1363,Z1363⟩,⟨Z2223,Z6739,Z2223,Z2223⟩,⟨(R Z3050 u115 115),(R Z7521 u89 89),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u74 Z504 74),Z4764,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1558 96),Z5862,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2351 48),Z6864,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3262 u119 119),(R (R Z7744 u101 101) u119 119),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R u74 (R u70 Z702 70) 74),Z5077,(R u74 (R u70 Z702 70) 74),(R u74 (R u70 Z702 70) 74)⟩,⟨Z1759,Z6315,Z1759,Z1759⟩,⟨(R u113 Z2515 113),(R Z7147 u101 101),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3510⟩,⟨⟨(R u116 Z1028 116),Z5280,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z2021,Z6566,Z2021,Z2021⟩,⟨Z2796,(R Z7392 u119 119),Z2796,Z2796⟩,Z3741⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4176,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u32 Z1426 32),Z5701,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2247 48),Z6778,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3121,(R Z7544 u101 101),Z3121,Z3121⟩⟩,⟨⟨(R Z534 u9 9),Z4811,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1602 96),Z5970,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2402 48),Z7061,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3324,(R Z7771 u101 101),Z3324,Z3324⟩⟩,⟨⟨Z747,Z5140,Z747,Z747⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6360 u89 89),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z7169 u119 119),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3560⟩,⟨⟨(R u70 Z1140 70),Z5368,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u112 Z2061 112),Z6589,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2890 u119 119),(R Z7437 u89 89),(R Z2890 u119 119),(R Z2890 u119 119)⟩,Z3825⟩⟩,⟨⟨⟨Z305,Z4524,Z305,Z305⟩,⟨Z1476,Z5751,Z1476,Z1476⟩,⟨(R u112 Z2285 112),Z6804,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3158,(R (R Z7697 u89 89) u101 101),Z3158,Z3158⟩⟩,⟨⟨(R Z591 u10 10),Z4907,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1642 32),Z6113,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2435 112),Z7085,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3388,Z7794,Z3388,Z3388⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5185,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u116 Z1856 116),Z6398,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u113 Z2712 113),Z7311,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3632⟩,⟨⟨(R u32 Z1212 32),Z5479,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2134 u73 73),(R Z6620 u101 101),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z2978,(R Z7457 u119 119),Z2978,Z2978⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3980,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1309,Z5561,Z1309,Z1309⟩,⟨(R u74 Z2182 74),(R Z6694 u119 119),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R u51 Z3016 51),(R Z7485 u119 119),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z353,Z4743,Z353,Z353⟩,⟨(R u32 Z1530 32),Z5830,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2333,Z6849,Z2333,Z2333⟩,⟨Z3222,(R (R Z7729 u89 89) u119 119),Z3222,Z3222⟩⟩,⟨⟨Z647,Z5061,Z647,Z647⟩,⟨Z1712,Z6276,Z1712,Z1712⟩,⟨(R u112 Z2478 112),Z7130,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3455,(R Z7829 u119 119),Z3455,Z3455⟩⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z5257,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨Z1967,(R Z6538 u101 101),Z1967,Z1967⟩,⟨Z2778,Z7363,Z2778,Z2778⟩,Z3697⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4100,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R Z1385 u19 19),Z5644,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨Z2227,(R Z6744 u119 119),Z2227,Z2227⟩,⟨(R Z3077 u52 52),(R Z7527 u119 119),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4769,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1573 32),Z5869,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2361 48),Z6868,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7749,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u74 (R u70 Z714 70) 74),Z5097,(R u74 (R u70 Z714 70) 74),(R u74 (R u70 Z714 70) 74)⟩,⟨(R Z1763 u66 66),Z6324,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z7151 u101 101),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z3521⟩,⟨⟨(R u21 Z1044 21),Z5290,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z2028 u119 119),(R Z6570 u101 101),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u51 Z2806 51),Z7401,(R u51 Z2806 51),(R u51 Z2806 51)⟩,Z3760⟩⟩,⟨⟨⟨(R u70 Z282 70),Z4196,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨(R u96 Z1440 96),Z5712,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2254 48),(R Z6785 u101 101),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7551,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z548,Z4854,Z548,Z548⟩,⟨(R u96 Z1606 96),Z5993,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2406 48),Z7067,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3328,(R Z7775 u101 101),Z3328,Z3328⟩⟩,⟨⟨Z764,Z5144,Z764,Z764⟩,⟨Z1822,Z6365,Z1822,Z1822⟩,⟨(R u116 Z2669 116),Z7293,(R u116 Z2669 116),(R u116 Z2669 116)⟩,Z3572⟩,⟨⟨(R u21 Z1151 21),Z5423,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u112 Z2070 112),Z6593,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2930 113),(R Z7443 u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3829⟩⟩,⟨⟨⟨Z318,Z4600,Z318,Z318⟩,⟨(R u21 Z1484 21),Z5785,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2302,(R (R Z6831 u89 89) u101 101),Z2302,Z2302⟩,⟨Z3176,(R Z7702 u89 89),Z3176,Z3176⟩⟩,⟨⟨Z616,Z4913,Z616,Z616⟩,⟨(R u96 Z1646 96),Z6133,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2457 48),Z7090,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3395,(R Z7800 u101 101),Z3395,Z3395⟩⟩,⟨⟨Z883,Z5197,Z883,Z883⟩,⟨(R u116 Z1864 116),(R Z6497 u89 89),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2750,(R Z7316 u119 119),Z2750,Z2750⟩,Z3641⟩,⟨⟨(R u32 Z1219 32),Z5487,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2141,Z6633,Z2141,Z2141⟩,⟨Z2985,(R Z7461 u101 101),Z2985,Z2985⟩,Z3869⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3874,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z1236 96),Z5505,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2159 u10 10),Z6644,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2994,Z7469,Z2994,Z2994⟩⟩,⟨⟨Z326,Z4668,Z326,Z326⟩,⟨Z1508,Z5803,Z1508,Z1508⟩,⟨Z2310,(R Z6837 u89 89),Z2310,Z2310⟩,⟨Z3184,(R (R (R Z7708 u89 89) u101 101) u119 119),Z3184,Z3184⟩⟩,⟨⟨Z626,Z5001,Z626,Z626⟩,⟨(R u96 Z1651 96),(R Z6156 u119 119),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2466 48),(R Z7118 u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3433,(R Z7811 u101 101),Z3433,Z3433⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5221,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z6508 u89 89),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z7345 u89 89) u101 101),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3658⟩⟩,⟨⟨⟨Z159,Z4024,Z159,Z159⟩,⟨(R Z1330 u10 10),Z5580,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2202,Z6708,Z2202,Z2202⟩,⟨Z3031,(R Z7513 u89 89),Z3031,Z3031⟩⟩,⟨⟨Z386,Z4756,Z386,Z386⟩,⟨(R u32 Z1535 32),Z5837,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2343 u101 101),Z6855,(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3235,Z7736,Z3235,Z3235⟩⟩,⟨⟨(R Z667 u73 73),Z5066,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6295,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2483 112),Z7138,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3465⟩,⟨⟨(R u83 Z1018 83),Z5262,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨Z1977,Z6551,Z1977,Z1977⟩,⟨Z2783,(R (R Z7373 u101 101) u119 119),Z2783,Z2783⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4144,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u83 Z1406 83),Z5658,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z2234,Z6765,Z2234,Z2234⟩,⟨(R u116 Z3092 116),(R Z7535 u119 119),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z519,Z4777,Z519,Z519⟩,⟨(R u32 Z1578 32),Z5895,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2376 112),Z6882,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7761,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z737,Z5116,Z737,Z737⟩,⟨(R u51 Z1775 51),(R Z6334 u119 119),(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u113 Z2554 113),Z7157,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3531⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z5304,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨(R u48 Z2041 48),Z6575,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2844,(R Z7407 u119 119),Z2844,Z2844⟩,Z3784⟩⟩,⟨⟨⟨(R u70 Z293 70),Z4232,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨(R u96 Z1451 96),Z5731,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2266,(R Z6795 u89 89),Z2266,Z2266⟩,⟨Z3145,(R Z7688 u89 89),Z3145,Z3145⟩⟩,⟨⟨(R Z563 u67 67),Z4875,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1629 32),Z6012,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2428 112),(R Z7074 u101 101),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3337,Z7781,Z3337,Z3337⟩⟩,⟨⟨Z774,Z5160,Z774,Z774⟩,⟨Z1846,Z6376,Z1846,Z1846⟩,⟨(R u116 Z2674 116),Z7302,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3614⟩,⟨⟨(R u83 Z1180 83),Z5453,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z2084,(R Z6602 u101 101),Z2084,Z2084⟩,⟨Z2959,(R Z7449 u119 119),Z2959,Z2959⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3878,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 Z1244 96),Z5534,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2167,Z6680,Z2167,Z2167⟩,⟨Z2998,Z7473,Z2998,Z2998⟩⟩,⟨⟨Z342,Z4732,Z342,Z342⟩,⟨(R Z1516 u85 85),Z5811,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2314,Z6841,Z2314,Z2314⟩,⟨Z3193,(R (R Z7714 u89 89) u119 119),Z3193,Z3193⟩⟩,⟨⟨Z633,Z5028,Z633,Z633⟩,⟨(R u96 Z1655 96),Z6240,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2471 48),(R Z7123 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3445,(R Z7815 u101 101),Z3445,Z3445⟩⟩,⟨⟨Z927,Z5233,Z927,Z927⟩,⟨Z1929,(R (R Z6519 u89 89) u119 119),Z1929,Z1929⟩,⟨Z2769,(R Z7352 u89 89),Z2769,Z2769⟩,Z3666⟩⟩,⟨⟨⟨Z184,Z4052,Z184,Z184⟩,⟨(R u74 Z1353 74),Z5586,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2209,Z6734,Z2209,Z2209⟩,⟨(R Z3046 u115 115),(R (R Z7518 u89 89) u119 119),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u74 Z497 74),Z4761,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1549 96),Z5858,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2348,(R Z6860 u101 101),Z2348,Z2348⟩,⟨(R Z3258 u119 119),Z7740,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R Z694 u10 10),Z5070,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1749,Z6312,Z1749,Z1749⟩,⟨(R u113 Z2507 113),Z7143,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3493⟩,⟨⟨(R u83 Z1023 83),Z5266,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z1996,Z6560,Z1996,Z1996⟩,⟨(R u51 Z2792 51),(R Z7379 u119 119),(R u51 Z2792 51),(R u51 Z2792 51)⟩,Z3725⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z4164,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u32 Z1420 32),Z5686,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2238,Z6774,Z2238,Z2238⟩,⟨Z3108,(R Z7539 u101 101),Z3108,Z3108⟩⟩,⟨⟨Z531,Z4783,Z531,Z531⟩,⟨(R u96 Z1599 96),Z5951,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2386 112),Z7058,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3321,Z7767,Z3321,Z3321⟩⟩,⟨⟨Z741,Z5137,Z741,Z741⟩,⟨(R Z1787 u33 33),Z6342,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u113 Z2558 113),Z7166,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3555⟩,⟨⟨(R u21 Z1104 21),Z5309,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u48 Z2048 48),(R Z6586 u119 119),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u116 Z2878 116),(R Z7434 u89 89),(R u116 Z2878 116),(R u116 Z2878 116)⟩,Z3817⟩⟩,⟨⟨⟨(R u70 (R Z298 u66 66) 70),Z4440,(R u70 (R Z298 u66 66) 70),(R u70 (R Z298 u66 66) 70)⟩,⟨Z1466,Z5745,Z1466,Z1466⟩,⟨(R u112 Z2275 112),Z6799,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3155,(R (R Z7693 u89 89) u119 119),Z3155,Z3155⟩⟩,⟨⟨(R Z586 u10 10),Z4903,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u32 Z1637 32),Z6022,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2432 112),Z7080,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3352,Z7790,Z3352,Z3352⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5178,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1851,Z6390,Z1851,Z1851⟩,⟨(R u116 (R Z2678 u115 115) 116),Z7306,(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,Z3618⟩,⟨⟨(R u32 Z1206 32),Z5476,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2110,(R (R Z6613 u101 101) u119 119),Z2110,Z2110⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7453 u101 101),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3885,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5541,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u74 Z2172 74),(R Z6689 u119 119),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R u51 Z3007 51),Z7482,(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨(R Z349 u67 67),Z4737,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1521 32),Z5815,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2327,Z6846,Z2327,Z2327⟩,⟨Z3208,(R Z7724 u89 89),Z3208,Z3208⟩⟩,⟨⟨(R Z641 u9 9),Z5058,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6262 u101 101),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2475 112),(R Z7127 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3451,Z7825,Z3451,Z3451⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5242,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R Z1950 u6 6),(R Z6528 u89 89),(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨Z2775,Z7360,Z2775,Z2775⟩,Z3675⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4072,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1372,Z5624,Z1372,Z1372⟩,⟨Z2224,(R Z6740 u101 101),Z2224,Z2224⟩,⟨(R Z3051 u115 115),Z7522,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4766,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1559 96),Z5864,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2352 48),(R Z6865 u119 119),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3264,(R Z7745 u101 101),Z3264,Z3264⟩⟩,⟨⟨(R u74 Z703 74),Z5083,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R Z1760 u66 66),(R Z6317 u101 101),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u113 Z2516 113),(R (R Z7148 u101 101) u119 119),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3514⟩,⟨⟨(R u116 Z1030 116),Z5284,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z2024 u101 101) u119 119),Z6567,(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨Z2797,(R Z7393 u119 119),Z2797,Z2797⟩,Z3756⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4184,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u32 Z1430 32),Z5704,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2248 48),Z6779,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7545 u101 101),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R Z536 u9 9),Z4848,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1603 96),Z5976,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2403 48),Z7063,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3325,(R (R Z7772 u101 101) u119 119),Z3325,Z3325⟩⟩,⟨⟨Z748,Z5141,Z748,Z748⟩,⟨(R (R Z1815 u67 67) u115 115),Z6361,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R (R u51 (R Z2600 u19 19) 51) u52 52),Z7170,(R (R u51 (R Z2600 u19 19) 51) u52 52),(R (R u51 (R Z2600 u19 19) 51) u52 52)⟩,Z3561⟩,⟨⟨(R u70 Z1141 70),Z5372,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u112 Z2064 112),Z6590,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2921 113),(R Z7439 u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3826⟩⟩,⟨⟨⟨Z308,Z4536,Z308,Z308⟩,⟨(R u21 Z1477 21),Z5752,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u112 Z2286 112),Z6805,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3163,(R Z7698 u89 89),Z3163,Z3163⟩⟩,⟨⟨(R u74 Z593 74),Z4910,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1643 96),Z6114,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2436 112),Z7086,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3392,Z7795,Z3392,Z3392⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5186,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u116 Z1858 116),Z6400,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2734,(R Z7312 u101 101),Z2734,Z2734⟩,Z3635⟩,⟨⟨(R u32 Z1215 32),Z5480,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2135 u73 73),(R Z6624 u101 101),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z2979,Z7458,Z2979,Z2979⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨Z141,Z3984,Z141,Z141⟩,⟨Z1312,Z5562,Z1312,Z1312⟩,⟨Z2183,(R Z6696 u119 119),Z2183,Z2183⟩,⟨(R u51 Z3017 51),Z7486,(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨(R Z377 u6 6),Z4746,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R u32 Z1531 32),Z5831,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2334,Z6851,Z2334,Z2334⟩,⟨Z3225,(R Z7730 u89 89),Z3225,Z3225⟩⟩,⟨⟨Z658,Z5062,Z658,Z658⟩,⟨Z1723,Z6282,Z1723,Z1723⟩,⟨(R u112 Z2479 112),(R Z7133 u119 119),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3456,(R Z7843 u119 119),Z3456,Z3456⟩⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5258,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨(R u70 Z1968 70),(R Z6540 u101 101),(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨Z2779,Z7365,Z2779,Z2779⟩,Z3699⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4104,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u83 Z1394 83),Z5645,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨Z2229,Z6745,Z2229,Z2229⟩,⟨(R Z3078 u52 52),Z7530,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4770,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1574 32),Z5870,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2362 48),Z6876,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7750 u119 119),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u74 (R u70 Z715 70) 74),Z5100,(R u74 (R u70 Z715 70) 74),(R u74 (R u70 Z715 70) 74)⟩,⟨Z1765,Z6329,Z1765,Z1765⟩,⟨(R u116 (R u113 Z2550 113) 116),Z7153,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3522⟩,⟨⟨(R u21 Z1050 21),Z5291,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R (R Z2029 u101 101) u119 119),(R Z6571 u101 101),(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,⟨Z2807,Z7402,Z2807,Z2807⟩,Z3761⟩⟩,⟨⟨⟨(R u70 Z283 70),Z4204,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨(R u96 Z1444 96),Z5720,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2255 48),Z6786,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3132,(R Z7557 u119 119),Z3132,Z3132⟩⟩,⟨⟨Z557,Z4857,Z557,Z557⟩,⟨(R u96 Z1607 96),Z5994,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2407 48),Z7068,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3331,Z7777,Z3331,Z3331⟩⟩,⟨⟨Z765,Z5145,Z765,Z765⟩,⟨Z1833,Z6368,Z1833,Z1833⟩,⟨(R u116 Z2670 116),(R Z7296 u89 89),(R u116 Z2670 116),(R u116 Z2670 116)⟩,Z3575⟩,⟨⟨(R u21 Z1162 21),Z5427,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u112 Z2071 112),Z6594,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2933 113),Z7444,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3830⟩⟩,⟨⟨⟨Z320,Z4620,Z320,Z320⟩,⟨Z1485,Z5792,Z1485,Z1485⟩,⟨Z2305,(R Z6832 u89 89),Z2305,Z2305⟩,⟨Z3179,(R Z7703 u89 89),Z3179,Z3179⟩⟩,⟨⟨Z618,Z4915,Z618,Z618⟩,⟨(R u96 Z1647 96),Z6135,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2458 48),(R Z7091 u119 119),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3397,(R Z7802 u101 101),Z3397,Z3397⟩⟩,⟨⟨Z894,Z5203,Z894,Z894⟩,⟨Z1866,(R Z6498 u89 89),Z1866,Z1866⟩,⟨Z2754,Z7318,Z2754,Z2754⟩,Z3644⟩,⟨⟨(R u32 Z1221 32),Z5493,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2144,Z6635,Z2144,Z2144⟩,⟨Z2988,(R (R Z7464 u101 101) u119 119),Z2988,Z2988⟩,Z3870⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z3875,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨(R u96 Z1238 96),Z5507,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2162 u10 10),Z6646,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2995,(R Z7470 u119 119),Z2995,Z2995⟩⟩,⟨⟨Z328,Z4688,Z328,Z328⟩,⟨(R (R Z1513 u85 85) u89 89),Z5807,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2311,(R Z6838 u89 89),Z2311,Z2311⟩,⟨Z3189,(R (R Z7710 u89 89) u101 101),Z3189,Z3189⟩⟩,⟨⟨Z627,Z5007,Z627,Z627⟩,⟨(R u96 Z1652 96),Z6168,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2467 48),(R Z7119 u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3434,(R (R Z7812 u101 101) u119 119),Z3434,Z3434⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5224,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1924,(R Z6516 u89 89),Z1924,Z1924⟩,⟨Z2763,(R Z7346 u89 89),Z2763,Z2763⟩,Z3661⟩⟩,⟨⟨⟨Z161,Z4028,Z161,Z161⟩,⟨(R Z1333 u10 10),Z5582,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2203,Z6710,Z2203,Z2203⟩,⟨Z3032,(R (R Z7514 u89 89) u101 101),Z3032,Z3032⟩⟩,⟨⟨(R u70 Z391 70),Z4757,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u96 Z1546 96),Z5845,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2345 u101 101),(R Z6856 u101 101),(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3236,(R Z7737 u119 119),Z3236,Z3236⟩⟩,⟨⟨(R Z669 u73 73),Z5067,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z6306 u89 89),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2484 112),Z7140,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3467⟩,⟨⟨(R u116 (R u83 Z1019 83) 116),Z5263,(R u116 (R u83 Z1019 83) 116),(R u116 (R u83 Z1019 83) 116)⟩,⟨Z1989,Z6552,Z1989,Z1989⟩,⟨Z2784,(R Z7374 u101 101),Z2784,Z2784⟩,Z3708⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4148,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R Z1409 u89 89),Z5662,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2235,(R Z6768 u89 89),Z2235,Z2235⟩,⟨(R u116 Z3093 116),Z7536,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z522,Z4779,Z522,Z522⟩,⟨(R u32 Z1580 32),Z5926,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2377 112),Z7053,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3317,(R Z7763 u119 119),Z3317,Z3317⟩⟩,⟨⟨Z738,Z5122,Z738,Z738⟩,⟨(R u51 Z1782 51),(R Z6336 u119 119),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u113 Z2555 113),(R Z7163 u119 119),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3533⟩,⟨⟨Z1095,Z5305,Z1095,Z1095⟩,⟨(R u48 Z2044 48),Z6583,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2864,Z7408,Z2864,Z2864⟩,Z3787⟩⟩,⟨⟨⟨(R u70 (R Z294 u66 66) 70),Z4240,(R u70 (R Z294 u66 66) 70),(R u70 (R Z294 u66 66) 70)⟩,⟨(R u96 Z1452 96),Z5733,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2269 112),Z6796,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3152,(R (R Z7689 u89 89) u101 101),Z3152,Z3152⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4878,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1632 32),(R Z6014 u119 119),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2429 112),Z7077,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3339,(R Z7787 u119 119),Z3339,Z3339⟩⟩,⟨⟨Z775,Z5164,Z775,Z775⟩,⟨(R u116 Z1847 116),Z6384,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 (R Z2675 u115 115) 116),(R Z7303 u119 119),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,Z3615⟩,⟨⟨(R u83 Z1191 83),Z5455,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6604 u101 101),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2962,Z7450,Z2962,Z2962⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u6 6) u10 10),Z3879,(R (R Z61 u6 6) u10 10),(R (R Z61 u6 6) u10 10)⟩,⟨(R u96 Z1245 96),Z5537,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u74 Z2169 74),Z6684,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2999,(R Z7479 u119 119),Z2999,Z2999⟩⟩,⟨⟨Z346,Z4733,Z346,Z346⟩,⟨(R (R Z1517 u85 85) u89 89),Z5812,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2315,Z6843,Z2315,Z2315⟩,⟨Z3201,(R Z7716 u89 89),Z3201,Z3201⟩⟩,⟨⟨Z634,Z5053,Z634,Z634⟩,⟨(R u96 Z1656 96),(R Z6252 u89 89),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2472 112),(R (R Z7124 u89 89) u119 119),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3446,(R Z7816 u101 101),Z3446,Z3446⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5234,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1930,(R (R Z6520 u89 89) u119 119),Z1930,Z1930⟩,⟨Z2770,Z7353,Z2770,Z2770⟩,Z3668⟩⟩,⟨⟨⟨Z185,Z4056,Z185,Z185⟩,⟨(R Z1355 u89 89),Z5597,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2217,(R Z6737 u89 89),Z2217,Z2217⟩,⟨(R Z3047 u115 115),(R Z7519 u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u74 Z498 74),Z4762,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1556 96),Z5859,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2349 48),(R Z6861 u101 101),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3260,(R Z7741 u101 101),Z3260,Z3260⟩⟩,⟨⟨(R Z695 u6 6),Z5071,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1750,Z6313,Z1750,Z1750⟩,⟨(R u113 Z2508 113),Z7144,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3495⟩,⟨⟨(R u116 (R u83 Z1024 83) 116),Z5267,(R u116 (R u83 Z1024 83) 116),(R u116 (R u83 Z1024 83) 116)⟩,⟨Z1997,Z6564,Z1997,Z1997⟩,⟨(R u51 Z2794 51),(R Z7388 u119 119),(R u51 Z2794 51),(R u51 Z2794 51)⟩,Z3733⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z4168,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u32 Z1424 32),Z5692,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2240,(R Z6775 u119 119),Z2240,Z2240⟩,⟨Z3109,(R (R Z7542 u101 101) u119 119),Z3109,Z3109⟩⟩,⟨⟨Z532,Z4802,Z532,Z532⟩,⟨(R u96 Z1600 96),Z5966,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2388 112),Z7059,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3322,Z7768,Z3322,Z3322⟩⟩,⟨⟨Z743,Z5138,Z743,Z743⟩,⟨Z1796,Z6346,Z1796,Z1796⟩,⟨(R u51 (R u49 Z2586 49) 51),(R Z7167 u119 119),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,Z3557⟩,⟨⟨(R Z1121 u6 6),Z5312,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨(R u48 Z2050 48),(R Z6587 u119 119),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u116 Z2879 116),(R Z7435 u89 89),(R u116 Z2879 116),(R u116 Z2879 116)⟩,Z3823⟩⟩,⟨⟨⟨(R u70 (R Z299 u66 66) 70),Z4508,(R u70 (R Z299 u66 66) 70),(R u70 (R Z299 u66 66) 70)⟩,⟨(R u21 Z1471 21),Z5746,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u112 Z2279 112),Z6801,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3156,(R Z7695 u89 89),Z3156,Z3156⟩⟩,⟨⟨(R Z588 u10 10),Z4904,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1638 32),Z6026,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2433 112),Z7081,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3384,(R Z7791 u119 119),Z3384,Z3384⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5183,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u116 Z1852 116),Z6392,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 (R Z2679 u115 115) 116),(R Z7309 u89 89),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,Z3619⟩,⟨⟨(R u32 Z1209 32),Z5477,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2131 u73 73),(R (R Z6616 u101 101) u119 119),(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7454,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3886,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5555,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2176,(R Z6691 u119 119),Z2176,Z2176⟩,⟨(R u51 Z3008 51),(R Z7483 u119 119),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨(R Z351 u67 67),Z4740,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1522 32),Z5816,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2328,Z6847,Z2328,Z2328⟩,⟨Z3210,(R (R Z7727 u89 89) u119 119),Z3210,Z3210⟩⟩,⟨⟨(R Z643 u9 9),Z5059,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6266,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2476 112),Z7128,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3452,(R Z7827 u119 119),Z3452,Z3452⟩⟩,⟨⟨(R u83 Z967 83),Z5247,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R u70 Z1963 70),(R Z6532 u89 89),(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨Z2776,Z7361,Z2776,Z2776⟩,Z3677⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4088,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1376,Z5631,Z1376,Z1376⟩,⟨Z2225,Z6741,Z2225,Z2225⟩,⟨Z3052,(R Z7523 u101 101),Z3052,Z3052⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4767,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1561 96),Z5865,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2359 48),Z6866,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7746 u101 101),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u74 Z704 74),Z5091,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R Z1761 u66 66),(R Z6318 u101 101),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u113 Z2518 113),(R Z7149 u101 101),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3517⟩,⟨⟨(R u116 Z1031 116),Z5287,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R Z2026 u101 101) u119 119),Z6568,(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,⟨(R u51 Z2804 51),(R Z7394 u119 119),(R u51 Z2804 51),(R u51 Z2804 51)⟩,Z3758⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4188,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u32 Z1431 32),Z5706,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2249 48),Z6783,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3128 u57 57),(R Z7548 u119 119),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨(R Z538 u9 9),Z4850,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1604 96),Z5990,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2404 48),(R Z7064 u119 119),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3326,(R Z7773 u101 101),Z3326,Z3326⟩⟩,⟨⟨Z749,Z5142,Z749,Z749⟩,⟨(R (R Z1817 u67 67) u115 115),Z6362,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u116 Z2667 116),Z7171,(R u116 Z2667 116),(R u116 Z2667 116)⟩,Z3564⟩,⟨⟨(R Z1143 u85 85),Z5414,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u112 Z2065 112),Z6591,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2924 113),(R (R Z7440 u89 89) u119 119),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3827⟩⟩,⟨⟨⟨Z309,Z4548,Z309,Z309⟩,⟨(R u21 Z1480 21),Z5760,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2295,(R Z6829 u89 89),Z2295,Z2295⟩,⟨Z3165,(R Z7700 u89 89),Z3165,Z3165⟩⟩,⟨⟨(R u74 Z605 74),Z4911,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1644 96),Z6116,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2437 112),(R Z7087 u101 101),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3393,(R Z7798 u101 101),Z3393,Z3393⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5189,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u116 Z1860 116),(R Z6494 u89 89),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2748,Z7313,Z2748,Z2748⟩,Z3637⟩,⟨⟨(R u32 Z1216 32),Z5484,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2136,(R Z6626 u101 101),Z2136,Z2136⟩,⟨Z2983,Z7459,Z2983,Z2983⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨Z146,Z3988,Z146,Z146⟩,⟨Z1314,Z5564,Z1314,Z1314⟩,⟨Z2189,(R Z6698 u119 119),Z2189,Z2189⟩,⟨(R u51 Z3019 51),Z7487,(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z378,Z4747,Z378,Z378⟩,⟨(R u32 Z1532 32),Z5832,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2337,(R Z6852 u119 119),Z2337,Z2337⟩,⟨Z3226,(R Z7732 u89 89),Z3226,Z3226⟩⟩,⟨⟨Z659,Z5063,Z659,Z659⟩,⟨Z1725,Z6288,Z1725,Z1725⟩,⟨(R u112 Z2480 112),Z7135,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3460,(R Z7844 u119 119),Z3460,Z3460⟩⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5259,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨(R u70 Z1969 70),Z6542,(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨Z2780,Z7367,Z2780,Z2780⟩,Z3701⟩⟩,⟨⟨⟨Z194,Z4116,Z194,Z194⟩,⟨(R u83 Z1395 83),Z5646,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2230,Z6746,Z2230,Z2230⟩,⟨(R u116 Z3080 116),(R Z7531 u101 101),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z512,Z4771,Z512,Z512⟩,⟨(R u32 Z1575 32),Z5871,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2363 48),(R Z6878 u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7751,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z724,Z5101,Z724,Z724⟩,⟨Z1770,Z6330,Z1770,Z1770⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z7154 u119 119),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3524⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5293,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R u48 Z2032 48),(R Z6572 u101 101),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2811 u53 53),(R Z7403 u101 101),(R Z2811 u53 53),(R Z2811 u53 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u70 Z287 70),Z4212,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R u96 Z1445 96),Z5724,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2259 48),(R Z6789 u119 119),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3133,(R Z7561 u119 119),Z3133,Z3133⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4858,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1608 96),Z5996,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2408 48),(R Z7071 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3333,(R Z7778 u119 119),Z3333,Z3333⟩⟩,⟨⟨Z771,Z5146,Z771,Z771⟩,⟨(R Z1839 u52 52),(R Z6370 u101 101),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 Z2671 116),Z7298,(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3579⟩,⟨⟨(R u21 Z1163 21),Z5429,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u112 Z2073 112),Z6597,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2936 113),(R Z7445 u101 101),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3831⟩⟩,⟨⟨⟨Z322,Z4628,Z322,Z322⟩,⟨(R u21 Z1486 21),Z5794,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2306,(R Z6834 u89 89),Z2306,Z2306⟩,⟨Z3180,(R Z7704 u89 89),Z3180,Z3180⟩⟩,⟨⟨Z620,Z4916,Z620,Z620⟩,⟨(R u96 Z1648 96),Z6136,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2461 48),Z7092,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3399,(R (R Z7808 u101 101) u119 119),Z3399,Z3399⟩⟩,⟨⟨(R Z904 u17 17),Z5211,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1873,(R Z6499 u89 89),Z1873,Z1873⟩,⟨(R (R Z2755 u50 50) u53 53),Z7319,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3651⟩,⟨⟨(R u96 Z1229 96),Z5499,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2150,Z6636,Z2150,Z2150⟩,⟨Z2989,(R Z7465 u101 101),Z2989,Z2989⟩,Z3871⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28587 ok28587)
