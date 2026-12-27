import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s16837 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9002650696090946486284) (lf 90117) (lf 90117)) (node (lf 3825639449) (lf 1107996566927245386) (lf 3825639449) (lf 3825639449)) (lf 1126021967399051474) (lf 3195187)) (node (node (lf 7526974222789667537028) (lf 82470351618070) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 1548465) (lf 1876165) (lf 3277179)) (node (node (lf 1677910025) (lf 1126029657402867738) (lf 1677910025) (lf 1677910025)) (lf 100344827939109294114947084) (lf 136905641074869) (lf 9371783744745506291740)) (node (node (lf 11879653543) (lf 134153975529546) (lf 11879653543) (lf 11879653543)) (lf 64327135158341) (lf 9445872513900345000124) (lf 88520753217558))) (node (node (node (lf 13221568645) (lf 9396142092) (lf 13221568645) (lf 13221568645)) (node (lf 67623924949019) (lf 1126034055449444462) (lf 67623924949019) (lf 67623924949019)) (lf 14832804045) (lf 3178821)) (node (node (lf 113811198697611) (lf 82470351814678) (lf 113811198697611) (lf 113811198697611)) (lf 117111747322053) (lf 16846266603) (lf 878304192522305566)) (node (node (lf 10404369013426366930954) (lf 7453367402570055188518) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 8707854109071898132676) (lf 136905775538359) (lf 6862999530218191224862)) (node (node (lf 97318524477583) (lf 137454792163436) (lf 97318524477583) (lf 97318524477583)) (lf 47834326425623) (lf 2105599) (lf 111061479784522))) (node (node (node (lf 22541666230281) (lf 9529671694) (lf 22541666230281) (lf 22541666230281)) (lf 16980091067) (lf 17114587343) (lf 3195219)) (node (node (lf 7674638256168252850312) (lf 91266847391770) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 44535120453701) (lf 139104127590573) (lf 7822338305145354944536)) (node (node (lf 86441664369572614550765582) (lf 1107976775717945382) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 999913480378728646) (lf 136905775554777) (lf 8043708244528061857822)) (node (node (lf 11879686289) (lf 1062964968028782642) (lf 11879686289) (lf 11879686289)) (lf 5973401685) (lf 3178761) (lf 9076473698983914684424))) (node (node (node (lf 5033271307) (lf 135249460641806) (lf 5033271307) (lf 5033271307)) (lf 17114325179) (lf 1810641) (lf 3457393)) (node (node (lf 30238247673863) (lf 1107993268392067098) (lf 30238247673863) (lf 30238247673863)) (lf 1486237360156401674) (lf 1153054011597390000) (lf 6862963500321660567580)) (node (node (lf 12148121769) (lf 129755526299716) (lf 12148121769) (lf 12148121769)) (lf 1728595) (lf 9372081034555501134010) (lf 8043618184630142189620)) (node (node (lf 31339772796951) (lf 1098986069003452484) (lf 31339772796951) (lf 31339772796951)) (lf 51133398212635) (lf 3277079) (lf 135249057988616)))) (node (node (node (node (lf 1204363) (lf 1062926485121351692) (lf 1204363) (lf 1204363)) (node (lf 12416639157) (lf 1107996566927294538) (lf 12416639157) (lf 12416639157)) (lf 6241869901) (lf 3359031)) (node (node (lf 7527046286980976582788) (lf 747680008495218710) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 1450145) (lf 860199) (lf 3441021)) (node (node (lf 972865490711134344) (lf 107763280150566) (lf 972865490711134344) (lf 972865490711134344)) (lf 121509793849541) (lf 9298276040563618513108) (lf 8043735265026314502172)) (node (node (lf 12416524425) (lf 129756465823826) (lf 12416524425) (lf 12416524425)) (lf 119311307530437) (lf 115457138711704186634616894) (lf 1125988427595989014))) (node (node (node (lf 1006706695) (lf 76972793675788) (lf 1006706695) (lf 1006706695)) (lf 4094124085) (lf 6376087639) (lf 3293509)) (node (node (lf 927837190414786698) (lf 9076680872263355498518) (lf 927837190414786698) (lf 927837190414786698)) (lf 8412634141899923931268) (lf 1941613) (lf 8043483056850111528976)) (node (node (lf 4093878299) (lf 9224254833649393369126) (lf 4093878299) (lf 4093878299)) (lf 1695823) (lf 140204310421719) (lf 7379535385880762466334)) (node (node (lf 104465417232526) (lf 135256305746036) (lf 104465417232526) (lf 104465417232526)) (lf 135804250415315) (lf 3162371) (lf 137449758998638))) (node (node (node (lf 79791760605869319544422404) (lf 7231871352502177021966) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 16980091053) (lf 778329) (lf 3342675)) (node (node (lf 1946361861) (lf 13288128538) (lf 1946361861) (lf 1946361861)) (lf 99135754527527676485877768) (lf 8855504637150434525356) (lf 7379409283991684235292)) (node (node (lf 855771900802154638) (lf 1107976775717994534) (lf 855771900802154638) (lf 855771900802154638)) (lf 5436465169) (lf 2056315) (lf 9150566932148176764958)) (node (node (lf 32439284441139) (lf 135247849914418) (lf 32439284441139) (lf 32439284441139)) (lf 8120901657) (lf 3244303) (lf 74774172876808))) (node (node (node (lf 9597722763) (lf 882783599672721422) (lf 9597722763) (lf 9597722763)) (lf 12819226783) (lf 1712289) (lf 3277173)) (node (node (lf 10256777044238889312262) (lf 108859033698330) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 129206509461643) (lf 16846348531) (lf 8043564128240474112028)) (node (node (lf 125355869667460) (lf 137452107808836) (lf 125355869667460) (lf 125355869667460)) (lf 185823505596499) (lf 9372076526007534436538) (lf 8043708259921224646714)) (node (node (lf 93694038668630720082395158) (lf 7748542346939895201862) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 52232909840411) (lf 3277083) (lf 1107960283043086344)))) (node (node (node (node (lf 872488965) (lf 747674511339733004) (lf 872488965) (lf 872488965)) (node (lf 12416622761) (lf 1108000964973805650) (lf 12416622761) (lf 12416622761)) (lf 6241820701) (lf 3350935)) (node (node (lf 43432789811215) (lf 10066739222) (lf 43432789811215) (lf 43432789811215)) (lf 1663171) (lf 974919) (lf 3359103)) (node (node (lf 32437673631771) (lf 11140972582) (lf 32437673631771) (lf 32437673631771)) (lf 121509793849485) (lf 9298276040562678857908) (lf 9298140883638609985564)) (node (node (lf 15906250925) (lf 15838576744) (lf 15906250925) (lf 15906250925)) (lf 134704470319301) (lf 1153061709118619870) (lf 1319016))) (node (node (node (lf 2617368583) (lf 9076680866765797359628) (lf 2617368583) (lf 2617368583)) (lf 4094074909) (lf 8523604055) (lf 3195211)) (node (node (lf 82208726765350394861289480) (lf 82470754910230) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 4899528711) (lf 132507057873101) (lf 5829873772398985314328)) (node (node (lf 120958896832669) (lf 9076707902657212792870) (lf 120958896832669) (lf 120958896832669)) (lf 61029271330831) (lf 1117028513516011702) (lf 7896044219945569435678)) (node (node (lf 3288670225) (lf 107759119401010) (lf 3288670225) (lf 3288670225)) (lf 135804653068499) (lf 3285391) (lf 9076428662987640897544))) (node (node (node (lf 110512261243017) (lf 9076545759876487626766) (lf 110512261243017) (lf 110512261243017)) (lf 8523341883) (lf 1056857) (lf 3375457)) (node (node (lf 3557007365) (lf 901146) (lf 3557007365) (lf 3557007365)) (lf 119310502125705) (lf 8523751535) (lf 7895918118056491204636)) (node (node (lf 1318945) (lf 13556596786) (lf 1318945) (lf 1318945)) (lf 14027448525) (lf 69827243499579) (lf 8043618180232095678508)) (node (node (lf 1482805) (lf 135247849963570) (lf 1482805) (lf 1482805)) (lf 14564384921) (lf 3457297) (lf 9127215112))) (node (node (node (lf 1155085) (lf 78072708399118) (lf 1155085) (lf 1155085)) (lf 516145) (lf 1876163) (lf 3424633)) (node (node (lf 100615985488019) (lf 111058056986650) (lf 100615985488019) (lf 100615985488019)) (lf 8634058123378647646346) (lf 2007157) (lf 8043600157037493141532)) (node (node (lf 100617059377319) (lf 13288456262) (lf 100617059377319) (lf 100617059377319)) (lf 133605092909203) (lf 114852675792889672658288700) (lf 9150566947541339553850)) (node (node (lf 105015642742935) (lf 9224317901636362715206) (lf 105015642742935) (lf 105015642742935)) (lf 67626072629275) (lf 3490079) (lf 909801898902110216)))) (node (node (node (node (lf 4630618117) (lf 111060070252556) (lf 4630618117) (lf 4630618117)) (node (lf 16711622809) (lf 1108015258624966764) (lf 16711622809) (lf 16711622809)) (lf 14832853205) (lf 3473729)) (node (node (lf 96216999387275) (lf 10067230742) (lf 96216999387275) (lf 96216999387275)) (lf 11953868503918762827780) (lf 7584161865) (lf 3539327)) (node (node (lf 32437673615371) (lf 945847186716246054) (lf 32437673615371) (lf 32437673615371)) (lf 130306960629957) (lf 8121147479) (lf 8043555122140730982430)) (node (node (lf 1062952877965025420) (lf 16778215528) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 1098999269854716114) (lf 1056895) (lf 2105454))) (node (node (node (lf 1122313) (lf 1107962482066784268) (lf 1122313) (lf 1122313)) (lf 8389107741) (lf 14967070879) (lf 3457357)) (node (node (lf 82209907429036952849055752) (lf 1107967979624972310) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 113263121064130) (lf 139104396091597) (lf 8043492068447412797464)) (node (node (lf 52228882915351) (lf 9224317884044176670758) (lf 52228882915351) (lf 52228882915351)) (lf 114912858267791) (lf 66528440393833) (lf 9297996769550045495326)) (node (node (lf 11879702697) (lf 111057654333490) (lf 11879702697) (lf 11879702697)) (lf 122609976533143) (lf 3449251) (lf 639585917232857096))) (node (node (node (lf 900812294652502148) (lf 9530310670) (lf 900812294652502148) (lf 900812294652502148)) (lf 8523341871) (lf 1827033) (lf 3490145)) (node (node (lf 1243039680132513796) (lf 107756703334426) (lf 1243039680132513796) (lf 1243039680132513796)) (lf 972891882211803272) (lf 111225898279995991730552880) (lf 9297870667660967264284)) (node (node (lf 1319071) (lf 16509747250) (lf 1319071) (lf 1319071)) (lf 14027432137) (lf 140204713140459) (lf 7896044228741662457902)) (node (node (lf 16443187381) (lf 107759522349124) (lf 16443187381) (lf 16443187381)) (lf 16711885001) (lf 3293461) (lf 9127657480))) (node (node (node (lf 42334217707533) (lf 1125977980356378638) (lf 42334217707533) (lf 42334217707533)) (lf 1564857) (lf 15906676933) (lf 3539321)) (node (node (lf 963870386017198226) (lf 7382827034) (lf 963870386017198226) (lf 963870386017198226)) (lf 42336231399437) (lf 139104664576213) (lf 8043618171436002656284)) (node (node (lf 12215238823) (lf 115462277578826) (lf 12215238823) (lf 12215238823)) (lf 8929188018558074372242) (lf 139105067245789) (lf 9150539935839179931724)) (node (node (lf 1107989974287310998) (lf 1126008766681956422) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 122610245066955) (lf 3506477) (lf 1107960283043577864))))) (node (node (node (node (node (lf 141837671120900) (lf 82472767504396) (lf 141837671120900) (lf 141837671120900)) (node (lf 3825541145) (lf 1062960570116702282) (lf 3825541145) (lf 3825541145)) (lf 1126021967399051466) (lf 3277107)) (node (node (lf 7527046280383705464964) (lf 82470754271254) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 1548449) (lf 909417) (lf 3375485)) (node (node (lf 3825410071) (lf 134148204118042) (lf 3825410071) (lf 3825410071)) (lf 114912724082885) (lf 139104664461525) (lf 8043681221830785957916)) (node (node (lf 12416524455) (lf 135253487173706) (lf 12416524455) (lf 12416524455)) (lf 5704933445) (lf 9445872513899808129212) (lf 141297311350806))) (node (node (node (lf 1155205) (lf 135249326424076) (lf 1155205) (lf 1155205)) (node (lf 12752224443) (lf 1126035154961088622) (lf 12752224443) (lf 12752224443)) (lf 16980353237) (lf 3195205)) (node (node (lf 113811198828687) (lf 82470754467862) (lf 113811198828687) (lf 113811198828687)) (lf 112713432342661) (lf 15906726091) (lf 981891931754414110)) (node (node (lf 10404369013426501148682) (lf 882796793409601574) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 8117504253868195217548) (lf 140204444672215) (lf 8043591150937750011934)) (node (node (lf 105015105872015) (lf 16375513198) (lf 105015105872015) (lf 105015105872015)) (lf 65426781003799) (lf 2105597) (lf 137449758998632))) (node (node (node (lf 40133852274697) (lf 1062927584632979470) (lf 40133852274697) (lf 40133852274697)) (lf 12685058221) (lf 14966972575) (lf 3227987)) (node (node (lf 7674638256168252833928) (lf 1107976775717404698) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 57729259987013) (lf 139104127393965) (lf 6346391615862070296604)) (node (node (lf 105014031999119) (lf 1125991174495862822) (lf 105014031999119) (lf 105014031999119)) (lf 8191291231262545068174) (lf 9445854497302812229816) (lf 8043735266125826129950)) (node (node (lf 16174686381) (lf 115456103563314) (lf 16174686381) (lf 16174686381)) (lf 5973401625) (lf 3211529) (lf 882780298318921736))) (node (node (node (lf 1812062219) (lf 945833992576712718) (lf 1812062219) (lf 1812062219)) (lf 12819292335) (lf 1810593) (lf 3482023)) (node (node (lf 47832447000599) (lf 909835981346619418) (lf 47832447000599) (lf 47832447000599)) (lf 1486237360290619402) (lf 16577896691) (lf 8043555121041219354652)) (node (node (lf 15369412781) (lf 13154238532) (lf 15369412781) (lf 15369412781)) (lf 1522266157846528083) (lf 9372081034555501002938) (lf 8855392017465150701620)) (node (node (lf 30239992635415) (lf 1107993268392411204) (lf 30239992635415) (lf 30239992635415)) (lf 67626206978075) (lf 3326231) (lf 882780298319118344)))) (node (node (node (node (lf 1597587) (lf 76973196132364) (lf 1597587) (lf 1597587)) (node (lf 12416639145) (lf 115456103743570) (lf 12416639145) (lf 12416639145)) (lf 8389369947) (lf 3424567)) (node (node (lf 1171471) (lf 8707610882799672016918) (lf 1171471) (lf 1171471)) (lf 9445588753034933305504) (lf 974959) (lf 3473789)) (node (node (lf 972878685320454294) (lf 115459861659686) (lf 972878685320454294) (lf 972878685320454294)) (lf 130305886871749) (lf 9298276040563618382004) (lf 8043744272225569259548)) (node (node (lf 828759099802173576) (lf 14093762642) (lf 828759099802173576) (lf 828759099802173576)) (lf 134704738771155) (lf 115457138711704186097745982) (lf 10805379098))) (node (node (node (lf 1543577607) (lf 76973196328972) (lf 1543577607) (lf 1543577607)) (lf 4094124077) (lf 6376087631) (lf 3342661)) (node (node (lf 927837191354310794) (lf 891795196571336726) (lf 927837191354310794) (lf 927837191354310794)) (lf 8412670170696942895236) (lf 68727060930637) (lf 6862900443329807499280)) (node (node (lf 6241361947) (lf 909818391173873702) (lf 6241361947) (lf 6241361947)) (lf 61028197556295) (lf 135805995245751) (lf 7527109338470707314718)) (node (node (lf 104465350049934) (lf 137455463252086) (lf 104465350049934) (lf 104465350049934)) (lf 135804250415303) (lf 3195139) (lf 76974940848136))) (node (node (node (lf 110510650499205) (lf 747675610448707598) (lf 110510650499205) (lf 110510650499205)) (lf 4228341815) (lf 778273) (lf 3490135)) (node (node (lf 3557007385) (lf 13556596762) (lf 3557007385) (lf 3557007385)) (lf 114912455614661) (lf 9298240007368015970476) (lf 7526983236581629083676)) (node (node (lf 999887088878010510) (lf 1125991174495911974) (lf 999887088878010510) (lf 999887088878010510)) (lf 5436448785) (lf 69827377979483) (lf 9298140884738121613342)) (node (node (lf 168228903354419) (lf 137447141605426) (lf 168228903354419) (lf 168228903354419)) (lf 14564384981) (lf 3375377) (lf 747672311913824264))) (node (node (node (lf 13624254603) (lf 9076680867865308987406) (lf 13624254603) (lf 13624254603)) (lf 17114325167) (lf 9445732885817342951584) (lf 3309941)) (node (node (lf 10256777044239291965446) (lf 1126008766681628698) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 8634058124478226456770) (lf 16577880275) (lf 6862999529118679597084)) (node (node (lf 125356406538372) (lf 111063962566726) (lf 125356406538372) (lf 125356406538372)) (lf 118211795902611) (lf 68727732084845) (lf 8043735281518988918842)) (node (node (lf 93696104730989123407757334) (lf 9224281872839343685702) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 67626072694859) (lf 3293467) (lf 7453367386077380771848)))) (node (node (node (node (lf 73733) (lf 9002758782482003574796) (lf 73733) (lf 73733)) (node (lf 16711622837) (lf 9076897078030818508882) (lf 16711622837) (lf 16711622837)) (lf 8389369933) (lf 3375425)) (node (node (lf 81604190059559036492267526) (lf 111060741341206) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 1728707) (lf 974887) (lf 3383707)) (node (node (lf 50029859676187) (lf 135251071254566) (lf 50029859676187) (lf 50029859676187)) (lf 130305886871693) (lf 2023543) (lf 9371927859933582409756)) (node (node (lf 12684992653) (lf 901224) (lf 12684992653) (lf 12684992653)) (lf 134704738771141) (lf 9445881521099733975230) (lf 2105448))) (node (node (node (lf 4764852231) (lf 909804097925365772) (lf 4764852231) (lf 4764852231)) (lf 8389107765) (lf 8523603999) (lf 3244363)) (node (node (lf 82209907356971112272592904) (lf 1098960780235964438) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 5839052807) (lf 132507057873069) (lf 6862891440528599253016)) (node (node (lf 1302559) (lf 945847188192903206) (lf 1302559) (lf 1302559)) (lf 100948774286038799349235726) (lf 1144050661371592886) (lf 8043618172535514284062)) (node (node (lf 7583703057) (lf 107759522054194) (lf 7583703057) (lf 7583703057)) (lf 135804116164807) (lf 3293443) (lf 5534662808028219293704))) (node (node (node (lf 756688309946753156) (lf 9224119712466432475150) (lf 756688309946753156) (lf 756688309946753156)) (lf 4228309023) (lf 1056849) (lf 3408225)) (node (node (lf 1243022086335823876) (lf 16375513114) (lf 1243022086335823876) (lf 1243022086335823876)) (lf 972891882211819716) (lf 69826572574799) (lf 8043492070646436053020)) (node (node (lf 270367) (lf 852018) (lf 270367) (lf 270367)) (lf 14027448521) (lf 1702428837122097210) (lf 8855392013067104190508)) (node (node (lf 3825639475) (lf 891820485338775620) (lf 3825639475) (lf 3825639475)) (lf 14564368585) (lf 3490065) (lf 107761266884616))) (node (node (node (lf 15944059559947) (lf 1107963581578412046) (lf 15944059559947) (lf 15944059559947)) (lf 499761) (lf 1990891) (lf 3449251)) (node (node (lf 118208171532435) (lf 115455700910106) (lf 118208171532435) (lf 118208171532435)) (lf 8634058124478159274122) (lf 68727597867061) (lf 7379535384781250838556)) (node (node (lf 100067236446375) (lf 134153707094086) (lf 100067236446375) (lf 100067236446375)) (lf 133605361344659) (lf 114852675792889672121417788) (lf 9298140900131284402234)) (node (node (lf 135802505322663) (lf 1062958370959196230) (lf 135802505322663) (lf 135802505322663)) (lf 104576584825608357357961290) (lf 3424553) (lf 74774173515784)))) (node (node (node (node (lf 565253) (lf 115458116829196) (lf 565253) (lf 565253)) (node (lf 1531963) (lf 1126029657402884204) (lf 1531963) (lf 1531963)) (lf 14832853197) (lf 3506497)) (node (node (lf 113809185431691) (lf 137449020801046) (lf 113809185431691) (lf 113809185431691)) (lf 1459208065542299652) (lf 8121032777) (lf 878288799225069596)) (node (node (lf 50029859659787) (lf 91266444836902) (lf 50029859659787) (lf 50029859659787)) (lf 121509793800333) (lf 8121147447) (lf 6715398556030482104350)) (node (node (lf 1433647) (lf 15838593132) (lf 1433647) (lf 1433647)) (lf 1098999269854716100) (lf 1056893) (lf 16778535034))) (node (node (node (lf 13745036271623) (lf 1107962482066833420) (lf 13745036271623) (lf 13745036271623)) (lf 12685107381) (lf 14967038159) (lf 3490125)) (node (node (lf 79724190736521) (lf 9076897045045469675542) (lf 79724190736521) (lf 79724190736521)) (lf 117661167575234) (lf 139104396091565) (lf 8043618169236979400728)) (node (node (lf 34636696870927) (lf 1062940778773151782) (lf 34636696870927) (lf 34636696870927)) (lf 122609439695047) (lf 113643749955258445950812216) (lf 9371783745845017919518)) (node (node (lf 11879702673) (lf 111058056986674) (lf 11879702673) (lf 11879702673)) (lf 135804116066455) (lf 3482023) (lf 9076437670186895654920))) (node (node (node (lf 1138699) (lf 129751902421006) (lf 1138699) (lf 1138699)) (lf 8523341855) (lf 1827025) (lf 3514795)) (node (node (lf 1237015) (lf 6979731482) (lf 1237015) (lf 1237015)) (lf 1663051) (lf 111225898279994892218925104) (lf 9371657643955939688476)) (node (node (lf 1319069) (lf 111063828348996) (lf 1319069) (lf 1319069)) (lf 14027432081) (lf 139105067163867) (lf 8043618181331607306286)) (node (node (lf 16443220149) (lf 1098986069003403332) (lf 16443220149) (lf 16443220149)) (lf 14564270233) (lf 3326229) (lf 129751499767816))) (node (node (node (lf 95117487743115) (lf 9224480000436622770190) (lf 95117487743115) (lf 95117487743115)) (lf 1564849) (lf 1941733) (lf 3187075)) (node (node (lf 963870386419859607) (lf 134148204068890) (lf 963870386419859607) (lf 963870386419859607)) (lf 59928551710733) (lf 134706483601589) (lf 8855274910680699322396)) (node (node (lf 1384489) (lf 13556842570) (lf 1384489) (lf 1384489)) (lf 8929206032956583854226) (lf 139105067180221) (lf 88520082333708)) (node (node (lf 1107986675685179542) (lf 945866979402203210) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 138003676356819) (lf 3457327) (lf 9224479997138087886856))))) (node (node (node (node (node (lf 1138821) (lf 747674506507796492) (lf 1138821) (lf 1138821)) (node (lf 8120639529) (lf 9003074068540780544074) (lf 8120639529) (lf 8120639529)) (lf 1126020867820241098) (lf 3309875)) (node (node (lf 7527046286980976582794) (lf 91269531746326) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 1515697) (lf 974953) (lf 3391869)) (node (node (lf 5972893719) (lf 135247849963546) (lf 5972893719) (lf 5972893719)) (lf 130306155323595) (lf 139104664461493) (lf 8043699236229295472668)) (node (node (lf 11342766217) (lf 137452510462026) (lf 11342766217) (lf 11342766217)) (lf 7852433491) (lf 9445872510601273245884) (lf 1062938032812687382))) (node (node (node (lf 13221601413) (lf 137448349712396) (lf 13221601413) (lf 13221601413)) (lf 16778756283) (lf 14832803997) (lf 3227973)) (node (node (lf 783713206245908618) (lf 1098960780235522070) (lf 783713206245908618) (lf 783713206245908618)) (lf 8412670172896167502018) (lf 16846250187) (lf 5829873768000938803216)) (node (node (lf 1286173) (lf 882796793812254758) (lf 1286173) (lf 1286173)) (lf 8707854109071898132620) (lf 140204444672183) (lf 6863008537417445982238)) (node (node (lf 104465417232550) (lf 16509747310) (lf 104465417232550) (lf 104465417232550)) (lf 103367511432038939215052822) (lf 2105593) (lf 1126029660020228204))) (node (node (node (lf 79790579942186610048679940) (lf 78072707760142) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12685058205) (lf 17114587295) (lf 3277139)) (node (node (lf 14161207443) (lf 409626) (lf 14161207443) (lf 14161207443)) (lf 40136939708425) (lf 9298240007368016167116) (lf 6641539521041959993372)) (node (node (lf 122606218043535) (lf 1062940778907402278) (lf 122606218043535) (lf 122606218043535)) (lf 999913480378728590) (lf 1153058410315055288) (lf 8043744273325080887326)) (node (node (lf 11879653521) (lf 1108000964973576242) (lf 11879653521) (lf 11879653521)) (lf 5973385289) (lf 3326217) (lf 74773770223624))) (node (node (node (lf 5033287691) (lf 78072305303566) (lf 5033287691) (lf 5033287691)) (lf 12819292319) (lf 1777873) (lf 3506545)) (node (node (lf 30238650327047) (lf 945864778902454298) (lf 30238650327047) (lf 30238650327047)) (lf 120410416455883) (lf 16846332147) (lf 9297933718055750565916)) (node (node (lf 98967590600836) (lf 134153572876356) (lf 98967590600836) (lf 98967590600836)) (lf 185823237144659) (lf 9372081034554964132026) (lf 8043618185729653817398)) (node (node (lf 65424633258007) (lf 1126007667170328644) (lf 65424633258007) (lf 65424633258007)) (lf 52232909905995) (lf 3424537) (lf 74773770420232)))) (node (node (node (node (lf 106662426919044) (lf 747674507313201164) (lf 106662426919044) (lf 106662426919044)) (node (lf 12416639129) (lf 1098993765584797778) (lf 12416639129) (lf 12416639129)) (lf 6241869853) (lf 3473719)) (node (node (lf 17043571204107) (lf 747680008897871894) (lf 17043571204107) (lf 17043571204107)) (lf 1614019) (lf 909383) (lf 3506557)) (node (node (lf 7969822190145161576584) (lf 11140923430) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 112713566560397) (lf 9150688575524852891828) (lf 8855419025868775440412)) (node (node (lf 11068532865974057410572) (lf 134154512400466) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 121510330785989) (lf 115457138711701987074490430) (lf 10805428250))) (node (node (node (lf 2617319431) (lf 1107962482066341900) (lf 2617319431) (lf 2617319431)) (lf 4094124061) (lf 8523604059) (lf 3457353)) (node (node (lf 9346855575561) (lf 891795196973989910) (lf 9346855575561) (lf 9346855575561)) (lf 8412670172895966150788) (lf 68727060930605) (lf 8043492064049366286352)) (node (node (lf 51129237069837) (lf 8707773021182350671910) (lf 51129237069837) (lf 51129237069837)) (lf 52232104534031) (lf 140204310192311) (lf 7600896314765679738910)) (node (node (lf 3288719377) (lf 891820483057057842) (lf 3288719377) (lf 3288719377)) (lf 135804250415255) (lf 3227907) (lf 7231754255613330292744))) (node (node (node (lf 110511187370117) (lf 8707610878401625505806) (lf 110511187370117) (lf 110511187370117)) (lf 4228341807) (lf 761945) (lf 3490139)) (node (node (lf 5704491033) (lf 851994) (lf 5704491033) (lf 5704491033)) (lf 119310502125765) (lf 9298226494919463764140) (lf 7600770212876601507868)) (node (node (lf 999903581619609750) (lf 13153894450) (lf 999903581619609750) (lf 999903581619609750)) (lf 5436416017) (lf 69827377979451) (lf 9371927861033094037534)) (node (node (lf 168229171789875) (lf 129749754937394) (lf 168229171789875) (lf 168229171789875)) (lf 14564384969) (lf 3408145) (lf 747672312316477448))) (node (node (node (lf 13624270987) (lf 909805197436993550) (lf 13624270987) (lf 13624270987)) (lf 17114325151) (lf 1925349) (lf 3342709)) (node (node (lf 100615582834835) (lf 111057654333466) (lf 100615582834835) (lf 100615582834835)) (lf 8043708269824413548682) (lf 16846315731) (lf 8043591149838238384156)) (node (node (lf 125356406571140) (lf 13288407110) (lf 125356406571140) (lf 125356406571140)) (lf 133605361377491) (lf 114852675792889672658419804) (lf 8043744288718243676218)) (node (node (lf 101717107859607) (lf 945864780378947654) (lf 101717107859607) (lf 101717107859607)) (lf 50033349713947) (lf 3326235) (lf 9076680864566774104072)))) (node (node (node (node (lf 4630585349) (lf 9395650572) (lf 4630585349) (lf 4630585349)) (node (lf 12416524441) (lf 129749754937448) (lf 12416524441) (lf 12416524441)) (lf 6241755165) (lf 3408193)) (node (node (lf 81605370723237347941498886) (lf 10067181590) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1613893) (lf 581671) (lf 3441023)) (node (node (lf 32437539397643) (lf 137450094542886) (lf 32437539397643) (lf 32437539397643)) (lf 114912724033677) (lf 8523817079) (lf 8043537107742221467678)) (node (node (lf 15906349229) (lf 16375513192) (lf 15906349229) (lf 15906349229)) (lf 134705007206597) (lf 1153061709118423230) (lf 15839010924))) (node (node (node (lf 2617434119) (lf 9002920912068589207564) (lf 2617434119) (lf 2617434119)) (lf 4094009373) (lf 14967070935) (lf 3260747)) (node (node (lf 82209907429036952849072140) (lf 1107967979624923158) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 118211393167559) (lf 139104127639725) (lf 8043483061248158040088)) (node (node (lf 17044242358287) (lf 945847188595556390) (lf 17044242358287) (lf 17044242358287)) (lf 114912858300615) (lf 1144050111280234678) (lf 8855274911780210950174)) (node (node (lf 91882494582086001678942224) (lf 1107993268392067122) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 118211661586583) (lf 3318163) (lf 6124958618387998687240))) (node (node (node (lf 900803498022609028) (lf 107761669537806) (lf 900803498022609028) (lf 900803498022609028)) (lf 8523341879) (lf 106390194915959185433296928) (lf 3440993)) (node (node (lf 1243039678521868292) (lf 16509747226) (lf 1243039678521868292) (lf 1243039678521868292)) (lf 7969930299079227113608) (lf 62129856946281) (lf 8855148809891132719132)) (node (node (lf 270361) (lf 15838576690) (lf 270361) (lf 270361)) (lf 16174948559) (lf 1702429936633724986) (lf 9298140892434703007788)) (node (node (lf 4094074931) (lf 891820485741428804) (lf 4094074931) (lf 4094074931)) (lf 16711885013) (lf 3522833) (lf 108860778528776))) (node (node (node (lf 24740957921293) (lf 9224434964440348983310) (lf 24740957921293) (lf 24740957921293)) (lf 96718788214909369626001440) (lf 133056612303042) (lf 3473785)) (node (node (lf 118209782145171) (lf 115456103563290) (lf 118209782145171) (lf 118209782145171)) (lf 1679437) (lf 1675405039931916340) (lf 7527109337371195686940)) (node (node (lf 11678318759) (lf 135253218738246) (lf 11678318759) (lf 11678318759)) (lf 8929206034056162730178) (lf 114852675792886373586534460) (lf 9371927876426256826426)) (node (node (lf 135801968320663) (lf 1126008766681907270) (lf 135801968320663) (lf 135801968320663)) (lf 121510733439179) (lf 3457321) (lf 1107960283043528712)))) (node (node (node (node (lf 9463472261) (lf 9396092940) (lf 9463472261) (lf 9463472261)) (node (lf 67624059232283) (lf 9224471044914414518380) (lf 67624059232283) (lf 67624059232283)) (lf 16980353243) (lf 3522881)) (node (node (lf 113811198713999) (lf 882787994900512790) (lf 113811198713999) (lf 113811198713999)) (lf 1459212463588810756) (lf 66528037642313) (lf 878304192388087836)) (node (node (lf 50031738740763) (lf 91266847490086) (lf 50031738740763) (lf 50031738740763)) (lf 130305886822541) (lf 69826975031351) (lf 6862972508620426952734)) (node (node (lf 61026049777679) (lf 134156257230956) (lf 61026049777679) (lf 61026049777679)) (lf 1761367) (lf 1056889) (lf 1126007669787672644))) (node (node (node (lf 40133852209159) (lf 6124994650483552600078) (lf 40133852209159) (lf 40133852209159)) (lf 12685107373) (lf 17114587351) (lf 3457359)) (node (node (lf 97316510998665) (lf 882796790993436698) (lf 97316510998665) (lf 97316510998665)) (lf 117661570228418) (lf 132507057627309) (lf 8855274908481676066840)) (node (node (lf 52228882915343) (lf 91266847932454) (lf 52228882915343) (lf 52228882915343)) (lf 113813078204559) (lf 113643749955258445145505848) (lf 8043681222930297585694)) (node (node (lf 16174686383) (lf 1107996566926999602) (lf 16174686383) (lf 16174686383)) (lf 9076798002144061571222) (lf 3514795) (lf 6124994647185017716744))) (node (node (node (lf 1006739467) (lf 9530359822) (lf 1006739467) (lf 1006739467)) (lf 12819325111) (lf 1826977) (lf 3539297)) (node (node (lf 30238650343447) (lf 7382384666) (lf 30238650343447) (lf 30238650343447)) (lf 1486237360290627659) (lf 140753663525072) (lf 6862945485923151052828)) (node (node (lf 1319065) (lf 115461874925636) (lf 1319065) (lf 1319065)) (lf 16174948553) (lf 140204578791643) (lf 9371783754641110941742)) (node (node (lf 134153036562613) (lf 1107993268392362052) (lf 134153036562613) (lf 134153036562613)) (lf 16711884953) (lf 3162391) (lf 9127706632))) (node (node (node (lf 112711552868493) (lf 747680004065935382) (lf 112711552868493) (lf 112711552868493)) (lf 1564833) (lf 16443547845) (lf 3219847)) (node (node (lf 963870386419851410) (lf 135247849914394) (lf 963870386419851410) (lf 963870386419851410)) (lf 59928820162629) (lf 139104933028053) (lf 9150422815860589019164)) (node (node (lf 10920940896786378440712) (lf 129755928952906) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 8929206034056095482002) (lf 139104664527069) (lf 137449759055994)) (node (node (lf 1107989974220062870) (lf 945866979804856394) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 138003407855819) (lf 3211569) (lf 78074720927756))))) (node (node (node (node (node (lf 1204357) (lf 9395453964) (lf 1204357) (lf 1204357)) (node (lf 8120639513) (lf 9224434997425697816650) (lf 8120639513) (lf 8120639513)) (lf 6241869909) (lf 3326259)) (node (node (lf 7527046286980775231620) (lf 7231871356900223533078) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 1515681) (lf 860231) (lf 3416479)) (node (node (lf 84628054252200188107210760) (lf 11140481062) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 114912724082829) (lf 139104664330421) (lf 8043708243428550230044)) (node (node (lf 11879653513) (lf 14093713490) (lf 11879653513) (lf 11879653513)) (lf 7852433477) (lf 2089087) (lf 88520753266710))) (node (node (node (lf 1613957) (lf 882782497342373900) (lf 1613957) (lf 1613957)) (lf 16778772667) (lf 16980353229) (lf 3260741)) (node (node (lf 927828394321764490) (lf 882787997719232534) (lf 927828394321764490) (lf 927828394321764490)) (lf 7822338331541218279556) (lf 137454793089226) (lf 6862891436130552741904)) (node (node (lf 1946378253) (lf 9076680881059448520742) (lf 1946378253) (lf 1946378253)) (lf 8707854109071898083468) (lf 136905775308983) (lf 8043600158137004769310)) (node (node (lf 96768768655502) (lf 16778215534) (lf 96768768655502) (lf 96768768655502)) (lf 119311441748167) (lf 2105585) (lf 135250735710318))) (node (node (node (lf 79791760605864921497911300) (lf 747675606824828942) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16980091061) (lf 778333) (lf 3293523)) (node (node (lf 14094090387) (lf 13153894426) (lf 14094090387) (lf 14094090387)) (lf 57729259970569) (lf 9298240007368016167084) (lf 6862900449926877265948)) (node (node (lf 122608365592727) (lf 9003074048749571244070) (lf 122608365592727) (lf 122608365592727)) (lf 999913480378695822) (lf 1153058410180837560) (lf 8855419026968287068190)) (node (node (lf 16174686377) (lf 7382827058) (lf 16174686377) (lf 16174686377)) (lf 5973385241) (lf 3211535) (lf 1062924286098096136))) (node (node (node (lf 5033385995) (lf 78072707956750) (lf 5033385995) (lf 5033385995)) (lf 17114325175) (lf 1777825) (lf 3178869)) (node (node (lf 10256777031044749778950) (lf 108858631045146) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 129207314800843) (lf 16443662547) (lf 6862972507520915324956)) (node (node (lf 125356406571176) (lf 135253084520516) (lf 125356406571176) (lf 125356406571176)) (lf 185823505580115) (lf 9298289549712696230074) (lf 8043699252721969889338)) (node (node (lf 65424633159703) (lf 9224480030123436720196) (lf 65424633159703) (lf 65424633159703)) (lf 52232909905947) (lf 3244315) (lf 74774173073416)))) (node (node (node (node (lf 1089541) (lf 747674510937079820) (lf 1089541) (lf 1089541)) (node (lf 16711622839) (lf 1108000964973756498) (lf 16711622839) (lf 16711622839)) (lf 8389369941) (lf 3506487)) (node (node (lf 25840603766799) (lf 9224119716864478986262) (lf 25840603766799) (lf 25840603766799)) (lf 1630403) (lf 909351) (lf 3539325)) (node (node (lf 972878685320454280) (lf 129753513033766) (lf 972878685320454280) (lf 972878685320454280)) (lf 130306960629963) (lf 9298262528114529304756) (lf 9150566931048665137180)) (node (node (lf 11879686285) (lf 135254024044626) (lf 11879686285) (lf 11879686285)) (lf 134705007206611) (lf 140204578889919) (lf 13154394180))) (node (node (node (lf 1543626759) (lf 882782499758440460) (lf 1543626759) (lf 1543626759)) (lf 8389107771) (lf 6376087583) (lf 3162443)) (node (node (lf 44533509398537) (lf 1062931982680129558) (lf 44533509398537) (lf 44533509398537)) (lf 1630279) (lf 68726792233005) (lf 8043618164838932889616)) (node (node (lf 85837127663781805736280076) (lf 909818391576526886) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 61028197556239) (lf 1144050661371822294) (lf 7822257243650597011486)) (node (node (lf 3288702993) (lf 945863679390810162) (lf 3288702993) (lf 3288702993)) (lf 122609976631495) (lf 3260675) (lf 630578722004631560))) (node (node (node (lf 110512261111941) (lf 747675610851360782) (lf 110512261111941) (lf 110512261111941)) (lf 4228341791) (lf 761937) (lf 3318163)) (node (node (lf 5704687641) (lf 15838576666) (lf 5704687641) (lf 5704687641)) (lf 110514274869385) (lf 9298240007367613317292) (lf 7822131141761518780444)) (node (node (lf 999903581619609742) (lf 13288128562) (lf 999903581619609742) (lf 999903581619609742)) (lf 7583965201) (lf 68727731871803) (lf 8043618178033072422952)) (node (node (lf 168229171806259) (lf 134148204118066) (lf 168229171806259) (lf 168229171806259)) (lf 16711885015) (lf 3440913) (lf 9076545756577952743432))) (node (node (node (lf 111060205011083) (lf 1062927584633618446) (lf 111060205011083) (lf 111060205011083)) (lf 516153) (lf 1990885) (lf 3252619)) (node (node (lf 118209782161559) (lf 1062960569982205978) (lf 118209782161559) (lf 118209782161559)) (lf 8634004080183119200394) (lf 1126035163149394130) (lf 6863008536317934354460)) (node (node (lf 1368103) (lf 129755660517446) (lf 1368103) (lf 1368103)) (lf 120410953375891) (lf 114852675792889672658419772) (lf 8855419042361449857082)) (node (node (lf 135802102669479) (lf 945864780781600838) (lf 135802102669479) (lf 135802102669479)) (lf 67626072694811) (lf 3391773) (lf 9224254817156718952456)))) (node (node (node (node (lf 106501) (lf 108861046964236) (lf 106501) (lf 106501)) (node (lf 16711622825) (lf 1108015258624950376) (lf 16711622825) (lf 16711622825)) (lf 8389369885) (lf 3440961)) (node (node (lf 81605370723245044522893318) (lf 129752439291926) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 1459212463857270853) (lf 8121098345) (lf 3506559)) (node (node (lf 50031738724379) (lf 882796790993535014) (lf 50031738724379) (lf 50031738724379)) (lf 130306155323533) (lf 69827109511255) (lf 6862963501421172195358)) (node (node (lf 15906218125) (lf 16509747304) (lf 15906218125) (lf 15906218125)) (lf 990910679573217476) (lf 1153061708849987774) (lf 1319022))) (node (node (node (lf 4764917767) (lf 76973196771340) (lf 4764917767) (lf 4764917767)) (lf 8389107757) (lf 14967070927) (lf 3342667)) (node (node (lf 82209907429036952849072136) (lf 1062931982814380054) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 963883583378350274) (lf 139104396091621) (lf 6862900447727854010392)) (node (node (lf 34636696870935) (lf 9002956955159259398182) (lf 34636696870935) (lf 34636696870935)) (lf 114912858300559) (lf 2039929) (lf 9150422816960100646942)) (node (node (lf 11879702701) (lf 945864778902454322) (lf 11879702701) (lf 11879702701)) (lf 135804653068487) (lf 3326211) (lf 78074452492296))) (node (node (node (lf 900812294115631236) (lf 108861181181966) (lf 900812294115631236) (lf 900812294115631236)) (lf 4228243487) (lf 1827037) (lf 3473761)) (node (node (lf 1243039680132481028) (lf 16778215450) (lf 1243039680132481028) (lf 1243039680132481028)) (lf 972891882211819656) (lf 111225898279995991998988336) (lf 9150296715071022415900)) (node (node (lf 270353) (lf 901170) (lf 270353) (lf 270353)) (lf 14027448465) (lf 140204713140467) (lf 6863008546213539004462)) (node (node (lf 7852171315) (lf 1062957271447568452) (lf 7852171315) (lf 7852171315)) (lf 14564368537) (lf 3277077) (lf 111059801817096))) (node (node (node (lf 42333143965709) (lf 1107963581578461198) (lf 42333143965709) (lf 42333143965709)) (lf 1564861) (lf 16443613413) (lf 3506553)) (node (node (lf 963857191877664914) (lf 129749620686874) (lf 963857191877664914) (lf 963857191877664914)) (lf 59928551710789) (lf 1675407238955171892) (lf 7822257242551085383708)) (node (node (lf 12215189671) (lf 137452242026566) (lf 12215189671) (lf 12215189671)) (lf 8043744303020015894674) (lf 139105067245805) (lf 8855392030659290234956)) (node (node (lf 855785096552431766) (lf 1062958371093446726) (lf 855785096552431766) (lf 855785096552431766)) (lf 138003542139091) (lf 3391789) (lf 1125974681821446152)))) (node (node (node (node (lf 1122437) (lf 129751768203276) (lf 1122437) (lf 1122437)) (node (lf 67624193450011) (lf 1108019656671527022) (lf 67624193450011) (lf 67624193450011)) (lf 14832853149) (lf 3547567)) (node (node (lf 113810124955787) (lf 945838390623223830) (lf 113810124955787) (lf 113810124955787)) (lf 1459212463857246212) (lf 66528037642281) (lf 981891931620196380)) (node (node (lf 10404368998033204142090) (lf 1107976775717503014) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 130306960629901) (lf 140204444672243) (lf 8043564129339985739806)) (node (node (lf 11142328850567594819598) (lf 135255768875116) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 65426781003847) (lf 1056881) (lf 945866983227408458))) (node (node (node (lf 13745036271621) (lf 747675606019424270) (lf 13745036271621) (lf 13745036271621)) (lf 12685107357) (lf 14967038111) (lf 3162451)) (node (node (lf 7674638256168252850316) (lf 91266444738586) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1646665) (lf 139104127590605) (lf 9371783742546483036184)) (node (node (lf 52231030431771) (lf 1098969576328986662) (lf 52231030431771) (lf 52231030431771)) (lf 122609439662223) (lf 113643749955257345633878072) (lf 8043699237328807100446)) (node (node (lf 11879686313) (lf 115455700910130) (lf 11879686313) (lf 11879686313)) (lf 1777753) (lf 3547567) (lf 675614717875765256))) (node (node (node (lf 1812045835) (lf 134149948997646) (lf 1812045835) (lf 1812045835)) (lf 12819325103) (lf 1810649) (lf 3285391)) (node (node (lf 47830836387863) (lf 107759119400986) (lf 47830836387863) (lf 47830836387863)) (lf 1486230763086635018) (lf 140753663295664) (lf 8043537106642709839900)) (node (node (lf 1319057) (lf 13154189380) (lf 1319057) (lf 1319057)) (lf 14027399313) (lf 9372081034555501134042) (lf 7822257255745224917044)) (node (node (lf 1499191) (lf 1126007667170279492) (lf 1499191) (lf 1499191)) (lf 1794139) (lf 3211543) (lf 134149546344456))) (node (node (node (lf 6346382602072256233604) (lf 10066542614) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 1548473) (lf 2007269) (lf 3244411)) (node (node (lf 1253401) (lf 129749754937370) (lf 1253401) (lf 1253401)) (lf 59928551661581) (lf 139104933028021) (lf 9297996768450533867548)) (node (node (lf 10920940896786848227336) (lf 13556891722) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 1744981) (lf 9445872513900345131228) (lf 10805673996)) (node (node (lf 3825655833) (lf 111058057232458) (lf 3825655833) (lf 3825655833)) (lf 999920078253867210) (lf 3162419) (lf 639588119879991308))))))
set_option maxRecDepth 524288 in
private def p16837 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8416786708acb0b2c15c45638aca11cc2b14aa18be209d254fca2b00052a760c281648a7314e427a45a78b4e06140ed817502ee098c1454a998202004c01580e90bc216ba2eac5b30c0a072a0ecc1d90306175254bc1d70395198e24086629523155c23a4a8f89022a36011831b05592a260e8816494fb004c2d9466785ee0e0c3334a6583be05e251bc39d0e030ca415e467d87da0ae415d8329073a0b8c526865a8cf70afc19482b88cbf0e0c32f4675851e1972339c23d033119be2de86968cd3120401382ac8ccf006c14f4663804e05b232fc01b06ca28fc14f465d89ca28da17dc2fb05bd196e1f683688ca3133c3284205851a081232bc29314c9193e01087008c97166c548458b8b3a19d229fc59d0a7d14f62ce853c8b1316642c4456f8b32162a058c157016102ce0ab80b28a77167429d44db8b3615ba05cc157017102d60ab80b482ab167c26d410782aa041a2b8c59b0ae115d62cd85748adb166c2b645738b3615ca26bc59f09ad184632d864a8be3196c2f845b78c2216da303c6110c0d17b630885ec8bc718442f145db8c22176a2e2c6110b8917ae32785ea8bb3193c2ec463d8cc618f231cc6630c7117ee33185fa8c1719cc30546558cbe19a22f4c65f0bd1175e32f85d6836b19f40da45c38cfa170a329c67b0ccd115632e84548ca3195c22a461b8caa115230cc65308a917f6328845484eb186c13a45a98c3209d20dac5fd0369000e2d480028b6f16dc00145ab8b56000a1f9c59b085a152c20583f28b6b0a342da40b782ae02da0a0c1530281168e2d18a968b4b16943374a6782be2a72517c15f15311a4e01386928eeb0a34547432585220c923aac23d14d519861468a8c8cb3055c544461f8b3e29f22d3c01f0cc116861468a6685ab0f4c16a432386b20c8a061c15f018503060af80c085530a3415440bf82be02fa177c29105dd05360ac814c89bf169c26f44dd8b4e1372153c28d054d0ab614682ac86f30a4c1bc437785260dda1bac29306e90a9614682a485770a3c15d42b9851e0ae21bdc29306f50df6149837c85d70a4417542f385220bca087c15d021d04260ae81088217057408542ed85220bb2178c29105e116162d185848a8f16942a345978b42165a2a2c5a50a89150e2d28542829f05640a745958b4216522c9c5a10b2516462d085908b07168c2c145818b4616022bfc5a30afd0aae0ae82aa8be719cc2f9461d84ea115432c861c8c27184c13a41ab84ea187c30e408380d202ec04141a7834e09ec0d5450380c6140a2d7c5af00051a062698774812b02b404a464d8cbe1a021f9c3f30b12193432d86968ea3019c1f882e28b931d442a687548a0704d40178097000628bc2e444f989f2140c23a4a9d838202fa54dc359083611aa26cc59f09b12a661af80be952f141c2118580952b168c10984ff0a852a4e0e08198952308e42b942ab81de08341554a8f88f20aa2546c47905592a2e1e6843b06a611aa192c06b05d90aae1e8810a840b0a9c1558479064905fe102817e8ba7196c2e94a8983660d3c05a4a87876a03da542c28f00420b3c154471389c611d2380c2cf00b11b6e54287130e02047436d4a85950a1cec0898774944b0a3c06284e71449291e52384da950b045c088874c95070b3c02a469389020aaa2fac6630be9179633985e48c2f185c13a46098bca19cc2e745ef8d261822097c5ef025d1a1e036800c8ceb13cc34345d188aa179433986548b7716ec2e84661830a1752316c4730a11175623f816a8b7f16fc2ea44cf8b761982265c4cf08da132a288c6750cc618b2285c51108de142a540c01d001929fe035800c94fb06cc1a784da8d0f08cc2ba46858d0e1a12314c64f0c5129ee2738474809f013c0064a7980ca0b7a53bc3690c8b000c322865f0b5d29d60808a73800601242d485c18cf61702538c3b505791b962d0844108d508de11b822f04561b9211bc6e1046e1bfa16ac35905a9107e20f82450263056c0984a6f94ca0ffa536c4e508e929ae0db819885ab0a8416a4a6987a60e621a1c28d06a610dc533834308d60b941e982ac94bf169c52f43238542108419144e18b4e1382533c41908360ab230ac61504e90d0e1a9834308d529961bb837909da100a338c28d0555052e0ac814a86870b341a146598b7e19722dcc5b90ce117be22a85ef0d0e194a2fbc6870bed16f62de865908a918ee32d863a8d231a4c34845df8cfa177a337c3d90a89179e33785e694c7117c16c4a6186c2031a52fc35d09c1297625084c894b713a423a414982b2052252cc2a105b1295e250847494ab09741114a5388f211d2086c15d07b60432528c15d0219293e1708a4d8c66190a415c48f1055292e33785c8856f0a3c15b458d8b321632524c59f09b2291e13a86610cc618622d8c001024617a42d8863505c52916321867f8cde19fa51bc47f08e90af614782bc8bc3197c2f04a3194620b8a2d6c5ad000516d60348a368b67000c2da85b28b8f19f42e34a43876a03f2319c66f0c651886310867b0bfd29061488025061a0ab251fca2b0c7d28f602f8127024128e60e68a3906cd191e32786469477197c3224a398c8e193c3024a37804a003251ac127002e0362301c65f0c0528ce1708a31800618cc517c66f0b5928b614d862f145719ec3104a2980d202ec0544a2780d20032512c3b506f9) (ReplayFast.packedGroup 6 0x56435581b30e691bf60ac815b0e6e044c37e476782b2056c3b346b382b2056c0ae86b302261ada32cc1270cb11c3e38781110e911ae608884170e9519be0ac815b02ba1ae408886b48b93167410383c90c3614f21e0c463050615242c1815f02b2056c23486db173e152c3578ba1078206bc0d985c915be1dba1e0c15b0df2118c14185490b061dcc20b823902b21ccc219825b0b3205442348289078206ac34c858d0a2619bc3b6c4e10edd19be0a8815d0d76057c3578467050e0d3c30e83c90a8a1dc21e0c1590e6610cc12d815d0d76057c357859908ce0a1c0a881ff040e08043b287710ec22e8c3b7834f0a8a2e6428985270ed616343b683c10cdd2e8e234828909c12e860ac815b0db6118c14185490b062e7c2a5846905121384268876e954303740ff8aa102812e7e0ac815b0aa2153458c454b82b2056c2a587678ece1ce2583c30d004a2c1c178869306860aa2590c009094a0ff4590837508422d941454b9d85720af415f839d16c11d8e3b18642969f2e4c5a74b9b87ae043a5ccc2130a02151a5cbc0630b6d0e4e1c9839505152e5618582f097270aec1a982bc972313a42508568971f0bc41a882f28aef128427285770acd2e3601082a6971716bc2eb860301b2045c0e64b8980520cbc5184593853a189c51d8b82888b11142c94b87870214e25c2c30d05d92e0e1c1836697030ecc15e4a45803a289a2a9c367148a154a5bfcaf5086e0bc25bec46908c60c840af815b004602025bdc28904fa06a25bcc79709061e425bbc15f02b22dd619e80a6950f05640ae80c5150d2dce11c8570961f2c3c3024b4986ae2d22104c211041205da5b8c46f08e6090c12384cc807b00f414e4b6f8046065c0b64b6d850a09fc104816b02ca11ec0cc44d983660d3c26c4609840e0f240838609016d2dae10581b902e2062a5b4c2070a752d9e1f7836696cb0f4c1e582ba880b1014201843716c70ebc15e419388ae11841a24191832a0644113418f831e064c1134b6186ca28fe51f829c96bf0ce419f846b05160b3415d45a3848e168a034c0690346029413281788d2701b419e82ee88d70a3c15a846b15e610843494adb86ba2b6c26f4a5f94be2b6c2704b5d85720af41e682d8837b06f41aa835d05712d6e2528a5a96b307c40bc4b5787420d925aac5db0c552d4e240816a9607007c5818b51841a05da581c053145e2c0a5a7c2d905752d361368445029d298e1ac8a63064d2d2e54e82090e2d1c4e23f8712969306ec04e80be968f0f641ea8692968b158c2b484e50b0911ae235843b0d260f2c1454b4385720af4290c4350a412d0617c829a967f18642b84b3d8bb6036259dc16d042205a20c4c01f031205a259cc01f031205aa1aec35d09bd2cde00f818516652cd6210828a966705a4121816a953b007c54e4b3188821652597c5c50c552bf62208596955f04040244a8b8492089a537c3fd155d14861e68a8a841f083c53785470a422bf2596c6250c6629e2595c309059a0a2a594c1bf047a089a593c15f02ba007c0c28052964b0a7c51f836686ab0d540de84de887f10fc0a54b23804a11b41678a850ce20aec15c831b06a20f2c21d828a96430ff41784b1f841e151a58ec3cf0a89085e10b85468bef17dc0c64af586162bd21eec3dd02152b2e1dd82bc957b0c7455e4a9b883610841bd41c1810e02040e080c0946f00bc2e385df012e28dc07547938f262b2a2d3c7930b4d0fde3c983f695171e4c54d446b8f262a2a1a1c79306850a2e3c9846a844f1e4c1454225844a09dc1134b1b953e0a7258cc7110e952c5e11087728ecf044c37f47198c0e073238bc18502ed1c16382873f02221d9a361c6c30e32045c38b4b1581760152589c02702d129d6009802b14e90d8e51b83629623078c0e54b0f8c520a72388c77302221c42586c3b506f9020e00e808296170fb41b347638c661d4e03382e28c3716e430d41638ec6058c3a940e38e621c9407186b68e77152c39d4b0980c62aaa583c06b061a0bba33ec0670cf92c162898588825f01dc0974b03803e061402c4b01803e06140b44aff82e2069257ec47708e92b760bd8adc95f70bd414d4ad395a60d8a57cc2f90cbd1e6623d84748c331a1430c47938f26120c3cc4af7830a05d257ac4a305dd29be107854487a3117c22c83d707a229ba579c02705512bc60d381a9037205da577c269029d2bb60288215021d2bae05580a715d306ec0614a65833629923c1c26303f11e063c1878105152b9e34286148f7f004c3df4ae585ee0a7c170837f07be0dea451c0c5114529f60158a7c95c716bc2f4811e9597090c0db828a8ac315a42b0841d159513de1c084f695c30f5c0854adf8386138256ec1d102d52b6e1aa82b895b318cc1704a6786b6299a56bc023144d2b561b28ad3857e0e7415d4ad185ee0a7a560c5ad155618cc5604acf8c420732566c1cf0113180c2d740858112001404242418ad2157c12085849597091c2c24ac983ca073a0fec2cf057507ee0fe827903f52b1e54f829e958b006c2db4ac388fa0e441564ac18cf60b7a55fcab106f50fde1fb83fb08d52af601282a89577159c2c282770b2d2ae62498ab7890a248a55ac39115670de4558c00705592abe276837c955b28ac14d4aab953e0a6a554c02b002616ba553c38506c92a9615e82bb06520afc51682de9547)) (q (ReplayFast.packedGroup 6 0x15c6278815d0d7615c406587608ae30a1c14181dc825304a40d2456d8aea0d2c30c455983660d3c52345458972152a119c34f0ca2187a067c1a5019e1acc0bf857709e212a40ac815b07c21b6c119815902b61b1c12d842f08ce0a1c3b3854b081615142b640cf82fe15dc27881a50952119c143815902b6045c08e83e10db615442168251019e1b6411784db0a8b1a0c34885890a261512067c15902ba056c35884fd09fe033a29dc15902b606940bf857707c21b6c3378ba7173d14a60ac815b0e1a04443a3450588d20a2426f44d5834a13543b844e1834a05640ad8b1889b3119c143828308c6033406581dd07321d7a26ac15902b61c3a25fc1a502b2056c3b2872502261bba215c17f0942159c2b48429894212fc548441189d60ecc1be43e7894601ac18982f087c3117413e859487831654138c2710a9e15343a642718e761cca0bfc17f034b1e2c241878c82ff056c0bf81a5023a056408b8ba30f221b52067c6cf019e1b120d2c15f02b211a414481a50d560f84234828909c205fc35982710dfa0f240a8815902b60694363840d07820f9c36d842d0b7a19940af86ab0e6a104426884d8882305640d2817f04e21bf424b873487cf05fc35982710dfa05640ad81a50d8e103422e815108d20a2413e83e709c2165c39a8513092e17221f4c5bf175d0f9e0bf8159034a1acc21483e907ce10ac398872d02b2056c36386a108ba0a0c231827d0b2e16542948411094a159c23a85850a0a1142208c45d08d20d041d9879e84e30f040ac81a502fe056c20884d504e210a42168731095a1b6a1e0c159034a11a4144859f078113560ac81a502b61b1c0bf86b308ce0f1c3978b9908a3032c390441182b2057c355846905120f861a783c084e305fc0ac815b034a1b1c20681510b7a1a3413843c189c21cd2138c17f02b2056c0d286c7081a1acc1e08467050e09c4278854684e305640ad86c70506118c5b987390b0a13f4101c0cd0e5d06960bf86b302b60a0c2318113040616140d286fd046713f427f86f7019e1baa0d2c15b02fe044c5d186fb085e05640d286db0b32057c353834f08c60a0c101858509e2160c5a284a50d66081c1e4849702a21e8429f83e10c35080e0ad817f02262e8c37d81a50782158c3d287a909aa1e8a0d2c15b02fe044c2348289034a138437d41a582fe044c22e815b04fa165c2ca851304e21bf40d2840b0dfe156410141a582fe1acc1e4820702be056c08986a7069e06cc2cf81a5085e054414184630b9218742de849f0cee1b7429d84f10b0a1d9c11b823302c21baa138c27d02b6044c359828702b20a0c144815d09e612b437780fb01ba1e143c384d50f01080e0ad869d0506118c20584070dfe1bdc27c8584834b057c0ad817f02261a9c359815904e2096c09d813704ae094c36d86e70dde2e8c27986fb0dfa0d3c3048041034a1b720bfc17f08d20a243b6815d02fe1aec10187710792081c2b8815b0df2057c35781590e6605440d9834f082204a409f441182ba1aec0af86af02b21ccc09d813704ae094c304875b0eca08c601c804116d61d3a09fc13f069e06cc095c12b0c3904fe0d9813f027a09d42e98658840715c40bf815d0d76056c0af86af02b21ccc1e084670462114410181ff04021d3c3b28761174613cc3b786db069e10cc10b815d0d76056c37c81590e660544278850109fe1dac3888411078e2cfa2b8c17f08d20a242cf876c88a305fc11c823108a2057435d815b0df2056439983c108ce0a1c0a886150d0a03343b585710a8d08e60ac873302b6096c12986db09e61d92118c15b02fe1be40ac87330506118c11882390ec22ecc38845f3819a1daa2e7c5d3176115c627884fd0e22105c2b8445182be1abc0d98ba30edd05fe1e0815f02b205440ad866f174a044411686ad02fe1124228844d078e0f0c1e487430e8a1d240d884ad0db6141c29181ab03662eaa291c46702b2080c10087150e46140410b450788ce0a1c0ac86990d1e1624289854309e213f428344ad88ba09f42918596836305640ad824b04a21c9c27986da82ff05645d2811102be1ab4116866f02a2056c2568715008206c434b86db17461d1c2cf834f1752092c39384f30e92127c09380b90b9e17cc0bf4ba9840606c402082750ba62eba34bc66f0406057c0ac81110d5a06c4020822d02a211a4144859904a209d409385d301720d3c5d444ad82b22e94088815f0d5a19bc1e0815102b60a0c2318bad095a09bc0ff820704021c9c3a4872317461d1c1a784f30db6149428985270e8a10c42c486970b7a1ae45d9c4ff0b09149623382870a8913ce22e827d0a4a165a256cba502220564256824d04961c7c39381a582e20a2413e81a4895b2e94088815f02b21ab42348289095a06cc5d444ad974a04445d68159045a0f04233815103561a3c2798723095a1d2410b84f109fe1ae4283c5710e9512b65d2811102b213cc391866f02a22eb41168ba30e8e06ac347828308c612b42c28507019a1d0a279cba5019619ba256cba5045a04441e0815902b61ae43a5864b0ae213cc256872302c21b0a5d8c043069a2ebe09380b8975b05642cf8bab97461d1a5d4c4e10e8d2e9e27f84fd0dda033c3844ba582b60a2423484e10f221c323cac5150b111e463cb879109aa1e525d0c5010e110f0622e827d0a9216541e04adf82be) (ReplayFast.packedGroup 6 0x5640ad86fd023a1b5a038c07500e206940ad86f902be1aa40d985050a51024609a813d0ba2041a038c15902b601d4038808b0da6057c354808f16f61ba2038c07102b601d437c81a502b21b4c127815d0d6a054414184630122152410e858109e20f8436d85990a7613541e482070c2e16e405c409182b601d437c815d0d6a057c354809100821b7c058822b04521b8c0b086ec816305740ad80750d6a01c40af86a90122010436f80b109aa081c2ce86f902b21b4c127869f02fe054413a86170be216e406484a1016a155c3cc40b582fe056c03a86f902b21b4c127815d0d6a0694143815104fa1b6c5c8843302822a8406d80b4819305740ad80750d6a1b7c05884d5040e0f2414184630b0213c405ccb69090a14fa058c15d02b601d435a8467174e085a048c0710172056c03a86f902b21b4c127815f0d5205fc233828702a202dc2e980b1019213542a18091152a15dc376877d045209d2064c15b02be01d435480b902b21b4c0ae86b5050e09f430480db01ba02d60fc86f08163056c0af80750d5202e405b85cb0d22174c37c81590da6093c0ae86b5034a144c05884d50c12037406f81390de21c2c2c4852d0db502c6038815b00ea1be40ac86d3049e1a7c0bf8151012202c413a822b04521b8c37684b5098204b428f84748163056c03a86f90d3e06940bf81590b3e16643be85290db612842ab84b708e902460ae815b00ea1ad40ff82010de21bb4279812c80e302e40ad80750df206940ac86d30232093c0af86a909c203242238413081e1c1438480b100e21b6c2b18091025602dc2e580b50d222c12095c15d02b61ad40af86a9008600fc01d8703155604a6150879c816b02c40ad80750df21384117859b02b21b4c127815d0d6a05fc2548467050e05442e685d30d0a09d426d820709e2150c26a409180e2158c0ac815b034a0324058807509c2103c38484130e0a1b4c0af86a902fe119c22e846908c6022c09a80910f121c1c1a38345150e0c2c1cb407182b605640d284e10192104c38280750d3e117413e80710e0e2bf42ca84e9085501c60ad807509c20324207870902b206942098705088e1be4117859b01721b4c127815d0d6a057c354815101222a8437884f309aa081c2d485bb0c7a02dc05a8039008601c4381832305aa0b6c15783328193138406480b18a92117413e815902b60694270807501621be2064c15b00ea1be4117859b01720564369824f02ba1ad40d2817f0952119c14381510ae61a0c346868f0d2206ac0ff820704021bc426a86ed09e61b6c21985890b7a144c1e38ba10a8502e60ad80750df20564369824f02ba1ad40af86a90d3e06940bf84a908ce0544229844f06960d3c3828529097a12c425c84e1046e02e42b9868f035607fc10386f1041e135205cc1a508ba05640ad827d0a9202c62a685950db501d60d2817f0952057c0ac81290cde04443568137027e04ac137821f049a06c426a83c900ea138435c864b0d121a2c34785e50b7602e41f48107024e03241a48503016102e60d28129022205640af86ad0cde04dc09f812b049a1c7c12582390e4d01d60d281290cde044409b813f025606c426a83c902b2056c126871f04961c9c0af86ad045a05fc254845d02a211a41188529069e01d436184c30e7e01dc20a80b90cca174c31d85bd016a0c04196808b05b60d143a040b982be0564356834f051209f40aa849f15fe1c5203ac34f00ea06342fc85d3017208e601c804116d61c52118c15902be1ab40ad84b909761cfc04280770efd04fe0af8159034a04a408886ad02fe056c2cf859b0a521d2c25c84bb0e7e021403b877a826f057c0ac81a502520444356817f08ba056c13e81af03661b0c29484b3097604dc2ca8597027713a42b3413782be05640d2812902221ab40d9852902fe056c0d786c3097613842b182710f3504ae0ac81a502520444116866f02a2056c14184630256112422683c3078e0f243a2874309aa12b429186db0356141c2a48b9f09fa1602095c159034a04a4088866f02fe12a40ad812b03fe081c100872709aa1c8c27986db025a138435c8b9f0c961a0c348813708621d142938524826f16242898524825b05fc233828308c62a5427f8b910b0104ae0af8159034a04a408886ad045a19bc0a885a90c2a09d431c84cf0b9e04dc096812b034a04a408881590e7a05fc2548469051204ec26b84df0a5104ee223808b02b2069409481110d46057c356817f095211740ad846904fa0cc43a08345068e0b6c25182b50e8a10c436d85950b2e13a42b384290e7e01dc180412d82a204a41168615026e06ac34785a90b76057c0ac81a502221ab40bf84a908ba056c13e812d016a111c03a80770d861c1426184e10ae615241e0413782be05640d2812902221ab4116817f0952056c1a5834f0e0a14a425e86c300ea17da096c5a90c3a16ec09680b48253057435d823909aa0f242ce85f30252057c35781590e6606940a885050ede06cc1a7813f027604dc12b82530c121d6c11884be8473119c1438547034a08e42f985710252057c357815d0d760564399817f095205440ad857707c21b6c2cc85050ede06cc09f81ab089a0f1c347876b0aea13f43b945f382ba1aec103820109aa1d8430d85010be5186e0ae86bb040e13540ff84bf08ce2c7a30cc4ed08e9172623382870a8d))) (q (q (ReplayFast.packedGroup 6 0xd0216ac48d090e282a169c48b141d0a264e9848313a9021624188ac809300ac08082c7010a2cbc024428793ea120c4fc4283810a00ac54f427d8706002423682f305de0f7c17a8b2484eb00dc3228b5684e72b643124271863e0a2a137c6290c8e06c656a829c835706c40d5426d876a0aea0d8c4930361095e17b8ac08473084c2a340c1848a090c11c8281048a090c060807e84a70d6c190424f883e021a126c7010ea5092e04481cc8473021c1ad807e82df0c1c0b7423786762d8a117c25d045d08ce2378232846b0b4415d4233874e2d941bc4231961e0732117c25f02f108ae22b8459073508a623084650735042e106810a843f087c245848510e1087e439848310ed08762428860843309ac2ca421790ca120c433420f87da0b820ffc1ff0407123c2448870835706ac42842018832108417841ff909e120c42541e9835e192432d41b1891221ca0d7c0670b6d06b61f687528357121442541a588e22a020c6c4190515062e1f68067146505fe0e7855503be161c29a416f86220a2a0afc22107de28e20adc3df02b505765a182f282b70bd417841598c8a0d9a0aac48116bd05460358b0682830614581413f890211aa09ec2cb165501c61a880708277082c5b6413986162dfa09bc01d162904b623e8ab48257128c5ca412980da2dd208dc0c5161904660358b8481bf105c325403f88f600fa06ec06d16ed033e23d8b6e819b09b422240cb87b2085a05bc28d168d02d623c8abc815f08641ee409187b62bb2047c48115e5021600a82c7053901e610a810a80eb0a3c23a407188c211941a982a9054e11f41cc404383ea05e2020c41d0b0100fe011819702d100ee22e815902b609f40bf81a5007e1b6c01d85950b2e128409d403b82b2056c0d2803f0db601c401d811d022e05fc0af86a50d360f842508557085211d436584c10d86021403c877e807f01d40d280710076045c0ac815d02b6047435882070792057c352859d02fe12a40a88551085a094401f86d9081608bc2b9868d0d1e16f40d5834b069e06bc36586d5097a1b0a01fc03b04a201c4216855100ea069408b815902ba056c08e86b1040e057c352859d02fe12a4233815108d200fc20484070d961b3c25c84c30daa1b0c0d9822b0ab206ac24e86990d9215bc2c482a109a6145c16986cd056a1b4201fc17f034a01c401d8117023a00fc128842d0aa201d40ac815d02b61ac41e4859d02a217f43488794807f056c0af81590d4a0d2c1a786cb09721b5201dc0750b3a01c40d2817f0952057c0ac815102b61acc1e4808f09e215dc01d8113081a1aac1f086db085a00fc021834d023201042de8273035e1a342ba86c309761d9a01fc07102b2056c0d2817f011e15dc01d811307c21b6c216815f0d56103427880750d660f242ce8151007e0d2c2de8677015d00fe03881a50076044c0ac815b02fe023c23b85770d420f8436d842d081a01d435983c90b3a1cac01f80410962032c39080cd08ea13ec397404182b2057c35581510e6a2b7c1a780de807f0564395872908ce11a401c82d90542080a01dc17f011e15dc0d280710d66057c0ac815b0d4e1b1c08d8091008600fc01d86f30082102420383e30dea2aac09486f6808301c40d2815902b61b1c0af86a70d6605fc047857707c21b6c12d842f09e201d410383c90b3a054402080b50cee19e42de81ab06960d3c37a86fb097a12e411b40b5879202be28a8b688083056c0af86a7034a01c4359809100821b740ac86c702fe023c2bb83e10db6096c2178075079216742548151036606bc0d680af0df61b8437385fd0b7a12ec2f7868d0ece162c06e409182b2056c0d2817f011e15dc1f086db00e21b1c217815f0d4e13c403a86b3040e0f242ce84a902a202d405b86fb012209cc0d786e1097a12ec37a856d0ecd02460ad81510d66057c35381590d8e10bc05b86fb04b602441a580cf0a8a1bd205bc1b3069e024205ac1a502fe023c2bb807107c61e6a047c15b00e2069405a81130d6604ac20484070dee04b40bf81a500e204ac05a811302b6102437a84070dee057c35385050df601d425480b70116023c5bd86e6825b056c09686f4816f057c0ad86a7069e06cc2338463016e174c332861f093a0e6c15086f2825b057c0ad86a708ce11a401c804314b21bca095c15f02b601c40d280b502261a9c28286fb085e01d435983c90b3a05fc2548151092e08ca06ec15b00e20694089815f0d4e046c03a86b3040e0a1c1448039007e00ec0c58b6b0b6605bc25f860501ba07340f44091812211542df80b6819f057c0ad86a709520544227834b0dea12f425c82370ece06ac3478572816b11a414480b500e205640ad86c7081a057c3558075034a1acc103859d02fe12a40a880cf0db604ac096834b069e0d2439587350e5a12f425c83550d861d9c38e82350ae60964573412d834a01c40ac815b0db604ac21686c7081a01d435983c90b3a05fc25481510506118c2de868d0c961d9c2c084a10ad213b426c412b8506118c2a485810a950466021834d01bf0fa422a40cf82fe0564350845d04fa165c2ca80c9894213a43cc40b989421e6205ac4df15bd01d603881a500ea044c0ac81170e6e057435b80b5019a1cbc2808450816b06940388075022e056408985c90e6d01d603881a508ce0a1c03a80cf0a8d02c61dd82ba80eb) (ReplayFast.packedGroup 6 0x263c2428986807b025c02b80df02c600f4214416383ae0e1c00d806705ee0b2456882730c56045c59e40df8856006c04b806700ae0bdc55280df018a0eec0838409090a11fc509410787060a5a06fc0970036019c17b8aa500ae10cc06383b3090a11fc45d409782c60804216803d84de19ac03486070bb60e0c00d805703ae13dc27a809702be0c4406b80d9039a081c1e4811701be2e0c344863f0bca28ac01e81068403058c02b846f08da002c3cc842882c7040c25482950036107c1b0827d00d209bc10083350bb6181c335847f09ba14fc1c1801b03ae13dc0e680d9022e2e0c31f8a2b053e12bc2558162883f015c1418483083e261a25dc90b018a22120d8c1b1008511162478283913203144c5417183ea0eec0b880b0836307d41dd80b106762bbc0b8c177012203ea08ac8b5091622c207fc485117103860188b96812f006c13780690c0a176c08a406980360e0c0d84057869e015c23d847f00d225cc4b782f71192253c00d80e1070e019c563406980ae0d3c034809680af12ec29d8097003604dc23d80db119e26442168445121e0e1c0eb828302e21f6c40f818500ae05dc42d81df005e03fa09bc47b12a903fe00d838703ae2a5c30285d90c5216cc06b829d00ce018403280ff02020afc40487c7026e210a2acc1e30ba914ee25d847b0a75144611d81dc8977144425d847f0a7e025c00d80e10ab21122288c4bb012e0bdc1f4801b118a254c0338aa50766133e2428958897715d401a801b0ab2133c0f185110975133e2ba803500361564267457588fe0d8c0f1801b006a0fa42ba898111a6136c42f89a300c604d40ce8a370b5515d600d846d00120e1c54b86050c520a7c14e82f5057e0aec1b783b309260bc44c1451180360e1c54b862115a1141e0f18acc89771224218446b802a11aa24fc2bb019614c224dc91b090a247a235c2c700562aaa02bc18500ae05da17ec48b138d038600d838715a218ac2ed80e08593006c1c381d7159e2b420b2c007030a2bdc0bb826303520a0414281b703ba0592082c37f0539025e256809708f6145204bc56d012e11ac081c49f12f5025e017810500360e1c08188c500c604d424e85ab0c56025a081c105070e006c017834f03ae1124031849d0936040a082c105003600bc23f8063026a16ac2e184bb02f606143ef85731329041623f85070861040e0eb838700362b1c2d785b705fa175c30186550c56035c0e584f5053a040c082810103ca14f428882c881c3181c070440d869e25c204bc29d057e0aec15c839d012d0c5e2a189be84e30c5c13842d1857e0bd4261417185f2103205dc98b0906261a034c48912d9015e00380bb00d215d40b8805700a60b4408545758176002451480a5067e05322b9c2c7155d15c6244848f132515be14583f7071e0dd225dc17702ea077c25d456d869e13c22b4c48f13851566033825686730cfc19c828a876f0edc19f82bc897b122425e4557891e12245054551857a2e4c237833b16411536499854b890624d22a4c48311e915162428a108a87120c4e1453f932a120c4d143dd87ba073a24dc62b093509ce139829e81c3075c070453b891e14b62448a14849b0fb4126452987da019c2db824d8c9218dc32d839d049914961f687631705148e24788fe81c3035c07081ca8a3f16dc0d845058a0a23da28ac9910906266a283c4831205141624188fe89ff27cc24189f6893719b414e849b09e90d8e244895285bb0d8c16e44fb891e12244ff446388c623b2235c4db08d613ce241885889e311a44b644e192a612fe2418956897312fc24484b889af138424484d689c3271c247891a89ab135446d429785ee0fb4107862f0c6a28ac51d8ad3052d136e23684d98012037225bc2f7096d135e241891c89ab120c46e44d381760202267c48f11b9130e0178b08898317a409144bf917e12f624788f88977066c51b44b98906230225bc20f0cfa18bc15f8aac896b12d42418489125d12d6495848f13fd12ce4c9848f121912c6241882088bb123c41b415b8c52191c0ad829e82bb117447340dd81ba05720d8c6490c5606c2137c383003609ba256c90d06cf120c488415b82b60d9a24fc48312fd12760178b9688d711b4004879702ba2172234c48312e1119e110897688c7120c478445d890623a222ac53108a7099c59842e585ca2d0a228c3ab0575113e1b083e8846b0eac11a420188da00241008b65072d0576349833d02b9083e033820e882f0bdc20b444d937e03144504449919a111e24188d0888b019c467440988120314219c47f116510c623f88fa885f23cc0628880885b11ec215c47f133910a64c480c5112d045606c81150399107e0628894882f019c1f68a4f081f0e04585440d946a2d5414f440b88fe2632204c47f14190ace243889485630acc1588b60880f11ec24089d687d3036c06343e38902257a1f0c05d15550f7609185eb0c090f1e243895284630e1c0eb8230878712344e143c18c2219da1d0c179041605d204bc329012d00ce0198b9686ab123424388f8812f171c2ef809714ca03aa1a7c48d090e264a1a4c8a313850cce246848713b10cc64a0848312910cb61c08592864707d40bb431f890e26c2188c5b7171619241b341e987da019c17b82730ccd00de01b83a103d10c1e1c0815987da019c0ac407980f2015a179c45708c2)) (q (ReplayFast.packedGroup 6 0x12ec48044b388d62b2c100803b096612f4251833d0912233c1c184db16ce1924070886e89b7123c50d44bd840211ac5658329091212f4260c52512f512fe1c184bb87d6164a259cacb065200ec01e800b16b61284291803b0a4a123c5014497801613a452b446b8402116e2478898840311ac100849708b612cc25d8acb007600f400584bf098211d42718383128608841f78b6702be190c0e881d70bce251c51e80cf10250cb61f7832c8983128c48744bf8652149449544b3892e080445f445b892e08044444381870228fc207423180ca2e22100c46b007a002c100849709662b2c0588329057e116c23a84e3097e24e41188936897f0e0c14e84830c4e252c51d8b6688b7152c22d8525096912ce02b849782e2031a22dc03b0946116a100c4b902e20802235c03b007a002c2748475094211ac4578171127511ae01e800b09d211d4250803b08b7120c45b8171128911562b48918874b0e944e144539376122c4de442d885a123c2498a08885b10b4497444d84422b2401780630111111e219842f891e10ba219c9110916244a06ac0d5134a12144c9442b82e2025a200c42b086624121e0c8d5077f122c46843bb8776120c13743bb93a212144e343a589162712190c33d05790126031802f026a01242d742dd891e2882157c9a50906265a091c48909650236031802f026a13042d7407388aa14ba024c5e101d500ee0248123007601cc04684ac841310840b2c425038104de241880e824b120c48d408d86c2031c09b8297067a01a400d8007007a058c04680d589060592046c85d00c616dc01487dc80e712e40348297067a0cd4003803d02c6082415787d90bc6176c2e28383003600f40038009005604042db80d701aa0744092816b02f606c402282bf00e60aec1ce865f01ce0bd404681c10ffd0abe2ed838309061f7400d803d000e111a104c8d10906122c44a813711f9041e230845b06b2041a103c4830f91041e20082ec8093048c01d80490206041c003803d02c60bdc2548009052a0e0c33386250c4e18cc51d82dd07ca0eec0c0865f073a2e4c15d82af14be2d3c22f83bf16ca0f641ed83210ef21ddc3608519092e081c1d283c10a79041e25c803b020e040a0b1cb2704110126254803d000e002414a816312220eec0bd818507061f740248992888f04040248add01ad058e00d84a9007a001c004829502c60bdc33386230b86197c1ce82bb09060afc48683bb02f606140d887d882c70e0c254803d000e002414a84b5077605ec0c2897b0fae012600d8048824700ec0b18123091e23442478447094a006c1c18493134a113444c4447891e00f40058475088e0e0c00d836109262694063844d81620afc14e862714762d9c4d3444789d210be24989a485a70384034429780360e0c5ce4163897a00ec00d848f070609cc4bf4123889e00ee091848f052e00ec0b180c7126604dc1694297888e00ec0b189fb085e0a5c169444780760fa2104cb3715ee0614580817702d606dc1318209044d10ce24988c086e30dc423a403b8076048e0b189928077048c0b1803b02cb122c4cb403b801600f417e829509d60ecc23a82bb057a2e4c112833b067a0b9c01d837507a60a2c1c78b4f02ca12ca091c12302c62332215c48f0916230a214c48b11f9048e0b1801b018a12a401e800700120a544bd82f700ce2b0414b848b085222d4015842a81cb048c07281ce886308243c9442d891624c2215c3bb030a1fd2214c8b5006a250220fc5310a5e114c15e440987e2088409a85b084c309842cb41b180562aba0b1c1b102c615221e4c02b0ae50eee0b58169166605dc0ba8209036e06641318b7d031d0a0e1978a788427143c2848213163906c614181630906122424289351422031c09bc13703610c460148b96836306c4565428382c6120c141417182e2010c09b8acb08862bba141c9fd052e15120b1c4bf090623440b1848300360a0c164c48513490b1e0158101058e29ca141c00b007a0bf414a84eb076611d415d82bd1726089415f833b067a0b9c01d837506fe0f4c14e8b4f051618ac1c782c9093a0a0a164c16503fd058e2238483018a0c4407f8485003600f40038a0905ee019c0b1846b158200d4164434985ee019c5524231844208c2188c48312fe0a5e17b829685fb129430c42c98ff2252450f87a703b20b2214bc01b00ce0a5c55242c996022bdc0db85a6852f0eec1d980c6810b0214455427d8bfe194c29c403d807a15b2139c3ed00ce0bdc139426f85fa272209bcacb02e2028c02140bd890a271202bc483111900f602b803d026d015e01e84d504de006c01e80570706041c05e8b9d1372136c19d89c709ae122c4e4817115de010a05ec057070609bc00d803d000e2e74241827d09b6219c031851f006200a448e87e715ee06140bb80ed03e2014c5a480bd035109f62418107007a26ea02bc26f018a00f402b844d007a150a137c03d00ae09bc530844c84df298401e805709060d22100c483110500f61e4820104de19ac1c1827d03ae13d429b80690c0e2a5c0ef803d052e0b2418888fc87930804137866b070609f40eb84f500d2181c28d8a968623075c2418b8712090b2623783bb0a610a5e530820084fb00f4218803d090611fc4814201807a015c21784831106031447a40df8652149201ec46f001611b43cc803c812f) (ReplayFast.packedGroup 6 0x2de40a8415596f205520c7cb79031d06465bc819089232de4290413f96f204fa246cb791651121e5bc8b22827b2de409e447796f21e4a1fbcb7907ed0d0e5bc834285172de4372422796f20a2a0e1cb79044d06365bc82bd086e2e4c1bc8233031904b65bc830b08f219841528005059a0b2c096812b0516107426284cd03860d72234c06d0259113e07b844b841a043a209c2cf04d90fbe2408b12879b00840af43cb89da0dd21e4c30b094613121e3c50314ca0122069c1011552175c06943bd87e202321cfc02f026a2b8a04ac0950b590d56250828d14a50cae274853085f7018417d4307860e011a0d6c32f03590c9e17a8aaa86270c2c3ba431187661c02183c5c30b55032e05b80cb04720b0a180c42107310bf601382c302da0604545426985fa05e4134822685fb05dc0dc81788187071406142dd8796108c14540f984ca03e40a542c98592238c25e89e885930b244f883f111c90b261f683eb11d506c60d88596858b12040b442c3804e2d4a06bc1010026035a124c4c9098a09242118580858310641e5843505150a7e03082f905c1083e32d8a4d041d09d633882a907962cd2139c30d055106764b1819d121102565258094849f13b42b7415d8046057210ec55114dd07ae14882fc83630a445ad4141802606c209cc285028104b6251813880d70084541404b89ce04b201bc04b090e006c035804b006e25ea035c04b090e0a4400581eb001e0064006806b103907ae025821d0522002c0068023009607ac40e421d80b60e0c13a41eb8706017c13a41b58962207208ec28f144d012e00d804b09e2040c03384b7053e06d4139811d029a267c127885a823b0b0410e802f023a07aa160c997049e2162139c29f04e60ac624182c8836b06d4081429f820612dc0da82b1053e12cc42d42b1820606d425b827309060a7c4cd41b5836a0b7214fc4e9051e02e2139c103051e002c294867d00560afc3ec8a45103a0be4516820e829b1394250847700e9041e2418a088167120c24289488097012c0598273052a0d8400580db043e0a4406e806d067a0c8425284a305720f3408383bd05b2115c21a8a45064e0bb2094c47714d902ce25f804b824613c4139829506c2002c06d828702be0374036833d06420edc05984a505720eac0a6810705b2012c094428786262162091c123095909ce24e806884ab12244cc424f805e04720f5c9a9060e260a0e9c48f144506d61f68067044209342f6860701ca06ba0bec0350ab1057e148868682b70cf415c40dd80da0372005c00b06aa11a2019c0070012093a005c00b02b60e0c00d83c9129e057c4a8400b82b60f244a7815b0706006c01984a5007a002c52d895912a60e7c1618b6082b7006c1c1815b02fa09cc081417d82b600cc1e4817d094225f44cd832b12dd05f60ad800b007a00cc52d817d036a006c1c1815e836b12444c1417d801600f40be803282b700cc01e800b094a056c52d819f8922121c4cb417d94b60f2425f415b801600f401984a514b60e0c00d83c912ea25b40ad866b033e05f44b9419f80661294005865c82fb075c188415b8012056a0aec16b02da060c0c740b383e6068c0bc4033816600cc1aa40b387920574019c033134e1234059415f85620562059c03307920a1a019c033078e11a2019c49508d2113c11083ef00360e0c5c1815f0c82190c31f864903a607542f3867f1456181c0198a3d0aaa073c12a822107de154c2cd8491053a0a7c0f5848d090e0ac416282c10826183c30685ef0c1605642e9863b0bea17ec34a80b3060205f40cf858d095e12ac22581b50c25125624a846889b3267c067882288d30f2423483c912d91306241896c897f25d4245897086570cac29244bd87de27aa1e4c361079112ee247891e8967127412643e78af2158a189c48310b9093e1f38313032e093c06743c98162031c26b817107750e8e017832d80ca16ca188c3870a7109f613e8a9681c3006c1e440b181c202c404b42af80c60884196411d874607942d78a770bc2180c075811d159102260448ac8853304d40ce871a84e30cec15e40e1855e124c157827101620c4425184d90036122414c88fd01c22182188c03b091e2862157c2af090a24341578271090a006c01e800702c612cc25184d9077e0a643ec831110b10a661c1801b001219243158b8306ca0f7c1ce82f105760bd415f8298896700ec28a42af81620aba235c135146d03a6015810101d1111650b848b14290a5e3fa848b0fe509c60588297065209c4260842911f109c62418485120a14945044115822a03fe24180fe8107065c13880828703181c126432d806a141a16ec9990906269a169c7dd09061f62058c3e90161080601d85048163006c05840d989062252058c201088a11ac05882bf15960ca4100803b007a002c259847509d2138c1c084d909760b4c06c822107de0cb41c18b8302be190c32481d10bce038451e80cf100103661c182dd03ae01a414e85db0c0e189c06c81cd1476045c5c142d387060b4c51f8b6685a70b4c43a44bb91ae234c1c181d700d20a743038627039a28ec32a8b830a9e13da1c0c03b070212ec25e822107de0e0c5c1815f0c8607440eb85e70c6628f43a880cf106912f629289848977235c25f88ca87030e0c25d838116ce057c32186330ea2075c5024381940e0e0450e44bb91de)))) (q (q (q (ReplayFast.packedGroup 6 0x96a02ac07900a90d461a8842087cf0ed4062837686a711041a240f981f203da138c52f163e14d207ec3b5018a03f2106c10f021208341384337871a06ea055c47914ba02aa17fc37b00120bb2152c2210399099e1a9828a8493128c12441b184ce06c459841bf846606fa138c0c5148506ee27581ba84670e2416683e704660a920dfc271066e06fc17f833b0add09c6148846d08e62acc1c4838d05760b2c138822681fb113c07e42a189d60d442088375007a0a8427b44b3818a0f5a246c3f70795119e4a784671191090e2598243033111be1c884e706e90ad63318b3b0a210a4614883af074e0c0c19a82b501ca0bfc28c42918aca0ebc1d3830301ca0bfc28341bf866e0bfc1754119837e19ca012c119004a0a42213c02305210dc601e8370883b0d5c28f42a788fa139c1098427083a1232102c021059e154455183e7054e08142378a9a8aef0c540474575871a2a32248c2cb09220a922a8c2cb171a12461a88564848309041308aba886b0ab4248867087cf001c01e86708613089c21a83e686070c2418142ef860a128c2a882ef066a0bfa2b9c3b304c115be1798226828b0b2c166822706720ee40a280a701ed0fe6017802b0f6d0c3e4ef84891251044e39c86ff02261dca17fc3f905fd0c161878305044d15a624288de8ab7124c45e44f5891227721ccc2b9057a0ee427a40c1807a001c00481c301820572189c1810306070a0d7c181030611fc0ae81db038504ae036830b062604ac15685a1035e0e62180c67106020aa203bc077096d11c62428470831b00f40c64471890620ea0ddc5230a5d053e13c814e813300f4238801f00190166002805900a602640dd8a2e898f00f426345599072122c41b44c78766063200ec01d05210c362d685b70c6618ac572425f8422097a03ec07d14cd09ce23f8a7a82cb15ec2634151857e0ca415b4119807a001c004830d148209cc08c8325150a2d94165833d067605941134119807a054417381188aa32e3c178830f044d0ea61c583a906e9153e16683a7057500f6240803c805b00b401a854e805b154441e802d0f651546018802f0aa115562448918829710fc0a584430579085610a8b508aa712143f0455180521ef22a7c02f00561ed22a5c2cf0cf9152612682210e3113061a784c088770ae421d84cb06891516242896687eb279424589e6807b00f41fa848312c5150e24189248a7f12144da4509891621aa274c1e30a85035e55485d701ad0fd601e895e87c311fc4ed848313c106760ce885485ff0fd4113425b85fe0f820a9c15304b6292212ec02103fa0b3c265825d0571132e0388564892b148c29a439f80c60e7a1a3c3d9068d0bf624082fc815702ac33141978902065a246c3910a1110f601084e8879f13b41e7412d894604b21e4c479079109ce012827282c7007c0b1441b89d6123213ac41b04e90c760628494832f02d418e8197007e033c1ae8a5d015506f60de817481570fbc0138661011e168c1ae84ca814f001c00480ab014e14fc21e8ae88a870794493453f801214dc575453183ee14c221ec35b0551098621e82608a7b122446f4435883610d41134129894204a229dc23b14a914e61d982b683e707cc0f781c2823b007408e4313861611e418983d3055913de003825d057511ae031846a89cb0ecc19d84e50575015e02b888884b306e41318afe81a7004c06942518db6094412d82590e3913362598166870f0e1c266898c88d3156c27b437d802e1eaa181c303044d0cde19a8564835f11a40368393066e2bd2090c37d06f603961d7838d044d0346110806707e20b8c31a86370bd2180c0728121039a03440d742538012001c03f8253010d14de1a9835f014d0826230820888431084113453383462d62148c29114fd14a600d801700261eb2292c9630906257a08cc2bd0aca0462246c007086f0ecc20cc37d06970de415e8b93086e10645b28226825f0d2c0974275886e0d44113425d887609d2105c25d02da05ac105848c89d312040b1413f85720aec1a8813e814b029427480aa831b11bc0c6837c8a470af45c9828a879f0ff41bd434788ca0f3c15d8346850309dc14081a88a4329ac0db82770351147e16782b88a3710dc1a2450988fa139c55f42f3871a146428482b50a360ab455f800508e60bca28dc38d0a12146415a846d08de0dec00482f385e20bca28cc2a7054a001c237837a8a130dd41bb846f1561141e17582ed08da0014156435d838e0d721eac3d509fa151a21cc439029d14160878227041a10ec07e44f788da18b227ac359044d097e11d825f03850b16013817502ee0b0c162826308610d0e57a847902560d0c189411994820b0408c44e986ae030a272c3d906a6089a271cab7124d03e607c814e89bb245c24789b289b725344b48221118d0e1e1c3838512b913361c18964826f04dc40844bd92aa268411088ce896f209440a8221100d12ce140828503b911de131847688970af45c98437044d01ee03d805287af03dc07e83d708950cae19582190a6512be21d82a906a209d2255c8bd09262382054c00901511256237811b076a0632218cb79086109d65bc827485fb2de417e42dd96f20b72160cb79058109a65bc826882bb2de40ae408396f2020a172cb7905c9093e5bc824e86732de419c421d96f208720b7cb7902dd0e4e5bc839282a3) (ReplayFast.packedGroup 6 0x5dc13181f91696085403d40158006006c1fa40018006005407f8331000206140bb81df008d03fe001800103ca011e02383c081f3061409c8af70f0605da00ac003002a03e400d87ec81f3004c0014015800600040f28047002a1f0c00d8002802b000c00a85688173049448e40b389161eba032c4850fed011e09a822107e20f72001c0b30172011c14780c909da01940018031091e122450a830d13b2012c11940b9800602e402384eb04fa116a016c413018a0ed45c98a71005a153c0c98443021203da05cc0b9008e000c24780f90096062c0188065091e13ac1d9830d01fe14b207cc003076613ac07c803100ca123c119818a81f300c4032830d01f203fe0188065091e16dc0a8817d05f20744067882081f300c4196860503c6123c50d81cf044223fa05cc363000502ce1018002808f10bc001402d818a0ed4209854f01f208340a7810e800700b40238003054202e4059838510a902e614784c705b60ecc5c98b8109da11d41a9851b054208ac1c58193092a07bc0dd83cb07aa158c12d81b90436077c20180b912aa0e14137889c81730a8420180b3070a257c0e784830c0a0e8c45340b384b606e428a4003805a011c10f8403056202cc162813f087a05ec15f80ff00ca00bc00185c1090612140a087f881670ac414784ed017202ca158c9970916264a137c06509da00bc186894c8167100c27680b300ca120c24289e3061a2862115c2bd17260d1428d822b0795011e016804705b6032a0bfc3f10ea2088431a86030c9a05fa065c3b317260aec26381630196012c1d482d881970ecc5c982bb170213ac1d9841f068a146c0658390808f011c10f4257969e11641a240b3805e03fa023c047005a0ac401480b284230ed4062826d169e11640e6c3db01f102ce3ec8163063a147a023c065005a16dc00186370b82084405984cf139626c424082c5054e153c09f817b0fca0afc1658047015a20a42ba88db044e1d441d787008167084401680b304de073424289aa839b019400185c105b6073425484851352259c2b58481058a0a9c09f817b0fc20afc02380ad104615d4112832f11a90736170847b02c6019400185c1065a181424281cd12ce095c3f0426f80961512059c21100ca16dc31b802d0166012c4ef826f13b102ce4cc80b30952019400185c105b60f8c4af899502c60b1409f856b0fb205ec15f8047015a20742ba8225119a0cbe202857f07e22c5a137c32f0ea210a2059c40702c626444cc806500061704196860512be02cc3ec8257858a04fc056817b0a31084610884cf04de084619680650422095c3028ac105f212144d581cd89b207440e6822111a90b86241848514310846032832d0c0a084412b844484232b0417c89990167207406781d1054a2332016c28f005a084405983b30192213441f82a106922122108c02d108e214c1f080b3835600b605984eb04fa0844170802f005a21f2170c0b30422019419b82e100962422170c2e10466248a19bc28f019213ac186890e85c3150c119c4eb076608cc1ef837516ca0e342918270846716dc31b83b314620b8419482f50a7219a411980cb066d08461b380b309d609f4032891b111200bc1de40b38166084448d8941069600bc20a434b80ca0cb42db86050c6e0d2c4918027023622240f28a97127e11a4561434b80ca13b4147830d017224ea108c49b088200bc01480b311121f2c1a58413124609f41368a71057e0ca423e82f505ee0be449d880f019e00fc1088b7103b911f6596829a88d30bd4141893c888302cc03283bd8b6e18dc45f89430ea208841948a71077900b620183b3005e00b412d83490372222a08dc0c50826046a20ac403111100b6017802d03fa221a1f0c4eb04fa20f41d982bd09720ca406841518c6e18ac16f815105350ad624082b4876312041f0412f882a04ba022c02b00890e4627583b083770ecc0dd41b1888206c2053c03d014d04ae23c812a87170e2c23440e5871203921a3c459068d0dc623e83908527019c27b427385260dc212fc29304e506e601e849682af06e412f41098a0a0422097c157025d147e42c802f11290c3601d830c8a131424434435d86ba06f21dec88910960ef44a1404582020112248c829148a1f9222ec81d148a1f6221cc4890a3d0fee4f780c51159017e02f881884c3157c130856687af122422e4379851a124208dc4ed02360ed41fd837901f20f5c5cd82790871147e24988b4831712244ec415982b20dfc15682f50315146615f80468a2315144af40d981b22262283c49312cd104602f80630ff90c165378241075e0e9c18243b1876208ac1ba4241879e29bc27683fd094a10441d782410846159c2b9855e87230e4455144f780c2201a257c04b0a9e0ecc5c08b9304e2064c1454491804200320d2c03d0349081e10387c488df129c03a440389da09f21f5c3eb14610d5e1ab8344875313ac22f845908060ea2234c4eb0752150423442a180960ecc275854f05762e4c15e827107ee0a841798266889f17040a043858076096a153c02103fa0b3c25782b880970a9c025434b876a113a13ec3b5023603141a54275920a123c46141d7870a075c13e413f827e023a025c46f0096153c13a82bc854f0ecc1d783a708fa0e441538491044d113e27380c50696289221bc339056d10862ae852e84b713ac21b40798032)) (q (ReplayFast.packedGroup 6 0xb603d802f0002005408a83b5063a2e4c538826d02c60b6419d81cc800301ec016802f0972036c01683b309d600cc03d802f034e04d4020800104b500ee13c85948003036c1d984eb0066144c112801500020d84147803d0076107c15e847509ca02bc25182e7097a1ccc1ba80e3084a108c0d886db04a20fcc0894041834e08940ce84db0e3900ce5a6814904ca14d2017c4eb07662e0415d84c7083e2e4c0b1834705b100b6016802f04ea01ec016802f12ce00cc25d89d08067006c48982af03a500be016807b005e100400d80330926241a019c44d04aa2452017c19d01b607ec0d382250166136c066843f0eba1d5c28e8758805b00b446a8015005a259c00d802f001200f401d899f094601d4139837305760b44178402f81b602fc00a807b005a259c00d8427005e0aec5a783d306ee0f7c07f402f81b602fc016801500f6259c213801b005e018c2d585df0b5a292c24e862b026a0e741e380eb01960ca40ef82b916ba05e415f835908c2066c07c809308e6039411484c306f60f7c0468077073d00b606d807b002a02fc11b8591005e00b400d8041001200f402482bb169e0af45c982bf08be0d1c19480650402128c0198075016a0dcc19382f080cb036c05f801b0296089409a83c7093a140c315819b02f20e840fc82770262019407f83df0db6145c39b81170dad0196003800915f60702024c041007a002406d80bf002a01ec016801b046e0e741d3836f05de08041e38049065205bc192404181b602fc00a807b005a006c21380d1031a0aec5a78419057e0d741e9847309ce0ddc1ef82e501fe02d402084d5005e019425b80790979010626484c5032a010207fc08d073e049c25b40d1802a109c0688049077d02d602e880680930e7406d80bf002a01ec016801b005e018c09a83c7093a01242d683290c56077c52585e705722d740bc82bf06b211840cd809301ca08a407c847305fe0f7c05a84c281f301d41b682ea81cb0a04273825f0946160c082821281a30e7400a842701b602fc03d802d00360efc065c46d005e018c09a83c7093a01242d683290c56077c52585e705722d740bc82bf06b2066c14d82eb01260f7c05ac08d00ee047a016c4db005a231c0318065129901f610a8a5080f7005403d807d03d502ce0d3819d0a260494059855a80fb005401e847b048101ee00a84a50ce9005603e8015000201ec05a407d800213ec03d800100fa12d400080cb016901f603d8001051e01f4490893101920e14496407d800201f4068822a80fb000423f807d01a30ecc4c1407d82c601f415e40bf803e03e205ac1071401022614881bf05760af419d813c80f70004245848513fd0196017808880ab0ff425284ed051e01d4263803d043a0f3c1d7826109f20b74182833505d5011e00980170f5d003e16585768007006c45e4001800600040238065001e0a84294400f80ca011c1d9800109da000c00782db046a131c02a82bb17260af41fb848d0326099c0dd839b092a140427e820b0ac5019616d8001008e01ec150806480fb2e4c12b407b876613b411a81fd04b60aec5c982bd03720fdc246819304ce06ec1cd849509fa158c52a823f047a094a023c0030002011c03e807b00ab046c001800f05b60b3c102838900aa107408d80bf050a0714570864e80fb011c0008003001e034403e8003002602d43fc848f0f9d02d624987cd09061f2a03ec4810aea046c2768371059e121c5518a85016a0e2418a805501ca01f415b8663056a0a2c2b040d18002011c08d84ed02120d54025854f09020b1409f85750302060c16583f7044e04841d780c10a4609dc11785850ac5011e001801b01a201940008003001e26d400b8827008e2ae2068c0030036000c06880ff090a005c41740ff802e20c2068c0030036000c007800100ca011c07f840301a222a2023c403008d03fe00780db01f207ec0d3819d029603fc42a4125936a23644d9891703ce0a62087cab909ea249a07fc0b3095503462498056816713a409a871a80cb00b4001400180020ecc27582db00ca0af42638003002a0ca40b1801b061e13740bf853d1179019616d8001002a13ac1d9800300ca02cc068831102fd034600d80130f85019600d80130fdd00b600d80130fa5005627584ae8003000c00082db005a0054032801b0a0d019618e81630036138a00ac2110003000c0078001024a000400a800300261eca00ac10f09020a9c08784810002000c00a8575027e153c1658227075e0af419480ff00ca004c3dc406581a2019443d40158002000c09c8015000504e600987ba824b06ac07cc04701f1043e000800300361422084c2cf0006003c16d82bb0572153c1d7835700a900060008003001e04240928047021d0496084800101f2043e21c805682130004001810900261f02084c4850f7d0006001800f00020424087804709ad043e08480010006003c16d80f9021e04942408371059e0814542838900aa0d6c05f807d030e1332092c493136a0064416410f802e2032084c0010006042424280130fd1042600987e48167006c00987e2800310bc0008481054e000c059806500261fea032c01300c902ce0008481000602cc2ba813f0a9e0b2c11383af057a0ca420480ff8026081a059c00300f7005400980170f6100560098017016500060008014808f058c0c28af7034a) (ReplayFast.packedGroup 6 0x5644194057818a10aa029c03d000e0a1413f81991675014601e8007030a2c0459b805314d603b40b9400b80ae0214028800b136226b40b8853e8017015c04280c500a2002c4df89b702e202f202bc085018a014418f800b0785014602b800b010a031416a805700a2002c04dc085018a026c4f64057810a015c0b885108137120c1fd4099827e0b2c166803d000e168404d4085818e00041598084811f00f40b1401f8032004400f408184ee0994134407d862a02041af808e80df0e0c58d405f842a01f4086845080832c742d282ba807f00fc0a68001051e11ec09f81970106017c0268041059a0244113806f001a0264063409b88960b0421a4099828e0ee40f880fa807f11ec0ba803f02ee05a40b5813b08ed02560c184a108f60c4c0c88164812702640b1408d82f60112044c47b02d605b40ca831280b3008c23f81d9035e0162032c06500f608ec29d822302e6050c0c280a48107009c0ec819107de198c0ed831280f71d541f781570cc501e640d82f912f101de00d80130fd501ce009837c80b3008c02c407180e20d02035c2a914d20ab2033c0b70471019633181190585018e00b8816804b057c01280f30641017e18c83950559014e0b48b331526014a00ec01d000501660c7816880ab009c15a404d8002132a01dc05500990046008803a80af0ccc14440458026011202ac0630169014600080b0809f0b3c0a2404d88222102024c6810edd00ee014805d0075010614784a308f20c2c09683c909f2092201dc0ad060d00d60cf84be804b0cf401a8025014d00de0de81c715b500d6153803d079900c60148030806705ec227403180ba004404a402d800e00240958342804325940948960803f11c42ac40198aa60a5a00ac0a502e9000e2248103002a152c00140158006005402882cf0002097415d82b9007a0de4050809b02f20aac03540158002000c01082cf08760aea001c0030062005400c84d702c611fc23d803b00160fb401c828f0cfa120c15f8055092100660018001062d00560208003800600c429280010162047400a80190cfa0afc1f6805507ad006633e82bf07da015409b4015851e007c00080b1001a047401b8af7030a00540508177005a0af400c80ef100500b633e82bf023a0fb401c828f005a12c422e4031806200cc23d816309ad00ce0198031006a0eec26b816315ee06140b8847f033605dc0ef803b042e06b4318863508d628ec20788a48077273420b89ce806b00c40204033806200044d78863137e00cc23d81630aa900ce00089c105ee012422a800115ee06140b8819b02ee227c0ef846b0c620a0c4e14031803e0004147804d00b200c401980b1001a013c032828f0192074401b824d0c0e0a942b8803a80670134019403180b201340198035006212240f4886e806300c4033805e806b01640268065006600dc01a805680cb0164026810f0356019c219803100bf2b141264059809a0146000855700021532027c0cf00dd01360c28177000601340f681ef017d013657b818502ee098c0ef816308f60e040e581d1153a063c290404b82160162024c001074900ee447803581be2b2a019c5710091000e05d800180060ed400083210066118c02580330006031412d803b08a6000c062804d0066096c216828f00060314000804f001a04cc1da85b5006600d415e82bb0a9e0ce405182a300be26140bc82f30442077c1ef83dc807700ec025c04b006612d400183b506420002027c0030002027c538404d800603141da828f01ee03f425983d107cd00ce00180c504b610bc00180c504b600cc219829505b600ec025c003076a0aec15e80c500020a3c025800d009e01340ba80a301ed012e00183b505760af40628001013e028407b805102e900ce0198003018a0a3c0258027001a000c1da8001057a153c04f80fc809700cc16d803b800603141da8001057a2d3c19f845f16ca195a019c0030826031412d803b0066277201dc0030826031412d85448067000c2098032806b100c001c00101aa0ecc27583b71702131c15d8321000600d403983d90076012c5a78163096900ee1ec803a806b03541d980010642000c01a8065096901064d984831361000e00080d507660aec5c083b709d6000c01a807307b200ec0258b4e806b13ac14784c708ea0ecc15d82a1169e2d941ec842106e9000e06a84eb051e0004263847517020ca41d98321076e08d419c807700e6129c01d838f0afa0dd4287808307be07441498003006a21fc448817f113500d617186350c0600d45188b11002e20aa001c4eb051e0004263847507660c8425383b7046a2e0415d825b067201cc01d808305260ca41c7837507be0b8c3178a2b00ca002402082bf00f2000c45e8b41100901e627583b317020ca403280b902fe245201dc2710076151a03bc0d500ca00045c08235067213ac14784c708ea096c004841b07662e4c1db84a1091a093c212835104e2134c2c78077048608e40c4853080ef2ce40b581f7093d019626381628067122c0194055803200b2024c9250906248a020c379007a0004167837915460e341c4836b086d00ce24289d8805f128c06e402d85f228b414f4015803e2bdc0c280590019000600081ff0002005402a8089005e087a000c015011200b4000803309d609f422d88848067111c016c07b005e000401680c50229))) (q (q (ReplayFast.packedGroup 5 0x1c19184be8013006400a4007810a002c00f801900120614029808300ce11940618085018a001c00581850032007c041806708be00b422c83ff08ca060c0c8805503020d3c26f840d00e20254054846704320b240248768803f0064007834f09fd0066007800b010a0314003803d001205c409f82c5013202440c18041006a00dc00c8533004a0c4c014801f00ca013c22b8597010e0bf403e4029832e06440278319015500660038037058a06040bd813f057e00f415380470076010c01f8287003206a4044817903a2077c0b88073009a00a400885d5102901363ec87d10fc2075c3ef4019800e05c41628183027e0244166804d007a0a9c0f8808101f60e741dc822706320ab41bf83650c9201cc2db80290031011e1628181030604fc04882cd000e013401e82a70012028a021c85b058a05ec09f82bf007a0a9c3ed8011103d00d602b8084804b0b140c18035027d003e042802502e203140078096806b14cc189805903b6013c17e808a804b003c00ac34f0135003e1a7800f12e2002c042803d000e0024153813f058a013416680910306060400a80a3003f002c042853300fe010a00ac085000e05c4062800b058a060c020813f0122026400784a9007a002400a8313003e0194012401f810a05c410f808500160b140bd813f057e00f41538171003d00561628181030605ec09f8091059a0afc003804d007a0a9c13b81f1045e14cc0408b590332011c07d826b02da0e741dc81d103ba0e4c15682f506060c2400a8035101600443e44035841e027c3f84015908a21e4433854910d9003e254800b010a0024007803500a2005413b827b03320fbc27980538346050c0524015810a00d4007805309520144004817901e200542794053810a0314254803500a6002c003803d00f601ac0d084c1038605c409f82c5013201040488025809e115c2cb808705fa158c01284a700ea13bc045c3950a15021e04c800702e2031401e81db048e01f62b184ef004a11ba035c1a90a4206041f74067818a00f40038301010e11841ac806a806b003c0058085000e00f4004808f09e614cc02c815d00ce010c03f803503ea0c8c189824500fa021c22c83ad0655021e062803d000e0b5c180407f807a05740038009027e0b1421882cd06260914043807f063602741cc4043807a02140ae800b000e00240218035058a05e4189816101ea091415e808706360552007c03d02c60284045800b010a001c00484c1027e0b1400782cd0306060404880a3818207c404080fb0772089c1048a8e8143002c162817b01420afc09f84c08143021425480510906207400887d8813f00f400380290022) (ReplayFast.packedGroup 4 0x3c069824b01ae04441168387078a00241748103017628c416f806907ca1e3c097400f869a07540e486bd0d7e12640d984d102a5001602d8005000e0b4c0098003024615b40b880d907f205d40bb828103be07cc2ea81b71511001e091856d02e206140498af70e2e001c11a804a800715b4091800f05a6024c0368002801f0004091856d051e003c0da817101b200e40158101002e016c0308015020600bc19e832101ba2d741ce83ab08da11840ad8a6305da14dc1cb83df057e04cc00c80e702ee00cc2ee401980020e740ef852b0a4e03a42ef86010c822a5c0e581d10a1a0da44c6401781b200ac091856d051e003c0da80170b6e18ac00c817b02ee0b140ef8a99073a0aec19082bf0036149200cc00101b200ac2b6828f001e06d400b85b70c6e2aa451d803914ea0afc15c82bb027e056c194839d003202ec1f582fb154e2be4010896880370a6c14e8383000201e2008c17702f605e40cd80310cf6004200cc07712b6224c3eb82c712f5005614680270019001e003801c801f001c56b400d800e0032005c01b00dd00261478712800f00041f4800680030d3c00084f0800f15c42568085018a002c1a7800f0032001c00a800900c623244b78857005a25ac1f6840d0462023c3ea4015832e25ba003c00b003e065c0428019069e)) (q (ReplayFast.packedGroup 2 0x18142e1800903be09640f98a990baa2a5c0db839d03a20aec0b382bf0816002c1d8400982ee00440bd885501c22162002c001024615b40b880d9000e0b4c080801300060fe401b805f00b62aa42db85ab0bc218dc2e1800502f629d402282bf05720aec09f8329073a2a6407381df03c205e4578822f04d6) (q (ReplayFast.packedGroup 1 0x140068023036a0a1c056805d0b5600042e1808d02e90006000812300060a042b6828f000a003401181b5002a001c169801302e203641fc8a7d0b56) (ReplayFast.packedGroup 0 0x138406a8007024615b40b8828f01b2000c16983f90026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16837 : (runProg 6 (evenMask 217) (s16837,get4 s16837 0) p16837).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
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
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h10 h21 h50 h51 h57 h67 h74 h77 h82 h85 h89 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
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
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s16837 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z6898,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u32 Z1425 32),(R Z7806 u116 116),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R Z2344 u77 77),Z3555⟩,⟨⟨Z295,(R (R Z7301 u77 77) u116 116),Z295,Z295⟩,(R u96 Z1649 96),(R u113 (R u82 Z2558 82) 113),Z3870⟩,⟨⟨(R u10 Z567 10),(R Z7482 u77 77),(R u10 Z567 10),(R u10 Z567 10)⟩,Z1948,Z2988,Z5147⟩,⟨⟨(R u82 Z1016 82),(R (R Z7664 u21 21) u85 85),(R u82 Z1016 82),(R u82 Z1016 82)⟩,Z2144,Z3207,(R Z6270 u116 116)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z6978 u21 21) u85 85) u119 119),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1485,(R Z7850 u119 119),Z1485,Z1485⟩,(R u112 Z2385 112),Z3632⟩,⟨⟨Z342,(R (R Z7347 u89 89) u116 116),Z342,Z342⟩,Z1749,(R u113 Z2712 113),Z4212⟩,⟨⟨(R Z643 u9 9),Z7589,(R Z643 u9 9),(R Z643 u9 9)⟩,Z1971,Z3029,Z5236⟩,⟨⟨Z1180,(R (R Z7681 u21 21) u85 85),Z1180,Z1180⟩,Z2204,(R u112 (R u96 Z3300 96) 112),(R Z6606 u116 116)⟩⟩,⟨⟨⟨Z158,(R (R (R Z7070 u21 21) u77 77) u85 85),Z158,Z158⟩,(R u96 Z1549 96),(R u112 Z2435 112),Z3699⟩,⟨⟨Z404,(R (R Z7419 u77 77) u119 119),Z404,Z404⟩,Z1819,Z2778,Z5022⟩,⟨⟨Z749,(R Z7621 u116 116),Z749,Z749⟩,(R Z2024 u119 119),Z3081,Z5287⟩,⟨⟨(R u96 Z1241 96),(R Z7713 u89 89),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2243 48),Z3351,Z6777⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z7116 u21 21) u85 85),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u96 Z1602 96),(R u112 Z2478 112),Z3829⟩,⟨⟨Z520,(R Z7451 u77 77),Z520,Z520⟩,(R (R Z1896 u33 33) u53 53),(R Z2892 u116 116),Z5091⟩,⟨⟨(R u82 Z920 82),(R (R Z7647 u21 21) u85 85),(R u82 Z920 82),(R u82 Z920 82)⟩,Z2083,Z3153,Z5603⟩,⟨⟨Z1363,(R Z7763 u119 119),Z1363,Z1363⟩,Z2304,Z3427,(R (R Z6827 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6941 u77 77),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1440 96),(R Z7813 u119 119),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2350 48),Z3572⟩,⟨⟨Z299,(R Z7326 u116 116),Z299,Z299⟩,(R u96 Z1655 96),(R u51 (R u49 Z2579 49) 51),Z3876⟩,⟨⟨(R Z613 u74 74),(R (R Z7568 u21 21) u85 85),(R Z613 u74 74),(R Z613 u74 74)⟩,Z1955,Z2993,Z5173⟩,⟨⟨(R u82 Z1029 82),(R (R Z7668 u21 21) u85 85),(R u82 Z1029 82),(R u82 Z1029 82)⟩,Z2164,Z3234,Z6290⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z6986 u89 89) u116 116),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u32 Z1520 32),(R u48 Z2402 48),Z3639⟩,⟨⟨(R Z349 u67 67),Z7360,(R Z349 u67 67),(R Z349 u67 67)⟩,Z1761,Z2734,Z4763⟩,⟨⟨(R u10 Z677 10),Z7596,(R u10 Z677 10),(R u10 Z677 10)⟩,Z1977,Z3037,Z5258⟩,⟨⟨(R (R Z1198 u85 85) u119 119),(R (R Z7685 u21 21) u85 85),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,Z2218,Z3317,(R Z6698 u119 119)⟩⟩,⟨⟨⟨Z165,Z7097,Z165,Z165⟩,(R u96 Z1560 96),(R u48 Z2457 48),Z3706⟩,⟨⟨(R u10 Z470 10),(R (R (R Z7425 u21 21) u77 77) u85 85),(R u10 Z470 10),(R u10 Z470 10)⟩,Z1843,Z2783,Z5063⟩,⟨⟨(R Z771 u77 77),(R Z7628 u119 119),(R Z771 u77 77),(R Z771 u77 77)⟩,(R u48 Z2039 48),Z3105,Z5304⟩,⟨⟨Z1255,(R (R Z7721 u89 89) u116 116),Z1255,Z1255⟩,(R u48 Z2261 48),Z3385,(R (R Z6789 u77 77) u119 119)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z7133 u119 119),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u96 Z1606 96),(R u112 Z2485 112),Z3847⟩,⟨⟨(R Z536 u9 9),(R (R Z7457 u77 77) u119 119),(R Z536 u9 9),(R Z536 u9 9)⟩,Z1913,(R u113 Z2930 113),Z5110⟩,⟨⟨(R u82 (R Z932 u81 81) 82),(R (R Z7651 u21 21) u85 85),(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3157,Z5727⟩,⟨⟨Z1381,Z7769,Z1381,Z1381⟩,Z2310,Z3446,(R Z6837 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6967 u119 119),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z1450 96),(R Z7828 u119 119),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2361 48),Z3613⟩,⟨⟨Z309,(R (R (R Z7332 u21 21) u85 85) u89 89),Z309,Z309⟩,(R u113 (R u65 Z1704 65) 113),(R u51 (R u49 Z2589 49) 51),Z3880⟩,⟨⟨Z621,(R (R (R Z7574 u21 21) u85 85) u119 119),Z621,Z621⟩,Z1959,Z2998,Z5185⟩,⟨⟨(R u82 Z1134 82),(R (R (R Z7673 u21 21) u85 85) u116 116),(R u82 Z1134 82),(R u82 Z1134 82)⟩,Z2170,(R Z3258 u119 119),(R (R (R Z6470 u21 21) u85 85) u116 116)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6999,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u32 Z1531 32),(R u48 Z2407 48),Z3663⟩,⟨⟨Z374,(R (R Z7384 u116 116) u119 119),Z374,Z374⟩,(R u51 Z1775 51),Z2763,Z4904⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z7610,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,Z1997,(R Z3049 u115 115),Z5262⟩,⟨⟨(R u32 Z1218 32),(R (R Z7691 u89 89) u116 116),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2227,Z3324,Z6729⟩⟩,⟨⟨⟨Z187,Z7105,Z187,Z187⟩,(R u32 Z1576 32),(R u48 Z2466 48),Z3758⟩,⟨⟨(R u10 Z476 10),(R (R (R (R Z7430 u21 21) u77 77) u85 85) u119 119),(R u10 Z476 10),(R u10 Z476 10)⟩,Z1853,(R u51 Z2792 51),Z5067⟩,⟨⟨Z777,(R (R (R Z7635 u21 21) u85 85) u89 89),Z777,Z777⟩,(R u112 Z2058 112),Z3121,Z5459⟩,⟨⟨Z1307,(R (R Z7728 u89 89) u119 119),Z1307,Z1307⟩,(R u112 Z2275 112),Z3395,(R (R (R Z6818 u21 21) u85 85) u89 89)⟩⟩,⟨⟨⟨Z247,(R (R Z7159 u116 116) u119 119),Z247,Z247⟩,(R u32 Z1629 32),(R u113 Z2509 113),Z3860⟩,⟨⟨Z550,(R (R Z7464 u77 77) u119 119),Z550,Z550⟩,Z1922,Z2946,Z5133⟩,⟨⟨Z967,(R (R (R Z7656 u21 21) u85 85) u119 119),Z967,Z967⟩,Z2125,Z3181,Z5744⟩,⟨⟨Z1403,Z7781,Z1403,Z1403⟩,Z2315,Z3465,(R Z6859 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z6974 u21 21) u85 85),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u96 Z1458 96),(R Z7844 u119 119),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2375 112),Z3617⟩,⟨⟨Z329,(R (R (R Z7339 u21 21) u85 85) u119 119),Z329,Z329⟩,(R Z1734 u33 33),(R u51 Z2634 51),Z3886⟩,⟨⟨Z632,(R Z7581 u89 89),Z632,Z632⟩,Z1967,(R u51 Z3007 51),Z5217⟩,⟨⟨(R Z1145 u85 85),(R (R (R Z7677 u21 21) u85 85) u116 116),(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R Z2185 u74 74),(R u48 (R u32 Z3274 32) 48),(R (R (R Z6480 u21 21) u85 85) u119 119)⟩⟩,⟨⟨⟨Z141,(R Z7025 u116 116),Z141,Z141⟩,(R u32 Z1535 32),(R u112 Z2431 112),Z3675⟩,⟨⟨Z379,(R Z7393 u119 119),Z379,Z379⟩,(R (R Z1814 u67 67) u115 115),Z2774,Z4932⟩,⟨⟨Z737,Z7617,Z737,Z737⟩,Z2010,Z3054,Z5266⟩,⟨⟨(R u96 Z1232 96),(R (R Z7706 u89 89) u116 116),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2233,Z3333,(R Z6737 u89 89)⟩⟩,⟨⟨⟨(R Z191 u67 67),(R (R (R Z7112 u21 21) u85 85) u116 116),(R Z191 u67 67),(R Z191 u67 67)⟩,(R u32 Z1581 32),(R u112 Z2473 112),Z3762⟩,⟨⟨(R u10 (R Z484 u9 9) 10),(R (R Z7434 u77 77) u89 89),(R u10 (R Z484 u9 9) 10),(R u10 (R Z484 u9 9) 10)⟩,(R Z1870 u116 116),Z2865,Z5071⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R (R Z7641 u21 21) u85 85) u89 89),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u112 Z2067 112),Z3133,Z5536⟩,⟨⟨(R u82 Z1348 82),(R (R Z7755 u116 116) u119 119),(R u82 Z1348 82),(R u82 Z1348 82)⟩,(R u112 Z2285 112),Z3418,(R (R (R Z6823 u21 21) u85 85) u116 116)⟩⟩,⟨⟨⟨Z263,(R Z7169 u119 119),Z263,Z263⟩,(R u96 Z1644 96),(R u113 Z2554 113),Z3864⟩,⟨⟨(R Z562 u67 67),(R (R (R Z7475 u77 77) u116 116) u119 119),(R Z562 u67 67),(R Z562 u67 67)⟩,Z1931,Z2978,Z5143⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R Z7660 u21 21) u85 85),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,Z2133,Z3190,Z5799⟩,⟨⟨(R Z1409 u89 89),(R Z7793 u119 119),(R Z1409 u89 89),(R Z1409 u89 89)⟩,Z2332,Z3533,(R Z6879 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R Z6920 u21 21) u85 85),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u32 Z1430 32),(R Z7808 u119 119),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R Z2345 u77 77),Z3559⟩,⟨⟨Z296,(R (R Z7303 u77 77) u119 119),Z296,Z296⟩,(R u96 Z1650 96),(R u51 (R u49 Z2576 49) 51),Z3873⟩,⟨⟨(R u10 Z568 10),(R (R Z7483 u77 77) u119 119),(R u10 Z568 10),(R u10 Z568 10)⟩,Z1951,Z2989,Z5152⟩,⟨⟨(R u82 Z1017 82),(R (R Z7665 u21 21) u85 85),(R u82 Z1017 82),(R u82 Z1017 82)⟩,(R u10 Z2145 10),Z3208,(R Z6272 u116 116)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z6980 u21 21) u85 85),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R Z7851 u119 119),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,(R u112 Z2386 112),Z3633⟩,⟨⟨Z346,(R (R Z7349 u89 89) u119 119),Z346,Z346⟩,Z1751,(R u113 Z2713 113),Z4236⟩,⟨⟨(R Z644 u9 9),(R Z7591 u116 116),(R Z644 u9 9),(R Z644 u9 9)⟩,Z1972,Z3031,Z5242⟩,⟨⟨Z1191,(R (R (R Z7682 u21 21) u85 85) u119 119),Z1191,Z1191⟩,Z2205,(R u112 (R u96 Z3306 96) 112),(R Z6670 u116 116)⟩⟩,⟨⟨⟨Z159,(R Z7077 u77 77),Z159,Z159⟩,(R u96 Z1556 96),(R u112 Z2436 112),Z3701⟩,⟨⟨Z405,(R Z7421 u77 77),Z405,Z405⟩,Z1821,Z2780,Z5058⟩,⟨⟨Z767,(R Z7622 u116 116),Z767,Z767⟩,Z2025,Z3101,Z5293⟩,⟨⟨(R u96 Z1242 96),(R (R Z7714 u89 89) u119 119),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2249 48),Z3352,(R Z6783 u77 77)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z7121 u89 89),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u96 Z1603 96),(R u112 Z2480 112),Z3830⟩,⟨⟨Z522,(R Z7453 u77 77),Z522,Z522⟩,(R (R Z1897 u33 33) u53 53),(R u113 Z2921 113),Z5097⟩,⟨⟨(R u82 Z927 82),(R (R (R Z7648 u21 21) u85 85) u119 119),(R u82 Z927 82),(R u82 Z927 82)⟩,(R (R Z2105 u9 9) u33 33),Z3154,Z5634⟩,⟨⟨Z1374,(R Z7764 u119 119),Z1374,Z1374⟩,Z2305,Z3430,(R Z6829 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z6942 u77 77) u119 119),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1444 96),(R (R Z7819 u116 116) u119 119),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2351 48),Z3575⟩,⟨⟨Z300,Z7327,Z300,Z300⟩,(R u96 Z1658 96),(R u51 (R u49 Z2586 49) 51),Z3877⟩,⟨⟨(R Z614 u74 74),(R (R Z7571 u21 21) u85 85),(R Z614 u74 74),(R Z614 u74 74)⟩,Z1956,Z2995,Z5178⟩,⟨⟨(R Z1040 u116 116),(R (R (R Z7669 u21 21) u85 85) u119 119),(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z2165,Z3235,(R (R Z6326 u77 77) u116 116)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z6988 u89 89) u119 119),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u32 Z1521 32),(R u48 Z2403 48),Z3641⟩,⟨⟨(R Z352 u67 67),(R Z7364 u116 116),(R Z352 u67 67),(R Z352 u67 67)⟩,Z1762,Z2748,Z4773⟩,⟨⟨(R u10 Z678 10),(R Z7606 u116 116),(R u10 Z678 10),(R u10 Z678 10)⟩,Z1989,Z3041,Z5259⟩,⟨⟨(R (R Z1200 u85 85) u119 119),(R (R Z7687 u21 21) u85 85),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,Z2223,Z3319,(R (R Z6719 u21 21) u85 85)⟩⟩,⟨⟨⟨Z180,(R Z7101 u116 116),Z180,Z180⟩,(R u32 Z1573 32),(R u48 Z2460 48),Z3722⟩,⟨⟨(R u10 Z471 10),(R (R (R Z7426 u21 21) u77 77) u85 85),(R u10 Z471 10),(R u10 Z471 10)⟩,Z1845,Z2784,Z5064⟩,⟨⟨(R Z772 u77 77),(R Z7629 u119 119),(R Z772 u77 77),(R Z772 u77 77)⟩,(R u48 Z2045 48),Z3108,Z5305⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z7722 u89 89) u116 116),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u112 Z2269 112),Z3392,(R Z6812 u116 116)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z7135,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u96 Z1607 96),(R u112 Z2487 112),Z3848⟩,⟨⟨(R Z538 u9 9),(R Z7460 u77 77),(R Z538 u9 9),(R Z538 u9 9)⟩,Z1918,(R u113 Z2933 113),Z5116⟩,⟨⟨(R u82 (R Z933 u81 81) 82),(R (R Z7652 u21 21) u85 85),(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,Z2113,Z3163,Z5733⟩,⟨⟨Z1385,Z7775,Z1385,Z1385⟩,Z2312,Z3447,Z6840⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z6968,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u96 Z1452 96),Z7830,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2362 48),Z3614⟩,⟨⟨Z321,(R (R Z7335 u21 21) u85 85),Z321,Z321⟩,(R u113 (R u65 Z1705 65) 113),(R u51 (R u49 Z2590 49) 51),Z3881⟩,⟨⟨Z622,(R (R Z7576 u21 21) u85 85),Z622,Z622⟩,Z1960,Z2999,Z5186⟩,⟨⟨(R u82 Z1138 82),(R (R (R (R Z7674 u21 21) u85 85) u116 116) u119 119),(R u82 Z1138 82),(R u82 Z1138 82)⟩,Z2176,Z3260,(R (R (R Z6472 u21 21) u85 85) u116 116)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z7012 u119 119),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u32 Z1532 32),(R u48 Z2411 48),Z3665⟩,⟨⟨Z375,(R Z7385 u116 116),Z375,Z375⟩,(R u51 Z1785 51),Z2764,Z4910⟩,⟨⟨Z724,(R Z7612 u116 116),Z724,Z724⟩,Z1999,(R Z3050 u115 115),Z5263⟩,⟨⟨(R u32 Z1221 32),(R (R Z7693 u89 89) u119 119),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2229,Z3325,Z6732⟩⟩,⟨⟨⟨(R Z188 u67 67),Z7106,(R Z188 u67 67),(R Z188 u67 67)⟩,(R u32 Z1578 32),(R u48 Z2468 48),Z3759⟩,⟨⟨(R u10 (R Z480 u9 9) 10),(R (R (R Z7431 u21 21) u77 77) u85 85),(R u10 (R Z480 u9 9) 10),(R u10 (R Z480 u9 9) 10)⟩,(R Z1865 u116 116),Z2795,Z5068⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R (R (R Z7637 u21 21) u85 85) u89 89) u116 116),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u112 Z2061 112),(R (R Z3130 u53 53) u57 57),Z5490⟩,⟨⟨(R u10 Z1310 10),(R Z7735 u116 116),(R u10 Z1310 10),(R u10 Z1310 10)⟩,(R u112 Z2279 112),Z3397,(R (R Z6819 u21 21) u85 85)⟩⟩,⟨⟨⟨Z249,(R Z7161 u116 116),Z249,Z249⟩,(R u32 Z1633 32),(R u113 Z2515 113),Z3861⟩,⟨⟨Z551,(R (R Z7468 u77 77) u116 116),Z551,Z551⟩,Z1923,Z2959,Z5138⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R (R Z7657 u21 21) u85 85),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,Z2128,Z3182,Z5745⟩,⟨⟨Z1404,(R Z7782 u116 116),Z1404,Z1404⟩,Z2316,Z3510,(R (R Z6870 u116 116) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R (R Z6975 u21 21) u85 85),(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z1466,(R Z7845 u119 119),Z1466,Z1466⟩,(R u112 Z2376 112),Z3618⟩,⟨⟨Z330,(R (R Z7342 u21 21) u85 85),Z330,Z330⟩,(R (R Z1735 u33 33) u50 50),(R u51 Z2636 51),Z4124⟩,⟨⟨Z633,(R (R Z7582 u89 89) u116 116),Z633,Z633⟩,Z1968,(R u51 Z3008 51),Z5223⟩,⟨⟨Z1148,(R (R (R Z7678 u21 21) u85 85) u119 119),Z1148,Z1148⟩,(R Z2188 u74 74),(R u48 (R u32 Z3280 32) 48),(R (R Z6490 u21 21) u85 85)⟩⟩,⟨⟨⟨Z146,(R Z7032 u119 119),Z146,Z146⟩,(R u96 Z1546 96),(R u112 Z2432 112),Z3677⟩,⟨⟨Z380,Z7395,Z380,Z380⟩,(R (R Z1815 u67 67) u115 115),Z2775,Z5007⟩,⟨⟨Z738,(R Z7618 u116 116),Z738,Z738⟩,Z2014,Z3075,Z5267⟩,⟨⟨(R u96 Z1235 96),(R (R Z7708 u89 89) u119 119),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2235,Z3335,Z6746⟩⟩,⟨⟨⟨Z194,(R (R Z7113 u21 21) u85 85),Z194,Z194⟩,(R u32 Z1582 32),(R u112 Z2474 112),Z3763⟩,⟨⟨Z512,(R (R (R Z7438 u77 77) u89 89) u116 116),Z512,Z512⟩,Z1871,Z2866,Z5072⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z7644 u21 21) u85 85),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u112 Z2071 112),Z3139,Z5537⟩,⟨⟨(R u82 Z1351 82),(R Z7756 u116 116),(R u82 Z1351 82),(R u82 Z1351 82)⟩,(R u112 Z2286 112),Z3420,(R (R Z6824 u21 21) u85 85)⟩⟩,⟨⟨⟨Z276,Z7172,Z276,Z276⟩,(R u96 Z1645 96),(R u113 (R u82 Z2555 82) 113),Z3866⟩,⟨⟨(R Z563 u67 67),(R (R Z7476 u77 77) u116 116),(R Z563 u67 67),(R Z563 u67 67)⟩,Z1934,Z2982,Z5144⟩,⟨⟨Z989,(R (R (R Z7661 u21 21) u85 85) u116 116),Z989,Z989⟩,Z2134,Z3193,Z5879⟩,⟨⟨(R Z1410 u89 89),(R Z7797 u116 116),(R Z1410 u89 89),(R Z1410 u89 89)⟩,Z2333,Z3540,Z6883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z6933 u77 77),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u32 Z1431 32),Z7809,(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R Z2346 u77 77),Z3560⟩,⟨⟨Z297,(R (R Z7320 u21 21) u85 85),Z297,Z297⟩,(R u96 Z1652 96),(R u51 (R u49 Z2577 49) 51),Z3874⟩,⟨⟨(R u10 Z569 10),(R (R Z7484 u77 77) u119 119),(R u10 Z569 10),(R u10 Z569 10)⟩,Z1953,Z2990,Z5160⟩,⟨⟨(R u82 Z1018 82),(R (R Z7666 u21 21) u85 85),(R u82 Z1018 82),(R u82 Z1018 82)⟩,(R u10 Z2146 10),Z3210,Z6274⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z6981 u21 21) u85 85),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R Z1517 u77 77) u85 85) u89 89),(R u112 Z2387 112),Z3635⟩,⟨⟨(R Z347 u67 67),(R Z7350 u89 89),(R Z347 u67 67),(R Z347 u67 67)⟩,Z1759,(R u113 Z2724 113),Z4751⟩,⟨⟨Z671,(R Z7593 u119 119),Z671,Z671⟩,Z1974,Z3032,Z5247⟩,⟨⟨(R (R Z1196 u85 85) u119 119),(R (R (R Z7683 u21 21) u85 85) u119 119),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,Z2214,(R u112 (R u96 Z3309 96) 112),Z6686⟩⟩,⟨⟨⟨Z162,(R (R Z7078 u77 77) u119 119),Z162,Z162⟩,(R u96 Z1557 96),(R u112 Z2437 112),Z3703⟩,⟨⟨(R u65 Z447 65),(R (R (R (R Z7423 u21 21) u77 77) u85 85) u89 89),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1822,Z2781,Z5060⟩,⟨⟨Z768,(R Z7623 u119 119),Z768,Z768⟩,(R Z2027 u119 119),(R Z3103 u116 116),Z5298⟩,⟨⟨(R u96 Z1244 96),(R Z7716 u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2253 48),Z3359,(R (R Z6787 u77 77) u116 116)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z7122 u89 89) u116 116),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u96 Z1604 96),(R u112 Z2481 112),Z3831⟩,⟨⟨Z529,(R Z7454 u77 77),Z529,Z529⟩,Z1899,(R u113 Z2924 113),Z5100⟩,⟨⟨(R u82 (R Z930 u81 81) 82),(R (R Z7649 u21 21) u85 85),(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3155,Z5658⟩,⟨⟨Z1376,(R Z7765 u119 119),Z1376,Z1376⟩,Z2306,Z3434,(R (R Z6833 u89 89) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),(R Z6960 u89 89),(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R u96 Z1445 96),(R Z7820 u116 116),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2352 48),Z3577⟩,⟨⟨Z302,(R Z7328 u119 119),Z302,Z302⟩,(R u113 (R u65 Z1695 65) 113),(R u51 (R u49 Z2587 49) 51),Z3878⟩,⟨⟨Z616,(R (R (R Z7572 u21 21) u85 85) u116 116),Z616,Z616⟩,Z1957,Z2996,Z5183⟩,⟨⟨(R Z1119 u21 21),(R (R Z7670 u21 21) u85 85),(R Z1119 u21 21),(R Z1119 u21 21)⟩,Z2167,Z3236,(R (R Z6334 u77 77) u119 119)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6990 u89 89),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u32 Z1522 32),(R u48 Z2404 48),Z3656⟩,⟨⟨Z354,(R Z7366 u119 119),Z354,Z354⟩,Z1763,Z2749,Z4779⟩,⟨⟨Z680,Z7607,Z680,Z680⟩,Z1992,Z3044,Z5260⟩,⟨⟨(R u32 Z1209 32),(R Z7688 u89 89),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2225,Z3321,Z6721⟩⟩,⟨⟨⟨Z182,Z7102,Z182,Z182⟩,(R u32 Z1574 32),(R u48 Z2461 48),Z3739⟩,⟨⟨(R u10 Z472 10),(R (R (R (R Z7428 u21 21) u77 77) u85 85) u116 116),(R u10 Z472 10),(R u10 Z472 10)⟩,Z1846,Z2785,Z5065⟩,⟨⟨(R Z773 u77 77),(R (R (R Z7633 u21 21) u85 85) u89 89),(R Z773 u77 77),(R Z773 u77 77)⟩,(R u48 Z2048 48),Z3109,Z5306⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z7723 u89 89) u119 119),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u112 Z2273 112),Z3393,(R Z6814 u119 119)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z7148 u119 119),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u96 Z1608 96),(R u113 Z2507 113),Z3849⟩,⟨⟨Z541,(R (R Z7462 u77 77) u116 116),Z541,Z541⟩,Z1919,(R u113 Z2936 113),Z5122⟩,⟨⟨(R u82 (R Z934 u81 81) 82),(R (R (R Z7654 u21 21) u85 85) u116 116),(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,Z2121,Z3179,Z5738⟩,⟨⟨Z1394,(R Z7776 u116 116),Z1394,Z1394⟩,Z2313,Z3449,Z6846⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R Z6971 u21 21) u85 85) u89 89),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z1456 96),(R (R Z7833 u116 116) u119 119),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2363 48),Z3615⟩,⟨⟨Z323,(R (R (R Z7337 u21 21) u85 85) u116 116),Z323,Z323⟩,Z1712,(R u51 (R u49 Z2591 49) 51),Z3883⟩,⟨⟨Z626,(R (R Z7577 u21 21) u85 85),Z626,Z626⟩,Z1963,(R u51 Z3004 51),Z5203⟩,⟨⟨(R u82 Z1139 82),(R (R (R Z7675 u21 21) u85 85) u116 116),(R u82 Z1139 82),(R u82 Z1139 82)⟩,Z2179,(R Z3261 u119 119),(R (R Z6474 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z7013,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1533 32),(R u112 Z2428 112),Z3666⟩,⟨⟨Z377,(R Z7386 u116 116),Z377,Z377⟩,Z1796,Z2769,Z4916⟩,⟨⟨Z735,(R Z7614 u119 119),Z735,Z735⟩,Z2004,(R Z3051 u115 115),Z5264⟩,⟨⟨Z1224,(R Z7695 u89 89),Z1224,Z1224⟩,Z2230,Z3326,Z6735⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z7108 u21 21) u85 85),(R Z189 u67 67),(R Z189 u67 67)⟩,(R u32 Z1579 32),(R u48 Z2471 48),Z3760⟩,⟨⟨(R u10 (R Z481 u9 9) 10),(R (R (R Z7432 u21 21) u77 77) u85 85),(R u10 (R Z481 u9 9) 10),(R u10 (R Z481 u9 9) 10)⟩,Z1866,Z2841,Z5069⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R (R Z7638 u21 21) u85 85) u89 89),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u112 Z2064 112),(R (R Z3131 u53 53) u57 57),Z5501⟩,⟨⟨(R u10 Z1313 10),(R Z7737 u119 119),(R u10 Z1313 10),(R u10 Z1313 10)⟩,(R u112 Z2280 112),Z3399,(R (R Z6820 u21 21) u85 85)⟩⟩,⟨⟨⟨Z261,Z7166,Z261,Z261⟩,(R u32 Z1642 32),(R (R u113 (R Z2521 u81 81) 113) u115 115),Z3862⟩,⟨⟨Z554,(R (R Z7470 u77 77) u119 119),Z554,Z554⟩,Z1924,(R (R Z2970 u50 50) u57 57),Z5139⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R Z7658 u21 21) u85 85),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,Z2130,Z3184,Z5746⟩,⟨⟨Z1406,(R Z7786 u116 116),Z1406,Z1406⟩,Z2326,Z3512,(R Z6872 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R (R Z6976 u21 21) u85 85) u116 116),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1476,Z7847,Z1476,Z1476⟩,(R u112 Z2377 112),Z3619⟩,⟨⟨Z336,(R Z7343 u89 89),Z336,Z336⟩,(R (R Z1736 u33 33) u50 50),Z2645,Z4148⟩,⟨⟨Z634,(R (R Z7584 u89 89) u119 119),Z634,Z634⟩,Z1969,Z3018,Z5224⟩,⟨⟨Z1167,(R (R Z7679 u21 21) u85 85),Z1167,Z1167⟩,Z2189,(R u48 (R u32 Z3283 32) 48),Z6566⟩⟩,⟨⟨⟨Z150,Z7055,Z150,Z150⟩,(R u96 Z1547 96),(R u112 Z2433 112),Z3684⟩,⟨⟨Z391,(R Z7413 u77 77),Z391,Z391⟩,(R (R Z1817 u67 67) u115 115),Z2776,Z5008⟩,⟨⟨Z739,(R (R Z7619 u116 116) u119 119),Z739,Z739⟩,Z2016,Z3077,Z5272⟩,⟨⟨(R u96 Z1236 96),(R Z7710 u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2238,Z3337,Z6766⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z7114 u21 21) u85 85) u119 119),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u96 Z1599 96),(R u112 Z2476 112),Z3764⟩,⟨⟨Z518,(R (R (R Z7440 u77 77) u89 89) u119 119),Z518,Z518⟩,(R (R Z1892 u33 33) u53 53),(R (R Z2887 u116 116) u119 119),Z5077⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z7645 u21 21) u85 85),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u112 Z2073 112),Z3145,Z5541⟩,⟨⟨(R (R Z1356 u74 74) u89 89),(R Z7757 u116 116),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,(R u112 Z2287 112),Z3422,(R (R (R Z6825 u21 21) u85 85) u119 119)⟩⟩,⟨⟨⟨Z289,(R Z7294 u77 77),Z289,Z289⟩,(R u96 Z1646 96),(R u113 Z2556 113),Z3868⟩,⟨⟨(R Z564 u67 67),(R (R Z7477 u77 77) u116 116),(R Z564 u67 67),(R Z564 u67 67)⟩,Z1936,Z2984,Z5145⟩,⟨⟨(R Z1013 u18 18),(R (R Z7662 u21 21) u85 85),(R Z1013 u18 18),(R Z1013 u18 18)⟩,Z2135,Z3201,Z5951⟩,⟨⟨(R Z1412 u89 89),(R Z7799 u119 119),(R Z1412 u89 89),(R Z1412 u89 89)⟩,Z2338,Z3546,(R (R Z6889 u21 21) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z6934 u21 21) u77 77) u85 85),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z1432 32),Z7811,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2349 48),Z3561⟩,⟨⟨Z298,Z7322,Z298,Z298⟩,(R u96 Z1653 96),(R u51 (R u49 Z2578 49) 51),Z3875⟩,⟨⟨Z590,(R (R (R Z7567 u21 21) u85 85) u89 89),Z590,Z590⟩,Z1954,Z2991,Z5167⟩,⟨⟨(R u82 Z1027 82),(R (R (R Z7667 u21 21) u85 85) u116 116),(R u82 Z1027 82),(R u82 Z1027 82)⟩,(R u10 Z2156 10),Z3211,(R Z6278 u119 119)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z6982 u89 89),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,(R (R (R Z1518 u77 77) u85 85) u89 89),(R u112 Z2388 112),Z3637⟩,⟨⟨(R Z348 u67 67),(R Z7358 u119 119),(R Z348 u67 67),(R Z348 u67 67)⟩,Z1760,(R (R Z2731 u85 85) u119 119),Z4757⟩,⟨⟨(R u10 Z676 10),Z7595,(R u10 Z676 10),(R u10 Z676 10)⟩,Z1976,Z3035,Z5253⟩,⟨⟨(R (R Z1197 u85 85) u119 119),(R (R (R Z7684 u21 21) u85 85) u119 119),(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,Z2217,(R u112 (R u96 Z3310 96) 112),(R Z6694 u119 119)⟩⟩,⟨⟨⟨Z164,(R Z7096 u89 89),Z164,Z164⟩,(R u96 Z1558 96),(R u48 Z2456 48),Z3704⟩,⟨⟨(R (R (R Z455 u74 74) u77 77) u89 89),(R (R (R Z7424 u21 21) u77 77) u85 85),(R (R (R Z455 u74 74) u77 77) u89 89),(R (R (R Z455 u74 74) u77 77) u89 89)⟩,Z1834,Z2782,Z5062⟩,⟨⟨Z769,Z7624,Z769,Z769⟩,(R Z2028 u119 119),(R Z3104 u116 116),Z5303⟩,⟨⟨(R u96 Z1245 96),(R (R (R Z7719 u89 89) u116 116) u119 119),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2255 48),Z3384,(R Z6788 u77 77)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z7124 u89 89) u119 119),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u96 Z1605 96),(R u112 Z2483 112),Z3842⟩,⟨⟨(R Z534 u9 9),(R (R Z7455 u77 77) u116 116),(R Z534 u9 9),(R Z534 u9 9)⟩,Z1911,(R u113 Z2927 113),Z5104⟩,⟨⟨(R u82 (R Z931 u81 81) 82),(R (R Z7650 u21 21) u85 85),(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3156,Z5720⟩,⟨⟨Z1380,Z7768,Z1380,Z1380⟩,Z2308,Z3445,(R (R Z6835 u89 89) u119 119)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z6965 u116 116),Z35,Z35⟩,⟨(R u96 Z1446 96),(R Z7821 u116 116),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2360 48),Z3578⟩,⟨⟨Z308,Z7331,Z308,Z308⟩,(R u113 (R u65 Z1701 65) 113),(R u51 (R u49 Z2588 49) 51),Z3879⟩,⟨⟨(R Z617 u74 74),(R (R Z7573 u21 21) u85 85),(R Z617 u74 74),(R Z617 u74 74)⟩,Z1958,Z2997,Z5184⟩,⟨⟨(R u82 Z1133 82),(R (R Z7671 u21 21) u85 85),(R u82 Z1133 82),(R u82 Z1133 82)⟩,Z2168,Z3250,(R (R Z6455 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z6995 u116 116),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u32 Z1523 32),(R u48 Z2405 48),Z3661⟩,⟨⟨Z372,(R Z7383 u116 116),Z372,Z372⟩,Z1765,Z2754,Z4854⟩,⟨⟨Z695,(R Z7608 u119 119),Z695,Z695⟩,Z1993,(R Z3046 u115 115),Z5261⟩,⟨⟨(R u32 Z1215 32),(R Z7690 u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2226,Z3323,(R Z6727 u119 119)⟩⟩,⟨⟨⟨Z183,(R Z7103 u119 119),Z183,Z183⟩,(R u32 Z1575 32),(R u48 Z2462 48),Z3756⟩,⟨⟨(R u10 Z475 10),(R (R (R Z7429 u21 21) u77 77) u85 85),(R u10 Z475 10),(R u10 Z475 10)⟩,Z1848,Z2786,Z5066⟩,⟨⟨(R Z774 u77 77),(R (R (R Z7634 u21 21) u85 85) u89 89),(R Z774 u77 77),(R Z774 u77 77)⟩,(R u48 Z2050 48),Z3115,Z5368⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z7727 u89 89) u119 119),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u112 Z2274 112),Z3394,Z6816⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),(R Z7158 u116 116),(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,(R u32 Z1628 32),(R u113 Z2508 113),Z3854⟩,⟨⟨Z548,(R Z7463 u77 77),Z548,Z548⟩,Z1920,(R Z2942 u89 89),Z5127⟩,⟨⟨Z936,(R (R Z7655 u21 21) u85 85),Z936,Z936⟩,Z2122,Z3180,Z5743⟩,⟨⟨Z1395,(R Z7778 u119 119),Z1395,Z1395⟩,Z2314,Z3452,Z6847⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R (R Z6973 u21 21) u85 85),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u96 Z1457 96),(R Z7835 u116 116),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2364 48),Z3616⟩,⟨⟨Z326,(R (R Z7338 u21 21) u85 85),Z326,Z326⟩,(R (R Z1733 u33 33) u50 50),(R u51 Z2633 51),Z3885⟩,⟨⟨Z628,(R Z7578 u89 89),Z628,Z628⟩,Z1966,Z3005,Z5211⟩,⟨⟨(R u82 Z1140 82),(R (R (R Z7676 u21 21) u85 85) u116 116),(R u82 Z1140 82),(R u82 Z1140 82)⟩,(R Z2184 u74 74),(R Z3262 u119 119),(R (R (R Z6478 u21 21) u85 85) u119 119)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z7023 u116 116) u119 119),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1534 32),(R u112 Z2429 112),Z3670⟩,⟨⟨Z378,(R Z7388 u119 119),Z378,Z378⟩,(R Z1812 u115 115),Z2771,Z4926⟩,⟨⟨Z736,Z7615,Z736,Z736⟩,Z2007,Z3052,Z5265⟩,⟨⟨(R u96 Z1229 96),(R Z7698 u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2232,Z3327,(R (R Z6736 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z190 u67 67),(R (R Z7109 u21 21) u85 85),(R Z190 u67 67),(R Z190 u67 67)⟩,(R u32 Z1580 32),(R u112 Z2472 112),Z3761⟩,⟨⟨(R u10 (R Z483 u9 9) 10),(R (R (R Z7433 u21 21) u77 77) u85 85),(R u10 (R Z483 u9 9) 10),(R u10 (R Z483 u9 9) 10)⟩,(R Z1869 u116 116),Z2864,Z5070⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R (R (R Z7639 u21 21) u85 85) u89 89) u119 119),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u112 Z2065 112),Z3132,Z5521⟩,⟨⟨(R u10 Z1317 10),(R Z7754 u116 116),(R u10 Z1317 10),(R u10 Z1317 10)⟩,(R u112 Z2281 112),Z3417,(R (R Z6821 u21 21) u85 85)⟩⟩,⟨⟨⟨Z262,(R Z7168 u119 119),Z262,Z262⟩,(R u96 Z1643 96),(R u113 Z2553 113),Z3863⟩,⟨⟨(R Z560 u67 67),(R (R Z7474 u77 77) u116 116),(R Z560 u67 67),(R Z560 u67 67)⟩,Z1930,(R (R Z2971 u50 50) u57 57),Z5141⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R Z7659 u21 21) u85 85),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,Z2131,Z3189,Z5798⟩,⟨⟨(R Z1407 u89 89),(R Z7787 u119 119),(R Z1407 u89 89),(R Z1407 u89 89)⟩,Z2327,Z3528,(R Z6873 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z6977 u21 21) u85 85),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1482,(R Z7849 u119 119),Z1482,Z1482⟩,(R u112 Z2378 112),Z3620⟩,⟨⟨Z341,(R Z7346 u89 89),Z341,Z341⟩,(R (R Z1737 u33 33) u50 50),Z2646,Z4172⟩,⟨⟨(R Z640 u9 9),(R Z7586 u89 89),(R Z640 u9 9),(R Z640 u9 9)⟩,Z1970,Z3026,Z5230⟩,⟨⟨(R Z1174 u21 21),(R (R Z7680 u21 21) u85 85),(R Z1174 u21 21),(R Z1174 u21 21)⟩,Z2203,(R u48 (R u32 Z3284 32) 48),Z6602⟩⟩,⟨⟨⟨Z152,(R Z7069 u77 77),Z152,Z152⟩,(R u96 Z1548 96),(R u112 Z2434 112),Z3697⟩,⟨⟨Z403,(R (R Z7417 u77 77) u116 116),Z403,Z403⟩,Z1818,Z2777,Z5011⟩,⟨⟨Z740,(R Z7620 u116 116),Z740,Z740⟩,Z2021,Z3078,Z5280⟩,⟨⟨(R u96 Z1238 96),(R (R Z7712 u89 89) u116 116),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2242,Z3339,(R Z6773 u116 116)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z7115 u21 21) u85 85),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u96 Z1600 96),(R u112 Z2477 112),Z3823⟩,⟨⟨Z519,(R (R Z7447 u77 77) u116 116),Z519,Z519⟩,(R (R Z1894 u33 33) u53 53),(R (R Z2891 u116 116) u119 119),Z5083⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R (R Z7646 u21 21) u85 85) u116 116),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u112 Z2074 112),Z3152,Z5601⟩,⟨⟨Z1360,(R Z7758 u116 116),Z1360,Z1360⟩,Z2295,Z3424,(R (R Z6826 u21 21) u85 85)⟩⟩,⟨⟨⟨Z294,(R (R (R Z7295 u21 21) u77 77) u85 85),Z294,Z294⟩,(R u96 Z1648 96),(R u113 (R u82 Z2557 82) 113),Z3869⟩,⟨⟨Z565,(R (R Z7479 u77 77) u119 119),Z565,Z565⟩,Z1943,Z2985,Z5146⟩,⟨⟨(R Z1015 u18 18),(R (R (R Z7663 u21 21) u85 85) u119 119),(R Z1015 u18 18),(R Z1015 u18 18)⟩,Z2136,Z3205,(R (R Z6054 u21 21) u85 85)⟩,⟨⟨(R u32 Z1419 32),(R (R Z7804 u116 116) u119 119),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R Z2343 u77 77),Z3553,(R Z6895 u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16837 ok16837)
