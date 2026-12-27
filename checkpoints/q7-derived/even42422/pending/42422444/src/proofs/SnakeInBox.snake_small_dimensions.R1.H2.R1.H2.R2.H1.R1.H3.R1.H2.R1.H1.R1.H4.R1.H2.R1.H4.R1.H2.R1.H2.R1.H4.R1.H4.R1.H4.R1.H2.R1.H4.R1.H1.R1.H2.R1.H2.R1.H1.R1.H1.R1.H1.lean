import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s39441 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3293467) (lf 9529868302) (lf 2113540)) (node (lf 8191210140627843104918) (lf 963864889196724268) (lf 13556596778) (lf 8191210140627843104918)) (node (lf 17114325179) (lf 9298059816646293913624) (lf 17114325179) (lf 17114325179)) (node (lf 6241869853) (lf 90170758348836) (lf 6241869853) (lf 6241869853))) (node (node (lf 9887797121271134789636) (lf 3195211) (lf 8187691028) (lf 9887797121271134789636)) (node (lf 101716168319113) (lf 981894680869027912) (lf 101716168319113) (lf 101716168319113)) (node (lf 181424653697099) (lf 7822194193255813709854) (lf 181424653697099) (lf 181424653697099)) (node (lf 1990891) (lf 14094180434) (lf 1990891) (lf 1990891))) (node (node (lf 7674638256168252850316) (lf 3187075) (lf 9003083047152732979222) (lf 7674638256168252850316)) (node (lf 11879702673) (lf 6862900443329807499280) (lf 11879702673) (lf 11879702673)) (node (lf 7583965261) (lf 7822257255745224917044) (lf 7583965261) (lf 7583965261)) (node (lf 16443662547) (lf 8781388844198808289288) (lf 16443662547) (lf 16443662547))) (node (node (lf 1270064576834273307) (lf 963859940656201752) (lf 90168141103140) (lf 1270064576834273307)) (node (lf 12416639157) (lf 6862945483724127797272) (lf 12416639157) (lf 12416639157)) (node (lf 14967038163) (lf 1157515273583230988) (lf 14967038163) (lf 14967038163)) (node (lf 2089087) (lf 76969169731596) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483134469) (lf 3309863) (lf 8781596013080202592270) (lf 2483134469)) (node (lf 24741763391493) (lf 1080959579020197934) (lf 13288128562) (lf 24741763391493)) (node (lf 96718788214909369626001440) (lf 9372080980121890029592) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353181) (lf 91270269976614) (lf 16980353181) (lf 16980353181))) (node (node (lf 6346382602072256233604) (lf 3277139) (lf 134148606820372) (lf 6346382602072256233604)) (node (lf 33538124898317) (lf 963886881576763476) (lf 33538124898317) (lf 33538124898317)) (node (lf 14027432139) (lf 8855274911780210950174) (lf 14027432139) (lf 14027432139)) (node (lf 136355549610152) (lf 1157555959406379078) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 10182836931263069331460) (lf 3473791) (lf 7453232287984164061210) (lf 10182836931263069331460)) (node (lf 31339638579237) (lf 7600842263873569800208) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728595) (lf 8043699252721969889338) (lf 1728595) (lf 1728595)) (node (lf 1135043461982863540) (lf 9127215112) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 6862900449933387776138) (lf 954852741669879836) (lf 8781541981979301953572) (lf 6862900449933387776138)) (node (lf 34638576050203) (lf 7822194189957278826520) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973385241) (lf 9529729038) (lf 5973385241) (lf 5973385241)) (node (lf 2105593) (lf 891789700221157388) (lf 2105593) (lf 2105593)))) (node (node (node (lf 9740061028098951421956) (lf 3522861) (lf 84670582833172) (lf 9740061028098951421956)) (node (lf 810742502000967812) (lf 1080962877555081268) (lf 1098993765584617522) (lf 810742502000967812)) (node (lf 9445588753034933305504) (lf 6862963500321660567580) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070879) (lf 10804936746) (lf 14967070879) (lf 14967070879))) (node (node (lf 96216999387275) (lf 3375457) (lf 747680004871340054) (lf 96216999387275)) (node (lf 25841409253391) (lf 1117024659922944112) (lf 25841409253391) (lf 25841409253391)) (node (lf 61029271330887) (lf 8043618178033072422952) (lf 61029271330887) (lf 61029271330887)) (node (lf 69826572574767) (lf 7305550239107557474312) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 100615985504407) (lf 900809545336029200) (lf 945840589646479386) (lf 100615985504407)) (node (lf 134153036562613) (lf 6420169582758764707864) (lf 134153036562613) (lf 134153036562613)) (node (lf 48933972369429) (lf 9372026966613175435342) (lf 48933972369429) (lf 48933972369429)) (node (lf 139654621479094) (lf 8781559980984648679432) (lf 139654621479094) (lf 139654621479094))) (node (node (lf 85837127663781805736230924) (lf 878304192522305566) (lf 945847186716180518) (lf 85837127663781805736230924)) (node (lf 4094124061) (lf 6715425574329711493144) (lf 4094124061) (lf 4094124061)) (node (lf 51133398278219) (lf 10804871188) (lf 51133398278219) (lf 51133398278219)) (node (lf 3514795) (lf 675618017618608142) (lf 3514795) (lf 3514795)))) (node (node (node (lf 900812294652502148) (lf 3440961) (lf 945847186716147732) (lf 900812294652502148)) (node (lf 26940786663433) (lf 1135007172595253302) (lf 14093860946) (lf 26940786663433)) (node (lf 48933166964745) (lf 9371864809538799108124) (lf 48933166964745) (lf 48933166964745)) (node (lf 106390194915959185433296928) (lf 1056818) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 26939175854093) (lf 3342703) (lf 945838390623223830) (lf 26939175854093)) (node (lf 1071953480082833550) (lf 9297843639466133225488) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 131406606491847) (lf 9371765740242601426990) (lf 131406606491847) (lf 131406606491847)) (node (lf 1144046262788374702) (lf 675614713715015688) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 101715094462601) (lf 774708756306296856) (lf 945840592331096090) (lf 101715094462601)) (node (lf 105015642742935) (lf 6641539518842936737816) (lf 105015642742935) (lf 105015642742935)) (node (lf 134155184308437) (lf 725162012505718792) (lf 134155184308437) (lf 134155184308437)) (node (lf 69827243499579) (lf 82472767504396) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 52228882882575) (lf 954855490918711336) (lf 891803993872318502) (lf 52228882882575)) (node (lf 16980091053) (lf 9297978751853001097240) (lf 16980091053) (lf 16980091053)) (node (lf 121510733439131) (lf 945838390623084566) (lf 121510733439131) (lf 121510733439131)) (node (lf 3522833) (lf 9002749776382260445198) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1597573) (lf 3473693) (lf 1071934784022134798) (lf 1597573)) (node (lf 270367) (lf 1144008874291871788) (lf 999466) (lf 270367)) (node (lf 12819226783) (lf 7822347312344609701912) (lf 12819226783) (lf 12819226783)) (node (lf 8389369933) (lf 11006910500) (lf 8389369933) (lf 8389369933))) (node (node (lf 95118293049483) (lf 3342667) (lf 15972810772) (lf 95118293049483)) (node (lf 12416524425) (lf 1144024267454660680) (lf 12416524425) (lf 12416524425)) (node (lf 120410416439435) (lf 6715398556030482104350) (lf 120410416439435) (lf 120410416439435)) (node (lf 1990819) (lf 17248927854) (lf 1990819) (lf 1990819))) (node (node (lf 14161207443) (lf 3309947) (lf 738675004102967322) (lf 14161207443)) (node (lf 16174686381) (lf 7895918111459421437968) (lf 16174686381) (lf 16174686381)) (node (lf 7583965201) (lf 9372026952319524274228) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867093) (lf 7305658325498614562824) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 102815008792731) (lf 1116982327987077144) (lf 945846087204618276) (lf 102815008792731)) (node (lf 12416622761) (lf 7822176175558769311768) (lf 12416622761) (lf 12416622761)) (node (lf 14967038151) (lf 891789696731193356) (lf 14967038151) (lf 14967038151)) (node (lf 14093889002892771967038) (lf 909804095509250060) (lf 14093889002892771967038) (lf 14093889002892771967038)))) (node (node (node (lf 11074117765) (lf 3457321) (lf 82466727706644) (lf 11074117765)) (node (lf 2751766533) (lf 819754099167117364) (lf 16375513138) (lf 2751766533)) (node (lf 1564833) (lf 6641539521041959993372) (lf 1564833) (lf 1564833)) (node (lf 6376087631) (lf 11140382753) (lf 6376087631) (lf 6376087631))) (node (node (lf 7527046286980775231620) (lf 3424597) (lf 7305604289999667413014) (lf 7527046286980775231620)) (node (lf 97318390243469) (lf 1117009266760155220) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980237) (lf 7600977379558972555294) (lf 13758980237) (lf 13758980237)) (node (lf 16175161517) (lf 1098989367538040865) (lf 16175161517) (lf 16175161517))) (node (node (lf 1237015) (lf 878285499884830736) (lf 747682208726433818) (lf 1237015)) (node (lf 64325524299827) (lf 7896044212248988041232) (lf 64325524299827) (lf 64325524299827)) (node (lf 185823505596499) (lf 9150566947541339553850) (lf 185823505596499) (lf 185823505596499)) (node (lf 17114800371) (lf 1071931485487251464) (lf 17114800371) (lf 17114800371))) (node (node (lf 8043618171440365453450) (lf 981891931620196380) (lf 8781559996377811468324) (lf 8043618171440365453450)) (node (lf 67623924949019) (lf 6641611576436974796824) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564384981) (lf 891801246435426318) (lf 14564384981) (lf 14564384981)) (node (lf 3219847) (lf 78068681179150) (lf 3219847) (lf 3219847)))) (node (node (node (lf 84122371432581) (lf 3195187) (lf 11006148628) (lf 84122371432581)) (node (lf 161631296618535) (lf 1135014320561684532) (lf 134148606820402) (lf 161631296618535)) (node (lf 1630279) (lf 7600842270470639566876) (lf 1630279) (lf 1630279)) (node (lf 17114587343) (lf 1056810) (lf 17114587343) (lf 17114587343))) (node (node (lf 113811198713999) (lf 3490145) (lf 747680009703178262) (lf 113811198713999)) (node (lf 61026049810447) (lf 1144052854756982908) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912858300615) (lf 9298059825442386935848) (lf 114912858300615) (lf 114912858300615)) (node (lf 1648379043718479918) (lf 639585922064695304) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 118208171532435) (lf 981874338628845584) (lf 108861986488346) (lf 118208171532435)) (node (lf 1499191) (lf 7379400274593406222360) (lf 1499191) (lf 1499191)) (node (lf 64327672045589) (lf 9372026971011221946454) (lf 64327672045589) (lf 64327672045589)) (node (lf 13872528070710125068344) (lf 1098953084057321480) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 121508719730829) (lf 963859941058854942) (lf 909818389160411174) (lf 121508719730829)) (node (lf 8389107765) (lf 7822230218754297856024) (lf 8389107765) (lf 8389107765)) (node (lf 67626206978075) (lf 2105364) (lf 67626206978075) (lf 67626206978075)) (node (lf 3211529) (lf 84671925010446) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13624254603) (lf 3547567) (lf 344084) (lf 13624254603)) (node (lf 10920724719606218145800) (lf 918836589504331834) (lf 7748542346939895201862) (lf 10920724719606218145800)) (node (lf 1477229061658451976) (lf 9298140883638609985564) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 2105567) (lf 141301337702450) (lf 2105567) (lf 2105567))) (node (node (lf 82209907356971112272592904) (lf 3457393) (lf 108861718052886) (lf 82209907356971112272592904)) (node (lf 3288719405) (lf 6862891436130552741904) (lf 3288719405) (lf 3288719405)) (node (lf 8781650092566125297862) (lf 9298086850338686091310) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974385) (lf 7453160220494521352200) (lf 1974385) (lf 1974385))) (node (node (lf 828750302635278472) (lf 810737553325326360) (lf 91270471270436) (lf 828750302635278472)) (node (lf 855785096552431766) (lf 7526983234382605828120) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 52232641470487) (lf 945830694041690120) (lf 52232641470487) (lf 52232641470487)) (node (lf 1702429936633724986) (lf 84671790792716) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 86441664369572614550798350) (lf 981877088682983464) (lf 8781596026274342125606) (lf 86441664369572614550798350)) (node (lf 4228341807) (lf 7896044216647034552344) (lf 4228341807) (lf 4228341807)) (node (lf 122610245001371) (lf 141297311498262) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211543) (lf 91268994875406) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1335443) (lf 3440927) (lf 115458251046926) (lf 1335443)) (node (lf 1319071) (lf 900815593925050414) (lf 1071967769371164714) (lf 1319071)) (node (lf 516145) (lf 9298086838244058185752) (lf 516145) (lf 516145)) (node (lf 14832853197) (lf 945846087204503585) (lf 14832853197) (lf 14832853197))) (node (node (lf 112709673787525) (lf 3490125) (lf 108859839004692) (lf 112709673787525)) (node (lf 163830319906859) (lf 1117004868713644108) (lf 163830319906859) (lf 163830319906859)) (node (lf 8634058124478159274122) (lf 7822203200455068467230) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712081609) (lf 999457) (lf 16712081609) (lf 16712081609))) (node (node (lf 29139004497941) (lf 3416479) (lf 7748371185964799000602) (lf 29139004497941)) (node (lf 8855234388183685070992) (lf 7822176171160722800656) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027448465) (lf 9371846809433940754486) (lf 14027448465) (lf 14027448465)) (node (lf 8389566517) (lf 747672313121783816) (lf 8389566517) (lf 8389566517))) (node (node (lf 102814874558603) (lf 756694358065217564) (lf 108862657576996) (lf 102814874558603)) (node (lf 16711622825) (lf 9150341748868272947224) (lf 16711622825) (lf 16711622825)) (node (lf 8191327264458147414166) (lf 88520215658510) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153061708313116862) (lf 76974001635340) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 22541129293829) (lf 3244331) (lf 1098960780235292692) (lf 22541129293829)) (node (lf 3557072901) (lf 918833290969448500) (lf 1071965570347876402) (lf 3557072901)) (node (lf 1548449) (lf 7600770212876601507868) (lf 1548449) (lf 1548449)) (node (lf 8523604055) (lf 891803996489564198) (lf 8523604055) (lf 8523604055))) (node (node (lf 43432789811215) (lf 3473751) (lf 693636814174634006) (lf 43432789811215)) (node (lf 12684992677) (lf 1117010366271782998) (lf 12684992677) (lf 12684992677)) (node (lf 1695823) (lf 9150566932148176764958) (lf 1695823) (lf 1695823)) (node (lf 16980222125) (lf 130850071887905) (lf 16980222125) (lf 16980222125))) (node (node (lf 47832447049751) (lf 756694357259911184) (lf 909811792090578970) (lf 47832447049751)) (node (lf 31339638464533) (lf 9371864802941729341456) (lf 31339638464533) (lf 31339638464533)) (node (lf 120410953375891) (lf 9372080998813587701818) (lf 120410953375891) (lf 120410953375891)) (node (lf 17114800311) (lf 111059801817096) (lf 17114800311) (lf 17114800311))) (node (node (lf 33537051025429) (lf 774708756708950046) (lf 9002956954059747770404) (lf 33537051025429)) (node (lf 12752224443) (lf 7527055291976643887128) (lf 12752224443) (lf 12752224443)) (node (lf 14564368585) (lf 1071945231530573838) (lf 14564368585) (lf 14564368585)) (node (lf 3285391) (lf 5682272792713718054926) (lf 3285391) (lf 3285391)))) (node (node (node (lf 110511187370117) (lf 3326259) (lf 1071946878649925652) (lf 110511187370117)) (node (lf 819750800968704162) (lf 900819991971561526) (lf 134153707094086) (lf 819750800968704162)) (node (lf 179226167328839) (lf 9371765730346996776988) (lf 179226167328839) (lf 179226167328839)) (node (lf 778329) (lf 141300800765994) (lf 778329) (lf 778329))) (node (node (lf 113811198828687) (lf 3391845) (lf 909809593067323414) (lf 113811198828687)) (node (lf 131403519221927) (lf 6198790635077291409424) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858267791) (lf 6862999537914772619308) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203907735759) (lf 9126969352) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 963870386017198226) (lf 1134996725959720976) (lf 10335764506) (lf 963870386017198226)) (node (lf 34638307680295) (lf 8043483061248158040088) (lf 34638307680295) (lf 34638307680295)) (node (lf 12544308438262711230484) (lf 9372063002007264231514) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 16712114393) (lf 747674506507747340) (lf 16712114393) (lf 16712114393))) (node (node (lf 8117414157133615939724) (lf 774711505823563816) (lf 108862791794726) (lf 8117414157133615939724)) (node (lf 12685107381) (lf 6863008534118911098904) (lf 12685107381) (lf 12685107381)) (node (lf 67626341195803) (lf 141303619682324) (lf 67626341195803) (lf 67626341195803)) (node (lf 3244303) (lf 8781343811501069385742) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1155085) (lf 3293511) (lf 134148203560980) (lf 1155085)) (node (lf 92919941079177) (lf 981886984287633466) (lf 1098987168917782598) (lf 92919941079177)) (node (lf 119310502125705) (lf 6420223629252828135454) (lf 119310502125705) (lf 119310502125705)) (node (lf 2105565) (lf 8187691041) (lf 2105565) (lf 2105565))) (node (node (lf 79724190736521) (lf 3252619) (lf 134150485868566) (lf 79724190736521)) (node (lf 3288703017) (lf 7895909104260166680592) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092566125265038) (lf 9298140893534214635566) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1657395039200477232) (lf 6125012661583527231496) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 972878685320454280) (lf 837759151089598488) (lf 747687706284572708) (lf 972878685320454280)) (node (lf 3825655833) (lf 8043492068447412797464) (lf 3825655833) (lf 3825655833)) (node (lf 12617996333166656798742) (lf 88519813840904) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 114852675792889672658288700) (lf 90169349013516) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 122606218076311) (lf 878297596391964716) (lf 409642) (lf 122606218076311)) (node (lf 4228309023) (lf 9371783742546483036184) (lf 4228309023) (lf 4228309023)) (node (lf 999920078253867162) (lf 10805788698) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3375385) (lf 9002758783581515202574) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 872488965) (lf 3309861) (lf 8781541969884674048014) (lf 872488965)) (node (lf 1351843) (lf 954858789453594670) (lf 1098993765584617514) (lf 1351843)) (node (lf 466993) (lf 9150548914451132366872) (lf 466993) (lf 466993)) (node (lf 16980353237) (lf 1157559255659610148) (lf 16980353237) (lf 16980353237))) (node (node (lf 95118293049477) (lf 3539279) (lf 1071972167417741332) (lf 95118293049477)) (node (lf 26941055131685) (lf 1080977171206242382) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495245659191222346) (lf 7527109338470707314718) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 16644964552) (lf 909835981346619425) (lf 16644964552) (lf 16644964552))) (node (node (lf 46732801155093) (lf 3539325) (lf 747682203357724698) (lf 46732801155093)) (node (lf 168228903354419) (lf 7822194185559232315408) (lf 168228903354419) (lf 168228903354419)) (node (lf 16174948553) (lf 9372026953419035902006) (lf 16174948553) (lf 16174948553)) (node (lf 139104933028021) (lf 945830694041763848) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 120407194820755) (lf 837759151358033948) (lf 134151425392676) (lf 120407194820755)) (node (lf 67624059232307) (lf 6641602569237720039448) (lf 67624059232307) (lf 67624059232307)) (node (lf 8120901719) (lf 747686058359308302) (lf 8120901719) (lf 8120901719)) (node (lf 1056889) (lf 130851279847436) (lf 1056889) (lf 1056889)))) (node (node (node (lf 22541666230281) (lf 3391789) (lf 84665214124052) (lf 22541666230281)) (node (lf 6641602578041397330052) (lf 963869287243235380) (lf 1071967769371164722) (lf 6641602578041397330052)) (node (lf 2105529) (lf 9150296715071022415900) (lf 2105529) (lf 2105529)) (node (lf 8523603999) (lf 1071947981584711718) (lf 8523603999) (lf 8523603999))) (node (node (lf 1216014782356914191) (lf 3391835) (lf 90170020102166) (lf 1216014782356914191)) (node (lf 1433647) (lf 1080983770423492698) (lf 1433647) (lf 1433647)) (node (lf 52232104534087) (lf 9372080983420424912926) (lf 52232104534087) (lf 52232104534087)) (node (lf 138554170245292) (lf 639585915219591176) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 1252047979033116695) (lf 810737552788455440) (lf 84670582964250) (lf 1252047979033116695)) (node (lf 134702591025317) (lf 9372080975723843518480) (lf 134702591025317) (lf 134702591025317)) (node (lf 8929188018558074372242) (lf 9371927886321861476428) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17114521783) (lf 9127804936) (lf 17114521783) (lf 17114521783))) (node (node (lf 85835946946058649289785356) (lf 810737553727979550) (lf 1098968477220110372) (lf 85835946946058649289785356)) (node (lf 12752216218) (lf 8043564126041450856472) (lf 12752216218) (lf 12752216218)) (node (lf 14564270233) (lf 141296774627342) (lf 14564270233) (lf 14564270233)) (node (lf 3350935) (lf 82472901722126) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110512261243017) (lf 3359035) (lf 91262820859924) (lf 110512261243017)) (node (lf 1384489) (lf 954870335600754742) (lf 134153975529546) (lf 1384489)) (node (lf 117661167575234) (lf 9150422815860589019164) (lf 117661167575234) (lf 117661167575234)) (node (lf 761889) (lf 141303216980010) (lf 761889) (lf 761889))) (node (node (lf 927837191354318991) (lf 3539301) (lf 82471559708694) (lf 927837191354318991)) (node (lf 131403384938639) (lf 6862873421732043227152) (lf 131403384938639) (lf 131403384938639)) (node (lf 113813078204559) (lf 9372026947921477763116) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773485231) (lf 1071931485487005704) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13745439023113) (lf 734173610880778264) (lf 891797396802551834) (lf 13745439023113)) (node (lf 11437260579666835849238) (lf 9371648634557661675544) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 120960776315090) (lf 9372081032898448162936) (lf 120960776315090) (lf 120960776315090)) (node (lf 16712114393) (lf 891789696731086860) (lf 16712114393) (lf 16712114393))) (node (node (lf 52228882915351) (lf 878301994170105896) (lf 134151559610406) (lf 52228882915351)) (node (lf 12685058221) (lf 7822239225953552613400) (lf 12685058221) (lf 12685058221)) (node (lf 67626072629275) (lf 10805755926) (lf 67626072629275) (lf 67626072629275)) (node (lf 3408145) (lf 90169483231246) (lf 3408145) (lf 3408145)))) (node (node (node (lf 24740957888517) (lf 3424585) (lf 111055640870932) (lf 24740957888517)) (node (lf 101716168335497) (lf 1135009371618508858) (lf 101716168335497) (lf 101716168335497)) (node (lf 972891882211819656) (lf 6862963501421172195358) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1777825) (lf 17248600134) (lf 1777825) (lf 1777825))) (node (node (lf 114910844559503) (lf 3449251) (lf 8781559988681230073878) (lf 114910844559503)) (node (lf 7583703081) (lf 6198817656675055681552) (lf 7583703081) (lf 7583703081)) (node (lf 5436465225) (lf 9372026949020989390894) (lf 5436465225) (lf 5436465225)) (node (lf 16175194289) (lf 738665109035188232) (lf 16175194289) (lf 16175194289))) (node (node (lf 50031738724379) (lf 927831143637172248) (lf 909817289648717860) (lf 50031738724379)) (node (lf 8120639541) (lf 9371657641756916432920) (lf 8120639541) (lf 8120639541)) (node (lf 14564384967) (lf 76974471151628) (lf 14564384967) (lf 14564384967)) (node (lf 16980549821) (lf 9002749775282748817420) (lf 16980549821) (lf 16980549821))) (node (node (lf 105014031999119) (lf 900814494413422636) (lf 130849266090026) (lf 105014031999119)) (node (lf 8523341855) (lf 7896107267041817853976) (lf 8523341855) (lf 8523341855)) (node (lf 1810525) (lf 84670582890522) (lf 1810525) (lf 1810525)) (node (lf 3490073) (lf 909805195020812302) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 1138821) (lf 3375389) (lf 891790796242960398) (lf 1138821)) (node (lf 8191210140627843104910) (lf 981879287706239020) (lf 14093533226) (lf 8191210140627843104910)) (node (lf 12819292335) (lf 9371846792941266337816) (lf 12819292335) (lf 12819292335)) (node (lf 6241820749) (lf 90163309215777) (lf 6241820749) (lf 6241820749))) (node (node (lf 86321394720907) (lf 3244363) (lf 13288128532) (lf 86321394720907)) (node (lf 12416524453) (lf 1080973872671359048) (lf 12416524453) (lf 12416524453)) (node (lf 181425459003467) (lf 7895981169550786134046) (lf 181425459003467) (lf 181425459003467)) (node (lf 1925315) (lf 14093918290) (lf 1925315) (lf 1925315))) (node (node (lf 7674638256168252850312) (lf 3219847) (lf 1071939182874443798) (lf 7674638256168252850312)) (node (lf 16174686383) (lf 7526983229984559317008) (lf 16174686383) (lf 16174686383)) (node (lf 5436448785) (lf 7896044232040197341236) (lf 5436448785) (lf 5436448785)) (node (lf 1990867) (lf 9002749773083725561864) (lf 1990867) (lf 1990867))) (node (node (lf 1270064576834289691) (lf 963877532842246168) (lf 11006263332) (lf 1270064576834289691)) (node (lf 12416639145) (lf 7379454317788934766616) (lf 12416639145) (lf 12416639145)) (node (lf 14430134471) (lf 9395511308) (lf 14430134471) (lf 14430134471)) (node (lf 14093889002893577404478) (lf 9395585036) (lf 14093889002893577404478) (lf 14093889002893577404478)))) (node (node (node (lf 2483200005) (lf 3326247) (lf 945833995261329422) (lf 2483200005)) (node (lf 3020234789) (lf 1116988376039227438) (lf 13556596786) (lf 3020234789)) (node (lf 1564861) (lf 6198817663272125448220) (lf 1564861) (lf 1564861)) (node (lf 9298154428528259072156) (lf 141298384584742) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 7526974222789667537028) (lf 3293523) (lf 693636808805924886) (lf 7526974222789667537028)) (node (lf 90671650296583557193433100) (lf 981901277938794580) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912724082829) (lf 9150422816960100646942) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958123) (lf 945866977925742625) (lf 1958123) (lf 1958123))) (node (node (lf 10182981046451145187332) (lf 3506559) (lf 7748380193164053757978) (lf 10182981046451145187332)) (node (lf 31339638579221) (lf 7822203192758487072784) (lf 31339638579221) (lf 31339638579221)) (node (lf 50033618231379) (lf 9371864826031473524794) (lf 50033618231379) (lf 50033618231379)) (node (lf 1117027414004367540) (lf 891787497708077064) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 8043492070650799079562) (lf 954870333855924252) (lf 9002902910864219226148) (lf 8043492070650799079562)) (node (lf 67624193450027) (lf 7895981166252251250712) (lf 67624193450027) (lf 67624193450027)) (node (lf 8120901705) (lf 10805690382) (lf 8120901705) (lf 8120901705)) (node (lf 2105585) (lf 909804098730672140) (lf 2105585) (lf 2105585)))) (node (node (node (lf 9740205143287027277828) (lf 3457327) (lf 747687700647411732) (lf 9740205143287027277828)) (node (lf 1368103) (lf 1116991674574110772) (lf 115456908869682) (lf 1368103)) (node (lf 1630403) (lf 8043555121041219354652) (lf 1630403) (lf 1630403)) (node (lf 14967038159) (lf 17247387690) (lf 14967038159) (lf 14967038159))) (node (node (lf 113809185431691) (lf 3408225) (lf 91269531746326) (lf 113809185431691)) (node (lf 61026049810471) (lf 1144046257687216240) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028197523471) (lf 7822320299542938452008) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856700463) (lf 7453124191697502322696) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 118208171548823) (lf 918823943845543952) (lf 1071941381091901466) (lf 118208171548823)) (node (lf 134152768102564) (lf 6641530511643681980440) (lf 134152768102564) (lf 134152768102564)) (node (lf 51132995624981) (lf 9372081009808703979598) (lf 51132995624981) (lf 51132995624981)) (node (lf 139654218825910) (lf 9002920909869565952008) (lf 139654218825910) (lf 139654218825910))) (node (node (lf 103914386186381) (lf 900809546275553310) (lf 91267652730918) (lf 103914386186381)) (node (lf 8389107771) (lf 6862999526919656341528) (lf 8389107771) (lf 8389107771)) (node (lf 67626206978131) (lf 270356) (lf 67626206978131) (lf 67626206978131)) (node (lf 3547567) (lf 6125012664882062114830) (lf 3547567) (lf 3547567)))) (node (node (node (lf 900812294652559497) (lf 3473729) (lf 1071947978161569812) (lf 900812294652559497)) (node (lf 31338833174537) (lf 1144014371850010678) (lf 134156391448686) (lf 31338833174537)) (node (lf 12101460473106039095304) (lf 8043735265026314502172) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1827037) (lf 2105394) (lf 1827037) (lf 1827037))) (node (node (lf 26939175854089) (lf 3375473) (lf 1071939182068645910) (lf 26939175854089)) (node (lf 1071961176731410574) (lf 5829873768000938803216) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 122609439662223) (lf 7896044228741662457902) (lf 122609439662223) (lf 122609439662223)) (node (lf 1080995317913600174) (lf 675614714251886600) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 119307280507017) (lf 878296495538143256) (lf 1071941381897699354) (lf 119307280507017)) (node (lf 12819292327) (lf 6715326495137909162008) (lf 12819292327) (lf 12819292327)) (node (lf 1761367) (lf 74775448141832) (lf 1761367) (lf 1761367)) (node (lf 1702429936701104218) (lf 7453160222693544607756) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 86440483642843358226989070) (lf 954870334661230632) (lf 7748542329347709157414) (lf 86440483642843358226989070)) (node (lf 16980091037) (lf 9371765728147973521432) (lf 16980091037) (lf 16980091037)) (node (lf 121510733373595) (lf 1157540563022135318) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178773) (lf 738668412401909774) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204363) (lf 3490077) (lf 1098956382189010958) (lf 1204363)) (node (lf 270365) (lf 810743601377476654) (lf 1098987168514752554) (lf 270365)) (node (lf 17114325167) (lf 7896134288639582126104) (lf 17114325167) (lf 17114325167)) (node (lf 6241755165) (lf 17248321572) (lf 6241755165) (lf 6241755165))) (node (node (lf 112710479093899) (lf 3391821) (lf 16375513108) (lf 112710479093899)) (node (lf 6789194545579406164104) (lf 954875282128011340) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8043708269824413548682) (lf 7379481342685233922078) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 133056612024482) (lf 16375513121) (lf 133056612024482) (lf 133056612024482))) (node (node (lf 14161240211) (lf 3342715) (lf 738675004639838234) (lf 14161240211)) (node (lf 11879653521) (lf 8043492064049366286352) (lf 11879653521) (lf 11879653521)) (node (lf 14027448525) (lf 9372080995515052818484) (lf 14027448525) (lf 14027448525)) (node (lf 68727597867061) (lf 7453232278088559411208) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 120407194837147) (lf 1134996726496591896) (lf 1071946878650040356) (lf 120407194837147)) (node (lf 12416622745) (lf 7895963151853741735960) (lf 12416622745) (lf 12416622745)) (node (lf 122609976533143) (lf 1071933684510367756) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114718431) (lf 945832893065084940) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 90169349832837) (lf 3506473) (lf 10066509844) (lf 90169349832837)) (node (lf 29140078338053) (lf 878301994975412276) (lf 999474) (lf 29140078338053)) (node (lf 2105535) (lf 6862900449926877265948) (lf 2105535) (lf 2105535)) (node (lf 8523604059) (lf 11141128230) (lf 8523604059) (lf 8523604059))) (node (node (lf 7527046286980976582788) (lf 3539285) (lf 7453178242589612261398) (lf 7527046286980976582788)) (node (lf 11879686309) (lf 1117009268907638868) (lf 11879686309) (lf 11879686309)) (node (lf 14027432077) (lf 8043699237328807100446) (lf 14027432077) (lf 14027432077)) (node (lf 16980517069) (lf 1157555960211685458) (lf 16980517069) (lf 16980517069))) (node (node (lf 30238650343447) (lf 878287698908119056) (lf 84665751126042) (lf 30238650343447)) (node (lf 29140480991253) (lf 8043618164838932889616) (lf 29140480991253) (lf 29140480991253)) (node (lf 120410953392339) (lf 9298140900131284402234) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712098007) (lf 1098953083654127624) (lf 16712098007) (lf 16712098007))) (node (node (lf 8043618172539877081226) (lf 1080953531236483100) (lf 9002920925262728740900) (lf 8043618172539877081226)) (node (lf 67623924883483) (lf 6715398552731947221016) (lf 67623924883483) (lf 67623924883483)) (node (lf 14564384969) (lf 909805195020738574) (lf 14564384969) (lf 14564384969)) (node (lf 3227907) (lf 9529622542) (lf 3227907) (lf 3227907)))) (node (node (node (lf 92918464454789) (lf 3227955) (lf 891802890870751252) (lf 92918464454789)) (node (lf 161631833489447) (lf 1144013272338382900) (lf 111063962566726) (lf 161631833489447)) (node (lf 47834058006599) (lf 6862999529118679597084) (lf 47834058006599) (lf 47834058006599)) (node (lf 14966972575) (lf 2105386) (lf 14966972575) (lf 14966972575))) (node (node (lf 96217938911371) (lf 3514795) (lf 82466727870486) (lf 96217938911371)) (node (lf 61026049777679) (lf 1144052856904466556) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405666967755) (lf 9372026945722454507560) (lf 131405666967755) (lf 131405666967755)) (node (lf 1648386740299874350) (lf 738665108095533064) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 118209782210711) (lf 981891930814890000) (lf 111061009776666) (lf 118209782210711)) (node (lf 31339772796967) (lf 7526974227183351070744) (lf 31339772796967) (lf 31339772796967)) (node (lf 12544308438262711230546) (lf 9372081014206750490710) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1693423836756377656) (lf 78074720927756) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 846764701413228684) (lf 981874339568369694) (lf 945847186716246054) (lf 846764701413228684)) (node (lf 4094009373) (lf 7896017195049270280216) (lf 4094009373) (lf 4094009373)) (node (lf 52232909905995) (lf 108862456250388) (lf 52232909905995) (lf 52232909905995)) (node (lf 3178765) (lf 7305604285601620901902) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10403045515) (lf 3211591) (lf 111055640805396) (lf 10403045515)) (node (lf 10920724719606218129416) (lf 927843788759089210) (lf 909835984567877702) (lf 10920724719606218129416)) (node (lf 14027399367) (lf 9371927859933582409756) (lf 14027399367) (lf 14027399367)) (node (lf 1826977) (lf 130852689133618) (lf 1826977) (lf 1826977))) (node (node (lf 82209907429036952849072140) (lf 3482023) (lf 111060741341206) (lf 82209907429036952849072140)) (node (lf 3288719401) (lf 7379400270195359711248) (lf 3288719401) (lf 3288719401)) (node (lf 8191291231262545068174) (lf 9371900848231422787630) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1657395039200723024) (lf 8781325793804024987656) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 972865490711134344) (lf 878300893584719896) (lf 7305658340891777351716) (lf 972865490711134344)) (node (lf 1515577) (lf 7600770210677578252312) (lf 1515577) (lf 1515577)) (node (lf 47834326425623) (lf 945830697196208136) (lf 47834326425623) (lf 47834326425623)) (node (lf 2072701) (lf 693631316616495116) (lf 2072701) (lf 2072701))) (node (node (lf 86441664369572614550765582) (lf 1116999921246863400) (lf 945847189400862758) (lf 86441664369572614550765582)) (node (lf 4228341791) (lf 8043618169236979400728) (lf 4228341791) (lf 4228341791)) (node (lf 120410684874907) (lf 738675003700289562) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227927) (lf 7453232281387094294542) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1597587) (lf 3473695) (lf 130851414065166) (lf 1597587)) (node (lf 1319069) (lf 918829992434565166) (lf 1098989367538040874) (lf 1319069)) (node (lf 516129) (lf 9371873814539030609944) (lf 516129) (lf 516129)) (node (lf 16980353243) (lf 1071946878649925665) (lf 16980353243) (lf 16980353243))) (node (node (lf 95118293082253) (lf 3359055) (lf 945866977925742612) (lf 95118293082253)) (node (lf 163831125213227) (lf 1135019267223158860) (lf 163831125213227) (lf 163831125213227)) (node (lf 1679437) (lf 9297942726354516951070) (lf 1679437) (lf 1679437)) (node (lf 16712081577) (lf 1319034) (lf 16712081577) (lf 16712081577))) (node (node (lf 46731190542357) (lf 3441021) (lf 8781388854094412939290) (lf 46731190542357)) (node (lf 32439284441139) (lf 6420241635954756255760) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027432137) (lf 9371864823832450269238) (lf 14027432137) (lf 14027432137)) (node (lf 68727329169461) (lf 74770146476040) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 120407060603019) (lf 774708756574732316) (lf 111061680865316) (lf 120407060603019)) (node (lf 16711622809) (lf 9297915701458217795608) (lf 16711622809) (lf 16711622809)) (node (lf 1777753) (lf 141296773791758) (lf 1777753) (lf 1777753)) (node (lf 2105473) (lf 108861046964236) (lf 2105473) (lf 2105473)))) (node (node (node (lf 40133315338245) (lf 3260715) (lf 82471559544852) (lf 40133315338245)) (node (lf 10773132750418941878276) (lf 927840490224205876) (lf 1098987168514752562) (lf 10773132750418941878276)) (node (lf 2105533) (lf 7895918118056491204636) (lf 2105533) (lf 2105533)) (node (lf 6376054815) (lf 909818389160312865) (lf 6376054815) (lf 6376054815))) (node (node (lf 43433863553039) (lf 3490135) (lf 6125057705276382412822) (lf 43433863553039)) (node (lf 11611185293) (lf 1135024764781297750) (lf 11611185293) (lf 11611185293)) (node (lf 44535523139655) (lf 9298140884738121613342) (lf 44535523139655) (lf 44535523139655)) (node (lf 138554573144268) (lf 141303619731572) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 1252030385236410391) (lf 878296495001272336) (lf 945840589646413850) (lf 1252030385236410391)) (node (lf 64324987297813) (lf 7822347307946563190800) (lf 64324987297813) (lf 64324987297813)) (node (lf 133605361344659) (lf 9372026963314640552008) (lf 133605361344659) (lf 133605361344659)) (node (lf 16711868599) (lf 115457848393736) (lf 16711868599) (lf 16711868599))) (node (node (lf 51129237069845) (lf 878296495940796446) (lf 945846089889234980) (lf 51129237069845)) (node (lf 104466222637210) (lf 7600842268271616311320) (lf 104466222637210) (lf 104466222637210)) (node (lf 16711885013) (lf 1157555955648282638) (lf 16711885013) (lf 16711885013)) (node (lf 3293443) (lf 6124994650483552600078) (lf 3293443) (lf 3293443)))) (node (node (node (lf 92919001391241) (lf 3391797) (lf 1098968476816801812) (lf 92919001391241)) (node (lf 95668787273890) (lf 918834390481076278) (lf 13288554566) (lf 95668787273890)) (node (lf 118211393167559) (lf 7527109337371195686940) (lf 118211393167559) (lf 118211393167559)) (node (lf 778273) (lf 115457378631722) (lf 778273) (lf 778273))) (node (node (lf 783713206245908618) (lf 3424613) (lf 945838390623158294) (lf 783713206245908618)) (node (lf 131403519221903) (lf 6346364587667236257808) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405666967695) (lf 9371765739143089799212) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735727) (lf 891787497707831304) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 963870386419859607) (lf 1144003925214478352) (lf 7453376403172240179226) (lf 963870386419859607)) (node (lf 30239992635415) (lf 8855139800492854706200) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704738771155) (lf 9372081016405773746266) (lf 134704738771155) (lf 134704738771155)) (node (lf 16712114361) (lf 76968632680460) (lf 16712114361) (lf 16712114361))) (node (node (lf 990895282853224588) (lf 783718705078321192) (lf 111061815083046) (lf 990895282853224588)) (node (lf 12685107373) (lf 7379517368183718068248) (lf 12685107373) (lf 12685107373)) (node (lf 67626072694859) (lf 738672804677034006) (lf 67626072694859) (lf 67626072694859)) (node (lf 3260687) (lf 693632416128122894) (lf 3260687) (lf 3260687)))) (node (node (node (lf 24740957921293) (lf 3342663) (lf 8187625492) (lf 24740957921293)) (node (lf 11342766245) (lf 981891933633462330) (lf 8781596046065551425610) (lf 11342766245)) (node (lf 13490512009) (lf 6862945487022662680606) (lf 13490512009) (lf 13490512009)) (node (lf 1810593) (lf 17247977522) (lf 1810593) (lf 1810593))) (node (node (lf 97316511015053) (lf 3375481) (lf 10067329046) (lf 97316511015053)) (node (lf 3288702993) (lf 8043483056850111528976) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092016033906830) (lf 9371927869829187059758) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974511) (lf 84671522357256) (lf 1974511) (lf 1974511))) (node (node (lf 1269787) (lf 878304192119652376) (lf 90163309264932) (lf 1269787)) (node (lf 8120639543) (lf 8855148807692109463576) (lf 8120639543) (lf 8120639543)) (node (lf 119311441748167) (lf 639588115115261964) (lf 119311441748167) (lf 119311441748167)) (node (lf 14020102025499227422780) (lf 7305649320498383061004) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 105014032031887) (lf 810742501865848876) (lf 108856349179946) (lf 105014032031887)) (node (lf 8523341879) (lf 7527172385566955733016) (lf 8523341879) (lf 8523341879)) (node (lf 999920078253801626) (lf 891797393312587802) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3408153) (lf 747675611656667150) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1409359877) (lf 3211559) (lf 7748542316153569624078) (lf 1409359877)) (node (lf 1368227) (lf 954870335063883822) (lf 115456908869674) (lf 1368227)) (node (lf 466977) (lf 9371909843336049639448) (lf 466977) (lf 466977)) (node (lf 14832803997) (lf 90168141053985) (lf 14832803997) (lf 14832803997))) (node (node (lf 112710479093893) (lf 3162451) (lf 1098993765584617492) (lf 112710479093893)) (node (lf 26941055131661) (lf 1117005968225271886) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249052440094493458444) (lf 7822257243650597011486) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16644964520) (lf 909835987185123398) (lf 16644964520) (lf 16644964520))) (node (node (lf 46731190509573) (lf 3359103) (lf 747682203894595610) (lf 46731190509573)) (node (lf 168229171789875) (lf 9150359758868735950864) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027399313) (lf 9372062982216054931510) (lf 14027399313) (lf 14027399313)) (node (lf 136905641074869) (lf 1071931485487185928) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 102815008776331) (lf 900809546141335580) (lf 11006853156) (lf 102815008776331)) (node (lf 67624059232299) (lf 7379472332187444281368) (lf 67624059232299) (lf 67624059232299)) (node (lf 5973401625) (lf 88520215838734) (lf 5973401625) (lf 5973401625)) (node (lf 1056881) (lf 134149814779916) (lf 1056881) (lf 1056881)))) (node (node (node (lf 40133852274697) (lf 3440941) (lf 84665750994964) (lf 40133852274697)) (node (lf 810742502202319010) (lf 963877534721294388) (lf 1098989367538040882) (lf 810742502202319010)) (node (lf 1450145) (lf 9297870667660967264284) (lf 1450145) (lf 1450145)) (node (lf 14967070935) (lf 1157555957258895398) (lf 14967070935) (lf 14967070935))) (node (node (lf 1216014783430656015) (lf 3473755) (lf 7453223278585886048278) (lf 1216014783430656015)) (node (lf 26941189349415) (lf 1117012565295038554) (lf 26941189349415) (lf 26941189349415)) (node (lf 61028197556295) (lf 7379508369780556333096) (lf 61028197556295) (lf 61028197556295)) (node (lf 138554572898476) (lf 5534662808028219293704) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 87421443301523) (lf 819744752043212816) (lf 10335174682) (lf 87421443301523)) (node (lf 134702859460773) (lf 5829873772398985314328) (lf 134702859460773) (lf 134702859460773)) (node (lf 8929206032956583854226) (lf 9372026965513663807564) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139654621708502) (lf 8781541966586139164680) (lf 139654621708502) (lf 139654621708502))) (node (node (lf 85837127537679366701088780) (lf 878300893987373086) (lf 11140415526) (lf 85837127537679366701088780)) (node (lf 1548349) (lf 9150368770466037219352) (lf 1548349) (lf 1548349)) (node (lf 16711884953) (lf 141297579147284) (lf 16711884953) (lf 16711884953)) (node (lf 3416479) (lf 7305586271203111387150) (lf 3416479) (lf 3416479)))) (node (node (node (lf 756688309946753156) (lf 3350935) (lf 11140382740) (lf 756688309946753156)) (node (lf 26940786663461) (lf 963870386754863158) (lf 13556990026) (lf 26940786663461)) (node (lf 117661570228418) (lf 9297996768450533867548) (lf 117661570228418) (lf 117661570228418)) (node (lf 729169) (lf 141303619682346) (lf 729169) (lf 729169))) (node (node (lf 927837191354310794) (lf 3211631) (lf 10066739222) (lf 927837191354310794)) (node (lf 131404458745999) (lf 7822104113566684741648) (lf 131404458745999) (lf 131404458745999)) (node (lf 131406606491851) (lf 9372080991117006307372) (lf 131406606491851) (lf 131406606491851)) (node (lf 131407411798191) (lf 1098953083653881864) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 84628054252200188107210772) (lf 878288798956634136) (lf 9002920919765170602010) (lf 84628054252200188107210772)) (node (lf 101717107859607) (lf 6198817661073102192664) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269854716114) (lf 1157502079175065608) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 69827377979483) (lf 909804095509004300) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 52228882915343) (lf 837761900606865448) (lf 11141070886) (lf 52228882915343)) (node (lf 12685058205) (lf 7896026202248525037592) (lf 12685058205) (lf 12685058205)) (node (lf 104576584825608357357961242) (lf 10067386390) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3440913) (lf 7305649321597894688782) (lf 3440913) (lf 3440913)))) (node (node (node (lf 42334217805837) (lf 3457353) (lf 115454224252948) (lf 42334217805837)) (node (lf 12416524455) (lf 1144016570873266234) (lf 12416524455) (lf 12416524455)) (node (lf 1663051) (lf 7379472335485979164702) (lf 1663051) (lf 1663051)) (node (lf 2105553) (lf 13557309514) (lf 2105553) (lf 2105553))) (node (node (lf 97316510998665) (lf 3473785) (lf 909809596288811030) (lf 97316510998665)) (node (lf 7583703057) (lf 6346391609265000529936) (lf 7583703057) (lf 7583703057)) (node (lf 7583965263) (lf 9372062977818008420398) (lf 7583965263) (lf 7583965263)) (node (lf 1974481) (lf 90169080578056) (lf 1974481) (lf 1974481))) (node (node (lf 50031738740763) (lf 927848735823216664) (lf 945846087204552740) (lf 50031738740763)) (node (lf 3825541145) (lf 6420223625954293252120) (lf 3825541145) (lf 3825541145)) (node (lf 119311441649815) (lf 141296639574028) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664395965) (lf 747674507313201164) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 122606218043535) (lf 918828892922937388) (lf 134148203626538) (lf 122606218043535)) (node (lf 12819325111) (lf 8043681219631762702360) (lf 12819325111) (lf 12819325111)) (node (lf 6241869909) (lf 88521021800474) (lf 6241869909) (lf 6241869909)) (node (lf 3195163) (lf 945833992576647182) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 1204357) (lf 3391773) (lf 909805195020877838) (lf 1204357)) (node (lf 8191210140627843072142) (lf 1116987276527599660) (lf 15972810794) (lf 8191210140627843072142)) (node (lf 12819292319) (lf 7600977376260437671960) (lf 12819292319) (lf 12819292319)) (node (lf 8389369941) (lf 11006148641) (lf 8389369941) (lf 8389369941))) (node (node (lf 95117487743115) (lf 3260747) (lf 13556596756) (lf 95117487743115)) (node (lf 11342749833) (lf 1117002669690388552) (lf 11342749833) (lf 11342749833)) (node (lf 181425459019851) (lf 8043555122140730982430) (lf 181425459019851) (lf 181425459019851)) (node (lf 1925283) (lf 17248698450) (lf 1925283) (lf 1925283))) (node (node (lf 7674638256168252833928) (lf 3244411) (lf 1098960780638715926) (lf 7674638256168252833928)) (node (lf 11879686313) (lf 7600770206279531741200) (lf 11879686313) (lf 11879686313)) (node (lf 7583965257) (lf 8043618184630142189620) (lf 7583965257) (lf 7583965257)) (node (lf 2007157) (lf 747672308289945608) (lf 2007157) (lf 2007157))) (node (node (lf 87421711769747) (lf 981874339165716504) (lf 891802890870865956) (lf 87421711769747)) (node (lf 12416639129) (lf 7527028270378879615000) (lf 12416639129) (lf 12416639129)) (node (lf 118211661586583) (lf 10805673996) (lf 118211661586583) (lf 118211661586583)) (node (lf 14093889002893577273406) (lf 76974001569804) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 9463472261) (lf 3408169) (lf 1071934784827932686) (lf 9463472261)) (node (lf 29139809902597) (lf 1135002774548742190) (lf 14093533234) (lf 29139809902597)) (node (lf 1564857) (lf 6346391615862070296604) (lf 1564857) (lf 1564857)) (node (lf 1826911) (lf 91262820859937) (lf 1826911) (lf 1826911))) (node (node (lf 7527046280383705464964) (lf 3342675) (lf 693636809342795798) (lf 7527046280383705464964)) (node (lf 11068316686594672508940) (lf 981901280086278228) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14832738507) (lf 9297996769550045495326) (lf 14832738507) (lf 14832738507)) (node (lf 1925323) (lf 1071967772794011722) (lf 1925323) (lf 1925323))) (node (node (lf 10182981059645284720644) (lf 3539327) (lf 8781397861293667696666) (lf 10182981059645284720644)) (node (lf 33538661834789) (lf 7822230214356251344912) (lf 33538661834789) (lf 33538661834789)) (node (lf 185823237144659) (lf 8043735281518988918842) (lf 185823237144659) (lf 185823237144659)) (node (lf 1135041812513849524) (lf 909801896485994504) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 8043618172539944263826) (lf 963859940924637212) (lf 891802894360690724) (lf 8043618172539944263826)) (node (lf 32439015923739) (lf 8043555118842196099096) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973286937) (lf 17248141326) (lf 5973286937) (lf 5973286937)) (node (lf 3162371) (lf 8781596011980690964492) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9740205152083120300036) (lf 3522863) (lf 90162772344852) (lf 9740205152083120300036)) (node (lf 30239724216359) (lf 1116999922052169780) (lf 1099009158747635762) (lf 30239724216359)) (node (lf 1663171) (lf 9297933718055750565916) (lf 1663171) (lf 1663171)) (node (lf 17114587351) (lf 344097) (lf 17114587351) (lf 17114587351))) (node (node (lf 96217938927759) (lf 3440993) (lf 7305658333195195957270) (lf 96217938927759)) (node (lf 34637770743823) (lf 1144046259834699888) (lf 34637770743823) (lf 34637770743823)) (node (lf 100949364644900102929465358) (lf 7896107275837910876200) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826438094895) (lf 8781289765007005958152) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 118209782161559) (lf 927831143100301328) (lf 1098962979258777626) (lf 118209782161559)) (node (lf 134153036538020) (lf 6715317487938654404632) (lf 134153036538020) (lf 134153036538020)) (node (lf 64327135158293) (lf 9372026969911710318676) (lf 64327135158293) (lf 64327135158293)) (node (lf 2039929) (lf 909801899707416584) (lf 2039929) (lf 2039929))) (node (node (lf 121506572230797) (lf 927831144039825438) (lf 11140481062) (lf 121506572230797)) (node (lf 4094074925) (lf 7379508360984463310872) (lf 4094074925) (lf 4094074925)) (node (lf 67626206978123) (lf 1318932) (lf 67626206978123) (lf 67626206978123)) (node (lf 3383707) (lf 693632410759413774) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9597722763) (lf 3506497) (lf 1098969576328445972) (lf 9597722763)) (node (lf 89462576903014139050622984) (lf 1144021519950659638) (lf 15972909166) (lf 89462576903014139050622984)) (node (lf 1477229061188665352) (lf 8855419025868775440412) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 1827033) (lf 108856349179937) (lf 1827033) (lf 1827033))) (node (node (lf 44531361898505) (lf 3408241) (lf 1098960780235522070) (lf 44531361898505)) (node (lf 8781505959783715618958) (lf 6198808649475800924176) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405532684431) (lf 9371864819434403758126) (lf 131405532684431) (lf 131405532684431)) (node (lf 1144046262788145326) (lf 82472499068936) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 119309428007063) (lf 783715955561054232) (lf 1098962979661971482) (lf 119309428007063)) (node (lf 12819292311) (lf 6862900447727854010392) (lf 12819292311) (lf 12819292311)) (node (lf 48934106587207) (lf 10805641224) (lf 48934106587207) (lf 48934106587207)) (node (lf 1702429936701104186) (lf 693631311247785996) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 86441664234464075638292494) (lf 963862690173468712) (lf 8781559997477323096102) (lf 86441664234464075638292494)) (node (lf 1564735) (lf 7379535382582227583000) (lf 1564735) (lf 1564735)) (node (lf 122610245066955) (lf 1071945232067444758) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277077) (lf 747675606287958030) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335435) (lf 3359007) (lf 108861181181966) (lf 1335435)) (node (lf 270361) (lf 819750800632234030) (lf 108859839004714) (lf 270361)) (node (lf 17114325151) (lf 8043708241229526974488) (lf 17114325151) (lf 17114325151)) (node (lf 8389369885) (lf 891802890870751265) (lf 8389369885) (lf 8389369885))) (node (node (lf 112711552835723) (lf 3440973) (lf 999444) (lf 112711552835723)) (node (lf 32438747504683) (lf 981896879892283468) (lf 32438747504683) (lf 32438747504683)) (node (lf 8634004080183119200394) (lf 7527055295275178770462) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 958501) (lf 16375881844) (lf 958501) (lf 958501))) (node (node (lf 115459056910483) (lf 3375485) (lf 90170288537626) (lf 115459056910483)) (node (lf 16174686377) (lf 9297870661063897497616) (lf 16174686377) (lf 16174686377)) (node (lf 14027448521) (lf 8043618185729653817398) (lf 14027448521) (lf 14027448521)) (node (lf 66528305913909) (lf 7748380183268449107976) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 102814874558611) (lf 734173611149213724) (lf 1098968476816916516) (lf 102814874558611)) (node (lf 16711622837) (lf 8043537104443686584344) (lf 16711622837) (lf 16711622837)) (node (lf 14967038103) (lf 1157559254048997388) (lf 14967038103) (lf 14967038103)) (node (lf 17114718399) (lf 1071933684510507020) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1122313) (lf 3522857) (lf 909809593067159572) (lf 1122313)) (node (lf 3557138469) (lf 837768497676632116) (lf 909835981346619442) (lf 3557138469)) (node (lf 1548473) (lf 7379409283991684235292) (lf 1548473) (lf 1548473)) (node (lf 6376087583) (lf 17248337958) (lf 6376087583) (lf 6376087583))) (node (node (lf 1171471) (lf 3359063) (lf 7748326147769501958166) (lf 1171471)) (node (lf 11879686285) (lf 1135023665269669972) (lf 11879686285) (lf 11879686285)) (node (lf 14832738445) (lf 8043735266125826129950) (lf 14832738445) (lf 14832738445)) (node (lf 16980517037) (lf 115456908869665) (lf 16980517037) (lf 16980517037))) (node (node (lf 47830836387863) (lf 734173610343907344) (lf 10335109146) (lf 47830836387863)) (node (lf 64324987412517) (lf 7822320286348798918672) (lf 64324987412517) (lf 64324987412517)) (node (lf 118211795902611) (lf 9371927876426256826426) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712097975) (lf 74774978379784) (lf 16712097975) (lf 16712097975))) (node (node (lf 1286173) (lf 1116982328255512604) (lf 909817292870205476) (lf 1286173)) (node (lf 94905178124558541550665754) (lf 6862972505321892069400) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885015) (lf 1157536164438687758) (lf 16711885015) (lf 16711885015)) (node (lf 3252619) (lf 891790796242714638) (lf 3252619) (lf 3252619)))) (node (node (node (lf 110510650499205) (lf 3277107) (lf 909817289648668692) (lf 110510650499205)) (node (lf 161631833538599) (lf 1144021519816441908) (lf 115462009143366) (lf 161631833538599)) (node (lf 179225630408775) (lf 8043591149838238384156) (lf 179225630408775) (lf 179225630408775)) (node (lf 17114587295) (lf 108862456250410) (lf 17114587295) (lf 17114587295))) (node (node (lf 113810124955787) (lf 3539297) (lf 10066673686) (lf 113810124955787)) (node (lf 91277957943850287122137102) (lf 5756068777307456864272) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858300559) (lf 9372080988917983051816) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203907735787) (lf 74769609424904) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 819742003801809042) (lf 1080953530431176720) (lf 115459056353306) (lf 819742003801809042)) (node (lf 31339772796951) (lf 7600761203478323494936) (lf 31339772796951) (lf 31339772796951)) (node (lf 12544200349672429731860) (lf 9298239996915272777818) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 13872528070710125068344) (lf 8781289767206029213708) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 990879889489084556) (lf 981891931754414110) (lf 1071947978161668134) (lf 990879889489084556)) (node (lf 8389107757) (lf 8043591147639215128600) (lf 8389107757) (lf 8389107757)) (node (lf 67626341195851) (lf 111055640731668) (lf 67626341195851) (lf 67626341195851)) (node (lf 3244301) (lf 7453178238191565750286) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13624270987) (lf 3227975) (lf 115454224187412) (lf 13624270987)) (node (lf 97318121824421) (lf 954865386523361338) (lf 945864781586907206) (lf 97318121824421)) (node (lf 114912455614601) (lf 9372026939125384740892) (lf 114912455614601) (lf 114912455614601)) (node (lf 1810649) (lf 141303216980018) (lf 1810649) (lf 1810649))) (node (node (lf 82209907429036952849072136) (lf 3506545) (lf 115458787917846) (lf 82209907429036952849072136)) (node (lf 3288719377) (lf 7600761199080276983824) (lf 3288719377) (lf 3288719377)) (node (lf 8781587041621250719886) (lf 8855419035764380090414) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1657395039200722992) (lf 9002686722688942260232) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 972878685320454294) (lf 819744752580083736) (lf 7748380198661611896868) (lf 972878685320454294)) (node (lf 3825655861) (lf 7822131139562495524888) (lf 3825655861) (lf 3825655861)) (node (lf 52232641372183) (lf 1157540562082611208) (lf 52232641372183) (lf 52232641372183)) (node (lf 14020102025499227619420) (lf 6125057699778824273932) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 87421577519247) (lf 1134999476013858856) (lf 1071947978967466022) (lf 87421577519247)) (node (lf 8523341883) (lf 9150422813661565763608) (lf 8523341883) (lf 8523341883)) (node (lf 999920078253867210) (lf 84671052791834) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277079) (lf 7748380186566983991310) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 873787397950750852) (lf 3490079) (lf 134149948997646) (lf 873787397950750852)) (node (lf 1319065) (lf 927837191689322542) (lf 111058862293034) (lf 1319065)) (node (lf 499745) (lf 7896161310237346398232) (lf 499745) (lf 499745)) (node (lf 14832853149) (lf 1098968476816801825) (lf 14832853149) (lf 14832853149))) (node (node (lf 112710479126669) (lf 3440975) (lf 1098989367538040852) (lf 112710479126669)) (node (lf 163831125229611) (lf 1144026466477916236) (lf 163831125229611) (lf 163831125229611)) (node (lf 44535388921869) (lf 6862999530218191224862) (lf 44535388921869) (lf 44535388921869)) (node (lf 16174882985) (lf 1056890) (lf 16174882985) (lf 16174882985))) (node (node (lf 29138736029701) (lf 3473789) (lf 9002749782979330211866) (lf 29138736029701)) (node (lf 1378133375436881971) (lf 6641602564839673528336) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 16174948557) (lf 9371900852629469298742) (lf 16174948557) (lf 16174948557)) (node (lf 7852433461) (lf 9127149576) (lf 7852433461) (lf 7852433461))) (node (node (lf 120409073885339) (lf 783715955829489692) (lf 115459727441956) (lf 120409073885339)) (node (lf 9150418326558640242840) (lf 9371702677753190219800) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 5973401685) (lf 725162012908371982) (lf 5973401685) (lf 5973401685)) (node (lf 1056895) (lf 111060070252556) (lf 1056895) (lf 1056895)))) (node (node (node (lf 40133852209157) (lf 3309867) (lf 738675003700232212) (lf 40133852209157)) (node (lf 99517413531813) (lf 954862087988478004) (lf 108859839004722) (lf 99517413531813)) (node (lf 1515697) (lf 8043492070646436053020) (lf 1515697) (lf 1515697)) (node (lf 8523604047) (lf 909818394999078950) (lf 8523604047) (lf 8523604047))) (node (node (lf 43433863667727) (lf 3539287) (lf 738672805079711766) (lf 43433863667727)) (node (lf 12684992653) (lf 1144031964036055126) (lf 12684992653) (lf 12684992653)) (node (lf 61028331806795) (lf 9371927861033094037534) (lf 61028331806795) (lf 61028331806795)) (node (lf 138554573144236) (lf 630578717978099720) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 1252047977422454807) (lf 783715955024183312) (lf 1071941381091835930) (lf 1252047977422454807)) (node (lf 93089501971846011145191444) (lf 7896161305839299887120) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8929206034056162730178) (lf 9372081006510169096264) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 17114751191) (lf 130851011411976) (lf 17114751191) (lf 17114751191))) (node (node (lf 51129237069837) (lf 783715955963707422) (lf 9003083054849314373668) (lf 51129237069837)) (node (lf 104466222637210) (lf 7822203197156533583896) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564368537) (lf 1157559254183215118) (lf 14564368537) (lf 14564368537)) (node (lf 3318163) (lf 675618012249899022) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110511187435657) (lf 3424565) (lf 90168141053972) (lf 110511187435657)) (node (lf 100066833784994) (lf 927841589735833654) (lf 115462277578826) (lf 100066833784994)) (node (lf 963883583378350274) (lf 8043618171436002656284) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 761937) (lf 141301337702442) (lf 761937) (lf 761937))) (node (node (lf 927828394321764490) (lf 3457381) (lf 1071939182068580374) (lf 927828394321764490)) (node (lf 105015105872015) (lf 6420151563962208682000) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609439695047) (lf 8043618180232095678508) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507191861423) (lf 909801896485748744) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 963870386419851410) (lf 734172511369134104) (lf 7748524308352129875994) (lf 963870386419851410)) (node (lf 34638307581975) (lf 9150287705672744402968) (lf 34638307581975) (lf 34638307581975)) (node (lf 134705007206611) (lf 9372063014101892137072) (lf 134705007206611) (lf 134705007206611)) (node (lf 2040025) (lf 76969169551372) (lf 2040025) (lf 2040025))) (node (node (lf 1302559) (lf 878297596123529256) (lf 115459861659686) (lf 1302559)) (node (lf 12685107357) (lf 7527091320773662916632) (lf 12685107357) (lf 12685107357)) (node (lf 50033349713947) (lf 88520752709654) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293455) (lf 6125057700878335901710) (lf 3293455) (lf 3293455)))) (node (node (node (lf 42333143965709) (lf 3375433) (lf 409620) (lf 42333143965709)) (node (lf 97318121824393) (lf 1080966176089964602) (lf 1098989367941038154) (lf 97318121824393)) (node (lf 14027399305) (lf 7379454321087469649950) (lf 14027399305) (lf 14027399305)) (node (lf 1777873) (lf 13288128545) (lf 1777873) (lf 1777873))) (node (node (lf 97316511015049) (lf 3408249) (lf 891795197779296278) (lf 97316511015049)) (node (lf 7583703085) (lf 9150287701274697891856) (lf 7583703085) (lf 7583703085)) (node (lf 1712209) (lf 9150666020136072118318) (lf 1712209) (lf 1712209)) (node (lf 16175194289) (lf 6125057697579801018376) (lf 16175194289) (lf 16175194289))) (node (node (lf 32437673631771) (lf 900809545872900120) (lf 11006197796) (lf 32437673631771)) (node (lf 3825639465) (lf 9150296712871999160344) (lf 3825639465) (lf 3825639465)) (node (lf 14564384979) (lf 76968028700684) (lf 14564384979) (lf 14564384979)) (node (lf 14020102025498824769596) (lf 7453223273088327909388) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 122606218076303) (lf 878301994438541356) (lf 111055640870954) (lf 122606218076303)) (node (lf 4228243487) (lf 7600959361861928157208) (lf 4228243487) (lf 4228243487)) (node (lf 990912328639266970) (lf 909811792090505242) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3424537) (lf 78068681359374) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 2483101701) (lf 3227943) (lf 8781559984283183562766) (lf 2483101701)) (node (lf 1351717) (lf 963865988708352046) (lf 130850071887914) (lf 1351717)) (node (lf 1056825) (lf 9372026936926361485336) (lf 1056825) (lf 1056825)) (node (lf 16980353229) (lf 90170759004196) (lf 16980353229) (lf 16980353229))) (node (node (lf 112711552835717) (lf 3195219) (lf 115456908869652) (lf 112711552835717)) (node (lf 33538124898341) (lf 1135020366734786638) (lf 33538124898341) (lf 33538124898341)) (node (lf 12249052440094493458444) (lf 7896044219945569435678) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16107765928) (lf 1157536168196784198) (lf 16107765928) (lf 16107765928))) (node (node (lf 46732801187861) (lf 3383707) (lf 91269800181786) (lf 46732801187861)) (node (lf 168229171806259) (lf 6715398548333900709904) (lf 168229171806259) (lf 168229171806259)) (node (lf 16174948497) (lf 9372080996614564446262) (lf 16174948497) (lf 16174948497)) (node (lf 139104664330421) (lf 1098953083654062088) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 120407194820747) (lf 918823944650850332) (lf 7453376408669798318116) (lf 120407194820747)) (node (lf 67624059232283) (lf 7527046284777389129752) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973385289) (lf 141296773971982) (lf 5973385289) (lf 5973385289)) (node (lf 2105599) (lf 9396240396) (lf 2105599) (lf 2105599)))) (node (node (node (lf 40134926016521) (lf 3457325) (lf 10334978068) (lf 40134926016521)) (node (lf 774711505958748292) (lf 981883685752750132) (lf 111058862293042) (lf 774711505958748292)) (node (lf 2105521) (lf 9371657643955939688476) (lf 2105521) (lf 2105521)) (node (lf 14967070927) (lf 1157559255793827878) (lf 14967070927) (lf 14967070927))) (node (node (lf 1216014783430770703) (lf 3490139) (lf 8781388851895389683734) (lf 1216014783430770703)) (node (lf 26941189349391) (lf 1135026963804553306) (lf 26941189349391) (lf 26941189349391)) (node (lf 43435743043599) (lf 7379517376979811090472) (lf 43435743043599) (lf 43435743043599)) (node (lf 1957999) (lf 6051171642093026263048) (lf 1957999) (lf 1957999))) (node (node (lf 100615582834835) (lf 837759150552727568) (lf 891797393312727066) (lf 100615582834835)) (node (lf 103366442524836) (lf 6198808653873847435288) (lf 103366442524836) (lf 103366442524836)) (node (lf 8929206034056095482002) (lf 9372062994310682837068) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139654621708470) (lf 9002902895471056437256) (lf 139654621708470) (lf 139654621708470))) (node (node (lf 85837127663781805736280084) (lf 819744752982736926) (lf 891803990382428198) (lf 85837127663781805736280084)) (node (lf 4094124085) (lf 9297942723055982067736) (lf 4094124085) (lf 4094124085)) (node (lf 9150562459341049888920) (lf 90170758299668) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3449251) (lf 7453160223793056235534) (lf 3449251) (lf 3449251)))) (node (node (node (lf 900803498022609028) (lf 3375425) (lf 891803990382395412) (lf 900803498022609028)) (node (lf 31338833174565) (lf 981884785264377910) (lf 130855977467986) (lf 31338833174565)) (node (lf 1646665) (lf 9371783744745506291740) (lf 1646665) (lf 1646665)) (node (lf 729121) (lf 409633) (lf 729121) (lf 729121))) (node (node (lf 1187857) (lf 3285391) (lf 891795194289471510) (lf 1187857)) (node (lf 855780697969049742) (lf 7895891089861657165840) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122609439694991) (lf 7600878309163263246382) (lf 122609439694991) (lf 122609439694991)) (node (lf 140203773255855) (lf 5682272789415183171592) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 84628054252200188107210760) (lf 756694357796782104) (lf 909811795312066586) (lf 84628054252200188107210760)) (node (lf 12416639143) (lf 6346391613663047041048) (lf 12416639143) (lf 12416639143)) (node (lf 134154915848402) (lf 725157614459142152) (lf 134154915848402) (lf 134154915848402)) (node (lf 69827377979451) (lf 945832893064839180) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 52231030431771) (lf 900812295390167080) (lf 7453376409769309945894) (lf 52231030431771)) (node (lf 16980091061) (lf 8043600154838469885976) (lf 16980091061) (lf 16980091061)) (node (lf 104576584825608357357895706) (lf 891795194289332246) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3457297) (lf 7453223274187839537166) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9887652997286160605188) (lf 3490121) (lf 130849266090004) (lf 9887652997286160605188)) (node (lf 11342766217) (lf 918844286085726280) (lf 11342766217) (lf 11342766217)) (node (lf 50033081294923) (lf 7527046288075924013086) (lf 50033081294923) (lf 50033081294923)) (node (lf 1712289) (lf 17248632906) (lf 1712289) (lf 1712289))) (node (node (lf 114908697043081) (lf 3506553) (lf 8781596017478249103382) (lf 114908697043081)) (node (lf 11879702701) (lf 6420178585559972954128) (lf 11879702701) (lf 11879702701)) (node (lf 5436465169) (lf 9372080992216517935150) (lf 5436465169) (lf 5436465169)) (node (lf 1974449) (lf 7305649318299359805448) (lf 1974449) (lf 1974449))) (node (node (lf 1270046982769180699) (lf 954852741401444376) (lf 1071946878649974820) (lf 1270046982769180699)) (node (lf 8120639529) (lf 6641584554839210524696) (lf 8120639529) (lf 8120639529)) (node (lf 14564384919) (lf 1157507577001721868) (lf 14564384919) (lf 14564384919)) (node (lf 16980353213) (lf 91268860657676) (lf 16980353213) (lf 16980353213))) (node (node (lf 7010483411371519295630) (lf 927836092177694764) (lf 8187691050) (lf 7010483411371519295630)) (node (lf 12819325103) (lf 8855337958876459368472) (lf 12819325103) (lf 12819325103)) (node (lf 6241869901) (lf 84671053381658) (lf 6241869901) (lf 6241869901)) (node (lf 3244315) (lf 1071934784022069262) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 1335429) (lf 3440925) (lf 945833992576712718) (lf 1335429)) (node (lf 1318945) (lf 1135001675037114412) (lf 16375513130) (lf 1318945)) (node (lf 17114325175) (lf 9371864807339775852568) (lf 17114325175) (lf 17114325175)) (node (lf 6241820701) (lf 11007172644) (lf 6241820701) (lf 6241820701))) (node (node (lf 112709673787531) (lf 3293515) (lf 14093533204) (lf 112709673787531)) (node (lf 11879653513) (lf 1135017068199903304) (lf 11879653513) (lf 11879653513)) (node (lf 120410416455883) (lf 6641611579735509680158) (lf 120410416455883) (lf 120410416455883)) (node (lf 1990851) (lf 15972810785) (lf 1990851) (lf 1990851))) (node (node (lf 10403111059) (lf 3277179) (lf 6125057707475405668378) (lf 10403111059)) (node (lf 11879686289) (lf 7822131135164449013776) (lf 11879686289) (lf 11879686289)) (node (lf 5436416017) (lf 9371864822732938641460) (lf 5436416017) (lf 5436416017)) (node (lf 8389599349) (lf 91268592222216) (lf 8389599349) (lf 8389599349))) (node (node (lf 87421711769739) (lf 1080953530968047640) (lf 909817289648783396) (lf 87421711769739)) (node (lf 16711622839) (lf 7600815246673852039192) (lf 16711622839) (lf 16711622839)) (node (lf 14430134423) (lf 9396297740) (lf 14430134423) (lf 14430134423)) (node (lf 115457138711704186097745982) (lf 9395650572) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 11074084997) (lf 3424553) (lf 738672804676943892) (lf 11074084997)) (node (lf 3557105701) (lf 1144009973803499566) (lf 15972810802) (lf 3557105701)) (node (lf 1564849) (lf 6420178592157042720796) (lf 1564849) (lf 1564849)) (node (lf 6376087639) (lf 91268122558502) (lf 6376087639) (lf 6376087639))) (node (node (lf 7527046286980976582794) (lf 3391829) (lf 84672461881366) (lf 7527046286980976582794)) (node (lf 11068316686594672459788) (lf 1080980469741125716) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 121509793849485) (lf 9371783745845017919518) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040943819) (lf 1157555959674814538) (lf 16040943819) (lf 16040943819))) (node (node (lf 10182981059645553156100) (lf 734170311808974864) (lf 9002758790178584969242) (lf 10182981059645553156100)) (node (lf 33538661834773) (lf 9371765723749927010320) (lf 33538661834773) (lf 33538661834773)) (node (lf 185823505580115) (lf 8855419042361449857082) (lf 185823505580115) (lf 185823505580115)) (node (lf 1135043461982617780) (lf 945830694041829384) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 8043618172539944263818) (lf 981874339434151964) (lf 7748542328248197529636) (lf 8043618172539944263818)) (node (lf 67623924949035) (lf 9150359763266782461976) (lf 67623924949035) (lf 67623924949035)) (node (lf 8120901657) (lf 891790796242821134) (lf 8120901657) (lf 8120901657)) (node (lf 3195139) (lf 738668406630416398) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9740205152083657170948) (lf 3162419) (lf 90163309215764) (lf 9740205152083657170948)) (node (lf 1324087980348211239) (lf 1135006073083625524) (lf 130850071887922) (lf 1324087980348211239)) (node (lf 1728707) (lf 7527055294175667142684) (lf 1728707) (lf 1728707)) (node (lf 14967038111) (lf 1318954) (lf 14967038111) (lf 14967038111))) (node (node (lf 113810124972175) (lf 3473761) (lf 8781397859094644441110) (lf 113810124972175)) (node (lf 61027123585067) (lf 1135043456478969976) (lf 61027123585067) (lf 61027123585067)) (node (lf 100949364644900102929432590) (lf 9150485872852442087464) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1648386740367253550) (lf 9002650693891923230728) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 100615985488019) (lf 954852740864573456) (lf 84670583029786) (lf 100615985488019)) (node (lf 1098981675520925860) (lf 6862891440528599253016) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 64327403610133) (lf 9372081013107238862932) (lf 64327403610133) (lf 64327403610133)) (node (lf 1693423836756607064) (lf 1071931486293049352) (lf 1693423836756607064) (lf 1693423836756607064))) (node (node (lf 121508719730843) (lf 954870333990141982) (lf 891803990382493734) (lf 121508719730843)) (node (lf 4094074909) (lf 7600869289869380583448) (lf 4094074909) (lf 4094074909)) (node (lf 51133398212635) (lf 1056788) (lf 51133398212635) (lf 51133398212635)) (node (lf 3178761) (lf 693632411296284686) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10403029131) (lf 3522881) (lf 3355787284) (lf 10403029131)) (node (lf 10920724719606218145828) (lf 900822190994817082) (lf 16375562356) (lf 10920724719606218145828)) (node (lf 12101460473106039095304) (lf 9150566931048665137180) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1827025) (lf 111055640870945) (lf 1827025) (lf 1827025))) (node (node (lf 26939175837705) (lf 3441009) (lf 82471559774230) (lf 26939175837705)) (node (lf 1071961176664227982) (lf 6420169578360718196752) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131406606491791) (lf 9150512897748741242926) (lf 131406606491791) (lf 131406606491791)) (node (lf 1144045712696787118) (lf 7305586267904576503816) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 119309428007049) (lf 878297595049787416) (lf 747687700915863588) (lf 119309428007049)) (node (lf 12282290327) (lf 7379409281792660979736) (lf 12282290327) (lf 12282290327)) (node (lf 48934106587159) (lf 17248092168) (lf 48934106587159) (lf 48934106587159)) (node (lf 1702428837122097210) (lf 693631311784656908) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 86441664369572614550798358) (lf 963877533915988008) (lf 909818392381833254) (lf 86441664369572614550798358)) (node (lf 4228341815) (lf 7600896311467144855576) (lf 4228341815) (lf 4228341815)) (node (lf 122610245066907) (lf 1157559254720086038) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293461) (lf 747675606824828942) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1597579) (lf 3408159) (lf 111060204470286) (lf 1597579)) (node (lf 270353) (lf 837765199141748782) (lf 945866977925742634) (lf 270353)) (node (lf 9371806279240076607646) (lf 9150512885654113337368) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14832853205) (lf 909817289648668705) (lf 14832853205) (lf 14832853205))) (node (node (lf 86321394720901) (lf 3457357) (lf 1098987168514752532) (lf 86321394720901)) (node (lf 1342104577880981547) (lf 1080976071694614604) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 8634058123378647646346) (lf 7600842271570151194654) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 23891705892) (lf 17248977012) (lf 23891705892) (lf 23891705892))) (node (node (lf 15944596496389) (lf 3391869) (lf 7453223280784909303834) (lf 15944596496389)) (node (lf 16174686353) (lf 6346436645261274316816) (lf 16174686353) (lf 16174686353)) (node (lf 16174948559) (lf 9371783759039157452854) (lf 16174948559) (lf 16174948559)) (node (lf 8389566549) (lf 8781397851398063046664) (lf 8389566549) (lf 8389566549))) (node (node (lf 120407060603027) (lf 878288799225069596) (lf 90168141168676) (lf 120407060603027)) (node (lf 12416524441) (lf 8855193843688383250456) (lf 12416524441) (lf 12416524441)) (node (lf 14430036119) (lf 88520082276364) (lf 14430036119) (lf 14430036119)) (node (lf 17114587327) (lf 1098955282677383180) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 13745036271621) (lf 3195179) (lf 1071939182068416532) (lf 13745036271621)) (node (lf 3020201989) (lf 900818892459933748) (lf 945864778902454322) (lf 3020201989)) (node (lf 1548465) (lf 7526983236581629083676) (lf 1548465) (lf 1548465)) (node (lf 6376054863) (lf 891803990382395425) (lf 6376054863) (lf 6376054863))) (node (node (lf 25840603766799) (lf 3424599) (lf 8781343815899115896854) (lf 25840603766799)) (node (lf 103915460010125) (lf 981902377450422358) (lf 103915460010125) (lf 103915460010125)) (node (lf 990906280989769868) (lf 8855419026968287068190) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16174915757) (lf 1157559260625666158) (lf 16174915757) (lf 16174915757))) (node (node (lf 47832447000599) (lf 878288798419763216) (lf 891797393312661530) (lf 47832447000599)) (node (lf 64324987412501) (lf 7600977371862391160848) (lf 64324987412501) (lf 64324987412501)) (node (lf 133605361377491) (lf 9372026955618059157562) (lf 133605361377491) (lf 133605361377491)) (node (lf 17114800343) (lf 108860778528776) (lf 17114800343) (lf 17114800343))) (node (node (lf 15944730714125) (lf 1134996726765027356) (lf 8781596025174830497828) (lf 15944730714125)) (node (lf 104466222637210) (lf 7379481339386699038744) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564384921) (lf 1071934784021995534) (lf 14564384921) (lf 14564384921)) (node (lf 3260675) (lf 1098956382188765198) (lf 3260675) (lf 3260675)))) (node (node (node (lf 92919001325701) (lf 3309875) (lf 945846087204503572) (lf 92919001325701)) (node (lf 100617059377319) (lf 837769597188259894) (lf 130855172161606) (lf 100617059377319)) (node (lf 179226167279687) (lf 9371756723147742019612) (lf 179226167279687) (lf 179226167279687)) (node (lf 9371950412022486253726) (lf 111061479538730) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 113811198697611) (lf 3375461) (lf 891795194289405974) (lf 113811198697611)) (node (lf 97318524477583) (lf 5829855753602429288464) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405666967751) (lf 7527055302971760164908) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192090831) (lf 74770146295816) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 963857191877664914) (lf 1116982327450206224) (lf 134150754304026) (lf 963857191877664914)) (node (lf 31339772698647) (lf 7895909108658213191704) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544308438262509879316) (lf 9372026973210245202010) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2040053) (lf 738667307118788620) (lf 2040053) (lf 2040053))) (node (node (lf 990895282853224602) (lf 1080953531370700830) (lf 1098969576328544294) (lf 990895282853224602)) (node (lf 8389107741) (lf 9150395792063801491480) (lf 8389107741) (lf 8389107741)) (node (lf 52232909840411) (lf 115454224113684) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211535) (lf 7748326143371455447054) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13624369291) (lf 3260743) (lf 130849266024468) (lf 13624369291)) (node (lf 101716168335525) (lf 963872585778118714) (lf 1071965571153510470) (lf 101716168335525)) (node (lf 14564270279) (lf 9372080982320913285148) (lf 14564270279) (lf 14564270279)) (node (lf 1810641) (lf 141303619682354) (lf 1810641) (lf 1810641))) (node (node (lf 82209907429036952849055752) (lf 3539313) (lf 130851950936086) (lf 82209907429036952849055752)) (node (lf 7583703087) (lf 7822122127965194256400) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092566125297806) (lf 9150566940944269787182) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577380161132323012656) (lf 675614719083724808) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 7969822190145161576584) (lf 878301993096364056) (lf 8781397866791225835556) (lf 7969822190145161576584)) (node (lf 3825655849) (lf 7895918115857467949080) (lf 3825655849) (lf 3825655849)) (node (lf 12617996333166656897046) (lf 1157559253780561928) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 14020102025499227619388) (lf 738667308058443788) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 105014032031895) (lf 783720904101576748) (lf 1098969576731738150) (lf 105014032031895)) (node (lf 4228309039) (lf 9297996766251510611992) (lf 4228309039) (lf 4228309039)) (node (lf 8191345281055680184474) (lf 10335035418) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3293463) (lf 8781397854696597929998) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1089541) (lf 3522847) (lf 9530458126) (lf 1089541)) (node (lf 1319057) (lf 927848737299611694) (lf 1071972167417741354) (lf 1319057)) (node (lf 1056829) (lf 8043744270026546003992) (lf 1056829) (lf 1056829)) (node (lf 14832804045) (lf 1098968477689872420) (lf 14832804045) (lf 14832804045))) (node (node (lf 112711552868493) (lf 3457359) (lf 111058862293012) (lf 112711552868493)) (node (lf 1417261) (lf 981897979403911246) (lf 1417261) (lf 1417261)) (node (lf 51132458688525) (lf 8043591150937750011934) (lf 51132458688525) (lf 51132458688525)) (node (lf 16711753897) (lf 2105466) (lf 16711753897) (lf 16711753897))) (node (node (lf 46730922074117) (lf 3506557) (lf 738675009471676442) (lf 46730922074117)) (node (lf 1378133375436881971) (lf 7600833256674315042832) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14027432081) (lf 9371909859828724056118) (lf 14027432081) (lf 14027432081)) (node (lf 139104933028053) (lf 909801896485928968) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 102815008776339) (lf 810737553593761820) (lf 130852890460196) (lf 102815008776339)) (node (lf 1531963) (lf 6420241640352802766872) (lf 1531963) (lf 1531963)) (node (lf 5973401673) (lf 693632416597884942) (lf 5973401673) (lf 5973401673)) (node (lf 1056893) (lf 115458116829196) (lf 1056893) (lf 1056893)))) (node (node (node (lf 40134925950981) (lf 3326251) (lf 747682203089190932) (lf 40134925950981)) (node (lf 99517413499013) (lf 954870335466537012) (lf 945866977925742642) (lf 99517413499013)) (node (lf 1515681) (lf 8855148809891132719132) (lf 1515681) (lf 1515681)) (node (lf 6375989279) (lf 1157540564095877158) (lf 6375989279) (lf 6375989279))) (node (node (lf 1215997190170869775) (lf 3359067) (lf 738672805616582678) (lf 1215997190170869775)) (node (lf 846773498580074636) (lf 1080983768276009050) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 61028331806791) (lf 9372026940224896368670) (lf 61028331806791) (lf 61028331806791)) (node (lf 131957100478636) (lf 76974940848136) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 1252047979033067543) (lf 878297594512916496) (lf 1098962979258712090) (lf 1252047979033067543)) (node (lf 93091568025198314593222676) (lf 9372026932528314974224) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8043744303020015894674) (lf 9371873843126332932172) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16309215415) (lf 134149546344456) (lf 16309215415) (lf 16309215415))) (node (node (lf 51131384569883) (lf 878297595452440606) (lf 1071946879455838244) (lf 51131384569883)) (node (lf 12617998490) (lf 7895990173451506008088) (lf 12617998490) (lf 12617998490)) (node (lf 16711885001) (lf 88520216494094) (lf 16711885001) (lf 16711885001)) (node (lf 3326211) (lf 675618012786769934) (lf 3326211) (lf 3326211)))) (node (node (node (lf 110512261177481) (lf 3359031) (lf 91262283989012) (lf 110512261177481)) (node (lf 100067236438178) (lf 954863187500105782) (lf 130855440597066) (lf 100067236438178)) (node (lf 113263121064130) (lf 8855274910680699322396) (lf 113263121064130) (lf 113263121064130)) (node (lf 1056861) (lf 130852689133610) (lf 1056861) (lf 1056861))) (node (node (lf 927837190414786698) (lf 3506533) (lf 1098960780235456534) (lf 927837190414786698)) (node (lf 131404458746023) (lf 6641512492847125954576) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405532717255) (lf 9298140892434703007788) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203773485263) (lf 945830694041583624) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1253401) (lf 878287699444989976) (lf 9002902905366661087258) (lf 1253401)) (node (lf 93694038668630720082395158) (lf 9297861658262689251352) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098999269854716114) (lf 9372081028500401651824) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 2039993) (lf 9395404812) (lf 2039993) (lf 2039993))) (node (node (lf 17044242358287) (lf 810740302842593320) (lf 130853024677926) (lf 17044242358287)) (node (lf 16980091067) (lf 7600878297068635340824) (lf 16980091067) (lf 16980091067)) (node (lf 67626072694811) (lf 10066599958) (lf 67626072694811) (lf 67626072694811)) (node (lf 3375377) (lf 738668407033200654) (lf 3375377) (lf 3375377)))) (node (node (node (lf 42334217707533) (lf 3408201) (lf 108856349179924) (lf 42334217707533)) (node (lf 11879653543) (lf 1116994973108994106) (lf 11879653543) (lf 11879653543)) (node (lf 14564270217) (lf 6420241643651337650206) (lf 14564270217) (lf 14564270217)) (node (lf 2105561) (lf 13288874054) (lf 2105561) (lf 2105561))) (node (node (lf 114908697059465) (lf 3424633) (lf 7748542320551616135190) (lf 114908697059465)) (node (lf 3288670225) (lf 9371648630159615164432) (lf 3288670225) (lf 3288670225)) (node (lf 5436465229) (lf 9298239972726016966702) (lf 5436465229) (lf 5436465229)) (node (lf 16175194321) (lf 738665108498317320) (lf 16175194321) (lf 16175194321))) (node (node (lf 50029859676187) (lf 900827138058944536) (lf 891802890870800420) (lf 50029859676187)) (node (lf 3825639449) (lf 9297870665461944008728) (lf 3825639449) (lf 3825639449)) (node (lf 119311441748119) (lf 88520081440780) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980549853) (lf 7748371178268217606156) (lf 16980549853) (lf 16980549853))) (node (node (lf 122608365592731) (lf 837764099630121004) (lf 115454224252970) (lf 122608365592731)) (node (lf 8523341871) (lf 7822320290746845429784) (lf 8523341871) (lf 8523341871)) (node (lf 999919527894007962) (lf 1157559254988521498) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3473689) (lf 9529802766) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1409392645) (lf 3260711) (lf 909805198242299918) (lf 1409392645)) (node (lf 29140078370853) (lf 981880387217866798) (lf 134148606820394) (lf 29140078370853)) (node (lf 401441) (lf 9372062965723380514840) (lf 401441) (lf 401441)) (node (lf 14832738461) (lf 141298251022372) (lf 14832738461) (lf 14832738461))) (node (node (lf 112711552966797) (lf 3227987) (lf 1099009158747635732) (lf 112711552966797)) (node (lf 24741897609229) (lf 1144027565989544014) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495245659191222284) (lf 8043618172535514284062) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 16644636840) (lf 1071965573770756166) (lf 16644636840) (lf 16644636840))) (node (node (lf 46732801122309) (lf 3441023) (lf 7305658335394219212826) (lf 46732801122309)) (node (lf 1482805) (lf 7527055287578597376016) (lf 1482805) (lf 1482805)) (node (lf 8855378520966094717072) (lf 8043681238323460374586) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1135043461982863572) (lf 74774978314248) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 120409073901723) (lf 927831143905607708) (lf 7748524313849688014884) (lf 120409073901723)) (node (lf 34638576115755) (lf 7600833261072361553944) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901717) (lf 88520215904270) (lf 8120901717) (lf 8120901717)) (node (lf 2105597) (lf 9002902897670079692812) (lf 2105597) (lf 2105597)))) (node (node (node (lf 40134926082057) (lf 3506477) (lf 1098962979258581012) (lf 40134926082057)) (node (lf 810740302977712260) (lf 981891933230809140) (lf 1071972167417741362) (lf 810740302977712260)) (node (lf 2105505) (lf 7379454319987958022172) (lf 2105505) (lf 2105505)) (node (lf 17114587355) (lf 141298385240102) (lf 17114587355) (lf 17114587355))) (node (node (lf 87420906365067) (lf 3318163) (lf 738672810448420886) (lf 87420906365067)) (node (lf 34637770743847) (lf 1144034163059310682) (lf 34637770743847) (lf 34637770743847)) (node (lf 61028197556239) (lf 9371765736944066543656) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826572574799) (lf 78074452492296) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 118207768879251) (lf 878304191582781456) (lf 909811792090644506) (lf 118207768879251)) (node (lf 1098981675520925860) (lf 6346382606463792283672) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1744981) (lf 9372081008709192351820) (lf 1744981) (lf 1744981)) (node (lf 136355683942582) (lf 7748542312855034740744) (lf 136355683942582) (lf 136355683942582))) (node (node (lf 85837127663781805736280076) (lf 837759151492251678) (lf 909818389160345638) (lf 85837127663781805736280076)) (node (lf 4094124077) (lf 9371729699350954491928) (lf 4094124077) (lf 4094124077)) (node (lf 1794139) (lf 141298250317844) (lf 1794139) (lf 1794139)) (node (lf 3482023) (lf 8781325797102559870990) (lf 3482023) (lf 3482023)))) (node (node (node (lf 900812294115631236) (lf 3408193) (lf 909818389160312852) (lf 900812294115631236)) (node (lf 22542605918217) (lf 1080963977066709046) (lf 134154512400466) (lf 22542605918217)) (node (lf 44535120453641) (lf 8043699236229295472668) (lf 44535120453641) (lf 44535120453641)) (node (lf 663585) (lf 1318962) (lf 663585) (lf 663585))) (node (node (lf 9346855575561) (lf 3309935) (lf 909809593067388950) (lf 9346855575561)) (node (lf 1071961176731410598) (lf 8043465042451602014224) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 131405532717199) (lf 8855256906177794457646) (lf 131405532717199) (lf 131405532717199)) (node (lf 1144046262788374734) (lf 6124994647185017716744) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 84628054252200188107194376) (lf 878294296514854936) (lf 9002956948562189631514) (lf 84628054252200188107194376)) (node (lf 12416639127) (lf 6420178589958019465240) (lf 12416639127) (lf 12416639127)) (node (lf 134155184283858) (lf 141296371138568) (lf 134155184283858) (lf 134155184283858)) (node (lf 68727731871803) (lf 76974001389580) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 34636696838159) (lf 927833893154439208) (lf 8781541983078813581350) (lf 34636696838159)) (node (lf 12684992669) (lf 9150404799263056248856) (lf 12684992669) (lf 12684992669)) (node (lf 121510733439179) (lf 909809593067249686) (lf 121510733439179) (lf 121510733439179)) (node (lf 3490065) (lf 8781388847497343172622) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9887797112474236461060) (lf 3539273) (lf 134148203626516) (lf 9887797112474236461060)) (node (lf 11879653541) (lf 954873083104755784) (lf 11879653541) (lf 11879653541)) (node (lf 1486237360290627659) (lf 7600833264370896437278) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 9445732885817342951584) (lf 14093533217) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 7674566190327676371080) (lf 3539321) (lf 945838393307840534) (lf 7674566190327676371080)) (node (lf 11879702697) (lf 6641539514444890226704) (lf 11879702697) (lf 11879702697)) (node (lf 5436448841) (lf 9371765743541136310324) (lf 5436448841) (lf 5436448841)) (node (lf 2007283) (lf 7453223270889304653832) (lf 2007283) (lf 2007283))) (node (node (lf 1270064574955225115) (lf 954870333587488792) (lf 1098968476816850980) (lf 1270064574955225115)) (node (lf 8120639513) (lf 6715371531134182948888) (lf 8120639513) (lf 8120639513)) (node (lf 122609976631495) (lf 738678858970333196) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153060609204125884) (lf 7305658327697637818380) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 8191075032088930599054) (lf 954857689941966892) (lf 13288128554) (lf 8191075032088930599054)) (node (lf 12819325087) (lf 9150485864056349065240) (lf 12819325087) (lf 12819325087)) (node (lf 8389369947) (lf 141297579933722) (lf 8389369947) (lf 8389369947)) (node (lf 3277083) (lf 78073513197582) (lf 3277083) (lf 3277083)))))))
set_option maxRecDepth 524288 in
private def p39441 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcd29afc1d7005e00b400e801901ca038c0188173048e387c0fe8b3b04262d6c9af83db039e187c310936d16d22ddc5ae9369879a4da241fc603107d4dce33284ea90771e7c3d08b7716ea18141e687090b3e154415388a911f220ea9b6c3db060a08d4705535f805a007400c801b041e03940718031005e05cc0eb82471c3e07f45ad89591676005c5b0935f26da4dc61ef936f848241229b6c213039e110430f8621060a2da45bb8b5d07924da29b5c5930b6e16c45ba8b6d06f21c343029346a6d3182441fc2a7093e20fc448c8cb11214d9e1b6936588424bfc9b1c85d26c3247448d535f803600743c9879d0f3e1e845bc8b7716ea0f243858379066e214c3dd885f08420fb41f9817d02661fec9aec9030fd14d6e3c9879d0f3e1e845bc8b7716ea0fdc9acc3c906f24d2e385934a83fb00b40178173048e387c09480ad042207f40ff84090846198c32581cf26994d5e5d780b317e94d268d985d523590cd61de836d062610849a48334a6ab24444295353977e02cc6095351975602cc5eb534f975202cc5e3534d968202cc5a6534b866e10849a4c8531222217a9a3c7990aa2229c9a2c7bb268723d43a453318306227c3fec8f10ff93d461bc92fc9c17382c703844085530ea48f84247848e075c0b98129006600bc01880ad0036006400e802d05524cc4212933326862d6c7a7826f1ea14d0e21b812926694cc6154824703ae04a401780310036006400e802d26624ce45ad8f4f04e63d420b4c12902d14d067a7801104814cfe34b8b74a67b2ddc3858b749b0309047a74d7f860a0f6411a8d811afe110299dc30507b208d415b4e1f82524ce2403c3c7100d387670e8e1f08814cde10a93130cee110299ac38f26554cc60b980ad042207f40b9933102f24cd298dc23507b20cfa403c31307ce201c19a42a985524c6a997c3d9264f0c1422042a9848e075c0b98129006600bc01880e301ca02b400d802d002e08641549327084a10b499983af1c864cbc137823907162d6a993c21903ae05cc09480ad26724c9c99d8179265e4cd499b533b87ca04a499c81d702e6083c9988b5d16b62d9c5b283cb07f60ff45b18c8b04ae04a499c905920ae0d34164869525f22dca993d33902e64ccc9939337265d4ce610a8168a64f4ccc10c9327086205a45b283d104814cde1398b5aa66b10a405681ff08121994320864b26262ee40598c0ca66708440fe5331885202b40ff83ff081219943259313055f2f9c0598bac8553091c0eb8173025200cc0178031015a006c01682af0552109421b83af03fa390c997826f16b64cae63a93258b7205aa721cc73071e2d92154c2a9055e075c0b98129005e00c4056802d265608d4721932502d22d6c0ff83ff0c822e040bc8b8ca657086400b823f048e4caa997d059074a415a996c80b08421f04432532b84e64ca600d905aa64f0ebc99381fd02d22d92993c211042a2d92664cb9302de3322992ce4303fa11045ad86772625390e108821516b539067218e4108814c8e7108e2308814c861fd83aea63f006c8424c8b991605bc5af531d85664c6e00d801d20914c6629492d9a5b21fa298bc8dd10654c562498480a53f120494f829282df08542dc816ea62708540b753119106227a987d30710d94c362228f94a6170f3c97e5309817a2074983c8f10fa11e2600c8f82848f091c98145698f2a18c43c445678ad2159c3305305889a21ac3d4888109014c0e00d906888ab110c22a53018f2a18d43c452ff8f2a1e2297ec7970c1a10840e0885f25f7244440252f98f361bbc97bc42111d223ac43147b183061ffc3d8888509094bd648888e4a5e7227c482c8f112094a46007845a915b24744564893923a224a32bd29f0905091e1238031069f0b049488290848f038c107801b003200741e58247038220243df883d054d091e0eb802f00620b04123834f06aa0f2c00e8019041e038c32b88558842217c3dd8839054d201e42988550f761ef442f88070842195c0e04247848e04cc40f87ed91ba1fb26cec2c305963672438c8bf10e14bc61608294a5df007c967800125db4a943fe47b98f7220da975c8350f6700043da87b2a5d31214973d29f05294b96411845125c71ee443947cf92061f3a40dc81b04994b863d187a10d321a6c22e8259089a092443888bf10414b7e96d8450a5bb114429492db90d64b66481889c910723c444152d79d1e4b563468e0aa5a7156c68a52d1856e1ad2418c8310f5a227c29347e392021f8a967c1af03014b36385870925970c6c964d2bf0a4d228e45f88a2a58f237445052c584b2092a961c2c305214b06294831d257f228c45f884ea57b0b2c12652bb9206212240dc81b0f52212418e52b98232374295bc6770ce2158295ac315049a4a0442452b3863221243d4881b04954ac618f831aa55f0cb418d52ad865e0c6a3e5c9010f954aae46e884ca553120c953c00111064a9647887aaa54703c403280d6a5434a74242529f906a4a7645f8886a53712ec94cc48508a24a3444052978f421e742c1873aa52b096412452938f461e8434c5291905e1ea440d824899db1e8c3ce8ced19e61afc242528f80ca0052946c90310d54a2e4788830a513161429e5287858649f4942c24d250720bc940c903103549fe25d8450a4fb0b0c14a527b8586093293cc21b05b949de28282f90ddd) (ReplayFast.packedGroup 6 0x8440948033005e038c072820f015a006c00c801d005a005c3f488590c9607fc0c281870316153c6018be5175e2f4c97e8bfb0f2a1d843158b4517fa19fc2c9934117fe0dcc3c2891b0f8a217447984210e920efc382931b17354d062d985ad17ee15345fc4bfd8c561e542878bfd0d821e1c993c91b0f8a238c3774b45838a3d5a2a7c50d208e13ac27886a70a9d21661a682a30846084442c866303ee073a42cc02f0ff60a8c2048405081a00cc9ab802d084e0d341088129015a005c0ff8185030e1fa434b83ac8fd3086410d828a875b2d1439e434d85461034204840507fe10ac1f287fb042207f4019802f0062038c107801b00321fa45c18b3d172a2e045bf8b7b0f2a0f0405981b9170e200c402864b0a1a1f143dd885910be10841b9834d17220eb42db87610eba19fc5c6861317251fa6151840d080a0ffc215842307ca1fec0fe8033005e038c107801b00321fa4993932f9692300c5f28bd30f2a0f040dc8803100a1f143dd885910be10841b9834d17fe0eb43b0875d17f6300438c86130efd4c9e1a086970dfe1cf25f6c697181e02cc5dd47e985461034204840507fe10ac3fd8211025200cc01780e3041e0374056801b0032007400b87e925fa192c2868e1f03fe16ac22985910cfe042c5f652fda70e300a403c487100d411e22180149c3f1a5c3a04bed97da2fc60338f5697db06a4308880781463d5a3f4c20f26a20abc9a6934f0f530db440342a38ff608440948033005e00c407180ad0036006400e80172666081433486410c8e192c32682a3030a061c0c487a90fd22e545c68b810ec242323f4c3db08820f6c13f833c8f531ea44ae895f00291ea63d4820f0fd24d5c9c293828fd3083c34b87e905fe4d3c157833526a20da410d873b168b1a1c00a47e98882070c7ab42a3825202b410882050c9a191c32086690cc618943fd81fd005e00c4072820f003600645a282a3167a2e545c68b8b0f2a18042a681bb1712200c40287c50f7622dc46186610ace16642ed8b910ec21d6c38d8b8117260f443bf42a3825202b410882050c9a1fec019802f05461ea63ca8bef0d2e300a151ce1f002e007400c801b01c600bc09481fd0ff62d1406e80ad266608441028669265e3d44326864b0c4a0754151834902661fa43d48849063e006c00c83191ea90a8e997820f208e0bfc9a9934d17da4d441e581b91006201440487c50f761efc48d885f107a2fc4151504781ba4cbc7a880ad08820eec7a78f55271a083c9a9934d26a206e41f9834d2659387e00c801b005e00cc09481fd0ff62d1460f80ad0422081432686410c4a083c70f4f5180ce028270fc69716922fec6018be50c020fb43b081bb0f0a4d844014c1f87a20ec25f8c3f325fe1084164837317752fb65cb80b3173d2d1609480ad0422081432686470c8218943fd81fd006600bc01880e301ca083c00d8019003a005c9c48bef168a2df459e8b91171a2e2c1e38e1e968b00bc3fd8129015a0844102864d002e007400c801b01ca038c018803303fa4e245f786470c8219a43129333041e03749bf938117da2d125f7c7950f32307a5f6c12903aa00bc00d801d06920da409987e90f522124139904720aa41145e6c3a706392d165e7932707762f341f08bed066a2f8c5ef8b4517c20fb47a84bed968e2fb45e88bf117de0de41f992fc979f002c0509340979b2f345a18bcb179e387e30081b90b32387a9c7c7c311994e0600b801d0032006c06e80ad02524ccc10882050cd24dfc3209380a71b09cc16e5389825202b410882050c9a191c32086690cc61894107938916fa2cf45ca8b8d17160f1c0dc87950c02200c402854d0f8a1eec5c488b71186159c2ed87610eb62e045c983d727171c5c3bf5389815a0844102864d0c9619a4999820f01ba4dfc34b935718064e149c3c79527054e161278368a7072f4c5e2833517c94e060d4800d00ce36047a78305056211029bfc21103364df418283d308814df60508d8104323d3a3fdc211025202b401687fb084a0814332816aa5774aec3f4537b8e964de63de88f6a6bf06ec70fc661100a244446147fb842205a22a6c5fb0a99091e99681b883fb04a4019802f0062038c072820f015a006c00e817303ae091c0fe8425085a10dc9998e1f16762d6c1c4838307222d845b18b750f320cd40be87fb0f521fa409a81cf266b17e430a861b16e22db42a6c6270a990cd61f383349c3f10dc094802d2669105e3cc8337268a214a0fec24703ae05cc017803101c6039400d8019003a00b470f81fd16762d6c109935f0846105c0e7861b0c3e18845b68b6916ee412411a8b5d079a20fa2a7c6950dc1126e109861f013e074220bd35f0846075c017802d0032006c10780e501c605cc1238e1f03fa2cec1098b61039e17e430a861b0c3e18845b88b6d16d22ddc20b87970e264de43af8771122624543de87bf1152223c2a785d5093515362ca85230cc21534453c8c31222229a9bcc3e516ca05f41fd84010ff62d8c5bc87a906da1e543f48421026a21942ca863111931f044648660a6ef0ff49bb8b64882f180c9af83e503fa00b400c820f01ca00bc01981d7048e387c0948417077a2d940be840107fa1fec5bc8c8b0f5202cc3f481350b2a18c433088c111861f143dd891b11161e1424d85d90f614dde1f2840308162d8c5bc93758f2a)) (q (ReplayFast.packedGroup 6 0x4dd45f34bbf85fe1fa4094896b178e1b6c5d8cbcb02622f045d4c40318e91b6e286864308a6164427887030db61a2a48dc0af0252083c056880712ca2ea4286891b0b2619b42d585b70b622edc5dd8bb50f320de4386854d268e2ee43018bb1090e12bc045809f26ae09045cbc18f2219246e28680af03c2077c107869717761e641bc8887176e04c43fd8b9712361e7c5de8bad87924d2a48dc213123619fa5cbc6150c362ee42a68bb4923716641bc87990c7a19245dc8bbf0ace2eb45d58305172e0f143d6c42126f621822b3c3790f32159a2a7c017005a007400d80e501c600bc01981bb034e05a410780ad16c2246c15c82ff26ee31d45b1933f034e084c0dd802f01c6083c00d801d0f320de419a854f16ca02f41ea87d108821eb43cf87eb16ee04d41e4870b0b32105a63ac2ff049e0b722a7c3790f32084c19a8b6507aa11043ce879f0f462de45bb8b7307e60f2435f854f2601246e5b08959042604a410780ad100e322c48d85930cda16ac2db85b126d62dbc5ba8b6d16ee1e641bc870d0a9a0f8c9a38b71039e180c0c7819326ae2da248dcb6126b61434109888716de31d434b8b750f32246a63ac88716de1a5c5ba8799266a30fe28682130cfe19243a0449b89362da248dc91b266a19fa48dc3790f32189431e864916e22de41fb891b17562d942b3c3bd0ec2159a5d5c21307aa0fec220491b87ee0de43cc8305061a2d745b983c50d824d92443c50d08a611e20b4c21302d10abe15785ee834f06ec0fe8033005e00c4071820f003600640d3836b1756246c5c18c75187e0e2c1c981df1976221c663491b86d60e241c78391178a2d9c5a4891b17fd2eae0d38435084a0dac0dd81fd005e00c4071820f015a006c00c802d175635dc5ad895d167a02bc0ef8b7b171e091c1e38b7d0702095416e4b8f8f321e6c5c88691171d35de21b8cc382524c925e7c435084a49e25d5c1a706d606ec0fe802f01c6006c00c801d07120e0c1c78391175602b421a842505ba09bc8244bab841e1fec5d580af07de2cec5b0888716e92eae5af8b4117522eec48dc1df110f0f1c3cc8246869b02cc0588b5e834f06ec0fe8129006600bc01880e5041e006c00c802d034e0d345c18c75187e4c4c0f085930b6a16ec6618cc70c0e1e649af434d834e06ec0fe8129005e00c4071820f01ba006c00c802d02de2d6c05780b116f60d347ab47a987fa11021a6c017003600b4094816f16b62e1c81e850d00ce028c3d48b7d069a10a421583fd080606945bf863d0c2204c433f85ab17150d3600b8f5107b20bf403380a3110e36040d2834d03411ea659e801b0032007448d83fd08062e043d48b7e9237005c7a882fd00ce028c5c38887034a068431e834d8c22121c08585ec834f06ec0fe8129006600bc071820f01ba02b400d8019003a0d345d581a716ce2d2405781df03c202c45d78bf5179e35ec6bc8d771236108c997491b85fe246c6bf844117360f4c6dec2dd049e4e0a5e7c01b003a005c7a88bcf263a4bf25e7cb490036006400e8dbd179e4e145e28be50f522f4a6bfc91b1afe2e6a3dac0670029069e5d580dd0036006400b87b5034e4c747ab534d90d6113a98ec4231ea208d419e50478c7a19fa7adc5b10ab5201e403934e9b7b0c146de41a78f6a2eac06e801b0032007400b8f5b060a069a7adcdbd034f3d447ab41a5834e002c0d24dbd846a0f646de4f538c7619fa6c0c6690cd611025f8c617095d2fb631e850d085610a430884870cfe11bc2754bcf860a006c00e83d3271a36f23dac0dd0f6a005c00e801900362f3c00d8019263a3d5a443c01b26f9201e05980b119151ed600b834d175606ec0fe802f01c6083c00d8019003a00b49b184270fd2201c15c83fd034a06842df806700de36047a98f5b052e0a4441a87b5110e4d34242480797e2109c3f480dd015a068c0d0840117da1434823863d100e13aa5f6cbed0f2a4d4a9b1c017175606ec00d8019003a4d8a9bec3d31b923714220536397e203740d0937d07a60c146de82b31af635dc2204dbd9b7e36f422053578a26411c31e9351890e13aa97ec40b07fa100c97e534f96d602bc5d9534d81624ddc5b0534190be1082997c40b07fa100c99792fc906f20dc971844c97fb04c45eb4bed87ca083c9a6934f078e06e440287bb10be10841bc8bec92370bfc1e581b910061f1448d82e30d7a1b7497f8c02975707f442cc01b20791fee5b180af17550d36094802d26710abe2f985368547095c14541bb83fa04a4019802f0062038c072820f015a006c00c801d005a005c10887fb05460dac2129333040a189432086470c9619340dd8189030a061c1578b95171a2e043ca83ed0ec20d341c08b7d077a159e3c2854fa6c610821a6cb950f2a2dfc19a8b7d071a1d02157c435084a083c056838907060e4497e8bef055e0d3493c8014869b199c332844308f10abe107934f26a20cd415741bb825202b41088425040a193432386410cc6189421c842d041e0d3459e8b95171a2e2c3ca86010a9a06ec5c48803100a1f143dd88b7118619842b385990bb62e443ad938b17250d3609480ad04221094102864d0c8e0e0c1c8874085471fec1088129005e00c40568017054610241a6854f12ba257c5bd80b3170e192c0ff8185030e00522a7c34d05461034204840507fe10ac21383e50ff6) (q (ReplayFast.packedGroup 6 0x83c056838907060e441a68bcf0936077c0f080b1031a25dc5e28bff0f324e0c0c883ad17ee167c3868417079230043108334875b186c19ac42d107506365e78129075a063419a8391070610d4212854f05c50cd62d586da831b2f3c1c88383071210d4216842506d625ec5e38bd7181e30243cc859f0e1a0cd420b8be7078a06345cf454f8dba1d021d6cbcf07220e0c1c4842d025216c42a787fb0db6260c5ed8bcb18321e6419a83ad17d11fee5e7839107060e24216897b178e2f5c6078799066a0eb45f3454f8b62186c5e7839107060e2421c842d042604c45eb896f17822f7c28687a90cfe2f743248be30ace0eb45e8449b815a2f3c1c88383071210d4216842506d6083c4ad8b6116c62dd43cc83351c86126c5b6859f0e1a105c1e28b5d031b0b7413782b7011200540c6910c8937256c0568bcf091310b41d6c61b0426073c0c8c191031a00521a6c383055e0d343fd934f075a02bc0988baf176e16ac44343ad855e0d349a783830ff60e441c48439085a0dac1078b6716c22dd43cc83351c860eb45b6859f0e1a105c1e28b5d091216ac5b7854d268e2dc430181950935122628688870f522dbc2a68b70875b0d349a78383072210e430d85b1110e30fa157c21302520e3c1c283ad055e32f40988cc50b5e05aa1d6c38f042604a499542af8426330a0b4c1a7037600cc017803101c6039410780dd015a006c00c801d005a005c1d6816916b62e0c05781df01622dec5c3854f055e25746bd8dbf056608f2157c3db12be25741098b8f17262e2448d86650cda16ac5c581310a9a2dfc5c68403175a110417e8b4504260abc0e88489090e02925c9c3db0a1a2574109861b0b6219fc3218b8b02622dfc201844105fa08f4824454f82522df42a787930f3e1e8466493591721153e5be8b830a1a084c0948b8f0a9e2e2448d85930cca16ac2db8b8b172204c42a683790e1a2dfc5c69347080618143018b93170a0f8c243844109de0b441b4491b971214343d48887171a15345c5454f970616c45c1850d12ba084c30d867f0c862e2c0988b7f0806153c22082fd26dd201e03380a48a9f25749b843ad834e084c0dd81fd006600bc07180e5041e0374056801b00320074016801702d20eb44bb8b6712ea02bc0ef81e101622ebc5fa82ff0a9e0f6c6e48441100e102c1fe84030b2619b46018be517a604c45fc85a917ee2f545fd8bad12362d160c98014923719b441fc3db1077084c0e7480787b60bfc109844108160ff42018c0317ca2f4c0988bf90c86201c5ff883f17ee167c5ea8bfb10761ea241fc3db0426186c33f81cf03a6142c033883f0149201e5f28213100e2fdc81e8b450cfe20ee2858bf310762e6c41fc235209120ee1df883e900f0f6c38d83408a9f0bfc1098bc525fa153c22087930f3e1e84600935917fd153e97e82ff07aa0f8c60087971b790eb600b802d003a006400d80e501c600bc01981bb034e05a410981290a9e0f6c41d83ad0cca19b433b85ab0b6e16c440382ff0882102c2018740900f02bc094820f100e259c4b28bb717762ed43cc854d17622ee21d6c0b103c2077c10780ad123637241d648538f4231d21d6c2ff0fd20f6c10981290882102c1fe84030d2e2fbc42986db18262f9c5eb8c0f06e60eb4604859f17aa303430a863b0cfe144c60286030cc24dec462485387b6084c17f844108160ff4201869717de2efc28687a910a62ef460c8c1b17d2305460b859f17a92ef60988bd90a9a2f72429c3db0426186c0e781d300ce214c0d5491b83c202bc094820f100e259c4b28887176e246c5da859517da1e4c3cf87a1177a2eec3848605114f1984453855097db14343d48bb90a9a1e6434b8bba90770f6c109820f015a20ec17f8ba917da19dc2d585b717f92fb65d4895917da2dac36d869718ea0bfc1ed821317fb1104205874097db2ea45b18bed0f261e743d18b7916e618d41f986bf264e4bfa5f6cba905fe25641ed821308820f9420583fd16f22d9431a8bfd0d2e2dd41d68b6d0b3e2fb45ea8b710c2a3d4a5eac7950bf61d843308bd50f090eb61ed82130c36073c0e98067075a14b42ac4bfd87b6084c17f844108162ea470f4bed8c6a1e54289851916d22dcc30186bf17c3198497f8bd5a6c2230241dc95912b6083c403883b0cca19b42d585b70b622dbc5ba8b6d0f3215345b88bb1975a00540c98489055d2eb61ed8213031e073a41dc50d12b2256c4438b6f0d2e2dd43cc891b16da15345b887a9085620ec9b68b5c92370f6c109861b039e074c033801510a7042c2ac47a984262f822a7c017005a007400d80e501c600bc01981bb034e05a40fe820f015a153c0ef81e10162246c5d685930cee16ac2db85b117622efc5d482ff0426214c5ed8c19182a0db43cc870d066a105c5f483bb0f51214e17f821302622f7c5ec879906f2214c386854d08824d1c5ee860317da2f525dfcc0b17522ff25d6c2ff0fd204a45df8bad0a1a1a5c36d8ba918211b6e32184530db6322e22385909823084c6088bdb18321e6419a8be907aa0ff463a8440982304c45ef8853182231d63ce87409823084c220840b07fa2f8c5e8856717ba2f8630a904690a70de43cc83bb07c610845f0885f0e161eec4298336975b0bfc1098ba917ae0db463a8697181e1e6419a8be707aa11043cf8bad182131d620583fd1826) (ReplayFast.packedGroup 6 0xf3c0e045678e16159a5a2ce6f1c7a10e42158de706d22d125c4c66101d61efc46347dd970a23023dfc7bf0fb92e1e4718b85923a20325c1c15f14ca07025c0c525257e0c625bfc06700612df63d0879d087210ac1b486ff0b1e1cea5bdc5d30a9d08fe10c823e96eb19843a6937911892dbe3d187a10cf619dc23c869896cf1c2c95c4b638f461e8413e869a968b0d4c20c4b318f861f8241cc7a10f3e19dc33887210e4e1c042ac43cd85ea0f3415386f125ea20e2430c067039d1ef621088610f7a23dc3a64a958f264d0a4c1c67b087e10f402b81048f831e8c3d082730d3508de11b87c10f3e1e8c35d87a1130608d434d42378f8208dc3cf879d152a1e8469e8d3f1a0e2cc43858983093608fc1398eaf1cb61e7421e842b05be38f41618ce493071e7c3d189830d752cc63d187a10f3e1c8434086b294cb201448887f28f831e843ce8d3d0f3e34fc3e0870b14ca341a3e0c79f0f461aec038879d1a761e4c33d8669087a10ac359849b0d4a2d1463080931662083c17d85090de223b43e087df01d602b417184ef19ca02cc69b4b458f3a1e7c69f87930ce219a4219842b041618341e78775122e1f0440581bf02e60ed42f98d2302f234e2593c7bf11d129963cf87a30d760acc21c84330e0a0d1a11bc79f0f461aec3d0879d1a7a34fc3c98677087e10e4219823701323184012817114ca301c68385a706fe1fec3828029068d29963d0879d1a7a0de43cf8d3f0e161e4c33b843f087208dc04c8c6102e21fec2d38c06846f1e843ce8d3d0f3e34fc3c986770ce210fc21c84331306009c11b8d0702e2074c3858379180e31842d387fa930710f421982b692f71e8c3d0869b00b21a624bbc7a10f3a1cf24b7c8fb10f723ac43d491b8232044c627482d8f8620b2472c06f002922863a687050ac114b617d850901dd10663ce87a11a3619dc338852d0832167c2ac8d14910f0bec28486f08acf0f243ba44198a5a1e8c3cf85670d661ad43ce8671087e10cc443841918a2027c0e944198f3a1e8468d87a31a321e7c68e87930cee10fc21c860d079e1dd43fd890f08320df41bf87bb197e2f8c47281710de201642828d10910f1e743d08d1b0f3e347433b86710e0a1c2496947fb879e18343a6877511ea1ea6488890e8a5b1e8c3cf85670d661ad43ce87a11a36346468e87930ce210fc2198887197e0df417c891b0a5a1d3447a88f70f761ef448788e70de219542848775164e0f3c04b87a88a5b228410e87a30f3e159c35986b50f3a1e8468d8a6314ca19dc21f84390b32167c2d185a71a2e34546888be30a5a05c40288015011a1fea450c91b0f3a1e8c68c8887197e0be43d08d1b06fa1e4c33b843f087222843a6865b0b4e1bc45f188e702e21ef4016882704d5246e3cf879d0f42346c3838d1c91431e743d18d1905f21e8468d837d0f3e159c35986b50f2619ec21f843d11ee23ec3de87bf11ce20a4378826b0a1200b459380970209221e3d1879f0ace1ad43ce87a11a3634745318a65087210cc21586db263633fc385890112351b6e380868a8acf10cc2b384390f421a043cf8887067a1c822b3c79d0f42346c3cf8d1d0e0e159c10e879d0f4634643cf8d1d0f2601c41598cd305ea0f341538839107a1eec3df88e5122a1dd432a86f08acf159c35286810f3a1e843d18d190f3e34743c9867b0ce210fc21981d318a218341e78775121e1eec47286db0e3e2fc435d8d13046a140465f82f90de11b6e21984390681159e340879d0f42346c3cf8d1d0ce210fc2198cff0e421c2c4508dd11b1a074c2b38c510db606bc6fb491b8762343a480ceb31cb60e9c73748a180e21e743d08d1b0f4634643cf8d1d0f2619dc3388887043a0acc66982f5079a0a9c41e85610f7e345448a87090c0a1dd2443c79d0f42346c3cf8d1d087210cc1a38cff0e1638646e8832b1cdd208e97d88f48ff71e7c3d1867b0ce210f421982b70d6a1aec35284ae8acf1e742198671087e074c6288d8d1ba206bc2b38df68f8f19c421f843303a51ea60e98c508db71e7433b843f087210cc083834102da374467f811117c5159e3ce8a6314ca19c421f84331ba2074c6288567002a1b6c3ce8677087e10e495b80271a2a05c40898be28db7396c6c6879d087a10cc3d48e188acf36343ce8a630cf610fc21e84330db601ac080856704aa2c9c1388073056e334a3d4c2b7053e334a36dce3d0f3a10f4215806b1cb636d416e82c119c1159e6da879d0cf610fc21e8d6f0206037c593454f874e4b022a6c06b0355126e3d1879f0d461aca244c52908b7000445088dd0f5d105e0f681a2878b24043e343ad90464b8c227434d86a6206a19ac58502d10abe085806b00290a8e2e9852683fb1e74324867e83c30ffc0cd820283bf0fbc1b6842083771fa415141a7834e0f0c1df8c44834f31041e68c5a831b1e642cc86270cc105a6221845a81cb144c23c4031885619a4101402f806600bc01880e301ca083c056801b003a00b400b81fd0376069c0b4836b08720abc0c68b5b170625740ef81e101622e1c5c7850d066a2e2448d85930cda16ac2db8b8b172204c42a68b7f171a0e045be870d268e180c5c28487095e027c0458239172e4d5a19ac50d12be257421c82130c3616c433f87a90c92190c5c68b95171604c45bf838707022e445be856709122e020c6c2af06d6)))) (q (q (ReplayFast.packedGroup 6 0x1e846aa843d085610cc21c803102524cdc60e837f0b4e1e7c6ab83cf0c1a082c3c98159037a20143dd88f50e9519463d1879d0ca2189c6a48031025219dc33486291a8210ac21f862d196e081426c859101c616fc085806f035a06a421983b08ca31e7c3ce87a31aae1a84697875f0ca11a86219842b07611946071817308f61e7c3ce87a31aae0f3c30687a11aaa1e4c21c84330bba22dc3e2890d17621dc2071c03102521e8c3ce8669087e10ac1008cb701c6353c0bb8dff0f3e1e743d18d57086610ac3af8bb881c700c4094879d0f4619dc21f84390276038c3ce87a3085619a40188129087e080465b8671025a35243288d450a5617c2328c1131b7510660188129172d038e3ce87a3085619a40188129087e080465b817501c634ba09dc16d1839038e219842b076900c601887bb02761c143d1879d01c6063695b8d4482771e8c3ce80310f76243c3cf8d57079e18343c9877481c71e743d1890f0f3e355c1e7860d0f4235543c987090ee900c63ce87a304161e846aa87930cee19c43f988f5006230742d3837f02b6044c4508d44806319dc21f8439006205b2070c6ff0e3d00c609f879d0f421e8c33d843f087a00c459b810500a6015435040318f3a1e843d18d5501c635240708d090ca204ec1be8031199504ee3ce87a301c234240718d4911ea10e43ce87a10f4635542cc879308660d043828748806310fc21c867702e200b43ce87a10f4635542cc88c30fb21e7c6ab860d04162b0c562879300b2013c69985070cc2063407686331a9e02b465b813b0062067400a40e38f3a1e8c42f879f1aae0f3c10587a11aaa1e4c0a18145196e10641b983f108421e743d180e11a121e8433b843f087205c40718651166e014c3504651827e1e8c3ce82f705e6332c99d8cd881c71e8c3ce805500b22cdc17b8cca81c3217c40787f30f3e1e743d18d57079e082c09f87a11aaa1e4c33d843f087a0de40a48c1d104619442cc85a31a9234cc5cb8143028a32dc20c83f1084207ac0568101166e038c3d1879d0cee10e420882f701c2332c0f58059196e050c98940e38f3a1e8c3d08d551046168c69985991a9219443f98149183a0de442f880f0f3e355c1e7820b027e1e4c6be8143028a32dc20c83f1084207ac17b80e3199601646ad48238f3a1e8c3d08d5506f21e7c6ab870b152905261bc820b0b4e04440ad413f8f3e1e743d18d570f423554038813f183a08342d3837f029234245b38b7f16ce2d143ce87a3104632dc09f8c1d041a2b0c5628671087e10cc0e7817300ce06445e380151a5e24340c783eb0f8a353c406862d03cd2f1e3cf879d0f46355c3d08d550292342438583c9168a2b0c562879300ce064400a8d2f031e353c2ff875f0ee12d9e3cf879d0f46355c3d08d55029234243858b45104632dc09f8c1d06fe169c0388ac3158a1e4c096812b1a92106439b874911ea1eec4028bd118da2f1c033801502161c845b34bd1841a18340888b8a978f19c421f8433039d20a64758828970708345c14149829210e421987c106792f1608387b48feb23e43fa4b458f3a1e8c09f8c1d087210cc5e24823968a1e743d1813f183a2b0c56284390866208c00a8bc58052009419e8bc50e064a5c5b74bc58f421e7c33b867116ce156439348238f3a1e8c2158669087e2f140a48367040205cc3d08d55027e30741bf85a7041a01c43cf8d570f26246c0858c6d16ce18341e78705037e208c3a44bc58f3a1e8c09f8c1d0f421cf437f870316cf1e7c3ce87a31aae1e846aa86770ce210e421983410ab62d9a5bfcc6d0c1a04445c58a6502b52d1621f806516fd246e338843f086606140e741498f461e745618ac50f422f1c5a28bc5002a246c65b814702921d0248dc79d0f462d145e38ac515862f1400a813f183a246c38287a11aaa0dfc2d38793268a1e7c3ce87a31aae10cc5a28bc7158a2b0c5e28015020e19c421f81cf18da0f3c306813f183a042410680710cd220140df81770be2353a5e2c7a30f3e1e7421f843d085601940338bc505ba00c467c8cb7015e2cdc04380850d75246e3cf879d0f46355c3d08d550cee19c421f84390866042408383410ab6073c6848d4512361c2c6e84b45887210cc5a28341087210ac37f836912ed2d163d187a10f3e1e746848bd10f3e1e743d18d570f4235543858b4497972f2c41c4bd18dfe1c825e5c43908660cf25e3c7a30f4210f421c8029004a0a2c34d4b679a8a2d9c6844bc58f3e1e743d18d570ce219a4219842b00ca019c03483b50be636e4697875f1a9d2f062398698977f13945dec6a30dbd2ed635186e0975f19dc33d847890071e8c3d0869a827f2e5c401879d0f4204fc09e874090072ebc5cb812900e21e8c3ce8ac3158a10fc219842b002a0194033806910c200c46368cb7176a10640a28d490c66200c0ba8bb897770b2471d48038f3e1e743d18d57079e18341058433085606fc40187c5101a079c1f58bb9876a34ba5dac79f0f3a1e8c6ab83cf0c1a082c338866907e22ee40df88030f8a20340f3862d17692ee63ce87a30ce219a45db4857923a215a5dbc177176b17cc6a74bb18e0a1c2c1a08d08975f19dc21f8439004a05c2430c671087e10cc4304b97887e10e433b816c972b0dfc3a4815f172723f43fcc8cb0ff12e467258e89058638b25c7c06d00292e360a293129717) (q (ReplayFast.packedGroup 6 0xd4c6f44bd5849a2f4e3d9882097a30a7c1494bc780020a5494587aa978315ac5d84bb98ed24bcc2944bb7820e07b40aa4bb188a221ae000886b12061e9a5cbc90326992e2e0f680da91b7240c46d4b83a5ca09325bfc56308a12dbe3b0875f01c92d9e66a875d19ad195e32b8292965f1b143618030963f2c7c59780b516051f460eb80bd00024a943e84b4587be23da0e9c6790cda0f6c0e94b39860e040259bd283051d2b2e28e830f02052b162859350952b00940e6497b8a26184433f46ef8f361bba48dc51b0201243e38e86190efd23de10981d291430f3c3b947f1970a1fc2430c145070a073a42fc5ab0c86143433f48178d461b9a406c6910d26017a3eec4ff093d1a8633087dd03d5077e1e4879705d2077c350852c88c71674231480384160f040bc81bc8fc3166c096815a8f8f083c03a860b03811d3610583cb00e60702296c7970c0a1c4c3ba449b865a0ccc83b443f80024bb40be42e580d2122a0e7c5af02d903963e3849b01ca0194056879f0f3a2b245658031087e19c421982e5005a03c400a8b390e9a083c17d850901da31bc3eb81cf0322246c0c7891d02e634c465c8d53101a0fac31681e885cb14b421c84330f3a1e7c33b86710ac2351c3d08d590fc21c3417247e18f3a1e7c21f84390cee05c4610852d0ce215846a3849b15922b2c2198d6f1ba2044c0ac8c6f1bce2f140e7449b804a00a424d47c78f3e1e743e38c6f0e9b14b43cf879d0cee19c421c84330ac2351c6e4811d05cb0d04685418d856e0632072c2e501ca4a4c239849b8a5a1e7c3ce843f0cee19c421c8433068e05c445085611a1630846e881191a8d0b96072879f0f3a1e843d1843f0cf610f41728b391782040a172c0e505ca11cc172802701ba0a1402f42e5893600a41728dc88cab1c0c94b42e58f3e1e7403886551a6a10fc21c867702e23084296867110060b9232ac79d0f3e10fc21c867702e230843d08d590fc200c224dc79d0f3e10fc21c867702e2308429686710866074c43082e590be31ba072c79f0f3a10fc33d8677087a10e432a81031672205c0b88c2110c21d3494980e50f82126c17248619af6357c06f8d92902f1e7c3ce881718de19ec21e843f0caa040c4308b388fc3169c28482fb041e00ec07784690fc221a443f48618f3a1e7c21f84390cee05c4610852d0cf619c423c85611a6a351c01d81131abd205e3cf879d15922b2c40b8861002a026c04c890f19b5205e3cf879d102e34d433d843d087e19540818b39000a14b43cf879d15922b2c21f86770ce219a421c843302e2073c6108bc50216063c01d855b0b22354c6b68d470a46352a40bc655175d200e296879f0f3a2b24565843f0cee19c421c843302e2073c6108067002a042c7ad83411a8e0464685479382161ed23a6c52d0f3e1e7421f8671087210cc0e9834718de044468546558f3e1e743d08d592526205c94988f70caa1e743cf897b11d223ac47d87a11ab21e4c4018ccd00b20a1461085a711421d324bdc0310f261bc2401c2591005243e3cf87a3052e1aea32ac02d0a5a1e7c3ce87a11ab200c421f867b0cee19c421e865b0caa14242808b391a7e040402b8055012e02540388ccd1842336c637837d07962e0c42fc11310bd23de018879f0f3a0be417d8ccd00ae2ce2172c67b0cd210f421582e4914314b43cf879d0f42356433b8671087210cc1a385611a161c346a3485f8ac2351a172c4f105ca1e7c3ce8d43006233f4361879f0f3a350c3d18cfd0dca02cc6d9483991da1f7e46587de90470bec28480ea8a5b1c143cf879d0f4235643d18793252614b44118c2106fe169c3a688f711f2239c41c89830d3520e6018879f0f3a1e4c4438b38904725ec411452d90461e7c3ce852d12f63082296c071104600b4382879f0f3a1e846ac80310f2608341bf85a70e9a23dc47c87db107214b459c48398f42208c94987a300ae1a6a411d2930f3e1e743d08d590e0a10fc21c867702e230841bf87930b4e1d3447b88f911ce2dbc401882308a6350c01884fb10721e7c3ce8793087210cc19e823519b60bd437848238f421e7437f873a902f0df41bf8ccd00b230823f9c60d17161fcc3ba480b841a0dfc2d3815b17261d32402c60d079e1dd40de87f3922e1f16465880a8f871bfc34546a18f52217a09dc13b18d631740bd8c3c827704ec65381771a591946221868a8833110c0848701251108de3e18816831b12bc35d413fa5ee1bc209dc17902ea32d2071c3ab052500c63d1879d0ce210fc219813f0062074c6364031827e1e743d1867b087e10f421c8433085600c4094813b020a4cdc59b8c1d01c608dc03a8d5b02b235ea071c79d0f421e8c6aa867b027e038c3cf8d57031a1c245f88d44831b1e743d087a31aaa10f42158433087200c4094813b266e30741bf85a70f3e355c3c987fa82771e7c3ce87a31aae1e846aa8793083230742d3837f02761c143fd413b8f3a1e8c016818d01c600c4094879d0f4619c4334843f085604ec0b98201176e32da09dc79d0f421e8c6aa879f1aae00c409483cf0c1a19dc21f84390275038e01881290f3e1e743d18d57079e18343d08d550cee10fc21c80e302e61a8401686511a8a04ee09d859f04160dfc089815f14ca06f2328c0e30f461e743288d4f0bd619dc33885588f771a9434546a19ace1e8c3ce80e302e6) (ReplayFast.packedGroup 6 0x6363d1879f0cf619c421e8433031936b63528069095212326d2c6a50f461e843cf867b0cee10f421986990d6a1acc34d847909520a1415b4d93874e301a5dac7a30f3a2ed26c6c60f0be536062d686989aff10241014d7d80b20e3c0b84d7b9b46369433f486b90d611326bcc45d0d3935de18081049adf0ae460c4d6d897612026b3c4bb1761357e11e823f052e0c7c6874d5b8c9213a26acc1551aaf05342d781709aab1ea49a04d53851a0c6a6a7c5bf035a06a26a6cc6f1a65352e9758292810306bc0408d498f9a1eaa6a3c0b301d93516160881a9a8708643454ca7852e329a3c9c4470f250abe22382ae9a830f6417e84409a7f4bac1484d3d865e314269dc5b502d934e618f823e9a6f4de43a44d358a1e115a699c27304a534c6371830f01ad34be1418339047d34b641a884f1689348e014928e9a3b0a14239869c9a37158c6354d19874a300a68bc0250201345695587ae81573bec00d9048814f02ac00180a69a2700940304d1188d6115a687c2931a17213418d4d098222057a43dc46910f6230a683c0110d1533fe011905a99fb09ec1294cf984f60d6c12a4ceb80361eba672c48519c34c442934cdb80363c0a168c2d104ef09dc1294cd9a29e151481e4cd78346084c0e2867e99a715142924c0f8baa303a3eac7d51069333622d852499970b241484cc9803a1eca663c8150841331625881d501b5330e160824c997f4a141484cbd912e230a65dc397034132e600e8f06996f0cb418c4cb585820a42653c259047931d6138823898df1ecc15c8835052131b696d852498d7056400d8c61826e31763f687ae98a31ecc4278318989f1edc4448480988b006c3db4c4183da034a61fc31902321492610c5170205307631083e311ed306e00d87b298330d2412b4c17890a30562b18c13896205a2608c5d508ae11642588563181f121498888d8981b0b641294c0b8a8a0cbc5c04bf785720a425f6c5d511b20e9444f92c125160d2414a82b904ad2e5e13a8252972b096415c8252968b0e9448ec31b0526244618f829704812376221821911b9240e0358107002923e65cb87a6822f047c08b8319257604da478c443178923ae2ea83a5090a0c74428888891bb00a45e248d98baa14a246bc4bd08a123561f99366848f082c12347f384161fca3fdc7970ff5234e3cc8b9491971af45fb4805841620121e6c797079922fe105930a917b01bc5f6480b8f32202a231c4ff08c51f8610687e08fbb180c3ee48a18f2e22822b3c7990acd21a61c193848e971e643a547478f321d1a0dfc20b037d06f610581bc8373082c0dc41c1841607023c2c7950f091e1e3ca87868f071e543c140e9841e03a23a4c7990e911dbe3cb876e81df083c07740eb841e03aa376c79b0dd91bae3cd86ea8de31e6c378415f841a057a0adc20d02b50576106815c8ee31e5c3b847758f2e1dd23b6c7970ed91dce3cb8772908b21a4422484190d22102459c8cb117921f646588b290b7232c43e4815919620523dbc85b0f6d214642d8850900322fc40047ef917e1fba3f3c8bf0fcd233e47588ce912f23ac44b488f91d6223a421c8eb108520f6475883c918f23e446348af91f222ba454c8f9115121e647c8878919b244446648b9922222e2445c911111522de48e88b68fff23743ff47e591ba1f923e6c8f10f991f2648187c88d1f236434748d191ae1a3a467c8d50d1d2336468868e918f234c34748c5919e1a3a330c8cd0cc1230e463866091832314330486591861982431c8c10cc1108643284208f4b218c21040018f4a00023dbc7b700011e9e3d3800083cb08240f241e78412079a0f4c20903d1078e10481e281db083c07641eb841207aa54ac2131529026604c8b44958b18f4562490f8f3e243a59cc2171671246e10b891a839f08540e742e5888a0b92296c3c90a59208e10788229007180440148878f36221a0f0c21103c1041610b810481ff085c07f4103842e040a080c2170201073610981cc8397084c0e541d184260742246c445091908161088204840308441004539888e14e229bc4470a6d14d6223853498131e6c93b44598886116222bc44308ad14ee223853a8a7b111c29e4491888a12420b8c21502e105ae10a816a82db08540b642538436094a245c4450915123e222848e84ab086c12a42578436095a128c21b04a108f610c823c8473086411c423b843208ea120c219048107fe10881fe8407084410147918f3a1e423bfc79f0efd2b2e10b8aca90c308544304bad8c2a2eb2413c8f9104d301e18e884d0525219e2108661271e219a42ec85d08413016210886910cd300e18e8295109b4c5c4264c0183da03525ffc4e502d12ff603280f101492fee08381ed0a992e2e0358b8a89e71214988852889db0b2c16491bc85cf13cc33384ec85c30b8421382e697f30d2418e48e98a12198446388eb11d2221a5b1c7a30f4219ec33b869916c611e25fbcbe3097636b23d7c7af00012fd60a68737029d2fce06f80ba97e3175c29347d5917e1f525f7c5d70a512f5e5eb8e3e8f571eac00048b1912e23ac4584bed8bd612425f2c70919d5241e46e890697c72f945f18ea097772eec16082cb1cb12eee5dd8e2297d311445f3d28d105d2f9625f84c31d392f8e25e8ea680631e8c3cf80311a9a1d746934bdf8ba62f76953848497b317642424bd79ce6))) (q (ReplayFast.packedGroup 6 0x4cae105820f00f94c9e0c593258c2a074298ec14b0c8e0802689c1011a26040a98dc09f1ca14c5e1b38e40a62311642868168a6170f6419e52fd87c20bf415b479d8f3a0a5297bcbef0bae4cc297ac48f0a161242979c4a10f3d4bb625f8bdc882f00140018416a5cf111408588bd0bd64b8e340853ca5c31c7c1c68724a5af1a9c248528f804a4a3a96ac00501454b4e10b82130052028a968c211042a163c0a752cd8ad60d4c96052c988ba096434f52bf842e084406a52b9842e084426c80d4a56f0cac18d52a58e9e1c82950c63907f207a294bc74f0d3d4a4e3e487a6a5130e1412a4e5b8a22396a942c3890702095293cc0290566090293bc06b03da2fec0839239834248c630a88f6a08f11cc22b503b897a2ec2802c381047d400e030805b0b56146c2204f5b85f614243774f538d0e1c7c39183dd07120ee24ecc38107122762759c443088a14342754eaf8a06180c4604eab86fe1d22753c64d04093a862d885a908b13a7615882ab0771243e1ee890e9d2f01b426c848c9d1f05a439c86e49d131ea44124e858d4e137c2464e7d86c2095a73cc56b0a4939ce28d81029cdf09c40138d33047e10ac736c25508060e040184e639cc639b425f84c3245939b691c84bd246139a6206864d0405398e80490030976401272dc3010192040272cc3030d69395622b816912f718ec4bd4ce58ba63392728c61f11ed392e30d88f68503009c140823e9c87037c0224e4185b2095a71fc23d07b208fa71ec58f02a138ee13982549c6f174c2944c75804e31d2716c6490f21388e1c7814c9c3f056402344f38ba613ca70cc63d0c8614f26ffc27d04a525ee2d5897a9bef12fc2424de9880a052c32382049bcf192c32686e69bc70c141e983b888a7114c39d4dd1842e0854013827100b537262b592dc9b7f0ec40d04dbd8d6a1adc1ee861d0efd36ee32381fe9b6b190c2204db386a6232a6cec06501e200943d080a31af70f7c41d4d518dbe03243704d418212161c69cc7030a71099e4168c0506a2099a67dc1110b36056a67bc14102d933d61bc870b0e910bd617a86ee99e716ec1c9817099e316ac2dc815099df16ec0b64ced804a23da674c58f02d1339e3798cd719bf102c36f4cd78de61b8a659c6110c2e14ea62dc6a3095a300637986b697fb09ec1ae8254806300c46a04bab8062335a4bdc03112f5217e018885e8cff00c45d54441806219fa1dcc03108810ede1d383ab20750d161db842307710d0e1a2842d06852f962df84b10921214e4298cb297c705dc62d428f994e0a3a5ebcd1506392f2e67587ed02652efe6128c8502f231e25dac0f100b920260df88230f7e20225d7c2b918052e461bf85a70e962df63778b2711f52dbe012879296c70eac14a4b2f82b22faa4c1c353063125de41d80a2920301ac60048539a5605d463447d5874e300a3e0c5850a791e8e2ec83ab25d11e860128bfc8f3f01bc2f5848e8f3b1f5405e4669897a4c12215c027085510f69738480885709c411e403180620ae421e842b0cd22d8c16f879d09622d8c73c92e11c5919a633487c125ae19a43e08bca8f3b1e8c3ce8bbc8e6f2144957467784b234e2338c6a30d1519a601887a30f3a10f421582df177e0b720c6c1d70179039626c8dac806300c435280e5031a110c3d1879f0d161acc2548db48cab289c35f8a2088f3051c10040319d2e2ed40188e8888731ea44324433910e20e44114031885610cc21c843d08f2390472883b101ca06343d0879f0f3a19c4334865512ee1cec2f68e550692158c2e98031258214a4452885106320c7c39b8cf30ced1cde36088528cf74a8441a4479831a19c433486550bda11e473e46778e42240223cc0e5031a25dc3ce87a10e76158c1a48655176a1e8c3cf84791d5639a41d38c03180e0c745978297109e1aec94e931488f3174c2a78e6d0a52227c4418485165e33b2072c4790f461e7c34086b50d6619ec33880e5095e0acc96a40e5831a1cdc12980e51aa21e8c3cf86810d6619ec33b86710cd212a44c18d7b0592392a39bc0e5176a2e4223cc6ff1d1d039607286ff1d1e1f0496a40e5831a1e843ce86770ce211e40728cfb0caa1bfc747855717c911e63cf87a30d021acc0c6847906922df439b865502d23a5c7168e631d0a3a3c5d7848717c62dbc40d4baf9d0a19c43348e7d0bda174c5f148538eba33c223cc18d08f2163c42944799aa21e7c3d186810d6606343d0879d0caa1bfc3a08cdf1b3a2f5c23c8cf719ea2ebc731447997ae1e8c3d0879f0d7e339c23c8ce899cf1afc3d086710cd21d6c3838cef19ce369624385ec9b3b39bc6f383531c792ebe3ad8baf1bc60d4c71b4cdf8f461e8466f86bf08f233724c1c06d09b2035c4c184569aa32ed47444cf38f421e740728d510e161c24964831897c71e843cf879d19e633bc6788baf8eba4b3223cc4530d3106366d284790319232e5e9824a88f3232c5da8da51d422d8c71d84791b661e843d186990cf619a427492a3175d11e65f1847891973694465818c977700643db447997764b820c6c7a10f461a6c34c867b0cee11e4142818c91971e843d1869b0d32369433d8bb50cd213a45d78285254636ec6ce88cb1cf136ee5b18e2c97cf2f9c14848cb8f421e8c34d843d0872090c970828b2546232a6dcc0190f6536d63d1879f087a10cc10c868525a1) (q (ReplayFast.packedGroup 6 0x6d25dfc38320092ed60128bc496eb0ddc67d4b67804a2ed2402c7971009069e2d381a696571a949794ae98b4e3aaa3e0c1090f8126a63518cd691f70e1467b48e98d46339a45ec4471179228630688a090d3100c43448a9880a4c72443c3df2635214e03692b8907b103475348299ba239ba3fdc39319dd1dbe2dc8d7c8133186c04c476d8b7e158c29e471d802a0174083870f871e05b2383c51102011826379869a8bef0cec11d45f58d1a09ac2e8c46910b620aa2e4c4c305962e0a2a8c427086a0da2075c50901d620e49a844398bee198c2fa43ed86ce095a1e6c5a30e950e76309877e868f0bf416e42f3841a0ddc9a041b780520acc11e41b58d861bba0d9c435085e0cf20d8c63f0f21069e1bf874a827f1a8c0da413b9962085c1088207042608541a38705079a069c3878799073a04fc5398a71193e2fac59588290b4e04ec31c81b307960f1c0db81b1079e33546828d2b0e3a1ac46928d211d5e0a9645485508367069c108813f193e084c658834714e629c4414813b07f20f34387821517d60dfc2d3821716561e6438282070366335417987bc8367069c09f82071962084464f821716560e7410a8beb079a1c3c3cc837f04260d1c5398a71105204ec1fc85a70366349c31c87050d5a1abc4298d210c1a1dd42818438827f0e741e681a70e1e0d1c3828cb12686169c1bf813f0ff6214a09fccb1034e081c1e6870f073a0f049a1837f042e08440ba8b0b04260d1c4e689cb105204ec1f6813f16ce1e6435586ad19562efc053807505e6363c3d283ab107a0a9209fc79905f6142409f439d879a069c3878799068e1c1465882170422081c10982151352269c62a8af316a230d42d3837f105204ec31c839d077e0f0c1de8c4318d23134358871d18be318c69b8eae873b0e741088213034e30d465883471352269c414813b0c7231541f583cd0e1e08545a8837f0b4e085c57987990e0a081c2e882f305f617246218b6710a61abc3b78c5f0f52140c30488648ba31e6410387bc873b08441098cb1068e069c4d489a7105204ec62a8c3507d60f34387821516a20dfc2d387990e0a081c1ce933f0f7a1726109821715e6315465882f305f6310c3568b66834f0d1c658866b0422084c21481a702f205ec4c6898f0b921d84383813a8b9332c40d3817904220854109817b16760f3461c837f0b4e1e6410b8ae3068e1c1433582070852172461785030bfa1d2447d88fd164e2324443862b186e04ec37987908b93084410a8213167630e41bf85a70e0a1d24109821704222b8c47a88fb0f522c9c2ff8c3b0d56221c61b41a7879a0d1c3828cb1042e084c9a28c590b4e0dfc2e88ae9034e1724629874911ea23ec3d48b27110e315c3558be30bff17fc3b645c98422084c615862d042e2ba49a2837f0b4e1e6410385030bfa2dd20d3c21104261744615862d042e2ba46589345079a31641bf85a70f320d1c38282070b92069c629850316e9069e65885c90422084c2e88c2b0c5a085c5749345079a31642d38799068e1c1410388e911ea23f43d488c90a12315c35586af17c6069c3ba48e999624d141e68c5906fe169c9a683468ba332c49a283cd18b20dfc2d38799042e084410381770c022c046328be318ce17642e88cc119321aac4748ca09983140c03a8865195f222c24e4c678422085c58083470e0a32c4109874911f62c9c4438ca10d561ab40538c99177e01dc6c74c6599624d141e68c5906fe169c1a387050ff52d9e108821318ca05d465748298cd610a4383d35b0f210f363a78347886e10c4339843b08521dfc746868d1c16214c38387110e1e0f3470e8829068e3412414ccb107563802387ccb118ce34a21e6ce8d086219cc3bf8e0b10a61c3c38887970d1a32c410b8211040e084c10a933702764d1c62a8beb1656343468283cf1052330434b8285079a347c01d8d7090530bdc01c837b0f4a20a413543cd842e2cac1098c5510a61a5c34982351a3e349c5b3850700e60f329a3c211042632c47058e8d086219cc3bf88530e1e4cdc09d933f1d254cde33c866b0ce610a43c887290d46350c22385571549214e65882110426214a705c4310ce61dfc6588e0b268e3a4a705ce8d0d1a10c4339877f19622f8c3838c591d2632c433584370422084c218843b08524cdc09d87910e521a8c37986b50d66382c33e86731a860acc22284aea6cf1754244536582ea3132633c2110426319a9b1c069091d4d7e15c80d8a6b71a8c3e153598d461bcc3705357902a248c97f53538e06160c29e52d789be4b5a9a8c2fb0ddd4d3e35280690952123a658c211042606946f84c6d842e0854142805a90cf0a1411e47ad8e9e1a6239ac74f0d350776636845083b70dfc2d387ac83b31ea43b941b58e6a1a2a0d9c1d90a120bec4338421036606d43ef87f91046075c0ad41d985f607740ed81d908421f7c3fc8cb09a1b084464f821307f20fc409d87311a194d363828748a6972304457856ea68f0844109817b02f21d7c61d4c598422084c651817718b12f8e108821317c54d161088213042a2d1c0bb8b649963208c0d7815a98cf319c0ba8cb0a6870844109821516e205d45a8435990ba215c1ac533f8422084c3b0875d10a54cde10882130eb62f8e5f18ca4a66b3a842205331a33215148244c2d8416083c1048ae300aa30b2997c63b0b21) (ReplayFast.packedGroup 6 0x35e2a3ac4a90d7151ce93c81b728e30c7c12c92b2a8df0e945eb546d8d6e1b2637486c89d1f1bcc747546b8d4a123a95ecbd325794b16962823ea8d30ae44d4546782b204daa32c6a50f851b3e37f86cea8c74aec18c5427874e509aa30c35305862f52a2fc1d7030533862ea8ce119ed2f5e1a98bd6a8bb0b2414a44c98992135422084a50bc6123aa2dc7b70912222460b545586a65152a2cc3a717ad515e3628768a8ab0e9c40d5453863e49e2a28c5d3289f0e9c974544d8ed61ae2a25c8ad0ae151269538bd8a88f17545ee540b874e502aa22c2c3189b0e9c5e343b3885219cc21883b318994bb62e992eca3cf17548f34c43865e310aa21c6450f2151061b3810c8d9f1d3c36787210c321562a1fc1d7287b50f43d753ed83ae4fb43d753e3a7c61ceaa1ec7ed027150ee1648b62a8730b245e34b458f5e1ecc5a254378dfe1b3aa1ad2ff286707ac11bc237124950be16187b3104220d4a1746cf8e9e1c8a229c01300221f0c36786d70dfe1eb43a78452a8630b0ca17c291194e0922a16c74f0e7550ae2ec8482a853158c5ff54279836509641a884f1239128e25184410bc6122aa11c23f1c7e0d02a10c3a72251507e26c90469cdb34cc139823f1cda08f2a09d28500612d16955883516894f8639f873b27c205a2747c4e505b23a3c7205409a8120fb4a098ce90c9635fa673c6a719cd50764288b44a8331daca0c541b874a0ea48c05419863e1c92943c3a506a64a1aa0bc3df039550561a98bd4a7fb12fc9fe527da5d649f28d1c32f2345504e674940901a20fb2a08c58f17fd503e20586dd1c5950361d285d517da158c0b484b111d635bc974540ba5d64bc2a04c3670b1e157c12a876f02a5501e197940586a63142a01c32f063150061ea81ca92df1d2c4b78466a66f12ac99b53ff852e4f4a9fec2c90fa14fee2c1816889c7138c2688440a7f316242718168a7434e8418e471d8e3a017a5fbc29717ed23662ea88a51112305c46c53f7835a049a9cbc7b3272d4fd607880a2a7e70b2469f53f18f221cf29f7c13106394fb63ff8182a7d70e9493e53e98af211c6238845892f7100c16e485390a625ea9f3c35325794f961d4920c90370b0c40d53e38e7e4f862038e2c9d2f11bc2bc845892f73a5c26c845712f605a29efd0db021248929eec5450a4d4f6e25e8bdca7b3436c083913aa7af00840118f56a53312f494c53d5a32a042485c53d389261e829e8d0b9020e44329e7c10b020e43b29e6d02b0212421a9e5c10720554f26866810924054f1e8a68109214d223623488791119331615c8cc4a78b15ac46c53c3a0c2042c81b53c184fa3032426c3a52712213495753bf874e0a529dec1a727772e4c0ae53b98216413a9dbd379034d35b64448d6ca76b4ec47b853b38c9608025bfc4b116fd4ec6010801f20914ebe30f81cca71f4e3c3a148478fc6211a9ccc7b3074a4e629d6c01f20d14eae7ce801f21194ea602d891b00c122ce4598916a74f151473c40b98f9e02e29d2c023210d4e8e886802320794e860c18801109d4e7e2d885b516cd39561978e54a6cb002c9b28490a73b008c83a539ba116008c8cc5399906a0a4a9cbc83519694d8e15c83ec894f001400584a726c61854054539587da45a29c9c32f25954e469049151074a48aa9c7c7810d954e36078805aa71703c40505389874a0a4a9c3c25504a62ebe1a48bae97cb21cc4528be4a70b055c09253838ad6153a9c0c25900b54dfe1978124a6f703c4002937aa6fb1754615537b96ce1c3e387805ea6ef198c33784e8a6eb4d1c02d5365801603c49b2864101a94dc618083b8a6df00740118ed0a6cb002c9b2536d8ad611429b5c2c31a7d4b7e2b592df1cf14d9607892a301aa4d462048200a69b15ac2275347a67205b42dc805ea68b16a42ac53438cc619b42c8533f8142029430f883aa66f12b4220531d8c7a363298dc45d0962115a979c491091a18ec30885f09843028461080a8a573084c10b80a09c3b0f6c1ec8e1d085e0f6c1ec8103014140162b1873e975b2eb40544eaf895603f40524eab88161cf270ec0a90a2e0282629c3fb0771128e2518c529a0b13542bf8168992f0fec70e4c299a0a3aac6148179192d3aae0bd93649a0b312c682817719293a9e1ea883a9cdf0f5c3bf4e55874a0c6a6dac49125ea36d2711c35b1c46095270ec3fd04ad340e33186650ac12f0e6818c95025a2f0a705c64103fd38067e68fd109763f2a6e8cfb71f6a0e947d84d8f870a05b26bec0a307be02926b8c5391ae214f267dccfb1f5e0cac8054d718c1e1582695c57308de1162694c1c30771349e20587909a4308dc47f4d1f834217ca686c2b5055a0ee267dc32d06663ea267bc5d5090533be96c813699cf135c66ac4911caa1232660c3ab24f932c61618ffa995711bc2bd84589943183c30b848e93070cb44c14be588a22f942944c6d88e61162634c5d52551157e2c784588abb157c336855c98cf0e9468a92ae98cb0d243a14c6386921cfa62fc7550e75316618e876906921e043a14c578ad631561d485d72581314e2538440989b17c409d4c438752175c965497b92f6124261dc30305b930be0d68297015130ae22d852684cf0dbc13348d58f2a23520edc20d03b52eae0338baa97d7009c6364be3841e3aba3f9c3cf0fe5234e10688d281d70bec07541b585de))))) (q (q (q (ReplayFast.packedGroup 6 0x108c1f183db039226c44d98c77002a0b74171813d1a76320475386d91d1507260458b7305ea012404180fb0392271e1c28207041220ec1dc866d080605b44db89b52a51072617a808b00a601245b9809501f6020c038865f083e082421183e30392271c6468c71190e324c756c21f26d1271e1c282dd05c6086c4e385b502da04f400a84470ab1271e1048ea70db23a2c4e3944129951b6610d8861088e37aca658533027a1fec34586d90e753a9e39387fb027a532c34387249bd71c0c29a4b7383960734217866f0201022e17a820f0412022c43081cb039a2c241ea83e30c3618545808b0d160e54945858b5b8a461d7c756408b841e08245ad8b030116187c012808915f624bc17a83851c8a4cfc7538423085e2c041468afd17520b74a9394ca96b7083c1048b5b2a3a2c025adc089004a0bd47228209041e2bec1468afd17522be41c28b5b07b62bfc11c953a96b7124c1038d1d2a7220ea044c2f5070a083c10483df16b624b449781cb004a022441d866d2a5205b217ac20d041e082456782f516b70f7c04994f90cde074217ac20f041208345678e450cbe107c20d84130ca6081c0168b5d2a3a2d941468b5f1752100c18082e305ba2d6c35e82432a7a0ee41ed8b61043e09944138c751bd6247c47383ab0f0e0bd45bc86d316e554f6104820d16ba39141c0842b16c254ee10f8deb074a380aa7cc09316710a9e722820d04120a9c477c28d16bd210604a94f8854f3914420820f0412083456783011cb601c41534841841e08241068acf0a22108c21783df07aa0f8c0808b5d16ca02541468b5f05c61b5435d42a78cbe107c20a820d040e08245d4840305c60b7436a8b5b07721af49428b7316c20bd410f88ef10820a9aa9cc6210d7554de33181cc9a2f03c407d8d16aa4310140c586410c2a080454a9520aa6b016c1c1951aaa671c9c29b8e8b15b5345e20293330406051c3338d17002934de69b8912aa63188447b428187020a02a97c25306d153d628e94f4aa5b083c1048615161654ae2918e7eaa5304f400a5527827a4d1a69cc10b1a7154964308385039a19b430a816d027a14da745ce7f1b86151474540e1aa4a0f7407055258dfe1c8aa91c3db067954860a38014aa370f7c1dc83052a35547e0c4951d87aa4c82a8dc30700b5317662e9494aa330f7c04481caa67b0834104933d16c1545e1ed88f6a9e71554a795515841a082c1078209167601245714b8d870a2e32a89c20d04162d445ab875b16b154461fa81e898a70e04629550f874a342c9c453efa7de1222a86c2c30491542e1d28835109e4e24a84c22d0635310e2a28c42aa0f0b5c73e550580324e5aa58c637084220540f3472b86ce0952354c443043231b435494b10e561a2a95dc319257604caa81c27304752e362d78b8ca693183c31f8440a66b3f3c80d85d92045479e8f391eba3d617542eb925aa3d749842ec9254a3cf45448a685d32295443e8f391172222174c88751e7a69217642eb91a6a22746dc88985d92351479699a84f0a3c747b489285d923c9448689091eb224617648f15121a3ce175c2e99120a3cf479c89454ed994253b2a80c611090e17caa7fd12503ae431a98cd319027153f68ea91d90a8a416a9d9c0d32766035aa7dc3bd29ed53e630f81d0a9ef0dd442e54f5861e0402a79c7010a753476201830307711aa60138d1d050a1aa411e412582b2006c09254f18de653be35b86b307c218643bf54ed8b5236d2a75c60f0b5218ec22054e98a1a539e2878698a9cb1454289869882cb058c0b294e38d3e538634c830d0fd11d8e2e98762a9bf4bd40fe8490a9bb0d141d883ff0345536e10d91baa9b3345418d54d787060a2aa6ac389071a1a7aa69ca2f1466112c51c4d3588d634d434c54d1834219040d454cfa40a0b2c8dd54cd85820b248f454cb84360052a64c2c1059647e25f9d30717e5531e6d986772809128e03384a291ab18c446a44c980de13229e7c21b0f85387e00d8e1ea78f4f3c9e34eaf804a3aba3f9c7970fe52dbe10d8b6e836b13ec0da54c5804a03c402f54c3861a0e2414546c78f361e5436354c1817a16fc1cb81d5035552fe1609414a97b17a424854bb874e4782a5cc0f100ca2ffc27280d52546191c9a85471848251c411e54b7900234b21a6c2c1069952d610c87c282471f9409154b389ae05a2a58c285295f11cc34f54ad84e606daa39c35328e552ae3528852a95309f412a54a78572529625889a8a94708f4042805e982311cc60854a1850a009c11f549f84362e3e2228b8ea93b13640b4485380da214a364c6c91af1526e3798698975b00140058bac82a7055c0a952dba5b6113a6bcd28d250211346bc8248872b0a241ca549985860a3a59bc20b166d4b1618f831325892cde1068122851f2cdc18f831b1092212c940928b051e092259bc23f0482096414b8b370491525e2d4873e85ab0d8c16a8256a92b082410681328ecb1e543cb8764a927174c25d8dc8a923137c4d453c588b64f12a47c6a70f8552363d48774a91750643d752a58dfe4a92a44cdcb1cda412aa43c6ff0e9e1c7aa42c6ff28334aac483831b28321d9aa41c285036d52062ea9214a8ff1a8c35c526b8bae49aaa3ec6a5247951ee2ea8484a8f31edc46c4bada69e12a41598bad24f151de185810289931a9426453e18dfe1d3c9f04d7984b2) (ReplayFast.packedGroup 6 0x1ad435c861f0a2a12ba49bc089010610140a0892faa6e0802477c0c52a5d1e860298141070a10143d0811f2a5d1e860a08385080a10bca9788fb018a19d40804083811210141038083070a050445987a101e203ec69493329167086c1b447a18112020c0c88141070a00942028e45040e083c3d08201040a06240e1928f127e0ee49a3830505fe24cc14689368f43022404182a7828219946c74191828210140c288fb0cca0802041c02501121014106820f010603c4032892900b6249c00a8147030a080432588692545020e0128089080a391410682070322024c04180fb012a547c3d083b903860f8c9998147032622cc68b94cb12c225ec15348b38d061ae23d0ce450112064407d951f0106024c0128405041a1e840c28193116600540e4835d05b922ce5e7842a8f4303ec01284051c8a0834999814706b625ec0c981c91a2e10ae4b082a7851a25920e4c963051a259a0c9c97112e600520c8c02501121014722820d040e083ca9a805b15a62ea456a828d2a3e2b620c7c20d174a2e7c5d18b9d173611f42258e988117087c3d04089841a022c104820f159e064c04a8b6901262d7407d80f10112070c012895b12b23914103818f03222dc45b2828d054e2d7c5b582e50806047c16e847d070210ac6e68e6716c20cac7074193841e0824106808b159e256c4ac8089040e064c0138bbf03922d741ef8307077219fc2038b6516f2063c5b887611d2107260c9802704120834045895b12b2022472288b303222d940e488ee91670a5c0c98027047907265d4890310d1064e722808b041208340e481930fd70f7c15b47a1889638320e4c20f041208340458acf1c8a0c1c0c9c2f516b905fe18282b6823f100c9b8408b8116307408f80530092022c044819303921e8411f817e8f430e1410485b50c3605b447b813d085e0f7c639806b038f0404a7a85170d7505fe0c9811f0092022c04488610412071c47b83df136226cc0c78deb02fd071e43083850cda18540e3816d027a14dc0bf8771860e0ada0bfc20902fe320a0e4c11f00a60124045838501120f6ca8b81d30cde05b40e4833c8db30c3c35d41c9840e08f4a7c8e9d07f649da0c9c11f00a601240458e45052e08f417a411f811621841c280891c8a083c104802d1612047c57e81c9085e0f7c1ea83e307b62bec5808b0d15fe064c2da816d0db2009c0278af9043e386c1d38e028db308241078aff15f6100c497892d0cb2107c20d8415031e240c5858ba905ba1d7c57c8243043e08e61328e890ee5064e104820f15fe2c34497892d02e6196420a8b070e2608e40c78b0b0ebe07344598770831f064c0c780148473009c17a41cd8cb2194c3af85230bb50726201820711ee394468e83b90c420bf435d411f811621841c28e45041e08240e488f70cda05b409e811e83930f7c1ea8afb051a2c0208fc209041e2c2447b92310c362c1c29b952c811702241c28861011607340128e45041e082408f892d125e2f140c89347160221a41468afc823f02241c28861011607340e18e45040e0824078805301f619fc1dc8403023e270414689b6823f08247228067004a0e141a4811f039216d40b6813d176a31c414689b4823f08246d08239136a2f1408f42398582094c714411f841a08246eb8dc31cba317408f92ba839b019c0128209136226cc6418bb50f2600540c78d3b02ff3214a958c80811702244308385041e0824049892d125e2c245da816d0b7216d469c8dd71cfe15ac22c8e748113083c1048089011605fc11c81cd004a03c40698afb05720bf41ef89c6839b022c0bf8239070a083c10481cb039a0f7c3368afb136226cc0b680492a5108e60bf820d041e08245678b5d0126505a0bfc089052e05fc1ed883b0396187c3d0417f81160224106820f041205fc01280f1159e034c11c8385027a21a49a3417f82fe073211cc20f041224b4497801482ff186c0bf8e45041e0824430952504722c1ca968b0884730a5c0248053047105fe04580891c8a08341078209159e2d8407a940116ca0a345af84031cb605fc0e6861b0c3e2db45b48209041a0f8c5bb852d122a223c0e68209041a2dac32f86590c2a2dc423e849882ff08241068b6b041e2b3c1038841264a07441dc8b6909162dc430d8621070e11f4393933d1d51022e0448e45041a083c1048065011605fc56780c116be0a34a008b6482ff022c14b808900ca000c722817f00a6072c1ed823984720bd66c1829f1c09072664d828d192105fe0448065041e08240bf93af160505fe104820f0112022c722806503960f54580828d15fa033c582806d10c20734584861b0c2a2c1ca928b0b0a4611f4751408b8112019410782090116505c57d408baa32022406180f500ca08341048b5d070a014c02a867f275e082463c8c7b18fe08345ae808900da01940018e45069231f46f783a50116375c0a28c8308aa112c732408b841231fc1058c5d011652543f587fd02fe11f411e8e0e811700840118d7481130bd40458053009202241c28e4504122dcc038808301f6025433f81c90db2108c41d866d02da04f4638828d18e726c44d9801498e326fc4e080148db30ae41c2867f0cbe107c103820907720f8c1ed86d9051a32646398ca51d5a325236cc385041226c44d98015027a54ba0e4c08b16e603ec04182f5009202241c28209138e)) (q (ReplayFast.packedGroup 6 0xd2405b87d30fda1ffc0458bb51be639941d2817c8117083410481331bb9021e15c82c104a638ba042c04d010710140a082a7040901360288e45041a082c107820916762b3420280831bd22d3c0268085040a20f499986670c82192c5a88b4d010e022c59f809716960b9423e8ddf013205a474c4099841a082c4aa856b0f263a8a045c20d00a2082c1048b3b0106101404293331c8a013441e82050cce192c0438067041e2b3407d864116a22d644ab841f0836104c329808b16820b74171824329961af40cb8b470ec21e1c48f8827175200b41348b3c81170134106820b12aa082459d8957051a2d1c0cb8014810f082c1068b4d16b2083c56694f502022ce45a9830b06022cfc35f86e51b160a7c11e8e12810b0144041820b041a082459d8de9169e01342028955041e2b344ab8147002a021c59f8307010a0404383891b0cce145c5a684551692080c5a5844b00de067474c847d16a1021e106820b00a225544ab82091676051c7228083009a00541078acd0116146c0438101085e0c045a0828d168e066c9904087841608341078051159a022c02b895512ae082459d81471c8a020c0268015080a0d245da808700d2080c5a586410c962d445a6847d1b5637d404c8d191ccd026615c82c104a638ca045c20d041601444aa895704122cec0a38e45010637a45a7804d002a083c5668b4900c20c2c5d48b41051a2d1c0f086670c82192c0808b51169a1154043806908962d2c23e8e98809b082c106820f159a0094025804d29ea1a72041c20b041a01444aa820f159a082459d89571c8a03c406380bf169a020c0a3814b002a2d3c00b8027009a2d2422a844b1b12383414f8d492655020e105820d00a2083c5668209167603145a08e4501062cfc1468b47080a022c05f895512ae54bc0258015032e0d12045c20b041a01441078acd04122cec0628b411c8a020c59f828d168e1014044c42d0761020e105820d041e014456680f1010610b40454083841608340288209167610141078acd01ea081c1dc83d916860f4c5a383e116ae02fc062895512ae197432c84150826194ca97804b002a020c100819916a21d7c3b9890d12264d849bc878519ea2d643988b548107082c10682091676083c56680c7169a03145a086410c9a2d64a8988170d8a3ac2028c089080a020c0288147030a24ba028c051010602242028e45041a081c04c838107b60ee4a8f818f060e03d40c8818711f60224202809907b6081c1c083b9031e0c3c183808319da3944a9c41918406198c0e8418f831e014404483db041a083c722951f080a081c1c083b90f42546c0c8418f87b60e04013833c813301440448e450cb2107c20d8415041a083c01680990502090c10d81cb07aa0f8c0e381cd031e24a456b8ad315b206445688ae10196087ca90826515be20943af81d8831f07340e381cb07aa10b40448405018a54bc0a581ed031d07360e381cb07aa0a0404c805101123914106820f049e064405f804b0855071e0e583e307aa10bc04c82810436090c028808301121014722820d041e071c5d481910202012c333842b030e080a0e3c08900a2020c32c841f08361054106820f005a4ea400180092a42071c56b8ad315b22b7c5688ae1043e1d7c11c41cb81320a04028808301121014722820d040e4c9c39381cb030e0bd46f481cd077209d447d8ced0c36188429b88ff061e013434e41cd880a10d41c1835b03990bd604181cb01120a04202820703da0d741dc8275059e54ba140c0830112101414086d905ea072c0f6836885eb1b64140809900a202242028e45041a083c1ea83e306d2052c0f6818f1252249c0c880cb2a42005454a861b0a6e23fa0c7c09900a2020c0448e45041a031406380bf0856001c0048027152a013430f845505ea5484245818e8db3026402880831c8a083410786d9085e0f541f1897b038e064236cc0891bd20a0404c805101061014722820d040e4c9c39381cb0772061c47d8ced1ca2186c31085370db223fe106820f15be2b6456e8adb16b62b8247dc19303920c043d0c2ff00b50a0604c805101060224722820d041e0d2421a842d070e0e0c99382811bd24ea4676866f0c36188408095328503072c39381ed05011c9e0c481ca85034c9c14080c5018e02fc10687270857064c0e4c1c908560052393c20d004e33b4728861b0c42122c39382f5174a2e645cf8ba7173a2e8423e870d24b10a06106820f15ae2b44569805b043e005c0138c5d1ba5073610286630cce33b4080805a83232b54569828d15b1026602880830112101410383df0116546c1038089080a020c02883df01160644993820d041e0ee41838adf0cb2105404c8ced03962b6c310817303122b841b48ad90ebe1dcc0a5890d15ba22dc0e6419187be0ee417e8b96811710d414082b680a302242028207070a05041b4805107be0ee413a82fd2a5d01460448405070a05040c889370106022c1b48243030e081c3d0865d083e106c107802d00a22c5449994cb009e23ec3fd8b0f0b6a2c6c58c870d0e92074e134882d11fd01460418c1d010602240458405070a05040c8893706d231d40c58187040e1e8449f80508117074c47d4051880a0e140a088b3041e0054027805110c223ec3fd952f08b219942da8727040a14dc74580d1166a2cb45888b2501162cca49fc4450d06) (q (ReplayFast.packedGroup 6 0x84c218842904d60ec403781a083b319ac1d940d98e7a1b3434c40cf842e084406780d903b201ec57d80b51625076610b821104262b9c05a8ae281b308441098077016201d461240cf819e01d417a40cf842e084c58b807b15d90236067808d04720c3c18340cf887610a4335867d019e13a406c82e303c1036610b821103b20352067c28101b209ac2c18169011a19ac33e84ef1a66033c18342398e0609aa0f0c08d1a6603620cec01b2525036606c819d0cd619f421481e1068e13ac4d441e1860e0766035809c821f124c32b40d9860e067414b81d90016084410a80d9029e104c2b18e351c4238e471888d704722f9a06cc217042219ac33e84e9087610a416f80d903b2078420a810f08360b041648e388837000c10b8211042a0a445d98b21191e20bc946844d08a2117401d812d00ba3582087c43b08520b7c10982151d3e13b46e58c491766043c9f941e188363a6c0f08e9e883712f42618ea4882b10ec21482df0cd619f42748211042608547278e571c9a37546e084bd047231245d98c8f021e04b45d84413842208540a6814f0692158c2098e570b923932209ccb506b74a0c66141d9842e0844335867d09d210ec21482df01b236646d881d91b350c3e0078264860f0274134826a85eb08441098c49015e30c2153c45d10d506760ce809c84cb0864338419d833a19ac21b8217042219f42148265015a0d1c1408e571c7239ac27782c119d20da46f2835319ba2c740588c888503110c046826b0d4609c63818d4284d719ac218867308520ec42f6813a84cb0a5c132800b00d64b446cd8d991b3e36541a98d931b6d09960ce82651b46085c10884e501a9099610b8211087610a416f8db100d6034a0cec09d033a0a5c132800b00d64b446cd8d991b3e36541618353197d099614b826484d3084410984310852042c6df4265887610a435e82df042e08440698d9b1b3207666c882c3052220bc9408835042e085460d936b2a1a357400b9380833b19ac33e86bd015a13bc6748437086219cc21483690f220ec40ce874303b204ea0cec66b0422084c218867308520ec409d85ed0be606742979291034108e621b8431087610a416482cb264508d610b821300164b520f0c4bb097e36a20ecc5830bd9072e33d8290838f0a2c34e408d811a10ec21882b7038e019c04e41c7842e084c0518005038d027633586730be60732046c43b08620adc046809d0926072c6b28e7b042e085402e845d08e639dc33493051b4612c495f41cb9c0e007414b84931cf6391c3db87b3111220d40e541d38ad612220e6c13b086210a41d841cb89060a4c2df83970275071e3358211042610c43398429038e0ec468f41c78cf219ac10884310cfa10a409d8bab075d06762188429021614cc1d7813a8337228c94e8c170a51065e1c781ce832305f412b84090771063e0a3816c830f01b406d41858b6614e20bec25505fe095a0a3c5af0b6a14e209ec30b020903d611a8724819b0eac1d3910a819716a430c84408187019c03485f281831094211833c817f10140a881fe81170f743bf408582a20802041c08322a649ac9344083810649b42ec9154810717542e9915880a31114472404d90ca22e42ee4049809a0e14042840502820da402680850282101404183850092014c4774049809a02140a08385041e082c20d841f0cba01441218049268e0144026808502820e14107820b0836107c32e8243080a01244598083011602fc00a8d3b15de0d24127827101ae192c10082af033221845798af10a4637846e78e110046317205fc243009a02140a08405010602b41c280510cbe107c20986530416083c06580cd00d602fc573952f15da22a41008af100b219345758af708961b1426382cd108a2262024c02d009e01243fd8ae515ea074c3a5408b9256014c0628252810b020c02680510416083c104802d15c654544c78c2d131a014c02a80f1010a396c0608c31002a022c121820b0412308c32f865d083e106c34f82690e6620ac619885b0896119a045c13d08060e141b440878896131a042c20904160144016804d01065454616820f15c626344c7865f0cba106c0428c3101860054234813d10b623f4045408581ea2254028820b0412309c026820f15c6014c6118083185a02b4722865f0cba107c20d8653005a021c43f882d04d20b0c04284c681eb08241058051005a01340419515185a197c32e887901ea021c61840f5841608244c6898f041e2b8c0618015027a4de410582090cba106c045c74b0ff630e2043c467010b0e142258c33028a073a041c04d00a2391432f841f0416083c104802d010602145718c2d00a653d46118c37010e30c43838e5b060e309c612808b104e239c378408b883e106c134826b05820a7c6b94087841e08241058ae30cbe19740438c3d080e022c0da8c09184e1af418082e2811723b442d846708961ce461940878cbe197420f86bf0dde021c4764083809a020c04584050282192c102408b84160144104804d041e2b8c02980fb00aa30b4722802d0116090c4bd8c2705820b0c6d786f30d39026603480148117082c1048c230cbe197420f841b0ba209a2043c85b08d1020e043820b04120144026808310c230ca043c56302d20134028820b041202146168c310896369c722804d041e0144104820b15c6014c043898d131e) (ReplayFast.packedGroup 6 0x20c6346821b001a1a1429f8ca10c2e1ae414b906520be155483093890baa20c2494c21b20b520164f6880513212256a40921a8e3744c42e9913287cf1c6c1f394871129246e008800d07a2537247fc6850d7123ee4778f91074a3daa477c3ab074e3d9a472c85111b1235610c9522917310843e281bc8ddf1bbc899487f94f229dc3848a6c90bf05e48b29137074e451242dd15b22be174c8b2471b84321ddc1a1405980b21fa2039c07300ea27ea2ffc685043217fa1f3c6850432185c30c83e700e2216c1ec85ff8d660c2415b43e78c1e217c30d86190c2e1a140068ca10432225435c87050e364c2c1ec842506d60e241c5838107ce269c4d78955135a21fc2d38d370bfd2266016815c87cf1c142fc889911722b1c3cc83b114c227b455e820b0bf2004410d800d043206a453c91eb221e44841e083e7037e096c99648b98e0a17e41e787751226245c9bc87c5037e47ac5748aba91330044003800d130a262c1e78775122e1f140df817302f20ebc0c9489584320d0a43fc75f07622662433c21b0daa0b7a42fc011043253cc1a1485b8d0a186430b86b8909b08640d94845843640c4832835320fd0df61be874a905b0bec076482b885e10d41a048278e721b9a412c169262218f4220480b83ae4c223f8c1ed029d1f4e0d183d507611eee19a87c10b0a32ac31e872726221784220474186ce163c0b4845904ae095434b940f0e8109e6424889d187d09d613a827907711ed631083e310751e4e3c98ef91e060cbc76547938f263cac1998ece8f270cb41958eda8e4f14e498e853c8e0f1ddc39246efa2c20e9c8a041c98392064c4058a7683931bbc0e4828d10162812377c9651016288a372c4bd09e51b6697282488cfb001c004868a80f301e4a09411f80f2047a065c079019519ee03c8d1c8cf301e4a76467380f2537a335c0791b6919a603c93488cbf01e4a75465d80f2314a32cc07923c9064603c81908ca701e499b45dd80f239b2264c0790991128e03c84a28ba301e466a44e380f2138a299c07919cd14c603c8d0c89db01e47a944e580f23a72257c0792005122e03c8de2806301e4018447f80f2217a0fec07903f9110603c8440877301e41dc443180da4b5a214c4bd10d509c601287b484d707b45db8217829e0e140b8421582b2122a0f0c7b71112078424242138ba61222108c4bd0901081e2b58d6683b30ae45e341cd89762f6209dc5d3090504860ac8ceb0fca048203cc0790b7e0732046c6a5088a09c203cc08d1b0a01e4254813b00f2124c9548e7a8277371400d80231aca2fac703408d8bba19cc33e807900e212bc3d98835011a3a042768df100f2085c10884310852397c72383af0a6604ec74984e5090e4d7c5b1408d811a177404686730cfa01e403884af03b2121c10341d983b2148409d8397042a174472f420783b212242b1856b02d239da046c6790cd6084433e8d850a6209ac329808d040e001423f8bab1be1081e0ec821704263d4495c8df100ca081a23fcd8503b209ac32981d71b4601942988e7b00f2124c10b8211002e035425892a708fd09ae33980790a6239ec6c28521092619ac10882130bde019c72f865903420e5c04684832572221401492ab04d60c6a32cc217042600140468f508ca7148410a45318a62361210ac213042230d410a8b710cf219cc6e28559022632b22e8c7b3109e4fba298c4a900f110de03d81808827009c43343b38bb24fb2134c06d1d09081e0eb8da283c302d45e340cf8b7e3722061cbf30f550276011848880f310dc2188429076201e472f8341018602741098e8d1c8e37c46e2832f0a6606bc625409d8186174404e40c38ce610c472f820703c210a41d8813b0cd6084410981a1076609a40618d850bba033a183c29f1099081e03c8206846b52dc9674207886210dc103834108520ec409d85310216076410882151cbe3a347238dc50a660cbc5e14207886210a41d88679086e19cc2ab8e5f06823a347238e931d0237141d38545065e340203cc43108520ec403c81e1046a397c6c286730cf215642ee813b0b7e391c74983a7290a1eba03cc43108520ec409d866b0422084c339830700f206841d98269018636142ee8e5f019f02347238e931b460e9c09d85bf0cd6081c33e87b3106a213c4848293052a2f3418d876905360a8415c82c911aa033c209858309d5177600f8dc480f3027403c85d19cbe391c6f882170426361403480a725a60a5c135950e80f310c421483b11cbe391c6f88533013a04ec2df8e930ba201e43b386a5289901e6484890b10021ee40c0829300f21eca2e8c29701c620d46e285c990024b3a183c00b060e004438084470f7514ce1d283a71bf513b608584ec87670844109806f0766068a276c211042613b20ecc1d91bb114be19794d889db17ac03781a2854f12c415341e38fe2078a272c1d91be2368c9f68dd8898f15ac5f2448ba5260102233d29300890eb61d6824c88ab2f4c124441f8042107a21dc019083f0a7c6a5441b853e4a7a20ad2eb16c5104e10b821119c632740578b28819f085c1088213019e2c7c2098ccf00e6311a209c0af016632a21adc35b25e10ece2f581e084d301ac134430f865631420ecc1d90212084410a8587029d0bd600e8d148503097c12441d983b2041c0f0426b9b8a0cac70342398b7e12220f0c1d90422)))) (q (q (ReplayFast.packedGroup 6 0x1a1435a89f303821a4c14f829992d2290c08987090fe5057e10c830502bd07061f38059048e1dbc517866d071e05c402989390a0e00b451a83a10c46291c1e785f90d0a1ad44f98693053e0a6452180ef0e1252343ec41bf8432057e1e982b680eb28f4008800d100501661d08623048e0f9c33686630d12004400686850432016435986b50c2e184432984a5060a0adc39283d300ea06a44334149871e001c00680a901460c1402987e880eb19b433186890022003434282190d661ad430b8cb30c22194c2528305056e0f4c0d488ff076e22fc53c8a6d14e21c4c42d40598742188c12383e70d12001c006830d037e05241c780590fd22a1c029869312a22b1c39085a302be0cac199811d155a185c54980a300ea3e3a0afc37912a20f1c2fc815f0e9223d497d87c70e9a2a4c3578a0682bf2544003800d065a1c3455686171526028c03a8f5482930e8431181bf048e0c344c58377022205243f4802d0d262b1c2d3815f0ff223f4346874882930e840df8623131604441bb83e7048e1a2410d83830722298456387210b4e1a3483f906506a605245c98748837f1e5c123830d07420f1c31183e70bf21a2434986950e42159c54283af0a5a244c48a89170fea223c3e281bf1522185c55486af023a281414f81c0837f1f141e3820b0cde17e427f88c90cb612740df87dd0b9e2aa43078aba8cb701c403a894f027a00b4029898906ee3422296c6850a5a228455486170c1e2aec3af85ff14ed0ebe1d08623048e19bc2fc865b0b2e16742d28ab11552262432f8617071e2aec54887e900a6253c3d288a10ebe0ebc53b47a580ea1dce48a888f093d159e1e385f9000e00342b3870b0f4a245c2d185a70b3e1f144ba8a7f071e185c3f48a7d00a6028c4a080750f8e0cac7c743a1848e0f9c2fc89970ee60e844d786930d2a26b44cd85a30f4b0de42b3870b1a6d1dce1f38997048e19b43318689002200343428219074226bc35986b50c2e32cc30884a50ca60c1439289a1134e0adc38983d30352266442d875f074a49221d0c6190c3a004430989a70d0a003424786890a761dca123c3e70d12004410d800d0d0a091c30986190c3a14ec2478623132e26844c8899d134e087c1ba899307c209740d4899922420ef412d83a10d5a26ac3cd8831164e1e943bb8e8a9063140437843a1873e0e82311c8310c26188c0088613001a06a430c861d0d0a0034309848f0d12004429d877710ce23fc45f903c91ff420419690a0917f0edc53885d90bae424a433c32b0666047491d9249228a176455148318c3218741f380110d0a0034309848f0d1214ec51e87738ee6200e0d491e68ee7184c311c3d704b9091e12386230ddb183c30b83ae8bff0cc435c43af91fe0cc61e9825d80220034a6e42478c46183c19883e7002200340d4824713ae27b44c889db13d205e43af914706560cb41d742478d0a185c35c825d04b6183c1f385f9048e089c5238997145a0f3c376839f001a00440d483a10bfe1e5c37689a70ebe1dcc7388d548ddb1e5c10593410f524bec45083ab037917fe4d78abd041605e44018ded2659091e30b860f04b60974123800d002206a43428ca107ce17fc52389af14f22af4195833302f244fc8a3885f0ba615548a045ff84ba096c00680110c1e06a430b83e70bf21e5c2ff820b079e1bb45168a3d02f21d7c450914712320e7c60246ed8f2e097412d821b06560ccc3ba890d122a24644498b27180a0afc1d08a7114d2283c42b834705fa1af405686ed14ea219c5358629100b13dc23e84c487430e841d191468bff0034008860f03521a1465083e7132e26644d3832b06661d7c91e9147249217542aa9242848f0f9c2fc83e5084617fc0388247100a1e5c41889971332269c1e4832b06661d7c7388d550ee920c63cb83e70bf2082c1e793410f524bec3ba88a1037e0ccc1d58a2c900b003400881a907ce17e452389af14f22af41e3832b041605e46f6932d037d091e006801103520f9c4028a47135e29e455e83c702f2091c6fe83a71bd92016006801103520f9c2fc8797117e265c4cc89a707921d7c3b98919180a39c41d28df88c471a3419883e70c4620144eb8991023a2782402c3e704b609744028831148e0474556483184160f9c2fc8797079e1dd448a8919164e30141f282bf1252086c342883105be215c72c49299416047450c485784360bf416f48318d7a1bcc3768a41023a2a9a402c3e70d121c944cb832b2451188e1f386890e4a422a1d7c21913da264440287f302e60e94038829f13b627441e983af084e0ada198c3e70662275c4f689910c46278408e87131255188e1f3833113ae086c42b83310d1a086c402883120b10d5e1e981a886631a34494821b06620d5c30b860f0c46215e19591c48c470f9c2fc8011043600345238997147a0f3c3ba89170f8a06fc038829f13e617fc1e98a2d03521d7c894435787ce1a24008821b0e4a449c8e7832b146a0d5c65994fc86af0f9c34487250436188c2f094fc866324a41f3817306620cac1d2834514590cc61f385f90d12001c10d800d0d0a389c8e78e250e4a1c842aa8ca10c2e183c8e591c90d721acc2ea8309134e2af451e83c7035e0cc408887751ef62614486891901461fec679839310ae04a4078853107ca30141ab82eb14ba24be4bd8a1e92571a2410d872520c9) (q (ReplayFast.packedGroup 6 0x247a551c75706be1cfa1b0ce7d06c210240a64a9588ea0172238c57b08e12a4e07b80d4952300643d74a8d8c7a13ac33785ec95170c04739499f881a267a53fc6310f0929f60a0820494b70c341c183b882df01540b7408789f2021a522c639016a1b14a1a4a41871e0a2a518c3f10c6e07aa503c6750b5a11642784a05884610bc17149fb8c7a13ba477cf6511de3daa4f6c6b325fa1ada4f4d2a1170e3d6a4f0c5ab0881274622384450c7e17b24e3cf5b107220b220ec7db0f7e1fd4461841d02b927061c883b8936f26dc51b870b155526de3898709148926ce3aa84409363494c1d391fe935f1d6422049ab87d607a22cfc12b06e205721bcc59f06f1269e2918627269526961c985bb2625118e5f1887908c526860a0899f8c9a08024cdc4171205264e30b89138a261102043c62f010d0a961528912905b142441649918b5e11024c7c7030b0214f24c6cfed299a47024b9c2cb05863ffa4b3c3d107fa0ee24b1c6f31779256e25d82c325d104f6288813c902f1da414a87810572205a44fc5d3074e3394293889f25162414a2b829492af1a243a149518c861d0a49fc5b70a1a1102433c8bf0881200e4018867124d24de50a8a990d822a7a215c011000e0034215493380220534323815087830f044b649298b1205a21dec3bd079229e248cc00700b6146c03049178dee1a7248ac965007224d2486c6850dee1b8a47ac1ed029922fe287869c914300ec4ee4867807a25d242fca5d147a0c4c538485b87520e9478f483193be277422589e4900700e401f89408ff33bbc7748ee104b63b720dcc3c7037116862d085a514fd1fce10d94db074e3c423f5c56708811f1e4e9821f13dd1f163e28a5b025627223e2c12d025e26f23d2c99b134a112c4cf43cb823204444d043c192ba09144b2439f87820f2c1e38cd0846f0e7c31c83a5074e079c11b878486f31c341bc87488ef7086419e4773802200341a283fd0fa51d3661d86de8e0f0ea4a6c461d8d12004430e46ed86564aca32dca5b08962942311c2ff05b918862d6949a8c3b16c42d585388bff016422c84570c86173e26784408acf1a24008857f02d218f429e452d84be007422a4503853e008469f43e78a1602921d7c11d023225521d0cac7155a1c3452343318022001c0068a7102ee31c214cc5b9071e53820e0c3050fd102fe05f820282930f5c1d840598d0a070430b861900b20cc435c40598382183c02c821907420ebc0a4829904b617648b9941b14e10a6600881c10c1e53cc342800d19420a620a4c0110382183c1d094f30292016410c918f20aa0cbc8dc43cf94f61b1450743af8022070430783a129e6003430d81a90292016410c910b222a0cbc81a43318382186c307833087431a1400681c11942186c3078059002208640d483a114e203341e79173075244220e0c0590d120044006868504320f9c30e86130c42123c29d81c1093a2a8c28189ff07c200440068219075d140e1f3861d0432016400380110c421a24309853b0382127454589a1001a0a5c03d80a90a05033610c80cc87cf1a241f387250292016410c918323320cbc82445039ef2052402c82191e9e0cbc7b742998292016410c918723560cbc82641498a060a640a4450380b20f9c3448011001a1a1410c861d0c261864310848f147a14ec51a849d0ef60ebe887825d03510a6602c83e70d12004410c82990e4a28d41d786150a590ebe14c83af07ce004451a86890e4a016410c83450a0614b629d849c8a07016410c85e109390ebe1f38299146a1a243928059043228b41d7849d0bc2033606683ce893b4cc48ca43cf8432463ca0d9116875f0f9c5168997148e0164008800d043228f40d481790ebe445a14cc05907ce004400682190c1e186c1d78a2d053206a41d283a7222d0ebe30d86ec8743004400682190352443a184c6d11c590a665168997148e00440068a3d035205e43af914684b717641d58a7080b301640a4825b065641a212dc05923e1091e8fd833320cd07061f386890e0d05261f381490d120704383920683830f9c0a486890022070429d85e1068a28b48f89209075244b20e0c3e7029228d40afd2030a8a41a20a4c3e70d0a185c30c861b0c1e17fc51e8997148e00440068a2d035205e43af913880b30f9c2fc868900220034342821900b2186c30f86150c421c9429d848f0d661ae418482970fd601c404981c5029228f40af81c124b217548a741c1a482543c8af415f80b2187c1f385f90c36185431086890e4a1a1435c82190d660c243f58071012607140a48a311272140c10d80110a7628d4a7e8a470e12290c34989d704b6097c07787d911161f743488a2e82930524199832d20e90526342800d091e1a24008853b02be07040a492410656426a0a4c5d50291070681f832b2289057e84a832b2475052655e8a8d12920f243ba85030ee501d641a8801030101661d08623048e0f9c344868500ea185c30786b30d720cc402c86930e4101661f38059074201d43078a3d001a004451681a90d1a217a03ac3a10c460f9c02c8a47048e1a2410d868504321c9451a81c1060a052415b815f084601d435986930de6290c16f870914164764161926280eb0f9c344801119661844252807482930f9c51a8a470cda198c34280710ca61acc0a48693053107061f38059146a0e843118a47048e) (ReplayFast.packedGroup 6 0x340610d821905fe0a2c21282de99ff45f4160916e9323017c25785111321219e2d6886699eb190c220857909d133b63448cdc95f3147457c4cb5996a404a5d0c21b04322e847ef4ce78d121cf2671c5ab0a36110266ec5ad0e7933565058a33016a26e2668c9bd14aa02d45064ccf875e4222661ce63173e285265fd089197b0b0c8344ca99952070265ac2c31fed2e867eb82c31fa92e7e5cf8ba088c71674231417981aa139c0bc4cb38af2110262ecc5d0d3124b649689c5128a02bc50a49bf937e24f40578a0e995b2d0c50a443388661aca654c7570d312ece10d8bb2994b0d4c5a98a35062629b23ecc289095d10ce10c83e10ee103a607484330fb22a0c5538a8f11161f7264ed4d529c532664048c9898bb1d5c62e4c9b8d12086438f83429933001c02e821b04321a643ab81c6992b161c4cf4c938a1e324622085ad0d3d265e1a993bc900b169c314880492bb0bbc17d8934875f0ebc4ae8996991f086c20482de991b1ccc34f449b972e48cc24d9184991308641a18981131225a44ba898b12f21c2c2258b9724651d1e3a3837f2775021620685bb0e620212643ca55141a1b145314c83841e320a642c6d10d31320e106892699030da439f48b985d222e263fc5b90d3131f6006868505a634c25a1c2cb0592536a4d3c5fb134d25761d78b4312d1228640189311142257263dc219213e491419591b4973b1aac34c43cb87062e721d7c3af079625f263cc7570d3d31de2d8869e98e710bc16f4c5d83821a72624c21b1891314e10d86850dc21b7c26984090a1a0b7417f869c98971a2439d4b5d853e2d72624c0d105c12fce10d840917e5056e1bf815a83930044003800d0391311e0e086b6987f24ec189893c987b003433a8667000e194c0524809860a1a72039c073101130e610d82190616014c1454c378eae10bc3f4869c95471a245514c3584360c0c16f4c3381ae20f203bc07701d530c610c89ec985b0e3c5d14c278dee1a6c34c82ff0a1a2432612c6850d6d308e10d86850a222ecc3714805900a17f465e4c1d805a271a60bc4d3001a1a1406b851d0dc503e6269800d05a603e406b4c098dee086c10c869b0d3211d41454a938436003410c82ff05162a4c16e4bf385fe0b7a5f5c21b1f6a3ecc1618fbe925b2fac4da80b312592fae05a80b112692f9e28e8be3800e20325f0c0070a3a146402f499d801a034c28880da8c0318042fe899c978b02bc3504bbd8d0a142c28786b297670c0416e4ba78436003416f82e1060203524b6c96d0f8a25625d2c9b5025a259214cc2990d3d2e8e34f85190d352e7e5d1821b173e3f9a5d1c21b05820b248e64ba1a9b653247fa4b9f858640225cec75717371a2439f4b99970a53ea5cbcb9706560cb48474b97a346412a5c9c21916722d5410c832b1671209622c85b710492e1e28e86de96ff1ecca85482580b220925bcc21b0996133417046078c0e180c4ce4a098d62282249bc6910d691b0e2cb844b09f2512c43146558a22017a198c9370caa1b143618ac282f3134c2204175866205e40ba89ca96ef1e6c3cc8ac0812f086404b877080630ff40184b6d9ba22db25bac40d01b525b60ea85630f8a04c44b647838c7250cc3c14b738c2218ec2204b71801e036c06a830112cd2db67de8fbf1f663eec4ad8fb4915f16ec3fd81550c8211022b4c8af0ad1056e0d385a71726056a5b5c36306ba0ee25b4c7030a792d9607183ab00e901a6034802904322eb400a4b6199fe45a25afc06501e24eca127c2ff0806093c16f4121803604825aed50d25064b0a5adc6a51f112d6606a935101ad2d5e22387030ce12d568d8832f23112d4e87890ed0a8a40aa5a6c60316991816302877496a319943368da4969f12f4a284b4d89fe12625a5c443088a031c2754b4986560ccc8724b3387ba2cca5a3ca0b148b0fd45224b438222044c51a4b4185d600e46a34b3f8c061674461888f0fb92cf616182cb1f692cee415823a82bf057c9034b39a09e426c196907a8ad30fcc2b448af915e15ba59ac7950c622f82599c38d0e320cfa310c5ab0c412cb633386750b212ca631e864101b52c9e002836716212c962c787030cb319646a04b218e7e1cf42009442836706cc1e34b1f8a1a146c06a4b1d80463b323e0c4cd09191966988833502121eec3e094b3293a34142ef865896371fec39f4b1993362fec58bc3d511ed2c560858b138bce263a588c15119e61cfa2e7c4e10b9d2c3e12f86ec961b187c2204b0b80b211649888cf108812c26a34824c960f1cb43044b058ae61102581c25504a60d2415c8d18960318ec2f94aff87f610140d04afd874e343a57dc0a70d72201c3da4af98a2e1ada57bc57d02e12bd65c58b7f176d2bce5798ed100323d5a579c01f00363ada578cf330036421a577c5d70bb2483a576c67526e52bae3208aeb0be210e403680d10c221232575c6411afd02e606f80b90f4d2b9e0ea856302a92b960028ae38b062b8629e8adf8a722a2e0b493110c7a183c75084408cbb015454543c787a219720dec111078e2dd453281bc95bb18f4285844095b71d3c37f94370c321c8256cc5b3292d211e18c884702492b5e211842f05b92b56381853b0a72177c569c57508812b460eb856b25ed2b3e323864b25cd2b360d581a307aa394241bcccb098620da555c2ff0516109416e48af915e))) (q (ReplayFast.packedGroup 6 0x503c73d84df1f8e0b0451286b113dd28265048ac891df0a7c9a788ee9cfb48ac89585d723ed39ee6cc83330cf21a1400684910d12086471693e308461094203840d0b661d442dd833f048e343273bc685001a124402c868929661354735c459127e4f8a6ccc333001a1a1497a80591b3232cc4364d998d0a003419984910ac619e4258922b068a44ec6cc8a7107564b748fb4d998bae4892436c3330cf248ac1a2913d1c1a48bc2eb8a708cf31a24008800d0d0a19e2199d22b068a0ccc4368d991ce239ac73b913d04b647ca73bc01126a539ce02c82889ce3016431e85f29b3321b402c922d1b32159c2f98e7090db488c1998689002239ac3938563096248ac228886d11062f6489d4e6ba4560d1421c8d991cd639be5aa8a709b3310e41a2913f1cde36645384e7180224d4c9164e6fa45644fc1d591f4876f29ac54f875d15390cce915834500b21a2434282a92276488c8f88a6b04b610e42f9863f0c76159c53792210976112c9138a670dbe1a4439d42479cda48ac12383ab06660eda736c219019a45ca5a4c21906860044003800d145a31c45378193025a40a45a490b69cd7174c2ec914086670ccc8a24e6784320d0c1a28e0d093628b2732c6850dce309a731c4bb17b9397e3448011028e15dc72dc0bf029d396638186798a7619e45b44dfb843637ea72bc3fd05bd39460f884409c0f381c3cf4e4f8a32110256ac70315aa179429d4e4d88021e42723c10b25c61e7a71cc4ff269538d61d4831a9c6714340fe4daf899a36ba658ccb105960b248df4cb19fd60b0c7fc498d8d7a26341658cb09c63147406b46638cc619942ad4e2f8d4e123424784cb1ae5389ea669020842f085c0aa4e25a7ee06a2048c6110c2e14da025c30b0a2e024402581049c4303146bf4e1b869252a2706ce0d23e64f948974e0d9c3638341d592349c3744f41d391589c2706bc5b24e118a7a14dc3808d029c1f031c02e4e0d87520e949064e078d0214ea701d50d05864a0c5b14cb38b1232ca252c6a5094a12845b9866a9bfb244c90047c180da1f02026c5fb009937ee38086709bf315ec22048e98d4630044d486f311d213944f64df5907a3522144d311051211626f9c06f0bc612426f8cfab00363afa6f7c52925b2519a6b9c5e51ae537b625284a108812d569c882a985520eac1d3913a85530aa48964913874e0d322c5c33316a914ce299802100323bea299cf71003a3ada26bd1f120020b048e2446f88ae05a42c58912851311bc220413f89ae258c22285332966003409f426f8eae0a24304426d84da09bc1dc4d8f8cea199c6c749c1860a27026f2c017047a08fc14b831f15f9378e03682690862137c3088b8b01b607ec2f84de1a3b6174c8ea4ca1994216c422046f58dea1b826efc7030a7214f422387c31ace06c43a785530d9a19a423a869897d3130c5f4945c90170b2c40593e69bbb15ac09c4dd98b7e4bba04cc0250131375e3238143040137562d78b729ba7145c5b94b358b2e2cd24eac9d513a60052645c4431915373e029814c9b9b18dc0f441e78c6e079a6e5c38b02e1371603580da9b8716ac2c84dc186ba38ea6dfc9a9180212c498a4da3884e368a600c6a3180136de25482688133111404c4db585821152087c0a101460a5c0874db1897e0b249744bd5a87a1edc4398451016a2f526d5d2f51b56123a6d7c4dd088136ae25284409b531fbc13cc279026d366e6cd93389b4f174c0cd8835109e36969df8d6f1799368e18593b29b4316bc5b34d9f9b7607fc32581689b370e3c9444d999b2a490c2ec92369b2b17542eb923c9b230e94a2f4d8f8ca61aea6c5c01d1dc9362660c8bcc9b0b0d249c74d7599d61f940924cb59aea32d47f44d75a99e0b0416491d69ae7177c22041b18e9e359c39f840703611be632580be85071be434d427f86760a0c13f83b891f716c43344479880a11e2477c8fb11de3e041d48f8486030bf4180933e99870d9c0aa441d841a10724d3c595134d309e1738cc28f070fe43c145698c6215a2503c5b7140d02e600c80b884d7041c1354c098d4653c2384c53f0e112d066138c0889fb13f45a047bb82121eea68bc445291d2d461fc8d1680d311140344add96a22b725a5c64b1695359e37f942c94fb101453e49a1880a26823f8c1070fe129fe1f98a7e9a0f004c6834d658c7a5402572c70315c92b763088adc932716c44c946138c2639ba070c74f01c1358639f86450e790cee19d8d5d8ef24a926aac107029d0c561d2831480af146c02b94769a931d0c39e9343165a191c6a3c5ad088100d645280350f6d04d600285dc806b006c00e8035000a17748244035913a15ac994801b25024d74946800b089e114401b80350962092c124813506a60ae40ea80b501b63ea26a1c4090806053203ac3a500ea0a5261dc21b07fa30ea69fc33d0e4534ee32186450dcd33fe5a1821b043233fa69cc3a5178d34c601193b492c327cc4b0811913fd2566104820d12b11c2669883a10e12290a311c21b0c452e1e2698b8702f1188e1fe86229a6f1e5c3cc8ac69a631c4c1d04c238c86191436f4be1800e017c5f080f7184534a628586b68bff15e42ff4d1f8b561a7a68eca330d8a282a255c4ab0149345e31c81ea9a1b00440a689b9145228d44b4812b16a5342610d80c905c1324e649805908fe1a72682c6930d6d) (q (ReplayFast.packedGroup 6 0x159c31f863b1c1a2ca4a6d89930aa225ec3738a1d167a25cc16583a91f892cf612391350752487250ecba514392ca655e8ad1090e091c10d83a5074e45747e99129058212f44c98a1515df15444bd4abf957a2b4424382470d12004410d86850a7a2a5c4c289cb025629742a8873926a625ec55f86e7143e02d43628e01074a3ff2568c6890022382c6dd853c957b121c34284390aae19cc6cf8dbb1cd24ccc20284090dce2b44066871b130a2974557812f15792b462ab8439068a0044003800d14e2064c5378a4f141e1c6c09782c117d519ce2ab8439048e0d140088007001a19cc5388c710e360d3449785d90bae43dc489901a925f24bc2ea902303ae43fa497d01f03ae43ea1a6c345087229c438d8557048e24bc858834d1fa524be4978fcf122642b2497c5d321560d347e6471b912a1c6c89c489595de2252339c439048e033433983a9242a486c86c8fff0baa075c4e54673819a155c21c824704361bbc89c90a322623f142e98353152e272c52e80b50aa224ba066c557048e0e941d380cd21623f4ca5f80232081155e21c8247068a086c89094db14e20e94a10448780b21a2400686850922121c2f892f30c7e1d0c339800d0d0a121c9798011092201642f88641029e05a431f86650b7e12341238689043608642a8873b12f61d5c34886e711660cc42118825125a21040d88556957b0d1434286e7157a2cf450a8a0f1c1a130c6e84abd848e0d14412910321aa0e9c1608a0e8aaf155c19f8cce90db091c10d91ed29b644948ef91e9218e0e9c5684673801a1a14246800710da01742488059090e17c43338673061612a408049938f8a0d4c4b68bda90db19cc0068685090e4bcc008849100b217c4320814f02d218fc33286670b7e123412383450d12086c10c8aab0dce51dc496882506621a4c64e94e1173a0e0c3908fe9190e156465248258436406481290211f7e3ff47f783a7259919ce00380610ce62b2c34e4673800e01840068685090e4bcc008849100b217c4320814f1142003434292f302d212442df824704362d547978f071dca4b34799465b866224b476244878d0a0034248848d0bca37b4342800d0c3a123434480110432121c2a985390b5a1c8c38f83dd067a1aac1c4869c890f187422b8685001a12442f28e5f0666383433a82470d120044003821b04320d0c2ba853929a616cc18984870aa21cec20383690706018468988a10f25121e32d8a548667187422b834514ce29ac1998e67089615d453743338cea00442a98ad4848f0d1402c86890022003434283330ce6209415c848713262e7c123848d0dc61b9c28a863f1cd211042f8886d028e397c29c85531691091e4128993173e121c3398333068a016434480110436003410c863d1aca17c47178539028e154c72f80bf06862d241238a3912d226e409690c121960b047db4993890e19cc02c88250572280c2f88333132636bc00886890a7216cc26f93e29327121c00886890ce6016441282b9140617c429c83330d0a214c1a2800d091a035c43689930a2e299c5358a6f0882112c2a98e66940700345944487904a0ae4339833300b2086c0068685043218ec2f8852b1406121c5b980db01ae325428b8dd30dce37542bb820108461094420833d15792dce19986731406121c41280590c7617c429582b900221a145cf86e30a2a2b524b0c96105720a342158ac994da04645164a03866619cc02c863b0be214ac008882514062b5255ec3af20ce4164161907c94070034342848d0f82132c5cf48258666003434288251406123455e85ad09492af63398825001a0ccc3428a03091a2af4a728b72957b19cc41280590c7615d42f84a03868a280c339882500b218ec2f8852b0022283c1998b7915a920961a28a03141e19cc19980590d12004455e88250c7a2de42f88185830a1102412c34514062b2453d8abd0d0a29ac412869114ea1b7c35f9226904b280c1a28a6b14de19cc55e882514ce112c9104ac98ce62af41a28a03141e0ccc02c868900220034342863f281e17c424685390b6637b255ec3451406283c339833300b21a24008800d0d0a312c31f940f1a4e1b4c2f8848d0a72264c34c4a8b974e100c3a14a25800e1a6434f86d51a02342402e4a03855248aa477c00d0d0a1434650486d8ce601642f880110d1214e41998487132637b433980110d1214e45458e0d0432154c1a1824729a51d7e50a8a1d08962842339c33324560d140068685091e36643af8a711cda19cc3448219157e1cec3ae8abd0d622ccc501822d147919ce91583450ebe29c447783ab0666366473b886d155e19e48fb856b21961a14006849100b200443398a251cf6053c3688a098b7631fa477c3450ebe29c473683330d0a003424784912456016410d912b223623bc50186b1157a1d7455f8673281e39ec50f84df05823f1a3afc34524560ccc33c8685001a123c2488e7d0ebe282415c940f14f61d6c53c86b113ee44ec10d82190bae2d8c8c491cb105e4a04111824894131d7c19986791cfa1a14006849124560d1410d8a0f1412175c8e582c3058248fc26f9006944b103473484df1c5928263af8345141e366453783330cf239f473b886d0436450488d856b05820b0c8528fc71bc6450a3afc3330cf239f4342800d091e12449158059043639b43b0875f0756446c4778a090ce6) (ReplayFast.packedGroup 6 0x15a4738890f0a221c340ba899900ee26fc56b883a80ef0d142438247074a15a40588e71104a243c288850f14ea142c534870d0ace1af40ba8999127a016403b8d7b13ed159e10d82e10acd1c3605888250ad2243c28780110d0a39a46bf81ff14fa1b840a18b0b05cd15a61238487074a0d140588059104a1a240088569028e110410d84cb16f2159a2b4c825048e121c1d280b1068a016434485f10ce629c422085930b5e16d42dc85bb14de29b422c8a770a4613c435e856902ea266441f87610e461c3492f4569904a091c24383a5068a39a40ff8a7d14f604a42b44825848e121c1d280b1068a016410d86650c8618f40f38a6f14e2209426d82e1141e2254291855914d9225610d898d1c4d20961a28247074a02c431e8a7103ce192432186890aae209412d85d7203631946a248258162079c2ab8011001a0d1412383a5000e192c638863d14e2190c49781550692351480f85d52669121e0588487104a39c444a83451cdd243e02c844109d616bc2dc8458904b2d5405884870ce61d34a6d834500b2086c53888250882136c1708a0f121e175c4b9921c921f086c4c69216904b121c1a285af0b6a29bc536852324051d3631e874c8ce7016400686850cce17c497a448781620d1402c86890022086c0a381e70882121c2f98b7909962d542b3ccb5141d121e05880590d1200440a381e708820d14006868525ea14ec24386730ace1d844878bbc8ec328b44dc817b147919ce12383450432506c8c091790bb229c22b3c247068a0cac83983a914e2176483541e78d12004470c40b196aa02c4006868503ce1234248856709421d322b3c345016229ac0f3800d0d0a12342488567141e19cc0b485bf048e004400385e50c7e190453d86e7079e31c405a8825025229123a6c0590d1200442f88147088119ce00685af0949159e342800d03ce124424680b104360b8433986df0ace14546ea467380220164344863f0be2051c6f645678d1219ca0f3c0590d12079c2f98b010c7e159c339c7eb0e85159e0f380590be618fc008800d068a001c3a68c7114d61a1450786e7079e02d480941e7802200341a280070e9a31c453580b100b229c433985af03ce19142208567141e02d43b0872f14aa11f4a728a6894ab086c658901c8ec301642d7890d0881159e5e7840b0e5e2a4c5d141e7816219cc2d7834514e229ac008800d000e1d346388637043629ec2b383f905c22f3c35e92ff124620540b6812904362b5c1fc834500b2079c0bb87608ce700440068345000e1d3463886890a7a19cc0aa8a550fd6159a52ac0110d1214f43a6867302aa086c3988a5505c225ec5d4828294ab02c41a28a6b14de0044344853d14e205a4041844b14ce16e438d855700b21a1450782c316da1b8c3c58e4e8e9b02c43448b49090e1d346cf9333080a37d23a6c0b11cd21a240a181410e85121e344801115a2050c29e40b1868a0044003821b001a1a1424380b1157a2cf43a686e714aa29ac6388a0f079e2d2453891e316da487490885d922692db61a282c11fa2407412d90249693016432085f28e9b004410d868505c2350c3a64a5581622cf4243868514aa1b9c4134b3d802239a40a78a978e72053252ac247152e536c59e83a9242a3ffc4b98a54957b02c4243824700221a140ea814f029a2c0439c87eb0dce159c4138a97157a0ea459ed1311f8a2d0c52a4abda9b644e44b9817b143d2a5e123821b074a0e9c8ae91291fa60b0c52ac4bf1429209e1238b3d074a0e9c8b147eb84361a141708ad7179e19ec36f4567868a29ac3428a0f0dce0f3c05a8fd1203a409412d8ffc8163121c1a280590022001c10d800d0d0a2af42908ad10162064c5358c710fd629c42f98b010ace18fc5378a7b025a166c4138a0f0dce02d45b6482784360b8455f86bd0ad315a452747eb802200341a28ad1000e31c453587eb141e02d44138fff1f8a17647fc4827868a29ac008800d15a2001c63887eb141e02d434485bf0a7a209c54b8a4f02562954577c25b1f792a5e1a28a6b00220034568800718e2283c05a86890a7a1a1439c93530dce0f3c700825b2039209e5358a0f016a086c3428fc11fe604ac1618a4f104e40923f5c5bf002200341a28ad1000e31c402c821b15ae2afc527812b0fd6295600890ab1f6212f49a990a88fd705d43b0c83b1331030686890a30bb24362058cabd15a2121c1238011018216fc42f8761157e02c4a6d835314aa26f40bd9131152e3f12058c0110d1216fc29e853b0b52091c02c821b074a0e9c8ae8fd322520d4c52a89bd08fa12f40588a531c1a24ec28b87ea957f086c57747618b7e091c008821b0ec20e941d3915d1fa644a41608a9714291d8642f80110d1216fc29e8ad1048e1a14a6d8353157e0ea43b08fc519a21ce43738a27168644d255fc5bf15a2004490a8fff227205ec4e28a97a6a612f4706485f848e217c1d283a921b1217e12390a3074e42c2060cabd15a2121c55f8dd116922c0454b89cb0162252406080b5143d030610d868505c2030466f8bb281832f3c10d8ad7048e0d1410c83030cf60b74060885e960301645804b499ba22af4243824700b21a24008821b0d0a14f40b485f31c1a18fc5a482e115ae2f3c36f867b0e852d2634286e71652130c6564b29a2060e9c86a4abf957a2b44243824700b2086c3428abf0be6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c40a6893303f2510c53d87950afa1104060817b0be6091453889db0c56161c39e871b221e0b0c15d92ff124a30141dd829d138227da058c345149e091c02c8011000e0034058812b06a631c44cf8647017e2b4c0bdc34514f60ae403b8059043603042f98a7123c60f3c3608a6b0a1e29d2060c00d0d0a1f04266851701ad02fe4cf80770d121a142ab88531a9102c610d90c30117022c16190cc8117091c10c90bd215e4354a8587b3004640ba03bc3450022001c10d800d00ee0d3405f8dbb16aa064c638808b149e04ac05882e1141e2fac5a1817b29fd02c61a28b55017e022c05880590c86030434484cb088216b41018a0f281e1cf2101c34516aa02fc02c80b10c86030426584410b5a11fc003800d00ee00440c9808b14ce29dc35e86890e7a1b4453a82ef0a09022e03b8345000e00340088b55032602c402c80bf08fe299c2d2834d1b7631c432180c10e722afc3998a7b141e29dc1fb863906fe080c35e84cb25fe110448f85a926f229b43a483790e0a21fc0458a2c84072d541a2834d157e283c0ffc21b196902fe1a680c100ee02c410d80bf0c96136c17084e110be159c50e820303fe3f12270c21b0162030405f84db05c213540f3864b069a01dc1a2843d141e2fac5a1886d02f70b0486a40bf869a030403b80b1048e0d143448011000e086c00680bf12b205ec29086790a7216fc6b288ef16aa064c5378c7114d210f4533859b0c6613fc28090a721863ee46ed82c109c201d2280c34d21991386305934a8407091c1d2820282f715a40088077017e0d3406080b10962091c1a28059001a1a1410c86730be211042ff8349157e1c3450e843d1c1a1bbc2b58aaf139205ec27080cd0a022f9488482290f6d1bbe12386ef074a0ea490d443d8022001c006843d03251c361a680b10ad201640608673088217fc278834510be1a2410d865d0e761b443c683690df30e0c34d45058a0a2e4232ec5b30ea22d4c53645ff8d121d5439f45b58f8a25b44c04569818202c402c8689296639aa2b3c21b05c20d3403b885f104e2d0c50e434d80ee02c4008834d0ad1133ea4d84f0869b03041a685870ce50d36058864300b2096e2be8440838f0e0c34f40cda5ca092a060c0770162004406080cd0cce35fc0e3834d029d071e0588e7100ee033428680070a220174060821904362aac450825b0cce35fc1238abf0ace071c2b1899284b70d1410d94db1e223bc412d8f0a869b00440a6873329d1071e058821b01820b8406684cf0a1a144415c8e7100ee12c41238345157e159c1a98a4f17063832066c21b01820b8405886d500b2033423f864302eb360422040cd81620304a0780770d120044066864b029e2afc3a140cd81620304a07834c818301dc0588059002205d406685570182071c2b4c6f9029d071e3218df909d5033605880590d1200440f38727160a13aa060c17501620164060847f0c8613ac2ff84ee81830d14058807702ea071c06085691ce21a240088727019a1c6c4c28aaf025a0d3432589ca8ad30044003800d03260d34321864b087b29bc0968c70869b016434484eb19661cec49f8458818302c4738834510be283c53880c105823ef47d885d91f81071e0ba80b11ce201dc1a280590d120044003800d03fa39a459e8aed1d4214ec2ab81c710be31c45078a71069a1c6c49782c115dd071e34480b11ce2004402c817503fa2bb4750853b0aae01dc59e8247068a0d4c0e38739149e2974066871a838f02c43248e7282eb02c47388077048e1a2400885110a1a05d40e38b3d087a1cc42b3872f0e4e264c2ab4567800e01741a28011001a217c3fc819314ce00ec49e443da9d202c20e3c0b10a1e39c400886850dc20b9c9a981c68407140427041ffa9b602c425882470752209c42f880b1ffd071e0ba807701621444003850d00ba39c41238345038e1c6c2b38a71130a2a044a4803b10b5071e2ab80b11ce20d145aa8a0f05862db20bac07701621444003850d00ba143c333821b0432080c2128427038d01de03b8e690d1202c432581ff028629f43a1407780ee05d421e912c82eb05d4058805904360b845bc86d509b62824220443d82ea01dc058856916aa0d1402c821b141e26fc1608b430a2244943a684db0cf229c422091230b5e16d421e456980ee02c4123834500b2086c7e98fc3074e283c1618fd109b6132c3a684410cf229c42d785b51f9e10f6537852314d905d603b80b1068a01643448011000e086c0068e7102ea2d546388a71141e082431683f50ad219747e68fd303d23f0c6cb85d30b8a2e1416193351fa2079c393843d121e11fc7e584f50a22143c5338863127a29d423089c68cbb15a40ba834516aa283c05889bf058214442ab81e7121d15a61a280b11ce22d54538817500ee3f1438d89bf03ce14444874567816239c47e2871b1396287c05789488a030e9c1608fd282eb2d540ba44e1848e086ca1094da887b1384267890e82eb086c17086bd01621b54a078e71068a0044003800d0d0a08646388a7114f629d410483f9087a124c2fe850102ea24f47ad88ed1122127c243c07113d910f61a280b11ce229c415c807709620044534850b121e190c0f38557069a1c6c0aa843d06920d6c7e64175a81e29ec10d82e10d7a144432e890f14ce190c59a8a6e80ef02c4123834500b2086c24383a5104a) (ReplayFast.packedGroup 6 0x1e6403d86bd00ee0d1426f86d1018e39c453a893d14e2142428289a714ce16c453641a7868a063c53d873114ee1ce4537859900ee01ec3c68011001a069c459814f03a2036c06986d118721a6a0e8c07b0d7a01dc1a2800d0dba1b4c53580d514ea30e427d89db16fa0df20d3c011001a0d140038c71031e29ec3988a770f321ce4537807b0d7a01dc056824706d60e141c08193087a28b40d383f5141e073e36e86d314d629d427d8b90834f18cc10481eb10222e143fa885d064e1f820c7c07b0d7a01dc0568247068a1a240088007043600343c0879502f6283c16d808314ee1cec4548c71041218e41fc92ff123e248c9b09379102a2d44094836906d60e141c0885d032628b41948ae8810701ec03b834502f6283c16d83490d7a02b40088007001a1d5c39988b314de04a4318808303f631c41fc943481071e0403d807700b21a24008800d0d0a020c29e85390be616cc6d7848d1ae6145436f408380ee01ec5ff834514de05ec3c080590436003434285f114e210c40419121049a207c955818f0882134c5c38c5314d614642258a66831f091c1a285b30ea229b42918b93062d05ee3c0807b0d7a01dc1a280590d0a0ae41fb8c170dce137c2738e71088229c431592ff123e4de43aa834500f601dc02c84e708821a240088007001a29dc39d85af034e064a060c345149e283c1fa807b0d7a01dc05682470022001c006821903d6204440987f510860b341a5824513b630e40dd88990325022e117823115f901ee03d808b00ee1a2400680c102f61d0c326878f174e036a0bdc07701ee07ec0bb40c1868a01ec535808b00ee02b43448011000e00340bd8a7b0e861cec07b840502ee05040c9818f1c42093c61a893d0182276a0c7c34500ee01ec0bd8a7b011629bc535862f015a01640068a0f01ae0f3c1fb92ff1242225c0438a670a3616dc220417b801a1e446938b7480f7022c03b80590d1201ec3a1940f0c9238b4206899d016317fc22040978f320cb419287bc80f70d140458a6f000e0034008809702ee05040c9859b00ee034450784051c5a29ec1fb8631018e24f4176864b00f602b402c868927c624fc5338507007603b43eb841d26c222b43c2856f0a42170c2f88a70812f0d2403d8345011629bc03b80ad048e01643448011000e00346388633012e38b453d83f916a2205449193e325fe1d5c459814f0b7636bc73887270aae29c440d871a812f0d140458a6f002200340038c710c6601ec03b80ad07ca108c2128407080607ac5078b85102a248c53d879514de18cc10480590d1208649f192ff0d8229d43498d6713b60cfc3bf82eb145a0ef4a7b407b868a022c5378077048e016434480110436003410c8129012e0d4c5278551016205dc21e80f7070a12c4738872727c622cc53885bb134a108c201910f0e36138c50780d301060b0c078856b056e07447d2927313ee266403d841a82ef086c344899f080a1cec3ab836881ef00340bb80da81630d14123809706a6293c03b8059001a1a1405880f7092217c43208a0302ef100c5d340f782520d14123809706a6293c045807700b21a246d793e30eae16ec4598405087902c6094808b00ee016434480110a7205dc00886890a7a179403b8059001a1a140c740978252022c03b8059001a1a1404b80b101ee05ec0c7c48d16b2145c199844082f7022c0088689012e03dc29c807700b205de6d785b327c503de03b808b068a02c434280590d12086c00685f10ce6124422093e30b661d44a7e8a6c81631a14344800d09ba1244320863f1516280a04bc345011629bc03b80590d120044003800d0aae1c9c29e85f31692280c6388ba70262100c527408b848e0d1402c86890022001c00686850116283c04b86650c8618ec323866b18e22e9c2128403149e02c4094812b06a625c40c7855681630d1404b864514f601dc0568011001a001c3238c7116a22054491880f1116190c53580b10d7e29d41fc863b14e218943c2875b14f21aac53484f708fa17f424c40b1868a022c50780970c86191c5d38403149e191453d8011001a001c63883f90c7629c4332868500b219ac3128077015a091c10d92ff23c6248c1a9881516a1025e1a2808b141e01dc02c8097088202c428e851b01ee044e680869c81630d140588a6b0116283c6938a7b00ee02b40088007001a2d6406a893d03f22fcc0a18c3513b6064c060ca7500721afc4e340b180b2025c22084f5068a022c5078d2714f61e5403b80ad0022001c0068daf08fe1444287850b189217cc533893d14ea29a46388a71041e0bec2fe8639016225c40608b891046168c3eb8a77170a1d5c5a88129039d03063428219090d02c610785a500761984598882c812f0d140458a0f1a4e33b41a2808b141e100c45480b1174d022e04580770572003445480db017e02c42128423068a001c00885af032616b453b837f0b5229b463882090c861ce453d83f70f2a034c4ce80590d0a08642ba8cf50be2123c5388841012e17ec4cc89f7067a05dc089839f117102c62d6805908fe086c2be81c706d1022e15c8077068a016405889710b5e022c05f86471bae1104206817a817f016400680db133a190c220408b868a02c44b88a4f057201dc123800d06a6091404589db02860e3c61c80d281630d1452783ef057201dc02c8689002208640ab820d06e2)) (q (ReplayFast.packedGroup 6 0x1b6412c8b83022628443218059017e25940768511192103b601f85a5041a0dbc056803d001a034c49a81f30a0e0bdc07687db0fbe1fd40ae835306aa3cb47898d6308420eec1cd83b1141d044e03986430ac612c402c8689281e044c5c186d906920964433873c8227053c2df80c900e6158c258803d0436536c0e880bf020a228478287f325d23c2c2f592dd1e19041610d821905fe28943ab828a817f2e3405f407380e607440898073029e07ac26f868510a6032410d8105017e3c2468088a083d716fca6d86430962016410d85ed03d2471c8f0944f23b907a62b984e2829f034401e801103d21532039c11300b228440398105141a02fc4b2814f04364314784812b007626d40638934817f190c02c86890b5e26949898441084a134c9f840738226536c02c821b017e16bc03984e3141e52ec8e340bf8226536c3218007043608647078b6712ca02fc4da81eb238e43148f0916b1efe04ac14f8d9283d7016410d868510a615cc2f68a1f02ef37848e94113822600b40bb80ad0c8600f40b9800703a2283c508807312ca383c2d280bf136a18847268a272542204443c846480e702b4321803d02e6016400385af088202fc287850b0a2207cc0cf81891442017c49a83b1143e2654300838f09160eec03941d1800e032402e817b832e017a089c1770d1204140e884d30a1e134428881eb281e340439e89a5022622840bd41eb8d12283c5088a0d126a2c840bd89a500762592044c425011107a6068877283a3016432184410b5a04140bb86890e7a503c5078c851641041639994e9020a073e1fd83b1085a22ca0bbc39702ee1ccca748105834e086c2a8873303261ce432180590882164c2d48575020a28945088a2312ca24d41bf8507007625ba082c0ad007a05cc02c8011001a032406381051422289c4da8a190a9a06840388095254217b4509880f08f613fc3018cae834f1ccc0c98739015a00f40b98011000e383c030805d0a9a21a4288865f1446259451389b50b420dfc9508d210e95064e32180590b5e063ea73844082ef0e5c0bb8643007a01643448011031e16bc22085910a1e142c2888193141a294452f8a531276503c068879b0e7a298c2a689bd134a18e4295802d08c6295a0c9c1a70325063e0bb81930c8601640c7844109a6143c2888113034f0d4c9104113800e01740898a0c831f05dc0c985ad0b52063c5128a0c831f063c06480c712ca04ac4da4193a1ba433c1d390f4831f1a24003821900ba32745128a0b0e46126a0bdcf2306a63b9a0bbc059029f134465940cd8eaa1a62062c7550d3d030628d8916807b2d5401e408787ba326a042cd1d1495020e1a980cc80f71a2462586d127c501de006850f1c6100f603b834500b21a24008800d00f6020c0a7878b007a305c220808714ea1b4406d899f0afa021439f4087868a1a24041805900f6053c3c58077007a305c2208ad914da164c5278a0f07de02b41238011000e003434286e905de1b8c26f8e7114e214ec2ab8353048a276c043893d018e0c2c638862d03d60304408875707124de453b83791459021e1a28083149e091c03d8077007a1a1437486e309be1a2402c814f0f16305c2208ad9002239c429d855706a629c43cd8a6d0f1a003406e820f0a124ecc4d3857d14dd00f61a2808300f601dc169814f0f161a240bb873f0eae1b4c53a8087018a24f405686bd02f6276c02c8011010a110434282191eb6271c476803d0fbe299c4118513090d05ee60e87e8810f0d1403d814f0dba29ac0bb8a6f0c5e1e2c34480830e7e293c35e8077015a01640088007001a31c41f8813103d6204c44b808714ce16dc58f844082ef0d1403d814f0dba29ac3698a7509f61e6c3c58083149e1af403b80ad00b20044003800d0e5e29dc1b9817718e20354104863707e2338c53383cd0b4623cc47e8893170a232426281e908f6171c2f98a7082ef0d140a7872f14ee01ec36e8a6b0da629d427d878d0d7a0044003800d034e375c5c88192829f0d140418a4f00f61af403b86890022001c006868514f61d0c39e879502f60fcc3ab8a0f05a60b6c1dc83bb029e03146eb80d1127a064c53586df26021a4c4ed8c8306e2249417b8c04829f0d1453d817b141e020c344873d0e8616b452783f300f61af403b80ad048e01640088007001a1a146388179170e18e4064844125fe29ac2c0892325e620542ab83531461020e03d86bd00ee02b41a28011000e086c006818f0822020c53b814f0e7222a453d8c7102f618e450792ff05b6247c491881516a204a41b48385276e064a041c3450e62020c53d414f831e01ec1a286890e8a1cec0a7940f0da2283c1778a74829f01ec34487450e761e340c78077068a086c006814f02ee0da406d83830da6276c17c8a74829f0d14535807b0d121d1439d878b14de16640c786bd00ee02b402c8011001a04a41018a67039e069c0a78b1f0b7211020e7c685141e1b8c175869513b5069e03d8077068a1b4c0628a7505f624f20c7c07b0d7a0d140088007001a063c53d87390e6229bc53b81a71342267c0c9835f039e0dfc106899f02521e642cc807b0f1a1e2c35e8077015a0d1402c8a0f182e11040e88a6b18fa18bc1dc83bb0406299c30e85b10be2378c5368a710aae148c38d856f057e301445a42038c5e112c04388b10ae10746106899f0252) (q (ReplayFast.packedGroup 6 0x2be07481e7139e02bc510417f80b2015c2dd80bf0c861104288850b0a1e13d40398143025200f410d800d0d0a08641ea8195076219ac3b983e5084e1004370899d05ce161434e8a41005a4d1447b807103ce2a9c5618a83156e273c510894d0b3a17ec3ca862b04122f1205fc0570b7601640bf8441016302fc05883d5039105fe0bf80570b760164344801104322ef40b283e3166614e4367877e83cf257437888ed0fbe22440778941128e1f744a1417f800e079c288805f0a16143c00686850432028c5de86b707c205fa0f3ccf300ad0726039803d002200340f8863d03450596285850f00ae1a145de871729dd02c6039803d002207c405f815500f70fec1d8405782ca02c4039807b08e2015c3328675007a07240f684ce83c71c240dd8a34839301cc058803d0afa355203dc07b0392015c03980111596031c0a6869f03a30e0ca70407b8162199433a805700e600f4008800700f616bc2bd805d03a253841c1814d03da188427841db946a28b450589f3051a057a0e8c0570d3d01ee03d81c882cb02c402b816500e5072602b8698831f1f4c0d540b180ae01640588089017e063a058c05700b202c4321818e833f109c21783b082b706fc21383b081630164344873b27c62d040fe405780b21a2423f850d00ae07f439d405780b211fc0398129007a05cc3448011000e00342dc85b10c3a33c43f88d5503de078c0e8838300ae1cec641830901622ac44c48aa903ce2b740cf818b0146181c12389ad267606f452140b1807a01cc02c847f0b721fc40e881eb15da04a46aa801119e20e0c0f786890e760c240f181db0162067c23b85b10b721fa40e081c9109a25f41d7815a83b72ddc2d885b9007a003434281890316123c4438247154e29b450c897d13fe0bbc1f483bf03b5091e23b81c98c3a16c42dc80590d121fa4217884d0e461dfc0af8709022607220f5c6651ce5079e5bb8ab115522b0455d894f0a12269a043c0870679078e344940f0e7507463448073007a016423f85b91aaa07bc34d83090e7506ee38483a10e162aa2082c21920e247ec195917e80e70164082868900e611fc0e780bf127e1cec20388b327c61b4437c410580b201cc23f86890e861cfc324893e8163143401e80590022086c0068219035209740d18089085e192c1458477088101ce058810500e61a240d3c7fb0e7505d64468b4c820b02c40828175032716ec34f417580e602c4324810502ea109402c80070882195498941758d121e440ba873f030b0e14459417580b216ec4d28be108810416058807300b21a2410d838f020a07f42dd8c810d12101c39f410581620e3c33a816c816301cc0c280b10a2205d40c984010209064e0ba81cf0d1201cc3a14175816214440398059017e11040ba817b8d12317a0bac0590162144405f8441030a01cc08284070bfd0416344821b06d205ec39f40b1830a05d4058807308b200f43448011000e086c006805d020a1fa4a708427085e15441d880bf0e8605ec3c88c170996081454681aa830b02c403983ca82eb06143448073016205d41c1873e82eb061400880730d1214f401e85eb03ce02c422c800729c2017434c851102e906160588073000e1a143ab8693030a142c288805d188d05d637984e88163064c0ba80b100e6069c34f8757030a22cc201899c834f05d410d80b1034e00f20c9c175039e086c058803d0022064c2a681a783e631e41b4419380e602c40ba81cf017e016434485ed1b5e137c3aa93e282eb01cc0ba851102f61a7a0c2c0590d1200440f3818482f7016434487430eaa07f20bac0b100e61a24006869d02ea034ca07874282eb00f434481f306121d0a058c21b01620b8436a869c8163001c03080b1114201cc008821b001a05d434f817b0b6a3b8c7708eef1dbe3aec1d383c105820d6c1b88a11126a27542d2850705ee17d43a78eec82f71a2441e874282eb1a74287807308b2016434481cf017e110427886d118bd040e3448743107a16d2076c1cf0e8502c60398059043614440818427085e15441d880b1017f00f4008800d0c7a192c0d5407380b2190c0398c91117e01ce0cb80bf00e6001c321803d00b2004410d800d043203b4220850f0a16144402e8aab19521a6405287570376109c21782050762053e91c81aa822725842158a190232282a01dca1112ca00ec49a40ed8b5a19d405f80730c861a242bc873d190a13c205fc0730c86016439986990a1e32cc2674073807a0044003821b001a086403985510e66073c0c980bf07060a2c4598e0f16ce044a05fcc8d00e7190c02c800701da264407680730572190c01e80590d120044003800d017e01dc34984410e7a16bc36883091c1e2d9c5908113884648e42a640bf8c8601640ba80ed017e001c33a851102da0172076c0bf0c86016434280ed0b5a1104287850b188e1a72076d4e3017f1d5c212868903a101ce3448113142201cc07680bf12ca053c0d3817b084a1d5c0e8c69906121cf20d3c64300b2324a0bdc21b043206ec213842f06160ec449a8a0f00761fcc782414f843608642a8873329ae1a7a076c113142202b401e8173000e086c01680ed1c1e01844b289b50b4a053c50681a707f60e0c1b4414f87e204ac0f1859e81db190c02c80070b5e1104288817a80e701cc32185630962016400386d904b226442b184b100e6) (ReplayFast.packedGroup 6 0x164220859303da04a4003868504321b8c088806103762b2c1bd880302ba1e4c3fb8a33141624e43df84fc8223015c066809f029605a405786890e42322402c803d03e211042c981ed025210140b980070432074452d830d005a017408080710386041424d83770f4a05740888a650371041602b94d31466290c517837f09f225ba066c09f007a016400880cd03e2096c0a840cd813e02bc01e80590d1203342df818b0c82110408287210e7e2b642ba856303c60ebc83890a1108a41fc2a7909a820b016404f80cd0c821104057868915b2326a066c0af007a01643448011001a086406683430e3e05d422085b1020a246c0d44105a9aa2352066c6891ac2027c082840900b21104344873d0e7e510c2d586d30199041605786890e42016410c810502ea110439f8ad90b56078c1d7869f273624ac83f903104b236ca082c6891ac2027c01e8189015e1a24390805700b20034220873d0e7e2b642ba883d03c6035c04981052115024e10c83df01261dc204fc03d0d120044006809f034606ac1ea83b108020fec39e409f80b2027c31d84410afa0652082c2190686076c0898104832b086434480af013e197c38f83430b7e001c02c81650c7611040f1819503d60ebc02b821b001a1a142a8869f0aea21a40e885ed01b601742468095020107ae1a480570ac600f410d907120ca428483f83a70a9e0d6c84d869f1f5e15dc4348dc4832b027c32f80af04321a2438f834303c6422c057809f0cbe016431d844119ce1a2438f82190686078c02b803d001a1a141d781950aea17b4686848d020a221c0898d270da61ad20e3c21b29b60e9c8e7417f959225c204fc0af007a1a246aa809f038e05fc39f41e78042072619594d882ff00f43448011043600340e781a10e7605fc72541c7815e027c01e8d550d12004410d800d1736073c2a881a10e76070c20388fb038e0ee20ddc2190686015c0b489d71062126a04fc03d1aaa1a240e4873f04321a2438f8343002214e402b803d00b2086c0068685039e15440d0873b038618fc20385ed0772123404f809501aa2f3c49681db037633ec7f041c9807a35543448011043600345cd81cf03421cec918817f880e10b41b441658c7627820adc057007a03fc6bb8dc4829300f4008800d29a1021e10c8086815f05fc0ad81c9029202bc01e8011001a08640b281a907c6079c19e8791071218220f3c0590022056c0a4803d001a05940d483e30efe02bc0bf81c908821e4434487230b62526a0b2c1e702b605fc0e4805902ca17b20f3c0af02b605fc0e4805908821e4430e949a82cb02bc0ad817f03920164220879102ca00f4344821b03ce10b40f581ed06d2188439f41eb83ce10bc00680570d0a12340ad817f03921e4410d82dd0d561b8a0f3c15b02fe07243c8800d00ae1a1424680af04361aac37181e700ae056c0bf81c90f2201643bf80af0d1231f41dc81eb0e4623eca4d41eb87121a6a0b2c14900ae00f402c8011001a05940d083e30efe07ac2f68dad2a6107ae34480110c3a15d40a385530b79079e16e82ff05050726326863f02c905fe05786890e7a05fc0ad80af0d12079c0e4873b0c8e032a0f3c6891166052c39d41c980b21a2421683810e461dfa0bfc15b029202bc01e80590d12004400681a107c61dfc0bf84411896032c39181c9070215f445941c98d123374625417f82b60594057868902fd059601e8011001a068c0d583e30761056e057805902b6059422081c9007a0044006863f080206aa0e4c03d0d120044006817507f606ac0bfc63b0e7505d63448d6082cb056c02c84230efe015c01e86890022003433281650aa605fc6d685ed02ea06aa0bfc15b007a059402c84230d12004400688f7034205d61fd8ad882cb0164211877f084a02bc34482191a7d056e20280af081a339a0a2c331202503be02b821b19aa03bc19587c720de0b0483140ef843246a467f91a1236e46bc5a7917c81d3015c01e800d0d0a52f2057c74f015d02fe02b803d001a02c60fa80d4815f00f402c8011001a1dfc1f183d7034206a4039c6411365015e01e80590022086c0398057016202bc05f81c901d2051422085ad01de11643f881510efe13c456b873126b105160a286850a1e34a20a2c0b1015e001c05f80e90392016435683e10efe03bc220851100ba3172077c75100ad03a65de80bf0392015c02c89b2817f03a405880af000e016405f864300ae16b4220851100ba143c61b40e9816202bc0038059017e190c02b85ad0882144402e850b0a1e003447b8c5d014902fe05880af00ae01cc01e8059001a1a146aa81f1031602fc97a89b2817f015c05880af00e600f46aa801102a21cc40f887f108b213ac173850f18a502c602b805908fe02c449f40af80ae16ec039803d00b20044003800d0d0a02fc32181430882143c2858511015e028c0d08bbd0d6e0f5c0ad40af80b2015c2dd80bf0c861104285850f0d0a02bc1ef86b6815f015c3ab877b00b216ec05f86430882142c287868504321adc0578809056d02be342805900ae16ec05f86430882143c28586b7052e0594008803d00e6050c006817f035616fc28884f5028a1d5c258807102e200b40578941128e25344a18939187e16740f381750572072c8f840af841e02bca0780e905f61bc441c80ee81d32a9c5618a83139e2a3c3ca8639167d)))) (q (q (ReplayFast.packedGroup 6 0x1104323863b1b8a1dcc0d54073809200f402c801100e616e422081f5017e015410b816a80e70124057803d00b200440068073019a1d5c2dd84410c4a05240fa80bf035630e431f8057007a371404980ad0d12086c3a180f70806047c35e836907760f6c094809f0f2e03b4088807b13862a24533875d0f050336039804900ae00f402c86890022086c006873f0e760e14203836917f607b45c589010c7e068408f84410386058c0ad4073822601cc06641138112012402b803d00b2003406d80d703ea30e40c98440819b067c02b83fd191e2e9a039c0730d1203340e7873e819b01cc0448057009200f43448b8b12021cec61c86d30d3901ce0cf8089015a01240578057007a05cc02c85bb088218940a581f50d2637141fe8773174e1b4c4b383b10d7a0eec1e98073039e04a404f879701da044403d8a2f13862a244ee80cd13f1044602b803d02e62a7c4e28a3313be03344fe40ed807a05cc4e48ab5147228044f280cd841207941fc837505e2331a04fc057153a2a1c559807b8b2e080a039c059009200444574049815e086c342821900921d5c039809f0d26067c145869700f62d9c0df86b480f7012404f807300ae1a4c066803d00b2004400686850c461b8c07685ad03121104323864503460cc4089874f0ab231ec03d40ed81da015c024809f0d261a1403986230dc6033401e805908020ffc1fd812f066235542da84410eb24402076c07300921d5c04f86930d0a02bc24586b4813f012402c89b300e601243ab8057007a01643448111013e37140a583fd0ee62e9c36981891aaa03b204fc0490eae0444003809f00c201cc066805702f630ec56588a1125a1d3c763417b813e1a720a5c057007a003434281f501aa37141fe8773174e18fc6a8412f80e6015c20083ff0296193a04fc0490d2201642db844100e603343ab80570d0a086409783b108020ffc1fd83fd0dbe0cc419e874f0226027c63d8d0c8297012402c868903121d0a097c0af0d0a0f4c35a4073802200f40068073035601243ab8059025e0444220412f8eaa0122039c04900b201cc02c804903121d5c01e8d5502f622cc0a580590092062401e8d550eae05ec45985b5019a04bc220414b8d12052a0bdc03d001a00440d08057015e1a14211817b01aa024c0bf923082f700f402c804903123554066817b0c7e101c22085b5025f16cc09787510cba441486b83a721c905ee02c80490312015c0b4817b0806255a0c4c63b1a8d05ee213800d002200f40d080af00ae1a140bd892d29f204040bfc0950d7105ee02b80cd009200f402c817b201639942f489ae82f7012401e805902fe17a422085ad02f505fe02b86850dce109c1f280af007a05cc0088007001a05fc7fe9025203240741d383b7097231c453d93571b9905fe02b8049015e001c19886930d22018468988a11d923b0476184bb076d05d602b82191fbe2e847ee8fdb097628520aec737114904460898057125200f43448110822700f40088b12822307c40fb81f5116637d203dc219068600f40c483d500f63432066c219019a1a3482440cd8e0a012405782190686027c0668aad0e2228d2066c0490e0a027c09780af04320d0c06681110a9215142a3858b0092044c097c03d00b21a24008853b0bce351c29c4113815e291c3cb8969009201643448113088224cc097863b029718fc3a1412f80ae28cc01e8011001a04bc323872f035626e4525877302562d1a097c057146628f43148685001a1244106868914721d0c097934b0f1643dc25a90fc8227015c2db85ad08ae534c92640cd809200f402c8733019a35540f889b2822328a4530871314ad027e02c80110b66027c220898f0ab5033610c8705068601243ab8057007a1a24008821b001a1a1439981cf06d21cc420284030356036c373809f02fe14e40668b9f143a2d4c50c40cd80ae1a1437382190e0a0d0c19789b9147202144b4812d1651027e01e80590b6611042f3855a809302bc01e80590436027c0668349080a01240e78369085a0e0c1c0811103ea11040898c7703c5044e2c986890e42052c63b81128297086c10c907f20e241948509053074e29dc4b889db04be234a089c03d00b21a2400883af02fe062c47b853b0296347c089414b800e4e32089c11302ba05d4587814b1e9105d602b816921ca48cc9208f2b0ad605644c0414b8226057458783a71e39044e10c918d23720e9c8bf41118d1204166f48087907a1cea024c0cd0692027c0578057007a0164344800d0d0a08640f881ed029611040b4835f00921c7c2de808708ba078c0888105075e062c0c4849102fe0574089802319b5057610d81c723dd044e0828057022605741958b0f14663b1c79e84bd1e85057610c8fe12372502c8bf4113a46648ec214900a820b086c10c907f1db641c48329053003a0412088c049019a016401e809f03e211040a584770b790416850940b1f5d012604f80cd007a07c40a5835f00b211042c98057025202bc69b82190b6204141a188d50e0a3274016804902261d1c4c0897912ea262c0888954822734dc02b8a9b135a2ac45428ac7022318bc30686c2820b033402c803d013e07c4220859300ae052c0b481ed080a02bc344800704321c84644811117662ea402e88a10f260412088c057019a027c0a58169015e1a243908c89080a00f40f8873b0f22) (q (ReplayFast.packedGroup 6 0xec35e804909ea015c01e80070436003434282190dc6014c55582ff00aa02b43f4875729ca1a6428d8b1f1906016403880a3031601cc03b86eb01d6239c49393b7129d01de5bb804909ea015c4c38a991582201455b4073951e03ac4a1405980921a14a728c3080a700ec02480c10436015c342803b0dbe1b8c2058053068e0124039869c80a7012434e8513009200ec07c80570d0a1b8c36f840b000e003434d8757077235f4474403b8092015c01e821b001a1a1405780590d3a146c289803b05c203540f988570d6d00ee00680570d0a012405780590d3a144c246851b17460154044803b0022274c06b8915184e014c19880770e5e1cc449681031d75016605780550092340402c851b013d016601d8a21002201243338057007a05cc0068059126a035c1028791136a24b419889e9144d01de0088057001a30cc198403b80f6012400682b900ae035c03b803a813f012428e830b0d321d5c3f440898092015c688407b80ae0ae4024890d03fd015600880490cea4c4c4d28c2c80a7004410d8ec51e1e3c6c7a389131dd5004602486fb002200ee34280490a36086c10c869d0d320c2c3ab828b007303f457c80490a2e1a14219401180220154029804909ea015c01e821b001a1a14641890105c20cc401d8c990a2611ac23a848d184e01ec809892d007207bc4a28931126a254c493894d036a0bac31a83f706f6238c97c936107761e1c1d88399127900e602b8039142a274c48a8f3b097a3d0201cc057043602cc4bc89df00723c3c1608f1a80f70044024805300aa00ec64c84750d12070434b83830e7900ee02b8011043600f448082e100aa0cc4029807b0076086c17080070432022402e86991d8a3c3c7948f1b1e8e1d5c16083a70516067c507408980921a1403940598092001c2128427152a1fa202ac0490cce1e4420680548077086410d801100ae00f448082e1066200ec7fe8fdf00b23d3414f8cb513dd016661e80488077015c008821b007a24041708331043201ec01680530092001c0068c2529ca1d5c145842f095600ec02c868504321ad4599877f0e2e23dc04f83af058241ba01dc21b05c201243428073007501ee02980490d0a01ec03988a080f7014c02489190022086c02b803d12020b8403d81ef00aa196a03dc21b05c20124333805704321e441988ec51e1e3c047948f1b1e8e0e9c1608a0f0f8e307c505401180a6012402b803d0022086c34286df0dc6102c02a81ed05ba0bfc03d81510e5e2e8a03dc0490e622e8a02ac053007a004454b8d5480a7012402b80070d0a01ec044816100a6144c28a851700be015436f86e308162a4a02ac04900a6128402480530a2e01ec02b800d01aa086c170892d0a2a02fa029c07b011202bc00680570d0a1234024821b00a62c7c02a80cd05c224b405fc14500f60124333803d00b2004400687911c9a0d940d580bf02a9033602b803d0022001c10d800d0d0a1b7c3718ad708160ec41a381ab0342201c918405380ae012428f80530d3902be37d8048811301ec02486750cce015c01e80590022003434280af019a145424685870bda0222066c07b009203a433a8513015e00f4008800d01da06ac25280cc81db086c10c819f14821a72074c07b009219d402b803d00220034342848d019a02260d5808902e1033602480af0cce016405fc5870bd902be008807b009219d410b407b809219d403d80af086a05c2057c057028600f40f7814103da0124333868904360b743a1890d0f2101ee0a1803d03de05040f6868900f61d0a04fc21b0432536c8e6906322de47b4049c023065602161d394d880f7015c02486670d12086c342873f0f222f9c37182dd068e0bfc5f080738a261ada024c03d00b20044024807b012601cc042815502c63942042c07300f601243448b1a80e701ec0248689013e069c1b2805700e6027c3f5807b02d20164049804902c611040748e65007a050432785e70d0a1b9c1c280af0d12004400682190e7603340d080ed01ee235439280bf03b602145cb892d0ebe30e45a180ee81ef00340088049028200f406681a100f61a2404f873b00e6024c34280af110e53e45f186b281db01240a0803d00f61a2404f873b00ae016404981630882193c2f380ec819b01ec344809f00921cec02b80590126058c220803d0282193c2f3819f078e0ec41e980cd01db1d3c33140cd80f61a2404f873b00ae01cc3f5816900b2024c0248163088203a4732803d0282193c2f386850dce0e1405782190e4a02fc0668c39010a33540778b9716861d7a042c059012601240b1844101d2015c342809f00e61fac373807b02d205d467d94d3010a4062066c093015e001c342880d0d6902fe34280af126d027e0248385012600f402c801104360034203836902c60504220863f0356068c0cf867e812701ec02486890126269439d873f080e0612049c07b00922a8c0b880490b7616e414c407b809200f402c8011001a16bc22086470c7606ac044807b0b1a4c4a03dc00700f6024c02c80490b5e110402f858d032d024e02c80490b5e1104039863b0c8e004401e800d03561a140d1819f015e0404049817e80f7004401e8059009216bc2208647001a18ec0d580890346015c34286450ee61b9c0cf867f00e61a242c68b2102de24b4348814480e7012402b803d00b2004400680730b5e) (ReplayFast.packedGroup 6 0x430c23d8335002212c404b911c80230cd407c8cab0212161400841e180f607843d9844307ee1c0c5728171083234b47e144198f5e1ffc3db888908f610648f193fd284250e220ccd911bee44920f0c3f723863f940f0911888230ff41d843f985fe368a180c42f0601036634080d885170a2c8ba43b38d4a36aa1c3c665140d00e6307803886e717ac7234321888e37ea162c447000d0af62888b4a84130824350412f86e604ba03bd1db00f60b1412382bd0e020ea42ec8bdd096205a403b855529150b1608582bd0e02106457080778ae601da15ec41b22d1025ea2491da80f701ec04b91c307ee091c2ec858318262f7214cc70102e1025e1fb8097048d07c62c1870303e1082e346926683e34fec98881f0812f1d0414c809704150a668b9941b23023f5c1d990b4841711ec223858327f64c440b881f183d227ec14c84ee83c30ea41d940978e020b42048cf35211231ac877407b812e01ec084858502d24c4423d81f103c101ee04b84110122091c2c2833500f612c4105944922e1082ea248c6723dd024604b81090b0a11ec655833500f6004610585cf0bc202446048010841716149888335021207864fd8e1109dd025e20883f7048e078404b8437041608647f1420b874a11ec3db93ed27fa1ecc69c8889222620d415c8432812f367c2108345012e0fe480b41338d3a1a7c1c38a050cf5025e1d287b303ae1e9c69c884f087e4d7415c82c5057a082c1298257069250fc18a81330ac6166c1908459012e1a5c65143f987f20834581827d1d7d078620883f7048e0e940f08fd522e20ecc85941e1874a1eac3fe843d21923ecc2ec81e1030510f61d287b3106a0a4c14b8d3905721edc4448c671b7e10f49fe81e91fe110f68f683f91fdd10de10c90be88670404149442b8d1a4412210c21921e510660858418883b0cac47f441b8d1a476220cc5e129e507c669581f10b9d10461fb824727f612c45ee85d924550ffe258881687f30eac1d943f78216016208bc4370525045608b8b810a4a0454677427990de4a343f6827887eb161c6a081510a7e4e121f9cd1506290fc60ba8ed287d303c49ba8425085a4ecc5fb933e87c7056402043df9f0e05d479042ef85de3d5a1ebcf8302ea3c521e7c5d5074a34644758cc527410f361a68b7e87970a7ca8743c19296271c55c41978046007476a40778afe01da0cac1950c36065a119c32b04650efe1a986ec877b097c00e87b31032208441a884f0492092c119822d06260a4a119cd5304650eee2218014876f0d4c3d3940525020ebe113824a87430a7c3d98c511032140c1228232873f0ae40ea8dc48733019400a437f8eda121207bc25901ed0df60e3922686f726a45fb8c0086f341a41a790cc86ef007458e40e9897a1bcc1608d79105e220414880e909010dd625d947a86e33044912436f8ac6303a1b5c68d20e10d6e34690f086ab05c4877434f865650121a6c22f0462543a0c6c18d261e4db219fc22f04520d3a19dc68d24510cce01190848663008c84143298baa4f6a0a0c4c305960502192c68d24b1026e0a5809b03290c5e2b187f0861b29fc365430b8f660e9441a92f085f745dc09f917c85f30e9493e42f79ee6007c82542f18df613c2177c1751da10bb6011906885d711149b2817485a31a3490342cd82c6396a15bc68d1f350abe3469014853b4e5c1118db4853316046818534851b1a34928428b80423e0a141c5cd2695072e01181c8838312ec16184850396070444042778ba6398a106c3a7041909c6348930b0d75097637986b484b70b3c13b420d803a0832127cc151c6d091e89d821b96aa443481e93a3039108661d3820c8427158c2df8b68841b5164102cd6f178d080ea548baf1bfd02be2c380ae83ff173c23741f784fa52ba0fac01d1de507c616886a30de633e4a8381090b0a0ee4048877d0d6501de220846b00ed07ae01187b283d3160c9f041e5858614b20f1c25f003a36ca0edc0232809074601181cf8ba6074a0dfc1430f4d03063a786ff018206fa0e3c7a726d6070694082232a19030637f80c119d2163c36b8d66837f33a42c793e28377116c15141b986560c620dac7b71ad9001e00386da834f001c5ab4197800e2c620cac0071335064e0038d168317001c1384189800e2e3a028c00700a106160038d2282ff001c38e417b800e4d6a0bac007251d05c6003867082df001c5da415b800e0aba0a5c0071205052600388f0828b001c3e14015800e00520a1c2c30976050646d86c8825f169c4cb411f80460c3a089c25f02232f4ca86410398da158c1094101852e36fa07cc58500f501de03b845881ef1174a6240e9892603a2077c5850cb103b644d87e3024903ae5b583b91d56095a074c2971801033e19d827f07721bf439a40cd9d2e1b3a060c0070ca101ce3a780731acd02be38181091a820d9c5b480af0e8502fe003868a8167006c69e40af8c7e363204fc0071bbd0266070833d286d02269469281089e4b24125407b8e02042456f841880ef07a422b40738e7e101c697836880b31c0c5714057800e1114a32405586ce52a2029c0070131012625880ce807b005ca2d403b8e1e017201cc52b268900462c281090a6d00363aa84770d31001e00680490072144c003851700ba004433a870e807302bc02b8685001a012423a80390a3d0036024803b0dee))) (q (ReplayFast.packedGroup 6 0x12ec109cbdd04262ec2279c34915cd030e00c80c289df0064267cdb9091900ce01980ba891b20d423fc3a7052a1ebc15c92ab1b11114e1d4845288e70d4c9a6856b04f1114e2eb92ee88571a940368daf1bda12321b8c29f1a1d0dbe4728e34841f083c02041df83be1d9a1a7c2c90a050a662f68615034107c6015814a80b300448ca829903e2016400e801123aa49840e383b728160c1e92e90ed28224042167c17b21310a6602c81f10022083493041ff83fe3002144cdf7097e0b24a60945c84e34a74a85405988f601640088f3283673a5c5fe80110dfe4f843a786cf0e7a34d419e83db036632cc070860f035107c600892028317076c0c5922283b7062c0ed8c6d208e158c25884f32455076e008922483171aa40bfc059232605fc02c818b08860c940bd851100c5062e02c920082ff016407c91d282070e9c03b40598d5201640f8817f08ca09c40818c6d208e158c2c784b109e642341a790f282ff09c49f4844302de019c012818b03b6412485c8c6d08e6411c1a985630b1205fc9bd8c0b01fa13bc229919883b709c4221818b004a019c0b793e918da11cc82385630b1205fc9bd84b101fa13bc2798453211a43cc20e81da84e300448ca908718da0cac011858f280a43b2081c1032335016602c86a9048d07c607c905b237600448ea84431bc2476c1d381f123ae05ec8ec94fd272508060cd942483e30e9c008889f0a7e53f437f9419110a20cc24293bf09621b140b48563177107a62e9945a81f331b4a54873303ed016607c805924450576465867718a1016602c80f90d52464a03bc35308fd01660f480f902e6496c5aa8c6d0ac601645f7815d24b1016607c8059043a07c480780c12402090c0b990eb00ee51bca5c84ce83e30a64031c0c121d5016607c817323a648041d28063201e50248758d9f03ae004421c91e700b107a607c801124a9078603286110c2a4fd207cc0f900220dc20b5c7b9283903e660886a901f1018e6368473208e018ca5440f9802246548f590470962121494e950b2405031e1b781e080b30d1464f4045874e4ab2008cb250021010e1a48bb6802300442c1870327f62b945ff845927c6010c0f48044808700442c1949d008603e400885830e064fe45ff93fb27c61164572815b127e5274138804300b20cd48a580778a0a474a02cc01127f6160c3818bff27c64fe422c8ae502b6016449f949d04e21d5c34b8343068a1fec021914b00160b5410080772446031c1d493870a0e2f0a063d1ad242a49d41838fa280ef12b416740458d2e07c2021c0110b0611645ff8ae527f61c0c9f181e90eae1a5ca11801115ca056c02185150022160c572815b048e31b4055845927f61c0c5ff93e30d221a5c0f48d2b02d64fe414484b1008a01dc3db888917ba1ecc5ec84810b7e20d442784930a6a186435d8297066a0d4c9c484fc808b4fe416a825304020ae419a834301560d140f0804516aa2f0a022c41d1a724602021c0110b062b940ad824727f61c0c5ff81e90962010c86d81e1085642fa021c01127f62b940ad80590016160c3818bff27c61d5c22c869727f20a2425682cf048e07a41a18c6d01560d1422e84b100ee1edc4448bdd00022f642df83c50a6a186c05180dd018e30a43c980450086097c0ac905480ef47142c18c6d015601da167c2d5059e094c1dc80c91af9145e00f907484e31c0c3a985550eee14d43928d6504e104860d781208a2b43cc86690a71ec240ac2ec83ab25dd0fe621a82de814f031c05342cf859e0fe4129406384fa37fc4308062827b04f40694511a4b6515492b450985be009418044fda43e32dc8c040f981f242ea04bc2b90f45018e0648062802313f404b8011201d141e835832f242507c611f8e3f0eae0d0204bc011012e2c94875409780220a6400881f1012e474a282d257250e480214cd2231bfa496a0f8c1f1027e00448c9801103e204fc14c83248a031a9405f41f183e213f622186a509f71c0c05f432d865a0cac84544f58a063e1a271c02309c30cac38344db874a50e207cd0eb01f20c92268c3a72871133e7ca80212325132e265801b003e3ad2265cecf00323d52262d05b003e3df225ad0b9004640aa255c2ed22e90a3e160828e894b362c85c40118b0631b400843f780464232008c7030b06004424c82cb07ee12840f084b127f5128642c8ef289333ce400d908c891f3b9400d902a89174c0c78a4487a6523c1a055d36f015511fe603829728e111c616083a7051d11be3c48f1488d73c1c00c8f7c88cb4ec46988f5688c73c5400e9174887f460c00e8f2088433d2c00c8ebe8833106475e80231d71106600e801b1f4d0b2e790801b20e903be79c80191f39004616580110e0603bc7dc4011859610fc210900915ca004420c942f1fe9116e410883528610b2e21082cb08b612fc38180ef0b0614845ee90f30b7e17649e38b6888b71c0c07790ee859710fc21080110e06160c3d988df244e12fc1658d85257910fe008841915ca531a21ed397086f329c6da442188861c0c132841888371ee49784419883207a420c829988860a6220cc335034e0044105847b0e061eec1ad8db3282a501411382cb058245f21adc35b21710cd619d918284170abc7ec41e18bb22f641d488852556241c62c407b8416466a008c07b012e471403d8011012f2b942ee401183c2) (q (ReplayFast.packedGroup 6 0x1a62015c2d504b62ff41dc949f0096145423f802b0d1a146428e805724151476346851d00ae48ca28ec68d00ae126c7cf83cb22ad145628a949f009600bc28dc68d00ae481a28cc6a5269e36b4298947509ba1df42f845158056527c025802f002e1a3402b833b16fe453a288c05700f5141e14f8e1287670cac71a42699b72542a053c6ff0765012e03684df05b2012c134402b85aa00ac5fe806d0d4a36b4254934f00ae14c435c8613073a070c05381a0876700e40d840c58a7e014a015c6a5005601b4062850709ba36bc2f183b28a0f01b46f984910bd210aa062c27d08ee03120eec1dd096d035e2b593188097035c02582528a0b06ac33f81a28a0307b40358bfb162e068a26dc6bd0065136646788c2899f042428344cd82121412264c5d525dd12de0f683671986388c6ab44a3805e0472019c02f0066047600891908067460c019811d233646548248fd900ea45d208ec47f023a115ea0f818a823b460c8ca919b006602ac82483a90bae1edc3d987af114a213c3ff811d17e100ce019910c882f01648d3411d823a060203ac5d728760b2441a883300ea228c9558527023b047471a41db8c7a17b2047c4b1018500ce017803303b602ac04741f7a08a006c77b41db88f6076c8c8408f811e460c8cd9175288a45a2047c08f006607dc8c481e9231d07de047803322ea01648cd889f0a7e014c24e416f8c2a17b2047c02f230a46948bb8417005e08648d24033805e023c236844503ee02ac232816f006507de017808f08da115c05581f7232111b68ce904d0316006c77f44578156464423284d902d2115c49485ab08da128a1c3d04b00363bf2047c4b7011d07de82381f7070e1322047c08f22e913066d68e97099100ce0199174896f464ca55847f805e464220bd18522ee51148b543d5a54e07321dac5b30e750d86223810906c10be681d876d17b90b9608585eb1cb106fea21873c818f12ec063419580322f72098c66d0cca17b2021c1630afa1fc201bc4bb288d00be0178037232e04248ba919b230600cc021809b851202aa021c043006500de8cb9195233600bc8ba9183074e026c8c9803701560a24019916902520b0c9e89049052a175c41a80751146046e08d8bf081370e9c25d94930ba6514485c895b05724e5201bd1752336460c1d39195006e175c17c81d322d207c485c403788f600bc8ba9183232a3814704910d27a2041c2b580370065014e5fe8098805f465c0179174809f111c1b0809b032901362c383670e56013c098402f837e00bc02684bb1fb20b2485c918323360e9c029402f809a06fc017918323363f641d385111b6106fe01781bf076a00cc1729182876b00cc22383990087010c8c14399802e0e6429941bf809a00bc1da918308f6466c1ea9169015e111c0f681bf02950ed68c1847b23360f548b483b5015d0f561d3851112b50ed6223813102950dd63818373888e14021b0c06d0029013e0278150832b01b422385eb03da2b340ca8e06831b0f541da409b888e17ac04d8416805700aca4f41318e06161c593404d809a464a029cbe90f3a04c4601404d831a014c232804c85cb0a248cd418d8156013602691828137026c0e2837305ca15dc6d7404d809a010e3d9883508fe466a017d197232a45d4021802f006742e48c1916928aa466a017c043005e00cc25d90b9230615ac5e08e1b022a4122019c04306c2464c85c910d031a00cc7ec4361808605cc8c98e091c0a42e48c180510ad6005c01bc0372091010e021919485130e9c1014043a2ea010c14484bb230645a4161945123350a2602a802e808745d40219193005e014c8c1910d1ee24ec41d2828924fa45a2144c3a503e34d8c5e341dd86ce0fb439581bf02fa013c1b081ed05c5010e0219182837f0d9c395804f0299010e8c98051002e010c026d169058631348cd4043805e464c0289049002e38147048173006e14641f6872b03da07bc5028274806f1edc45287ab25162ec46668529098212dc2a0847f009900be8cb9175005e00dc25d9195217202ac5e04037805e12ec8ca8efb0086091c1ba85d5288e220494d928d2502113401b950d22d214640ea9183074a1ec2021c02f008602ac7ec81dd0f661edc3d38067106a22243e782888087010c8b480ab037d010e0f684bb0a3202ac5d84033a32a460c9439169293e005c0e985d7233500be017919300863bec7ec910d23060b2426184db074a5174417928d0f9e00ca021c44500da005400b910d0f6620d442791831a720e949f582b9063a30648b4402fa326010c0f891951df63f6485c84c3005d07c677d9195217215ac8c18449233651548b4949f05aa005c2678f71209236b425884dd099a38b49b68dc925be09e42df933106921bfc6a4873d0ea22eaa0eecf711df63f6426182c90185010e02180ab011f460c8cd84d11fb1010e28a81f1011e12c402b849d232a45a48c191992092466c0ee82c3065e0e9c2b180432569023e222814b03da01bc0c38901011e03cc72b81a08a2b07c4222814b002e07b428a84b1176214662b18cc28a2b11140a5801703da01bc0c389010572023c65d8bc683e311140f845118b7e141a08bc5d500322a446dc8c690ffe20d408b45078b0e2da2282c70306ce161c588402f805e2f020c6c4c305920632017c4c3059200bc9b6930f017500ce019844c89fb) (ReplayFast.packedGroup 6 0xcb600983a7065a420c195831b269e1a9442785bf11464f749e79250865b041c009934f1b5a1a942df84b11b924f3c1ad42b7833200ac009868d24ce09a635293ce80934d3c0248dac83bb066428d81dd033209a415b913b1f0e175c2839074856f015c15b829f065909a60ee819924562d54101826883bb066428d802b020e06640c3800b0a2211940ee868d00ae3e6a0eec1dd053e015c19641dda44e0774910432d874e0cb46874199805611fc0c3c2d91c8210c426f86a7030e06646f3847887770e9c5e8436b8a7e035a134d15124563e7490482691e71012e025949e861f105c8c44275805e467a138cf9508763cc2103c21922e9076e0ed918283e348ac86d94932445077691590db2926074c5e092230b7e12c4352849083b713d48f841cf874e49920d9c68d00f60864903418da6ee076a09ec611014503ce8ff9253041a3cba06bc2d504b62ff407083b8818f05645e5403781ae4952015c0370056031c06bc0592449031e01b80c724a900de01b802b018e062c06b824701e604f483c843f1b2a516a09ec13d20d63b342ea801d28b504f6a85940d19923b52079c24701e63654911802328b503ce123832b01e648041b7920881e7081c12340d78056031c0c580ab01ae03cc83c81e9210103ce06b802b018e062c05580f320d607a483940f381ae00ac063818b006e42341068ed081af00ac063818b0156035c07991f503d247f2079c0d70056031c0c5806b07763a3c0ee8d9b05aa4fe43c880370656433478a815903660d0c2ae815f1791035e015806b0776031c06b92232456174c01e40d780563a3c063806b0776077416a93f90f22062c01b832b01ae03cc1d385d3259614fc2a28053041a3cda079c1b300f5035e195818b1e6243ac92d83a70636213c3f381250a8a06cc92c40c7a95600aa01bc02b1d1e136c82891b72956062c8d48f010ba6006ca2d402b806e493401b91ff005600dc06380d7212241dc1d3820d04063b4a06bc0d704ae0ae4929922106560e9c68593be81af0d2406b80230432488206bc023061e48d2063d1a522ee11fc8ce91851c82174c1a483a7179a213c425929d251624141ff8484806f035c1238037018e45ec836921b09c647da063c02b006e035c1238439039e031c7209317069204f41d592550bb203cc83d820d180e3b5c14f818d1eb903ce2ec83ab068a03cc2838f8b21c206346cd8b2f1e4d04f684e9243065607ac4278314818f031c09e9093213241ec13881cc827b008c92a85d901e6398c91f40f380460862063d09d040e490a062c0a107b64cfa01bc0d70056091c01b80f3018a390498b8349219a15ac06385d718aa027483340c7a42a04f483940c5a41203140f8906f20ce031c37f836a83e3008c3d9884f076647c2062c5d720d647d41d4832b18864b2c062921281e700bc8c091731c824c5c1a48c57216900de06b802b048e0d1407980371c824c5c1a481f104ea0f3483a8023278a147213ac5d704ea41e49c1902c84eb175c01181d321d507c60f883cd210204f487341f1a47a047c84b40378056035c1a280f3048e00dc13a83cd03e241f425d94930f464d8c81441f1804607c204bc09707d907c69e283ab288e12ec0f890e284eb09d483c950b0d1a228c84a80c517e109d61039222806f09d41e69081079a008c01b924684eb48f484b820783d6542a079c24705aa10e4017910f05b2390498b8349040e0eac0798a7304ea005c00a8065276909d69e28219216d081e8c791ad217e15ac5f6418d82ea0194078802514e6043c64b818c839f00ac06b8439005e443c82791b31c820d2428c911123660eac1a2918914e62f340ba884f0b923dda09ec023278903ce8d6904d21760eac28a8eff25de2d7c7ba40d781e6480c06b93c10056073c07984ab0279073e98b827481af03cc153802b039e0b647208349262e035c83691f71e32434c19588470d1a14fc029921881af01ac866856b040e107483390730ba6035c96081d5072e37140d581a109ce05ba20ec56b083a174c71b8515114a3c4c42881b8883b15ac6358f1e840f41ac78b91f528ce0caca3141cf81e6480c0158275015603cc09ed0cd2402073c103921c81e7107416c8dff083a39041a482a7005602ac98b80f324c2516491240f39c820d2416c8cfd00d604f4280851d0ad650f40ea8dc501a612c4079852d17b9147628e821921b51406035925b04b614ca09ece410692303416c806b0a0215ac09e45018a0214742e994a517b91476819830f21cd140686f94590a4504f6a1e81d5027a371220ec2a7083a12de93093a50432489213ac2d500d607b425b83670e56077466182751b9e163406a84e926ee142c2f68d7d0a01140e2b581d30f4e174c946927f24c9107612d82d517fa0ee401582a70a5637fc13e94a900aa0ae41a485350a06119428e82190839140e2818f948a6b03c401293748a5700ac15380ab096e14d429b851d8a3a14aa29bc21921e6081c9324535896e496c8429223064b0e9c875832b0636213c4518e790a7e014c1924533a4460d245e6884926ba43ac2b581390a9e0754296c5bf0a0914ae923820721cd1076628831f1aba1072291cf4521f6425c0ac856b18c1147e078802500b514762e98bdd03a612ec8714519815608648c445158ad637ba153c02f1c820b646ff80ab26b21bcc4d48731054e))))) (q (q (q (ReplayFast.packedGroup 6 0x3263d9950b088a0322071c3a702f902f63d387cf0f6e238426182c928722f043658237017902de22293cf24cd025e25e8bd880db12f4109405980b2464402c801100da46248c78097230e174c0c582b6812f0164036813f01c501b607c8059012e076c008830f00da174c05b8835109e36940fb945a80db11b403641db812e016426d80ab04320bea04bc01100b246cc134813f012d02de2e9929d1146093c242407f8b7e00043e587a70f9e037c06180b708fa075403f81a5835a0692036c7b3109e45e41d382051799016602c806d244105fe3ff92ab04e905f641a884f063608b41494125874e03ae3d98d4b109e542203dc5bf1c4901b602c806d23fe26c4101406d80b2420c19589b11e5e0bd418d405980b2400402c806d031610fc008922b03ba4892036c06d00b203e4915807b087e04fc913943909820aa203dc13f03b500de008803680db47c402cc12500b201b407c841901f209ec75f406da02e0166092801101d605fc036807b02fa01641068f3e82fb0494036807b041a05f213dccc9091905f609280eb00da01ec0bf8da71e6101ee221868d24ca05ec933406d81d605fc092801100f60e9ca2e883325564adc03683a728ba20d466482a680f703ac3a0807a81d70494075827b074e03e409f817d0692095c15c8295106a20cc66492ab256e3b6213dc13f24c905f61d3831d109e332479a40eb855a0e9ca2e8833255620d407c813f063a3324957834904ae09540be8a0504f63cdc3a786ff01d50ab607c82c91e7233241a7883511be3e7466584a91b5a1a9414b84b128d909d696383a90bae2fbc13a831c824b146c0bf8011006e3c5400e812524110a9e7988f390ba64dbca2d427589e6060a0edd2270592076a138c0df08cd06ce06f80c3052202dc14d94b0814f0074797406d80b2424a025c0a705aa00ac025800b0216042403681b304ea09c416c8c0d2766432c8338f8104b203740118b5f0f4e0c94789427184e200ac025810b048e01b40d980a723fa419c8fc85d90046398a13ac02b034e01b40d980210056012c08580a704e2091c3db8889055909c6036802b0e06012c68380a70d4a47d2036c02b034e01b4015804b0216029c0178271048e4e7413a87b70f661eac44488350ffa014c91542759f1a0f547c84271805e01b401587030096341c053939d16b600ac05381090e06341c138947d0216002c16a87a70f921a941239079082a0ae412993b316be096406e83e31e4901b6015804b014e069c085802f245601b412342718d4a437a0d9c0a722e5012e01581a7054e012c01580a7088e09d403881b304e109d6162827189fa489a0f5c1a7005d01b61d5841e8097029c036804b244501b6053806d244506ce011801d05dd035e93f9204814f00ac0d380a7054e06cc06b81eb0056042c123906907524adc4278275240107ae90481b38056029c08582a701ae091c0d9950b253a1ecc0f58333039a42220d9c02b0216091c1fb8b7e81af00ac38180a70d4a341a053c02b034e035c053806d051200ac22381752402481425d828b0425035e153802b088e029c0ba819700da035c92d419780423e72053c0a7032e481405384bb0056111c1cc8212832f00ac2238197073208620cbc02b088e0e6406bc21309764992053c06d240201b4153925b074e065c16a802b036609c406b825b17fa154c2aa80a7077214c44c7877908821bec6c7406d80561c0c16a806d0d4a39642ef85e508561e4433a8575076a2b52192c7c907c50b160108f86855b47f40e691f884eb4a740e681eb20dd061e0f681a0800f111c003833a81e71a94162404b830e012a071c4db231501266b48d6b10c500ae024802b295600da015c0492406038c015804924c2061c720834905b248945e6884f10964a7494583a708664952071c0492406012425b827480a71764a15849301c50126024805301e6479c0c58269055a4804231945a855b062c12382ad24460ade21f945a855b542ca068cc91e6109a68c9918322ea369c8cd405380923a3c015810701e6062c055803300f6014c0eec1e92445014e083807b031602ac029812583d24802029c18b074e369c84290eb1e620cac18d884f0fce049429f854500a6496203dc18b245642348798f39065635d45fe853f013201ea019c033232d03cea558048812f136c8db40498092077404b922123fe492c92985d31362420c1958d0f06360dc414b884f1f264a7407981d1a7a6120a04bc02b012e48048f8920903a207c65aa81cb20d107460839069219a15aca498e37240a22947208851069206e204bc02b03a2025c72081732881025e1e69223244e48ac0f884bb012d074601582691c82091c08382ad244648ac9ec81d120e90ab61a482ad056e08645bd856b09690ade08f908c855b496c192908484d300ac1349223244e48aca4993d884d300ac13482ad074e072c844903d29264f2a156d151020e423487980230a0509a68a5925b020e0e9c84290eb0d1a0cac2b592590636213c451836b0a490776024802b0016464c8c191752322466c0178e4106920f3c5bd856b27a1066601080231eb1038e002800b0756038c6178180809306640158013009203263468269240d01260ee819900560adc024800500164d3c6d686a5095213742f884a70c2a0ab415a80a301922dac12b404982e60cb4910804927b1) (q (ReplayFast.packedGroup 6 0x3a1c60240598f6e242c8418e7500b2494a023c01905f2015c02340598f66213c1d38bcd178e1d9417d404780320874382868f05ee016400c87b71216229410e9087210a423471b8bdf0896011a02cc0190f6e242c08c853f00320c3c92d805922a21e9c37f8143286e499418f833902e25014067801303de43ca08cc7b3109e00041e283a7179a2f1c3b294d906a20d2c12282bb064e04641078c04861f39fc18742f785ee421c84281bb21190bde382821d119a1a3c00087e3166e1ecc42787b7114a0c3c2938ccd0c4e158c2b2832105ee496a190c1bb0b823a54432845f096621aa187c7b3109e20d47419261074e2f349df82fba9b20d441a582bb064e301217cc21d0e0a234443e924d00ae492c17c90830a821edc45289b124a62f5c71b8bdf0c5e15c217cd24d249606ec92942f38b0e1c040d8853c808f1e9c3e487b3109e0e9c5e6876529b22f1c6a5835106960aec12282a1066e011c9aa82f285ef1bfc3a78c6317990bd681c870720e507be0f78c5106923562178c4bd097e493a0b7c40f035606843c7816e85df1d0c0d58755265d0b9609f801928160a3ea55901282bb05742109017049f1ebc3d583a725564a2c48e415d851e0e9c7ce80ef049e3ce2020cf1508de3e0c352844503123fdc3d3815d017e05048ff8ce90b1e12c40204141828207d490242a58ba60e9c1498d0f0cae20d441988a3120e149c71b87670c0616541e482a50ee90b663bf86b4854f0a9c91342d58ba60e9c18d8d0f109e212c94e928b120a04ec24293bf0ece13dc15d9368856f0acc1539278856b23741b7912c855b163432986b8854f1a8c144c6f31b7909f63a8872284f70f5c7fb4275a40212ec9024271a44604fc913407f872e01fa0cdc5d5033634b2134c31f2941093e21b9504846f0e94147421180d6063a0aec01902b906c637f81b0841b00641384187820e061a026c1090099065e0cb919a8333066417b404f820e013a103c06f05c9078601281e0840b00ac8b6404b8096001a0ffc21d000d00ae0158006834b04241fa40b99fb2032405c919481f318ec2f640b98172464401980f9088605ea0a9cc45114a4f7207cc0b9232203e48cd80c9093a0a8c67288a509621edc82380aa81f3464c05c9191027e00ca05cc0c9232a02e40039168817302e48c184bd233645d416094508173464c0178193000e45a400381a5005e1114353817101f24ed40fa40418692006400083c501be030c05c824503aa054c02041f58f6620840fa84b112c626a40fbc72905724a5430441f58f4e1bcc435845d1af2526c15c872926b1073625e842920761edc5ee86270b2e22242e28e3904210696017916922ea03a48c94133888e05ea07cc6f3095203e49a740c9834e128a04dc01123fd025e62d8cab03fd012614b93f2800f001c024918280b30e9408b4055888e13ea024c0070092466c04d91748093081c8cd4007812e001c01190750092001c02a805916de04ca02cd3d7000d01560648007009201649d28023034a12f484686e50ba615ac2428885255652a41a48bcd00aa43320d2d25b05124802099c247079a12aa064c0070092016422493d70d4a4d3c2548dad0c7a52a45fe81f506c614c2003c007012f01248008ff70512405a003c0c900b201240d28007012e07dc911409796de042c22486a5012e01bc2f588bd0f3e2cac33e8acd159e08342784007834a032409986a3000d04ce0649227019244ec02c87b7111204cc91181cd2455069606492250192016407187b71112488c25e84850ba648aa099c0c901c71a9422281450675032606481a701c6016402481a50852117413e94a9026637fa0d2d257034a4802064c0e30092016410280c92406086493040c98f661a343db8889106a00b412784bd08522f74108903b0b2e13fc2e0846910ee222c24f8071046e0322127c68d24b208de13e822d8e9e1822064c0c9240d081602c8049045a0812106c27d160e52a2071c049041a1a34071822d8656386c628420d80921a94222827d295237fc05f840305c60c0c396869a840b422483480bd210d038e0c9908a812f042c0284049a6de025c0249000812f01640718049012e08140fbc10b03ee0cd2102c0590092038c25e92251782436c19a922b0ba61bfc1b3874f200a4a62071c0492446111435293cf067501260249017024a3fda05bc057201d0126071809700b2012405b8701021612f417c41f7897a1c0417c40b781c6012438080b706e60c8492b81a589a2496a05bc0e300921c041b992008093038c04b805903ee02dc10284bd02e600046278bdd01d610a481d87cb0b7e17f41cb83a70b2e13fc31385db117622dc4478049093e0a7c06f80b900fa07540d24205897a02f45ee85d308521174932874f293502de0fb80e30e0a03ac1d3925b0d4a02da0fbc05903ee12f45ee92030ba648220fbc0e303bb015c90041db897a2f7a071c68d240e1ecc07192668193499c1dd8f9a812f025c21f80972276025c80081f70192076c04b81dd0642489a0fbc059012e07dc9118329244907de02b80c883eb1adc60082f083bb2d54a1c41db812e47c2064c33b012f03240fa80968193025c1a68376812f025c0648fc881f3300435982b50739032604b8b7f1fed025e02c80c9048e2dfc3db888901f2025c90440f9a42a138483540c9819244b4779820d22a1) (ReplayFast.packedGroup 6 0x9c121803102be157414284132942010471f82ab068210941c58bbf05be018422e80ff029647fc834920308e6433207fc9e314b2091450d4031804e00c4083806ba98e4332018c06b004e00541428413294234bc71f84e503e6053c018840116e24d640c693772a2e068a074c06b002902f61a9856b022901fe1d294d880f7009c03d824e80df000403793ab00f70a146f2406f8002009c3d9824f08b6499401ec03d0081011e95894a0808b53644888d4a8083009c14294a11c7e0d041c68608807b0a14116400180023c840008af31e2a3ce41d3803d178e0b0c0d38f34807b3adc5798f39074e2f5c7728ed128163afc799803d1e5e110c020814b1de6175c11a40419e662bcc79c940b1d7e0e9c5eb8ee5000a504479a82c318060a541a4883302fe157c2c78ef319e209aa01ec3a717ae3b94a058ebf0f6e1ecc5e3845310e6213c15c8ef317f22bd2000c00123e2010401e813f08f600042658011008e090c83a8f872452157491282710a8a0b0c6668563293a4c4480082e101fe037c591403d8002132c3db88a50082004402390752452489491181f5245500060008041008e00f43c4813f1f0652ac5e982f6807b04fc1218af3295632d43d98821049a213c00882fb008a34e45e3940b087a099c8a88397062601bc84640018082011c01e878900224804834920702be480c197800126fa501462887e3225a43341a4937f020e055c71e403d80222bcc3d982f9106a213c02281dd00f60bec0ae940b05820c2c978803d00fe454203dc0110f66213c02282f928b600443d9884f008a1edc45282f90b7e174c8f3908d24ce334ca14832f0f665014a6c839717f643bc876845b00df001400180010fc6054c2a2807a808301048f88041099601bc05e87b308b62084913843d03ee400205ec04109961edc452806f008e001491090751f0e48a435280e9274e02f2074d22b1cba39843d387cf0f6620d412190db01d2135c8008bc716c611541d1839b04c606ca074c6a524561ecc41a8821088a07dc91392c31982543493d8297227609641a480e8817b0154912406f8082132c3db88a50f4e011c910922b20ea48a491181f5244a069c0a19226808302f43c4804700de11143d9884f00021f8c3d3920723fe482483486a528060cbc1a994d9219a0aa402a80bf020e057c0a0804126fe3fdc0ab820e80df01bc05e80470f121ecc42787b7111221cc722920723fe48249028f8320d2392490080d704ea06d413b940310d6121424a849706a61184141406f817a1e2402381190f66213c00087e30f6e2294903920920d2500c197835329b243341cb82a9034e01bc083815f2406049c6a78526823302f43c48047023107d62e993dc82331edc45292092402069c0af82a3240503a611d8265017d02f6579804701d21a940fa84450f66213c41a88210232499c929908d24ca49ec72a845b28c25434961834922a200148798259052e081c11d80bf008a099405e82fa84cb07b45db8bf50b5e372a0fac4450f6620840b881f705f6502c0fa925283ef11140b884df292207dc4b140e995e6011c17c80e903df1e9c08c92530286499208cc7b3106a08741d38119277e5364347832f197d03a617c87b301d20bec13294c71a5a069c0f787b3109e1edc452804505760c1c933908d22a20c5c66943078f6620d43db890b074e174c1ff8bde85f7405c7d582e5202903a6a0580e924a50be692c925b210a0b961d3852e83bb08740ee4265801209940f780050f5e1ffc3d9884f0f6e22940d3855d008a0b9415d8bf5041e07541a28b5523ce10e40c18cd91a490b963db88a506a62f5ca2c89b124ce4e9c84642bb96a60a8c8794045a4c2497c0229086841f00140f68bf483df33cca4d876f0c11011e023820f23e21c14023820f0996087491590751cc239747c382bb03de09c215dc7b71112229472e8e61002248940dd8bdf1c6e04ec2a085430c5e0aea107c20f05c90146083805085cb1e2410e82e520d10bde90282431fee32d406193e7096233a486642e58022480c38280571c9248247c18e452402174c5ef87b7091218bc45288890546120c2a085430577125426c420f95e61c141078267843a1a941338f9d2816214c7a54267827e099c1729264841f2bcc10e81dd0e0a083c133844302f60aea133c7b3106a20843db88e105864b0ca868bc70d8e093434782a105360e9c7488266857749940f49256841f00449308e7f1d060e9ca0581ef17ae0c1a0c9c7b7114a0ea45f885d70a7e522a023c0472456011c8f88f871cba39842658705043a07bc9138193026648920c9c21d244241d43828e611cba47c40f792270326488c02cc8c700b107be3d9883510420b0c961950d178e0a8414d868f04c60e8c6024047808e3e0c10e8af303bb3e747ab8d831b0e0e9c5e394d91a960aec15f8323064e21520cac1a721dd011e382821d119a011c00c81dd088e1c040b891ff00ae481472480190f6e21cc722920104ea035c0da886b032a189c24a849708c221920eec21d0e0a231c722906923fe4824724920303ba01663db88a505462f7c2a08543097212cc46040478032011c10e8705118a4d8434784470e0205c402c80570f6620843db88e110e6046492d9265058612ec93f830d24f504663d9884f0f6e242c1d38bcd178e1d94a6c835106960aec1618cbf064e))) (q (ReplayFast.packedGroup 6 0x10d417f853481c700048ba408981e2009403285d90756038a037c08900de0164800406f80a2115c028806f002248949158001087e07a4072922280df02241628f87053e01bc9cb900080df014403784571e4101be0448f8700a2110c12f8b5d00de0cea04ec3f11f5901de3db88730de61eb439a845d04b21134a53845480a3014480080010172016619f829c80a301dc04480f700b2488404e8b55083e3e1c6db922700a208a40e3409d82e6027483a85bf004610c41be40f7811201dc0098059244248ac91185d3067602741d5895b00dd02769ec856b013a41d202cc0592449038e08781ad03022d943ff8297110a074203bc059011248840718001244a48ac91185d300ee07049134077a44a48ac91185d3015a1af43798077087e007401082c507be018c07883c0811300048c1407797be1edc3d984b1111220d40a0837a80cf000412340638872078405885ec80b3018c02b8001034e019c91192212306489c02c82c309e9019e0d38001230610fc7908113244d018e000833480ab1a9c26f82ea80a348ac9138e032275010679c8ee51e6a515478a40018002015c02040318bae2004451811b030100060009085006249e4028800100c60c7c0088071043a41a484682d5210d014602a8063000200c4014807100a101560008063006201548414051a0d24234028908680ab015483440318062018e000907480ab010438084470a4200a484683a700ee4f340c28fab08360442028c0410e0a087416a891105490006033800100a20154020947300c5019e9118055800249e418f805103160154044947300ce00a410e80f724120ad486640f780e20b5403f814880cf015400080510316006c0334089805200445789203049e498202ac05103160b2c02a400180a2062c000406f82f6489a033c01100523c54799810311ba066c7794055802248940f4922a80a3054c0288055036e0a140d28041011203dc0379279063e0acc37f874f06ca01ac07f873d1ac239342068067229601fc900406786ca019c083816e82a70144037805528e643aa07fc6ff0d461e3439e87430ea21c6415640f7888e01043808171010201bc028805501ee51cc86840f7888e0104380817100a201bc02a802924b60e9ca39949921f101be02a922280d7100c755405989760b0c07b882f11020a449ff848080ab0144a4180510052054c02a815d23fd0156028948302a60144014805500d601640378e452412006c07f81db1fed03fe7298ffb298e0732037c01b005206d202cc05500a2054c035806f24120154028815300d601bc72292031c92006c0208705043a0162044c27f036d01be00d87a7250200a4020824f1a5e531c02292c518a20d248798b55176e041c57b88f480d73c54038821d1e723ccca2982d480ab054c028802900aa01bc0848187003606d407f40558052040c00d806b0082093c3d387b321e6116c1a98db30e9e0154932808904b21a6c2b186cd1acd06d6127843d202d061e75f8f3908e23c52081cf391dca040c78a4153a44201448f894832456398472e80410e0a0874165815300b248920a9c0410e02111c16580290f66116c0b89226822312f4439888906fe235a058c06701e2139c058408182120bca028c03100a247c2036c01f01010106036804100d200c2020d1f100da01a4020406d822201b4900406f888e054a036c06f005204440369279036e0acc0da947307120d041ed83d1030e057c9018285091638749be80672259061e0af80650152124c90190cd19c2061c896406d80de06dc0ee81b5002214840889473050a47fc9e48ff7091601b20eec06f036a0444223852128e64f240c241b5822247c20a4d151029243ca0aecf2f284e494a088c06f0052044493c81b705660c7c415838906820f6c0ae9223050a0694610807f00ce452a0aed279036e0e241a083d107b60c7c159802900ca06cc0d2922328e643ac0c3807f229503de940928d089a03dc124415382120612088c11100de054c0db828524f206dc1c48341063e00a40ae8e1d00ce06d411b8df100fd06d6250843d1f9105760149279063e06dc1c4834107a20acc1ed80650152124c0ee81b5030e05720eecd2d00fe4a7467b8af082bb00a4250815c836b51cc014848f02bb093c0ae415380de06dc1428152836701949c5415380520b2c0a9843d2001054e93c81b707120d041ed8259056600a403280a909261e9c3d98c4f2502116c2588249057226a491341118222520c0374111802201bc0db8259056e06cc0a990890586543440e928b277e1264088415382a6006c0f741538052054ca4c83a71e7106ce1659279036e09641598111054d01be020803123e10106000803100de0104013942e808300c40008041244d069698f8f30830717540c1417f9f2e4534977908682bb00a43d9845b056e49920a9c2b71e690506249813a81db151407693a6824f00a414294a28233006c797403980720ed42b0405180620144037c5171f0d01460188001004e1ecc22d803d244d00c600086a900de00c49d68f828063000401394c700de4334018805100de000413487af0fca314417a834903490146037803120d23e0c901912d08a64822018c0310002009c028806f00d500c60378001004e00c4085815b23fe480407fc06d1fed00c6037803123fe480c9008ff703b64822018c06f0002) (q (ReplayFast.packedGroup 6 0xc0428582df09d2356c0c08950810f110c222809505ce00ec06884470162004c00780871d5e13a431e81cd0355021e2218445012a0b9c22380b1007603440438013001e14c41fe818d035500ee221844505ce03c49bb800f004a034c32584e90cea142c2868d9d188200ea04ac00d088e02c404a84470162003c01280f12546035420482df0602240407b409585c2110c22282e71fd2474c65a82f1142d019622394fd0aba2a9202dc1552185010e017916a801b066c00680f100b6110c00784450086019407f84470162003c01280a906ca0252054c0f10026110c0078445015207e46a180d502aa058c9bb858d0ca63672054c4470162003c284409586020b7a043c42507f1019607884470162110c0078445188224040c681cd17f5010e006805b088e004c22280630086091c1a28065035a05240db406580b600340098043048e111c222925524060224930404380860192006c00d0846109419e805b001a0d9434380870e9e4a94a1b81410e7e358437d80ca810f04ac070400d80b6025400680a9010e0ee46ae80e185a202e2054c095088e003c3418025020a0ee41ec83db07ba02a41a1812d01c1041602d80130d0e0d7c0b087570712054439e869b0de6510a006c09500b6004c343800d020a0f641dc826f06be05843ab81bf02a10416006805b0a62021e1af816102090036037805b088e1a1c0128087025650dc3678d5d02c611dc0068ad914b60182095c0b90d1a082c9cd829c810f016c04a80870172111c0078683004a0d0c3a7812b077202641ed83dd015204b630b93450ab2359c332825d0f2104ae016835f02c204ac11189f1048a27d2095c38913b227ac097895e820b1d5c1ca4095850e021c07d8095086a14c204ac6fd0621021e0078683004a021c21780fb05fa0bfc18180a50142187c39a82d8810f111c05882dc80b71a1c0128095084a10b40b68757010e04ac1c083850706041402d80fd025a1cec0b289d10cda111c222843913a219a40b985f9038a2b6c5a989a3146e2a840de897e82cb004c007818f07620744123412d812a00940b6812b070a0e0c030845d00b603f43ab83810692110c216844701621a0c2b19343095e16ac09681648257110c3ab84470d0e04aa043c025012a1d5c22386870886021c095c73f1ac24d0c64581670fb1021e0128095070a0e0c0308477012a05b401283850706018422e8349010e111c05884430d0604ac2b18591025b0eb415c8d3b196904ae04a8385004a0e0c030816d0eae041422e83810692021c09680b9088e11143678cfb025615ac9d28b3908520cac91b412b93ce08945ea41058d0e0412043c025012a1d5c0b6842d0d0e04ac1c083850706016c03080fd08ee0594043802502da04ac1c2838300b603f403083810eae10b4223844302ca1b3c24d812d947626ec096896a82cb110c2238739268605942238443268a1b3c3bf849b149228fc52689b70eb649c2095c757088e1a1c2218df5086a1094223868708861cfc6b093430b2216bc2d484af09da0e2424d8a2b137604ac4b5416d888e1a1c221816d030e1cfc6b085911b8636820b6c3910726147a09ec3691a92111c058836901e2004c0078025027a05b204ac1dd036a111c05880130d0e110c0078025012a03c495180d303e60da409e8d4902db06cc71684d306120094078844701620da409e80130d0e003c34183b9076206a429a833d038a0c140fe939f0d6a09f43bf409583ba111c05880130d0e003c3418445004a05bc1b48aff080e0fec20281c5035617b433386650c7605b404a873a82df077422380130d0e110c00780251bea05bc0d183b901f6063c09ec00f03c2071409e41e1888e1a1c22281e08347111c0098687001e11140e181a103460f4c054861103c317b44e8863b0e8505be2238687088637d40ee81b50026003c3418445004a05bc200873d0e8616b4596932f03461fec04ac1e1012a53e40f780610d221ada0f7c6831a09078601d869726e9077622284470872091c1a281d196aa074453941c1888e02c40098443001e11140ee80f10381077622380b100d62b5c20841d1888e11148f541b5888e02c40e88ad7082206d4035c44701620b84012806b05ba03ec17f937480d7111c00986870886003c201878d08120bbc03541d1888e02c40098443001e111407881b5038307040e681d103e603540c6854c83a303dc16f41cd87fa31cc1d841c1888e004c0078445004a0b4c16d8063077206ce0e18357036506d6123819b036a0e942228247088e10e41a281b7a3d629ca0dac445048e111c9009203035b0d142228447087217540d2cb5514e5066e03791f0830f0e141c1851e8303003c201840501a5002609f818a800f001c0049015019f2ff413980cf06c6095203cc153000d00263828009000e09cc12a800704a6100c17182ab1675002600382730d46001c0c08187279e002411e823f00f2094a0c3c187000e066c1558b6b04a9066e11d92850681061e00386a3056217dc144823a83030b5c1b1825082bb00641274153905213320a4c3a5075248520a0c6ff0e9e50dc95287ad1ac21cfc23a80ca823704242bb82cc816320a4015406581e201940f68901016205e426981e11755044e000835301720ebc18c410fa5b638da081c0012335007e00f804481ff034c95181fb26ee13a42858d9c81ef) (ReplayFast.packedGroup 6 0x29404c918900d641ea04cc099006202fc84e80c92132515483640c9817e02940188129021a4ee4009868d21361af416740bf80d602948ca4099814a0264830806b0409029604c800123a901ce37f803102520014039409780360d4c63580c717ae36cc2b689ab07d609845cc40538002032201bc06b00a20cac0858011002600dc8a4870324a647fc05f83b307961a94427884b1f26492c400929d2516014a01bc0370656042c011821d0096447403f91ba80a301440354075834e489a028c0112442087402591c500a247c2035d225043a00ac8ea80378656008ca028031806201ac00093d5279a4f1c9ef80370212138c930406b8062038401b810923a900961d28005004900c6018803700d6066c04b8001031602ac083824700ea51e48c94075820e0004123810923ce01d204bc037020e01ac5aa8001006204fc0198097225a40f49d1832b053a0dc47e480e51ed1025e01b806b000200c409f80330d1a029402c8097051d02960609206812f00dc0358001006204fc019810716aa1a349f5883325560c6c19580fa80eb062c9b7945b26de4214270925a80d703848dd80e1012e45a401b91c520b6041c88e8031014a01d409f806a80eb029403591d729563fa403a91da812f038401b91c520b6041c88e8031065646ec1d283cb2a1e0c6c7be8297109621449458295012e236465a80e523a500c606a803101c246ea07fcdc7114d03ee02b908a81ab00c48f880370062038c08381f0806303ec0708037020e035488e80e101f60354018821d238a03c65b0905b074a0722018c0fb01aa03848b480fb01aa038401b8107223a0354070905b01e2035407091db000a34b41d280310f6503c606a80e1238903560378001006e041c10d806f000203548248b7f0116423206ac06f074a000408381090016072c05c802f01fe464c21886a709be378c8cd8aeb0572114c06a8d391ee203c405540ff800201bc1d281cb017213247b8919b188602248cc80ab0dfe064a07ec00123a103ee01b810722920384910908323a20004929919107660cc468a40f7800a2d12070c03702120262052c00502d500de0028037000217748614037814a43ac07080a501ee43a401b818b0baa1294a2d40f781c2029487493c7031612940f490f281c312d402580a5002643ac86187a706b61bfc1aa8143219902a60d3802a814b02a405290c2815302a49e380d38a420262054c0a921d252ac86d80d32186000487990b9015243a434690f1002243b47dc86ff03260cfc86640d3815200148748011014102a605480d127be4f34861800127aa138c87940d1800a032e2ee804a8153148400280a50142430a052c00100ae0d6a051c19d1c3d02862ee802a813304d40154087a2d2016e346805a80d723648e940498e0a53f4043806b0091021ea7e81a723ad01ae00d87b7111221cc29f870523a212ec93f84850ac616fc6f594fc80cb00040289172803300647214063884610140c8405f82b2048c675405d80de471a02dc05723b101261ba91d2807701242094025850a357a007c1752906111c05886870d06003401d805b00c602b401286e70dbe2b5c18182dd12f6109420483fd0e86337402e858d067a111c009800f088a017c14c843880bf11142238013001e06ac89086cf00c9017602d8687004a111c0588063015a1a0c01d86e70dbe0c0c4bd874305ba102466e83fd084a00342218445218601ac997824703ae0172012c03b0d06016c66b803b0f161e3403180ad088e02c4007802505ba0bfc17e808701f6017c05080a50b72144c586406380b6003422380b1001e3fa407892a301aa02644808445088e1a0c1a28aeb00c5026601d805b25460b6c00780f101aa111c0588687088605b41b48d490382267a04ac40d080e0532043c4470162009420582dd01f61e8202dc05b001a111c0588445088e10e41a28063a242069202ed1211399016e02d803b08861a0c222805d01fa03ec07882bd09d634ec31e864900c61a1c3ab873a80c7004c343800f00c5017602d844701621a1c221800f00ba034c62081f302da04f202ec05b0076017421284270f1a110c22280130d0e003c34186e10a1e13ac6f38d3b0c7a018e282874280bb110c2228aed00b600ec007802500c6021c04a80a3038a0174719935880bb017c1c7805c812b1a0c28584ad0d5e07f4370408788861114009800f0d0602942858ac509d6379c0c7406388861114576805b0076003c34180250a622bec05086530386192437a83b880b7111c058802500b6110c007844508120af4068864b068e0f9c275405b888e02c40068b610076004c221800f088a018c07e80fb01e20b7427583fd0c7a016c0d5824680c700ec22380b10026003c043806309ce18f456b84110355018e01d86d5088e02c42218683088a00940318aed1d662b5c275805f00ba19bc285838f0ab21acc04c877e80c7021c01d8447088a0b6c03180130421021e01d86d5001e1a0c0128087095a028c3da86b2810f00ec0128445001e110c22380b1001a2d84123830100b6021c16d86d50d0605e42f78d9d273e025405087b50d6902562238687088a1ac429892e122420192043cad709d619bc285897680b71b5415c84b1088e02c4009868309ce308c7f4897b0fa2016a01dc44701621a1c221800f088a009404a82e726ee03c401d80871b3a)))) (q (q (ReplayFast.packedGroup 6 0x476434681ea804b0d4c0f180e3004a02cc0f180e3005e0d4c0648047179a0e9c15c884f180e4a74080402583c6002c70b8e1520a60d4c00d8c51006e025a009c03b0026474c1a9802500b6097c34686ed2129016e8d5904d0036501a012c03b0266480492d802524ad00ee04590eb219a016c01d807f21863ee400080b9094a0a7203fd0f30196012c06690cc80b703cc03f805b002e433487890f305ca40aa03fd0c3000203cc1ad403b832a433406586bd011600ec03f804b005e08bc1188afd21f6005c0318fc1067e432203fc0011052430a01dc07f016a00ec00088291fd102d635e8011005e02d414e8fb880ff1af403f802701160d6c07990ea80ff003c045806302b63d8c8a5807f063e4e6414b829f005e000463a91d28117022c00090c3219a022c87980cd84e6379410c408ba19a032c04581eb0196111c011868d019a1c040298354819b024c882408ba04e40cc1d3808b01d5032e00890e8815f02bc1b0807881930004850868d20a903166a591ba817f046484140bd80de471205ad0e90096430a056d1bb06f247c202ec01100ba47ca054c01123a1029600890828147003c232406180c20152029c4bb17ba2ec42b185bf00a5001600280e8812b001404a409d800a0272050c0050221027e002814e8113001413d4087800a063a03ec005073101ce002821280db001404f406b800a085a031c00503110186002814680bf00140c2405b800a527a02ac0051ae1003e002800e80a7001429e4051800a068200ac0050029011e3ea806e8087199408d403f814e0e1a01ed46100dd00dea37806e806b502c0374033884a018a018c91300dd0096a2a806e801b000400640138002474a005c0ad017100261de806e800b002c01b8025006200248eb80050026476ca49805b23a5004e01b802500120014018800b23ae004c8e9949323b5004e01b800b004a46ec00284490012010c018805123b60e9c0098e79114a00d442880471e0d004e0058037004a148402b94fc800b002c01b80250a4247448ed801323a605dc0199169237600940288005074e0802019c00b004a00dc8e88013031614840bb91d31972516a009c00b006e021c01b800b237647448ed8051000a1aa4783815d175a3df2004c00b006e0094290801323a204fc0bb800b004a00dc00991d10012121c09f945b23a5004e01280370016416c0288031000a15ac01991db2376004c08a824e802700f40198449004a148401b80310252004c1a494b50dfe1d3c0398d611b86036201ec031004a00cc01b800b20b601448ec832f01da00f47834033806e002c8dd80370016416c0289169012600dc8ed800b8066000482480330016420c028803f00620d4c012868d103e4aac18c831f00661484066908a807f00cc028803106a600fc1268cbd001600048249083211200249b787b2807f00cc028803106a6213c18c8001007e092a005c05100620d4c0008053049a092c005884f063200fe11390488017096415c8031004a15ac0288353000a002c43887ef089e4db46ee813708ba12c40ea80b502ae00fc06d80611d7d014e01880250ad601441a98821103e21c43f788a32556113c9b694951bba39e429483190b3a13e431685fb0e2a03fa019c05100620d4c01280330ad6014c41092811b51014e000803300a600bc018802500a20d4c2b5827908a212c4584405380a20094018847306a615ac13c845109f21484094810d00a6167405e8bd502e606e402a8849109e11a49ae9281114621d46ee824d0a522e1431695108067014401883530002047c019405580a200c41a98b0e806700c405c9191006600245ff8d1b1df5014e028803106a600942b58e7925be227445284b126ba4a044288139049a0e7c0894051804a148400291f100de02848e2403781a60096012803700de01ac008806500a2419a01bc03700a6038c0124037806e41a4029c053109e017c3d94053804a0004029805500620d4c5e6905480bf009402a803106a6212442592812516092c12c8025000202e4035810b006204a4002800b01560fa42324055804a00c41a9805500be01b418a884910964a04945824b04424e22036c353045608949c492830495017e018835327320fcc10f8db280ab014c035810b2079014e01b806b00a60096012800500d6029406580a8804b02fc05280252786410c02a848701ee415a02ac41329420a5c18f950f20ad009605f806b014a042c008805f004a11fc77a91710172441c0188129075201b48e98055086237647b6406d875202e42ec92ef1eda02248b34025a37601b40128f0680db042c88e4049809235d202fc01b017e00c403580a5021600148b4911d1c5638a402f8f7d00da090403e823d01ba096410a407d8216001400580c480db0a5c9cc91ba80bf006c05f803100d602940548005024206bc3d5831f065e0c8c193805f0f9a090411f91d90a7e0a5c12c870101ea01b403e80a30e460f8430180e708c227042a583e5180a22aa05fc06b014a02a406891c48153004400280a9238e17748c240a980220014054948920b902a600880a922d6042c008911f017e46f2054c0050bba0044054847e817f0e940028d2d1abe306c1428f08814b029410e804b00d6004401b9082814b02940289058814b01ac08580a5006e40da052c0a5006e415a052c21d01e102661178c0680d7) (q (ReplayFast.packedGroup 6 0x8c016801d005e11ac7838db9008a1edc5e38d4b29b2213c00184c705420a6c18e83ef06da0d62017c0110002016c8e2402d8002471401186a50022000409f91d70d52214c235803c804700cc008400b800a002c0159168801700148ca80b90016464c3528853000a0044037800b2326466c1d380b9003a11fc01185bf259a42e40318de3002e0762005c011005a11ec037800b0172382477d818b003a00dc01780670072158c2b590b9176e0d24a2c919a8073382470284891762333447c85c10b9612cc2ce887a806f00b477d80a3017100be008806f074a1ebc01b8c69288e4df49b38d390ffe13dc30185950c5e0afc1048182805b0044016802f00de02ac183919a805f0044037802f074e040a017c011005e007422180b908f6062c03e80390586465a01ccbc7002100d60a28f9a80271a94a5585d1011e001a008c0110026038c8dd4013800a00ac139872b219a00d490391f1007e38ec1a4906902be00e2008c0051c92004c020851b043a00ac012801100863c5490492010ba630ac24485951c8a2f7c3178f831776222409d8603092a21943d487b3104212c448582810d1a0ae44d492050d8a1d8c3b483c30c09010e28d8005002608740158025008200440c5801d05a24824900807704ee4812020c00500820074221821d00260b440158025241201c4060805702f64334900920505da4bb4834808904be0efc8f84041843a004c168920900823fdc02b92010956076a020c01305a2003c002821d0056009478a825f06ee482437f874f00ae4804020853f0e460c7c021845d021e158c39f8349256647c2021c00500564a5ca6187ac8083001410e802b004a097c224937d0546091c44e928d25020a0412582b906922bd439f8d610ac6370ca4d80d6804b00948dd403da8723fa2012c0bd043a2d843d9803302f90076002801d0056474400e9191004a47fc01e806e804b00748c8804123fe01bc4d88025001e029c0754041800a007401591d0803b03f4910801d23fd009600080b924a60094806403f800a02c201ecf931362079c841401981be11640b4845d096200645ca80ba80770ac411d4039865e211c78a401b800a00ac00d803b18a100d600280cf0055005612a825904ae0ae4061931b0419004e0029202802300041454005800a005400880fd002a00448c88005002a004402e8013099e161c0d381b10519001600a8011000a004c910401d819a494a00ac015003900160028078803b01d400e801100ca471400e86bd005e0234911801d0d7a00bc4148035099612ec0394035803a1af4a56802e803b00740cd8015834e0052012c33f0069007610e804b238a1a348ec8701088e05c400a4005888e013400280ae802b009400a802f007200f401f91bb1e0e004c00e868d23b21c048eb805323a6013c5bf911c807f0054017803f002a00bc01c804124ca079479c4041888e005401e803900fa0494017403d802a00bc009803d01020aba01ec015005e00f402c803e807b00e400a802f004a3fa48dd91d7197213448ed4039807a004c01c80430e06161c04080548073011c00987031a82133c2c38b150bc2018401c80950f2100f60208015005e003c009803d16aa107c34680811f3500f60208015005e00f40ad801701d6071c0e740478102004a020c015005e00fe009808105a100f601291bb001e005401780251efa416c195837100670e9c8ed4015804a004c22380010066009c20994a1002a0a5c18f803d02964474a8791ba807b104c14b80011fd246ec8eb93f3106e131422e81268067000401291bb00020874012844723ae38a47158f0723b60e9c019805f1efa11ac6dc8bc729b2352c427804705d20b1c1508bcd0d1e0db460240338002476c8eb8fe9090e1342012c01302a6012a009c013004a012ca56803300260094025882908de033407740338026009402587b3109e3704019803b869238ea019c273063a31441cb8b55063e08ec11f82b109ca000c018c033013d009600891ff002600c40128011007603347d0403b802200ec0128029017e093c929403b802620a4012c025023900c600891ff004a004c0088031074e033410184ef1df900c60089252804b009419580a4804b004c04d8011004a0dc418d884f03fe33247c9800f1e5d009600889b0804702e4218802e80270dd401180130151008e012801300760d4c020803d00460044a2c925280470044223801d004602740189090807b01040008013002202e4007803f00220004009802500760d4c3d9803d28b2213c02494032095010601d835300020094009801100821ecc01e884f179a0124a018983209501260089271026649ba020c00100220662012c09b002700948dd803b00260094020813301c609d478a806d0ac6020c11480ac80830b440714025802600ec0128041000207ac1a98049023e0322020c001026600bc01d8353008201241db807b001e065a03dc13300760fdc14e803d204901261d3809928b100960d3802523b2004c0248f0700b701ec8ed40498d1a00ba012d1d300261c04099805b0e02474c78384c5001e3fa465a80a10f724efc8ed40138076004c012813300924ca4380805b80a6475a024c00103c600ba012c01300760044012800123b2016c82b832f0091016e01d8013004a00048ec93290002476c023c3a7000214bc82d4025804a) (ReplayFast.packedGroup 4 0x4ca3584d5059237b42bd8090803f00149129261019a004200dc00b000217740028011003611ec8f38029004e005c5aa801f004600c40668273005b1cac86d4023800a05fa00fc00500222d5493091511e72045c7ce401b8036067c1398d331c760ff41e3803b0761006e00885dd004e000c00b94ad08f6007c011831f0036001c019825b1c764a141a483b907b601440ea802d005e033401890da806707b4019402380460ac4a814033800a021c02881310c2a03e403540318ba6074c0f4801c805f00148438f33018e43b2016c0271e72423406390f2804752b42ee80170006007c136823b052e13941ae801118de094200fc4230061006e008800515e6008c00e801b03b6007a00dd22b1e72006c846402395e6008c9158f391f3a31441a480148047004400281e9003f021491240018022002c05e8001003e01a493c831f00460c6c425800523a6476c0bb802e803f00040168037238a416c00880270002007c7be402d80220004019802c806f00440008033804602f2017c005002247549458883120a0a4c14a813b090a1da43b3829709261b143b5947f23ad00b600880bd000211ac06280011efa00b42358f07000a00448e98e2923aa36e44278909178e536418e91db02ee077c0dd402d800a00440008f7d1c5638a48ea86a5238a))) (q (ReplayFast.packedGroup 3 0x2c0088013065600541d38f5e802b002c0088001046203aa009c0130022002c0008007004203ac18982271195004e008800b000e000401083a08017066c003c007004a0002003c003000a00aa001c21d00030004005801b00260a5c2ee8003002e001c00e801f0f661edc42782731c7608ec1a4831f0632488c35284c70059004e2ee80171a9a0042003c0111052001c798806915e63ce410c8f20800f004400f80072446033492d4007802252ac0038069027e20a4579801500263e647c384d11f39004ea5580070f4e1f243d593070032158c11c8012802b000c2ee40138022158ca558007002a0d2409f86a50ba2) (q (ReplayFast.packedGroup 2 0x1c000800d001200043468f3100ae3cda006c007002a11ec00b800d001e062c00e80010006002c008800700b2082c80b817b0ba60e9c4ad9012802f000c003800b0002004405580eb0f660e9c40c8821109e3ce4846825f04660a0200ac00b0022000400a8017074e2bf411780ea802f004c7ce40158002) (ReplayFast.packedGroup 1 0x100160014008800324c2024c8434003800e0044000800d0012004c0078059000602dc105401380021a34009930d1f2a1a9401a40098022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39441 : (runProg 6 (evenMask 217) (s39441,get4 s39441 0) p39441).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [15] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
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
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h34 h50 h67 h74 h85 h89 h98 h116 h118 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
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
  have u114 := (R u50 Z2522 50)
  have u115 := (R u123 (R u116 (R u113 Z2603 113) 116) 123)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s39441 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3447,(R (R (R Z7118 u34 34) u89 89) u98 98),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z773,Z4346,(R (R (R Z7644 u34 34) u85 85) u98 98),Z773⟩,⟨(R u96 Z1602 96),Z5019,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2352 48),(R Z6354 u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨(R Z272 u5 5),Z3663,(R (R (R Z7247 u74 74) u89 89) u125 125),(R Z272 u5 5)⟩,⟨Z1029,Z4570,Z1029,Z1029⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5215,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2515 113),(R (R Z6542 u34 34) u98 98),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z403,Z3866,Z7392,Z403⟩,⟨(R u96 Z1235 96),Z4773,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2044 48),Z5601,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2927 113),Z6802,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4098,(R (R Z7511 u85 85) u125 125),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1440 96),Z4941,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u123 Z2227 123),Z6048,(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨Z3211,(R (R Z6971 u85 85) u89 89),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3505,Z7154,(R u1 Z41 1)⟩,⟨Z895,Z4406,(R (R (R Z7688 u34 34) u89 89) u98 98),Z895⟩,⟨(R u32 Z1642 32),Z5056,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2390 112),(R Z6402 u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z294,Z3703,(R (R Z7291 u74 74) u125 125),Z294⟩,⟨Z1103,Z4652,Z1103,Z1103⟩,⟨(R u118 Z1953 118),Z5264,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u116 (R Z2680 u114 114) 116),Z6588,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨(R Z480 u9 9),Z3884,Z7415,(R Z480 u9 9)⟩,⟨Z1309,Z4818,Z1309,Z1309⟩,⟨Z2083,Z5720,Z2083,Z2083⟩,⟨(R Z2994 u114 114),(R (R (R Z6829 u34 34) u89 89) u98 98),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z665,Z4162,Z7535,Z665⟩,⟨Z1480,Z4959,Z1480,Z1480⟩,⟨(R u48 Z2255 48),(R (R Z6129 u34 34) u98 98),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7008 u125 125),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3534,(R (R Z7201 u74 74) u125 125),(R Z162 u3 3)⟩,⟨(R Z934 u114 114),Z4454,(R Z7715 u89 89),(R Z934 u114 114)⟩,⟨(R u96 Z1658 96),Z5091,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2431 112),(R (R Z6450 u85 85) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z329,Z3758,(R Z7321 u89 89),Z329⟩,⟨Z1160,Z4710,Z1160,Z1160⟩,⟨Z1994,Z5368,Z1994,Z1994⟩,⟨Z2796,Z6739,Z2796,Z2796⟩⟩,⟨⟨Z544,Z4010,(R Z7437 u89 89),Z544⟩,⟨(R (R Z1356 u74 74) u89 89),Z4907,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2140,Z5834,Z2140,Z2140⟩,⟨(R u123 (R Z3050 u115 115) 123),Z6859,(R u123 (R Z3050 u115 115) 123),(R u123 (R Z3050 u115 115) 123)⟩⟩,⟨⟨Z697,Z4212,(R Z7571 u85 85),Z697⟩,⟨(R u32 Z1522 32),Z4979,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2300,(R (R Z6186 u74 74) u85 85),Z2300,Z2300⟩,⟨Z3337,(R Z7067 u125 125),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3616,(R Z7220 u74 74),(R Z191 u67 67)⟩,⟨Z995,Z4506,(R (R (R Z7753 u34 34) u98 98) u125 125),Z995⟩,⟨Z1827,Z5164,Z1827,Z1827⟩,⟨(R u48 Z2471 48),(R (R (R Z6495 u34 34) u89 89) u98 98),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z356,Z3825,(R Z7346 u89 89),Z356⟩,⟨(R Z1197 u85 85),Z4749,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2020,Z5531,Z2020,Z2020⟩,⟨(R Z2835 u115 115),(R Z6767 u85 85),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z599,Z4062,(R Z7473 u125 125),Z599⟩,⟨Z1403,Z4924,Z1403,Z1403⟩,⟨(R (R Z2188 u74 74) u98 98),Z5966,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3121,(R (R Z6922 u34 34) u98 98),Z3121,Z3121⟩⟩,⟨⟨Z742,Z4286,(R Z7604 u125 125),Z742⟩,⟨(R u96 Z1560 96),Z5000,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2328,Z6265,Z2328,Z2328⟩,⟨Z3399,Z7092,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3455,(R Z7124 u89 89),(R u65 Z23 65)⟩,⟨(R u48 (R u32 Z787 32) 48),Z4366,(R (R (R (R Z7651 u34 34) u85 85) u98 98) u125 125),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1606 96),Z5029,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2362 48),(R (R Z6363 u34 34) u98 98),(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨Z281,Z3670,(R (R (R Z7253 u34 34) u74 74) u98 98),Z281⟩,⟨(R u116 Z1035 116),Z4586,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1912,Z5223,Z1912,Z1912⟩,⟨(R u113 Z2519 113),(R (R Z6556 u34 34) u98 98),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3871,(R Z7399 u85 85),(R u65 Z447 65)⟩,⟨(R u96 Z1242 96),Z4778,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2050 48),Z5649,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2958,Z6809,Z2958,Z2958⟩⟩,⟨⟨Z647,Z4110,(R Z7515 u89 89),Z647⟩,⟨(R u96 Z1450 96),Z4945,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u123 Z2232 123),Z6065,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨(R Z3236 u59 59),(R Z6984 u89 89),(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3512,(R (R Z7177 u74 74) u89 89),(R u65 Z67 65)⟩,⟨(R u50 Z899 50),Z4422,(R (R (R Z7694 u34 34) u89 89) u98 98),(R u50 Z899 50)⟩,⟨(R u96 Z1646 96),Z5060,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2403 48),(R (R Z6409 u34 34) u98 98),(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z298,Z3710,Z7298,Z298⟩,⟨Z1133,Z4662,Z1133,Z1133⟩,⟨(R u118 Z1960 118),Z5277,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 Z2764 118),Z6617,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z512,Z3976,(R Z7422 u125 125),Z512⟩,⟨Z1314,Z4853,Z1314,Z1314⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5744,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u123 Z3026 123),(R Z6835 u89 89),(R u123 Z3026 123),(R u123 Z3026 123)⟩⟩,⟨⟨Z669,Z4172,Z7542,Z669⟩,⟨Z1485,Z4966,Z1485,Z1485⟩,⟨(R u112 Z2269 112),Z6134,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3320,(R (R Z7042 u74 74) u89 89),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z178,Z3555,(R (R (R Z7205 u34 34) u74 74) u98 98),Z178⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4464,(R (R Z7731 u89 89) u125 125),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1765,Z5107,Z1765,Z1765⟩,⟨(R u112 Z2435 112),(R (R (R Z6455 u34 34) u85 85) u98 98),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z336,Z3762,(R Z7331 u125 125),Z336⟩,⟨Z1164,Z4730,Z1164,Z1164⟩,⟨Z2004,Z5380,Z2004,Z2004⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6747 u125 125),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z551,Z4030,(R (R Z7444 u34 34) u98 98),Z551⟩,⟨Z1360,Z4911,Z1360,Z1360⟩,⟨Z2155,Z5859,Z2155,Z2155⟩,⟨(R Z3075 u59 59),(R Z6882 u125 125),(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨Z717,Z4230,(R Z7580 u89 89),Z717⟩,⟨(R u32 Z1532 32),Z4984,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2305,(R (R (R Z6196 u34 34) u74 74) u98 98),Z2305,Z2305⟩,⟨Z3352,(R (R Z7072 u34 34) u98 98),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3620,(R (R (R (R Z7228 u34 34) u74 74) u85 85) u98 98),(R u65 Z227 65)⟩,⟨(R Z1014 u52 52),Z4518,Z7769,(R Z1014 u52 52)⟩,⟨(R (R Z1844 u34 34) u52 52),Z5185,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u112 Z2475 112),(R Z6508 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z375,Z3829,(R (R Z7353 u34 34) u98 98),Z375⟩,⟨(R u32 Z1203 32),Z4757,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2024,Z5564,Z2024,Z2024⟩,⟨Z2840,Z6771,Z2840,Z2840⟩⟩,⟨⟨(R Z612 u74 74),Z4070,(R (R Z7491 u34 34) u98 98),(R Z612 u74 74)⟩,⟨(R Z1407 u89 89),Z4928,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2202,Z6001,Z2202,Z2202⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z6936 u34 34) u98 98),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z748,Z4294,Z7614,Z748⟩,⟨(R u32 Z1574 32),Z5006,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2336,(R Z6292 u125 125),Z2336,Z2336⟩,⟨Z3424,(R (R Z7097 u34 34) u98 98),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3463,(R (R Z7130 u34 34) u98 98),(R u65 Z31 65)⟩,⟨(R u112 (R u96 Z813 96) 112),Z4382,(R Z7663 u85 85),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1629 32),Z5034,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2376 112),Z6373,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z286,Z3677,(R (R Z7264 u74 74) u125 125),Z286⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4610,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1923,Z5228,Z1923,Z1923⟩,⟨(R u116 Z2671 116),(R (R (R Z6565 u34 34) u98 98) u125 125),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z471,Z3875,Z7404,Z471⟩,⟨Z1250,Z4792,Z1250,Z1250⟩,⟨(R u112 Z2065 112),Z5671,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u50 Z2964 50),(R Z6817 u125 125),(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z652,Z4126,(R (R Z7522 u34 34) u98 98),Z652⟩,⟨(R u96 Z1457 96),Z4949,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2237,(R Z6102 u74 74),Z2237,Z2237⟩,⟨(R Z3261 u125 125),(R (R Z6991 u89 89) u125 125),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨Z153,Z3521,(R Z7185 u74 74),Z153⟩,⟨(R u50 Z903 50),Z4434,(R Z7701 u89 89),(R u50 Z903 50)⟩,⟨(R u96 Z1650 96),Z5065,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2407 48),Z6414,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z309,Z3721,(R Z7306 u125 125),Z309⟩,⟨(R u118 Z1139 118),Z4682,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1977,Z5304,Z1977,Z1977⟩,⟨(R u118 Z2780 118),(R Z6697 u125 125),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z531,Z3986,(R Z7426 u85 85),Z531⟩,⟨Z1321,Z4875,Z1321,Z1321⟩,⟨Z2122,Z5752,Z2122,Z2122⟩,⟨(R u123 Z3032 123),(R (R Z6840 u34 34) u98 98),(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z677,Z4194,Z7549,Z677⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),Z4970,(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,⟨(R u112 Z2279 112),Z6154,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3324,Z7053,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z182,Z3561,(R Z7211 u74 74),Z182⟩,⟨(R Z984 u115 115),Z4474,(R (R Z7738 u34 34) u98 98),(R Z984 u115 115)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5137,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2457 48),(R Z6464 u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z346,Z3776,(R Z7335 u85 85),Z346⟩,⟨Z1181,Z4735,Z1181,Z1181⟩,⟨Z2010,Z5432,Z2010,Z2010⟩,⟨Z2821,(R (R (R Z6754 u34 34) u74 74) u98 98),Z2821,Z2821⟩⟩,⟨⟨(R Z562 u67 67),Z4042,(R (R (R Z7452 u34 34) u98 98) u125 125),(R Z562 u67 67)⟩,⟨Z1371,Z4916,Z1371,Z1371⟩,⟨(R Z2162 u34 34),Z5867,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u123 Z3081 123),(R Z6904 u74 74),(R u123 Z3081 123),(R u123 Z3081 123)⟩⟩,⟨⟨Z721,Z4254,(R (R Z7588 u34 34) u98 98),Z721⟩,⟨(R u96 Z1546 96),Z4991,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2311,(R Z6224 u74 74),Z2311,Z2311⟩,⟨Z3385,Z7078,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z247,Z3649,(R (R Z7235 u74 74) u85 85),Z247⟩,⟨Z1018,Z4534,(R Z7795 u125 125),Z1018⟩,⟨Z1853,Z5194,Z1853,Z1853⟩,⟨(R u112 Z2479 112),(R (R Z6529 u89 89) u125 125),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z380,Z3854,(R (R Z7359 u34 34) u98 98),Z380⟩,⟨(R u32 Z1212 32),Z4762,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2028,Z5579,Z2028,Z2028⟩,⟨(R (R Z2866 u52 52) u54 54),Z6780,(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨(R Z617 u74 74),Z4078,(R Z7500 u125 125),(R Z617 u74 74)⟩,⟨(R u32 Z1419 32),Z4932,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2214 u59 59),(R Z6026 u125 125),(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3181,(R (R Z6949 u34 34) u98 98),Z3181,Z3181⟩⟩,⟨⟨Z763,Z4316,(R (R (R (R Z7633 u34 34) u85 85) u89 89) u98 98),Z763⟩,⟨(R u32 Z1578 32),Z5011,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2344 u125 125),(R (R Z6310 u34 34) u98 98),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3432,Z7104,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3495,Z7141,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4394,(R Z7670 u85 85),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u32 Z1636 32),Z5044,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2386 112),Z6392,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z290,Z3688,(R Z7274 u74 74),Z290⟩,⟨Z1096,Z4634,Z1096,Z1096⟩,⟨(R (R Z1945 u34 34) u54 54),Z5259,(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),Z6569,(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩⟩,⟨⟨Z475,Z3879,(R Z7411 u85 85),Z475⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4806,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2073 112),Z5704,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2985,(R Z6822 u85 85),Z2985,Z2985⟩⟩,⟨⟨Z657,Z4146,(R (R Z7528 u34 34) u98 98),Z657⟩,⟨Z1473,Z4953,Z1473,Z1473⟩,⟨(R u48 Z2248 48),Z6118,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z6997 u34 34) u98 98),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z158,Z3528,(R (R Z7190 u74 74) u85 85),Z158⟩,⟨Z930,Z4446,(R Z7708 u89 89),Z930⟩,⟨(R u96 Z1654 96),Z5070,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2411 48),Z6434,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3735,(R (R Z7310 u34 34) u98 98),(R (R Z322 u3 3) u5 5)⟩,⟨Z1148,Z4696,Z1148,Z1148⟩,⟨Z1988,Z5312,Z1988,Z1988⟩,⟨(R u118 (R Z2785 u114 114) 118),(R Z6731 u74 74),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3998,(R (R Z7433 u85 85) u125 125),(R (R Z538 u3 3) u9 9)⟩,⟨Z1348,Z4903,Z1348,Z1348⟩,⟨Z2133,Z5810,Z2133,Z2133⟩,⟨(R u123 Z3044 123),(R (R (R Z6847 u34 34) u98 98) u125 125),(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨Z692,Z4202,(R Z7565 u125 125),Z692⟩,⟨(R (R (R Z1518 u85 85) u89 89) u125 125),Z4974,(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125)⟩,⟨(R u112 Z2286 112),(R Z6168 u125 125),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3328,(R (R Z7058 u34 34) u98 98),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z187,Z3589,(R (R Z7216 u74 74) u89 89),Z187⟩,⟨Z989,Z4488,(R (R Z7745 u34 34) u98 98),Z989⟩,⟨(R (R Z1815 u67 67) u115 115),Z5145,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2464 48),(R Z6480 u85 85),(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨(R Z351 u67 67),Z3783,(R (R Z7342 u85 85) u125 125),(R Z351 u67 67)⟩,⟨Z1193,Z4740,Z1193,Z1193⟩,⟨Z2016,Z5505,Z2016,Z2016⟩,⟨Z2828,(R Z6760 u74 74),Z2828,Z2828⟩⟩,⟨⟨Z567,Z4054,(R Z7460 u125 125),Z567⟩,⟨(R Z1385 u59 59),Z4920,(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R (R Z2184 u74 74) u98 98),Z5872,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨(R u116 Z3092 116),(R Z6908 u74 74),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z737,Z4268,(R (R Z7594 u34 34) u98 98),Z737⟩,⟨(R u96 Z1556 96),Z4995,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2315,(R (R Z6254 u34 34) u98 98),Z2315,Z2315⟩,⟨Z3393,(R (R Z7085 u34 34) u98 98),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z264,Z3654,(R (R Z7240 u74 74) u89 89),Z264⟩,⟨Z1023,Z4546,Z1023,Z1023⟩,⟨(R Z1866 u98 98),Z5211,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u112 Z2483 112),(R (R Z6536 u34 34) u98 98),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z389,Z3861,Z7373,Z389⟩,⟨(R u32 Z1219 32),Z4768,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2035 48),Z5583,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u116 Z2873 116),(R Z6795 u89 89),(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨Z628,Z4090,(R Z7504 u85 85),Z628⟩,⟨(R u32 Z1426 32),Z4936,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u123 Z2223 123),(R Z6035 u74 74),(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R u118 Z3202 118),Z6956,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z767,Z4330,(R (R Z7639 u85 85) u89 89),Z767⟩,⟨(R u32 Z1582 32),Z5015,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2348,(R Z6345 u125 125),Z2348,Z2348⟩,⟨Z3437,(R Z7110 u85 85),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3451,(R Z7119 u89 89),(R u65 Z20 65)⟩,⟨Z774,Z4350,(R (R (R Z7645 u34 34) u85 85) u98 98),Z774⟩,⟨(R u96 Z1603 96),Z5020,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2359 48),(R Z6357 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨Z275,Z3665,(R (R (R Z7248 u34 34) u74 74) u98 98),Z275⟩,⟨(R u116 Z1030 116),Z4574,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5216,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2516 113),(R (R Z6543 u34 34) u98 98),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z404,Z3868,(R Z7394 u125 125),Z404⟩,⟨(R u96 Z1236 96),Z4775,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2045 48),Z5602,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u123 (R u113 Z2933 113) 123),Z6803,(R u123 (R u113 Z2933 113) 123),(R u123 (R u113 Z2933 113) 123)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4100,(R (R (R Z7512 u34 34) u89 89) u98 98),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1444 96),Z4942,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u123 Z2229 123),(R (R Z6061 u34 34) u98 98),(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨(R Z3233 u59 59),(R (R (R Z6972 u34 34) u85 85) u98 98),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3506,(R Z7157 u125 125),(R u1 Z43 1)⟩,⟨(R u50 Z896 50),Z4410,(R (R (R Z7689 u34 34) u89 89) u98 98),(R u50 Z896 50)⟩,⟨(R u96 Z1643 96),Z5057,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2399,(R Z6404 u85 85),Z2399,Z2399⟩⟩,⟨⟨Z295,Z3704,(R Z7295 u85 85),Z295⟩,⟨Z1116,Z4654,Z1116,Z1116⟩,⟨Z1954,Z5265,Z1954,Z1954⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6601,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R Z481 u9 9),Z3885,Z7416,(R Z481 u9 9)⟩,⟨Z1310,Z4819,Z1310,Z1310⟩,⟨Z2084,Z5724,Z2084,Z2084⟩,⟨(R Z2996 u114 114),(R Z6830 u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z666,Z4164,Z7536,Z666⟩,⟨Z1481,Z4960,Z1481,Z1481⟩,⟨(R u48 Z2259 48),(R (R Z6130 u34 34) u98 98),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7015 u125 125),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3540,(R Z7202 u74 74),(R Z163 u3 3)⟩,⟨Z936,Z4458,(R (R Z7717 u89 89) u125 125),Z936⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5097,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2432 112),(R (R Z6452 u85 85) u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z330,Z3759,(R (R Z7322 u34 34) u98 98),Z330⟩,⟨Z1161,Z4718,Z1161,Z1161⟩,⟨Z1996,Z5375,Z1996,Z1996⟩,⟨Z2797,Z6740,Z2797,Z2797⟩⟩,⟨⟨Z545,Z4014,(R Z7440 u89 89),Z545⟩,⟨(R (R Z1357 u74 74) u89 89),Z4908,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2143,Z5837,Z2143,Z2143⟩,⟨(R u123 (R Z3051 u115 115) 123),Z6860,(R u123 (R Z3051 u115 115) 123),(R u123 (R Z3051 u115 115) 123)⟩⟩,⟨⟨Z705,Z4214,(R (R Z7577 u85 85) u125 125),Z705⟩,⟨(R u32 Z1523 32),Z4980,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2301,(R (R (R Z6193 u34 34) u74 74) u98 98),Z2301,Z2301⟩,⟨Z3339,Z7069,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3617,(R Z7223 u74 74),(R Z192 u67 67)⟩,⟨Z997,Z4510,(R (R Z7763 u34 34) u98 98),Z997⟩,⟨(R Z1840 u34 34),Z5173,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u112 Z2472 112),(R (R (R Z6496 u34 34) u89 89) u98 98),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z359,Z3826,(R Z7349 u89 89),Z359⟩,⟨(R Z1198 u85 85),Z4751,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2021,Z5536,Z2021,Z2021⟩,⟨(R Z2836 u115 115),(R Z6768 u89 89),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z600,Z4064,(R Z7485 u125 125),Z600⟩,⟨(R u123 Z1404 123),Z4925,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨Z2189,(R Z5987 u89 89),Z2189,Z2189⟩,⟨(R (R Z3126 u53 53) u57 57),Z6924,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z745,Z4288,Z7605,Z745⟩,⟨(R u96 Z1561 96),Z5001,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2330,Z6268,Z2330,Z2330⟩,⟨Z3412,(R Z7094 u125 125),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3456,(R Z7125 u89 89),(R u65 Z28 65)⟩,⟨(R u48 (R u32 Z793 32) 48),Z4370,(R Z7657 u85 85),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1607 96),Z5030,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2363 48),(R (R Z6364 u34 34) u98 98),(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨Z282,Z3672,(R (R (R Z7254 u34 34) u74 74) u98 98),Z282⟩,⟨Z1036,Z4594,Z1036,Z1036⟩,⟨Z1919,Z5225,Z1919,Z1919⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R Z6557 u34 34) u98 98),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩⟩,⟨⟨(R u65 Z450 65),Z3872,(R Z7400 u89 89),(R u65 Z450 65)⟩,⟨(R u96 Z1244 96),Z4779,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2058 112),Z5652,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2959,Z6810,Z2959,Z2959⟩⟩,⟨⟨Z648,Z4114,(R Z7518 u89 89),Z648⟩,⟨(R u96 Z1451 96),Z4946,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2233,Z6085,Z2233,Z2233⟩,⟨(R u123 Z3254 123),(R Z6985 u89 89),(R u123 Z3254 123),(R u123 Z3254 123)⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3514,(R (R (R Z7178 u34 34) u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨Z900,Z4424,(R (R (R (R Z7696 u34 34) u89 89) u98 98) u125 125),Z900⟩,⟨(R u96 Z1647 96),Z5062,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2404 48),(R (R Z6411 u34 34) u98 98),(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z299,Z3715,Z7299,Z299⟩,⟨(R u118 Z1134 118),Z4664,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u118 Z1966 118),Z5280,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 Z2774 118),Z6640,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z518,Z3980,(R (R Z7423 u85 85) u89 89),Z518⟩,⟨Z1315,Z4854,Z1315,Z1315⟩,⟨Z2110,Z5745,Z2110,Z2110⟩,⟨(R u123 Z3028 123),(R Z6836 u89 89),(R u123 Z3028 123),(R u123 Z3028 123)⟩⟩,⟨⟨Z670,Z4174,Z7543,Z670⟩,⟨Z1486,Z4967,Z1486,Z1486⟩,⟨(R u112 Z2273 112),Z6137,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3321,(R (R (R Z7043 u34 34) u74 74) u98 98),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z179,Z3557,(R Z7206 u74 74),Z179⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4466,(R (R Z7733 u34 34) u98 98),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1770,Z5116,Z1770,Z1770⟩,⟨(R u112 Z2436 112),(R (R (R Z6456 u34 34) u85 85) u98 98),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z340,Z3763,(R (R Z7332 u85 85) u89 89),Z340⟩,⟨Z1167,Z4732,Z1167,Z1167⟩,⟨Z2006,Z5414,Z2006,Z2006⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6750 u74 74),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z557,Z4032,(R (R Z7445 u34 34) u98 98),Z557⟩,⟨Z1362,Z4912,Z1362,Z1362⟩,⟨(R Z2157 u34 34),Z5862,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R (R Z3077 u52 52) u59 59),(R (R Z6891 u34 34) u98 98),(R (R Z3077 u52 52) u59 59),(R (R Z3077 u52 52) u59 59)⟩⟩,⟨⟨(R Z718 u74 74),Z4234,(R Z7581 u89 89),(R Z718 u74 74)⟩,⟨(R u32 Z1533 32),Z4985,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2306,(R Z6198 u74 74),Z2306,Z2306⟩,⟨Z3372,Z7073,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3644,(R (R Z7230 u74 74) u85 85),(R u65 Z231 65)⟩,⟨(R Z1015 u52 52),Z4522,(R Z7775 u125 125),(R Z1015 u52 52)⟩,⟨(R u116 Z1850 116),Z5186,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u112 Z2476 112),(R Z6518 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z377,Z3830,(R (R Z7354 u34 34) u98 98),Z377⟩,⟨(R u32 Z1206 32),Z4758,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2025,Z5571,Z2025,Z2025⟩,⟨(R (R Z2861 u52 52) u54 54),Z6775,(R (R Z2861 u52 52) u54 54),(R (R Z2861 u52 52) u54 54)⟩⟩,⟨⟨(R Z613 u74 74),Z4072,Z7492,(R Z613 u74 74)⟩,⟨Z1413,Z4929,Z1413,Z1413⟩,⟨Z2204,Z6003,Z2204,Z2204⟩,⟨Z3158,(R Z6945 u125 125),Z3158,Z3158⟩⟩,⟨⟨Z749,Z4304,(R Z7617 u125 125),Z749⟩,⟨(R u32 Z1575 32),Z5007,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2339,Z6293,Z2339,Z2339⟩,⟨Z3425,Z7099,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3464,(R (R Z7133 u34 34) u98 98),(R u65 Z32 65)⟩,⟨(R u112 (R u96 Z819 96) 112),Z4386,(R Z7664 u85 85),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1630 32),Z5035,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2377 112),Z6385,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨Z287,Z3680,(R Z7265 u74 74),Z287⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4614,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1924,Z5233,Z1924,Z1924⟩,⟨(R u116 Z2672 116),(R (R (R Z6566 u34 34) u98 98) u125 125),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z472,Z3876,Z7407,Z472⟩,⟨Z1255,Z4799,Z1255,Z1255⟩,⟨(R u112 Z2067 112),Z5679,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2965,(R (R Z6818 u85 85) u89 89),Z2965,Z2965⟩⟩,⟨⟨Z653,Z4130,(R (R Z7523 u34 34) u98 98),Z653⟩,⟨(R u96 Z1458 96),Z4950,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2242,(R Z6104 u74 74),Z2242,Z2242⟩,⟨Z3264,(R (R Z6992 u34 34) u98 98),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z154,Z3522,(R (R Z7187 u74 74) u125 125),Z154⟩,⟨(R Z904 u17 17),Z4438,(R Z7702 u89 89),(R Z904 u17 17)⟩,⟨(R u96 Z1651 96),Z5067,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2408 48),Z6417,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z310,Z3722,Z7307,Z310⟩,⟨(R u118 Z1140 118),Z4686,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1978,Z5305,Z1978,Z1978⟩,⟨(R u118 (R Z2781 u114 114) 118),(R Z6708 u125 125),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3992,(R Z7427 u85 85),(R (R Z533 u3 3) u9 9)⟩,⟨Z1327,Z4876,Z1327,Z1327⟩,⟨Z2128,Z5785,Z2128,Z2128⟩,⟨(R u123 Z3035 123),(R (R Z6841 u34 34) u98 98),(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z678,Z4196,(R Z7551 u125 125),Z678⟩,⟨(R (R Z1515 u89 89) u125 125),Z4971,(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,⟨(R u112 Z2280 112),Z6156,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3325,Z7055,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z184,Z3564,(R Z7212 u74 74),Z184⟩,⟨(R (R Z985 u67 67) u115 115),Z4478,(R (R (R Z7740 u34 34) u98 98) u125 125),(R (R Z985 u67 67) u115 115)⟩,⟨Z1796,Z5139,Z1796,Z1796⟩,⟨(R u48 Z2460 48),(R Z6467 u85 85),(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨(R Z347 u67 67),Z3778,(R Z7336 u85 85),(R Z347 u67 67)⟩,⟨Z1184,Z4736,Z1184,Z1184⟩,⟨Z2013,Z5453,Z2013,Z2013⟩,⟨Z2822,(R Z6755 u74 74),Z2822,Z2822⟩⟩,⟨⟨(R Z563 u67 67),Z4046,Z7453,(R Z563 u67 67)⟩,⟨Z1374,Z4917,Z1374,Z1374⟩,⟨Z2165,Z5868,Z2165,Z2165⟩,⟨(R u123 Z3082 123),(R (R Z6905 u74 74) u85 85),(R u123 Z3082 123),(R u123 Z3082 123)⟩⟩,⟨⟨(R Z723 u74 74),Z4258,(R (R Z7589 u34 34) u98 98),(R Z723 u74 74)⟩,⟨(R u96 Z1547 96),Z4992,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2312,Z6237,Z2312,Z2312⟩,⟨Z3386,(R Z7081 u125 125),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z261,Z3651,(R (R (R Z7237 u74 74) u85 85) u125 125),Z261⟩,⟨(R u116 Z1019 116),Z4536,Z7799,(R u116 Z1019 116)⟩,⟨(R u116 Z1854 116),Z5197,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u112 Z2480 112),(R (R Z6532 u89 89) u125 125),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z382,Z3858,(R (R (R Z7361 u34 34) u98 98) u125 125),Z382⟩,⟨(R u32 Z1215 32),Z4763,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2029,Z5580,Z2029,Z2029⟩,⟨(R u118 (R u116 Z2867 116) 118),(R (R Z6783 u34 34) u98 98),(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩⟩,⟨⟨Z618,Z4080,(R (R Z7501 u85 85) u89 89),Z618⟩,⟨(R u32 Z1420 32),Z4933,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2217,Z6029,Z2217,Z2217⟩,⟨(R Z3182 u54 54),Z6950,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z764,Z4318,(R (R Z7634 u85 85) u89 89),Z764⟩,⟨(R u32 Z1579 32),Z5012,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R Z2345 u125 125),Z6313,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3433,(R Z7106 u125 125),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3500,Z7145,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4396,(R (R Z7672 u85 85) u125 125),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u32 Z1637 32),Z5046,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2387 112),(R Z6397 u125 125),(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z291,Z3697,(R Z7275 u74 74),Z291⟩,⟨Z1098,Z4638,Z1098,Z1098⟩,⟨(R Z1946 u34 34),Z5261,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),Z6570,(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩⟩,⟨⟨Z477,Z3880,(R Z7412 u89 89),Z477⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4810,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2074 112),Z5706,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2988,(R Z6825 u85 85),Z2988,Z2988⟩⟩,⟨⟨Z658,Z4150,(R (R (R Z7530 u34 34) u98 98) u125 125),Z658⟩,⟨Z1475,Z4956,Z1475,Z1475⟩,⟨(R u48 Z2249 48),(R Z6122 u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z6998 u34 34) u98 98),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z159,Z3530,(R (R Z7191 u74 74) u89 89),Z159⟩,⟨(R Z931 u114 114),Z4448,(R Z7709 u89 89),(R Z931 u114 114)⟩,⟨(R u96 Z1655 96),Z5071,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2428 112),Z6436,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3738,Z7312,(R (R Z323 u3 3) u5 5)⟩,⟨Z1149,Z4698,Z1149,Z1149⟩,⟨Z1989,Z5342,Z1989,Z1989⟩,⟨(R u118 (R Z2786 u114 114) 118),Z6732,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z539,Z4002,(R (R (R Z7434 u34 34) u89 89) u98 98),Z539⟩,⟨Z1351,Z4904,Z1351,Z1351⟩,⟨Z2134,Z5813,Z2134,Z2134⟩,⟨(R u123 (R Z3046 u115 115) 123),Z6852,(R u123 (R Z3046 u115 115) 123),(R u123 (R Z3046 u115 115) 123)⟩⟩,⟨⟨Z693,Z4204,(R (R (R Z7568 u34 34) u85 85) u98 98),Z693⟩,⟨Z1519,Z4976,Z1519,Z1519⟩,⟨(R u112 Z2287 112),(R Z6176 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3331,Z7059,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3613,(R (R (R Z7217 u34 34) u74 74) u98 98),(R Z188 u67 67)⟩,⟨Z990,Z4490,(R (R (R Z7747 u34 34) u98 98) u125 125),Z990⟩,⟨(R (R Z1817 u67 67) u115 115),Z5146,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2465 48),(R Z6484 u85 85),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R Z352 u67 67),Z3820,(R (R (R Z7343 u34 34) u89 89) u98 98),(R Z352 u67 67)⟩,⟨Z1194,Z4744,Z1194,Z1194⟩,⟨Z2017,Z5508,Z2017,Z2017⟩,⟨Z2829,(R Z6761 u74 74),Z2829,Z2829⟩⟩,⟨⟨Z588,Z4056,Z7465,Z588⟩,⟨Z1394,Z4921,Z1394,Z1394⟩,⟨(R Z2185 u74 74),Z5956,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3108,(R Z6909 u74 74),Z3108,Z3108⟩⟩,⟨⟨Z739,Z4270,(R (R (R Z7596 u34 34) u98 98) u125 125),Z739⟩,⟨(R u96 Z1557 96),Z4996,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2318,(R (R Z6255 u34 34) u98 98),Z2318,Z2318⟩,⟨Z3394,Z7086,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z267,Z3656,(R (R Z7241 u74 74) u89 89),Z267⟩,⟨(R u116 Z1024 116),Z4550,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1871,Z5212,Z1871,Z1871⟩,⟨(R u112 Z2484 112),(R (R Z6538 u34 34) u98 98),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z391,Z3862,(R Z7376 u125 125),Z391⟩,⟨(R u32 Z1221 32),Z4769,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2038 48),Z5585,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u118 (R u116 Z2878 116) 118),(R (R Z6796 u34 34) u98 98),(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩⟩,⟨⟨Z634,Z4092,(R Z7505 u85 85),Z634⟩,⟨(R u32 Z1430 32),Z4938,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2224,(R Z6036 u74 74),Z2224,Z2224⟩,⟨Z3203,(R Z6960 u89 89),Z3203,Z3203⟩⟩,⟨⟨Z768,Z4334,(R (R Z7640 u85 85) u89 89),Z768⟩,⟨(R u96 Z1599 96),Z5016,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2349 48),(R Z6346 u125 125),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3443,(R Z7111 u85 85),Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3452,(R Z7120 u89 89),(R u65 Z21 65)⟩,⟨Z775,Z4358,(R (R (R Z7648 u34 34) u85 85) u98 98),Z775⟩,⟨(R u96 Z1604 96),Z5021,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2360 48),(R (R Z6361 u34 34) u98 98),(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨Z276,Z3666,(R (R (R Z7249 u34 34) u74 74) u98 98),Z276⟩,⟨(R u116 Z1031 116),Z4578,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5217,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2517 113),(R (R Z6544 u34 34) u98 98),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z405,Z3869,(R Z7396 u125 125),Z405⟩,⟨(R u96 Z1238 96),Z4776,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2047 48),Z5603,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2946,(R Z6807 u89 89),Z2946,Z2946⟩⟩,⟨⟨Z645,Z4102,(R Z7513 u89 89),Z645⟩,⟨(R u96 Z1445 96),Z4943,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2230,(R (R Z6062 u34 34) u98 98),Z2230,Z2230⟩,⟨(R Z3234 u59 59),(R (R Z6981 u85 85) u125 125),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3509,(R Z7169 u125 125),(R u65 Z62 65)⟩,⟨Z897,Z4414,(R (R (R Z7690 u34 34) u89 89) u98 98),Z897⟩,⟨(R u96 Z1644 96),Z5058,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2401,(R Z6405 u89 89),Z2401,Z2401⟩⟩,⟨⟨Z296,Z3706,(R Z7296 u89 89),Z296⟩,⟨(R Z1119 u54 54),Z4656,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u118 Z1958 118),Z5266,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6614,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R Z483 u9 9),Z3886,Z7419,(R Z483 u9 9)⟩,⟨Z1312,Z4831,Z1312,Z1312⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5733,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z2997 u114 114),(R Z6831 u89 89),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z667,Z4166,(R Z7538 u125 125),Z667⟩,⟨Z1483,Z4961,Z1483,Z1483⟩,⟨(R u48 Z2260 48),(R (R Z6132 u34 34) u98 98),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3317,Z7018,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3543,(R (R Z7203 u74 74) u85 85),(R Z164 u3 3)⟩,⟨Z941,Z4460,(R Z7727 u89 89),Z941⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5100,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2433 112),(R (R (R Z6453 u34 34) u85 85) u98 98),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z334,Z3760,Z7323,Z334⟩,⟨Z1162,Z4720,Z1162,Z1162⟩,⟨Z2001,Z5376,Z2001,Z2001⟩,⟨Z2807,Z6744,Z2807,Z2807⟩⟩,⟨⟨Z548,Z4018,(R Z7441 u89 89),Z548⟩,⟨(R (R Z1358 u74 74) u89 89),Z4909,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2146,Z5849,Z2146,Z2146⟩,⟨Z3052,(R Z6862 u125 125),Z3052,Z3052⟩⟩,⟨⟨Z706,Z4222,(R (R (R Z7578 u34 34) u89 89) u98 98),Z706⟩,⟨(R u32 Z1530 32),Z4981,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2303,(R (R (R Z6194 u34 34) u74 74) u98 98),Z2303,Z2303⟩,⟨Z3341,(R Z7070 u85 85),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3618,(R Z7224 u74 74),(R u65 Z221 65)⟩,⟨Z1010,Z4512,(R (R (R Z7765 u34 34) u98 98) u125 125),Z1010⟩,⟨(R (R Z1842 u34 34) u52 52),Z5183,(R (R Z1842 u34 34) u52 52),(R (R Z1842 u34 34) u52 52)⟩,⟨(R u112 Z2473 112),(R Z6497 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z360,Z3827,(R Z7350 u89 89),Z360⟩,⟨Z1199,Z4752,Z1199,Z1199⟩,⟨Z2022,Z5558,Z2022,Z2022⟩,⟨(R Z2838 u115 115),(R (R Z6769 u34 34) u98 98),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z601,Z4066,(R Z7487 u125 125),Z601⟩,⟨(R u123 Z1405 123),Z4926,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨Z2191,(R (R Z5990 u34 34) u98 98),Z2191,Z2191⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z6934 u85 85),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z746,Z4290,Z7608,Z746⟩,⟨Z1572,Z5002,Z1572,Z1572⟩,⟨Z2332,Z6278,Z2332,Z2332⟩,⟨Z3417,(R Z7095 u85 85),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3460,(R (R Z7128 u34 34) u98 98),(R u65 Z29 65)⟩,⟨(R u48 (R u32 Z796 32) 48),Z4374,(R (R Z7659 u85 85) u125 125),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1608 96),Z5031,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2364 48),Z6365,(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨Z283,Z3674,(R (R (R (R Z7256 u34 34) u74 74) u98 98) u125 125),Z283⟩,⟨Z1044,Z4602,Z1044,Z1044⟩,⟨Z1920,Z5226,Z1920,Z1920⟩,⟨(R u50 (R u49 Z2531 49) 50),(R (R Z6558 u34 34) u98 98),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3873,(R (R Z7401 u34 34) u98 98),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1245 96),Z4782,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2061 112),Z5658,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2962,Z6811,Z2962,Z2962⟩⟩,⟨⟨Z650,Z4122,(R Z7519 u89 89),Z650⟩,⟨(R u96 Z1452 96),Z4947,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u123 Z2234 123),Z6092,(R u123 Z2234 123),(R u123 Z2234 123)⟩,⟨(R u123 Z3255 123),(R Z6988 u89 89),(R u123 Z3255 123),(R u123 Z3255 123)⟩⟩⟩,⟨⟨⟨Z141,Z3515,(R Z7180 u74 74),Z141⟩,⟨(R u50 Z901 50),Z4426,(R Z7697 u89 89),(R u50 Z901 50)⟩,⟨(R u96 Z1648 96),Z5063,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2405 48),(R (R Z6412 u34 34) u98 98),(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z300,Z3716,Z7300,Z300⟩,⟨(R u118 Z1137 118),Z4666,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u118 Z1970 118),Z5293,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 Z2775 118),(R Z6649 u125 125),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z519,Z3982,(R (R (R Z7424 u34 34) u85 85) u98 98),Z519⟩,⟨Z1316,Z4861,Z1316,Z1316⟩,⟨Z2113,Z5746,Z2113,Z2113⟩,⟨(R u123 Z3029 123),(R (R Z6838 u89 89) u125 125),(R u123 Z3029 123),(R u123 Z3029 123)⟩⟩,⟨⟨Z671,Z4178,(R Z7545 u125 125),Z671⟩,⟨Z1489,Z4968,Z1489,Z1489⟩,⟨(R u112 Z2274 112),Z6140,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3322,(R Z7044 u74 74),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z180,Z3559,(R Z7207 u74 74),Z180⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4468,(R (R Z7734 u34 34) u98 98),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5122,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2437 112),(R Z6458 u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z341,Z3764,(R (R (R Z7333 u34 34) u85 85) u98 98),Z341⟩,⟨Z1173,Z4733,Z1173,Z1173⟩,⟨Z2007,Z5417,Z2007,Z2007⟩,⟨Z2815,(R (R Z6752 u74 74) u85 85),Z2815,Z2815⟩⟩,⟨⟨(R Z559 u67 67),Z4034,(R (R Z7446 u34 34) u98 98),(R Z559 u67 67)⟩,⟨Z1363,Z4913,Z1363,Z1363⟩,⟨(R Z2158 u34 34),Z5864,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R Z3078 u52 52),Z6897,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R Z719 u74 74),Z4236,(R Z7584 u89 89),(R Z719 u74 74)⟩,⟨(R u32 Z1534 32),Z4986,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2309,(R Z6201 u74 74),Z2309,Z2309⟩,⟨Z3375,Z7074,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3645,(R (R Z7231 u74 74) u85 85),(R u65 Z233 65)⟩,⟨Z1016,Z4526,(R Z7781 u125 125),Z1016⟩,⟨Z1851,Z5189,Z1851,Z1851⟩,⟨(R u112 Z2477 112),(R Z6520 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z378,Z3831,(R (R Z7355 u34 34) u98 98),Z378⟩,⟨(R u32 Z1209 32),Z4760,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2026,Z5577,Z2026,Z2026⟩,⟨(R (R Z2862 u52 52) u54 54),Z6776,(R (R Z2862 u52 52) u54 54),(R (R Z2862 u52 52) u54 54)⟩⟩,⟨⟨(R Z614 u74 74),Z4074,Z7494,(R Z614 u74 74)⟩,⟨(R u32 Z1414 32),Z4930,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2207,Z6004,Z2207,Z2207⟩,⟨(R Z3179 u54 54),Z6946,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z761,Z4306,(R Z7629 u125 125),Z761⟩,⟨(R u32 Z1576 32),Z5009,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2342 u125 125),(R Z6307 u89 89),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3427,Z7100,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3465,(R (R Z7134 u34 34) u98 98),(R (R u65 Z34 65) u67 67)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4390,(R (R Z7666 u85 85) u125 125),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1634 32),Z5036,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2378 112),Z6389,(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z288,Z3683,(R Z7269 u74 74),Z288⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4618,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1928,Z5236,Z1928,Z1928⟩,⟨(R u116 Z2673 116),(R (R (R Z6567 u34 34) u98 98) u125 125),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z473,Z3877,Z7408,Z473⟩,⟨(R (R Z1275 u9 9) u17 17),Z4800,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2070 112),Z5692,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u50 Z2966 50),(R (R (R Z6819 u34 34) u85 85) u98 98),(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨Z654,Z4134,(R (R Z7524 u34 34) u98 98),Z654⟩,⟨Z1463,Z4951,Z1463,Z1463⟩,⟨(R u48 Z2243 48),Z6106,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z6993 u34 34) u98 98),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z156,Z3524,(R Z7188 u74 74),Z156⟩,⟨Z920,Z4442,(R (R Z7704 u89 89) u125 125),Z920⟩,⟨(R u96 Z1652 96),Z5068,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2409 48),Z6418,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z320,Z3724,(R Z7308 u85 85),Z320⟩,⟨(R u118 Z1141 118),Z4690,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1980,Z5306,Z1980,Z1980⟩,⟨(R u118 (R Z2782 u114 114) 118),(R Z6720 u89 89),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3994,(R Z7430 u85 85),(R (R Z534 u3 3) u9 9)⟩,⟨Z1328,Z4883,Z1328,Z1328⟩,⟨Z2130,Z5788,Z2130,Z2130⟩,⟨(R u123 Z3037 123),(R (R Z6844 u34 34) u98 98),(R u123 Z3037 123),(R u123 Z3037 123)⟩⟩,⟨⟨Z680,Z4198,Z7561,Z680⟩,⟨(R (R Z1516 u85 85) u125 125),Z4972,(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,⟨(R u112 Z2281 112),Z6160,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3326,(R Z7056 u85 85),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z185,Z3566,(R (R Z7214 u74 74) u125 125),Z185⟩,⟨(R (R Z986 u67 67) u115 115),Z4482,(R (R Z7741 u34 34) u98 98),(R (R Z986 u67 67) u115 115)⟩,⟨(R Z1812 u115 115),Z5143,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2462 48),(R Z6468 u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨(R Z348 u67 67),Z3780,(R Z7339 u85 85),(R Z348 u67 67)⟩,⟨Z1191,Z4737,Z1191,Z1191⟩,⟨Z2014,Z5459,Z2014,Z2014⟩,⟨Z2823,(R Z6756 u74 74),Z2823,Z2823⟩⟩,⟨⟨(R Z564 u67 67),Z4050,Z7454,(R Z564 u67 67)⟩,⟨Z1377,Z4918,Z1377,Z1377⟩,⟨Z2168,Z5870,Z2168,Z2168⟩,⟨(R u123 (R u116 Z3086 116) 123),(R (R Z6906 u74 74) u89 89),(R u123 (R u116 Z3086 116) 123),(R u123 (R u116 Z3086 116) 123)⟩⟩,⟨⟨Z724,Z4260,(R (R Z7590 u34 34) u98 98),Z724⟩,⟨(R u96 Z1548 96),Z4993,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2313,(R Z6246 u85 85),Z2313,Z2313⟩,⟨Z3388,Z7082,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z262,Z3652,(R (R (R (R Z7238 u34 34) u74 74) u89 89) u98 98),Z262⟩,⟨Z1021,Z4538,(R Z7816 u125 125),Z1021⟩,⟨(R u116 Z1863 116),Z5198,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u112 Z2481 112),(R (R Z6533 u34 34) u98 98),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z385,Z3859,(R Z7369 u125 125),Z385⟩,⟨(R u32 Z1216 32),Z4765,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2030,Z5581,Z2030,Z2030⟩,⟨(R u118 Z2870 118),Z6793,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z621,Z4082,(R (R (R Z7502 u34 34) u85 85) u98 98),Z621⟩,⟨(R u32 Z1424 32),Z4934,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u123 Z2218 123),(R Z6033 u74 74),(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨(R Z3184 u54 54),Z6951,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z765,Z4324,(R (R Z7635 u85 85) u89 89),Z765⟩,⟨(R u32 Z1580 32),Z5013,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2346 u125 125),Z6317,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3434,(R (R Z7107 u85 85) u89 89),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3501,Z7148,(R u1 Z38 1)⟩,⟨Z883,Z4398,(R (R Z7684 u85 85) u125 125),Z883⟩,⟨(R u32 Z1638 32),Z5053,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2388 112),(R Z6398 u125 125),(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z292,Z3699,(R (R Z7277 u74 74) u125 125),Z292⟩,⟨Z1100,Z4642,Z1100,Z1100⟩,⟨(R Z1948 u54 54),Z5262,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),Z6572,(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩⟩,⟨⟨Z478,Z3881,(R (R Z7413 u34 34) u98 98),Z478⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4814,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2076 112),Z5707,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2991,(R Z6826 u85 85),Z2991,Z2991⟩⟩,⟨⟨Z659,Z4154,Z7531,Z659⟩,⟨Z1476,Z4957,Z1476,Z1476⟩,⟨(R u48 Z2253 48),(R Z6124 u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7000 u34 34) u98 98) u125 125),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z160,Z3531,(R (R (R Z7192 u34 34) u74 74) u98 98),Z160⟩,⟨(R Z932 u114 114),Z4450,(R (R Z7711 u89 89) u125 125),(R Z932 u114 114)⟩,⟨(R u96 Z1656 96),Z5072,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2429 112),Z6440,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3739,Z7316,(R (R Z326 u3 3) u5 5)⟩,⟨Z1151,Z4702,Z1151,Z1151⟩,⟨Z1990,Z5353,Z1990,Z1990⟩,⟨Z2787,Z6734,Z2787,Z2787⟩⟩,⟨⟨Z541,Z4006,(R Z7435 u89 89),Z541⟩,⟨(R (R Z1354 u74 74) u89 89),Z4905,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2135,Z5815,Z2135,Z2135⟩,⟨(R u123 (R Z3047 u115 115) 123),Z6853,(R u123 (R Z3047 u115 115) 123),(R u123 (R Z3047 u115 115) 123)⟩⟩,⟨⟨Z694,Z4206,(R Z7569 u85 85),Z694⟩,⟨(R u32 Z1520 32),Z4977,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2292,(R Z6178 u74 74),Z2292,Z2292⟩,⟨Z3333,Z7060,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3614,(R Z7218 u74 74),(R Z189 u67 67)⟩,⟨Z991,Z4494,(R (R Z7750 u34 34) u98 98),Z991⟩,⟨Z1818,Z5147,Z1818,Z1818⟩,⟨(R u48 Z2467 48),(R (R (R Z6493 u34 34) u89 89) u98 98),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z353,Z3823,(R Z7344 u89 89),Z353⟩,⟨(R Z1195 u85 85),Z4745,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2018,Z5524,Z2018,Z2018⟩,⟨Z2833,Z6764,Z2833,Z2833⟩⟩,⟨⟨Z590,Z4058,(R Z7467 u125 125),Z590⟩,⟨(R u123 Z1395 123),Z4922,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R (R Z2186 u74 74) u98 98),Z5958,(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨Z3109,(R Z6910 u74 74),Z3109,Z3109⟩⟩,⟨⟨Z740,Z4274,Z7597,Z740⟩,⟨(R u96 Z1558 96),Z4997,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2319,Z6257,Z2319,Z2319⟩,⟨Z3395,Z7087,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3658,(R (R Z7244 u74 74) u89 89),(R Z268 u5 5)⟩,⟨(R u116 Z1025 116),Z4554,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1873,Z5213,Z1873,Z1873⟩,⟨(R u112 Z2485 112),(R (R Z6540 u34 34) u98 98),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z392,Z3863,Z7379,Z392⟩,⟨(R u96 Z1229 96),Z4770,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2039 48),Z5586,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u118 (R u116 Z2879 116) 118),Z6797,(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4094,(R Z7508 u85 85),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1431 32),Z4939,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u123 Z2225 123),Z6040,(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨(R u118 Z3204 118),(R (R Z6961 u34 34) u98 98),(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨Z771,Z4338,(R (R (R Z7642 u85 85) u89 89) u125 125),Z771⟩,⟨(R u96 Z1600 96),Z5017,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2350 48),(R Z6347 u125 125),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3445,(R Z7114 u85 85),Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3454,(R Z7121 u89 89),(R u65 Z22 65)⟩,⟨Z777,Z4362,(R (R (R Z7649 u34 34) u85 85) u98 98),Z777⟩,⟨(R u96 Z1605 96),Z5028,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2361 48),(R (R Z6362 u34 34) u98 98),(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨Z277,Z3668,(R (R (R Z7250 u34 34) u74 74) u98 98),Z277⟩,⟨(R u116 Z1034 116),Z4582,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1899,Z5222,Z1899,Z1899⟩,⟨(R u113 Z2518 113),(R (R Z6553 u34 34) u98 98),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z443 65),Z3870,Z7398,(R u65 Z443 65)⟩,⟨(R u96 Z1241 96),Z4777,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2048 48),Z5624,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u50 Z2957 50),(R (R Z6808 u34 34) u98 98),(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z646,Z4106,(R Z7514 u89 89),Z646⟩,⟨(R u96 Z1446 96),Z4944,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u123 Z2231 123),(R (R Z6063 u34 34) u98 98),(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨Z3235,(R (R (R Z6982 u34 34) u89 89) u98 98),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3510,(R Z7174 u74 74),(R u65 Z64 65)⟩,⟨(R u50 Z898 50),Z4418,(R (R (R Z7693 u34 34) u89 89) u98 98),(R u50 Z898 50)⟩,⟨(R u96 Z1645 96),Z5059,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2402 48),(R Z6407 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z297,Z3708,(R (R Z7297 u34 34) u98 98),Z297⟩,⟨(R Z1121 u54 54),Z4658,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1959,Z5267,Z1959,Z1959⟩,⟨(R u113 Z2719 113),Z6616,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z484 u9 9),Z3974,Z7420,(R Z484 u9 9)⟩,⟨Z1313,Z4848,Z1313,Z1313⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5743,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z2998 u114 114),(R Z6832 u89 89),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z668,Z4170,Z7539,Z668⟩,⟨Z1484,Z4963,Z1484,Z1484⟩,⟨(R u48 Z2261 48),Z6133,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3319,(R Z7039 u74 74),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3553,(R (R Z7204 u74 74) u89 89),(R Z165 u3 3)⟩,⟨(R (R Z957 u3 3) u17 17),Z4462,(R (R Z7729 u89 89) u125 125),(R (R Z957 u3 3) u17 17)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5106,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2434 112),(R (R (R Z6454 u34 34) u85 85) u98 98),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z335,Z3761,Z7328,Z335⟩,⟨Z1163,Z4722,Z1163,Z1163⟩,⟨Z2002,Z5379,Z2002,Z2002⟩,⟨(R (R Z2809 u51 51) u53 53),Z6745,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z550,Z4022,(R (R Z7443 u89 89) u125 125),Z550⟩,⟨(R Z1359 u74 74),Z4910,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2152,Z5852,Z2152,Z2152⟩,⟨(R (R Z3073 u52 52) u59 59),(R Z6880 u125 125),(R (R Z3073 u52 52) u59 59),(R (R Z3073 u52 52) u59 59)⟩⟩,⟨⟨Z707,Z4228,(R Z7579 u89 89),Z707⟩,⟨(R u32 Z1531 32),Z4983,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2304,(R (R (R Z6195 u34 34) u74 74) u98 98),Z2304,Z2304⟩,⟨Z3351,(R Z7071 u89 89),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3619,(R (R (R Z7227 u74 74) u85 85) u89 89),(R u65 Z225 65)⟩,⟨(R Z1011 u52 52),Z4514,(R (R (R Z7767 u34 34) u98 98) u125 125),(R Z1011 u52 52)⟩,⟨(R Z1843 u52 52),Z5184,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2474 112),(R Z6501 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z365,Z3828,(R (R Z7352 u89 89) u125 125),Z365⟩,⟨(R Z1200 u85 85),Z4754,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2023,Z5563,Z2023,Z2023⟩,⟨(R Z2839 u115 115),Z6770,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z611,Z4068,(R Z7489 u85 85),Z611⟩,⟨(R u123 Z1406 123),Z4927,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨Z2193,(R (R Z5992 u34 34) u98 98),Z2193,Z2193⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z6935 u89 89),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z747,Z4292,(R Z7611 u125 125),Z747⟩,⟨(R u32 Z1573 32),Z5004,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2334,Z6284,Z2334,Z2334⟩,⟨Z3418,(R Z7096 u89 89),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3462,(R (R Z7129 u34 34) u98 98),(R u65 Z30 65)⟩,⟨(R u48 (R u32 Z797 32) 48),Z4378,(R Z7660 u85 85),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1624,Z5033,Z1624,Z1624⟩,⟨(R u112 Z2375 112),Z6369,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨Z284,Z3675,(R Z7262 u74 74),Z284⟩,⟨(R (R Z1064 u17 17) u53 53),Z4606,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1922,Z5227,Z1922,Z1922⟩,⟨(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54),(R (R Z6560 u34 34) u98 98),(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54),(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54)⟩⟩,⟨⟨Z470,Z3874,Z7403,Z470⟩,⟨(R u96 Z1247 96),Z4784,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2064 112),Z5662,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u50 Z2963 50),Z6814,(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨Z651,Z4124,(R (R Z7521 u89 89) u125 125),Z651⟩,⟨(R u96 Z1456 96),Z4948,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u123 Z2235 123),(R Z6098 u125 125),(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨(R u123 Z3256 123),(R Z6989 u89 89),(R u123 Z3256 123),(R u123 Z3256 123)⟩⟩⟩,⟨⟨⟨Z152,Z3519,(R Z7184 u74 74),Z152⟩,⟨(R u50 Z902 50),Z4430,(R Z7698 u89 89),(R u50 Z902 50)⟩,⟨(R u96 Z1649 96),Z5064,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2406 48),Z6413,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z308,Z3719,Z7303,Z308⟩,⟨Z1138,Z4674,Z1138,Z1138⟩,⟨(R Z1972 u98 98),Z5303,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u118 Z2776 118),Z6692,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z522,Z3984,(R Z7425 u85 85),Z522⟩,⟨Z1317,Z4868,Z1317,Z1317⟩,⟨Z2121,Z5749,Z2121,Z2121⟩,⟨(R u123 Z3031 123),(R (R Z6839 u34 34) u98 98),(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z676,Z4182,Z7548,Z676⟩,⟨(R (R Z1513 u85 85) u89 89),Z4969,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2275 112),Z6153,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3323,(R Z7050 u74 74),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z181,Z3560,(R Z7208 u74 74),Z181⟩,⟨Z967,Z4470,(R (R Z7737 u34 34) u98 98),Z967⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5126,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2453,(R Z6462 u85 85),Z2453,Z2453⟩⟩,⟨⟨Z342,Z3775,(R Z7334 u85 85),Z342⟩,⟨Z1180,Z4734,Z1180,Z1180⟩,⟨Z2009,Z5422,Z2009,Z2009⟩,⟨Z2816,(R (R Z6753 u74 74) u89 89),Z2816,Z2816⟩⟩,⟨⟨(R Z560 u67 67),Z4038,(R (R Z7450 u34 34) u98 98),(R Z560 u67 67)⟩,⟨Z1368,Z4915,Z1368,Z1368⟩,⟨(R Z2161 u34 34),Z5865,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R u123 (R u116 Z3080 116) 123),(R Z6903 u74 74),(R u123 (R u116 Z3080 116) 123),(R u123 (R u116 Z3080 116) 123)⟩⟩,⟨⟨(R Z720 u74 74),Z4238,(R Z7585 u89 89),(R Z720 u74 74)⟩,⟨(R u32 Z1535 32),Z4988,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2310,(R Z6205 u74 74),Z2310,Z2310⟩,⟨Z3384,Z7075,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3647,(R (R Z7234 u74 74) u85 85),(R u65 Z238 65)⟩,⟨Z1017,Z4530,(R Z7793 u125 125),Z1017⟩,⟨(R u116 Z1852 116),Z5192,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u112 Z2478 112),(R Z6524 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z379,Z3832,(R (R Z7358 u34 34) u98 98),Z379⟩,⟨(R u32 Z1210 32),Z4761,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2027,Z5578,Z2027,Z2027⟩,⟨(R Z2865 u52 52),(R Z6778 u125 125),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z616,Z4076,Z7497,Z616⟩,⟨(R u32 Z1418 32),Z4931,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2212 u59 59),Z6020,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R Z3180 u54 54),(R Z6948 u89 89),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z762,Z4314,(R Z7631 u125 125),Z762⟩,⟨(R u32 Z1577 32),Z5010,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2343,(R (R Z6309 u34 34) u98 98),Z2343,Z2343⟩,⟨Z3428,Z7103,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3467,(R (R (R Z7136 u34 34) u98 98) u125 125),Z35⟩,⟨(R u112 (R u96 Z823 96) 112),Z4392,(R Z7669 u85 85),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1635 32),Z5042,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2385 112),Z6391,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z289,Z3684,(R (R Z7271 u74 74) u125 125),Z289⟩,⟨Z1095,Z4630,Z1095,Z1095⟩,⟨Z1933,Z5242,Z1933,Z1933⟩,⟨(R u116 Z2674 116),(R (R (R Z6568 u34 34) u98 98) u125 125),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z474,Z3878,(R Z7410 u125 125),Z474⟩,⟨(R (R Z1276 u17 17) u57 57),Z4805,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R u112 Z2071 112),Z5697,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2984,(R Z6821 u85 85),Z2984,Z2984⟩⟩,⟨⟨Z656,Z4138,(R (R Z7527 u34 34) u98 98),Z656⟩,⟨Z1466,Z4952,Z1466,Z1466⟩,⟨(R u48 Z2247 48),Z6111,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z6994 u34 34) u98 98),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z157,Z3525,(R Z7189 u74 74),Z157⟩,⟨Z926,Z4444,(R Z7705 u89 89),Z926⟩,⟨(R u96 Z1653 96),Z5069,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2410 48),Z6424,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3733,(R Z7309 u89 89),(R (R Z321 u3 3) u5 5)⟩,⟨(R Z1142 u85 85),Z4694,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1983,Z5309,Z1983,Z1983⟩,⟨(R u118 (R Z2783 u114 114) 118),(R (R Z6721 u34 34) u98 98),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3996,(R Z7431 u85 85),(R (R Z536 u3 3) u9 9)⟩,⟨Z1333,Z4900,Z1333,Z1333⟩,⟨Z2131,Z5795,Z2131,Z2131⟩,⟨(R u123 Z3041 123),(R (R Z6845 u34 34) u98 98),(R u123 Z3041 123),(R u123 Z3041 123)⟩⟩,⟨⟨Z681,Z4200,(R Z7563 u125 125),Z681⟩,⟨(R (R (R Z1517 u85 85) u89 89) u125 125),Z4973,(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125)⟩,⟨(R u112 Z2285 112),(R Z6166 u125 125),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3327,(R Z7057 u89 89),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z186,Z3572,(R (R Z7215 u74 74) u85 85),Z186⟩,⟨(R (R Z988 u67 67) u115 115),Z4486,(R (R Z7744 u34 34) u98 98),(R (R Z988 u67 67) u115 115)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5144,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2463 48),(R Z6478 u85 85),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R Z349 u67 67),Z3782,(R Z7340 u85 85),(R Z349 u67 67)⟩,⟨Z1192,Z4738,Z1192,Z1192⟩,⟨Z2015,Z5501,Z2015,Z2015⟩,⟨Z2827,(R Z6757 u74 74),Z2827,Z2827⟩⟩,⟨⟨Z565,Z4052,Z7458,Z565⟩,⟨Z1381,Z4919,Z1381,Z1381⟩,⟨(R Z2183 u98 98),Z5871,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u123 (R u116 Z3087 116) 123),(R (R (R Z6907 u34 34) u74 74) u98 98),(R u123 (R u116 Z3087 116) 123),(R u123 (R u116 Z3087 116) 123)⟩⟩,⟨⟨Z735,Z4262,(R (R Z7593 u34 34) u98 98),Z735⟩,⟨(R u96 Z1549 96),Z4994,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2314,(R (R Z6253 u34 34) u98 98),Z2314,Z2314⟩,⟨Z3392,(R Z7083 u85 85),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z263,Z3653,(R (R Z7239 u74 74) u89 89),Z263⟩,⟨(R u116 Z1022 116),Z4542,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u116 Z1864 116),Z5208,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u112 Z2482 112),(R (R Z6534 u34 34) u98 98),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z386,Z3860,Z7370,Z386⟩,⟨(R u32 Z1218 32),Z4767,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2032 48),Z5582,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u116 Z2872 116),(R Z6794 u85 85),(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨Z622,Z4084,(R Z7503 u85 85),Z622⟩,⟨(R u32 Z1425 32),Z4935,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2219,(R Z6034 u74 74),Z2219,Z2219⟩,⟨(R u118 Z3201 118),Z6952,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z766,Z4326,(R (R Z7636 u85 85) u89 89),Z766⟩,⟨(R u32 Z1581 32),Z5014,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2347 u125 125),Z6340,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3436,(R (R (R Z7108 u34 34) u85 85) u98 98),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3503,(R Z7151 u125 125),(R u1 Z40 1)⟩,⟨Z894,Z4402,(R (R Z7686 u85 85) u125 125),Z894⟩,⟨(R u32 Z1639 32),Z5055,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2389 112),(R Z6400 u125 125),(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z293,Z3701,(R Z7287 u74 74),Z293⟩,⟨Z1101,Z4646,Z1101,Z1101⟩,⟨(R (R Z1950 u34 34) u54 54),Z5263,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),Z6586,(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩⟩,⟨⟨Z479,Z3883,Z7414,Z479⟩,⟨Z1307,Z4817,Z1307,Z1307⟩,⟨Z2079,Z5712,Z2079,Z2079⟩,⟨(R Z2993 u114 114),(R (R Z6828 u85 85) u125 125),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z660,Z4158,Z7532,Z660⟩,⟨Z1477,Z4958,Z1477,Z1477⟩,⟨(R u48 Z2254 48),(R Z6126 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7006,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z161,Z3533,(R Z7199 u74 74),Z161⟩,⟨(R Z933 u114 114),Z4452,(R Z7714 u89 89),(R Z933 u114 114)⟩,⟨(R u96 Z1657 96),Z5078,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2430 112),(R Z6448 u125 125),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z328,Z3756,(R Z7319 u125 125),Z328⟩,⟨Z1159,Z4706,Z1159,Z1159⟩,⟨Z1993,Z5362,Z1993,Z1993⟩,⟨Z2795,(R (R Z6738 u34 34) u98 98),Z2795,Z2795⟩⟩,⟨⟨Z542,Z4008,(R Z7436 u89 89),Z542⟩,⟨(R Z1355 u89 89),Z4906,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2136,Z5816,Z2136,Z2136⟩,⟨(R u123 (R Z3049 u115 115) 123),Z6856,(R u123 (R Z3049 u115 115) 123),(R u123 (R Z3049 u115 115) 123)⟩⟩,⟨⟨Z695,Z4210,(R Z7570 u85 85),Z695⟩,⟨(R u32 Z1521 32),Z4978,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2295,(R Z6180 u74 74),Z2295,Z2295⟩,⟨Z3335,Z7064,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3615,(R Z7219 u74 74),(R Z190 u67 67)⟩,⟨Z992,Z4498,(R (R Z7751 u34 34) u98 98),Z992⟩,⟨Z1825,Z5160,Z1825,Z1825⟩,⟨(R u48 Z2469 48),(R (R (R Z6494 u34 34) u89 89) u98 98),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z354,Z3824,(R Z7345 u89 89),Z354⟩,⟨(R Z1196 u85 85),Z4746,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2019,Z5528,Z2019,Z2019⟩,⟨(R Z2834 u115 115),Z6766,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z591,Z4060,Z7471,Z591⟩,⟨(R u123 Z1396 123),Z4923,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨(R (R Z2187 u74 74) u98 98),(R Z5964 u74 74),(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨Z3115,(R (R Z6916 u74 74) u125 125),Z3115,Z3115⟩⟩,⟨⟨Z741,Z4282,Z7601,Z741⟩,⟨(R u96 Z1559 96),Z4999,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2326,Z6261,Z2326,Z2326⟩,⟨Z3397,Z7091,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3660,(R (R Z7245 u74 74) u89 89),(R Z269 u5 5)⟩,⟨(R u116 Z1028 116),Z4562,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R Z1893 u5 5) u33 33),Z5214,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u112 Z2487 112),(R (R Z6541 u34 34) u98 98),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z401,Z3864,(R Z7382 u125 125),Z401⟩,⟨(R u96 Z1232 96),Z4771,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2041 48),Z5597,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u123 (R u113 Z2921 113) 123),Z6798,(R u123 (R u113 Z2921 113) 123),(R u123 (R u113 Z2921 113) 123)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4096,(R Z7509 u85 85),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1432 32),Z4940,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2226,Z6046,Z2226,Z2226⟩,⟨(R Z3207 u125 125),Z6962,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z772,Z4342,(R (R (R Z7643 u34 34) u85 85) u98 98),Z772⟩,⟨(R u96 Z1601 96),Z5018,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2351 48),(R Z6348 u125 125),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3446,(R (R Z7117 u85 85) u125 125),Z3446,Z3446⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39441 ok39441)
