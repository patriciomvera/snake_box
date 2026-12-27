import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s28286 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3457353) (lf 1204357) (lf 1204357)) (node (lf 90673421238057828838834188) (lf 7822230222052832739358) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854109071898132620) (lf 141304022384682) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091597) (lf 1126034055449444378) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1171471) (lf 3391869) (lf 1171471) (lf 1171471)) (node (lf 1098981675520925860) (lf 8855337969871575646252) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 46734814781461) (lf 7231763265011608305676) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147479) (lf 9076743951245441122378) (lf 8121147479) (lf 8121147479))) (node (node (lf 7822230218758660702340) (lf 9297933711458680799248) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12685058221) (lf 141303082745889) (lf 12685058221) (lf 12685058221)) (node (lf 16711885015) (lf 7305649321597894688782) (lf 16711885015) (lf 16711885015)) (lf 139105067049149)) (node (node (lf 8117414157133615890572) (lf 7600770212876601507868) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1630279) (lf 1098966829697499156) (lf 1630279) (lf 1630279)) (node (lf 17114587355) (lf 909809593067192342) (lf 17114587355) (lf 17114587355)) (lf 3359007))) (node (node (node (lf 22541666230281) (lf 3293523) (lf 22541666230281) (lf 22541666230281)) (node (lf 26941189349391) (lf 8043618172535514284062) (lf 26941189349391) (lf 26941189349391)) (node (lf 13893197967) (lf 1157540566511796298) (lf 13893197967) (lf 13893197967)) (node (lf 17114685615) (lf 108856349179946) (lf 17114685615) (lf 17114685615))) (node (node (lf 113261375897743) (lf 878304192388087836) (lf 113261375897743) (lf 113261375897743)) (node (lf 1107989974287310998) (lf 8043618184630142189620) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 134704470204565) (lf 7305649320498383061004) (lf 134704470204565) (lf 134704470204565)) (lf 1117028513516011702)) (node (node (lf 118209782161559) (lf 8043699229632225706000) (lf 118209782161559) (lf 118209782161559)) (node (lf 17114325179) (lf 1157554855733985288) (lf 17114325179) (lf 17114325179)) (node (lf 50033349713947) (lf 1107963581577969678) (lf 50033349713947) (lf 50033349713947)) (lf 9445881521099733975230)) (node (node (lf 270367) (lf 6862999529118679597084) (lf 270367) (lf 270367)) (node (lf 12101460473106039095304) (lf 1098966829831716886) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1056857) (lf 1125982378402332694) (lf 1056857) (lf 1056857)) (lf 3162411))) (node (node (node (lf 900803498022609028) (lf 3440993) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 7583703057) (lf 9371927861033094037534) (lf 7583703057) (lf 7583703057)) (node (lf 7583965201) (lf 630578717441228808) (lf 7583965201) (lf 7583965201)) (node (lf 1974449) (lf 1107994367903711274) (lf 1974449) (lf 1974449))) (node (node (lf 7674638256168252850316) (lf 5829855753602429288464) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416524441) (lf 8043681238323460374586) (lf 12416524441) (lf 12416524441)) (node (lf 103367511432038939215151126) (lf 9076707888363561631756) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 13946306041455445753914)) (node (node (lf 84122774184073) (lf 9150296712871999160344) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564857) (lf 882782501436162060) (lf 1564857) (lf 1564857)) (node (lf 1126021967331868874) (lf 945837291111399444) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3514795)) (node (node (lf 98967590600869) (lf 9371783744745506291740) (lf 98967590600869) (lf 98967590600869)) (node (lf 120410416455883) (lf 115459526115354) (lf 120410416455883) (lf 120410416455883)) (node (lf 9445732885817342951584) (lf 1107975676205760538) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3326259))) (node (node (node (lf 24740957921293) (lf 3277173) (lf 24740957921293) (lf 24740957921293)) (node (lf 31339638579221) (lf 7379508371979579588652) (lf 31339638579221) (lf 31339638579221)) (node (lf 185823505596499) (lf 891787497708011528) (lf 185823505596499) (lf 185823505596499)) (node (lf 139104664576213) (lf 1062958370958917682) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 99516071190675) (lf 6862900443329807499280) (lf 99516071190675) (lf 99516071190675)) (node (lf 137451705696443) (lf 9372026965513663807564) (lf 137451705696443) (lf 137451705696443)) (node (lf 8191327264458147414166) (lf 7231799294908138962958) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9372076526007534436538)) (node (node (lf 6107389979) (lf 9371783742546483036184) (lf 6107389979) (lf 6107389979)) (node (lf 1630403) (lf 882794047180668942) (lf 1630403) (lf 1630403)) (node (lf 14832804045) (lf 945837291111596052) (lf 14832804045) (lf 14832804045)) (lf 3162391)) (node (node (lf 1384613) (lf 6862963501421172195358) (lf 1384613) (lf 1384613)) (node (lf 100344827939109294114897932) (lf 17247387690) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726091) (lf 137447141163034) (lf 15906726091) (lf 15906726091)) (lf 3440961)))) (node (node (node (node (lf 9463472261) (lf 3260747) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577741) (lf 9150395795362336374814) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232104534087) (lf 141303082745906) (lf 52232104534087) (lf 52232104534087)) (node (lf 1135039063399416012) (lf 891802890870800420) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 25840603766799) (lf 3506557) (lf 25840603766799) (lf 25840603766799)) (node (lf 9002857885867424645268) (lf 8855419034664868462636) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762089264516544363790356) (lf 9002650696090946486284) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 140204444672243)) (node (node (lf 30238650343447) (lf 7896026197850478526480) (lf 30238650343447) (lf 30238650343447)) (node (lf 16980091037) (lf 630578723279699976) (lf 16980091037) (lf 16980091037)) (node (lf 14564368537) (lf 882783596853936142) (lf 14564368537) (lf 14564368537)) (lf 9445872513900345131228)) (node (node (lf 52228882915351) (lf 8855148809891132719132) (lf 52228882915351) (lf 52228882915351)) (node (lf 1468220762757857351) (lf 141297310711830) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14967038111) (lf 1107967979624284182) (lf 14967038111) (lf 14967038111)) (lf 3490079))) (node (node (node (lf 1188972293469110281) (lf 3473749) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 1450159) (lf 9371783745845017919518) (lf 1450159) (lf 1450159)) (node (lf 14966972559) (lf 1157559258209747018) (lf 14966972559) (lf 14966972559)) (node (lf 139654084772014) (lf 134148203626538) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 44531361898509) (lf 927848736225869854) (lf 44531361898509) (lf 44531361898509)) (node (lf 3825639449) (lf 9372026952319524274228) (lf 3825639449) (lf 3825639449)) (node (lf 9002984002601856041108) (lf 909804095509184524) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 113643749955258445950812216)) (node (node (lf 118209782210711) (lf 9372080975723843518480) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819226783) (lf 1157503178955145228) (lf 12819226783) (lf 12819226783)) (node (lf 104576584825608357357961242) (lf 7748542316153569624078) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1056889)) (node (node (lf 1319071) (lf 9371756723147742019612) (lf 1319071) (lf 1319071)) (node (lf 110514274869385) (lf 90170758299674) (lf 110514274869385) (lf 110514274869385)) (node (lf 1827025) (lf 1107967979624480790) (lf 1827025) (lf 1827025)) (lf 3457325))) (node (node (node (lf 122893) (lf 3539297) (lf 122893) (lf 122893)) (node (lf 11879702673) (lf 9298275992726942973982) (lf 11879702673) (lf 11879702673)) (node (lf 14027448465) (lf 7231763262812585050120) (lf 14027448465) (lf 14027448465)) (node (lf 16846348531) (lf 1098989367538040874) (lf 16846348531) (lf 16846348531))) (node (node (lf 14161191059) (lf 5829873768000938803216) (lf 14161191059) (lf 14161191059)) (node (lf 67624059232283) (lf 8043735281518988918842) (lf 67624059232283) (lf 67624059232283)) (node (lf 119311441748119) (lf 9224479999337111142412) (lf 119311441748119) (lf 119311441748119)) (lf 140204713140459)) (node (node (lf 7969822190145161576596) (lf 7379472332187444281368) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1548473) (lf 1157540562351046668) (lf 1548473) (lf 1548473)) (node (lf 8389369947) (lf 1125981278890573844) (lf 8389369947) (lf 8389369947)) (lf 3211529)) (node (node (lf 12282355881) (lf 8043744272225569259548) (lf 12282355881) (lf 12282355881)) (node (lf 981897982156300482) (lf 141303619682330) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 974919) (lf 108856349114394) (lf 974919) (lf 974919)) (lf 3506485))) (node (node (node (lf 112709673787525) (lf 3375481) (lf 112709673787525) (lf 112709673787525)) (node (lf 29140480991253) (lf 7896017206044386557996) (lf 29140480991253) (lf 29140480991253)) (node (lf 120410819158163) (lf 1098953083654062088) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104933028021) (lf 1098989367538040882) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 117110136283283) (lf 8855148803294062952464) (lf 117110136283283) (lf 117110136283283)) (node (lf 1548349) (lf 9372081009808703979598) (lf 1548349) (lf 1548349)) (node (lf 5973401685) (lf 738668406630465550) (lf 5973401685) (lf 5973401685)) (lf 68727732019293)) (node (node (lf 51129237069845) (lf 8043681219631762702360) (lf 51129237069845) (lf 51129237069845)) (node (lf 46734412161093) (lf 1157554856136638478) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087639) (lf 9002902902068126203924) (lf 6376087639) (lf 6376087639)) (lf 3408153)) (node (node (lf 11879653541) (lf 6641611579735509680158) (lf 11879653541) (lf 11879653541)) (node (lf 130305886871749) (lf 141300532297770) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 1098987168514752538) (lf 1941613) (lf 1941613)) (lf 3547567)))) (node (node (node (node (lf 10000375941) (lf 3490125) (lf 10000375941) (lf 10000375941)) (node (lf 130304812884109) (lf 8043600158137004769310) (lf 130304812884109) (lf 130304812884109)) (node (lf 12322848423588720590862) (lf 141304022384690) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1135039063399170220) (lf 1107975676205809700) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 96217938927759) (lf 3408255) (lf 96217938927759) (lf 96217938927759)) (node (lf 65424633258007) (lf 9372080991117006307372) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704738771155) (lf 7231790286609372577804) (lf 134704738771155) (lf 134704738771155)) (lf 140204444672183)) (node (node (lf 1252047977422454807) (lf 8043618164838932889616) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4228341791) (lf 1157506477221642248) (lf 4228341791) (lf 4228341791)) (node (lf 9150562459341049888920) (lf 1062927584633110542) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 9445872510601273245884)) (node (node (lf 86441664369572614550798358) (lf 7379454319987958022172) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 117661167575234) (lf 141297310842902) (lf 117661167575234) (lf 117661167575234)) (node (lf 778333) (lf 82466727870486) (lf 778333) (lf 778333)) (lf 3227941))) (node (node (node (lf 110510650499205) (lf 3490135) (lf 110510650499205) (lf 110510650499205)) (node (lf 3288719401) (lf 8855364983772758523934) (lf 3288719401) (lf 3288719401)) (node (lf 5436465225) (lf 1157560358258262098) (lf 5436465225) (lf 5436465225)) (node (lf 1974385) (lf 909834881834975274) (lf 1974385) (lf 1974385))) (node (node (lf 44531361882121) (lf 878300894926897196) (lf 44531361882121) (lf 44531361882121)) (node (lf 8120639513) (lf 9371846809433940754486) (lf 8120639513) (lf 8120639513)) (node (lf 65426781003847) (lf 891789696731332620) (lf 65426781003847) (lf 65426781003847)) (lf 16712130777)) (node (node (lf 963870386419859607) (lf 8043483061248158040088) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 516153) (lf 1157507577001721868) (lf 516153) (lf 516153)) (node (lf 122610245066955) (lf 675621311321653268) (lf 122610245066955) (lf 122610245066955)) (lf 2105593)) (node (node (lf 1351717) (lf 9371765730346996776988) (lf 1351717) (lf 1351717)) (node (lf 14027399365) (lf 10804936730) (lf 14027399365) (lf 14027399365)) (node (lf 1810641) (lf 9002920917566147346454) (lf 1810641) (lf 1810641)) (lf 3457327))) (node (node (node (lf 221199) (lf 3375473) (lf 221199) (lf 221199)) (node (lf 11879653521) (lf 9371765736944066543656) (lf 11879653521) (lf 11879653521)) (node (lf 16174948553) (lf 9076437670186895654920) (lf 16174948553) (lf 16174948553)) (node (lf 68727597867093) (lf 1126015363751493674) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 29139004497941) (lf 7379400270195359711248) (lf 29139004497941) (lf 29139004497941)) (node (lf 32439015923739) (lf 9150566947541339553850) (lf 32439015923739) (lf 32439015923739)) (node (lf 135804653068499) (lf 7231790287708884205582) (lf 135804653068499) (lf 135804653068499)) (lf 140204578791643)) (node (node (lf 32437673631771) (lf 7600869289869380583448) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515697) (lf 1157506477624295438) (lf 1515697) (lf 1515697)) (node (lf 6241820701) (lf 882786895388819476) (lf 6241820701) (lf 6241820701)) (lf 3440913)) (node (node (lf 1491118) (lf 9371927859933582409756) (lf 1491118) (lf 1491118)) (node (lf 1679437) (lf 141304022384666) (lf 1679437) (lf 1679437)) (node (lf 16711753897) (lf 134148203560986) (lf 16711753897) (lf 16711753897)) (lf 3506487))) (node (node (node (lf 112711552835717) (lf 3473785) (lf 112711552835717) (lf 112711552835717)) (node (lf 93091568025198314593337364) (lf 9371756731943835041836) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8929206034056162730178) (lf 9002902895471056437256) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1135043461982863540) (lf 9224281871739832057924) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 117108257235077) (lf 6862963493724590800912) (lf 117108257235077) (lf 117108257235077)) (node (lf 8389107771) (lf 9372081014206750490710) (lf 8389107771) (lf 8389107771)) (node (lf 5973385289) (lf 891790796242763790) (lf 5973385289) (lf 5973385289)) (lf 114852675792889672658419772)) (node (node (lf 85837127663781805736280084) (lf 9372080980121890029592) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 117111747322053) (lf 88520618360852) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376054863) (lf 9002920916466635718676) (lf 6376054863) (lf 6376054863)) (lf 3522841)) (node (node (lf 1417261) (lf 8043564129339985739806) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 141301337702442) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792233005) (lf 1062960569982205978) (lf 68726792233005) (lf 68726792233005)) (lf 3260741)))) (node (node (node (node (lf 13221666949) (lf 3162451) (lf 13221666949) (lf 13221666949)) (node (lf 1062952877965025420) (lf 7527109338470707314718) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14027448519) (lf 1157540566243360838) (lf 14027448519) (lf 14027448519)) (node (lf 17114734799) (lf 9076689887159191650340) (lf 17114734799) (lf 17114734799))) (node (node (lf 95668115996815) (lf 3539327) (lf 95668115996815) (lf 95668115996815)) (node (lf 16577405111) (lf 9371783754641110941742) (lf 16577405111) (lf 16577405111)) (node (lf 117112149942421) (lf 891789696731136012) (lf 117112149942421) (lf 117112149942421)) (lf 135805995245751)) (node (node (lf 100615582834835) (lf 7896107262643771342864) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228243487) (lf 738678858701897736) (lf 4228243487) (lf 4228243487)) (node (lf 52232909905947) (lf 882783596854001678) (lf 52232909905947) (lf 52232909905947)) (lf 14093889002893577273406)) (node (node (lf 999903581619609750) (lf 9371720694350722990108) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 48933166964805) (lf 1157532866440626198) (lf 48933166964805) (lf 48933166964805)) (node (lf 778273) (lf 945838390623158294) (lf 778273) (lf 778273)) (lf 3424553))) (node (node (node (lf 110511187435657) (lf 3539291) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288702993) (lf 8043744273325080887326) (lf 3288702993) (lf 3288702993)) (node (lf 7583965261) (lf 1126029660020228204) (lf 7583965261) (lf 7583965261)) (node (lf 1657395039200477232) (lf 909835981346619434) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 82209907429036952849072140) (lf 1144026468625399884) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622839) (lf 9371927874227233570870) (lf 16711622839) (lf 16711622839)) (node (lf 65427317907479) (lf 8707754992490189996044) (lf 65427317907479) (lf 65427317907479)) (lf 69827377979483)) (node (node (lf 48932092846101) (lf 7379409281792660979736) (lf 48932092846101) (lf 48932092846101)) (node (lf 1056825) (lf 1157515273583230988) (lf 1056825) (lf 1056825)) (node (lf 999920078253867210) (lf 81367216111636) (lf 999920078253867210) (lf 999920078253867210)) (lf 3350935)) (node (node (lf 160532187676709) (lf 8043618171436002656284) (lf 160532187676709) (lf 160532187676709)) (node (lf 7969930299079227113608) (lf 108862456250394) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2105561) (lf 9076897045045469675542) (lf 2105561) (lf 2105561)) (lf 3195187))) (node (node (node (lf 614427) (lf 3482023) (lf 614427) (lf 614427)) (node (lf 168228903354419) (lf 6641611587432091074604) (lf 168228903354419) (lf 168228903354419)) (node (lf 50033618231379) (lf 74769609474056) (lf 50033618231379) (lf 50033618231379)) (node (lf 1675405039931916340) (lf 1126035154961088554) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1243022086335823893) (lf 9297861653864642740240) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 94905178124558541550665754) (lf 9372080998813587701818) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 135804116164759) (lf 9002677718788222386190) (lf 135804116164759) (lf 135804116164759)) (lf 9372081034555501134010)) (node (node (lf 50031738724379) (lf 7379517368183718068248) (lf 50031738724379) (lf 50031738724379)) (node (lf 2105521) (lf 1157515273717448718) (lf 2105521) (lf 2105521)) (node (lf 14832853205) (lf 1098959680723828756) (lf 14832853205) (lf 14832853205)) (lf 3178773)) (node (node (lf 10920724719606218129416) (lf 7379454321087469649950) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 44535388872717) (lf 1157540563961659428) (lf 44535388872717) (lf 44535388872717)) (node (lf 16644636840) (lf 111055640870938) (lf 16644636840) (lf 16644636840)) (lf 3522875))) (node (node (node (lf 918828891648401540) (lf 3219847) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915996881045) (lf 8855274919476792344620) (lf 103915996881045) (lf 103915996881045)) (node (lf 8929206034056095482002) (lf 639588114645499916) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023543) (lf 9003074066341757288518) (lf 2023543) (lf 2023543))) (node (node (lf 117110136283269) (lf 7895981161854204739600) (lf 117110136283269) (lf 117110136283269)) (node (lf 8389107741) (lf 9372081028500401651824) (lf 8389107741) (lf 8389107741)) (node (lf 5973286937) (lf 1098956382188814350) (lf 5973286937) (lf 5973286937)) (lf 139105067245805)) (node (node (lf 121506572181645) (lf 6641539521041959993372) (lf 121506572181645) (lf 121506572181645)) (node (lf 7822338331541218279556) (lf 88520618557460) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6375989279) (lf 738672804676976662) (lf 6375989279) (lf 6375989279)) (lf 3440925)) (node (node (lf 59926672416805) (lf 6862999530218191224862) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306960629901) (lf 141303753916458) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104396091627) (lf 1062964968028782618) (lf 139104396091627) (lf 139104396091627)) (lf 3211591))))) (node (node (node (node (node (lf 1597573) (lf 3490121) (lf 1597573) (lf 1597573)) (node (lf 90673421238059478307602444) (lf 7896017198347805163550) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707854107422429315212) (lf 107762944606258) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091565) (lf 1126035154961088538) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 2080514063) (lf 3416479) (lf 2080514063) (lf 2080514063)) (node (lf 1098981675520925844) (lf 9150485875051465343020) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 64327135158293) (lf 7305550241306580729868) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528440148023) (lf 9224317903835385970762) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 7822230220957683957892) (lf 9371720687753653223440) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12685058205) (lf 141303619682337) (lf 12685058205) (lf 12685058205)) (node (lf 14564384921) (lf 7453223274187839537166) (lf 14564384921) (lf 14564384921)) (lf 139104664527037)) (node (node (lf 1302559) (lf 7822131141761518780444) (lf 1302559) (lf 1302559)) (node (lf 47834058006599) (lf 1157559254585868308) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967070879) (lf 945838390623027222) (lf 14967070879) (lf 14967070879)) (lf 3408159))) (node (node (node (lf 40133852274697) (lf 3342675) (lf 40133852274697) (lf 40133852274697)) (node (lf 1360121175547961358) (lf 8855274911780210950174) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 14966972615) (lf 1157554860163170378) (lf 14966972615) (lf 14966972615)) (node (lf 15772278959) (lf 111055640870954) (lf 15772278959) (lf 15772278959))) (node (node (lf 1187857) (lf 981891931620196380) (lf 1187857) (lf 1187857)) (node (lf 3825655849) (lf 9297996781644673400884) (lf 3825655849) (lf 3825655849)) (node (lf 9003002018649834406084) (lf 7453223273088327909388) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1144050661371592886)) (node (node (lf 100615985488019) (lf 9298077826646756917264) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819292335) (lf 1157559253780561928) (lf 12819292335) (lf 12819292335)) (node (lf 67626072694811) (lf 7748515294555805351950) (lf 67626072694811) (lf 67626072694811)) (lf 2105473)) (node (node (lf 270365) (lf 7379508363183486566428) (lf 270365) (lf 270365)) (node (lf 12101460473106039078920) (lf 1157559254720086038) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 106390194915959185433296928) (lf 891795194289471510) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3244331))) (node (node (node (lf 900812294115631236) (lf 3473761) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 91882494582086001678942224) (lf 9150666011339979096094) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14027448525) (lf 5460875831733246869512) (lf 14027448525) (lf 14027448525)) (node (lf 16577896691) (lf 1126008766681628714) (lf 16577896691) (lf 16577896691))) (node (node (lf 7674638256168252850312) (lf 6346364587667236257808) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16711622809) (lf 8043699252721969889338) (lf 16711622809) (lf 16711622809)) (node (lf 103367511432038939215052822) (lf 9224281840953506480140) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1702428837122097210)) (node (node (lf 101715094446217) (lf 9297870665461944008728) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564849) (lf 891801246301208588) (lf 1564849) (lf 1564849)) (node (lf 1810525) (lf 1062930883167862804) (lf 1810525) (lf 1810525)) (lf 3547567)) (node (node (lf 94569275629700) (lf 8043681221830785957916) (lf 94569275629700) (lf 94569275629700)) (node (lf 129206509478091) (lf 141301337702426) (lf 129206509478091) (lf 129206509478091)) (node (lf 1990891) (lf 1125990074983677978) (lf 1990891) (lf 1990891)) (lf 3375413))) (node (node (node (lf 42333143965709) (lf 3309941) (lf 42333143965709) (lf 42333143965709)) (node (lf 64325255864371) (lf 7527082324569524437036) (lf 64325255864371) (lf 64325255864371)) (node (lf 120410953392339) (lf 909801896485928968) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664576181) (lf 1098987168514752562) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117108257235091) (lf 7379409277394614468624) (lf 117108257235091) (lf 117108257235091)) (node (lf 137451705696443) (lf 9372062994310682837068) (lf 137451705696443) (lf 137451705696443)) (node (lf 9076798002144061571222) (lf 7305586271203111387150) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2072701)) (node (node (lf 10404369013426501156891) (lf 7527172385566955733016) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1663171) (lf 1157532865903755278) (lf 1663171) (lf 1663171)) (node (lf 16980353237) (lf 1107966880112853012) (lf 16980353237) (lf 16980353237)) (lf 3211543)) (node (node (lf 1450153) (lf 7600833264370896437278) (lf 1450153) (lf 1450153)) (node (lf 130306155323595) (lf 107762944606250) (lf 130306155323595) (lf 130306155323595)) (node (lf 2056427) (lf 909834881834975258) (lf 2056427) (lf 2056427)) (lf 3473729)))) (node (node (node (node (lf 10000343173) (lf 3375437) (lf 10000343173) (lf 10000343173)) (node (lf 103915460010125) (lf 9297969747952281223198) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232104534031) (lf 141303619682354) (lf 52232104534031) (lf 52232104534031)) (node (lf 1135039063399415980) (lf 909817289648717860) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 43432789811215) (lf 3539325) (lf 43432789811215) (lf 43432789811215)) (node (lf 1499191) (lf 9371927868729675431980) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 9076437672385918910476) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 136905775538391)) (node (node (lf 47830836387863) (lf 9371765723749927010320) (lf 47830836387863) (lf 47830836387863)) (node (lf 9298010295745849426076) (lf 1157502079175065608) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16711885001) (lf 891790796242894862) (lf 16711885001) (lf 16711885001)) (lf 9445872513900345131196)) (node (node (lf 34636696870927) (lf 9150296715071022415900) (lf 34636696870927) (lf 34636696870927)) (node (lf 118211393167559) (lf 738678859641421846) (lf 118211393167559) (lf 118211393167559)) (node (lf 17114587343) (lf 1125982378402201622) (lf 17114587343) (lf 17114587343)) (lf 3522847))) (node (node (node (lf 1188989886728896521) (lf 3539285) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 12819226767) (lf 8043681222930297585694) (lf 12819226767) (lf 12819226767)) (node (lf 8191291231262545068174) (lf 1157560357721391178) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 131957100495022) (lf 135247849472042) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 26939175854089) (lf 981891931754414110) (lf 26939175854089) (lf 26939175854089)) (node (lf 8120639541) (lf 9372080995515052818484) (lf 8120639541) (lf 8120639541)) (node (lf 9003002018649834291348) (lf 945832893065019404) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 13872528070710259286072)) (node (node (lf 819742003801809042) (lf 5829873772398985314328) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 17114325167) (lf 725160913262510092) (lf 17114325167) (lf 17114325167)) (node (lf 104576584825608357357895706) (lf 9002956941965119864846) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1056881)) (node (node (lf 1319069) (lf 6863008536317934354460) (lf 1319069) (lf 1319069)) (node (lf 14027399367) (lf 141298250317850) (lf 14027399367) (lf 14027399367)) (node (lf 2105567) (lf 7453376400973216923670) (lf 2105567) (lf 2105567)) (lf 3506477))) (node (node (node (lf 221197) (lf 3244397) (lf 221197) (lf 221197)) (node (lf 16174686383) (lf 9372080983420424912926) (lf 16174686383) (lf 16174686383)) (node (lf 14027432137) (lf 7453124191697502322696) (lf 14027432137) (lf 14027432137)) (node (lf 16577880275) (lf 1107996566926999594) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161207443) (lf 6346382602065745772560) (lf 14161207443) (lf 14161207443)) (node (lf 34638576050203) (lf 8043744288718243676218) (lf 34638576050203) (lf 34638576050203)) (node (lf 135804250415303) (lf 666610811921399822) (lf 135804250415303) (lf 135804250415303)) (lf 140204713140443)) (node (node (lf 7969822190145161576584) (lf 7822194189957278826520) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1548465) (lf 1157554856002420748) (lf 1548465) (lf 1548465)) (node (lf 6241869853) (lf 738671705568083988) (lf 6241869853) (lf 6241869853)) (lf 3326217)) (node (node (lf 12215238824) (lf 8855419025868775440412) (lf 12215238824) (lf 12215238824)) (node (lf 1053955576194228418) (lf 135250735710234) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 16712081609) (lf 111055640805402) (lf 16712081609) (lf 16712081609)) (lf 3359031))) (node (node (node (lf 95118293082253) (lf 3408249) (lf 95118293082253) (lf 95118293082253)) (node (lf 64324987412517) (lf 8043591158634331406380) (lf 64324987412517) (lf 64324987412517)) (node (lf 133604958691475) (lf 1107960283043020808) (lf 133604958691475) (lf 133604958691475)) (node (lf 136905641074869) (lf 1107996566926999602) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 99516339658901) (lf 9150296708473952649232) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094124085) (lf 9372026969911710318676) (lf 4094124085) (lf 4094124085)) (node (lf 5973401673) (lf 78068144357390) (lf 5973401673) (lf 5973401673)) (lf 68727732019261)) (node (node (lf 33537051025421) (lf 9298077831044803428376) (lf 33537051025421) (lf 33537051025421)) (node (lf 178125984563269) (lf 1157559254183215118) (lf 178125984563269) (lf 178125984563269)) (node (lf 6376087631) (lf 9224263830953043476500) (lf 6376087631) (lf 6376087631)) (lf 3424537)) (node (node (lf 11342749833) (lf 6862972508620426952734) (lf 11342749833) (lf 11342749833)) (node (lf 112713566560397) (lf 111061479538730) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930637) (lf 1107994367903711258) (lf 68727060930637) (lf 68727060930637)) (lf 3178821)))) (node (node (node (node (lf 11074117765) (lf 3539277) (lf 11074117765) (lf 11074117765)) (node (lf 846773498580074636) (lf 9297978755151535980574) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912858300615) (lf 1157536168062566468) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114734827) (lf 1125990074983727140) (lf 17114734827) (lf 17114734827))) (node (node (lf 113810124972175) (lf 3441023) (lf 113810124972175) (lf 113810124972175)) (node (lf 93696104730989123407855638) (lf 7379508373079091216430) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330785989) (lf 9076464693983683182604) (lf 121510330785989) (lf 121510330785989)) (lf 136905775308983)) (node (node (lf 1252047979033067543) (lf 9297996761853464100880) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8523341883) (lf 1157507576733286408) (lf 8523341883) (lf 8523341883)) (node (lf 1794139) (lf 1098956382188945422) (lf 1794139) (lf 1794139)) (lf 2089087)) (node (node (lf 86441664369572614550798350) (lf 8043537106642709839900) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 117661570228418) (lf 88520752775190) (lf 117661570228418) (lf 117661570228418)) (node (lf 778329) (lf 882787994900447254) (lf 778329) (lf 778329)) (lf 3260709))) (node (node (node (lf 92919001325701) (lf 3539287) (lf 92919001325701) (lf 92919001325701)) (node (lf 3288719377) (lf 9150512888952648220702) (lf 3288719377) (lf 3288719377)) (node (lf 7583965263) (lf 1157562557281550418) (lf 7583965263) (lf 7583965263)) (node (lf 1657395039200706640) (lf 1098986069003108394) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 44533509398537) (lf 1144021519950659638) (lf 44533509398537) (lf 44533509398537)) (node (lf 12416639157) (lf 9371864823832450269238) (lf 12416639157) (lf 12416639157)) (node (lf 47834326425623) (lf 909804095509250060) (lf 47834326425623) (lf 47834326425623)) (lf 16712114393)) (node (node (lf 963870386419851410) (lf 6420178589958019465240) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 516145) (lf 88520081489932) (lf 516145) (lf 516145)) (node (lf 138003676356819) (lf 7453160227091591118868) (lf 138003676356819) (lf 138003676356819)) (lf 2105585)) (node (node (lf 29140078370853) (lf 7600896313666168111132) (lf 29140078370853) (lf 29140078370853)) (node (lf 14564270277) (lf 17247387674) (lf 14564270277) (lf 14564270277)) (node (lf 2105565) (lf 9076707893861119770646) (lf 2105565) (lf 2105565)) (lf 3211569))) (node (node (node (lf 352271) (lf 3408241) (lf 352271) (lf 352271)) (node (lf 16174686377) (lf 8043618178033072422952) (lf 16174686377) (lf 16174686377)) (node (lf 14027399313) (lf 9224011622776840503304) (lf 14027399313) (lf 14027399313)) (node (lf 68727597867061) (lf 1108015258624950314) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 46731190542357) (lf 7526974222785304559632) (lf 46731190542357) (lf 46731190542357)) (node (lf 67623924949035) (lf 9298140900131284402234) (lf 67623924949035) (lf 67623924949035)) (node (lf 122609976631447) (lf 7305577264003856629774) (lf 122609976631447) (lf 122609976631447)) (lf 138005018534075)) (node (node (lf 50029859676187) (lf 7822230218754297856024) (lf 50029859676187) (lf 50029859676187)) (node (lf 1515681) (lf 88520215707662) (lf 1515681) (lf 1515681)) (node (lf 8389369933) (lf 891794094777778196) (lf 8389369933) (lf 8389369933)) (lf 3457297)) (node (node (lf 1384489) (lf 9372026939125384740892) (lf 1384489) (lf 1384489)) (node (lf 59928551710789) (lf 141298250367012) (lf 59928551710789) (lf 59928551710789)) (node (lf 16644964552) (lf 135247849406490) (lf 16644964552) (lf 16644964552)) (lf 3522871))) (node (node (node (lf 112711552966797) (lf 3506553) (lf 112711552966797) (lf 112711552966797)) (node (lf 93091568025198314593222676) (lf 9371765739143089799212) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8043744303020015894674) (lf 9224263824355973709832) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1117027414004367540) (lf 7748542346939895201862) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 117110136316053) (lf 7379472327789397770256) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094074909) (lf 9372026973210245202010) (lf 4094074909) (lf 4094074909)) (node (lf 8120901717) (lf 909805195020681230) (lf 8120901717) (lf 8120901717)) (lf 114852675792889672658288700)) (node (node (lf 85837127663781805736280076) (lf 6198817663272125448220) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 117111478853765) (lf 81372517711892) (lf 117111478853765) (lf 117111478853765)) (node (lf 8523604055) (lf 9076707892761608142868) (lf 8523604055) (lf 8523604055)) (lf 3244315)) (node (node (lf 24741897609229) (lf 8855220868584682405918) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306960629957) (lf 129753177489450) (lf 130306960629957) (lf 130306960629957)) (node (lf 1639378441600868428) (lf 1098989367538040858) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3293509)))) (node (node (node (node (lf 13221798021) (lf 3195219) (lf 13221798021) (lf 13221798021)) (node (lf 1062952877763625100) (lf 7600896314765679738910) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 122609439695047) (lf 1157554859894734918) (lf 122609439695047) (lf 122609439695047)) (node (lf 17114734767) (lf 9002920925262728740900) (lf 17114734767) (lf 17114734767))) (node (node (lf 113260302041231) (lf 878288798419763216) (lf 113260302041231) (lf 113260302041231)) (node (lf 12819292311) (lf 9372080992216517935150) (lf 12819292311) (lf 12819292311)) (node (lf 134704470319253) (lf 909804095509053452) (lf 134704470319253) (lf 134704470319253)) (lf 140204310192311)) (node (node (lf 118207768879251) (lf 8043681215233716191248) (lf 118207768879251) (lf 118207768879251)) (node (lf 8523341871) (lf 88519813185544) (lf 8523341871) (lf 8523341871)) (node (lf 52232909840411) (lf 891790796242960398) (lf 52232909840411) (lf 52232909840411)) (lf 14093889002893308837950)) (node (node (lf 999903581619609742) (lf 6715398554930970476572) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 40136939708425) (lf 1157536164975558678) (lf 40136939708425) (lf 40136939708425)) (node (lf 761945) (lf 1062931982679621654) (lf 761945) (lf 761945)) (lf 3457321))) (node (node (node (lf 110512261177481) (lf 3318163) (lf 110512261177481) (lf 110512261177481)) (node (lf 7583703085) (lf 8855419026968287068190) (lf 7583703085) (lf 7583703085)) (node (lf 5436448785) (lf 1157562559026380908) (lf 5436448785) (lf 5436448785)) (node (lf 13577380161132188794928) (lf 945864778902454314) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 82209907429036952849072136) (lf 1144046259834699888) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416622761) (lf 9372026953419035902006) (lf 12416622761) (lf 12416622761)) (node (lf 65426780905495) (lf 9002902897670079692812) (lf 65426780905495) (lf 65426780905495)) (lf 69827377979451)) (node (node (lf 84628054252200188107210772) (lf 7600770210677578252312) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1056817) (lf 88520081621004) (lf 1056817) (lf 1056817)) (node (lf 1126021967399051474) (lf 882786895388688404) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3416479)) (node (node (lf 99517413531813) (lf 8855274910680699322396) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663051) (lf 108860308766746) (lf 1663051) (lf 1663051)) (node (lf 1777825) (lf 90162772344858) (lf 1777825) (lf 1777825)) (lf 3227955))) (node (node (node (lf 614443) (lf 3506545) (lf 614443) (lf 614443)) (node (lf 168229171789875) (lf 7600842279266732589100) (lf 168229171789875) (lf 168229171789875)) (node (lf 1522266157846528083) (lf 909801896485797896) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1675407238955171892) (lf 891820483057057842) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1243039680132481045) (lf 9371648630159615164432) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 94905178124558541550600218) (lf 9372026963314640552008) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 135804653068487) (lf 675618011176157198) (lf 135804653068487) (lf 135804653068487)) (lf 9372081034555501002938)) (node (node (lf 3959676955) (lf 7896026202248525037592) (lf 3959676955) (lf 3959676955)) (node (lf 2105505) (lf 88520215838734) (lf 2105505) (lf 2105505)) (node (lf 14832853197) (lf 1107966880112787476) (lf 14832853197) (lf 14832853197)) (lf 3277077)) (node (node (lf 11879653541) (lf 8043537107742221467678) (lf 11879653541) (lf 11879653541)) (node (lf 59928551661581) (lf 1157554857613033508) (lf 59928551661581) (lf 59928551661581)) (node (lf 136355549610152) (lf 115454224252954) (lf 136355549610152) (lf 136355549610152)) (lf 3350935))) (node (node (node (lf 918828892453732493) (lf 3244411) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 134702859460773) (lf 9371783753541599313964) (lf 134702859460773) (lf 134702859460773)) (node (lf 1744981) (lf 6051171644292049518604) (lf 1744981) (lf 1744981)) (node (lf 8523817079) (lf 9224434995226674561094) (lf 8523817079) (lf 8523817079))) (node (node (lf 6641530511650192507012) (lf 8043555114444149587984) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12685107381) (lf 9372081032898448162936) (lf 12685107381) (lf 12685107381)) (node (lf 8120901657) (lf 1107963581577773070) (lf 8120901657) (lf 8120901657)) (lf 139105067245789)) (node (node (lf 990879889489035404) (lf 6862900449926877265948) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 918844288368394372) (lf 909815645347594260) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8523603999) (lf 82466190868502) (lf 8523603999) (lf 8523603999)) (lf 3473693)) (node (node (lf 59927477723173) (lf 7379508364282998194206) (lf 59927477723173) (lf 59927477723173)) (node (lf 8707854109071898132676) (lf 137447141097505) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057873101) (lf 1108015258624950298) (lf 132507057873101) (lf 132507057873101)) (lf 3260743))))) (node (node (node (node (node (lf 1597587) (lf 3539273) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 8043591150937750011934) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898083468) (lf 141300398063666) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057627309) (lf 90163309264932) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3154255887) (lf 3441021) (lf 3154255887) (lf 3154255887)) (node (lf 1098979476296204436) (lf 9371864818334892130348) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 64327403610181) (lf 7453124193896525578252) (lf 64327403610181) (lf 64327403610181)) (lf 69826975031351)) (node (node (lf 7822230220957885309060) (lf 7379508356586416799760) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16980091061) (lf 137449759055994) (lf 16980091061) (lf 16980091061)) (node (lf 14564368585) (lf 8707601871202370748430) (lf 14564368585) (lf 14564368585)) (lf 139104664395965)) (node (node (lf 17044242358287) (lf 7895918118056491204636) (lf 17044242358287) (lf 17044242358287)) (node (lf 5839069255) (lf 1107974028952256532) (lf 5839069255) (lf 5839069255)) (node (lf 14967038159) (lf 1062931982679490582) (lf 14967038159) (lf 14967038159)) (lf 3440927))) (node (node (node (lf 40134926016521) (lf 3391829) (lf 40134926016521) (lf 40134926016521)) (node (lf 1360121175480811534) (lf 9150422816960100646942) (lf 1360121175480811534) (lf 1360121175480811534)) (node (lf 122609439662223) (lf 1098989370558283850) (lf 122609439662223) (lf 122609439662223)) (node (lf 17114456239) (lf 115454224252970) (lf 17114456239) (lf 17114456239))) (node (node (lf 9346855575561) (lf 878297595452440606) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825655833) (lf 9371864822732938641460) (lf 3825655833) (lf 3825655833)) (node (lf 8117540287063797563540) (lf 882782497342308364) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1144050111280234678)) (node (node (lf 118208171532435) (lf 8043744265628499492880) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819292319) (lf 1125988426656464904) (lf 12819292319) (lf 12819292319)) (node (lf 67626072629275) (lf 7748524301755060109326) (lf 67626072629275) (lf 67626072629275)) (lf 1056895)) (node (node (lf 270361) (lf 8043591149838238384156) (lf 270361) (lf 270361)) (node (lf 119310502125765) (lf 1157560354231730198) (lf 119310502125765) (lf 119310502125765)) (node (lf 1827037) (lf 909809593067388950) (lf 1827037) (lf 1827037)) (lf 3326251))) (node (node (node (lf 900812294652502148) (lf 3490145) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11879702701) (lf 9298239963929923944478) (lf 11879702701) (lf 11879702701)) (node (lf 14027448521) (lf 639585916695986184) (lf 14027448521) (lf 14027448521)) (node (lf 16846332147) (lf 945866977925742634) (lf 16846332147) (lf 16846332147))) (node (node (lf 7674638256168252833928) (lf 7379382255796850196496) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1531963) (lf 8043708259921224646714) (lf 1531963) (lf 1531963)) (node (lf 119311441748167) (lf 9076861010750892507148) (lf 119311441748167) (lf 119311441748167)) (lf 1702429936633724986)) (node (node (lf 6789122479188201341064) (lf 7379454317788934766616) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564833) (lf 909815644810723340) (lf 1564833) (lf 1564833)) (node (lf 6241869909) (lf 1098959680723697684) (lf 6241869909) (lf 6241869909)) (lf 3383707)) (node (node (lf 98967322140804) (lf 8043699236229295472668) (lf 98967322140804) (lf 98967322140804)) (node (lf 129207314784459) (lf 129753177489434) (lf 129207314784459) (lf 129207314784459)) (node (lf 1990851) (lf 3355787290) (lf 1990851) (lf 1990851)) (lf 3391797))) (node (node (node (lf 42334217707533) (lf 3342709) (lf 42334217707533) (lf 42334217707533)) (node (lf 33538661834773) (lf 7600869300864496861228) (lf 33538661834773) (lf 33538661834773)) (node (lf 118211795902611) (lf 945830694041763848) (lf 118211795902611) (lf 118211795902611)) (node (lf 134706483601589) (lf 1126008766681628722) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 99516339626131) (lf 7600770206279531741200) (lf 99516339626131) (lf 99516339626131)) (node (lf 16778756283) (lf 9372081008709192351820) (lf 16778756283) (lf 16778756283)) (node (lf 9076798002144061472918) (lf 7453160223793056235534) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 68727732084845)) (node (node (lf 15944730714125) (lf 7822320290746845429784) (lf 15944730714125) (lf 15944730714125)) (node (lf 1728707) (lf 1157533965415399438) (lf 1728707) (lf 1728707)) (node (lf 16980353229) (lf 9076680871163843870740) (lf 16980353229) (lf 16980353229)) (lf 3277079)) (node (node (lf 1515689) (lf 8043555122140730982430) (lf 1515689) (lf 1515689)) (node (lf 114912724082829) (lf 141300398063658) (lf 114912724082829) (lf 114912724082829)) (node (lf 1925323) (lf 909835981346619418) (lf 1925323) (lf 1925323)) (lf 3506497)))) (node (node (node (node (lf 11074084997) (lf 3391821) (lf 11074084997) (lf 11074084997)) (node (lf 130304812884133) (lf 6863008537417445982238) (lf 130304812884133) (lf 130304812884133)) (node (lf 12322848423588720623686) (lf 141303753916466) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 1080994218401956012) (lf 1062939679261016100) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 43433863553039) (lf 3359103) (lf 43433863553039) (lf 43433863553039)) (node (lf 31339772796951) (lf 9150666019036560490540) (lf 31339772796951) (lf 31339772796951)) (node (lf 102762974726248130400518164) (lf 666609712409772044) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 136905775538359)) (node (node (lf 47832447000599) (lf 7379535378184181071888) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341815) (lf 1157503178686709768) (lf 4228341815) (lf 4228341815)) (node (lf 14564270233) (lf 909805195020812302) (lf 14564270233) (lf 14564270233)) (lf 9445872513900345000124)) (node (node (lf 52228882915343) (lf 9297870667660967264284) (lf 52228882915343) (lf 52228882915343)) (node (lf 963883583378350274) (lf 1157515274254319638) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 14966972575) (lf 738672805079711766) (lf 14966972575) (lf 14966972575)) (lf 3178789))) (node (node (node (lf 1188989886728962057) (lf 3359063) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1564847) (lf 8043699237328807100446) (lf 1564847) (lf 1564847)) (node (lf 1712209) (lf 1157562556744679498) (lf 1712209) (lf 1712209)) (node (lf 139654084542638) (lf 137447141163050) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 44531361898505) (lf 1080971123556745246) (lf 44531361898505) (lf 44531361898505)) (node (lf 3825541145) (lf 8043618185729653817398) (lf 3825541145) (lf 3825541145)) (node (lf 1761367) (lf 1107962482066276364) (lf 1761367) (lf 1761367)) (lf 13872528070710125068344)) (node (node (lf 963857191877664914) (lf 6862891440528599253016) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 17114325151) (lf 1157506477490077708) (lf 17114325151) (lf 17114325151)) (node (lf 121510733439179) (lf 675621309711040532) (lf 121510733439179) (lf 121510733439179)) (lf 2105599)) (node (node (lf 1319065) (lf 7379517370382741323804) (lf 1319065) (lf 1319065)) (node (lf 14564270279) (lf 10804871194) (lf 14564270279) (lf 14564270279)) (node (lf 1826977) (lf 7748542320551616135190) (lf 1826977) (lf 1826977)) (lf 3522861))) (node (node (node (lf 352269) (lf 3342701) (lf 352269) (lf 352269)) (node (lf 11879686313) (lf 6641602578033813061672) (lf 11879686313) (lf 11879686313)) (node (lf 16174948557) (lf 7748272096877392019464) (lf 16174948557) (lf 16174948557)) (node (lf 16846315731) (lf 1126010965704917034) (lf 16846315731) (lf 16846315731))) (node (node (lf 115458788458643) (lf 6715317483540607893520) (lf 115458788458643) (lf 115458788458643)) (node (lf 67624193450027) (lf 9371909862027747311674) (lf 67624193450027) (lf 67624193450027)) (node (lf 119311441649815) (lf 666610812995141646) (lf 119311441649815) (lf 119311441649815)) (lf 139105067229403)) (node (node (lf 7969822190145161560200) (lf 6862999526919656341528) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1548449) (lf 1157559254048997388) (lf 1548449) (lf 1548449)) (node (lf 6241820749) (lf 9076536755975767752724) (lf 6241820749) (lf 6241820749)) (lf 3375377)) (node (node (lf 1425576) (lf 9150566931048665137180) (lf 1425576) (lf 1425576)) (node (lf 1053962173263995074) (lf 141303753916442) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 16712081577) (lf 115454224187418) (lf 16712081577) (lf 16712081577)) (lf 3424567))) (node (node (node (lf 112710479126669) (lf 3424633) (lf 112710479126669) (lf 112710479126669)) (node (lf 64324987412501) (lf 8855247897879028072492) (lf 64324987412501) (lf 64324987412501)) (node (lf 133605361377491) (lf 1125974681820938248) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664330421) (lf 1108019656671526962) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117108525703317) (lf 9297870661063897497616) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094124077) (lf 9372081013107238862932) (lf 4094124077) (lf 4094124077)) (node (lf 8120901719) (lf 78068681228302) (lf 8120901719) (lf 8120901719)) (lf 68727329366109)) (node (node (lf 51129237069837) (lf 9298113859841822457880) (lf 51129237069837) (lf 51129237069837)) (node (lf 178126521434181) (lf 1157560353694859278) (lf 178126521434181) (lf 178126521434181)) (node (lf 8523604059) (lf 7748542319452104507412) (lf 8523604059) (lf 8523604059)) (lf 3473689)) (node (node (lf 3959791659) (lf 7379481342685233922078) (lf 3959791659) (lf 3959791659)) (node (lf 130305886871693) (lf 141300800765994) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727060930605) (lf 1126008766681628698) (lf 68727060930605) (lf 68727060930605)) (lf 3195205)))) (node (node (node (node (lf 13221601413) (lf 3359055) (lf 13221601413) (lf 13221601413)) (node (lf 1062952877965025444) (lf 9371765731446508404766) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14027448523) (lf 1157554859760517188) (lf 14027448523) (lf 14027448523)) (node (lf 16175161551) (lf 7453376408669798318116) (lf 16175161551) (lf 16175161551))) (node (node (lf 113811198713999) (lf 3473791) (lf 113811198713999) (lf 113811198713999)) (node (lf 11437512784544570728470) (lf 8043618181331607306286) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 134705007206611) (lf 76968632729612) (lf 134705007206611) (lf 134705007206611)) (lf 140204310421719)) (node (node (lf 1252047979033116695) (lf 9371783738148436525072) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4228309023) (lf 88519813054472) (lf 4228309023) (lf 4228309023)) (node (lf 67626206978075) (lf 1107963581577904142) (lf 67626206978075) (lf 67626206978075)) (lf 14093889002893577470014)) (node (node (lf 86441664369572614550765582) (lf 6641602571436743295004) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1646665) (lf 141297310908438) (lf 1646665) (lf 1646665)) (node (lf 778321) (lf 891795194289405974) (lf 778321) (lf 778321)) (lf 3309861))) (node (node (node (lf 110511187370117) (lf 3359067) (lf 110511187370117) (lf 110511187370117)) (node (lf 7583703087) (lf 9298086841542593069086) (lf 7583703087) (lf 7583703087)) (node (lf 5436465169) (lf 1157559260491448428) (lf 5436465169) (lf 5436465169)) (node (lf 1657395039200706608) (lf 1107993268392067114) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 82208726765350394861289480) (lf 981891933633462330) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12416639145) (lf 9371900852629469298742) (lf 12416639145) (lf 12416639145)) (node (lf 65426781003799) (lf 1107962482066341900) (lf 65426781003799) (lf 65426781003799)) (lf 9445854497302812229816)) (node (node (lf 1253401) (lf 6641539518842936737816) (lf 1253401) (lf 1253401)) (node (lf 499761) (lf 141296639623180) (lf 499761) (lf 499761)) (node (lf 138003407855819) (lf 738671705165348884) (lf 138003407855819) (lf 138003407855819)) (lf 3187075)) (node (node (lf 160531650773029) (lf 7822257242551085383708) (lf 160531650773029) (lf 160531650773029)) (node (lf 13490495625) (lf 107762944606234) (lf 13490495625) (lf 13490495625)) (node (lf 1810593) (lf 9224281846451064619030) (lf 1810593) (lf 1810593)) (lf 3326257))) (node (node (node (lf 614415) (lf 3441009) (lf 614415) (lf 614415)) (node (lf 16174686353) (lf 9372026945722454507560) (lf 16174686353) (lf 16174686353)) (node (lf 16174948497) (lf 666607514460258312) (lf 16174948497) (lf 16174948497)) (node (lf 66528305913909) (lf 1108019656671526954) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 46732801155093) (lf 7895909104260166680592) (lf 46732801155093) (lf 46732801155093)) (node (lf 67623924949019) (lf 9371927876426256826426) (lf 67623924949019) (lf 67623924949019)) (node (lf 135804116164807) (lf 7453151216593801478158) (lf 135804116164807) (lf 135804116164807)) (lf 138004481663163)) (node (node (lf 3959660571) (lf 7896017195049270280216) (lf 3959660571) (lf 3959660571)) (node (lf 2105529) (lf 141296773840910) (lf 2105529) (lf 2105529)) (node (lf 6241755165) (lf 909808493555695636) (lf 6241755165) (lf 6241755165)) (lf 3490065)) (node (node (lf 1333096278779002888) (lf 9372080982320913285148) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 42336231399437) (lf 141298250432548) (lf 42336231399437) (lf 42336231399437)) (node (lf 16644964520) (lf 137447141097498) (lf 16644964520) (lf 16644964520)) (lf 3359035))) (node (node (node (lf 774704907479523460) (lf 3539321) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 101716973625493) (lf 7379535393577343860780) (lf 101716973625493) (lf 101716973625493)) (node (lf 8929188018558074372242) (lf 9224281838754483224584) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135041812513849524) (lf 9002920943954426413126) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 117108525670533) (lf 7527046280379342618640) (lf 117108525670533) (lf 117108525670533)) (node (lf 8389107765) (lf 9372081016405773746266) (lf 8389107765) (lf 8389107765)) (node (lf 5973385241) (lf 945833992576516110) (lf 5973385241) (lf 5973385241)) (lf 114852675792889672121417788)) (node (node (lf 85837127663781805736230924) (lf 6346391615862070296604) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 117111747289221) (lf 88520618491924) (lf 117111747289221) (lf 117111747289221)) (node (lf 6376054815) (lf 9224281845351552991252) (lf 6376054815) (lf 6376054815)) (lf 3375389)) (node (node (lf 59926403964965) (lf 9150368773764572102686) (lf 59926403964965) (lf 59926403964965)) (node (lf 121509793800333) (lf 141303082745898) (lf 121509793800333) (lf 121509793800333)) (node (lf 1639371844329504812) (lf 1107996566926999578) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3342661)))) (node (node (node (node (lf 7231862348606289805445) (lf 3227987) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8707709976289488437388) (lf 7822257243650597011486) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893198023) (lf 1157559257941311558) (lf 13893198023) (lf 13893198023)) (node (lf 16174932143) (lf 9076707901557701165092) (lf 16174932143) (lf 16174932143))) (node (node (lf 113261375783055) (lf 981891930814890000) (lf 113261375783055) (lf 113261375783055)) (node (lf 16577454263) (lf 9371765743541136310324) (lf 16577454263) (lf 16577454263)) (node (lf 119311307415701) (lf 945832893064888332) (lf 119311307415701) (lf 119311307415701)) (lf 1144050661371822294)) (node (node (lf 100615985504407) (lf 9150485859658302554128) (lf 100615985504407) (lf 100615985504407)) (node (lf 8523341855) (lf 882794046778015752) (lf 8523341855) (lf 8523341855)) (node (lf 67626341195803) (lf 909805195020877838) (lf 67626341195803) (lf 67626341195803)) (lf 17114816759)) (node (node (lf 8191210140627843072142) (lf 7379481341585722294300) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12101460473106039095364) (lf 1062938032812687382) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 761937) (lf 1098960780235456534) (lf 761937) (lf 761937)) (lf 3506473))) (node (node (node (lf 110512261243017) (lf 3375457) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288670225) (lf 9150566932148176764958) (lf 3288670225) (lf 3288670225)) (node (lf 7583965257) (lf 1157562559563251828) (lf 7583965257) (lf 7583965257)) (node (lf 1974509) (lf 1062958370958917674) (lf 1974509) (lf 1974509))) (node (node (lf 82209907429036952849055752) (lf 1144052856904466556) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416622745) (lf 9372062982216054931510) (lf 12416622745) (lf 12416622745)) (node (lf 103367511432038939215151174) (lf 8707773006888699510796) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 68727731871803)) (node (node (lf 84628054252200188107210760) (lf 8043492068447412797464) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 96718788214909369626001440) (lf 88520081686540) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1126021967399051466) (lf 891794094777647124) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3449251)) (node (node (lf 99517145063557) (lf 9150422815860589019164) (lf 99517145063557) (lf 99517145063557)) (node (lf 50033081294923) (lf 111061479538714) (lf 50033081294923) (lf 50033081294923)) (node (lf 2105553) (lf 891802890870751258) (lf 2105553) (lf 2105553)) (lf 3277107))) (node (node (node (lf 1155085) (lf 3539313) (lf 1155085) (lf 1155085)) (node (lf 168229171806259) (lf 6715425585324827770924) (lf 168229171806259) (lf 168229171806259)) (node (lf 185823237144659) (lf 738665108498317320) (lf 185823237144659) (lf 185823237144659)) (node (lf 139104933028083) (lf 909834881834975282) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1243039680132513813) (lf 6420178585559972954128) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12752224443) (lf 9372081006510169096264) (lf 12752224443) (lf 12752224443)) (node (lf 135804116066455) (lf 675618012249899022) (lf 135804116066455) (lf 135804116066455)) (lf 9372081034554964132026)) (node (node (lf 6107160603) (lf 9371765728147973521432) (lf 6107160603) (lf 6107160603)) (node (lf 9445588753034933305504) (lf 88520215904270) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16980353243) (lf 1125981278890704916) (lf 16980353243) (lf 16980353243)) (lf 3293461)) (node (node (lf 12416524453) (lf 6420241643651337650206) (lf 12416524453) (lf 12416524453)) (node (lf 100344237589254090412032012) (lf 1157559255659610148) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941739) (lf 134148203626522) (lf 1941739) (lf 1941739)) (lf 3375425))) (node (node (node (lf 918828892453707908) (lf 3342715) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 134702322458773) (lf 7896107278036934131756) (lf 134702322458773) (lf 134702322458773)) (node (lf 48933972369477) (lf 639588115719241740) (lf 48933972369477) (lf 48933972369477)) (node (lf 69827109511255) (lf 9076897071433748742214) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 7822122132367603810436) (lf 8855211853688846254096) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12685107373) (lf 88520082333708) (lf 12685107373) (lf 12685107373)) (node (lf 14564384981) (lf 1125977980355690510) (lf 14564384981) (lf 14564384981)) (lf 139105067245757)) (node (node (lf 990895282853224596) (lf 7379409283991684235292) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 954873085387358340) (lf 1157540562887917588) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 14967070935) (lf 82466727739414) (lf 14967070935) (lf 14967070935)) (lf 3490077)) (node (node (lf 59926403915789) (lf 7527082316872943042590) (lf 59926403915789) (lf 59926403915789)) (node (lf 8117504253868195217548) (lf 137449758998570) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127639757) (lf 1126029657402867738) (lf 139104127639757) (lf 139104127639757)) (lf 3408201))))) (node (node (node (node (node (lf 13020315780) (lf 3162443) (lf 13020315780) (lf 13020315780)) (node (lf 130304007577765) (lf 8855247890182446678046) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 141300800766002) (lf 1695823) (lf 1695823)) (node (lf 139104127393965) (lf 882795691481841700) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5301739535) (lf 3473789) (lf 5301739535) (lf 5301739535)) (node (lf 1098981675319459988) (lf 8043708252224643252268) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 64327135043605) (lf 8707502790911056789516) (lf 64327135043605) (lf 64327135043605)) (lf 7986667575)) (node (node (lf 1237015) (lf 7379517363785671557136) (lf 1237015) (lf 1237015)) (node (lf 16980091053) (lf 725156514947497992) (lf 16980091053) (lf 16980091053)) (node (lf 16711885013) (lf 78068681359374) (lf 16711885013) (lf 16711885013)) (lf 139104127525053)) (node (node (lf 34636696870935) (lf 8043492070646436053020) (lf 34636696870935) (lf 34636696870935)) (node (lf 5839118407) (lf 1125988427461771284) (lf 5839118407) (lf 5839118407)) (node (lf 17114587351) (lf 1098960780235325462) (lf 17114587351) (lf 17114587351)) (lf 3473695))) (node (node (node (lf 40134926082057) (lf 3424597) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702671) (lf 9297996769550045495326) (lf 11879702671) (lf 11879702671)) (node (lf 13893165199) (lf 1098989368410800202) (lf 13893165199) (lf 13893165199)) (node (lf 139654084772046) (lf 129749620244522) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 26939175854093) (lf 878304192522305566) (lf 26939175854093) (lf 26939175854093)) (node (lf 8120639543) (lf 9298113875234985246772) (lf 8120639543) (lf 8120639543)) (node (lf 9003002018649834406036) (lf 891789696731267084) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2039929)) (node (node (lf 118209782145171) (lf 9372026932528314974224) (lf 118209782145171) (lf 118209782145171)) (node (lf 17114325175) (lf 725157614727577612) (lf 17114325175) (lf 17114325175)) (node (lf 104575551798932480008470554) (lf 9002902898769591320590) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 1056893)) (node (node (lf 270353) (lf 9297969746852769595420) (lf 270353) (lf 270353)) (node (lf 13490512069) (lf 1125988427595989014) (lf 13490512069) (lf 13490512069)) (node (lf 1827033) (lf 945838390623223830) (lf 1827033) (lf 1827033)) (lf 3391789))) (node (node (node (lf 900812294652559497) (lf 3514795) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11879702697) (lf 9372026940224896368670) (lf 11879702697) (lf 11879702697)) (node (lf 16174948559) (lf 639585917232857096) (lf 16174948559) (lf 16174948559)) (node (lf 16443662547) (lf 1062960569982205994) (lf 16443662547) (lf 16443662547))) (node (node (lf 10134659219) (lf 7526956208386795044880) (lf 10134659219) (lf 10134659219)) (node (lf 33539064487963) (lf 9371873833230728282170) (lf 33539064487963) (lf 33539064487963)) (node (lf 135804250415315) (lf 9076897039547911536652) (lf 135804250415315) (lf 135804250415315)) (lf 140204713140467)) (node (node (lf 7969714099905612644488) (lf 6641602569237720039448) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 2105535) (lf 945844441829752844) (lf 2105535) (lf 2105535)) (node (lf 6241869901) (lf 1107966880112656404) (lf 6241869901) (lf 6241869901)) (lf 3178761)) (node (node (lf 98967590576260) (lf 8043708243428550230044) (lf 98967590576260) (lf 98967590576260)) (node (lf 129207314800843) (lf 134151224066074) (lf 129207314800843) (lf 129207314800843)) (node (lf 16242262210) (lf 107756703268890) (lf 16242262210) (lf 16242262210)) (lf 3424565))) (node (node (node (lf 42334217805837) (lf 3252619) (lf 42334217805837) (lf 42334217805837)) (node (lf 64325524299827) (lf 7822230229749414133804) (lf 64325524299827) (lf 64325524299827)) (node (lf 133605361361107) (lf 1062924286098227208) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104933028053) (lf 945866977925742642) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117108525670547) (lf 8043492064049366286352) (lf 117108525670547) (lf 117108525670547)) (node (lf 16778772667) (lf 9372026966613175435342) (lf 16778772667) (lf 16778772667)) (node (lf 1777753) (lf 7748308128972945932302) (lf 1777753) (lf 1777753)) (lf 68727732084829)) (node (node (lf 33537051025429) (lf 7896107267041817853976) (lf 33537051025429) (lf 33537051025429)) (node (lf 1613893) (lf 1157540562485264398) (lf 1613893) (lf 1613893)) (node (lf 1826911) (lf 7453376399873705295892) (lf 1826911) (lf 1826911)) (lf 3326231)) (node (node (lf 1384585) (lf 9371720695450234617886) (lf 1384585) (lf 1384585)) (node (lf 121509793849541) (lf 108862456250410) (lf 121509793849541) (lf 121509793849541)) (node (lf 16846250187) (lf 1062958370958917658) (lf 16846250187) (lf 16846250187)) (lf 3522881)))) (node (node (node (node (lf 13221568645) (lf 3457357) (lf 13221568645) (lf 13221568645)) (node (lf 130303739076749) (lf 7379517371482252951582) (lf 130303739076749) (lf 130303739076749)) (node (lf 100948774286038799349235726) (lf 137449758998578) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135037413930401964) (lf 1098968476816850980) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 5301854223) (lf 3383707) (lf 5301854223) (lf 5301854223)) (node (lf 34638307680279) (lf 9372026947921477763116) (lf 34638307680279) (lf 34638307680279)) (node (lf 119311307530437) (lf 666609713483513868) (lf 119311307530437) (lf 119311307530437)) (lf 140204444672215)) (node (node (lf 47832447049751) (lf 7527109330774125920272) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228341807) (lf 666607520298729480) (lf 4228341807) (lf 4228341807)) (node (lf 16711884953) (lf 945833992576647182) (lf 16711884953) (lf 16711884953)) (lf 9445872513899808129212)) (node (node (lf 52231030431771) (lf 9371657643955939688476) (lf 52231030431771) (lf 52231030431771)) (node (lf 113263121064130) (lf 88520752709654) (lf 113263121064130) (lf 113263121064130)) (node (lf 17114587295) (lf 9076536757075279380502) (lf 17114587295) (lf 17114587295)) (lf 3195173))) (node (node (node (lf 92918464454789) (lf 3424599) (lf 92918464454789) (lf 92918464454789)) (node (lf 1433743) (lf 8043708244528061857822) (lf 1433743) (lf 1433743)) (node (lf 5436465229) (lf 1157554860700041298) (lf 5436465229) (lf 5436465229)) (node (lf 139653681889454) (lf 891820483057057834) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 26939175837705) (lf 1135014319085289502) (lf 26939175837705) (lf 26939175837705)) (node (lf 8120639529) (lf 9371783759039157452854) (lf 8120639529) (lf 8120639529)) (node (lf 65426915254355) (lf 1125976880844193804) (lf 65426915254355) (lf 65426915254355)) (lf 16712130805)) (node (node (lf 963870386017198226) (lf 7379400274593406222360) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 516157) (lf 725162012774154252) (lf 516157) (lf 516157)) (node (lf 138003542139091) (lf 675621310784782356) (lf 138003542139091) (lf 138003542139091)) (lf 2105597)) (node (node (lf 1319057) (lf 8043600157037493141532) (lf 1319057) (lf 1319057)) (node (lf 13490512009) (lf 17247322138) (lf 13490512009) (lf 13490512009)) (node (lf 1810649) (lf 8707773012386257649686) (lf 1810649) (lf 1810649)) (lf 3359023))) (node (node (node (lf 614413) (lf 3285391) (lf 614413) (lf 614413)) (node (lf 11879686289) (lf 7379508369780556333096) (lf 11879686289) (lf 11879686289)) (node (lf 14027432081) (lf 8707502788712033533960) (lf 14027432081) (lf 14027432081)) (node (lf 2007157) (lf 1062964968028782634) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 6862891436130552741904) (lf 1220629) (lf 1220629)) (node (lf 67624193450011) (lf 8855419042361449857082) (lf 67624193450011) (lf 67624193450011)) (node (lf 122609976631495) (lf 666610813532012558) (lf 122609976631495) (lf 122609976631495)) (lf 139105067163867)) (node (node (lf 2080612379) (lf 7379508360984463310872) (lf 2080612379) (lf 2080612379)) (node (lf 2105533) (lf 1107974028415385612) (lf 2105533) (lf 2105533)) (node (lf 8389369941) (lf 81367216242708) (lf 8389369941) (lf 8389369941)) (lf 3408145)) (node (node (lf 1491112) (lf 9298140883638609985564) (lf 1491112) (lf 1491112)) (node (lf 1053962173398212802) (lf 137449758998554) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16174882985) (lf 129749620178970) (lf 16174882985) (lf 16174882985)) (lf 3473719))) (node (node (node (lf 112711552868493) (lf 3449251) (lf 112711552868493) (lf 112711552868493)) (node (lf 64324987297813) (lf 9150395803058917769260) (lf 64324987297813) (lf 64324987297813)) (node (lf 133605092909203) (lf 909801896485994504) (lf 133605092909203) (lf 133605092909203)) (node (lf 1135043461982863572) (lf 9224263857341322543172) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 99516071190661) (lf 6641602564839673528336) (lf 99516071190661) (lf 99516071190661)) (node (lf 4094124061) (lf 9372026971011221946454) (lf 4094124061) (lf 4094124061)) (node (lf 5973401625) (lf 882783596853805070) (lf 5973401625) (lf 5973401625)) (lf 114852675792889672658419804)) (node (node (lf 85835946946058649289785356) (lf 9372026936926361485336) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 178126521466949) (lf 1157562552718147598) (lf 178126521466949) (lf 178126521466949)) (node (lf 6376087583) (lf 8707773011286746021908) (lf 6376087583) (lf 6376087583)) (lf 3490073)) (node (node (lf 1342104577880981547) (lf 7600842271570151194654) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 114912724033677) (lf 115459526115370) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129722466349) (lf 945866977925742618) (lf 62129722466349) (lf 62129722466349)) (lf 3227973)))) (node (node (node (node (lf 11074183301) (lf 3457359) (lf 11074183301) (lf 11074183301)) (node (lf 1062946280693858444) (lf 7379535385880762466334) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912858300559) (lf 1157559257807093828) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175161519) (lf 8707755005684329529380) (lf 16175161519) (lf 16175161519))) (node (node (lf 113811198828687) (lf 3506559) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416639127) (lf 9297996778346138517550) (lf 12416639127) (lf 12416639127)) (node (lf 134704470319301) (lf 882782497342177292) (lf 134704470319301) (lf 134704470319301)) (lf 140204310421687)) (node (node (lf 87421443301523) (lf 7822320286348798918672) (lf 87421443301523) (lf 87421443301523)) (node (lf 8523341879) (lf 141296371187720) (lf 8523341879) (lf 8523341879)) (node (lf 52232909905995) (lf 1125977980355821582) (lf 52232909905995) (lf 52232909905995)) (lf 115457138711704186634616894)) (node (node (lf 855771900802154638) (lf 8043555121041219354652) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 44535120453701) (lf 882794047717539862) (lf 44535120453701) (lf 44535120453701)) (node (lf 1056863) (lf 909809593067323414) (lf 1056863) (lf 1056863)) (lf 3326245))) (node (node (node (lf 92919001391241) (lf 3391835) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288703017) (lf 8043735266125826129950) (lf 3288703017) (lf 3288703017)) (node (lf 5436448841) (lf 1157560360003092588) (lf 5436448841) (lf 5436448841)) (node (lf 13577380161132188794928) (lf 1126007667169984554) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 82209907356971112272592904) (lf 918844288233209928) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12416639129) (lf 9371909859828724056118) (lf 12416639129) (lf 12416639129)) (node (lf 65427317907527) (lf 7453376395475658784780) (lf 65427317907527) (lf 65427317907527)) (lf 2056315)) (node (node (lf 13745439023113) (lf 6862900447727854010392) (lf 13745439023113) (lf 13745439023113)) (node (lf 466993) (lf 738678858970333196) (lf 466993) (lf 466993)) (node (lf 9224371956933029675210) (lf 81366679240724) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3318163)) (node (node (lf 160532187643941) (lf 7896044218846057807900) (lf 160532187643941) (lf 160532187643941)) (node (lf 14027399305) (lf 107760797122586) (lf 14027399305) (lf 14027399305)) (node (lf 1777873) (lf 8707809041183276679190) (lf 1777873) (lf 1777873)) (lf 3162419))) (node (node (node (lf 352283) (lf 3457393) (lf 352283) (lf 352283)) (node (lf 1378133375436881971) (lf 9372080988917983051816) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 1728595) (lf 675614713715015688) (lf 1728595) (lf 1728595)) (node (lf 68727329169461) (lf 1126034055449444394) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46732801187861) (lf 8043483056850111528976) (lf 46732801187861) (lf 46732801187861)) (node (lf 67623924883483) (lf 9372026955618059157562) (lf 67623924883483) (lf 67623924883483)) (node (lf 118211661586583) (lf 7748299121773691174926) (lf 118211661586583) (lf 118211661586583)) (lf 9372081034555501134042)) (node (node (lf 6107144219) (lf 9297969744653746339864) (lf 6107144219) (lf 6107144219)) (node (lf 1450145) (lf 738678859104550926) (lf 1450145) (lf 1450145)) (node (lf 8389369885) (lf 945837291111530516) (lf 8389369885) (lf 8389369885)) (lf 3522833)) (node (node (lf 1333096279248805896) (lf 6862945487022662680606) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 59928551710733) (lf 1157536165915082788) (lf 59928551710733) (lf 59928551710733)) (node (lf 16107765928) (lf 108856349179930) (lf 16107765928) (lf 16107765928)) (lf 3506491))) (node (node (node (lf 918820095555379332) (lf 3187075) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 134702591025301) (lf 8043618180232095678508) (lf 134702591025301) (lf 134702591025301)) (node (lf 8929206032956583854226) (lf 5460875833932270125068) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1135043461982617780) (lf 9076707920249398837318) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 117110136348821) (lf 7822194185559232315408) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094009373) (lf 9372063014101892137072) (lf 4094009373) (lf 4094009373)) (node (lf 8120901705) (lf 1062927584632979470) (lf 8120901705) (lf 8120901705)) (lf 114852675792886373586534460)) (node (node (lf 103914386137229) (lf 6420178592157042720796) (lf 103914386137229) (lf 103914386137229)) (node (lf 954875284611965122) (lf 141297176625172) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 8523604047) (lf 9076897043945958047764) (lf 8523604047) (lf 8523604047)) (lf 3391773)) (node (node (lf 59926403964941) (lf 9297942726354516951070) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886822541) (lf 141303619682346) (lf 130305886822541) (lf 130305886822541)) (node (lf 1639378441399271468) (lf 1126010965704917018) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3162439)))) (node (node (node (node (lf 1122313) (lf 3277139) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 7896044219945569435678) (lf 1433647) (lf 1433647)) (node (lf 113813078204559) (lf 1107994370789785670) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114685647) (lf 107756703334442) (lf 17114685647) (lf 17114685647))) (node (node (lf 927837191354318991) (lf 878288799225069596) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16577388695) (lf 7822257255745224917044) (lf 16577388695) (lf 16577388695)) (node (lf 121510330671253) (lf 1098955282677186572) (lf 121510330671253) (lf 121510330671253)) (lf 1144050661371822262)) (node (node (lf 118208171548823) (lf 9298059812248247402512) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819325111) (lf 1157540562082611208) (lf 12819325111) (lf 12819325111)) (node (lf 67626072694859) (lf 945833992576712718) (lf 67626072694859) (lf 67626072694859)) (lf 140204578693311)) (node (node (lf 1318945) (lf 8043564128240474112028) (lf 1318945) (lf 1318945)) (node (lf 99135164195684672269221896) (lf 1157554856673509398) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 729169) (lf 1107967979624415254) (lf 729169) (lf 729169)) (lf 3522857))) (node (node (node (lf 756688309946753156) (lf 3408225) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 7583703081) (lf 9298140884738121613342) (lf 7583703081) (lf 7583703081)) (node (lf 5436416017) (lf 5239505895649074839560) (lf 5436416017) (lf 5436416017)) (node (lf 1974481) (lf 1098987168514752554) (lf 1974481) (lf 1974481))) (node (node (lf 79724190736521) (lf 5756068777307456864272) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622837) (lf 9372080996614564446262) (lf 16711622837) (lf 16711622837)) (node (lf 103366625961301253300994070) (lf 9002920912068589207564) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 69827243499579)) (node (node (lf 84628054252200188107194376) (lf 8855148807692109463576) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1564861) (lf 882794047046451212) (lf 1564861) (lf 1564861)) (node (lf 1126020867820241098) (lf 909808493555564564) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3482023)) (node (node (lf 99517413499013) (lf 9297996768450533867548) (lf 99517413499013) (lf 99517413499013)) (node (lf 1486237360290627659) (lf 141300800765978) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1712289) (lf 909817289648668698) (lf 1712289) (lf 1712289)) (lf 3309875))) (node (node (node (lf 1946296333) (lf 3178869) (lf 1946296333) (lf 1946296333)) (node (lf 1482805) (lf 6862999537914772619308) (lf 1482805) (lf 1482805)) (node (lf 185823505580115) (lf 74770146476040) (lf 185823505580115) (lf 185823505580115)) (node (lf 136905641320629) (lf 909835981346619442) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 86321931657363) (lf 6641539514444890226704) (lf 86321931657363) (lf 86321931657363)) (node (lf 137451705696443) (lf 9371900864724097204300) (lf 137451705696443) (lf 137451705696443)) (node (lf 9076798002144061571270) (lf 675618012786769934) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9298289549712696230074)) (node (node (lf 50031738740763) (lf 8043618169236979400728) (lf 50031738740763) (lf 50031738740763)) (node (lf 1614019) (lf 141296774037518) (lf 1614019) (lf 1614019)) (node (lf 14832853149) (lf 909808493555761172) (lf 14832853149) (lf 14832853149)) (lf 3326229)) (node (node (lf 11342749833) (lf 6641602572536254922782) (lf 11342749833) (lf 11342749833)) (node (lf 100344827939109294114947084) (lf 10804936746) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846266603) (lf 135247849472026) (lf 16846266603) (lf 16846266603)) (lf 3408193))) (node (node (node (lf 7527046286980976582788) (lf 3375485) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 846777897163456660) (lf 8043681230626878980140) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 64327135158341) (lf 639588116256112652) (lf 64327135158341) (lf 64327135158341)) (node (lf 69827109511223) (lf 9224471024023693590598) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 7822230220957885309074) (lf 9150359758868735950864) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16980091067) (lf 10805583898) (lf 16980091067) (lf 16980091067)) (node (lf 14564384969) (lf 738668407033200654) (lf 14564384969) (lf 14564384969)) (lf 139105067180221)) (node (node (lf 990895282853224588) (lf 7526983236581629083676) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 954875284410613892) (lf 1157554856539291668) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 14967070927) (lf 891795194289274902) (lf 14967070927) (lf 14967070927)) (lf 3522845)) (node (node (lf 90673421238059478307651596) (lf 7600869293167915466782) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707800064226900869260) (lf 137447611514922) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307900154029) (lf 1108019656671526938) (lf 130307900154029) (lf 130307900154029)) (lf 3424585))))))
set_option maxRecDepth 524288 in
private def p28286 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18d42f58ab30bda29cc076872306b20d3c356886d0e7a1d445808f351646242c1208677073a08740dd85d496031cb43988abd156a13cc3978abf0ca21c8c356886d0e7a1d443998abb0c6a17ac55985ed14e603b42de85b31e8e0e741da8404873b0174037890b034e0e7231ac0ed0e5a1cc455e873315761cbc55f872316423d1c31a88550e7a21b479d8b01156a19447a4c4f30d592c063968731157a03b45908f3b0e662aec7a3863510aa1cf43cc8b0109f6257401e81d714a13cee15782b114a200f44ae4b0181da2c841da872d0e662aec7a3863510aa1cf4436876b16021cc455e872f157e1c8c2dc85b30d5a1aac32786531e7612ac54e813d01e6257231ac72d0e662aec39186349e8f08fc1208a510076242a7a1c72d116616e41ad8355029a03c479ec0e3000d3cee083867901da1cb42dc85ab075e306c27284bb156d2ae6076872d0e662aec3978abf06e22acc2f583b516412ac6076872d0e622af43998abb0e5e2afc39185bd0b7216cc1ad834f019e12ac0be864f13621ab479c816510da17b42f5873d14e62acc3a8840500de242c557c241073b110405e40ed8bba17a43968731157a1ccc55d872f157e1c8c2dc85b30b56182c3048aaf073a166c2cf84ed09e613dc27d8ab7156a2ac44ae83710946129432780ed01e626c433882f90c861bdc271888102821cec79a88531216090431d439d955e1ccc39785dd0c1217a43968731157a2afc39185b90b6616ac79d80cf1e7a193c3288653156a2a7425180f301ee0d9c1f4837112ba26c455881a50aae0be41ce873b0eee22040b886f50a722ae4291852518410e763968733157610f43988abd0562069439185b90b561da43fe886b02760e743558107097619e42718ab69e7b3cec06785e90e5a1cc455e873315761cbc55f87230b7a0d6c1ac8f3d1362068c2ab82f91e721bdc19b82af056222044448a5112ba1cec3a088530efa18ec0ba843d08820174558890b007a031279ecf3b019e1ccc39785dd0c12182c2f4872d0e622af455d87231e7a1ab4435886d10e61cec39e8741110221543b78f4312ba069409f801f1e6a242c7a2c241088218ea7a1c72f0e5a2afc39180ed01d62ad454e854f1e830bd437b4f3d85620aac4ae80eb15393cee55787330e5e1774304860b0e5a16cc1ad834f1e763cf479fc9b100e6060279ec5e90e5a1cc455e873315761cbc55f87230b720d6c1aa855705f21bdc79c8881066e0abc158873b14a22574429814d0c7600f421e8ab09e771cb43988abd0e5e2afc2dc85b30c9e19442538ab49e730be42ab86ad0dee21ac79bc88311013cd62de835b06b201bc0624aaf955e3cce39887330ba93cc63ca8c3d90761fca557c7330e5e1774305872d0e622af455f88b306aa0d3c1a38f2f0b8e19347698a9d0ca630f45574f2f8c8e171a796c7430ee13cae2e18f298e621cbc13e8670955f0b7c5574f278d7a2f4261ecc3d17ee0b4c6054f2597ea2d2c0f98bda9e4716cc1ad834f02fd3c8606381988dbb178c36e4f1f85a63a6a78ec7330e5e17743044ec18e661cb4760474790ee1d1a78dc4d707253c66396858b0b813c5e2a585691dd53c062258f009dd73bac0ba4ef58b561cb477a4f15868e16ac0cd4f138e4a151435f8f0f8b463c3c38b4f118b463afc787cee110793c361b284e0911b1d144468ebe9e173bec29c4f098c8a171a783c24504313c061b883b8874b0d7c222857f1e020e942e083c10a0a0dfa782c64905413c0e1b8856107f93c062ac855b06fd3bfe3248ec49dfb1f7c19e43a5888a0e942e04efb88e611d4326853c9df30f042004ef786be0df2771cee30679256e25a829112b50e961d2842a9deb10ac2f286289de7192434e4ef185a60972777c4ed1dd53a5e3a188488ec73a5c3b14eed8e7a21b2775c5a30eee220c41f4ee99d9e05ba3d3c8830f4d3b9e4418824908b1d0442285a28f57154c2f8820307c21eac408c84710213b9619e8ebf1dc71f74770c88f11193b7e43c87628ee7219c3b94edd89420a0259bcb39166e0d7276dc24d060206ec1094ed986e2128a76bc1ad1d9216e41ae4ed58c92171a769c1bb06020a02768c5df0b8d05160d68144832f06a40cb4ecf8efa0cf43a087e497bf2f845ef835c9d9b0d84003427584ea07740e24b778a123b225bacb7516ee0d72765c1ad0a1a052a764c1ad02953af617c8ebc9d8f032400347d5911e1f52762c5e30b8d3b0e1de83dc871b0d841c64ec18bc6189a38dc7250aee1c6a75fc7250e353af63938557067a05d43ef8ebb91061dda75cc72b0c723ade19e885710b21f8a75ac81d10f7219c43d482d911e20b2759c88f10290e4e1b083929043208432d873710c53ac613e81c68ecb213c3b24eaf8b7a16cc003800f17db002420247a58f4a015c02c8bec8f4b2ebc02d8bbe8e731ce43d24ead802e001a3cbc7390f2d3a76399872f1d393aae1b1801507d60dfa754c7330e5e0d641a7801507d6182410a807c9d4f3a2440c475990ee1d62752c6530ca23a8e12d8e9908bd3a8641d8820903f213c40f4e9f818e001a74ec3e90c113a6e230825d1d33208441d87be9d2f21e43dc4e95802a001a749c0d517053a463db8e8f90ee1e32746c26b04b53a2e398872f093619ba3dec84f0f793a2643b87ea8ff321e43fc47a390ce1e8a743c4d708f13a1621e823f0c71) (q (ReplayFast.packedGroup 6 0x3be07080ee980f223c3c04c058b7216ac06480c709c12e7e1af8b9e97b71cbc3968aed0b7a16e460a836915ba2c841dc4b9f80320dfa39bc13f156205d231dc63b16421cda5cdc1df03892dfe398872f0e5a190c34e869f0ce212b4145825f08ba3a6412c4b39973e30241aa8347054230dc14880ec8c770d7c31d47378e6e2a12570cc1b185e12c461b473791721ccc39883610baa174c0e983951e3a301439b8ab7182a2dfc3f9c7330e5e1cb45708f3f15f11cde398872f0e6e1fae33880f90cdd1cde0e988b90b86190c32286470e6e097c13e87eb07a6301c1ac834f043a2b8479e47eb98762f6c0db878d0e6a1edc12d82d317e91cde32386450c86170c0e987310e5e19dc23d8737185e30ec1b687eb0e6a206422f85130a3e0f34611473791721ccc397872d07b60f4c59c836d0fe61cdc3ca8f5103692ce66038b39002e2e6a603c011173716cc2d58355068e001c063853b05420f340768c2b05222e6a602c8b90e621cbc2d985ab181230141e98f4f1ea6301c24d8bd504fa3cac33883cd0c8a14ea7a9c8b90e661cbc3968f4f08f60db43f987370f2a06d46048f518bde17c457c4f4f8e621cbc2d985ab0cde170c322864718120f4c603853b07993c7e28f8f1e9e9b03c400340ef81de001a7a5c4e10d393d1e3418aee9e871cc4397872d15f61a0c57840f78e621cbc33880f70cdd3cfe2f78a909e7b1cbc396873315f216f41ad8359069e031410e8929152201942f78b4a9d271ccc3978359069e084c3084ae18e661cb45704c358e661cc42ed4ae18bd617c454740e58e621cbc07380e50ced2a1639987310b7a16e41dc85d28c77128431d48b9956e3c74396873315c21cbc57288b90bda2a145bfc34f06b20852571c6531d252b7e14f86a2917322e4552c1d31e6522e678e8ab717b61cb445c873115c61cbc5728aa515be194461a86770c760e7412f8c15072a3cc41b54aa59e3a302455b8bdb0e5a1cc4571872f15ca11ec5528c1506de3cd43f5825f0ca609a439a8c3516fe1edc40c86710936190c3228c2f186e30ec22e845f0d061af412e4aa59e3a302455b8bdb0e621cb4571872f15ca3b74552865304d230d42508b7e9dbb0d541a78edd04fd3cee1da837a9e6b0dbc798cf31036d2c86399873103ce1752580c7430ead2af61ac8ab70e5a3c743978ae50e662b841a7821d150a17b47924abb8e621cbc2dc85b30ce219dc32384a4957316f41ad83590076031255bc7310e6607842ea4ab586d62ace79881b495631ddc4418768953b1cfc42b4a7386b20d3c00381bf14a3002410e49b18e661cc42ea803d0ba5200642c88009353035406989a892bb004c00340f981d203e4003490b86ce22ce06784aa8f3f1d0c3cf43c38196001a076c0ed073b1ccc39885d281db03b43968731157a1ccc55d872f157e22cc1e18ab30bd60e7455a8651186a18ec60a85d50cee19bc0e9825f0c8e30bc604848104b22dfc3db827d0e6a2f6c3c681b68c771cc43978355069e19dc1bf8019003609fa1cec90b06ce1cb43998abb07862acc21c872f157e17ac2a98731157a22cc3918355069e0e7402e83e1101a203c39d873f10a6221c31d8335047608fc37b8a7314a2193c3298a9d1d2a03a431ac1bb05110e7639683c315660e7400f85bd06b60d6431a490b8e5a0f0c559839d003e16f41ad835912ba18d60628635121525764d8839d003e16e42de83b90e5a1ccc55d872f157e0f0c55985eb01da16cc1ad835516fe0534252895d026e2e7c06584d7025d26c6008872d0e662aec3978abf07862acc2f58731157a22cc00389b101d2194c54e4a158022001a1e1ca1501da2ac461a83d10b7a16cc55b83710786101255bc39501da1cb4398872f0b7216ac33b866f04be190c3238c37185e302412c87b70e6a1fac1b58c15074e306c26f84b1156d0f0e0768a15156230d41ce801f0e5a22cc2de85b90b660d6c1aa83711e020fec4d88b7f029a12944ae8647026e171c5cf83c31e3526c63968731157a1cbc55f88b30e460044580800701d2039c54e89b105563ce2558c0ed0e5a1cc455e872f157e22cc2de85b90b66193c3288653156a2a741b884ab080a004479d4a15873a007c076872d0e622af43998abb0e5e2afc45985bd0b7216cc2f68b2114e63cd44858ab1080a0174038807313622ae455a8b01142a193c32984ab153a3cee074800696030e7400f872d0e622af445985b906b60d5427d895d1e7a053250ac72f0e5a2afc17c85570e662aec2208241034e1cc455e872306b6285255cc72f0e5a2afc17c85570e662aec2208241034e1cc455e872306b619442798a158d5a21ac436873b0e7a1ddc3a8884102e602e42d1818d01023c5450a4ab18e5a1ccc55d872f157e17b45398b21073a007c3988abd0e4616e42d9835b06aa0d3c1b38371156a1944279854f0d5a21ac39d8825091a033c0a6895d01a63cfa31ac72d0e662aec3978abf0bd603b45a580631e4626c21cec0ed0e5a1cc455e873315761cbc55f88b30b7a16e42d986350bda17ac5398ab316422c0455c840500ba01bc039890b1362069c120855705f20e743a7873b0eee05cc0ba80cf1562129427684fb156e25742328eaf1e852c863968731157a22cc2dc835b06aa0ac41558f3b12ba2a740a68ec901de3a7a580c72d0e622af455a84f30e5e2afc32887331576) (ReplayFast.packedGroup 6 0xdc445c843b0f5502b63918355069e2c8a054c72d0e6602ac554886b0e622bdc2dc835b06b20d541a783470152052476b80f315d613cc05682af14aa00f41ce40ad86b60d542dc8121029102a6070872d0e621ccc2de835b06b202a449380c5006e00e42ed40a98e5a1cc43998af702362bbc276883f0f061cbc57c855703460384391812506620abc1538a5501da1f7c08e8141148e15d42d18195015a02a458541258e5a1ccc0558aa902362bbc45d80ef0e5a1ccc391886b0e622bdc27685b906b60d541a7814d024a0034591c28915c7193c356412586aa1cb4398873315ee13b445d8723069e001c09282830c9e1aa23efc35b06aa16e40a6872d0e621ccc57b84ed107e1cbc57c8557034622ec391803d00662b6c21f85a30aea291c08b800682431cb4398873315ee1c8c58186ac82371cb439980ab155221ac3ef872f15f20be40d1873115ee1c8c08f811b0242291c07682a7062a0cf45718b0301e63d245754ae38e5a1ccc39885b906b60d540a68ae31646249c01b85da96471ccc39688bb047a2954019800695c71ccc3968039007a249c11e8a5481571f7c3c187690e5e1cb43998af905f2068c070873115ee1c8c2de835b06b20aac07b896f15c6164c27684f309ee2bbc5758adb171a2e5408f8121148e03b418a833d032a02040608927164602aa5cac7330e5a22ec2dc835b06aa3d340a44b8d8b720d6c1aa811b01c60522591c7330e5a16e41aa8333047a029c52a8195007a291c08f8ec881571cb4399873115ee2b8c27b8adb09da2bbc2c9876901ee25bc15587df0f061cbc57c82f9034603843918b31023e048452380ed062a0cf40ca823d0156295401e8b0a95c71cb4399873115ee0aac3978af90ca621ac138c7230d59049639687310e662bdc08d811915de1a0c07640f78556068c27d80d102750386397872d0e662be43988af700ba03844b781a509f60ac407b8aa9024a2c8c2d9835b069e05f4092872f0e5a1ccc57c873115ee03dc554865315c622ec00380c701ca2e8a092c72f0e5a1ccc57c873115ee03dc5548653024a291c070896f056213ec02e872306aa0d1c083810901da0a8433c86a910d61cec3bb87c504e2274a3e2c1a50aae034461d42718e5a1cc43998af701c225bc15884fb0e461cbc57c80f71552194c0838125148e04240768355068e0a8433c86a910d61cec44087c505ea2b8c45d85b306b60d3c0be80cf04e2001c07280e717922bac2a786f30d6e0b5477a479b82a63c9a07bc7330e6203dc2ea478d90b21e6a093c12707251cde0d2873681ef0d5407b834f156e0a0239ac4d5054103de7a880cf03a6097c3968733024a291c3988af701c225bc15884fb034a1cbc57c872306aa0d1c327827d0c760f4474f8f5b0e6a042407682a10cf2190c354886b0e7603dc4e9855705f23d5a39ac72d0e621ccc57b82b109f606943978af90e4604ec5ca8b8d17321da43b78f350e761d040db854f104a21cc3c6848b0d521cd422b86790f6e3d1c12c4f5b8e5a1ccc0928a4701c225bc398872f06aa0d1c76e8c1d0cde190c15080ed02123d1a74fcae30e5a1ccc45d8e9e9ea30d541a78ab704fd3d1e39687310e662bdc2dc85ab174a138c7a34c1d8e621cbc24b86470cdd302e19e813d0fc21dae437876a95c71cb439980e112de0d541a7801300220054571827f15752b8e397872d0e662be43988af70b7216cc1aa834f15c50496399872d0e5e2be445d873115ee0d541a78347024a30741508123000e004c008801504fe2aa43298abb17ba2e0c1348c0a983b04942d5835b068e0a7c0cc47cb9ea23072092c0ed0e5a1cc43998af701c225bc15884fb034a01743978af9117616cc1ad8355069e049400380130022002400a827f1552194c3e5810702fa2c8e4e9855701a230ec558813a93531f8419e47cb95762e8c59181371705049639687310e662bdc2d5835b068e1f2c3418aef024a06623e5c5ab06b60d1c0cc81070e5a1cc43998af701c225bc15884fb0e5e2be439185b306b60d3c1a380c7135205f432789d30d52155c17c886910d61d1439d87cb11020a54379830d0d6e3bd61708ad693531cbc396873315f21cc457b85b90b660d6c1aa834f018e032c14184a702fa2aa457589a90ca62e0a752c355069e0a02571c4ab05122bac5718aa898631ccc39685bd1dea18b2606c1a5027e02f43b5886f0ea1038607087d31eb62f36399872d1176001a581c72f0e5a1ccc57c873115ee19443298aeb01e62aa23e9c1070e661cb43978af90e622bdc39181171606046c08c80cb148e274c57780ed0d4613b434182a7062a2f346188c0d02a6054475286a910ea0a543a187d29ebb223c3e54f5b8b720d6c1aa801100120532070c35906aa0d3c1a380e11dad2c0e2d9835b069e037c0be40e180120174399872d1176001c1ad83550b720524067872f0e5a1ccc57c873115ee1c8c2d985ab068e032407180e101be06645758aa90cee274c523854f0ca20bd45818c3b17921df40a9874115e622247acc53b0d6e1bca7abc7230b7a16cc3bb888118761bdc02e8f558bd210127a9c8470edd3d46591839b182d3d3e2ee860a9e831ccc396822f0c513cfe2ee86269e7b04847644c3b85f205d261bc0c908e930ae3298f4098471ccc398872f0cde170c3054c1b980e20f260ac76b10de210239fc73f0ea5))) (q (ReplayFast.packedGroup 6 0x3ce2de80e1015616cc1fe84010bd21cb4398873315ee0d641a3834f06aa02a408380ad1dae25bc15884fb06b60314493872f15f20be42ab81a30e4616e42d5864f183a1bdc440873b107e21ac354867909c62bbc25a84b916922c7c05885a2815b02ac05481070e5e1cb43998af905f2155c07088bb0e622bdc39185bd0b7216cc2d5801f015a2bac079896f09f60ac4138864f02422af4781840107fa17a424b86f711021cec43586a90cf2138c57784b509760e4460c412183461cbc396873315f2155c17c801f015a2bac155812102e603841ac834f00ce2a3c10c80e10e5a1ccc0d1872f15f2155c17c801f015a2bac155812102e6019c54783d101e625bc3988af709f60ac408d80d1155209c432780a9020e1c8c1aa83470bd23a4c37b81bb11021cec43586a90cf20a840e742718e5e1cb43998af90aae0be400f80ad15d60aac079896f0e622bdc27d82b10236033c13841218e5e1cb43998af90aae0be400f80ad15d60aac079896f0e622bdc27d82b10236033c090864f04e30d540688aa9069e0a0a090c7770e7621ac3968733003e02b457580f312de1cc457b84fb056209c208dc1a305c503ce15580ab0152041c397872d0e662be417c8557034603843988af70e4616f42dc85b306b60d641aa834f02922c0c07980cf155205c43bc877d0e7a1d043e3888902361bdc0d885e9043a0482155c0ab0152041c07087330e5a16f42dc85b30b560d6c1aa83470332291c0a8815315ae2bcc29e85390daa1b4c155896f02922c0c7458499169a305c61483fd07aa22e2056c0ab0152041c397872d0e662be417c85570e622bdc39185b90b6616ac1ad8355068e194427987690332291c0a98af30a7a14e435b84570de6221439e88270916033c06980ac8ed31cb4398873315ee13cc3978af90ca202ac054810705f2155c0d180e10e4616f42dc85b306b60d541ec896f0292033c0b887790efa1cf43a088271112123437b836707fa22e431d83db16990f6627981a30562034c171c13f156205c2074c6650b8d02b60a4896e81570eec05481070e661cbc39685ab06b60d541a38199148e02ac579815301d225bc08480ed015a2f442f38f050dad02b6397872d0e662be41a78347015903a63968733068e16ac054810706b60664523856f02a61cbc57c82f90aae068c2dc8355069e052406781710eea1d1441a852b015b1adc35e8ef4815702a4083872f0e5a1ccc57c82f90aae068c07087230b7a16e42d9835b06aa03a4056896f0292033c581817117921df431d874111121bdc0558f54815b03a43968733068e16ac054810706b60664523872f15f21cc457b85b90b66042c0848aef01da02b41718aeb08c614ec27185e70d321b62171c2b109f60be42ab81a30e460d541a3865101a605c43bb8769054102b6054872d0e660d1c2d5810706b60664523810902161cc457b84fb01d2144c3978af905f2155c0d182c5015a0aac575865101a605c43bc8bb30e7a3a6c413848a81d31cb439983470b5602a4083835b0332291c1a7818902a22b5c3e98aeb01d225bc06983d90d6e0b8a074c0a9020e0d6c2dc83551d92052400580e88fa71cb439983470b5602a4083835b0332291c0a88ad7015a16e41aa82ab12de05243968733068e16ac054810706b60664523815115ae02b4155896f01e203a60748bcc85571cb439983470b5602a4083835b0332291c45d85b90216042457780ed08c6138c34c85c681d31cb439983470b5602a4083835b0332291c0a88ad703121cbc57c82f90aae1cc457b87230b720d3c17086b70a6a033406783d915d603a40718aa912de194c15584fb02161bcc577888109c61da639d867910d61aa21ecc72f0e5a1ccc57c82f90aae068c070873115ee1c8c2de835b06b2194427986f311022214444873b0e7a1d043b4883f104e1df42d1848d18760f6455e83c115ce10d4218892715b6031455c8039003e29544b782af027d1f1623184a48f570d3c1ac82130e661cbc45c86110fe63c92056c34f068e179c17140ab85f2155c39185b30b56193c60e8f5881531cbc396873315f2155c054873b156e1c8c3988af7110202ac2f48c2b15520be43ef86f681571eac054873b0eee0384399872d117616f42d98405104a1f1475780ab015a2bac1b88ada8f8b068c397872d0e662be417c855701521cec3bb8175019e03845988ab706aa0d3c3e9896f04fe1f145544825904a1cb439980e1069e0d6455b821d151e07dc0fe8bd2904b1cb43998ab701521cec440872f15f20be42ab873115ee1c8c61586f715521f7e3278ea48f572adc07087330e5a0d641a788b90f56087454787f300ce2d2a3d5cab701c23a4a0a0c3c3094904963b7874110e61ab2090c4010fe622e208dc653055609ca055c72d0e6616f41ac835b01c203144938881104a1ddc3978af905f2155c0d1873115ee1c8c2d9865109e61bdc2f480ab187612340318367080a2af2055c7330e5a16e41ad8355019e034c05540ad8e5a1ccc2de835906b6038406289270e5e2be417c8557034616e41aa81751616033c01180ab829a25ba054c72f0e5a1ccc57c82f9034603843988af70e4616f42dc85b306b60d643b4886b01562aa4054896f09f60ac409e813b003e033c06980c515d6249c010802314aa2b6c05681b103762a3c030811b15c612aa08dc23906ce) (q (ReplayFast.packedGroup 6 0x87454840ab80e6193c397872d0e622bec391835b0b7a16e41aa834f029a25c41ce823b020e049407b8abb077202ac0a0801304fd0506396872f12e222f41ad85b90b660d3c0be89d501a6050457640f78e5e1cb43988afb06b60d5403985b9029a25c427d82b10c9e1c8c3568873108e1dbc0d2823b020e04f41ce886d10de21044358883101a16f42d98359069e0d9c60e873506e22b9428b8181018a275449480f70042018c5558a571db603ca28bc0a908721cbc396872306b616cc2d5834f00ba05f44ea85550b460f741dd853915ea145c28d8bc28e6b1cbc39687230c9e0d6c1aa80730b7205344b8873115f608ec08381250b660d3c57680d30cef05f44ea423b873a1cbc396873115f6193c1ad835500e616e40a6897105621c8c27d86ad10da21bc42a8735074e3ccc33b838b15d202a4219807315761cbc396872306aa0d3c13f81bb152208ec31c46778e5a1cbc1ad835500e616e40a689710e6219da39ac39d0e5e1cb41ad835500e616e40a689710b7a0ee460e87348e771cc4396869c8e6b16e42d584e10e621cb433bc0e50c861a72072c72f0e5a0d541a380e48c77151c76142ab855e0ac452b803d12e1039615082aa80e72c8403980e50e5a1cbc54887310b7216cc2d58a85183a128400c8aed184619bc75886450c86137c5788ae10a762bd422c8742855703a455f407380e61cbc39688bd0e620d6c2dc85ab068e02ac33b849b0fd6190c26f8735149618ec39787310e5a22f403986770fd602ac07882aa8e6b1cbc39688bd01da060c0638f4c8cef01cc05587310e5e19bc33b872d117a03bc155c9710b5616e4323864309be1cbc39688bd06b60d1c09a818314960aac31dcf21000d0aae00c800b1509060e0c180ed018e04b2039c63b0e5e1cb445e835b0b560d641a78347002201cc1f680070192031c0cc8a4b01da190c794821480e71cb4397863b00e6275400882aa8d07069c045857901721d343a9888f10b21e043bd8193065e05ba155c72f0e5a22f415580068c6b211c171c85b0c710aae397872d0e620d6c2d985ab068e0324063853903322bd4525815301da2f0c31a8bb281cb0d8432780ab0022033c02e872f0e5a1c8c2d985ab06b60d3c1a3800701ca0324063819905561a0c548899905f2068c2ab81750efa1d0444486f30d6e0b8429d82e28d070d1c2d5835b033202a4397872d0e6a17b44ea8a4b01da190c39d40ed8e5e1cb43988afb0b7216ac1aa834709c60a8457880ed0d06043c5d2473b9e521cbc39683470b560d6c0cc80a90bda292c398869f0d3a0a2c256873d0e761d0e5ec81f517e11cf65ea81f517c11cee39d8bab03ea2eba39dc15302a23a6a155c7310e5e308c15580f90b8619c239ac7310e5e2ce46048635185d14662ab8c3b0a321bda079c7330e5e03cc45c43a986c2003c1d4837a81d31cbc3968f4301d22bc231ac64316fe11ec3374125834a0ac427d812502751466444827d908e1df20dfc6430b8d03a60868ba4815702ac1a7834705b9038607089d11382057c4c740e184fa28a40a98ad4815b0d842e340ab8b660d3c1ad817f06c21cc439785bd0b560d6405585190a7a14ec1be8647015a19c43378469000e00340df80e9018a038228cc0ab0b660d3c1ad817f06c21cc4397872d0b7a16ac1ac86450db2179c2ef866f0a72100410c846308d203841c8800700620312074c5bd0b660f141558c1d080902b61a78359042602a4397872d15b229ec2f687ab1e4a0f1415540ab81561cbc39686450db502ae2d9834f06b605fc1b0872d0b7a0d6431a837d15aa02ac0608f15122a28a40a98b3516aa018403180a501160b8c55e8b17158e086410985ff001a2e6c20e80e9015902ae396837d15aa16cc1a7835b02fe18d42dc85ab06aa0d1c28c8bd10e7602ac5df851f178612e40a48199171225845148109021603b439a8acc8e770d84398872f0b7a16cc20f83c9079e170c2f0838f0cde1b4e1b884048a330204396872f15b20be42ab8ad50c9e0e0405487230b560d6c1a381531452066425c86d318661bcc290851910fe30b43a2841f102a2b1c219840e8da70d84398872f0b7a16cc292852318422d2420f83c902ca0f3c5be85c30bc23cac338866f1dba101225cc3610196191c743437d86fa12e416a82d717c118d6397872d13aa27444e086bd06fa12e660082d118210f563a1878a86fb2ebc5e882d317650b8e397872d1522279c545879b14f50aae399872f0c150386399872f117218443f980e084fb05640a88a4084e30b5474d41218e661cb431340e18e5a0d641a78b4b0432038446d8067120503860318065133102b62d985bd07fa0d841d3837c81571cc439785bd0b660d641a7863b08020ff42508677184609f410940a98e5a1ccc07080a91e46274a054c0e10e5e1cb43998af90e622bdc2de835b06b20d541a783470152041c05680c51dae249c4b780ab1172018c585813700422cb452a863b169a194c5548edb01e718443f98b4a81571cb4398873315ee0d641a3834f06aa02a408380ad1dae25bc15884fb0b7a0d6c07080c5124e02ac3978af905f2155c07981210ca2194c5758aa905563c0c56d8c3500462c2c08d8061019e18d454741218b7a038405585b3080217a439687310e662bdc1ac8347069e0d540548107015a3b5c4b782b109f61cbc57c87231e71) (ReplayFast.packedGroup 6 0x1cec32482e106fa2b62037c06f00e61cbc396873115f60d6c2dc8355069e0e745c183b5029a25c4054807e80df1cbc396835b0b720d54067839d076a05344b880a915da034c03789d4815301cc2dc85b3094e11ac23280cb0e760392018c031047600c4397872d06b616f41ac80a91252030c1d7839c815301cc0548b6b156e146c07480c901d6145c23d8ab701522d645b1807316d6146c397872d0016004407880f5161a2ca44b889d500460084030812595660db2075c07301522dac55b872f0e5a1cc457d8355069e2bb432a8281155503a60548b6300e62dac397872d0b7216cc0758b6681530d6c2d5834703361cbc3968a4b073a00c42de835906b60ebc061892901162ba41c58ab7074e0aac1aa85b90152052c063813301122a6c0e48f32815300c41ce83a7156e01cc2dc85b306aa0d3c05484a305020492054c72f0e5a1cc457d897109f60ac455b8031073a0ebc1d382ab019e02a42de835906b6030c49484410482069c39180e9020e08fc09d40e98e5a1cbc2de835906b600c41ce83af018624a42d58347033a292c044808b15362ba41c58af10282042c0748b13157e00840e48a56824b1cb43978aab12e22adc018839d075e0e9c15580cf06b601cc3988afb0e4616ac1a38aed0caa0494083819d149606145e442ab80e61cbc396835b0b7216cc1aa834f0512053428d84ab155625c45c180d515d908fe31a876e84770e9c1ce41418c961cea075c4a308fe2bb2052c2af03b101fe576806b8caa037a018c0730e5e1cb41ad85bd0b7216cc1ac8355069e00c4061892900d602940a6818112e2275403f80d101bf0a0c55540a58e661cc42e987330e5a1cbc2de835906b600c40618929156e029439885d5019e0d9c03580a9088209040d38afb0e4616e42d5834f186218e40e4821310ae2afc5488859054e1eac438876d10523c0457684f30d561ab433c8f430caa139426f8aab020e115c09d848912e2154407589d4814b00c4542407f965a2c440528b5080d71cbc396835b0b560d1c06f807f0b7a0d641ad8031018601cc397872d117a16e42d9835500d600440a080e7000e031c064814b0946041455b8ea4828301ac067872f0e5a01fc4ea805d015216f41ac835b0062030c494844104821ccc2d985ab08562ba4341815302a22bd456c853d0daa189a073c3eb00ed01ae397872d00fe275402e85bd06b20d6c01880c312521cc457d80a90b7216ac1aa814d12e2039c0a0836704762b7411f802114ae01ac5a8808901162a6c574842b0c462adc754423f80621cb439785bd06b20d6c061892900fe27540a085b901521cc457d805d06aa05344b8836704762b740738733162201ac2ea423b89f6110412081a7004602f41d1875703071fa440241418e5a1cbc1ad83550b7205344b880730b7a16cc1dc84ab15ba2bb401180d31621039e039872f0e5a16f42dc801500260ee428d87cb15b901fe03f839c81bf066c525407f80621cbc39688bd0b7a16e41dc801500fe001c06f89710e5a1cbc2de835906b600c4061892900ba02a412084410e622bec27d85b9077201bc1588c0d0042295c09a83470b5601fc0cd8a4b01ce30140648eab03061a8c0e4842b028101fe1ad85b3069e05f2037c35b0b660d3c067817c80d7033c039872f0e5a0d541a789d501a603445768aab06e20a240dd807e80631cbc396873115f60e74155839d047e0ed411d872d0e5e00c449481a7003e01ac423806f10ae2164438876f0e622bec3918aa514ae00f40f5897109f604fc35680cf0a3501be05487230c7101ae1ce83b5047608fc054872305c500c61ce83b5047e007c039872f0e5a1cc457d835b0b7a0d6401880c1007600e402e8a5712e20abc0d284fb00de167c57685db152201ac4ea80d3087204fc179876f1556211c752879d036207622edc72d0e5e2b94054873303e217bc3088bda8b3f1cb43978073117a16e42d984ab1d8e128a037c72f0e5a1cc457d84fb00ba01cc45e85b90b6601bc03680071522275417b843915da12ac06484a28873034c2a887368477007c039872f0e5a1cc457d80a906b616f42dc85b306b2167c2ce8441087224a457280c1007600e4037806d00ba295c4b88a9113aa0abc17b873701a608ea11fc0a90e5e1cb411f824114ae00ec494451b80e61cbc396873115f616e42d98355069e0a242558aab0caa2bb228bc72f0e5a22f4003423b819e12ac57641418e5a1ccc31640f7908e1d52055c241088202e2039c0730c9e1cbc396873115f61ccc391835b0b660d3c0558141073a08ec0c089d50a2e25c415884fb0d5a21b4437875110aa03dc55c85d481ef068c00f80a90e5e1cb43918359069e24a401f824108823d140f580f70179145e4d880aa847702ac397872d047626c44b8423b80ba02ac00f864f0e5e1cb43988afb01521c8c0d282b109f61ab4436886f0ea208ec557892884771cc4055839d0e6600ec2ea41418156007c039864f0e5e1cb43988afb117a02a4399872306b616cc1a78001001e002455d818113aa068c0a08add0bb610f427b8033005e25c449482b104821ab4436886f0ea2215405e8f4500c217a45398a9082831cbc396834f00e616cc1ad8009030227540d1800d003e193c3988afb01521c8c1ac8035006225c449482b109f6090422086ad10da21bc3a88855017a3d1407bc0610bd2)))) (q (q (ReplayFast.packedGroup 6 0x27565e18bc106b9274e322866d0dbd274628481489383097c0e249b19dda1ab24cccee30e31263e22e8971872a12b41c8496f83c207324b0c3b510a914be26b8f1b07221114297488387a60dba297c39111060eb4297492785a20972481c2b90ced236e20c83ab071d22f6148825c9177125c1bf4533911e11da297c52f0a66170245cc49708ea223e000837e9107193423c488183ca073243cc5e31e1121de0f28297039d21be3de825c8fc7178c3f1486d8452219e0f181cc90c3120c22e485f852220f242cc3a7071d215e00c837890ab003c77b484f9036212e76f811490933bb444947818f021cf2423c3a70721210e00a8ef706f613f42b085c09083140433b483f86be171a41ec26b04b120ee0fa81b8906f1f8438c483583a6073a418ca9d047520be39e8801074120a61368258904f09e40e348258d8e171a40bc22903b6073240ac7410f6d0fd61fa837e901f0a2c0e8480d9d421e52401c22f03991ffe213838e8fd309a43f446fb8c8a1bec36f47f389021f7a3f5c26b0fd309643f3ce9103711f960e9821f03991f8e1af8f088fc3211444b45f38dc618c42f947df88ba1f76753836e8fb709643b181128fb3148423047d38022040a3e6c637153a1cf23e5c4a1173d1f1e2ad853a830713e40c147c183463baa3dac1a31dd11ece0d18f168f630c4c789406b834a01aa28cc1a30a311ebe1b28efa887313d421c43d98aa20f622a6c1a31d790b8e27a82e28287002c0a140e9834a03a2079c54d01e5050639381408f5b068c61d46ad8e521ab2355c7290d5505ce0d1817282e3068c0b8416f834605ba0bac1a302e91c5e39287168e331c9438c47158e4a1c5205ac1a7016902de0d380b68d531ca435446f18e4e1bc205ec1a7017902e60d380b88c671cac319413f834a04fa09dc1a5027504f60d2813c8de71c9c37946f78e4e1bda377c7270ddd1bd639386f48c6f1cac31b47ab8fd21f623d4c7e90f591dfe3f4877e8f37211c4184799908e200a3c4c8470f111c463ed87108f171f6c3e047678fb61d9a3afc7db0ebd1d2e3ed874a8ebb20ec3ae478190b2205a3bec859101d1dde42c87b08ee321643d4476f90de20ba3b4c86f104d1d6e43787fe8eaf21bc3e64755910620da3a9c88f10691d3642788608e93213c3ad474590ce212a121c87904851d0e43c87488e8321dc42f45a39092168a39ec8430b451cee42085a28e6b20fc2d14723907a168a19ec7e506791c863f1833c84871ecc12147118f6a090a387c35f1d2906460d08190832706840c940bb834e02ea0cac589032906060d7818081cf00540734067835a019a039c2f500e502ae0d380aa81d7152c075470d8e563d12385c365186d1c262828f008db70aec7694275802e09d2062c1af0189030e0d780c282fb06ac0be437b86be0dea060c1af018105ee0d5817a82ff06ac0bf43cb86c60f2a0cec1a9033906660d4819886f30d7c1bc437f86be0dfa23ac36508e911ce1b2847288e30d9423846d58e563a121bbc35f06ed0e461b08390871f0d841c7447786ca11da23cc36508f10f3e1b183ce829b06b40a64147835a051a0a4c1ad02910f261b183c8879b0d8c1e646b58bc23a72341c72f0e2119de39886b4833706a40cd46618e5a1c8232bc72f0e1d1956397870c8c731cbc38546358e5e1c22155c1af055504161af81048c23075c19e87e10bdf21bc3cc45db867a168c74b87e68b671f7419e459f867a1fa43f3454f884e0e4a28dc0bf00f1145e44787ae88d71a7c14f8f4a80ff1cbc396807e86fb1cbc39685350dad0dce3628eb508c100c635f86bd00610d6e045808d13e10b8e0d180d3055a04fa0c1c13f0742060c3b842e18cc2171a0a1c14302010aae22a8255018508fe225855b0b8108ee3958638832b06b408f819c8303114c060414b8e5e0afc33486b482830be437a4105801e3cea07fc105000203fa07ac4ff0b0a11142e040f386d210dc1f040ed8b46306c0ca40eb83460bbc0ac817081d313bc085813a81cb005c0e240df834e018c2aa81748153068c17b806102e901b61a6834b089e01b406240738e4e153c32b86f680df191c1b280c9093611da035c2b109f6168c60a813a80cf140c0a44031806201ac033872f0e5a22f41ad85b30b560d3c1a38007018e032416e819915b2292c1be80ed0c921b6436d85e70a7101ae397872d06b616cc1a7806b0ced019e037800900260044155403180de01cc397872d06b20d3c0188067001a002c109851b15222f745a681f317ed019e2d985bd00de019c20283fd0bc21cbc39688bd06b616ac1a78347000e3c8c4ea806b018e032416e819915b2292c1be80ed00ff192436c406b80de01cc397872d0b7216cc1aa834f09562bb403580d701bd01ae397872d00e616e403785b309562bb43988afb06aa0d3c0358b8280cf1cbc3968359069e2b9478e8219152203cc0338f2313a900c6397872d06b616f41ac834f018a24a401880a900fe0862054c72d0e5e2b94548806501e501fe78e80318b7a01bc01885b307fa10142f0807f083e048203fca8500df01bc039872f0e5a1cc457d835b0b7a16e42d9835906aa0d3c0078015003600640c080c5051205344ea8929155625c40688b83162219540118aed06e62b72037c72f0e5a22f4003823b0e5e1cb41ad85ab069e0d1c03780c7019230140cc8a4b01da) (q (ReplayFast.packedGroup 6 0x2cdc00081ad03520a2c0958b2f003e00745bf87f90e8600b40868b45164e014c59d4b45835e06a404d840716760e2402d8b43083e2d125bfc1ab035a1e3c3f68b7e928b06a40d689d9021225125bfc36d036e11ec12f80fe8f8b16ec2da87c492d306b40d4893912d2054c5994b7d835e06ac0d688d1125e00844c88b6f96de07240d681ab125e06a44be8001025626b40848b2e96df06ac0d4897d035e2dbc4684b6d800206bc0d481ab035a003c00a801916562c1c5b688d112fa24bc09b8021165e264409581c916df02645be899c96db003c00a8b0716de074c5b64b6f801e005458380191656006c0008353035e06a41a681ad16de04dc0688b2f025609fc48289fb149e072404c8a9316fb02245934b6f802a006400d8b7c96db005400d801916da2dbc5becb2b068a0d5c1a9834d166e06b413f8b3d04d2253a5b7cb2b06a606bc1a680d1004209fc4824b6d96560d4c1a681ad128a034413f8a4e8493112412442bb85760acc0e7465f875e0e3a10dc5d5057e197c1414217842e0d2c10d4247848e092c2ea4b6b8482110411d45c58b8a19bc339830505760a12354c2b10d512da6291845e96cf141427e839096cb14fc29e857f099e0e4a5b1c20d040e0a12102c20504160a125b0c45d1d4e0db2316c41f079518ae1c9862b0c5a178c2e04b5f8bce3b525acc5e516ab10841e5429b853607425a8c4b308b92d360ef800d12de07142de8b4b839e0c8c159803096930adc0e74b398aba195a59ac1bd03992cc60f082b9039d0926124809501812a9e23f8aa6965b1b7437086450d052ca62c58327864e1982547c3cb00360dfc1e68a8f0a0a15fc2ac8445050d2c8e1c7839315f715f457d4b218dca196a555caab0de52c7e3f6836c962f00340ef8402962708bc0e8474b8e9600aa588c561050d100e0e1830103890ffe20185b107fd1d2e3a587f4961b0e6c1b54b0b826e00b2581c1e703992bee27f823e95f30ad41264af38b1a163c317424d849a0bf41424af1890e0db256fc1e10bb12ade0d781ad001a2ace0ef803e954f0dbc551cea708bd279e2dd81af0b6a06b401f800f00161292421c60b0c1a0c142b286548f4b161414347a18e3a1a72399c69312051cc627e846309c51cbe06584d90c9611d2396c5571e6e3aec3d386f502e60b5c0ff4663823a05222e0c587064e1a6c330433787d20cda2d5c50f0586053212ac255018914be28781488953185c2e3446b8cae178c1d2cf090d0505de0bb801101f50e760a4814d020a12a425580cb09b2192c2ac847886fb13741c9435d8cc60c142e385e30cad0d6631e83550656189a1aac63d0c55093e03e8077049e030a1a7c63d0c190d1e0f28299039d00c601889e685cf00c429742e58062210a11fc031047d03d601880f485bf00c41d2428780621702142c03106b90486172833f05cd01fe1438349050900c609087a50062179c5598ec1084201fc2e4805316c901fe3d280310bce3b04210812100fe16aa090c12115e62fa2090c7a50062179c1be83810b922fe4324846a80631e94399873115e22be42e18ab30242101c16f8031068e2fa41a78bf90c962fc41aa84611036174c3fc839507110d561a38af9069e2fe43258bf10b861e945598be9095a12cc56f8b90869f1e9457c85c3068e2acc2e48be8868f1e9457c85c305be2bc416981210842014c5af42df95f2170c3d2812108420e7416f8bf500a62da216fc7a515f2170c5598af10e5e0d641aa834f068e1cb45f48ab70b922a9c5fc864317ee0a0416f8bdf0dca09ac551472d95f2170c399872d0c52087c39885d503a62bec0fa81ef0f423a3c0da4afb8f4a2be42e18ab7024210840298b58954f2adc5e949a795b628fa4abcaa712ae034c4d349bf82a626fa57cc7a515ef0d8c54cc5e50b8d2a5e54b8a990d722a52431cc3d10c52bd6798836c95e71e942f28ab295e330043d285e51e82014c5b74aef8af60c747874aed88fe1f7a575c57b063a176a561cee10e3127164e28a2d02a22b0a574c97513ca05644f04ae782e62b960558ae38e7e1dea570c2b109f61aac11d8a9d10e12b7e398872d15bd2b7661e836c95b72b4c0a889ce8a37002428d4ad99dda1cea2dcc7bd04b116ae0298b6c88d71cc439685b90b5611aa138c52304e12b5e50f8a0d021a24da56ac6b914512b361f583ca958f085403a4abf8c92138a55ec01906f516f600685bc957706441ea85a28b7b077c0e1439d8b7a0e541ce45bd8e661cbc1ac834f0b7a1774305860907ee2adc1094ab584de06da2decf1d07a216f455a8c1300b62f9255ac7310e66175455b81d30e5e2ad40f88f4e956b16f455d8ab500b62f5a55dcab517a52ae62ee85c68b7b2ae42de407f869e0d1c16e807e95731784559437d8c9a0df2559c7330e5a10743134ab18c162abe0e981f10369048e091819895573cdc39a4aa9953a1dea552c51f08c11ad60ef81cc8b7b1ad42f087330e621cbc2de85b906b20d3c2e9860b0c1217541dc83ed03d6084a19bc5e1079505fe0d3873d0e761cfc3b580bb066e04fa0bdc17b02fe0c0c0804a9b8b5e169c28485031e152a462ac853c951f006c1bd43298652066a545c03d05820532542cb6116c61702407c21f101d29ee0f0896f039e07141598323054129ce1ca839094af3cdc77e4a558516073a523c1e1039d279e180824506b9) (ReplayFast.packedGroup 6 0xac427d86ab10e221cc54e8b6b159e18645628579086a21124d8c5b5069a1adc32b81af0352067c0d581ad01c21c944d689a31442244456989b912be15ec2ab89b1048208f41198acf14a62a5c2e685cf0c3a2b445608ac509f6008c21f808b0e7a05fc39f8165016d26c60d589b90b6a0d3435b865715a6155c17c81a9144215ec18e81ad12be06bc4888725033e26c42cf88991d7e26fc567867b15a2172c560843f09f2176a4dfc19f0b3e21740d78b6b122126c60d48a210af606b44af81af12221c940cf82ad0562294c56885cd159e11042e8823b1582216c27c8844935b06a40d586bf0d76269a4d1c1a903561ae44cec9bf144d0f5e5de8b3307ae2f12071c0e30291264606480cb0002079c0e780450bb20adc297496986ae0d340d581af158d1bee2ad86fa92cf0e3c1c98395095a2d82088c1a5034212cc088496590f219824b1c1290b1206624acc4eb0ae2168a4a4c3e9079925160fa866c92730a7c589492f872211141c9491f8c92177c370491d879a110c1e7491b8bbe191437c86de86f3003c1bc4341832a140c08f8341029124663dd881d04b6117c12f847b02050fd600a83f4922f0c7c0e38af90389241e2478ef6920b120422f48e38bca0f3a468c45f1d6a1b0a462c1e10bad21be0d781ab069a16fc2da835707f61fee03d807704291fde0fe81b480ef06bc0d5801300ed1f1600880fc8ecb12d474d474b88fe2e02338c1af0352026e20f809a84df1b94243826f0cb5020e0de81af035206ac3a586710106015c0268b330f8a16ec0d781ab069a16fc1ab80e70eca08541f685e100ee18b400483b9001a2ed43f6cbb907362c52041c74b0ce206f42dd81af03560d342df8357175a012c59d80e717c61fb43b2821507da178403b862d00120ee4041800c8ecb06bc0d481ab0eca01ea3f6cbad00962cec0d781ab03521f1600980770ecb0f0404d474b80a2014c5d6467196b6015c5a9466d8fce096a0dec1b317d6015c5de41b380b204ae02d8bac810b1abc338408397ce0e6c58d401d82e206446038774801b16ec0d781a9035616d40d6800116da00340098011003a234446288e30106034c0688917120a12ac335866d0c9e247448f82b109f60be42ab80850f8a246c0a9817313621de2042c1af0352238c0d688c503562344096891902162e2c5cb8b8303a61762041c01d001a00445b881af0352238c0d5814f11a100b63b589a8803b0034008801d06a60d341ab834516ea015c5b8401d96da06a40d581ad003a24bc49c814f176a06b40d4801d127206ac497800d029e004c5d481ad0352007449c81ab125e00340a78009162a06b40d4801d127206ac497800d029e020c008801306a60d34042836d0fda1fd43a1875f005a036c11e82f30366252403889630aaa10ec0b98ae30171021606b827f129d007600081ad035202145b6800d00122c7409b8b97025600840098011003a16ec2d68353035e0d342df85b5180609fc13489fb149e020c0e4809915090216006800100260044004808500422c6c02b8b14810b00741a981a903560d340d68b8312fa264404281c9025626b4084827f0356268c1348b92810b06ac0d4897d003a0d4c0d7834d013226740448b5d04fe09a44d1401d835e06a40d581ad163204dc0108b8b025600744be899103920264042899c803b06b40d48b19026e2e2c0958021035e034400e8a4f13f6072404c8a93010b02245ab401d86a60d3413f400d835e06a400688e3035625f400e8a0f0eca21bc4ec81c913da02640428b2681f30c3c19e400d801a056c599400d81f21d945b68b3f035e06ac00688d1003a034c59e894515ba1efa006c76510de03e45b68b3f06a606bc1a68357068a06b40068b07156e011c59b8b8316dd003607c800d0eca00040d481ad026e1fda07cc00d0eca00040d481ad1656002c5838b7d037a03e43a587f7965e04b42568b888e97042c5c440f99656002c5838b7d003a005c3b28003035e1d2c48280f9122e154427a8b3d035e2414483834506ae0d4c1a68b3704ae0a043dc87b70e863a3c01581b903a60ab417b81750ef217643b586af0276041c150474b80162c1c5b68b3f002e06ac0d6825f01fe11ec3fb874b06d91fde1a2835706a60d3459b81af0366084c479400d8eca2db459f81af035606b43fb87fb1d121ef4006886f11a200740de896716560db423d80ff04be095c59e400d8ff61ef43fc87f70eca2db459f8353069a0d5c1a289591656259459b800d160e2df400e81bd12cf251459e49659d123a3c1b680d5036d25661a9834d06ae0d1400b8b7f166d2516068825690df06bc0d681d30042011c583476596da2cfc00081af035206ac0d688c5125e24e400e8b3d12b206f44a2829f165e1d942568391168612cc5a3864b08ea11ec43787f106d91d9608980830eca2c9c3fd8b44928b06b40d5892f035224e40de801d12b22cf44b4851300020d4c1a28b4f054204b42568e9b168e135c2e48b42837b0544599401d851620d400081ad03520a2c0958b2f128a2db459f801d03be005c0de8b07165604dc016894f0e86035c58f401d800206b40d4828b02562cbc5b68b3f06a606bc1a68357068a2cdc00e8b0700162cac5c188c5127225a408789670f8a259406b81b70f1e1fe45c4c083168a2c9a5c1c0d301a22bd200ecb6d167e0d141ab8353069a))) (q (q (ReplayFast.packedGroup 6 0x6b449580b3033e165421a843f130225f430c861d0b9603844bb898b062608cc1588998830f3cb4580829282d31c742dd85ad069a16d426f84e50c9a032c36f816908ed055e220843f1446172c50b4041807e06a40d5804102ae25ea0b6c719106222520b5c34d0b6a178c596416985c21a0a020c15d007f06a40d5803f144201045678169063a0c64070861b152905a60d5803f137206a451088b500822b3c0b38adb05f2155c0d6895f03b22b4427d82b1043a06bc48880b3033e05a4070857b0e32225c44c88450b3e10d41198ac50c3a2a520b4c1af122206a4510819f0c36186454a8ac5046615e421a85da82cf0d342da846a808306b401f895f03b22b4427d82b1043a06ac4dc81af122206a4510819f069a16d41ab82410882061c56d86570d0601040b482f305ee059c0b58aa114ee30340108a5303760852020c8b5035228840d5831d008203820b4c18b088209042ed833d02d205b407b8f530156061409d418b8482062a0c3c24109f60ac417c81870317063c0c68189067a03dc7a982c8830f0be42ab8441048213ec15885db0b46062c0c38b010156059403541d9843a00fc45a81ad12be06ac4dc81af122206a451080b30b760d4c0cf834d0b6a228c0ec82ad054a0aa45298aad154217344198acf01c211042bd83150d0619dc2e88adb0cf22b042ab84f915dd0c560d6895f035626e40d48a21033e193c335866915922b6c2a884f51555087601f88b50352288405981ab069a16d43928727160a038456d86c90749076601f8315114626bc0d6895f035626e40d7891103522884059819f069a16d41ab833d1dfa26a407b8f5309823cdc2f78ac1136e294c01082e3159226c43418adb0b96155c0a081d9159e06c422085ed017a29dc02e821c936f00fc18a88a3135e26da18ac8b5035228840d5831d062a03844198aac914706ac01f89b9035228841a685b505e60be455088a315b526de0d6895f035626e40d78911033e0cf426085d1158113067a980f709f213024d8c64f0cce2b6c2ab86f2935f06bc488823d0482294c2e68ace933f06a415685d113b514562dd83530352226444587170cf219dc32786670a29265e2dd85ad06a60d14347896592ca19da4c9c1a9115606ac18683131422235e41980e083d70ab411e8021067a00b407b81ea914719a43414875835205440d788e705de16ec0a58903127a28fc32786f30dd6221a419c5bb0b5a0d14348896512051bb602086828dd72a745b545158de628fa260c023087e0a4e09f81eb82ca02f201fc155007d00b6010823d005a04fa01fc1ab007e07ac4e742238cf61c5a0f5c1ab0b6a0d3432b8683114621e2020c5ad068a1b240df8964807f06a40d58987062206bc46b89310dc60bc401f89cd056213ec02086dd03d608cc120899f0c36272a0f5c6e30dba0ac439381ab035e235c0d48987033e167c2d9885d0a2e27ec75c89cb0c32186c4e3899f0116088a020c1ab035202cc2d683451872010433080e1035206ac4c3857b0e4e06bc46b819f03d6272c12084410b3e176c43a86ed0d5907ae0d481ab130e15ec39381af11ae067c38c8893112e2264776859f0d5a08cc376899f108a187421a89c680831c9c0d581af11ae02cc0d4819f0cf21aac43488751dc2167c1198241133e272c30d871501c100fe371893105261b740598c39035606bc46b81a90982272c2f585ed138a265c01f8b25004600844e185d1132500fe0d785bf0b6a06b402085d1076a2fb401f4041835e0d341ab81ad008e01040f58a50898306ac0d788d7035a17342e58993008e008459242938dc616ec2d68353068a0a4c33086770bc6191436f4293835206ac4c38931016606b4348868f135e04c4084871d174d02ce2d681a903560d140d686b71362198414986910d1e04c405984c105ae24c428a8151139226bc0878b8e8a2b06a40d68131142228e40868b8e898306a40d681310b6a0d3435b865714422b4c5658aad021e2e7437286af174102ce35b85ad068a198433c85b5069a195c0d4819f035a1454291851d136624b44ce87270166054c4ec8ad7143e13bc39d876f098102ce39381a9035a04c40d7819f035625ec46789ab136e0424152831509de13045ce8833105a1bac79685b30e4602cc09e49b3835206ac4dd4293936216d41a686b70cae06a40d58293136626ee0af81590d7a26324d9c6b70b5a0d143308679035e06ac4de89bf13b2054c4678441086a26ec30c89b2937f26fc49649ed835e06a44708241144526f60d481ab144a054c4de499d835206ac4ce49d9835e06a44708441086a288c30c8a1a925b06a40d581ad125a054c49b49bf8a3a14540cf89d8859302ac0b2813a85271adc2d683451362198433c85b5069a195c0d481ab137e0b5416482cf13da0a4c4cdc9cd02a228f2149c9310cf206bc0cf81ab0e520ac427d86ab10d221c443a8f5d153a167c50789d9149e05442bc85750312235c4e389c9052608cc312869b1335293e0d781a911ce2dac1198a3b0c3627c2507c1af035227ec0a888e716d610d451d8619145d27ee0d781ab11ae2dac21a89cb0c32271a4f6c2d70b6a0d3435b8657035206ac49e89cf0dd22fca49ec1510aae28fa498c1a9035606b449e81511261276639482b109f62b6435549bf835e06a40cf81ab035a28844888ad31372257c56887270aae) (ReplayFast.packedGroup 6 0x2ef41e885e5079900360d5803f178a2eb40d7800d03e207d40fb8ba91666011e0098074801b00fc5d68047035600fc5e28bad008206bc1a68357001a086402e80e7176a01c458a81d90ade0a241dd8081016619c45dc8b0d0fde1e8c3a281ef0bee17d411080ab160220e20ecc03f035601c458a8bc5035e0d5c1a6800d0432039c5da805d175a16ec2df805316a619c45dc87ed07722c344e187ef0e8a17dc2fa855715ce0bbc560407186ae0d340068219042a0764038821d835e06b4559400d807e2eb4006821c8527008c53a400d835e06a40d5805d01ce01d4004800d01360a260298b52801b2ed42dd85bf0fda0ee400640b3835e06a405942218a921af429541d9807e2eb40ec821d809a2cca0ecc1af03560d341ab87fa831f06bc1a685b50d6e1af432b8922805b0ab4016418d8d5e174a052c6af0ba90106020809f06c6059a04fc03f175a011e02d8bbc8083011c020818d014a027c01f8bc50b760d4c38e85e30dbe19343228677178e0bbc31881af035206b42ea85d303b2063c51e8941141223ac2a580d116d62aa40b841d986a60d340f08280831f06bc0d481ad031e28fc476894314162dac068885b04fa03aa0c7c5bb035216d42f586530ca227f476c8a0080830634052809f0c6206a401f8bc50b760d4c38e85e3031e289c36f85ed0c8a278433b8bc7144a194c02089f8831f06a44538166831b05ac052418b83161af435d8a4083172b5451040a5835200fc5e78bc5014a1b945e385ad068a062c0c78a21114e27ac35c818d1451063e2d681a9068a1af435d88ab13e229040c6c6610c4206fa0c5c1a9007e2f3c5e280a50dca2f1c2d681af068a063c35e86bb1156239c520818b0cc20634517418f835200fc5e78bc5014a1b945e385ad035e0d1451088a711c21ae40c58a29143619840c6c61f037d02960d4803f179e16d41a68657013e011c51f8a270d7e0bbc525818d014a0b345d640a5835206bc05288ec831b06b40d48943115e0a941588a13106629220c5c21f035e06a4203818a813f00fc0d481af069a16d404f8657179e06340c78a3f144e23b435f8a4b0c3618640ec818b13ed063e0d485b5069a027c32b803f179e06345e285ad068a1b945e3821d1442229c35c818f145108762d681a9068a1af435d88ab1482063e3308613037d06365118a3b0d7a291204fc1a9013e05ac0c6861b0c4a28c20c6c16b013e06a40c689ef0c3227ca0c6c16b013e011c01f81a903560d342da81ad0bc606340ec893f115a29140c7868283b306a430c88a902ce28d20c6c5e30e3a06a457f85bb06a606bc0cf834d035a1b8c2ab82f90dbe191433b8bc703b2186450d893b11ca28cc18782330562194c19e818d13fd076617c855706a606bc0d4819f069a06b449f8a2311d2290c18782330562194c19e8a07031b09f40ec409f808e00fc0c6816b080e06bc0d4821d0c36027c5a9822111da02344fb4221835e06a41a685b50d060884046889b02cd08864528878843b06a452286c90439062e04f818a843b16d41a681a9148a1a0c45681ad127e06ac0c7c35d05c2281c07f80d116e1063637186dd080e1adc01f81a90b760d4c0d7871d0bc61b7c3228677031a2d4c117809e831b06a401f8bc7008e2bfc0d7818f031a2384511808d0c3627aa0c7c1af0352239c51d861b06b5063617c855706a606a40cf834d035a15ac0c6818f086a088430d893313ea13ec3298735043a27a2110c2f90aae0d4c0d4819f069a06b449f8a4309f6194c39a8a07043b3aec0ecc283019e05c20c7c1af0352237430d88e8831b0be41a981af0352067c1a681ad061e023447588c10562194c46f8283019e03ac3ba827d0faa0cf411082da808f00fc0d481ab035e25ec4c3889f1192011c4c48167131a1af45e786dd0c3618640c640b3843e0262023c1ab035200fc02380b3131906364bb809f1302062e0468b52816716d41a686570bc61a0c0d581a9113e06b4495835d05c225e44c180ff01aa2dc2023c631035206ac4c3897b007e2f142dd83530dc61af42f68bcf12ea1b7438e85e30dbe191433b8bc71316194c4bc80418db6175201fc1af035206ac059803f0082057c0ac88c9008e2624120844103160634070831302d906360c581ab007e01040af81af03520564464804713121104395889f033e0d342da818d16d6216c42285490a8a26344c186570d061b24170418d835606a444f81ad125613bc27d8985132e262a0c5c1ab007e01040ac815f0352227c1a685b503160bc4175898d12f20d74341418b808200fc0af8159035206ac2b680e10ad626043128977061e06b4495889f0ad226144cb898b056206bc4648047131202962208241033e3ae2023c03f008205640af81a90356011c2b6856b01c218644c04047807e01040af8159031a062c0d481ab113e059c4c682f10a921c9c0d788c9035a24ac05985bb06a6067c42285a30e7622243ce8f2d0eb61bcc32780a512fa008c1d18367031e262c2e68677008e2c9438e86dc831f193c0d481ad035624ac2dd85b50562194409f88b313050296327818d035206ac44f8167131a06bc46481ad12560d4c1a685cb0b9e262c4b982b10ca6008411e80a512f204fc0d880cf051106360d481ad035624ac27c84fb12fa172c4c5418b808206a401f815f02b206ac44f8167131a0bc439381af1192)) (q (ReplayFast.packedGroup 6 0x39e26e839081ab1afc14440b5808e02a405a80b9835206ac0ae897a816b02a40b08046816713ec1588c0a815306ac05489b9008e06a40ad89868153011c00685e9035e06a406a893102a2239c05980e701520cc41678993042a13ec05c82c9127a050444288870ed61cfc0a5813f02ca014405a414b808e03540a881a9035e239c49880b301ce02a4198800d0bd20b3c05c893d0592050444484c11456221c54e802113b6173c38682ea8173011c06a893102a202cc07380a91326085427d81a903560c4c070830f13e20b2c0d788e705de00342f4819f0c360bac220814b15d2181c51680630aaa07ac42d80f71022211405c83df0816189451741eb835e06a438688e68297110403081ff0f4e214c31b40e7835e06a402380d502a2239c00681ab0e561c9c1758a3f0c02180c516807b00c62bf2059c1af0352011c06a815111ce08cc12089f105d6186c0d781a9008e03540a888e704820bac00681ab04722ba430182c90dba062c5fe82d1181d02a60d4804701aa054445582ef1262067c0d5834d0b6a02a42c9859b09de13d427d84f9147228dc10a8a2b132e267c070859f0a2a1adc4d686670ca902a60d4804701aa05444558931001a17a40d580a9054a0ac41548a11042a281441980e101ce0b2449e89ad028222240a5857314721a4c059887505d5052e0d781a9008e03540a888e7033e211422080b305d5039e00685bb069a16d40a58669123e1952054c1af0352011c06a815111ce0bbc498800d0bd2067c0d587210b3e3bf419e87710efa2a744458ebb09820bcc0f583150152176c49e8555138a180407382ea8153011c06a8151035206bc47382ef001a17a42c8863705d602a416486f50316186430d835b145d02a60d781a9008e03540a888e705de24c400685e90356180c3008ae9145a018410180a917060f8218ac19f01aa0bbc77e82f30e422a7439f81af0352011c0a888e7001a17a40d580b900c2018c57489c50c0a01dc17542f3835e06a402380d502a2239c177800d0bd206ac21d8441138a0bac300860505922ba4030872c829f19342e340d5808e06a40a78a20807f06a40d58047001a246c17980d502a6229c16c80e10ada1c940d788e10a9624b4327819f035a199c33480ff143a27e427a80d3055200fa06ac04705e624b4006891b0c9e17a40d781a9033e06ac0d688a1119e25ec16c856f01c21c9418a86670cd203fc4da89a10a8a13d415480d5007f2e1c292852316f6122c2f0803f10563b9c5958f2d0e6a02c409f4315835206ac4bd831d0ade26744d18549062a1bba179c00d1236193c02385e9035206ac0ac815f113e0b6407086bf0ada0c4c179898d05e21bc418acac310fd0bce0d481ad035624ac333866901fe260c4bc80d5170d0bae0d481ab1396054451d42d98b5a0d1433082cd8bba06fa10ac047042a2b42164c047035206ac4d3428986261c5a110c5bb06a60d342da80cf01a6034414184a7153d08760a889a4842b06a40d5899a83b3011c0d481ab155a28340a989aa836709ac410845c831f18f42e9416b8e3a1b820b4c5df1049011e0238bac8257177431e862881cf09042208eb700ed02ce31e800c813f10841e74077848218da038c24108821f32023c04d001a2ccc0de80418bc200fe1f683cc801b06ac01f80b3001a07c40d78bc5175a07d40238ba8801b0d341ab8071042a003405983d100ed0036006803f035606bc0d68041121e231c490818f11a606cc5e74041869a003401f81af0b6a010432b8bcf01ce027c09586bd0d722452095c9130d7e24a204fc16901ce00fc5e785b5069a195c0068bad178a16b41a28661013e04aa0b4c5bf0b6a0d8c1af83fa813f06bc321809e8257003401f8bad178a06bc095809f978e1b9404f891282570d4c1a685bf0b6a0d5c1a285c70bca2ef41fd851f13aa125c337899708e1039e01f8bcf001a2eb40d78911013f0b4c5d84041808205ac04f85e7079e179c00681af113a00fc1a9834d0b6a0d5c1a2871d083a2f2c5dc81691e12249434184b10dbe19344ea404180e202cc1a68357042a003401f804100262eb42dd81af035616fc0de805301ce2d4c5da8671043a1fb41dc890c808301042b786b701660174006803f035616ec2d68353035e0d140d68311025622fc2a582ef02e61dd460387d50ea6064416c8529020e115c0b5871d1796138c150895a825701042b786b701660d3402e800d007e16d40958bbd0bce2cb40ec854b05de05cc29587530ee907665de8363062215bc35b8353035e06ac1a281d90a5620e41ea8191020e042c08488d5119a1a6c15041d9835e06ac1a685b50a921bb446c412b807e04aa0d9c041062215bc35b80b300ba003401f85bb0b5a0d4c0d783450a960bbc0b98775180e1d4c0c88529020e042c084845702d61c7427182a1121101c6059805d001a00fc0d580410b7616b40d781ad118623c447d88cb062215bc038854b05de05cc35b8775180e1d4c0c88529020e042c22b88f902d61c7427140b3801a00fc5d68bc5035e0d342df85b506ae2ccc10c81f7016610041eb88f4816706ac01f800d06ae0d3410c8bc5175a2ccc0fb81af11e223ec03886b711960bbc2a580410ade06b446183530776179c29588390efe05c406780d101a623bc47b89d3050501c60d7834d0b6a195c5e786bd1201003601f800d0366) (ReplayFast.packedGroup 6 0xc6e686805719e50c661d78390862b29cc1b642f98a3e0f4c55342f785a62512179c28b0d4e1a82178c4b304e10bbe13582ed85aa148c75142eb99ae121c69542d980ae33a207dc0fb16ee040a167c47f09023362165c05719e109ee289827a859310741e582a596460f3a144c41d12cd09ee1e883cc834f1c9457540b3834a02ca016c1a700590956284839c830706940c142398ada1ec2119c43112b101ae394806a84470be428c40e18886038205cc64701710886217863a807f13ec01f40e38a12038a10ac5e11291083e1d98906840717741aa41ff856e198a0f5c57d0e6107662ee8358835f19243d041a98aae1eb20cfc32512c5062e55b8b4c830f1404399416988aa09520b2c2c30a5d055e2868a8a829718f42ea414184f60702070c44506f502e624b8475016b000477b40a98a82169429f407784520742038c29f03a101be27b86aa80cb157432a40618026083c0e14047846a08ea01fc2b10d5500360d481ab001a17a402380a900c205640af80b501c201bc01f85910b2a15ac4c08065131a0bc437a8887153a06ac0d781a91192186403b898880cb06a40d58047016a0384054806102be0564006889f02d20d342da806480df06a40d5815902be227c1a685b50d6e26cc032c2d90ca900fe0d481ab008e02d4070803f015201840ac81ad02be24ac27d81af11921ca400685e9033e02e4197830f12ee0504032898d0dea222442284410c362622032c00d007e1ca402380a900c205640af81a9035a06ac49584fb01720cbc05a80e10282052c3d482cb066606bc46485e9033e01bc39e8a9d02ae25fc032807115d1019603281fe82af01bc2f481a90356055a0a0c1a90356227c1a685b50a92151c2a2898d12fe260c2fe816905c2195205cc1a90356011c01f80a900c205640d6815f125613ec0d788c90e5200342f480b910ba050457482ed0472052c2ce85490a8e26344bf81578c0218dc4c4414b911617a40d4819f0356168c37a806f131905060d581af035223240cf81410b4610ec220897f0c0a26220a0c1a90356052a05cc03f008e02a40308159035206b40d5815f12560ac40d788c90e5200340cf814115d202e40a5c5490a8e2634303897e8173011c0d581a9015201840af819f007e1ca40ac81af119206b449582b102822ba427d800d0bd202e44c680718c0601c44c4414185da08e42cf40b9807e011c054806102b206a40d681ab02be24ac15884fb035e2324394800d0bd2067c17886f50b3e22241208239108a2624574843b0c0a25fa05ac03f008e02a40308159035206b40d5815f12560ac427d81af11921ca400685e9033e1afc2b68313016a26342a482f10dea222444588450b3e10ec220823912fe26243028ae8816b018418980a90ada1afc01f804702b206a40d681ab02be24ac15881af11921ca4006819f016a151c4bf86010c0e2624574824105da266205ac00d008e02a4030815902be01bc189856d0d7e00fc0d481ad035624ac27d8729033e1c8c770822280df06ac0d781a9119210ec220897f0c022622030c03f0e5202a4023800d0bd206bc0d4819f035624b427d82b100de193c48d80b902a6152c47088a705b203842b68061004610fc0ab814b108a0cd411c88890dee2ba4301899c80c302a40d481ab008e0034037891b0172054c45382d901c215b40d788e10a96193c01f892d09f61ca40cf806108762114439814080c302a402380b902a606a40d5800d00de246c45382d901c215b40d788e10a9600fc49682b109f61ca42f48a19016a052c30285fb15d20bdc030873701a227e421c85c70cca28720a5c1a9035e23840cf8a2313da11040a540b58352285c0d788e109f61ca401080b513ad02e602380b90151050633d86a880df02a4023815d035206bc4708047001a06ac03789ed047208cc57489eb0c0a286421d861b028101be05481a9035625ec2a581af11c200fc023892d05621ca400685e9033e01bc0708165028210ec22084351432288c50d86050c021874574899d13d60bdc37a831b14ad050602380a9035206ac07081650ada25ec2a5803f125a13ec394800d0bd216ec2d68353033e0d342da8345035a21144448141133a19542ef891f0dc21934110806b020e0a842718ad682cb0d342da86b70caa268a05ac1a9035e23840cf85cf0169055e011843f0297061c2d1406f815206a40d5897b0a9606bc470803f008e24b427d8729001a17a40cf806f0c7a02d60388a2280df011c054800d035216542f4806f0c6e18f4511406f835214740d5897b0a96229c2f4834d0b6a214c79b8141133a05a432a403f8152011c00685e9035e06a40cf81ab035a02d40a9854b02b2238449b88a7144a00fc2e885cd142e055c51189ed09f21cac386885b09822114152856d11ae076201fc0a9008e02d40a981a902b2289445381ad126e06bc470854b001a17a40d589d70042052c327891b05b200fc070899d13460be437b8b25110a1dac1718a1d0cd627e40688b8700de279a0a5c047015202d40ac81ad0352054c49b81af11c2008411e8a25114e00342f485bb06a606ac33b8157029602f4030806315d2286430385ff0b8e2674344868d0d1619240c58ad702622e9a0a5c1a9035e23842dd8157035a24dc010823d055a16d43a880f70ed61d6c42d82e30c6e287451185cb142e13e41d1890b027d))))) (q (q (q (ReplayFast.packedGroup 6 0x15c48a4315926209ac0d983e1095a0c524acc25f07c1245640485e5103f1e0448a48098a420efa403c959100e17946e54807877e147c2f18dd4877f0f4c4078407077e201c4048e89103e0dac4b88460901f0e3c1c98395095a203a4acc05b12b1039e06380e692b317944a9c0530f0233ca4a4cd63018e36a24a1cd73018e36ca4a0cd89018e351a49fcd4d018e363a49ec107060516d62f285b492631ad4498469f8d5e1a7a093c00503c2073c20e81270605086e1be81e1069a086c0e2493b818e0a82498c9310bd224ca49bc4b50bda22f20efcab703bd24d634b85c6926700041b38130921f16ec213890e926319c4474892d80b219c63388dbe9257190c3394913883a244a494cb85059116ee24089668b5b0014181c41d0bca0b241c985c7060616b42dd8abe924f1fec02d86b88837120402a896700b6106a459c8b319e5249667280531b2d19ce3578672924737cc23f8967084e24860298cf2923f014c66a491d80a6347248ac0511a19244e18183929223190c357869c921f015467448bf917e016c02a8cfe917f22fc68148cd80b2222a3eac87f0fa91ad62f288cc8b7b399c02d8e2483bf2c5c35a81df0b7a073c0e2824506460aec142490d80a23352476c00511d9242e43a8dd89213016c6e9490791d236fa480c0511a3923de02c88f580ae392a473c1c510df100c141462b8c9a3b121bec96f03c207145a581c2865309b45904031857600c2098c1e102610866213822f0c562c4a098c1c50386100c0e781cd0576091410c832310de0812073c8e702620df2038c0e700e2239c1be858d06510b262f282c891db2a6423788ca91d7001477f414f8bce053a474c05b1b75239e1be80e7012e01c2472c0591b5d106e2138cdc851312041444131883601c2073c29f09ba04c4073480f88c23a9c1b5441b853e1374073841b065204c60e7815702610fe624088a084af203c12b43f187e20fe2470c8c31be1237e3cb878b0981237624388d691b316d46e548d7826e036a46ac0591109234e02c80571c91233e02c80571c8d2336164841d01060f3a465c41d0725136e26d88c9884a0e4a463c36b113f0e543ff46ef913e1bba461c05900b6373a460c4db08460e4a45fc0531c1522ce0298dca9153014445448af809a326a456c0531157015471148a980a63722453c0571c41229602d8dc89147016c6a9467180ae382a152c6710549228641187f50c05227e2408604913b015c704489b987a3a8413dc36f04f6117a3c0c54f045e2c4c213819f014118b676780de881b1e0420645bf85aa390a2dac001083a0b241e585b50b7e25a420244cb875a132c1c842a58c5a107c152488b9cce03246af4887910e34e2444cda5018e357a443c0c71af9221602b8e228f631ec406580c91a6121fe02d8dcc90fb016443ac05b1b89217671180571bb1214e2598aec8f9b214c06587cc90a736640648d2e909735540638d96907735640638d9c9073016c6e3483380b61fea418c05b10411f566f780cb1b011eb63ea80c90f5920ae41580c9018e36b2415cd6d019634ca410cd3f019237ba40acdb1018e35c20f6c78b037207b412d47fb9a7e031c6c047f19c9e032c6cd47ef9bf2032c6c241559dda00fa06ec75f0f1603740aa825a8fdb3a841f247d58f5a032c69647cd818e355a3e3cdcd019234da3d8cda7018e35823d6cd41018e360a3d3c58d03311e9623f8b508f431d643db4771884233a23a8c48316a11d3613582691ab11d160d98dd086b711fc1ad473389021cc61ad86ee8e5b12041ae472180a23712386c0510deb014c6e646f384d206da378c26905ed1bbe13483e48ddb09a441d46e190961ee236ec05300a236ea36dc1e70d351af66bc80c71a691aee6c380c71a891ae669b80c71af506ce23f81b2891711fc24546a990363a6c76f815b82b6045234dc29f039d049623f81248cf7079c52a466b8f1621f2334c39b15e119961cd847f075d198e1cd8481075f0ebc1b6465583a6200a329ccef00ae3422328c4fd094918ee2d285af09c10fe61fc82868637016418d46078afe2a42302cc3d1d42180e4c7836c86070f3c1e5857d0f8d0a06140830301f90af615e85031d9117fe3df8e8c8bf7015c67d45f78dca1b0a2fac1b90bee1d143c845ef819201fa2f6ce9908b9172e1cd8af48b73349c23f8d248b2b0a7411681d086570b444a242eb86561a7a167c31f050908760f381ce82bf0b3c175415382a6057c4bc81591409057e0af821c82a72684550815313f1155e1e7891d0f4915262d285a7095504362d885b7095504260868a03021225522a2c2b702910436087810d126915060a3895285e71fd43f8878b0e9a096417986588a7f13141d683908a5f06dc28ec5b90f2514662ae86348a2b08441048284899b1c4c34f43e18f2e1e2c1f0439d91060f4c3fa839d1e69130613583e089172a8c1b6439d8f160e72235c8150cb5116e67a80571a1d102e29082d11d450f963ca87bf07c30e740db43d780b6341a1d7c7f1103e2d420d9c26b08ba06cc40c8e8f1d1206e42f8836e86b730f4750835a874b33b402b8d06873b074c52a8258808b079c022435d90461fd41adc45d070a0db21acc92719fd0d5e1cd836c86ab0eb42668390866b15642b083cc86671f7422d433180220402197c41507ca0f2a18ac7f506290c7602d805919d5) (q (ReplayFast.packedGroup 6 0xc0c2f283cf0842015c0288d0a8fb30b5416b8e208faf016c6ec47cd8bca06fa3d6c05b1bc91a1e210805319e116ee02b83030b5b016471c430388ae0c0a213c0591a390efe02b851c86070efc0838427000a0c0c03886870f022402213c0710d0e201a1dfc5ad00e21a1c2dd841d084e0efa343c07110f916b603887ad00ae221a164c63d0bad01c62d680cf00e2041c066407181b601c434387f11b9a2fbc10c82c906291a1e03880db00ae1fbc10c805319e916b62d680710d0e015c06d8e4f020e0014181821906291a1e03887c700e22f0416488308b5b01c43e680710b5917b602d8df48b6b12d423f85ed10bd0a266dc80c71aed07b63cb81ec824f001443c4071851216d409380710fba015c3438291096a09c402887d70f02345a3ebc0db0f0234444078d128d0f036c72987d71c96178415280511a29049e2da8289024e01c4083800506061e043438e111c1633fc14884b50fb20614427468780b60b4470e88091a0516d614480db0b6a373c10c86b50d0d16d603886b501b6222c45684b5052200142e380db0b6a1914425821900b62482425c84b1bf922b606d8dfb0f62086631e8218911717742f285e31bfa37ec14884b510973c7c6f8480f800a2212144c80f0512203c093884b0dde24b2425c6ef1b7e1bbc487480f9096179420e88e30796144c1e8880e911336340638d4a910b177c784484b924e015c02c884a903f24a46c547dd88fe237c45043cf89020f2c1e783d10a261f7240ac6f90ce9202614884b5117a0614370421b80ae3452093c12704351f763ee89048ff7356c0638d9e8fe704dc08947d780b2374a3eac00114f50d4e0f081c2843701c40028001126617742e3837d03c2086c1a283531276073a3d8c05319f5106e13483e080e301c4083841b019e03322a0c4870a811d8e3b182588a83033c083801f026e15023a2c04d190918ae4b781e10c2e029210dc0010c7a086a20dc071020e0014181862b08361d143cdc0591c891d1602b862b88361f1c418841b80e2041c00283030e8a106c31580050b8e190c3cd847f12ce014402c84271a191e6e02c8e488e8b015c20d462b8bca106c2ee80db119d106e002841b00e2041c18186ed000a171c321862a8ddb22cc18ec055063918ae21385b512ce11fc6e8460380aa33322dac05b1245106e2ee85e501b62382195c47f0c0501c6038832a85df11fc17743f984d21204176432b86560fe46cc841b00a636b41528ce68837016c6cc43f981b617746db432b800a0cac06680cf07f2171c3218303083611fc4b38051084e0164672441b80b220521fcc5e50b86001455c80db11c90cae47580050656171c32186b50b6a18ac1fc878b083636c4136825b05a6372a315c7fb0d7611fc4b38055084e1d122dacdb50917016c6d0432b800a170c55c80db173a0cac1648dae8657036c195446f8a46122a038c0c700e10cae02d8d9a81b725c406d41fb80a2039e02b8d0c81b7036c3c080e700ae388c02a8d0681cf24c40d885e906ce16d449880db01ce09a402c832b103d036e06d88ed03f5036e485893101ce09a406d878108de18ac343cdcb00aa33aa315c2f70a3b016c6fb446f800a18aa0fdc6b501b707ec06d85bc87af147437940db81ce036c49881fb000a0f5c722826903ea0bdc3f48e8305223bfc74043d783f601541e9893101ce09a41f0805b0fea231c68741fb81ce16ec237842703f60efe4568d1c83f701541eb40db8faa242c49880e704d212041c083f90ebe1e5c3c580db0dda06e412c825b1b9607ec18683d312be0efc16d87f30ad21f5c34384ef0f36130a237c9310dde039e073846f01922de416480e708de032422b88cd1a7111be073800508de20243d8810700b20c0c44548099012001449e88889013039c23788091109222623780e710121ad444447ad9b22031c6a7446f81ce376c073846f1b8a039c3d648078d6a37623d6c05b00a637641528cec88df039c2f285e31bb2257c6f040e7800a201c2e380e708de032448a88ed0a9e0164486431580b2014469440e7800a0c54083830301ce245402b87ad1c89245600288070b8e039c4988915019219343238d491a8a09ac17b87c6922b039c48a86b510412456073887e90570a74142480781ce20ac3e38059100e03242f28d549057039c02b805b0bca2082403c5e51c891eb607380590f8d1d2e20f8392862b039c18a86b5105516b602b87ac862b039c02c87ac81cf201c49883150e96039c14884b51012015c13881b308ae245408385ac922b00142e38e4d0c8a3922403c91506291d2e40383151012001446c85c71096254c3228457000a0b2420e830312ce031c3a5495388ae244a46cc5e51095201e02b83148e8b336c0638cca862b039c4988953100e0c5425a8744862b201c18a86ba900f001440385c70c8a256c4a98931036217a41b388d892b7254c4af8dd492a7016c4b889529253031c6a440e792d220244ad80e711ea256c0738457000a0c0c063892892d3256c073896912b6039c48449698d6a37d2073c31512e620244b480050b8e190c22b8e49000a039c1814973800a171c321864912e6257c35a83151be525ce700831588fe0c524b4c057126200142e386430c9206c42f4836700b616d44b4497186ce17a449881b10b6925a66fb8df312c709ac17b495f8a3e0efa4adc807122b) (ReplayFast.packedGroup 6 0x69c07b8201043f016471140f7813e00140398ed5020e03dc3ea8e108403027c02b8073000a17245af8e2a834f027c02b81a7000a01cc76a8130834f027c02b81a681ef2d4440d8edf096603da0d3c00500e63b542e485c704ce191472a40f7926e0a440ad409f813e0c0c453409f80e60c0c04f847f024e201a04fc09f060603dc00081a7126e0b4442741a7983e0df470c409f860603dc0398457024e069c23f8e3f1cfa0b443b280510a2614842dc809f1ce9069e039830301ee049c0d385b5126e0b4471f41a78606390473e826b034e102c73b40f780e6001476a407380e603dc1008dc30002087a100c30300e603dc1008ded103e12043988de08403080407b80731bc1080607b8073000208046e1821f979e0df2100c0f7040201cc2e48e03000a099c70081bf1baa179428e4201860603dc0398dec81ef01cc10080f71b8a016c6ec85e500e60f3c029842119d9080610082d3048603dc03980010e5a016c39c878b04b6097412f826905160d6c6df81c703e207bc10f81d086b717941ad424386b601cc18182431b910d6e1b7835b04020b4c07b80730e5a016c3c5825d0516014c5898cf286df0d6c10082d301ee01cc000872d079e1e2c12d805304d21dc42108b5306f90d6e100807306061eb403980f704020c0c34383ce840301cc000835b04021ccc07b435b9b762eb41be4333838a071c0ee820484570a7411581d085eb38e40eac04f194d059e28f81d48263172471540f7826203dc0398167110e0b4c00285c912820bd435d81bf0bca20ca17ac88700020d6c19987bf0d7a096c0f089c082cf04c417a816700e617943eb416785ea059c09880730bba179402d89331b7d059e07b85c902620bd403981670bca17b20b3c0f702620b4c19982f50b8601cc00285dd0bca0dbc1b98ea116a2014c02d847b19e6202443683470ce62c4c0b3830510550dce2e187bf04ba0a2c0e886210d3d0dbe02d8df285eb03dc09882f500e600142e485c71bbe190c6ee885307a2014c676805b16aa376217ac13105a603dc0838073000a17242e3836f06e60bd432181de86e70d6c3df805304ba0a2c0e78b1303c233a21b7c0050b8e03dc09882d300e60ccc2e484b305ea190c1b78ea108c2014c02d851319f6027c6fa436f8f7e09741458b130f610cce1ad85fe85eb12cc17a8ea108c2014c02d851319f2027c6f942f58f7e09741458b1300a633e20efc7d51b8104c603986b900e6371407b807304e601cc07b84b303be170c00083670bba17946e78dcb0262147c1e98dbb03aa1184429847b1ba2208c4ac867283bf01cc35c833305ea01cc08381df0faa36ea0efc0f706660bd40398005000236ec0df81df1ba10cce0398dc4862f17246ef42f580e61ae407b807304e603dc03980050b8e190c1338dd083bf077c3328b1b06f90a562e4894084e717246e942678f4a237c4114265820e1f5207bc30300e603dc131cdbd00022ee41be426191361efa07bc30300e6080407b824380b617946f240f78606375c16981f90486379c0fa80f71bd622f43db87bb1d1e1e8c0da87e503dd090e1818dd705a607e400280f71bd616d414884b5117a1d946f48f1f0f7e1edc2898de5187a3a3c1e68ab90c7a0f441b583950ba6175c32e8ab084030c0c0398dc883f334f40638d7e83ab2a8c44140f7860600140df8de908fe237c0d3882308be147c6f2407380ae01cc0c485e501ed06a6240826901ba058a07bc073031201cc07b8e2d17fa0014000837d1c26069c72b81bf0b9239620d3c47f11be058a0c4c0591c99058e3fa882304f503de03983031c8501ce02b80730fb2001402c80510b92388c6838e2b162608bc2f28421126a18ba039c05702c601cc16a87d90a46075407b816300e61f6400285c911121fec31581be81ef058c03982d50fb2148c0ea816300e60b543ec8523031211fc2378b6905da0e1440d881904c6099c13883731d12012c02880f68313090c3ec416380e61f6422b810700ae0334067811185aa148c259846110461e2c12d804b103a21ec3b98271051e0a343b283730d860bd410082730f861f24770827d0352058c0c48ebe80e7015c3ec807305de0fe412185c907f21fec00281bf00b22362039c52305aa172417783f90966118413883731036207440c882305160a34147804b1dbe1dcc43d8e8f1d121e2c08886c304b60bd40e781d3036a01cc37485f103f20dbc1b5854d08fa0e5c0d3816280e70bd4392822302c6062475f88911e6e01cc37b85530665090e41d8225896609c414580511626344a0eac481120a0bb440d881d1032208c130826510f63a243c5805100961b1412e80f7862e0b5429188d10e4e17241b6836f052a0e6c1cb85530fa21f3c7ae875700b203dc408878d0eee224c05b83df03aa089475f85f10bd6166412185b28403148c2598461103a21ec16a86c30dce17dc411878b04b60bd41b9872510363b7c0888271051e0a34237885300b20144332839700960f7c40588131022145c3cf8b010f52167c42d822503aa02dc10086330e211f6618188a706061f643f785231096015c18180051aa6031c418484b9096015c181885f8002213e5f3837d1c11212e18182ef100d20c66ca87651c8201640df85e51c71202632186af0cdd201e02b8e3e8ecb0a443b247f180a216e23f7c3030fde16b602b85ac8fdf))) (q (q (ReplayFast.packedGroup 6 0x6c0e24223866a088a13dc55b078214f2132c55b0a79098e04c87a701390976323847684970c8c1258284848f185c4b742258c8e125c23a422389fa155a10dc55909fa15f414342019dee0dfc57d8476837b074c29741ad9dee0dec27e8b1083570fac1bd417980260cca0a7c363029d0586219804682bb191c45c41438bca0cba088cd0100a6382204fc2fd05b9026e37c86d6810b172470e4043810a057402c804311ea010c042815d00e6026c02b804b18d632b406686630022356a04dc09b04c6010c042815d0966087414582710401026e021808502ba026c02b8e550cca31aa04dc043010a0574083807303ce073410e832305420aec15c85d9072a0ebc23d848108fe050c6bb4043810a016404d80430d5e027c088805700a206f46318d0d073608ac1d7834708f6202437e828503c6056e12381cc82230214021809f013601640398457024202a402b804b18c6393465486630a460b546aa88b51429027e357864300e6062c0f381cd043a02942ec83470646092c1ca83af08f62024339830504fe0a1400581ad035603f2021c09b010a0164021805711a6199463140438136021402c818b00a2015c02588d31c163434654847f0085026e04283630136062c0f08b5f013e1f34088409f8966199402b809f18d904460d881790cc6015c0888e5681370d8c0428b5f02b61f3404d81610cca015c62e416180ae383a04dc1610cca0bbc04d416182c2015c112417980ae31a20adc36316be0214259801f043a0a2c138809b0f9a058204dc4b30f4a208c04d80571c25026e02b826b17f62ffc04d40f788a213fc1dc409b8ece1e5c3c581b70372026c12d8237051a0a3c1638610808702fc00484b316a21f7c5b0881907a20e54747851b155e010a04dc15b04b9021604280f706c2086c25a829104e205e404d805900ae21e4726409b88ae041c25a829104e20144039836704c6026c02b8d1682f3086c07b8361010a041c039845706ce05e404d805900ae012c469800719521f740098e0a82f30a44028836100e6015c02580071a2631f423f87dd002605e210dc051010a23dc042810701ee01cc22b83670436026e152874b019a107c2f0838f07560eb427185a50afa16241e4809b00d2101207bc5ad044612d4148827104ca03dc131c36304c50996111807300ae012c71f8ca70b6a03340098e088447021411142638bce3c22111c0571c81080602b8e58834f0d8443c408580b202140d383611dfd07e6001837c834f02140b1826082f322843c5805106b1058e2f383631da90216042816300ae39320b1c4570bca244c07b416180ae395a07bc0571c85039e1688e42810b0b5429181a701ce03dc357864305aa148c5b482ed103a208c12f887b0f16021412e86e30516133436040f788f603da073c45701520b54291807302c6132c46d88c101ce11ec240847f184a309c6b8828702c205e402e8011020624641be81211c92097c43d8e1b1372251411186c281cf0b545b4805110461e2c12e828b1626039a0b1ce7502c611fc176825f04da359c072c1e101c9069e0d381df86c61f320d3c5e5034e1074056838f07261a6434a81cf0b9e189a0d3c457034e078440187f105da014412f8d2701ca09b466941a7834e0b545b4805110461e2c12e828b162634041778d26834f11fc40341639c2a0bbc73a4161809632fa07bc6430ce6202412f86e304b619ac36140cd86c6001a04fca5504e10216321808480e7033403983030402375a039c1a701ee033404f8073000a00042e48941019e12041ae841b0bc609946e040f7860603341318303019a027c0fc8269090203dc6f28073034e37ac20d839d104621946f3845d101e1a0432c8de881ef0c0c066816101ee375a0b0c16303be033c03981610bce0014000826584ca1f520b1c0730bce03340028ed502c609ec2e48dc082c7077c24080730bce033418181631b7909ee03985e703be12040b1c41b02c5077e18180cd013e07e400280730bce3b5414a40cd83be033446a41df83be01cc2f383cf019a0a24028827a862f12c45b0427b8b9209ea0efc09f019a077c144c303019a229a13dc0051dfe108469041df800a01cc2f38ed50b922522066c0730bc6033206ec5c91c950336000800500e6077c0678457019a0374132c37d03c221dc1a681c51e120a0a06ec26501ba24b2132c057000a01cc2f38ed504ca0374133c5c91c21099606e83031139098602b8e3883531fb448240dd83be06a4134848101ba1cb20d4c5bb03be01cc2f381a883bf01cc2f181df0b92098404f800500e63b5402c894284c3077c2e48261013e01cc132800500023b543ea837d018e2e12132c0051daa24fa130c1df0b9201cc0028f09013e01cc133826505a211fc1308e8c84cf001476a87fa84cb001476a828883bf0c0c04f81de8487208c3fa847f04f5077e02b8d95018e354a07bc073000a17245af8dde813f077c07b809f0403069c18b41df81ee17240d3809f020e01cc00281df10f2099c6ff40f78606027c6eb8303013e069c07b82651b7903de07b8072834f001477f807282c301cc0028b5e81ef049c04f83031bd616d46f4409f80e6178c07b847f013e01cc0b080051daa3c242e48e6c82c3015c00280731daa027c0ae80f708fe3c2472a415d89660a440d3816102ba1b8445e41a789661aa423040f780ae) (ReplayFast.packedGroup 6 0xba41a584190e31059618382ff060a297c1888309132a054439481a306920ba41a584ed02de1e0c60383d51d7612740b982330e4601745308435086610bc4778a6d14c603140b286010aca1b4a24ec34b05d20d2418283070612265417f8a5f02a20c440b787850ede13b419f85510a96299c535810f0b4e1424282894714c2042c1c184c30cf219f453886cb0cc1043e1838305061226542a58a6b0a86043c142416f89da1ca40d18193032202040458107021623bc4a380c10186017400f803914c210c41c183a10ffa200475d873d02de154406789d114cd10660d18891112e3aec3c4884502e6064c21a805d01021272087c30705fe0c1452f8311061226540a882e9069615f42c08a6914e219f438d8891112e3aec3c48193032202040458107021e042c4778a5d128e03042a2805d019e05ba124c5670b1615fc2c28a7114d629a435f867d0e2d00760c887831d76301c39481a3003a05cc06784a504921c8c27b84fb14c2251c1b8814d14c600e403188ee849310c42178a6106e2298a0e4c6670ced035e083830705fe0c1452f831103221e0c75d83d5180e16dc21685b1061226540d182e90aaa00740b980cf00c623bc22a8453089229b45308a650e5608cc3918a6909ee13e453789470cce0b0c26c84a681a705440ac89df14d6160c0cd40a785d21e0c75d817300ba0f546038307060a035c23d80d1019e0d241a580a7029a00e453084f10342168c3958a6d08aa034c2b28601083210120d0c307060a10b421b843d14c629b40b2c5650c02258420240a78b6e143c2868503018a29bc5308a69006e1ca45268233055e29942d9824904622962044ca5f062205440d0834905d20d2c0c88193020e02040a4814502ca019c2db84e70a1a29bc5348a610e52043c52e808911de00dc0608a4d00ba0abc0b9877904fa1dfc776833d04661aac1188a650cfa29643128a7081131ca452f831102a206841748089087e296439a8ebb02e6029c2ed82af0392293224fc4370e6a3aec0b9805d00c6127606088ee81a7034406b8a630f06301c75d817300ba031401c837914c210dc1b484f1176e1c8a068c0d1128e034c53340d181ae03444a540ed834210d4045857901d911f62c78198806b00d476540e3822e038a237c44b0509119e2b0870906e2112c14284cf0ca10b0e28782c30ced1186342871685a315c416841a5834a13ec422445f84361564231844d079614da22ec575021e0072220c68f0a02161c4b2441b8882106a20ec45d083a38f40fe8ca688bb385c65081f71c1110760fa81f31971106623d839510a90fbe2218ef886eb042c09e43378c7a3cfa10ac337042a0adc1ba42e78bca0fac173433988920cca177c41905090aa66b882691cd10a4e64b847f1939060e2b5842f05dd02560618183012602544ee418393c6024452d40f9846a03e209ac4e70b4e16dc0d284ad026a03440698a6b14be299c5308a6d0ad20564283872b0b461cec537877f1e5a3bb43ad82b102e601bc02e83ef027a12ec1d0413589ce16dc0c182a9003e04d4544841d0e56030c062805d0f8215d42b889e501262a1a09ac01f09ce16dc0d28569026a1ecc2d1805d0efe0314075829311e104d609a872b14f22a340ac850701fe2dca154c4e7034a11742b482a90b461cac19c8a7902b2046a154c77f1e5a03ac09f82a914bd117627385a7034a29dc5358a7f15120aa4395811b027e05443b68f2d15d21cfc119819b150e020404988fb0837090405d418389ce069439482b1083604fc7a9876b10e61cec2b48a7f00de12dc0c1441b8e521a9c25684e70b4e16dc00f83ef00ba1f043d985750ae2279420e8a870126030a1f7c1a5003e03141f7841b083a152c2b4845d0e521cd475d845f01a2298401188ee88bf01ac083810b02e20664574445d9506008c47f441d94fe008c47d441b88362a0422088f28837008c21e88fc87df29f401188f8801b032400c849900190b9678d84d705ca0fba208c29f09ba0e4c1c881d1039e174431286a282d719242f1816a835b16141bd844303590fbe23a860708f10eae1b283aa85bf0dec1f782de801b003423a440b916e171a100c2fb0231003600682008063003401841ad801a06b21b7c00d06dd0cbe006832e849700341254223801a088a146c00d0519086e006821a854b003415241f9801a07e20bcc00d02f10fc600683f086fb00341be43f9801a1452102c00d04090fa600685c487bf00345b143d7801a245a126c00d04990b9e0068a8e85cb003417342df801a0b9211fc00d047d03d600680f4856f003416f4287801a3c62142c00d050d04660068284808b08740228119056e038a096c12d056e05321b9c00106e50eb631e860a87571934768400b8016001a1cec5e10c1d020e135852e801b020c006439784d20f5a1bac3e906f50dce1ba8476869b11fc2e5407180e23b321a2c1e103950b7623385c6801b0d341a282dd00190dbe24e849f050d0d6e3ac88d6866b0cd40a443598c722ce412e8656866b140c28484748667094406241bb837619d2197c4fd0ac60a1a181c5770e4a090477242fd86f61292177c3bd0a8e1cd43aa852a85a30e0c20842cf877a14aa163c119000d097624a825c851f0adc14742a585660b3a14dc6f90bbe246c36c85810ab214e214ac22d05350a3e2818f3c851b15642c082868513)) (q (ReplayFast.packedGroup 6 0x159c2d281a30eea1dfc01c8ee10076277c0458a65050e16145388a690e4a13ac2d1402194be265406385a70ace007c01189471d92053408380cf02e21dd47708c070076277c1888190803b0ba4182830705fe297c1848995007a00744778021050a031c035805f02e501ae52f8995050a031c2b387751dc2301c3a980390076277c188808b0322299407a82870afe29a45388a6b0d7e1c5c25a85288077159c2c1858f14d629c4189810e80731dd43a98c071dc21dfc52f8995018e159c0d1829314d2040c4ef85830b1e16345358a7114ca1c9418986bf0e2e10d429484af0b4500861828307003a23bc01e8309132a0bfc52f82e9067e169c273850b09fe14341e08a6f14d2251c15880390102008439b813f00ba018c3b68a630e7e106c53686010766101201cc0d302e21de43b5813b01d2041c0ce89de80430c14183850d128e142c53782b10e5213fc5348309132a0f0427385a703460bfc52f82e9067e02040108063015e02c4531803902e203ac0a88a6b13be0664083806b0ae215cc5328a710d9609ea01cc77904fa3aec3b5833d0e6a03a4187857113be296404b8a64804314344a38021149a0f040ba877b0e7e02ac2e78a6c803b0c241838305132a068c17f8a5f11620ba41a5833f0072251c00e85a709ce142c27f83c114de29a439482b10076007c06280c300ba05d43bc827d0ed603a44ef809114b20c3c07c833d14da08c42e78a4c80770ac4394811b0e6e054402e80d313be03140488199007629640838a4d061e08c4059401d860a0c1c4588039128e00f4184899505fe0ba41a58285003a06040628081003e00ec52682ad020a033c03e80d0820b297c4ca80c7023605c4277877514d2301c14940c782a205644ef858314d501f6183830506960074062803b149a060401e88b10072251c063810500fa12aa082c305055a00f4142856706120c1c4ca81a30c9e1c0c333849714de101439484fb14c61ab44398845085e10a453240c7807a129403ec3710209007601e8285060a0c1c4588039128e017400e801f007602fc52682ad060e0c141748309132a10e453382ff14be0cfc06981730eea1de47708c070ed601f44ef8589032e29a408384ef027901f62b3830705fe0c1452f83110322042c0b78a68803b00f41428305060e22c401c830905fe0d24174834b0186007403e8081050a265445880070e1e01a41dc82e314c616242be84cf0526054c25287831d76092203ec03d050a0074040805d0ace0c1418389470612265417f8a5f05d2000403e80c714ce034427a81750eea1de46038769052629a4171836707ee1234244864f08b218d453586cb0b0629c44ef831302a2064a171c8c907710a4e2b38a5f0b1215f44ef815302070c440c940c788ce2324384401d8ace0c1c1828309069203fc008807d0e12136c21281c914ca0e4c537801d0b12277a01cc3490696143401c8ecb018a05340638a14807b0c241838305132a0bfc52f834905d20d2c2d785650ac61c14383855d14c629ac0ac82490ef21dec3b5873f06ea00f408180391d9603140a680c70fa5040e52f899514d605645338a6301fe251c08180c5018601f400a8d3b0772350c1e98d3f083e0f22081c01f00760b8c526403d932a298c1ba8a5f14d6056403d88ef00c610ec01e80ff191900f652f899514d60564533803d1d960534063810300320ee464f829309ae11ca01ec01f007a02f411e8a4c86eb033c068814d02ae007c01c8a4d11de018c21d823d017909260b9817100c6033c06888ef00720532053c165060e0c1406b801d14ca0bfc52f8311061226540a881a305d21e0c3c48ebb112e05cc0b8824906ea29841e082850aca158c5318a6700c6029c47743c18a0a1434068437585d2059418382ff060a297c184899502a21e0c75d817300ba0f5406b801d14ca1ca40d1834b09ee168c21f8437087a23bc5318a6d01821594300842108010596183830501ae007453282ff14be0c44184899502a222c41a585430b3615442aa854b14ce298c535857f0782086c1428a690a1214144a38a6102160ac40c887850ed60dd400f802311de0314034800708d214dc36786cd0b8d035e18382ff060a297c1888309132a054406b855514c6113c226844311de29b4532808b03261bac3c340d7885a0c1c17f830514be0c244ca81510e52068c1a482e901da05943c18c071d761c8c0b884f709da13ec0678a6114d2251c225806701ae298a0b2c42d0b62297c18881510e52068c0c981651d761cd427b84ed14c229a407a845314ca022c477416594be0c440a8819305d201240b940ed94be054439481a305d2299c27987350b463aec1ea8171019e0224068401d860e0bfc1828a5f06220c244ca81510e52068c174834b02ca29a4076801d0eea3aec7708c070326020404588ef0186007c0b78a6709e60f6439a8947086200e4530416f860e0bfc1828a5f0622086c1978a6b0b0e29c4087c6bf0e3103b6182830702ca29a418489950aa2043c27e8a66803b0c14183816514d20bfc52f8311061226540a8872903460d241748171019e007453380d109e6019c0448107014e03b4477401d860a0c1c0b28a6905fe297c1888309132a0544394834905d2158c10d84fd065e29ac2c38a7102de13ec4a38067020e134c00e416f860e0bfc1828a5f0d7e0c44184899502a2) (ReplayFast.packedGroup 6 0xc1c1828309132a152c53585810d96198433c855114ce1674458806f15c221c411a8a9d14b218cc31085e905c2146200ec307060a00740138a6d004200ec016855d050a00dc2738307060a298421e8309132a068c19f85e90dfe063c31986b10a02216c3308a69108a15cc5384037860a0c1c00e80210076009c016855d050a139c5308a6d087a0c244ca81a305fe297c19f803714e20c4c2e986b30a0218d453486b70ae620da01cc3130ae619f4788402d805a0c1c1828a6b00720c1c182801d14c2009c536843d004200ec184899505fe297c1a482e906960a142b2856314c6299c1b484f1007a29c43128a59008e216c13e879901d60e8c06780d1003e053201cc30705fe0c14184802d080e0074013802100760ba41a5833f007201ac28785d280d7299c2738a5f132a29ac0ac8a6114da10f40d1894701a204d40758a690ef63aec2808a9d0e6a29bc5b580470ade0f64477801f012900e61838305003a29840138a6d087a0084184899505fe0ba41a5833f065e01f2016c307060a0074530802714da10f4010803b0612265417f8a5f11620ba41a5833f14ca01ac01c8a6b005a158c197828500fb29a42848135128d00e62ae8039050901ae19f86ff066e2ae40c786890cc100e62ae80370c4e178c2e986b30c6900de2ae86cb0cc2063431a402d94ce13c421e81a302b215ac42285a310b61dfc36a8b6b01d605cc52688ef01a2017401b8332804f008401d8307060a00745308309132a068c17f8a5f11620d2419f802714de13dc0168a710c26186c30c8a5914ca10c401c806b00fa29a40458a6b0ad603b42d189df0efe03ac06780d100cf047c033408b8aba1b2c33081bf0c6901f621883830ae21cec391875b1d660e84168801f01020234049406b860e0c145338a6514c20bfc52f88b1067e1bfc300866114c60ddc2e383690d2a29a41c683831cb600fe73782d31c5d00e61838305005a29c42b18307060a22c4309861b0c32080c17088250c6900b61838305004e29bc01082ff14be0c4c01c8285005a0cbc2848a69128e15cc33e8ebf109200fa016c307060a01ac531802100720a1401682ff14be0c4c00e8a61004e29bc27b803b061226540d188b106920cfc03e8a690a2215cc33e8f111d7e10c421f889314ca23bc77686ab054e0abc52e8a4d006e0ce41508069058d01f6183830514ce180417f8a5f06260c244ca834905d20cfc281894701a201f433f8a5d0116277c0a8857b014e0f640c9801f00460204049c2ab11dd022e09482a080fb0c4c01f886910d63b8475d871b01d605d45328a6b00ba0fba035c02100720a140168307060a009c537801d14c20c244ca83d100d615ec2b989df14d20cbc2818a6701a203fc1b4819f14ba19fc1bb8d6480d70c1c182801d14c210dc01082ff14be0c4c0138a6f09ee00ec184899503461c8c7708ebf0cfa19fc5348a5d065e03b40cf89de807b10dc0d181590d7e060c2b6849f14ca168c040877f07aa040c0b989df00c6024c4774039860e0bfc1828a5f06260074530802714de13dc010803b061226540d185650aba298c53584370d7e15b441b402d860e0c1400e8a61004e29bc27b8021061226540d182ff14be19e401c82850aca158c2ae802c80731c4c0138021003a0c1401c892b0c860cbc34e40398b5e19e418382ff060a297c189871314de063c31a86b71de61c54281889302aa251a013c02100760c1c182801d14c222c42e68a4d007229c401e85c70bf218542f18a6500d6009c38286b3050901ae2bb830705fe0c1452f831300420c244ca86790d621abc38d82850a3222442b28a6b0eaa298c0ac86bf059d00f618383051162008401c8a710b9a293401d801d14c20c244ca81a305fe297c32e80270cf21ac4345828514d215942b1855d09d600b65318a6714d610dc11c4027860e0bfc1828a5f06260c244ca81a306920ba44208677058629a42738507128e03442b98a67004e0ab40168439027e23bc02e876b02d2068439d4039867e00e201dc305060e22c419f872b0e4a1ca45368a7114de00e601c86b10cc21b1c36485c680730cfc14287010cc2184c34485c680430c1418382ff14be0c244ca80c70b4e159c2d2801d14c2068c174802111de00e44ef83110076226401e806b0b4610c453282870afe29c40878a6a80d70c1418382ff14be0c244ca80c70b4e1694530872514e20a1c2c38a6514d20e0c1c68bba807b169c2b3830705fe0c1452f834909e213dc2758a6714de29a40e4857d0b0e19e45358a710d7e1c5a01dc2e906961dfc1ea81730206017404080c08073031c0d185830b1e16342c48a6b14e2299453486bf0e4a0c4c11987ab0efe0b6c026817280430c1418382ff14be0c244ca80c70ace007453081a306920ba421f80210072251c27c803b13be163c2c6858914e229945348725070620ba01dc5a70ace1694188803b01162994143858514e229a4392810b157500ee0c98787180e1cfc391833b017500e61748309060e0c144ca82ff14be031c00e8a61007205c40678349004210fc2b381a3007a277c044803b0f0e029c39f8a6f083602ec536823d0b9a293201ec5a70ace160c2c7858903fe29ac5388a6914ba1afc392831309d61f84230403b887e169c2b385a50346022c0448a65180e0a1c2c28a7114d21c942758722807310fc52f89950b4e)))) (q (q (ReplayFast.packedGroup 6 0x96375877a804300742db8309060e0c144ca81a305fe297c1a482e9004229b42288455089a29844778a63004a168427b84eb09f229bc53489470cce07240c385cd04aa297452680cf061a08f4151862c804b0c241838305132a00740108a6d089a298c2aa844714ca1154477845114c216a421681a305d200e406780df0ef61dfc39f80250b4608cc2bb856b14d229c453586cb0c26117a012c309060e0c144ca801d004229b42268a6308aa23bc031845114c210b4394833b14de02f42e68025149900e61848307060a265400e802114da1134531855508aa23bc031844714ca01ec2288a610b6e10b42d881a305fe297c1a482e9067e00dc01a8813007220141b3839f04420f741c18a6b081229a42d184631612003c17e4039867e0ba4182830705fe297c1848995003a10b40108a6d08aa23bc2268a6300c615541a485b708a2298401b8035088e29942d881a3021a12943338a6f0e52168c119856b14d2118c53540358efe2c040b980b7005b02040694021803a16dc2168309060e0c144ca81a305fe297c1a4872b004229ac2a5802d089e112c22188ef14c229942b5803514d208cc27583830efe1cec075875b019e0e8401bc01f004605344a34035860e0c140108a6b003a00b42218a650ad6112c530844f11de0c244ca854b0e5610b40d1803514de13dc422885b16d500d618382ff060a297c1848995004229ac01a80eb019e0074016844314ca15ac22788ef0a961cac2db842d0b62068c458834905d20cfc33381c90882129c33c868b14e2119426c8313066a0c0c7888139128d00d61838305004229ac00e802d088629942b5844b14c20c244ca854b0e5616dc21681a305fe297c4588349067e1dd475d8ee10e6a13dc53781c9088219e406a8a70805b0c1c17f830514be0c244ca802114d605642a5801d085a0ba419f8a63005a15a42b5856f14d229944ef8449088a23bc5308063048205cc573877b01021cfc0ca80bd0046251a016c307060a298c17f8a5f061226540108a6b02b2152c395801d085a068c1a482e9006a29bc06b89df006e00b44778063007205cc7778a68805b0d24182830705fe297c1848995003a10b42db872b004229ac06b89df006e00b453881590a9616c40d188b108a611245308a6509ee0ef4422872310b61d4c0b0852714b2115c31082e1094d00e639581a300c605cc5738ebb01021cd41a084fb128d00de2a581a31162033c0758ebb0e6a13ec4a380e31e9900d6183830514c600b453882ff14be0c244ca802114d605642a5872b003a16dc21685b1034622c41a482e9067e199c0e484410d221a245348a5d061a00d406780eb08ba3aec4ef873509d613bc53089470762038c23c84a2806b16dc2d884a7095611e41d8800106f500b618382ff060a297c1848995004229ac0ac854b003a16dc2d8834906261afc2b6802d14de199c0e486790e2e224475d875501d614a40678457094d00b62b6830705fe0c1452f86bf06260c244ca854b0e56007421681a306920ba419f80d713be00b40678719112e21140d284ed128e019c534402d8ada1afc189854b085a068c07580351d761c5c39a86790cfe13ec52e8947023a0a82010c72b003a16dc2d88309060e0c144ca82ff14be00dc53780210d6e1bf43658a71062600b45318555007229a423184a3094e033c01d857714ca111455e403b860e0bfc1828a5f06260074184899505d2035c4ef80350e2e19e433f81eb0252297201ac555085a068c44888971d76211406f84f711de114c530402d885a113c22188ef14ca09042bb816c80430c1c182803714de00742d4842d0b620cfc01a844f0896110c4778a6114ca090427b80210c6a17a41f186370a6e214422b8463105a29a41c18571097a19e433e866114e100861838305003a00d42218a6508962984227803714de16dc2d485b105fe0c241a48703007614dc24d849708c60ffc534803d00ea00242b8814d128e00840168a7080770c1c182803511620f141704035860e0c1401b8a6f003a16a42d88309132a22c41a4833f14c6155401d803d08c614dc0238a7100d6164c27b84fb01ae29844a389df01c6047c01a800680d70eec2318309060e0c144ca8a630aaa1cac00e85b70b5210b40d1806b09be0e042098a650aee1032035c30705fe0c1452f83130612265453185550e56007421681a30cf201ac1e38a650aee3c42035c307060a22c417040478f9a198201ec307060a29bc00e85a90b6222c419f8a69007229c433081bf0bca14f201cc4ed0e5600742168309060e0c144ca81a305fe00e452f403b860e18c400e85b1007a18d201bc631003a16c418283071162199c01b8635007600f62ee860c807716a42d883e30bfa0b7429b4037869200742db81c9060e0c144588046804f110c532401d860a0c1c184899505fe297c4588349003a16442ce85510aaa152c5338a6314d6009c5388313006e29bc2838667039219e401e8a6d1d7e225454e86330bd200ea023c6cf1da900f6300803b9dfe146201bc30705fe0c140138a710612265400e854b14d61544533821b0b22150c0b289df0b060a142828509128e00b61588a6114d219f452f831300de22344344027860e0c141848995003a152c535855514c6154453388b1067e160414685050a0e14245308a6f128e008453686010c26022a010c2b1067e) (q (ReplayFast.packedGroup 6 0x60e2c089110a910606242839906d905fe00480cc82fb0d84786417b8532291a0b4c34302d105d62ee834e82e712442638470828b05840a2417180ae013464c416f8f1e1d0c585416d80b624720b4c25104c5059655a880d10c105861608b4882b30a2c0de415581fe073a0a9cb1310060a2c0e9839682a314b4142410587a6220c1b5847b072a0412091c3250245040e16986e50205052635780a50bb211441dc413d8032126477b409b8536026a09dc35f1dfd04e606582e4826b00142e34129802a06aa011c2b50045024e3258092823f1abc321866f060a24aa08ec5c70cba182206fc0df0435046e46a890a822f31dc0268ccc821f00041be40f981f207cc0fa8c86821707cc0fe8d10820f0d2c0be40d79c2a016c704409f84d60d3204dc8850c7a191437c80d70cde0afc085835f06c6177c304809f03760f7c03085d708960ff42ad86fb0642026a04fc6f90c8a19bc359810b01ae0afc37c85df0c12027c1fc820907e207642bf8106813f1be42ef86090602084c76d8343048a175c3148203088a0a1c04f86fa8217177c37c83ac820f026c48d871f0401041640485f30319040e235825a82031f9c74640ff853a0a6408c40f998f607dc68240f5987a3a8419540f38c9611e2078c50b0771034e1d380d281db0d94075c64b157103a66548cbd03ea328a071c5650bfa195a070c4ff0a02063a06fc5a90b6e138206bc64510290356000829f0d4204bc07885aa813719142ef809a81a70e440d6838e81a3032c46582e4819f005416f40c7892e191c1bb83731ded030612f8288817b006c1be40bb88460bba05bc7470ec102ce11580770231029e13a80a6816308b40e540af830a289a055c3ed0739029e0bc82790231028e32683651d89026671c80591b91025602d8057115d024e000809189aa023623c808b88ea0e4c497857f0ab22d9c142408985f60a92040c50b0ced003e007831912c20ea432f84fd0ac21614070828480fb07e42e3407b87d62d6203ac2590f42235a022c35f076a003c4b08045000d01be06d8ecc80c7211c42c83a70b0a018a035c64b08ee11d429684c70509019e14c829d0409018e00c837b1dee110c1b740478f2a06da01ec281020100ee1ed81fd0be900e60bd80fc806f0cb423e403584a60ad408c402d8e3a178c314402789260ddc01385b10b5e16941c583f506fe14cc00785c30c960f34272842b10da2c4c11780c502520262013c88f08e5009627f828480470c7c12640218c8e126c385401d860e0c1417f830906920ba452f89950346007421685b70042299c2a88025004623bc22a84530892113c5368a6114ca298c3958369004e033c0688149029a00ec00f873d10020e8a013c307060a007401188ef08a629840108a67089e298c1b4845514da1cac22482e906920bfc52f8309132a00942a885a9085a16c40d180270b461cec3bf876901d6122453584570a7214ec36783ca804f0c1c182801d004623bc2248a6508a6298422a8a6d061226540108a670aa216a421681a305fe297c458834905d20cfc2bb85710ad615e45388a6914d6277c36584410b8219845378a5d0cf20a9c186806f1d7221ac11a8ebb14b205c404880d28047008400e8305060e0c244ca82ff14be22c41a482e9067e00d40118597004e2984225844508a2298c5328a6d00c6037c2bb85710ad609043bd8a7114d229ac39f86cb088202ac2e08a6f0102297415380d3061a1ed2013c33f05d20c24182830705fe297c00e8021006a26545338551085a009c06981710ef62a740168a6d048208ea016c2e906120c1c18289950042299c2a882ff003a00d419f8a5f004e034c0b8877b0efa1de43b4834900460094223844d14ca298c2bb856b00c60da45388a6b01e6123436585e90c9e1462013c33f05d20d241848305060e0bfc52f801d004200d401185a9085a16c44ca81a3116202040138a650aee15c42b58a7114d229ac36584410b8229bc52e82a7061a00b4536844d16b214f2016c2411d71009e221844714c629b40318ae501bd008e4ca802514ce15442d4842d0b62068c458802301fe00b4536872b0f821c8c2d180631d661dfc531817101d6112c0a880d314d629844ef80810332045c08f8f0b14d20eec0138383081d00b6051899514ce15442168451089a2984531807b06d2018c3e088571681008e4ca802514ce15442db802d029a251c01b872b161e29b4011845114c100de2db842d03461f042d180630efe298c0b8844b01a62984040803702fd00b64ca8a670aa210b40d1801f007229b4395873d0b461cfc3bf841b005a05c201cc0a314ce2654228844d14c20de4531807b06d2018c648403581460cfc174834914be26540128a670aa216dc21681a3019e03440a4814d003e00e45368451088e1134530837914ca298c03d83690076018c5a080350b4500e606883490b6e033c0a6801f0292041c19f82e914be00945338551085a068c395803900c6298c225844314c2299401d87230e7a301c41688010112277c08f8a6907060e7c24084be807715c42bc8a69023e277a01cc2410e56299c2a885a9085a16c40d188b1006a02f42d1874f1d7605cc0a8815901a6277c535811f022e29a47858571082e2992012ca670aa216dc27884f509d229844a38a690896114c2288a6311de29b4012824901be0544067806713bd) (ReplayFast.packedGroup 6 0x11a02fcdf51be217246f28219116500ae250892a8043372c0fa8053024a227c679401f87360642007c0210316008405e8c5b1bc637bc00f802b005236046ec8021001e07840628df3019e017c07e8d3e80bf00ac0108a47002e0d4c6e58067012900a6325836501961cbc14f80f30d4a171c2c086d115210086010805f1bde00a46ec8dbf104209a401080691be626441f08395026501a60148def0056192c09a8021003e24443108b0280530084014805f808a378a014c0291bde007c01580f30042061432584750ab20d9c0c1810d152201a40d740299bde00841b2800a804336fc62d8dd91bde00ac325801f001e3794010800110420324065813504d2360409b80291bc6083c0a3803700fe25541c3838512a2253c311861f039a174434e4037835a02e40ae89110b0208fa014cdd91b7e09a4015800f1bca021c23d8487068e017a010c02b18b637646f7864b1b7e007c0078de508ea11ec0108d3f04d2021c6f18225091e01fc0148d81028e01d41458109006e1a92014c877053e00a2043c39b06ae2bd43fa81d30ebe1a6c04b4021805637646f7864b1b7e007c0078de5004200346f98de304d60bcc1ab402981960d940e7812f029a055c54d80b4803f021c6f7802b003e003c0f0818b02f6291c0c38029003606644378288810f37bc015800f098e007c0c581e1017a0522014c1e10baa03dc56f401f9b7e021c2568def005200ac26c864b053236046ec801f1bc601140068c5b1a7e09a43f987611dbe1d643dc88d7105211ec02fc0ef1be5007e0148dd91bde13646c0800f1bca0a6434984d1098e19e404384ad00be007c0f38b03011e37cc13587eb04b214bc11b87b90f7e1edc76f8c3d0e82044c0c082ad03ae1e743c68f5310e204fc35584870cb1023e05285d904960edc0c6811e80bf0d9c0148dd91bde13646c0800f1bca021c2568c5b0736017c6f9826b04b214bc3dc81d30ff23b7c1c48115011e200c679405f98b637bc26c8d81098e021c256800f0292074c0f180b701fe34fc24d811e8057003c0728de48053021c6ec80291be609ac41a852e8053087462d8dd9010e12b46f786470056378c24b800d039e34fc0e982690166360409b80b70fe60e543b08ef70e8e1d6400a802901b2017c64d4087810e033e1458a46810f021c6f18def033e37d426384d11b96013464d80cf07620692077c11f04fe24aa059c4d30992068c07740879b7e0a2c6ec800f1bca37bc10e802b1be617246fa84d9098e021c6f7826b001e379410e8c5b073602cc6c0821d18b607cc2a08d3e83e7032410e83471d920cc407740879bde136415e808683db07d46e540879bb237bc6df8df304d6003c6f28c5b0736021c059c47b06da1fd40f68dca810f17bc03f82bb007a0044077402b843a0d9c6ec84ad001e37946f785c91bea131c0a481d303ca00ac12f82691256126c69f402b843a316c1cd81b715ea1e3c23d87f90e86047c1c4802b0166021c679419f801e07aa045c6470196022c25c400f801e376209cc37d002603be04a8dca801f003c6df80ef1bc6006c06940ef801e36fc6f7836501de36040c581e1148e25bc1be8c5b05160c8c00b8093054234fc15c85d50952191c6f980fd84da03f2077c4d702720d541c9864b0c8e0784523896f1206024630e85d4801f37bc07784ad09ae13546c08df5052202446f183a7001e04f462d819f1a7d024626284d51bea135c6c08291099e02443238df304d614bc0cdc1d302e7200c459409186ca028c46d8ab91bee372c1428df10122258c06d825d1be504ce3fa8af081fb121c03a40ef8a9e22ca072c5c91be903163238365037e24440a485af0b4e04cc0b9409791ae3602048c6b70152036c5b28559012237d406280e5012d031635b80c501510246325809081cb036c07284d501de37d2072c25f08ea191c6f9826b04da36fc0728d3e81df316c06d8361095a135c6c08291000e372c77887b91dbe1fcc04a80111a7d031632f8319160611b431180ac812f17246f286b716ca1574054853f01b603bc62d85c91bca1adc5b285590152036c07e8d3f012e191c09c84751b0212b414881370fb5025e69f8c5b0d6e2d942ae855b0abe15642d280a90a7e036c6f986e503e604dc4ab8d8100fe0a540628f1b12de025c0cd40fd8d6e2d942af855901fa005c6df82f71b9507ce4b5896d07b6121c64d87c51a7d03be2e48de516ca157c1b0886d0bd20584764814d052a04640038ead01de00440908217061507ae2e48de480d7124403540258afa00920eec05319c5076e66e80511af507660288d068393192c23b822301e5065e2c58196818b135c06580c480d7192c035853108ed06f616a825a82671b4429e412d802a0852013c52d004e0f22062c12d026501a614285010a0e1eba017c251089e01a401780c481cf039c71085bf1b91039e0de80e705ae39920decdd705a637b20ddc499019211ca0d6c4970c8e11c205ac48f016a11ca073c2d501cd06ae00980cc834b068414241a3802a125c45d81a108de3bda0d0c49307e902de3f980b71615067e3f982690ec506763238ab88333192c00641978d2e0c9a0a8c53102a1042e02982d881f303e463e810b19fd06560ed81dd0231064e0c382b901020e420c8c47f062d063624a8284830b192c23a847906ca06fc48886af0922184c14683b70ba5))) (q (q (ReplayFast.packedGroup 6 0x2a6083802f001a03340548121017e285408980e30219044e1df8e50821b389472282d50a4a22d2083c02f001a048405480cd020e148c05f8a15116a0b5446a40bf80b202fa084c5c91969041e017810703123752083c02f0165041602d8d9481b3040406c8910820308ac0318347023e0462066c781005e0334080802f019a039471c80d71aa63884721851f020a38bc38781d4820b09a40d441019c76016c73940ff80b63852066c02f001a0334072879a819b00bc07f800d01ca0404589880312720a2c0e980cd0966062413888d48203384c7028b1312720a2c1788d8c81ff00bc072800d01fb016406e40e5805e038a06acd55072e388a066cd91072e34ba056c5c91ae500be01780cc813b02b46f3402f884208bc5ac809d005e073201cc365078500ce26c829f0d3600e4019812e8073192c26c80d50e5d009e30e81cc8033126401380c90032011407e820f1d56039401c40fd803204f410783b1004e0a140a884d3037503ee241832880d717940a181c900d60542071c05b01c503de02d885c80bf1e0402f40f5802e0df2079c04d198103be0248053192903960b08ec881c7015c007405f80be1ad4006831d0d6a07ea070c0491951037e32585c6812701346614091809e015402d8c7c80bf07841be809301be073429f88771e36017c33b809081bf0df40098a4703c2073419182a106920acc15c81c102963c1a012c0590049009e1f3802681b70d9479740d988c6037a068c3bb0175031e028800c818b013465b40c38e3a04aa05fc057009632a205dc059001902e61358100816f07d46b740b380ae0032058c0551c61026e02480551951025e02d8e20811f1c7432485e302d61b642ae8682811b1724735408b8c8a026a043c049195501d60268c7880df093c08380c280db012c02b805118f900de00880cc805700541f58acd079a0adc1bd4025809e016c64a400d801e016c0078075120e01b4037802b1af637540588dc91b8a00342598aa500aa208c675878b16260a2c41e82591ba209a40438d36801b3734325800f001a00943a68037063901d6015813b00dd01b6037800f12720c7201dc5e3107d00ae0078839007600ac037800f00da1bb41158073009e016c4618c951baa023c0b38011012e11ec00386af100621b41f4406d801e00ac483806f0dda01cc1158b13127208bc401828b0532074c027805b04c605a464a8dc5017e04641fc852f072e05d412f8d37005e01b407d403b807601bc015800f063a19241c084570456178c38e8b13127208bc401802d0c5e173401a8429035e18ec29c86d705fe05aa037c03b001e17244844063844e219a01dc00f114a003c3c0831c8057022c0078839014600ac007803b0c960d94474887500b637543e3826907c21fd442688651572373c082826f1ba100ee0078365120e013c02d831d192a3714003801102a634da01bcb1302b2200a014c4d9005100ae015800f00ea2422015c00f10fe003c484800f1072018c48380b7001e00ac43a805b1baa373c6e886e504d602cc01d8487192a00dc008806e8057003c02d887511b6191c29f8dcf0056036c148808d099e0a1424a825d0aba19d412f852f0caa0c7205bc00f04320c72031c00f1212018c03ac00f0b922292031c907001e069c0458839075621d403a826b07ca30f403188c2816b0d940ce40b39106218c32d40b1874e1ffc18e40ad8de234f2043c35f037e1f2c250811f01c6202201bcd491a8a34e469b89631a850096325883f092e021c08f880907660ec407180370a66157401240979b9e0be46e8408f9b9e34dc2408166811721fc0074087892e031c05c83770afa099203ac05b1ba101a61018b290255018e1e9836b113e0c7202fc4d7011500ae6e68d7b09ae0342010c12b032e080a007c139001e00841af8dbf005637cc02f8df11dfe37dc6ec89631b95017e6df8021001e00ac6f9835f15723764135807505161a3429781d30295011e1ad8818805736fc010800f008e37c46ec87e31bee372c37882f71a7e097c015404786be0b32007cdbf008e37d401081eb1be6003c42383a700c612b469f816503a6073c0c985d8808f37d40f580211b7e018c0698d3f002a326c0238df103fa01d414587e91bb1011e42c83a7108e0d7c2ee863d031e038408e83f3017500866df8de30042011c6f8805f1be601a46c0829f00e901a60438de5001e12cc0d98dd880bf378c02f8de5011e190c0238df1001e1abc04b81e503c601a43cb835d08f6047c056405f9bc6023c02386431be2003c03984110d5e132c1a38dd900be079c0f18ec9015a047c23d86050f2a06dc3fb86f304be326c0bb8d3e815b03fc08c82eb03a1023e0e9808f1bca025e34d8d81001e029435785d9072a0ebc23d8481023e24ac69f82770c8203fc0588118811f074c02fc1cd0c86029430b80ac808f003c02f81d3011e37cc0238de503ce316c1a6826b1bb1011e00780471bb1023e02f808f0d5e079c0f281e3059a177431e818f0b2a0fa408c87090e061822047c64306c22ae202fc00f0d36360402f8df308fe021c6f283af072a0b22043c00f01ea1e543df84c11bb1017e31e80a4804336fc0078df500be021c6f985c91bca05cc0e98020810f37d40cd81eb06c221e46fb8dd900d21e4c3de807505163bc46e54075962622ca034c1ed0369011e23f826b0c0a) (ReplayFast.packedGroup 6 0x1060f4815b0c820102021c053008501ce029807280eb014c66940478906011c3a8407380ae01d2038c6b51aa501be2f2836501bd01b600b82790416071a01ac2c90102052a00ec1db00a6007200cc03500a6006201ac035194900ee01d806c804b18f4421400f817e0094007406d81220384686405980b60312010c059004100ce065803280cb01ec038403b80a600ea02cc05101dd011602c81fa805300a4005402d805a002a01bc1b100150016002800a804301b4675401d80ae336a00ac5c9003900460298094801700440058cff0016042a008c6dd001700841d28021008a00dc1b280110c96002c2f085c68017005401080370022192c2f2813502fe03e4032800b022d019633d87e88023008400885c90bf63452022c31b0019010e0268c76806f008401b80150086020c6768065084d010e0228021002a01bc006831500220054010804500de003402180e30b92337436d8d1480df116c039817f00de01d4675406f80e601960bf806c808b008401b8652808302042eb403d80a61c82010c0c7007a0054008805100a61794010817f026a192c139403d818e1c3400a803700a601440108dc700e605fa01bc045002900ae0298086804301b4077401f8452008403b401d809a322a00cc04d1901005600c8015003a014c676401d80ae006600a8dc503b200560088037002a33ac006801919ea007c0068cf9003a33f44b1804d19ee31e42f083ed008218f40ba86090422019200ec5e70c9a14d400e83ab19ed007667c826b0bd207d44a282c50dbe172400e808f19f50066675801919f2007e1b185c90f9a33ea00cc04d18f2006467e82d312c63a3467b878b0bc204b41218cee803317240b18cfa802b00dc00a80e3063a343200ac015006e004402b85c903be345200ac057002200dc00f8c451a2609ac00a8d090146345c0de87bf00da30f4334808d199900560518d1705aa02e403681f1002a0fac00c807902520684229806e803f015c6878c451a2609ac0158d090086007c1a68cdd01523452015c26b0056345c176847b1d5601b2015c5e7009600ac63e4037818e014c049803d00a231640498011010a371c6e8845704d60f8407787f50cd234dc3e38036810b17942e480851ba5024e02886f50022024c02880531b8e31641b180971af617942e48dd30d3606fc0e9809f1ba1025e03986631a6e00dc0774095809232b2049c0510bca00ac07740858c9620fa005c36500150046008811100221ad445f4011802202141658d0a811b032401b4085802222a2038c5e5005500f62f280da801703240054011802200f403886b500b63472038c053007b0044683803d0023004435a80e28077016c3a2401180221ad401d40118d6a021402a805f019a03843778d5500be004403840858d6a02c435a80d3002a026a041cd1f00e6346201ec6b5115500ee0688d0c806b0124684402981a200d401480231c4500d6014802301ed00a6016800500520d9477f4029800a00d401480c91626200c011828b03a6003402c80e301a900a601180bb000a00b401a80290076200c0e98b130516008c29780d504d6392424d81008077200c0e98b130516008c0028365009a3bc43db8e8f00b600ec50a80ed072e02dc0da403b836e06d413580e9016a32fa014c22f160600140168035010a00a440181d300460d9401d8e4d18da023471b80830736285401e8d5c811b008c726870f010500ee002802d006a0214014880303a6008c1b2803b011a285402d8c751ce235d41cd803c811b016c049403b8046016c01d40298046122c0144085806600e2041c04f195d00a60148db4807b05bc379403b8e1e024a01ac0230176008c338402d81a200b2017c0dd1c7100b6002805f08ae2c4c401828b03a6008c016802f072e00d441080c9015a098201ac02d0046200c0e98b13051600141b28397006a172401d4035806a392a01dc00500be098400640359ae62854079402f811a397a016c023000a017c0428e148047028401740058f02008c04c80a1005a001404b8e5e800b00d402c80051dfe0284046403581420032016c023013200b440181d316260a2c09380a101ae003402c80831ce900b604c80a1005a001477f80fd04e500b605080b2804700bc011803b0b79008e0178099007600b401e80230176397a011c023006a08bc05d8e5d1cd639a400f80c2806b04c438780948047200c5898023013100b601d802f0132217404b885d00b6389c0168e29006a387c1e988530b92364449c8e2a806b04ec098402d826219142f18803162608bc1158939005a1c7401a80d90dfa1b5a061cb0318dd02a60e9869a807700ec017808b8b5a003201ec22f0185008e2ef808b0df2008c1d6403b807600bc04c822f1626200c2f188810516074c0548939005a1c743178b031dfe17342148003035e0a3c0be84fd020200f4297826b0e9a016c15440a9801a0164006805701b900ee017803b045e0264095871d010a016c133403b805e03947058e0d0132178c401822f160631742e48e110c9224e4016871d007618fc2e685cf0d3a381c31d839b07a60fec2054099813202a400681070f3502663c080a90226041c04c41138152041c006821f001a2c4c145818904e212c425980591b2e24e4725410d820238fa083c0e3015302a4050c22f162610842f280a115e6048a066c0d11c89)) (q (ReplayFast.packedGroup 6 0x140f088030012000c4b7837d0026001c01d801900160f3c0158d2480170004002861d082a007a004c009001600340078d550f02180a007c00d001600243c0805b123d0036004800b0006228c6b3400b8006002435a802300ea01c2001c0010006002400281e10016003c34d804d00a60044006816d199e337c63f8d1f00ca198c68c400d80020024002800f001a005400d8016802b0004004800503c2002c001800f0d3600340088053011e007400a8d2319a2011c670401d84be09b40e2801300850056000800307360024002800f001a002c008805302be0db43fa878b019e0962008c001012a0012007c00f00021724005800503c2200c0088014801f00040488004801717240058e2b0002002c00281e10006002434d800d1a9e38946c88e290cc6011c0608e1e8017000400281e10b92002c00688031a2a01446e9400d800200140f081f9014a091c0df400b8016000400281e110061c34687400b800200140f080030b920024006800b001e007471a8e330d3609b40238d92803b000400281e10bca0e041e78415004e007a007c001000a078440180450dd90036000800503c235646ad88030d3633346978055009219946aa8c8f00ca3542001c001000a062c0f081f90b920024006800f000631ac62a88031dfe1a6c6228c6d18ae015463181df18d21d4440c80490e82310407d806118cd000e00085c9000a062c0f080031006020a001c001000600140fc8efe800700040068003000a062c0f0880300a6314a001c001001200140c581e10b92016c02680531006314400080051006310c6258003187e077c62782e7011e01e4624400f800200140c581e118ca200c0298c4c801b0004002818b03c2317c4018053188d002e00080688013000407a80048003002400680010016008c08d400b8012003c0058013003a019c1a9401d80160784007800b003a072c1168229014d0076004800f003a002c009801783c205ec473400f801e200c01c81e10051003e0078009001a0004325802518fe2bdc02a8cb2801f00240068001002d0026004800f0071005e02f8cb100920232007c009005a078440180a3001e0104010805f08ae004c0188403038a00fc0008035010e00dc1a28e651cc6398404680a701121b941928dd701ce02ba004c02d03c2200c0048031000200f41d24009805a078440180170012006200bc02f005a028c1be80170b9200ca018c295006200b4036803702f100fe114822d005a00840e18403038a3c1c0538037805a02f4016837d005a004c59a822f006e00e602f8072806f028c01785c9003200ce00780250042324c6628cc9195a01e4663402f804a042200fc1e10316007a012c04d00961724027802500de374a012c05f1c4600bc006800080430d9401080eb0059008604a8002801f191c57b800e801b00cc01c4001800200a4048800c803b01ac007400d801a008c010400d8076026400040079006179401d4001801a008c02f80070002320c02f80070002014c6534001801a0204000400d800e000402f8365001a021402c400d80be0d940428ca68003000402f80931c11001e02e805f009a0bd402f804d0092008c6854001811601340d880770116001c134805b00be0d9465b80011acd001e00380b50146017c07380a30362022c02f800d03ea39ec20e805f06ca000403e400d83721e443c987a30f7a095c0f740078116013402f808b006e06c4016822b003a0d940068cbb000e0004638814500fe35a409b8063068e04640128e7f05a60bdc336894d1cf2016c0f882ff015639d2012c05f029e01ea006c025011606c400e8365012e0a2c0e781d30136001c00081b70f2a1e4c3ae87bd00ae3a34169803f029e003201fc05f18e600fc46e8d6a8137017c02b8c98812f00dc32a852e804b022c012805f02e1022e02f808b05ea017c0d8802d006e00741b28025000e00047178c611aa609a404b88d70e921e4c32a86f2812f017c23d84870219022e0d88076803b022c00e8925012e026604a8028803b008c00e409780be022c6d58d9500460772045c08b00b601540f0880319b9022e014805f0209003e0458365010a003a04ac22f12dd022e02f80290115023602f8d1a811302241eb400180022852035c00100d5021e0008358810b00044ae4081800206aa020c351008100c60468086800f000400340258e1e00060008025010200c402f8085021e024e03b80fe810b017c42f4081804a06c4014805f00ee022a03ec057013901a605e8004806b369c02f8da280630df4014402580020df4002401f918a03c42ea4009817a00b2003c009000e0d940c580048007002c0f085dd001601a400f8025037e000c0e181c500620732012c0250016007c0428035040e055201ac1c105760a0a012c00b006a17741068141004a070200fc069006a1774005807d003e052c1648b3101020f7c0a0811880d300d41168068810b00d40058085045a024c034c1cb053a01a2042c01704ea0f7c04281c28127078400540358016177401a408f8126023c644409380160246009837c811f013468940778046002a039c17100ed00860398020811b205c14a8119052e0a540ca81ce810f002c49c802c806b01f43248034810b06541ef8826806b01f40f0864502962cc401a408380a6314203dc05b1ce901e61368487020501de653804b1b91) (ReplayFast.packedGroup 0 0x1000a078440180030d6a0df4009803a8007000400280bd0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28286 : (runProg 6 (evenMask 217) (s28286,get4 s28286 0) p28286).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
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
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  intro h5 h9 h50 h51 h57 h67 h77 h83 h85 h89 h114 h116 h119
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s28286 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3656,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1120,Z5240,Z1120,Z1120⟩,⟨Z1974,(R Z6492 u85 85),Z1974,Z1974⟩,⟨Z2774,(R Z7487 u77 77),Z2774,Z2774⟩⟩,⟨⟨Z300,Z3874,Z300,Z300⟩,⟨(R Z1355 u89 89),Z5469,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2145,Z6891,Z2145,Z2145⟩,⟨(R u51 Z3007 51),Z7801,(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z509,Z4811,Z509,Z509⟩,⟨(R u96 Z1556 96),Z5934,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2274 112),Z7086,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3194⟩,⟨⟨Z723,Z5065,Z723,Z723⟩,⟨Z1765,Z6222,Z1765,Z1765⟩,⟨(R u112 Z2430 112),(R Z7299 u77 77),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3460⟩⟩,⟨⟨⟨Z158,Z3704,Z158,Z158⟩,⟨Z1151,Z5263,Z1151,Z1151⟩,⟨(R u119 Z2019 119),Z6604,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 Z2828 119),(R (R Z7634 u85 85) u89 89),(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4148,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R Z1409 u89 89),Z5603,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2182,Z6950,Z2182,Z2182⟩,(R Z3049 u115 115)⟩,⟨⟨Z548,Z4871,Z548,Z548⟩,⟨(R u96 Z1602 96),Z6012,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2313,(R Z7126 u89 89),Z2313,Z2313⟩,Z3260⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5116,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1843 u52 52),Z6282,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u48 Z2466 48),(R Z7342 u85 85),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3517⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3760,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u32 Z1221 32),Z5306,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2050 48),(R Z6719 u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u119 (R u116 Z2873 116) 119),(R Z7658 u85 85),(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨Z403,Z4734,Z403,Z403⟩,⟨(R u96 Z1456 96),Z5712,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2212,Z7014,Z2212,Z2212⟩,(R Z3128 u57 57)⟩,⟨⟨Z593,Z4934,Z593,Z593⟩,⟨(R u96 Z1644 96),Z6063,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2347 u77 77),(R Z7195 u77 77),(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3337⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5147,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1899,(R Z6322 u77 77),Z1899,Z1899⟩,⟨(R u112 Z2487 112),(R Z7409 u77 77),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3561⟩⟩,⟨⟨⟨Z261,Z3847,Z261,Z261⟩,⟨Z1310,Z5433,Z1310,Z1310⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6820 u85 85),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2978,(R Z7700 u89 89),Z2978,Z2978⟩⟩,⟨⟨Z488,Z4773,Z488,Z488⟩,⟨(R (R Z1515 u77 77) u89 89),Z5813,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2237,Z7058,Z2237,Z2237⟩,Z3157⟩,⟨⟨(R u5 Z638 5),Z5011,(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6130,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2385 112),(R Z7241 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3422⟩,⟨⟨(R u116 (R u83 Z1019 83) 116),Z5211,(R u116 (R u83 Z1019 83) 116),(R u116 (R u83 Z1019 83) 116)⟩,⟨Z1950,(R (R Z6452 u85 85) u89 89),Z1950,Z1950⟩,⟨(R u113 Z2713 113),(R (R Z7443 u77 77) u89 89),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3666,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1137,Z5244,Z1137,Z1137⟩,⟨Z1988,(R Z6516 u89 89),Z1988,Z1988⟩,⟨(R Z2781 u114 114),(R Z7503 u85 85),(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z308,Z3878,Z308,Z308⟩,⟨Z1359,Z5499,Z1359,Z1359⟩,⟨Z2158,Z6898,Z2158,Z2158⟩,Z3026⟩,⟨⟨Z518,Z4843,Z518,Z518⟩,⟨(R u96 Z1561 96),Z5955,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2281 112),(R Z7108 u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3205⟩,⟨⟨Z737,Z5069,Z737,Z737⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6236 u77 77),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2434 112),(R Z7305 u77 77),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3465⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3712,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u119 (R u83 Z1181 83) 119),Z5267,(R u119 (R u83 Z1181 83) 119),(R u119 (R u83 Z1181 83) 119)⟩,⟨(R u119 Z2023 119),Z6620,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u119 (R Z2835 u115 115) 119),(R (R Z7640 u85 85) u89 89),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨Z357,Z4224,Z357,Z357⟩,⟨(R u32 Z1425 32),Z5649,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2186,(R Z6974 u85 85),Z2186,Z2186⟩,Z3075⟩,⟨⟨Z557,Z4903,Z557,Z557⟩,⟨(R u96 Z1606 96),Z6032,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2318,Z7145,Z2318,Z2318⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5126,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1848,(R Z6294 u77 77),Z1848,Z1848⟩,⟨(R u112 Z2474 112),(R Z7351 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3531⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z3764,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨(R u96 Z1235 96),Z5310,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2065 112),Z6738,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2930 113),(R Z7664 u85 85),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4751,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1476,Z5733,Z1476,Z1476⟩,⟨Z2219,Z7036,Z2219,Z2219⟩,Z3133⟩,⟨⟨Z614,Z4956,Z614,Z614⟩,⟨(R u96 Z1648 96),Z6076,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2351 48),(R Z7201 u77 77),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3352⟩,⟨⟨(R u83 Z967 83),Z5178,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R Z1919 u69 69),(R Z6340 u77 77),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R (R Z7425 u77 77) u85 85),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3569⟩⟩,⟨⟨⟨Z286,Z3858,Z286,Z286⟩,⟨Z1315,Z5437,Z1315,Z1315⟩,⟨Z2116,(R Z6826 u85 85),Z2116,Z2116⟩,⟨Z2985,(R Z7709 u89 89),Z2985,Z2985⟩⟩,⟨⟨Z495,Z4780,Z495,Z495⟩,⟨Z1519,Z5837,Z1519,Z1519⟩,⟨(R u48 Z2243 48),(R Z7068 u77 77),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3166⟩,⟨⟨Z678,Z5016,Z678,Z678⟩,⟨Z1723,Z6152,Z1723,Z1723⟩,⟨(R u48 Z2402 48),Z7262,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3433⟩,⟨⟨(R u116 Z1028 116),Z5222,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1956,(R Z6460 u85 85),Z1956,Z1956⟩,⟨Z2734,(R Z7458 u77 77),Z2734,Z2734⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3677,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1141,Z5253,Z1141,Z1141⟩,⟨(R Z2002 u55 55),(R Z6532 u89 89),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R Z2786 u114 114),(R Z7510 u85 85),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z334,Z3882,Z334,Z334⟩,⟨Z1376,Z5508,Z1376,Z1376⟩,⟨Z2165,Z6907,Z2165,Z2165⟩,Z3032⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4854,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1575 32),Z5964,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2292,(R Z7113 u85 85),Z2292,Z2292⟩,Z3210⟩,⟨⟨Z747,Z5078,Z747,Z747⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z6248 u85 85),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2456 48),(R (R Z7332 u85 85) u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3491⟩⟩,⟨⟨⟨Z180,Z3722,Z180,Z180⟩,⟨(R u32 Z1206 32),Z5288,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2035 48),Z6648,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2840,(R Z7644 u85 85),Z2840,Z2840⟩⟩,⟨⟨Z366,Z4320,Z366,Z366⟩,⟨(R u32 Z1432 32),Z5671,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2203,(R Z6983 u89 89),Z2203,Z2203⟩,(R u116 Z3086 116)⟩,⟨⟨(R Z563 u67 67),Z4916,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1628 32),Z6040,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2332,(R Z7177 u89 89),Z2332,Z2332⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z883,Z5137,Z883,Z883⟩,⟨(R u116 Z1856 116),(R (R Z6306 u77 77) u89 89),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u112 Z2478 112),Z7374,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3540⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z3826,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨(R u96 Z1244 96),Z5362,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2073 112),Z6746,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2958,(R Z7672 u85 85),Z2958,Z2958⟩⟩,⟨⟨Z471,Z4758,Z471,Z471⟩,⟨Z1483,Z5744,Z1483,Z1483⟩,⟨Z2227,Z7043,Z2227,Z2227⟩,Z3145⟩,⟨⟨Z621,Z4983,Z621,Z621⟩,⟨(R u96 Z1652 96),Z6104,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2361 48),(R Z7228 u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3394⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5186,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1924,(R Z6348 u77 77),Z1924,Z1924⟩,⟨(R u116 Z2674 116),(R (R Z7431 u77 77) u85 85),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3578⟩⟩,⟨⟨⟨Z292,Z3862,Z292,Z292⟩,⟨Z1330,Z5442,Z1330,Z1330⟩,⟨Z2130,Z6853,Z2130,Z2130⟩,⟨(R Z2994 u114 114),Z7747,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z500,Z4802,Z500,Z500⟩,⟨(R u32 Z1523 32),Z5862,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2253 48),(R Z7073 u77 77),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3180⟩,⟨⟨Z694,Z5056,Z694,Z694⟩,⟨Z1749,(R Z6174 u77 77),Z1749,Z1749⟩,⟨(R u48 Z2406 48),Z7269,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3439⟩,⟨⟨Z1095,Z5230,Z1095,Z1095⟩,⟨Z1966,(R Z6468 u85 85),Z1966,Z1966⟩,⟨Z2754,(R Z7463 u77 77),Z2754,Z2754⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3697,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1145 u85 85),Z5259,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u119 Z2009 119),Z6576,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 Z2821 119),Z7537,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z3886,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u83 Z1395 83),Z5541,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2171,(R Z6937 u77 77),Z2171,Z2171⟩,Z3041⟩,⟨⟨Z541,Z4862,Z541,Z541⟩,⟨(R u32 Z1580 32),Z5974,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2308,(R Z7118 u89 89),Z2308,Z2308⟩,(R Z3235 u55 55)⟩,⟨⟨(R Z773 u77 77),Z5101,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1820,Z6256,Z1820,Z1820⟩,⟨(R u48 Z2460 48),(R Z7336 u85 85),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3510⟩⟩,⟨⟨⟨Z185,Z3741,Z185,Z185⟩,⟨(R u32 Z1215 32),Z5298,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2044 48),Z6686,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2865 u52 52) u55 55),(R Z7652 u85 85),(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z377,Z4620,Z377,Z377⟩,⟨(R u96 Z1446 96),Z5701,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2208,Z7004,Z2208,Z2208⟩,Z3108⟩,⟨⟨Z581,Z4927,Z581,Z581⟩,⟨(R u32 Z1638 32),Z6048,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R Z2343 u77 77),(R (R Z7191 u77 77) u89 89),(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3328⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5143,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1866,(R Z6314 u77 77),Z1866,Z1866⟩,⟨(R u112 Z2482 112),Z7395,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3555⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z3830,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5418,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2084,(R (R Z6781 u77 77) u85 85),Z2084,Z2084⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7687 u85 85),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4766,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1489,Z5752,Z1489,Z1489⟩,⟨Z2231,Z7050,Z2231,Z2231⟩,Z3153⟩,⟨⟨Z628,Z4992,Z628,Z628⟩,⟨(R u96 Z1656 96),Z6116,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2375 112),(R Z7235 u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3412⟩,⟨⟨(R Z1015 u52 52),Z5198,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1937,Z6376,Z1937,Z1937⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R (R Z7436 u77 77) u89 89),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,Z3596⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3868,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1350,Z5460,Z1350,Z1350⟩,⟨Z2135,(R Z6886 u77 77),Z2135,Z2135⟩,⟨Z2999,Z7788,Z2999,Z2999⟩⟩,⟨⟨Z505,Z4807,Z505,Z505⟩,⟨(R u32 Z1535 32),Z5871,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2260 48),(R Z7079 u77 77),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3189⟩,⟨⟨Z715,Z5060,Z715,Z715⟩,⟨Z1760,(R Z6190 u89 89),Z1760,Z1760⟩,⟨(R u48 Z2410 48),(R Z7293 u77 77),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3454⟩,⟨⟨Z1108,Z5236,Z1108,Z1108⟩,⟨Z1970,(R Z6488 u85 85),Z1970,Z1970⟩,⟨Z2762,(R Z7469 u77 77),Z2762,Z2762⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3658,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1121,Z5241,Z1121,Z1121⟩,⟨Z1975,(R Z6494 u89 89),Z1975,Z1975⟩,⟨Z2775,(R Z7488 u77 77),Z2775,Z2775⟩⟩,⟨⟨(R u5 Z302 5),Z3875,(R u5 Z302 5),(R u5 Z302 5)⟩,⟨(R Z1356 u89 89),Z5470,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2146,Z6892,Z2146,Z2146⟩,⟨Z3009,Z7802,Z3009,Z3009⟩⟩,⟨⟨Z510,Z4812,Z510,Z510⟩,⟨(R u96 Z1557 96),Z5942,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2275 112),Z7087,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3202⟩,⟨⟨Z724,Z5066,Z724,Z724⟩,⟨Z1770,Z6224,Z1770,Z1770⟩,⟨(R u112 Z2431 112),(R Z7300 u77 77),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3462⟩⟩,⟨⟨⟨Z159,Z3706,Z159,Z159⟩,⟨(R (R Z1173 u19 19) u55 55),Z5264,(R (R Z1173 u19 19) u55 55),(R (R Z1173 u19 19) u55 55)⟩,⟨(R u119 Z2020 119),Z6612,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u119 Z2829 119),(R (R Z7635 u85 85) u89 89),(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨Z353,Z4172,Z353,Z353⟩,⟨(R u32 Z1418 32),Z5606,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2183,Z6951,Z2183,Z2183⟩,(R Z3050 u115 115)⟩,⟨⟨Z550,Z4874,Z550,Z550⟩,⟨(R u96 Z1603 96),Z6020,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2314,Z7130,Z2314,Z2314⟩,Z3264⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5117,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1844 u52 52),Z6284,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u48 Z2471 48),(R Z7344 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3521⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3761,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1224,Z5307,Z1224,Z1224⟩,⟨(R u112 Z2058 112),Z6731,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2921 113),(R Z7659 u85 85),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z404,Z4736,Z404,Z404⟩,⟨(R u96 Z1458 96),Z5720,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2214,Z7015,Z2214,Z2214⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨Z605,Z4935,Z605,Z605⟩,⟨(R u96 Z1645 96),Z6066,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2348,(R Z7197 u77 77),Z2348,Z2348⟩,Z3339⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5152,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1900,(R Z6324 u77 77),Z1900,Z1900⟩,⟨(R u113 Z2515 113),(R Z7410 u77 77),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3563⟩⟩,⟨⟨⟨Z262,Z3848,Z262,Z262⟩,⟨Z1311,Z5434,Z1311,Z1311⟩,⟨Z2110,(R Z6821 u85 85),Z2110,Z2110⟩,⟨Z2979,(R Z7702 u89 89),Z2979,Z2979⟩⟩,⟨⟨Z489,Z4774,Z489,Z489⟩,⟨(R (R Z1516 u77 77) u85 85),Z5815,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2238,Z7059,Z2238,Z2238⟩,Z3158⟩,⟨⟨(R Z641 u9 9),Z5012,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6132,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2386 112),(R Z7246 u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3424⟩,⟨⟨(R u116 (R u83 Z1022 83) 116),Z5214,(R u116 (R u83 Z1022 83) 116),(R u116 (R u83 Z1022 83) 116)⟩,⟨Z1953,(R Z6454 u85 85),Z1953,Z1953⟩,⟨(R u119 (R u113 Z2718 113) 119),(R Z7445 u77 77),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3671,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1138,Z5245,Z1138,Z1138⟩,⟨Z1992,(R Z6524 u89 89),Z1992,Z1992⟩,⟨(R Z2782 u114 114),(R Z7504 u85 85),(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z309,Z3879,Z309,Z309⟩,⟨Z1360,Z5502,Z1360,Z1360⟩,⟨Z2159,Z6899,Z2159,Z2159⟩,Z3028⟩,⟨⟨Z519,Z4848,Z519,Z519⟩,⟨Z1570,Z5956,Z1570,Z1570⟩,⟨(R u112 Z2285 112),(R Z7109 u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3206⟩,⟨⟨Z738,Z5070,Z738,Z738⟩,⟨Z1796,Z6238,Z1796,Z1796⟩,⟨(R u112 Z2435 112),(R Z7306 u77 77),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3467⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3715,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u83 Z1191 83),Z5272,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z2025,Z6624,Z2025,Z2025⟩,⟨(R u119 (R Z2836 u115 115) 119),(R (R Z7641 u85 85) u89 89),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z359,Z4236,Z359,Z359⟩,⟨(R u32 Z1426 32),Z5652,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2188,(R Z6975 u85 85),Z2188,Z2188⟩,(R Z3077 u52 52)⟩,⟨⟨(R Z559 u67 67),Z4904,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1607 96),Z6034,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2319,Z7155,Z2319,Z2319⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5127,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u116 Z1850 116),(R Z6296 u77 77),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u112 Z2475 112),Z7362,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3533⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z3813,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨(R u96 Z1236 96),Z5312,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2067 112),Z6740,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2933 113),(R Z7665 u85 85),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4753,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1480,Z5738,Z1480,Z1480⟩,⟨Z2223,(R Z7038 u77 77),Z2223,Z2223⟩,Z3134⟩,⟨⟨Z616,Z4959,Z616,Z616⟩,⟨(R u96 Z1649 96),Z6084,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2352 48),(R Z7203 u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3359⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z5183,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨(R Z1920 u69 69),(R Z6342 u77 77),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u116 Z2671 116),(R (R Z7426 u77 77) u85 85),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3572⟩⟩,⟨⟨⟨Z287,Z3859,Z287,Z287⟩,⟨Z1316,Z5438,Z1316,Z1316⟩,⟨Z2119,(R Z6827 u85 85),Z2119,Z2119⟩,⟨Z2988,(R Z7710 u89 89),Z2988,Z2988⟩⟩,⟨⟨Z497,Z4781,Z497,Z497⟩,⟨(R u32 Z1520 32),Z5849,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2247 48),(R (R Z7070 u77 77) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3167⟩,⟨⟨Z679,Z5027,Z679,Z679⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6160,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2403 48),Z7264,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3434⟩,⟨⟨(R u116 Z1031 116),Z5224,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1957,(R Z6462 u85 85),Z1957,Z1957⟩,⟨Z2748,(R Z7459 u77 77),Z2748,Z2748⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3679,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1142 u85 85),Z5256,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2004,Z6540,Z2004,Z2004⟩,⟨(R u119 Z2815 119),(R Z7511 u85 85),(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨Z335,Z3883,Z335,Z335⟩,⟨Z1383,Z5511,Z1383,Z1383⟩,⟨Z2167,Z6915,Z2167,Z2167⟩,Z3035⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4857,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1576 32),Z5968,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2295,(R Z7115 u85 85),Z2295,Z2295⟩,Z3211⟩,⟨⟨Z748,Z5083,Z748,Z748⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6250 u89 89),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2457 48),(R Z7333 u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3493⟩⟩,⟨⟨⟨Z181,Z3724,Z181,Z181⟩,⟨(R u32 Z1209 32),Z5289,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2038 48),Z6652,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2861 u52 52) u55 55),(R Z7649 u85 85),(R (R Z2861 u52 52) u55 55),(R (R Z2861 u52 52) u55 55)⟩⟩,⟨⟨Z372,Z4512,Z372,Z372⟩,⟨(R u96 Z1440 96),Z5679,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2204,(R Z6984 u89 89),Z2204,Z2204⟩,(R u116 Z3092 116)⟩,⟨⟨(R Z564 u67 67),Z4923,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1629 32),(R Z6042 u77 77),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2333,Z7180,Z2333,Z2333⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z894,Z5140,Z894,Z894⟩,⟨(R u116 Z1858 116),(R (R Z6308 u77 77) u89 89),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u112 Z2479 112),Z7375,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3546⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z3827,(R u5 (R u1 Z206 1) 5),(R u5 (R u1 Z206 1) 5)⟩,⟨(R u96 Z1245 96),Z5368,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2074 112),Z6747,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2959,(R Z7680 u85 85),Z2959,Z2959⟩⟩,⟨⟨Z472,Z4759,Z472,Z472⟩,⟨Z1484,Z5745,Z1484,Z1484⟩,⟨Z2228,Z7044,Z2228,Z2228⟩,Z3150⟩,⟨⟨Z622,Z4984,Z622,Z622⟩,⟨(R u96 Z1653 96),(R Z6110 u77 77),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2362 48),(R Z7229 u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3395⟩,⟨⟨Z989,Z5189,Z989,Z989⟩,⟨Z1930,(R Z6356 u85 85),Z1930,Z1930⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R (R Z7432 u77 77) u85 85),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,Z3579⟩⟩,⟨⟨⟨Z293,Z3863,Z293,Z293⟩,⟨Z1333,Z5453,Z1333,Z1333⟩,⟨Z2131,Z6855,Z2131,Z2131⟩,⟨(R Z2996 u114 114),Z7769,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z501,Z4803,Z501,Z501⟩,⟨(R u32 Z1531 32),Z5865,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2254 48),(R Z7074 u77 77),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3181⟩,⟨⟨Z695,Z5057,Z695,Z695⟩,⟨Z1753,(R Z6175 u77 77),Z1753,Z1753⟩,⟨(R u48 Z2407 48),Z7270,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3445⟩,⟨⟨Z1101,Z5231,Z1101,Z1101⟩,⟨Z1967,(R Z6474 u85 85),Z1967,Z1967⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7465 u77 77),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3699,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1146 u85 85),Z5260,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2014,Z6584,Z2014,Z2014⟩,⟨(R u119 Z2822 119),Z7543,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z3984,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u83 Z1403 83),Z5586,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2172,(R Z6938 u77 77),Z2172,Z2172⟩,Z3044⟩,⟨⟨Z542,Z4863,Z542,Z542⟩,⟨(R u32 Z1581 32),(R Z5982 u85 85),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2310,(R Z7119 u89 89),Z2310,Z2310⟩,(R Z3236 u55 55)⟩,⟨⟨(R Z774 u77 77),Z5103,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1822,Z6264,Z1822,Z1822⟩,⟨(R u48 Z2461 48),(R Z7338 u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3512⟩⟩,⟨⟨⟨Z186,Z3756,Z186,Z186⟩,⟨(R u32 Z1216 32),Z5303,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2045 48),Z6688,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2866 u52 52),(R Z7653 u85 85),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z378,Z4720,Z378,Z378⟩,⟨(R u96 Z1450 96),Z5704,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2209,Z7006,Z2209,Z2209⟩,Z3109⟩,⟨⟨Z588,Z4929,Z588,Z588⟩,⟨(R u32 Z1640 32),(R Z6054 u85 85),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R Z2344 u77 77),(R Z7192 u77 77),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3331⟩,⟨⟨Z920,Z5144,Z920,Z920⟩,⟨Z1871,(R Z6315 u77 77),Z1871,Z1871⟩,⟨(R u112 Z2483 112),(R (R Z7399 u77 77) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3557⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z3831,(R u5 (R u1 Z213 1) 5),(R u5 (R u1 Z213 1) 5)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5423,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6785 u77 77),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7688 u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4767,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1490,Z5785,Z1490,Z1490⟩,⟨Z2232,(R Z7053 u77 77),Z2232,Z2232⟩,Z3154⟩,⟨⟨(R u5 Z632 5),Z4996,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨(R u96 Z1657 96),(R Z6122 u85 85),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2376 112),(R Z7236 u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3417⟩,⟨⟨(R u83 Z1016 83),Z5203,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨Z1943,Z6384,Z1943,Z1943⟩,⟨(R u116 (R Z2679 u115 115) 116),(R (R Z7437 u77 77) u89 89),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,Z3613⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3869,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1351,Z5463,Z1351,Z1351⟩,⟨Z2136,Z6887,Z2136,Z2136⟩,⟨(R u51 Z3004 51),Z7790,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z506,Z4808,Z506,Z506⟩,⟨(R u96 Z1546 96),Z5872,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2261 48),(R Z7080 u77 77),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3190⟩,⟨⟨(R Z719 u77 77),Z5062,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R Z1761 u114 114),Z6202,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u48 Z2411 48),(R (R Z7295 u77 77) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3455⟩,⟨⟨Z1113,Z5237,Z1113,Z1113⟩,⟨Z1971,(R Z6489 u85 85),Z1971,Z1971⟩,⟨Z2763,(R Z7481 u77 77),Z2763,Z2763⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3660,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1133,Z5242,Z1133,Z1133⟩,⟨Z1976,(R Z6496 u89 89),Z1976,Z1976⟩,⟨Z2776,(R (R Z7501 u85 85) u89 89),Z2776,Z2776⟩⟩,⟨⟨(R u5 Z303 5),Z3876,(R u5 Z303 5),(R u5 Z303 5)⟩,⟨(R Z1357 u89 89),Z5480,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2150,Z6893,Z2150,Z2150⟩,Z3018⟩,⟨⟨Z511,Z4828,Z511,Z511⟩,⟨(R u96 Z1558 96),Z5951,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2279 112),Z7090,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3203⟩,⟨⟨Z735,Z5067,Z735,Z735⟩,⟨(R u51 Z1773 51),Z6226,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2432 112),(R Z7302 u77 77),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3463⟩⟩,⟨⟨⟨Z160,Z3708,Z160,Z160⟩,⟨(R (R Z1174 u19 19) u55 55),Z5265,(R (R Z1174 u19 19) u55 55),(R (R Z1174 u19 19) u55 55)⟩,⟨Z2021,Z6618,Z2021,Z2021⟩,⟨(R u119 Z2833 119),(R (R Z7636 u85 85) u89 89),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z354,Z4200,Z354,Z354⟩,⟨(R u32 Z1419 32),Z5624,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2184,(R Z6972 u85 85),Z2184,Z2184⟩,(R Z3051 u115 115)⟩,⟨⟨Z551,Z4889,Z551,Z551⟩,⟨(R u96 Z1604 96),Z6026,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2315,Z7138,Z2315,Z2315⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5122,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1846,Z6288,Z1846,Z1846⟩,⟨(R u112 Z2472 112),(R Z7345 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3525⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3762,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u96 Z1229 96),Z5308,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2061 112),(R Z6736 u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2924 113),(R Z7660 u85 85),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z405,Z4741,Z405,Z405⟩,⟨Z1466,Z5727,Z1466,Z1466⟩,⟨Z2217,Z7029,Z2217,Z2217⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨Z612,Z4942,Z612,Z612⟩,⟨(R u96 Z1646 96),Z6070,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2349 48),(R Z7199 u77 77),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3341⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5160,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1905,(R Z6330 u77 77),Z1905,Z1905⟩,⟨(R u113 Z2518 113),(R (R (R Z7423 u77 77) u85 85) u89 89),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3564⟩⟩,⟨⟨⟨Z263,Z3849,Z263,Z263⟩,⟨Z1313,Z5435,Z1313,Z1313⟩,⟨Z2113,(R Z6822 u85 85),Z2113,Z2113⟩,⟨Z2982,(R Z7704 u89 89),Z2982,Z2982⟩⟩,⟨⟨Z491,Z4776,Z491,Z491⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5816,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨Z2240,Z7060,Z2240,Z2240⟩,Z3163⟩,⟨⟨Z676,Z5014,Z676,Z676⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6136,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2388 112),Z7255,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3427⟩,⟨⟨(R u116 (R u83 Z1024 83) 116),Z5217,(R u116 (R u83 Z1024 83) 116),(R u116 (R u83 Z1024 83) 116)⟩,⟨Z1954,(R Z6456 u85 85),Z1954,Z1954⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z7453 u77 77),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3672,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1139,Z5247,Z1139,Z1139⟩,⟨(R Z1998 u55 55),(R Z6528 u89 89),(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R Z2783 u114 114),(R Z7507 u85 85),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z310,Z3880,Z310,Z310⟩,⟨Z1363,Z5503,Z1363,Z1363⟩,⟨Z2162,(R Z6902 u77 77),Z2162,Z2162⟩,Z3029⟩,⟨⟨Z522,Z4849,Z522,Z522⟩,⟨(R u32 Z1573 32),Z5960,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2286 112),(R Z7110 u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3207⟩,⟨⟨Z739,Z5071,Z739,Z739⟩,⟨(R Z1812 u115 115),Z6240,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2436 112),(R Z7308 u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3488⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3716,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u119 (R u83 Z1192 83) 119),Z5280,(R u119 (R u83 Z1192 83) 119),(R u119 (R u83 Z1192 83) 119)⟩,⟨Z2030,Z6628,Z2030,Z2030⟩,⟨(R u119 (R Z2838 u115 115) 119),(R (R Z7642 u85 85) u89 89),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z360,Z4240,Z360,Z360⟩,⟨(R u32 Z1430 32),Z5658,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2189,(R Z6980 u85 85),Z2189,Z2189⟩,(R Z3078 u52 52)⟩,⟨⟨(R Z560 u67 67),Z4910,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1608 96),Z6036,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2326,(R Z7173 u77 77),Z2326,Z2326⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5128,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u116 Z1852 116),(R (R Z6302 u77 77) u85 85),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u112 Z2476 112),Z7370,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3534⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z3817,(R u5 (R u1 Z200 1) 5),(R u5 (R u1 Z200 1) 5)⟩,⟨(R u96 Z1238 96),Z5314,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2070 112),Z6741,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2936 113),(R Z7666 u85 85),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z4756,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨Z1481,Z5742,Z1481,Z1481⟩,⟨Z2224,(R Z7041 u85 85),Z2224,Z2224⟩,Z3137⟩,⟨⟨Z617,Z4980,Z617,Z617⟩,⟨(R u96 Z1650 96),Z6092,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2359 48),Z7213,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3392⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z5184,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨(R Z1922 u69 69),(R Z6344 u77 77),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u116 Z2672 116),(R (R Z7427 u77 77) u85 85),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3575⟩⟩,⟨⟨⟨Z288,Z3860,Z288,Z288⟩,⟨Z1317,Z5439,Z1317,Z1317⟩,⟨Z2121,(R Z6828 u85 85),Z2121,Z2121⟩,⟨Z2991,(R Z7730 u89 89),Z2991,Z2991⟩⟩,⟨⟨Z498,Z4782,Z498,Z498⟩,⟨(R u32 Z1521 32),Z5852,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2248 48),(R (R Z7071 u77 77) u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3175⟩,⟨⟨Z680,Z5040,Z680,Z680⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6164,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2404 48),Z7265,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3436⟩,⟨⟨(R u5 Z1050 5),Z5225,(R u5 Z1050 5),(R u5 Z1050 5)⟩,⟨Z1960,(R Z6464 u85 85),Z1960,Z1960⟩,⟨Z2749,(R Z7460 u77 77),Z2749,Z2749⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3680,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1143 u85 85),Z5257,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u119 Z2006 119),Z6552,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 Z2816 119),Z7531,(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨Z336,Z3884,Z336,Z336⟩,⟨(R Z1385 u19 19),Z5537,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨Z2168,(R (R Z6934 u77 77) u85 85),Z2168,Z2168⟩,Z3037⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4858,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1578 32),(R Z5970 u77 77),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2305,(R Z7116 u85 85),Z2305,Z2305⟩,(R Z3233 u55 55)⟩,⟨⟨Z749,Z5089,Z749,Z749⟩,⟨Z1818,(R Z6252 u89 89),Z1818,Z1818⟩,⟨(R u48 Z2458 48),(R Z7334 u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3495⟩⟩,⟨⟨⟨Z182,Z3733,Z182,Z182⟩,⟨(R u32 Z1210 32),Z5290,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2039 48),Z6680,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2862 u52 52) u55 55),(R Z7650 u85 85),(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩⟩,⟨⟨Z374,Z4536,Z374,Z374⟩,⟨(R u96 Z1444 96),Z5692,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2205,(R Z6990 u89 89),Z2205,Z2205⟩,Z3101⟩,⟨⟨Z565,Z4924,Z565,Z565⟩,⟨(R u32 Z1633 32),(R Z6044 u77 77),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2338,(R Z7188 u77 77),Z2338,Z2338⟩,Z3318⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5141,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u116 Z1860 116),(R Z6310 u77 77),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u112 Z2480 112),Z7376,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3551⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z3828,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨(R u96 Z1247 96),Z5414,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2076 112),(R Z6752 u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2962,(R Z7685 u85 85),Z2962,Z2962⟩⟩,⟨⟨Z475,Z4762,Z475,Z475⟩,⟨Z1485,Z5746,Z1485,Z1485⟩,⟨Z2229,Z7045,Z2229,Z2229⟩,Z3151⟩,⟨⟨(R u5 Z626 5),Z4985,(R u5 Z626 5),(R u5 Z626 5)⟩,⟨(R u96 Z1654 96),(R Z6112 u77 77),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2363 48),(R Z7230 u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3397⟩,⟨⟨(R (R Z1013 u19 19) u52 52),Z5192,(R (R Z1013 u19 19) u52 52),(R (R Z1013 u19 19) u52 52)⟩,⟨Z1931,(R Z6360 u89 89),Z1931,Z1931⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R (R Z7433 u77 77) u85 85),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,Z3589⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3864,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1347,Z5454,Z1347,Z1347⟩,⟨Z2133,Z6862,Z2133,Z2133⟩,⟨(R Z2997 u114 114),Z7773,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z503,Z4804,Z503,Z503⟩,⟨(R u32 Z1532 32),Z5868,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2255 48),(R Z7075 u77 77),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3182⟩,⟨⟨Z697,Z5058,Z697,Z697⟩,⟨Z1756,(R Z6186 u85 85),Z1756,Z1756⟩,⟨(R u48 Z2408 48),Z7271,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3451⟩,⟨⟨Z1102,Z5232,Z1102,Z1102⟩,⟨Z1968,(R Z6476 u85 85),Z1968,Z1968⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7466 u77 77),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨Z87,Z3701,Z87,Z87⟩,⟨Z1147,Z5261,Z1147,Z1147⟩,⟨(R u119 Z2015 119),Z6592,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 Z2823 119),Z7544,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4032,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u83 Z1404 83),Z5597,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2177,(R Z6939 u77 77),Z2177,Z2177⟩,(R Z3046 u115 115)⟩,⟨⟨Z544,Z4865,Z544,Z544⟩,⟨(R u32 Z1582 32),Z5990,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2311,(R Z7120 u89 89),Z2311,Z2311⟩,(R u119 Z3248 119)⟩,⟨⟨Z775,Z5105,Z775,Z775⟩,⟨(R Z1839 u52 52),Z6274,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u48 Z2462 48),(R Z7340 u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3514⟩⟩,⟨⟨⟨Z187,Z3758,Z187,Z187⟩,⟨(R u32 Z1218 32),Z5304,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2047 48),Z6708,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u119 (R u116 Z2867 116) 119),(R Z7655 u85 85),(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩⟩,⟨⟨Z379,Z4732,Z379,Z379⟩,⟨(R u96 Z1451 96),Z5706,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2210,Z7011,Z2210,Z2210⟩,Z3115⟩,⟨⟨Z590,Z4932,Z590,Z590⟩,⟨(R u32 Z1642 32),(R Z6058 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R Z2345 u77 77),(R Z7193 u77 77),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3333⟩,⟨⟨Z923,Z5145,Z923,Z923⟩,⟨Z1873,(R Z6318 u77 77),Z1873,Z1873⟩,⟨(R u112 Z2484 112),(R Z7402 u77 77),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3559⟩⟩,⟨⟨⟨Z247,Z3832,Z247,Z247⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5431,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6794 u85 85),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2973,(R Z7689 u89 89),Z2973,Z2973⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4770,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5788,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2235,(R Z7056 u85 85),Z2235,Z2235⟩,Z3155⟩,⟨⟨(R u5 Z633 5),Z5001,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R u96 Z1658 96),(R Z6126 u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2377 112),(R Z7237 u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3418⟩,⟨⟨(R u83 Z1017 83),Z5208,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1946,Z6392,Z1946,Z1946⟩,⟨(R u119 (R u113 Z2708 113) 119),(R (R Z7441 u77 77) u89 89),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,Z3614⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3872,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1353,Z5467,Z1353,Z1353⟩,⟨Z2138,(R Z6889 u85 85),Z2138,Z2138⟩,⟨Z3005,Z7794,Z3005,Z3005⟩⟩,⟨⟨Z507,Z4809,Z507,Z507⟩,⟨(R u96 Z1547 96),Z5879,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2269 112),(R Z7081 u77 77),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3191⟩,⟨⟨(R Z720 u77 77),Z5063,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R Z1762 u114 114),Z6208,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u112 Z2428 112),(R (R Z7296 u77 77) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3456⟩,⟨⟨Z1114,Z5238,Z1114,Z1114⟩,⟨Z1972,(R Z6490 u85 85),Z1972,Z1972⟩,⟨Z2768,(R Z7482 u77 77),Z2768,Z2768⟩,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),Z3661,(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,⟨Z1134,Z5243,Z1134,Z1134⟩,⟨Z1977,(R Z6504 u89 89),Z1977,Z1977⟩,⟨Z2780,(R Z7502 u85 85),Z2780,Z2780⟩⟩,⟨⟨(R u5 Z304 5),Z3877,(R u5 Z304 5),(R u5 Z304 5)⟩,⟨(R Z1358 u89 89),Z5483,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2156,Z6896,Z2156,Z2156⟩,(R u51 Z3019 51)⟩,⟨⟨Z512,Z4839,Z512,Z512⟩,⟨(R u96 Z1560 96),Z5954,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2280 112),(R (R Z7107 u85 85) u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3204⟩,⟨⟨Z736,Z5068,Z736,Z736⟩,⟨(R u51 Z1782 51),Z6230,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2433 112),(R Z7304 u77 77),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3464⟩⟩,⟨⟨⟨Z161,Z3710,Z161,Z161⟩,⟨(R u83 Z1180 83),Z5266,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨(R u119 Z2022 119),Z6619,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u119 (R Z2834 u115 115) 119),(R (R Z7638 u85 85) u89 89),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨Z356,Z4212,Z356,Z356⟩,⟨(R u32 Z1420 32),Z5636,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2185,(R Z6973 u85 85),Z2185,Z2185⟩,Z3052⟩,⟨⟨Z554,Z4900,Z554,Z554⟩,⟨(R u96 Z1605 96),Z6030,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2317,Z7142,Z2317,Z2317⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5125,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u116 Z1847 116),Z6290,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u112 Z2473 112),(R Z7346 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3528⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3763,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1232 96),Z5309,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2064 112),(R Z6737 u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2927 113),(R Z7662 u85 85),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4742,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1472,Z5731,Z1472,Z1472⟩,⟨Z2218,Z7034,Z2218,Z2218⟩,Z3132⟩,⟨⟨Z613,Z4953,Z613,Z613⟩,⟨(R u96 Z1647 96),Z6074,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2350 48),(R Z7200 u77 77),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3351⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5167,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1911,(R Z6338 u77 77),Z1911,Z1911⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R Z7424 u77 77) u85 85),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩,Z3566⟩⟩,⟨⟨⟨Z267,Z3854,Z267,Z267⟩,⟨Z1314,Z5436,Z1314,Z1314⟩,⟨Z2115,(R Z6824 u85 85),Z2115,Z2115⟩,⟨Z2984,(R Z7705 u89 89),Z2984,Z2984⟩⟩,⟨⟨Z492,Z4779,Z492,Z492⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5834,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨Z2242,Z7061,Z2242,Z2242⟩,Z3164⟩,⟨⟨Z677,Z5015,Z677,Z677⟩,⟨Z1712,Z6144,Z1712,Z1712⟩,⟨Z2401,Z7257,Z2401,Z2401⟩,Z3430⟩,⟨⟨(R u116 (R u83 Z1025 83) 116),Z5221,(R u116 (R u83 Z1025 83) 116),(R u116 (R u83 Z1025 83) 116)⟩,⟨Z1955,(R Z6458 u85 85),Z1955,Z1955⟩,⟨(R u113 Z2724 113),(R Z7456 u77 77),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3675,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1140,Z5248,Z1140,Z1140⟩,⟨Z1999,(R Z6530 u89 89),Z1999,Z1999⟩,⟨(R Z2785 u114 114),(R Z7509 u85 85),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨(R u5 Z315 5),Z3881,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨Z1372,Z5505,Z1372,Z1372⟩,⟨Z2164,(R Z6905 u85 85),Z2164,Z2164⟩,Z3031⟩,⟨⟨Z531,Z4850,Z531,Z531⟩,⟨(R u32 Z1574 32),Z5963,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2287 112),(R Z7111 u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3208⟩,⟨⟨Z740,Z5072,Z740,Z740⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6246 u85 85),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2437 112),Z7318,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3489⟩⟩,⟨⟨⟨Z179,Z3719,Z179,Z179⟩,⟨(R u119 (R u83 Z1193 83) 119),Z5287,(R u119 (R u83 Z1193 83) 119),(R u119 (R u83 Z1193 83) 119)⟩,⟨(R u48 Z2032 48),Z6636,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u119 (R Z2839 u115 115) 119),(R Z7643 u85 85),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨Z365,Z4248,Z365,Z365⟩,⟨(R u32 Z1431 32),Z5662,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2192,(R Z6981 u85 85),Z2192,Z2192⟩,(R u116 Z3080 116)⟩,⟨⟨(R Z562 u67 67),Z4911,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1627 32),Z6038,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2327,(R Z7176 u85 85),Z2327,Z2327⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5133,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u116 Z1854 116),(R (R Z6304 u77 77) u85 85),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u112 Z2477 112),Z7372,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3536⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z3823,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨(R u96 Z1241 96),Z5342,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2071 112),Z6743,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2946,(R Z7668 u85 85),Z2946,Z2946⟩⟩,⟨⟨Z459,Z4757,Z459,Z459⟩,⟨Z1482,Z5743,Z1482,Z1482⟩,⟨Z2226,(R Z7042 u89 89),Z2226,Z2226⟩,Z3139⟩,⟨⟨(R u5 Z620 5),Z4981,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R u96 Z1651 96),Z6094,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2360 48),(R (R Z7227 u85 85) u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3393⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5185,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨(R Z1923 u69 69),(R Z6346 u77 77),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u116 Z2673 116),(R (R Z7429 u77 77) u85 85),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3577⟩⟩,⟨⟨⟨Z289,Z3861,Z289,Z289⟩,⟨Z1327,Z5440,Z1327,Z1327⟩,⟨Z2125,(R Z6831 u89 89),Z2125,Z2125⟩,⟨(R Z2993 u114 114),Z7740,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z499,Z4800,Z499,Z499⟩,⟨(R u32 Z1522 32),Z5859,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2249 48),(R Z7072 u77 77),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3179⟩,⟨⟨Z692,Z5053,Z692,Z692⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6168,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2405 48),Z7267,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3437⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5227,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1963,(R Z6466 u85 85),Z1963,Z1963⟩,⟨Z2750,(R Z7461 u77 77),Z2750,Z2750⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3684,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1144 u85 85),Z5258,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2007,Z6560,Z2007,Z2007⟩,⟨(R u119 Z2817 119),Z7534,(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨Z346,Z3885,Z346,Z346⟩,⟨(R u83 Z1394 83),Z5540,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨Z2170,(R Z6936 u77 77),Z2170,Z2170⟩,Z3038⟩,⟨⟨Z539,Z4861,Z539,Z539⟩,⟨(R u32 Z1579 32),(R Z5972 u77 77),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2306,(R Z7117 u85 85),Z2306,Z2306⟩,Z3234⟩,⟨⟨(R Z771 u77 77),Z5097,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1819,Z6254,Z1819,Z1819⟩,⟨(R u48 Z2459 48),(R Z7335 u85 85),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3496⟩⟩,⟨⟨⟨Z184,Z3735,Z184,Z184⟩,⟨(R u32 Z1212 32),Z5293,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2041 48),Z6684,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2864 u55 55),(R Z7651 u85 85),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z375,Z4556,Z375,Z375⟩,⟨(R u96 Z1445 96),Z5697,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2206,Z7001,Z2206,Z2206⟩,Z3105⟩,⟨⟨Z567,Z4926,Z567,Z567⟩,⟨(R u32 Z1636 32),Z6046,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2342,(R (R Z7190 u77 77) u85 85),Z2342,Z2342⟩,Z3326⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5142,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u116 Z1863 116),(R Z6311 u77 77),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u112 Z2481 112),Z7378,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3553⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),Z3829,(R u5 (R u1 Z211 1) 5),(R u5 (R u1 Z211 1) 5)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5417,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2083,(R Z6767 u85 85),Z2083,Z2083⟩,⟨Z2965,(R Z7686 u85 85),Z2965,Z2965⟩⟩,⟨⟨Z478,Z4763,Z478,Z478⟩,⟨Z1486,Z5749,Z1486,Z1486⟩,⟨Z2230,Z7046,Z2230,Z2230⟩,Z3152⟩,⟨⟨(R u5 Z627 5),Z4989,(R u5 Z627 5),(R u5 Z627 5)⟩,⟨(R u96 Z1655 96),Z6114,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2364 48),(R Z7231 u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3399⟩,⟨⟨(R (R Z1014 u19 19) u52 52),Z5197,(R (R Z1014 u19 19) u52 52),(R (R Z1014 u19 19) u52 52)⟩,⟨Z1934,Z6372,Z1934,Z1934⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R (R Z7435 u77 77) u89 89),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,Z3595⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3866,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1349,Z5459,Z1349,Z1349⟩,⟨Z2134,Z6884,Z2134,Z2134⟩,⟨(R Z2998 u114 114),Z7774,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z504,Z4806,Z504,Z504⟩,⟨(R u32 Z1533 32),Z5870,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2259 48),(R Z7077 u77 77),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3184⟩,⟨⟨Z714,Z5059,Z714,Z714⟩,⟨(R Z1759 u114 114),(R Z6188 u85 85),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2409 48),Z7290,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3452⟩,⟨⟨Z1105,Z5233,Z1105,Z1105⟩,⟨Z1969,(R Z6484 u85 85),Z1969,Z1969⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7467 u77 77),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨Z141,Z3703,Z141,Z141⟩,⟨Z1148,Z5262,Z1148,Z1148⟩,⟨Z2016,Z6594,Z2016,Z2016⟩,⟨(R u119 Z2827 119),(R (R Z7633 u85 85) u89 89),(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨(R Z351 u67 67),Z4124,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u83 Z1406 83),Z5601,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z2180,(R Z6943 u77 77),Z2180,Z2180⟩,(R Z3047 u115 115)⟩,⟨⟨Z545,Z4866,Z545,Z545⟩,⟨(R u96 Z1599 96),Z6004,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2312,(R Z7121 u89 89),Z2312,Z2312⟩,Z3253⟩,⟨⟨Z777,Z5110,Z777,Z777⟩,⟨Z1840,Z6276,Z1840,Z1840⟩,⟨(R u48 Z2465 48),(R Z7341 u85 85),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3515⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3759,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u32 Z1219 32),Z5305,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2048 48),Z6713,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 (R u116 Z2872 116) 119),(R Z7657 u85 85),(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨Z380,Z4733,Z380,Z380⟩,⟨(R u96 Z1452 96),Z5707,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2211,Z7013,Z2211,Z2211⟩,Z3121⟩,⟨⟨Z591,Z4933,Z591,Z591⟩,⟨(R u96 Z1643 96),Z6062,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2346 u77 77),(R Z7194 u77 77),(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3335⟩,⟨⟨Z926,Z5146,Z926,Z926⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6320 u77 77),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u112 Z2485 112),(R Z7403 u77 77),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3560⟩⟩,⟨⟨⟨(R u5 Z249 5),Z3842,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨Z1307,Z5432,Z1307,Z1307⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6818 u85 85) u89 89),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2976,(R Z7697 u89 89),Z2976,Z2976⟩⟩,⟨⟨Z486,Z4771,Z486,Z486⟩,⟨(R (R Z1514 u85 85) u89 89),Z5801,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2236,(R Z7057 u89 89),Z2236,Z2236⟩,Z3156⟩,⟨⟨Z634,Z5007,Z634,Z634⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6128 u89 89),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2378 112),(R Z7240 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3420⟩,⟨⟨(R u83 Z1018 83),Z5209,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨Z1948,(R (R Z6450 u85 85) u89 89),Z1948,Z1948⟩,⟨(R u113 Z2712 113),(R (R Z7442 u77 77) u89 89),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3615⟩⟩,⟨⟨⟨Z299,Z3873,Z299,Z299⟩,⟨(R Z1354 u89 89),Z5468,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2144,(R Z6890 u89 89),Z2144,Z2144⟩,⟨Z3006,Z7795,Z3006,Z3006⟩⟩,⟨⟨Z508,Z4810,Z508,Z508⟩,⟨(R u96 Z1549 96),(R Z5895 u77 77),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2273 112),(R Z7083 u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3193⟩,⟨⟨(R Z721 u77 77),Z5064,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R Z1763 u114 114),Z6216,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u112 Z2429 112),(R Z7298 u77 77),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3458⟩,⟨⟨Z1119,Z5239,Z1119,Z1119⟩,⟨Z1973,(R Z6491 u85 85),Z1973,Z1973⟩,⟨Z2770,(R Z7486 u77 77),Z2770,Z2770⟩,Z3654⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28286 ok28286)
