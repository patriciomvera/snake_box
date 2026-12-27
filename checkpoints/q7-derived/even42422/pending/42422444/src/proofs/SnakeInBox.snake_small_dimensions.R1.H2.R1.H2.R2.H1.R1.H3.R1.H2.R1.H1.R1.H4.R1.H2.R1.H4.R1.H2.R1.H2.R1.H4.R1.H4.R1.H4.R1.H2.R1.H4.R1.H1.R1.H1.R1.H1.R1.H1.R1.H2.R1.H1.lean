import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s35016 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3522841) (lf 9224281854147646013476) (lf 2113540)) (node (lf 270353) (lf 9150368770466037219352) (lf 270353) (lf 270353)) (node (lf 1515681) (lf 9298122896727891165262) (lf 1515681) (lf 1515681)) (node (lf 17114587343) (lf 8781397851398063046664) (lf 17114587343) (lf 17114587343))) (node (node (lf 9887652997286160605188) (lf 3342667) (lf 13556875338) (lf 9887652997286160605188)) (node (lf 128655344107658) (lf 7822131141761518780444) (lf 128655344107658) (lf 128655344107658)) (node (lf 114912858300615) (lf 1157559254183215118) (lf 114912858300615) (lf 114912858300615)) (node (lf 1648386740367253582) (lf 91268994875406) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 14161240211) (lf 3506557) (lf 14161240211) (lf 14161240211)) (node (lf 93089501971846011145191444) (lf 9297978755151535980574) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 120960776315090) (lf 141298250907684) (lf 120960776315090) (lf 120960776315090)) (node (lf 140204444672183) (lf 945864778902454292) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 102815008792731) (lf 7822230214356251344912) (lf 102815008792731) (lf 102815008792731)) (node (lf 138001394393243) (lf 8043618184630142189620) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626072694859) (lf 17249026170) (lf 67626072694859) (lf 67626072694859)) (node (lf 69827243663423) (lf 9224470997635414523926) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 11074084997) (lf 3162407) (lf 11140956198) (lf 11074084997)) (node (lf 99517145063557) (lf 7822239225953552613400) (lf 99517145063557) (lf 99517145063557)) (node (lf 118211393167559) (lf 9372026971011221946454) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105567) (lf 76969169551372) (lf 2105567) (lf 2105567))) (node (node (lf 112711552966797) (lf 3359067) (lf 137454926381166) (lf 112711552966797)) (node (lf 61026049777679) (lf 7822230220953321111580) (lf 61026049777679) (lf 61026049777679)) (node (lf 8781650092566125297806) (lf 115459526115348) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1144046262788145326) (lf 130851414065166) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 47830836387863) (lf 963877532842246168) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424633258007) (lf 8043708244528061857822) (lf 65424633258007) (lf 65424633258007)) (node (lf 103367511432038939215052822) (lf 1157536166049300518) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130805) (lf 134148204101652) (lf 16712130805) (lf 16712130805))) (node (node (lf 8043618172539944263818) (lf 6715317487938654404632) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8389107741) (lf 8855364996966898057270) (lf 8389107741) (lf 8389107741)) (node (lf 138003407855819) (lf 1071967769371164705) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056893) (lf 945840589646479386) (lf 1056893) (lf 1056893)))) (node (node (node (lf 92918464454789) (lf 3195187) (lf 13288128562) (lf 92918464454789)) (node (lf 12215238823) (lf 7896107267041817853976) (lf 12215238823) (lf 12215238823)) (node (lf 1663051) (lf 1157540562082611208) (lf 1663051) (lf 1663051)) (node (lf 958573) (lf 945832893065084940) (lf 958573) (lf 958573))) (node (node (lf 113811198713999) (lf 3375473) (lf 1107996566927278154) (lf 113811198713999)) (node (lf 8781505959783715618958) (lf 9150422815860589019164) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027448465) (lf 891801246972297238) (lf 14027448465) (lf 14027448465)) (node (lf 2007157) (lf 1071939182068416532) (lf 2007157) (lf 2007157))) (node (node (lf 118209782210711) (lf 981891933230809140) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651826838) (lf 8043699242826365239336) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571222) (lf 141300532297778) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204713140459) (lf 8781388851895389683734) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 990895282853224588) (lf 8043492068447412797464) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4228309039) (lf 8043699252721969889338) (lf 4228309039) (lf 4228309039)) (node (lf 8389369941) (lf 141303753916524) (lf 8389369941) (lf 8389369941)) (node (lf 3326211) (lf 1107970178648211482) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1155211) (lf 3440961) (lf 1098993765584617522) (lf 1155211)) (node (lf 11879653541) (lf 8043744270026546003992) (lf 11879653541) (lf 11879653541)) (node (lf 12249052440094493458444) (lf 141296773791758) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16846250187) (lf 6051207674188580175886) (lf 16846250187) (lf 16846250187))) (node (node (lf 82209907429036952849072140) (lf 3424633) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16174686377) (lf 6862945487022662680606) (lf 16174686377) (lf 16174686377)) (node (lf 120410953375891) (lf 1157516374034399258) (lf 120410953375891) (lf 120410953375891)) (node (lf 1135043461982863572) (lf 11140382740) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 828750302635278472) (lf 1117009268907638868) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416622761) (lf 8043618181331607306286) (lf 12416622761) (lf 12416622761)) (node (lf 14564384969) (lf 17248698450) (lf 14564384969) (lf 14564384969)) (node (lf 68727329366109) (lf 111060741341206) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 122606218076311) (lf 9150341748868272947224) (lf 122606218076311) (lf 122606218076311)) (node (lf 9371806279240076607646) (lf 9372080998813587701818) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6376087631) (lf 78074452492296) (lf 6376087631) (lf 6376087631)) (node (lf 3408145) (lf 108862657576996) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1204363) (lf 3293467) (lf 9224317882944665042980) (lf 1204363)) (node (lf 1319057) (lf 7379508360984463310872) (lf 1319057) (lf 1319057)) (node (lf 2105505) (lf 9298140911126400680014) (lf 2105505) (lf 2105505)) (node (lf 778329) (lf 108860778528776) (lf 778329) (lf 778329))) (node (node (lf 95117487743115) (lf 3162451) (lf 137452510462026) (lf 95117487743115)) (node (lf 90673421238059478307602444) (lf 9150296715071022415900) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 131405666967695) (lf 1157562552718147598) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735787) (lf 8781397854696597929998) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 29138736029701) (lf 3441023) (lf 29138736029701) (lf 29138736029701)) (node (lf 134702859460773) (lf 7600896314765679738910) (lf 134702859460773) (lf 134702859460773)) (node (lf 134155184308437) (lf 1157560355171254308) (lf 134155184308437) (lf 134155184308437)) (node (lf 140204310192311) (lf 1126008766681628692) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 102814874558603) (lf 8043618164838932889616) (lf 102814874558603) (lf 102814874558603)) (node (lf 16845856923) (lf 9150512901047276126260) (lf 16845856923) (lf 16845856923)) (node (lf 104576584825608357357961242) (lf 1157540566243360838) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 115457138711704186097745982) (lf 90170288537626) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 13745036271621) (lf 3309863) (lf 137450094542886) (lf 13745036271621)) (node (lf 94569275629700) (lf 9297978751853001097240) (lf 94569275629700) (lf 94569275629700)) (node (lf 117661570228418) (lf 9372081016405773746266) (lf 117661570228418) (lf 117661570228418)) (node (lf 2105565) (lf 82472767504396) (lf 2105565) (lf 2105565))) (node (node (lf 7527046286980976582794) (lf 3440993) (lf 7748542346939895201862) (lf 7527046286980976582794)) (node (lf 16040468655) (lf 6863008536317934354460) (lf 16040468655) (lf 16040468655)) (node (lf 5436465225) (lf 141303619682324) (lf 5436465225) (lf 5436465225)) (node (lf 13577380161132323012656) (lf 909805197302775822) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 1252047977422454807) (lf 954870333855924252) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 93696104730989123407757334) (lf 8043744273325080887326) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415255) (lf 141298385125414) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712114393) (lf 1108016358136594452) (lf 16712114393) (lf 16712114393))) (node (node (lf 15944730714125) (lf 8043483061248158040088) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980091067) (lf 8855401025763917086774) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956933029675210) (lf 1157560357721391178) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105597) (lf 115459056353306) (lf 2105597) (lf 2105597)))) (node (node (node (lf 110512261111941) (lf 3326259) (lf 15972810802) (lf 110512261111941)) (node (lf 26940786663433) (lf 9298059816646293913624) (lf 26940786663433) (lf 26940786663433)) (node (lf 181425459019851) (lf 1125988426656464904) (lf 181425459019851) (lf 181425459019851)) (node (lf 16712081609) (lf 9396125708) (lf 16712081609) (lf 16712081609))) (node (node (lf 927828394321764490) (lf 3482023) (lf 9003083080138081812562) (lf 927828394321764490)) (node (lf 7583703085) (lf 8043699236229295472668) (lf 7583703085) (lf 7583703085)) (node (lf 16174948553) (lf 1157540563022135318) (lf 16174948553) (lf 16174948553)) (node (lf 8121131093) (lf 891797393312530452) (lf 8121131093) (lf 8121131093))) (node (node (lf 963870386419859607) (lf 963877534855512118) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 3825655833) (lf 7822230229749414133804) (lf 3825655833) (lf 3825655833)) (node (lf 1777753) (lf 17247862834) (lf 1777753) (lf 1777753)) (node (lf 138004481663163) (lf 7748380190965030502422) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 52228882915351) (lf 9371657641756916432920) (lf 52228882915351) (lf 52228882915351)) (node (lf 8523341871) (lf 8043708259921224646714) (lf 8523341871) (lf 8523341871)) (node (lf 14832853205) (lf 1157560360137310318) (lf 14832853205) (lf 14832853205)) (node (lf 3482023) (lf 7453232293481722200100) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13624270987) (lf 3547567) (lf 135247849947186) (lf 13624270987)) (node (lf 11879653513) (lf 9372026936926361485336) (lf 11879653513) (lf 11879653513)) (node (lf 120960239378634) (lf 141296774037518) (lf 120960239378634) (lf 120960239378634)) (node (lf 7584194637) (lf 9076473702282449567758) (lf 7584194637) (lf 7584194637))) (node (node (lf 97316511015053) (lf 3539321) (lf 97316511015053) (lf 97316511015053)) (node (lf 168228903354419) (lf 8043555122140730982430) (lf 168228903354419) (lf 168228903354419)) (node (lf 8929188018558074372242) (lf 1157536165243994138) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135043461982617780) (lf 115454224252948) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 972878685320454280) (lf 1144034165206794330) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16711622825) (lf 9298077843139431333934) (lf 16711622825) (lf 16711622825)) (node (lf 16711885013) (lf 2105452) (lf 16711885013) (lf 16711885013)) (node (lf 114852675792889672121417788) (lf 134150485868566) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 105014031999119) (lf 7379472332187444281368) (lf 105014031999119) (lf 105014031999119)) (node (lf 466993) (lf 9298122895628379537484) (lf 466993) (lf 466993)) (node (lf 8523604055) (lf 1107960283042840584) (lf 8523604055) (lf 8523604055)) (node (lf 3522833) (lf 130852890460196) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1089541) (lf 3440925) (lf 9076870031144286797860) (lf 1089541)) (node (lf 29139809902597) (lf 8043591147639215128600) (lf 29139809902597) (lf 29139809902597)) (node (lf 1728707) (lf 9372062995410194464846) (lf 1728707) (lf 1728707)) (node (lf 1056861) (lf 130851011411976) (lf 1056861) (lf 1056861))) (node (node (lf 95117487743109) (lf 3293523) (lf 135254024044626) (lf 95117487743109)) (node (lf 11611185293) (lf 8043537106642709839900) (lf 11611185293) (lf 11611185293)) (node (lf 122609439694991) (lf 90170758299668) (lf 122609439694991) (lf 122609439694991)) (node (lf 140203907735727) (lf 945833992576712718) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 46732801187861) (lf 878288798956634136) (lf 46732801187861) (lf 46732801187861)) (node (lf 134152768102564) (lf 8855274911780210950174) (lf 134152768102564) (lf 134152768102564)) (node (lf 52232641470487) (lf 141298384650278) (lf 52232641470487) (lf 52232641470487)) (node (lf 1144050661371592886) (lf 1098989367538040852) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 120407194820755) (lf 9150512881256066826256) (lf 120407194820755) (lf 120407194820755)) (node (lf 4094124077) (lf 9298239976024551850036) (lf 4094124077) (lf 4094124077)) (node (lf 138003542139083) (lf 1157559257941311558) (lf 138003542139083) (lf 138003542139083)) (node (lf 140204578824383) (lf 9076536759274302636058) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 22541666230281) (lf 3506473) (lf 9076689888258703278118) (lf 22541666230281)) (node (lf 30239724216359) (lf 7896044216647034552344) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027399367) (lf 88520216551438) (lf 14027399367) (lf 14027399367)) (node (lf 1777825) (lf 90169349013516) (lf 1777825) (lf 1777825))) (node (node (lf 25840603766799) (lf 3539297) (lf 9002956972751445442630) (lf 25840603766799)) (node (lf 11745419407) (lf 9371765730346996776988) (lf 11745419407) (lf 11745419407)) (node (lf 7583965261) (lf 141304022384660) (lf 7583965261) (lf 7583965261)) (node (lf 1153054011731607728) (lf 1098956382189486094) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 100615582834835) (lf 981891931754414110) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015642742935) (lf 9371927861033094037534) (lf 105015642742935) (lf 105015642742935)) (node (lf 118211661586583) (lf 1157559255793827878) (lf 118211661586583) (lf 118211661586583)) (node (lf 69827377979483) (lf 84672461881366) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 85837127663781805736280076) (lf 6641539518842936737816) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12684992669) (lf 9150566945342316298294) (lf 12684992669) (lf 12684992669)) (node (lf 9224362949183415074970) (lf 1098993768604794962) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195139) (lf 135250265948186) (lf 3195139) (lf 3195139)))) (node (node (node (lf 110512261243017) (lf 3506487) (lf 909835981346619442) (lf 110512261243017)) (node (lf 101716168335525) (lf 9371864807339775852568) (lf 101716168335525) (lf 101716168335525)) (node (lf 120410282221707) (lf 725164211797442572) (lf 120410282221707) (lf 120410282221707)) (node (lf 16644964552) (lf 137448349712396) (lf 16644964552) (lf 16644964552))) (node (node (lf 1187857) (lf 3211639) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 8855419025868775440412) (lf 11879702701) (lf 11879702701)) (node (lf 50033618231379) (lf 1098966829831716886) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727329169461) (lf 11006148628) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 48929945346057) (lf 981894683016511560) (lf 48929945346057) (lf 48929945346057)) (node (lf 8120639541) (lf 9371864818334892130348) (lf 8120639541) (lf 8120639541)) (node (lf 5973401625) (lf 141303753916466) (lf 5973401625) (lf 5973401625)) (node (lf 9372081034554964132026) (lf 10066739222) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 34636696838159) (lf 6862945483724127797272) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819325087) (lf 8043744288718243676218) (lf 12819325087) (lf 12819325087)) (node (lf 14832804045) (lf 1157560360539963508) (lf 14832804045) (lf 14832804045)) (node (lf 3178761) (lf 9224119724561060380708) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1155085) (lf 3293511) (lf 111063962566726) (lf 1155085)) (node (lf 11745468555) (lf 6346391615862070296604) (lf 11745468555) (lf 11745468555)) (node (lf 120960038027404) (lf 909815644944941070) (lf 120960038027404) (lf 120960038027404)) (node (lf 8389501005) (lf 90169483231246) (lf 8389501005) (lf 8389501005))) (node (node (lf 114908697043081) (lf 3277179) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339638579237) (lf 6715425577628246376478) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135158293) (lf 1098966830100152346) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528440148023) (lf 13556596756) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 50031738724379) (lf 5829873768000938803216) (lf 50031738724379) (lf 50031738724379)) (node (lf 67624059232283) (lf 9298086850338686091310) (lf 67624059232283) (lf 67624059232283)) (node (lf 16711884953) (lf 16375513121) (lf 16711884953) (lf 16711884953)) (node (lf 1153060609606975676) (lf 8781541974282720559126) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 8191075032088930599054) (lf 6715398552731947221016) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1564849) (lf 9298239989218691383372) (lf 1564849) (lf 1564849)) (node (lf 8523603999) (lf 82472499068936) (lf 8523603999) (lf 8523603999)) (node (lf 3227927) (lf 7453376408669798318116) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1409392645) (lf 3490079) (lf 11140481062) (lf 1409392645)) (node (lf 3557072901) (lf 6863008534118911098904) (lf 3557072901) (lf 3557072901)) (node (lf 1468220762757857351) (lf 9372081013107238862932) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 106390194915959185433296928) (lf 8781559980984648679432) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 112711552868493) (lf 3539285) (lf 16509747308) (lf 112711552868493)) (node (lf 846773498580074636) (lf 6715398554930970476572) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 131406606491791) (lf 1056788) (lf 131406606491791) (lf 131406606491791)) (node (lf 140203773255855) (lf 108861181181966) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10182981059645284720644) (lf 878301993096364056) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 31339772796951) (lf 8043681222930297585694) (lf 31339772796951) (lf 31339772796951)) (node (lf 65427317907527) (lf 17248337958) (lf 65427317907527) (lf 65427317907527)) (node (lf 66528440393785) (lf 1098993765584617492) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 120409073868947) (lf 5829873772398985314328) (lf 120409073868947) (lf 120409073868947)) (node (lf 4094074909) (lf 9297996782744185028662) (lf 4094074909) (lf 4094074909)) (node (lf 138003676356819) (lf 1157562556476244038) (lf 138003676356819) (lf 138003676356819)) (node (lf 9445881521099197104318) (lf 7748380193164053757978) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 9740205143287027277828) (lf 3457325) (lf 9076743931454231822374) (lf 9740205143287027277828)) (node (lf 161631833538599) (lf 9371783742546483036184) (lf 161631833538599) (lf 161631833538599)) (node (lf 13490512009) (lf 1157502079175065608) (lf 13490512009) (lf 13490512009)) (node (lf 1990891) (lf 747674511205515276) (lf 1990891) (lf 1990891))) (node (node (lf 1215997190170869775) (lf 3260783) (lf 9224480031222948347974) (lf 1215997190170869775)) (node (lf 16040452239) (lf 7822257242551085383708) (lf 16040452239) (lf 16040452239)) (node (lf 7583965201) (lf 88520752775190) (lf 7583965201) (lf 7583965201)) (node (lf 16846348531) (lf 82466727706644) (lf 16846348531) (lf 16846348531))) (node (node (lf 118209782161559) (lf 981891932828155950) (lf 118209782161559) (lf 118209782161559)) (node (lf 855785096552431766) (lf 9371765736944066543656) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 135804653068439) (lf 1157562554328760358) (lf 135804653068439) (lf 135804653068439)) (node (lf 1702429936701104218) (lf 738672805616582678) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 121508719730843) (lf 7526983234382605828120) (lf 121508719730843) (lf 121508719730843)) (node (lf 4228341815) (lf 9298276005921082507318) (lf 4228341815) (lf 4228341815)) (node (lf 6241869901) (lf 1157562557281550418) (lf 6241869901) (lf 6241869901)) (node (lf 3260675) (lf 891797395863027738) (lf 3260675) (lf 3260675)))) (node (node (node (lf 900812294652502148) (lf 3522875) (lf 1107994367903711282) (lf 900812294652502148)) (node (lf 101716168335497) (lf 9150512885654113337368) (lf 101716168335497) (lf 101716168335497)) (node (lf 8634058123378647646346) (lf 17248124940) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136355549610152) (lf 78072573493262) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 44531361898505) (lf 3309943) (lf 44531361898505) (lf 44531361898505)) (node (lf 11879686313) (lf 9372026939125384740892) (lf 11879686313) (lf 11879686313)) (node (lf 120410953392339) (lf 1125988427595989014) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664576181) (lf 1071946878649925652) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 101715094462601) (lf 981897981551394894) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416639157) (lf 9372026947921477763116) (lf 12416639157) (lf 12416639157)) (node (lf 8120901705) (lf 13556596769) (lf 8120901705) (lf 8120901705)) (node (lf 68727732084845) (lf 1071939182068645910) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 86441664369572614550798350) (lf 7822176175558769311768) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 17114325175) (lf 9150566947541339553850) (lf 17114325175) (lf 17114325175)) (node (lf 14832738461) (lf 76974940848136) (lf 14832738461) (lf 14832738461)) (node (lf 3211535) (lf 945846087204618276) (lf 3211535) (lf 3211535)))) (node (node (node (lf 42333143965709) (lf 3195211) (lf 134153707094086) (lf 42333143965709)) (node (lf 15772115083) (lf 6862900449926877265948) (lf 15772115083) (lf 15772115083)) (node (lf 61028197556295) (lf 141296774512654) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826572574799) (lf 8781388847497343172622) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7674638256168252850312) (lf 3391869) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 29140480991253) (lf 8043591150937750011934) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544308438262509879316) (lf 747687708901818404) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1684415537855774774) (lf 16375513108) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1270064576834273307) (lf 9371648630159615164432) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 94905178124558541550665754) (lf 9371927869829187059758) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52232909905995) (lf 16510099574) (lf 52232909905995) (lf 52232909905995)) (node (lf 2089087) (lf 9076743922658138800150) (lf 2089087) (lf 2089087))) (node (node (lf 1318945) (lf 7600842268271616311320) (lf 1318945) (lf 1318945)) (node (lf 1548465) (lf 9372081008709192351820) (lf 1548465) (lf 1548465)) (node (lf 14967070879) (lf 8781388844198808289288) (lf 14967070879) (lf 14967070879)) (node (lf 3408153) (lf 9224263839749136498724) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 1138821) (lf 3195163) (lf 8781596025174830497828) (lf 1138821)) (node (lf 1319071) (lf 9297942723055982067736) (lf 1319071) (lf 1319071)) (node (lf 2105529) (lf 9371909873022863589454) (lf 2105529) (lf 2105529)) (node (lf 14966972575) (lf 9076545756577952743432) (lf 14966972575) (lf 14966972575))) (node (node (lf 9887797112474236461060) (lf 3391821) (lf 130855440597066) (lf 9887797112474236461060)) (node (lf 128655344124042) (lf 7895918118056491204636) (lf 128655344124042) (lf 128655344124042)) (node (lf 114912858300559) (lf 1107974028549603342) (lf 114912858300559) (lf 114912858300559)) (node (lf 1648379043718479918) (lf 7305658328797149446158) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 115459056910483) (lf 3539325) (lf 115459056910483) (lf 115459056910483)) (node (lf 93091568025198314593337380) (lf 9371765731446508404766) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269854716114) (lf 1157555957124677668) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905775308983) (lf 1071965570347876372) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 120407194837147) (lf 7527091316375616405520) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325083) (lf 9297996781644673400884) (lf 12819325083) (lf 12819325083)) (node (lf 50033349713947) (lf 909835987185123398) (lf 50033349713947) (lf 50033349713947)) (node (lf 69826975227999) (lf 9224480004834669281302) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 11074117765) (lf 3211559) (lf 130853024677926) (lf 11074117765)) (node (lf 99517413499013) (lf 7896026202248525037592) (lf 99517413499013) (lf 99517413499013)) (node (lf 963883583378350274) (lf 9372081014206750490710) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1826977) (lf 9395404812) (lf 1826977) (lf 1826977))) (node (node (lf 6346382602072256233604) (lf 3318163) (lf 135256305746036) (lf 6346382602072256233604)) (node (lf 11142328850567662002190) (lf 8043591149838238384156) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 8781650092566125265038) (lf 10805411860) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1144045712696787118) (lf 134149948997646) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 47832447000599) (lf 981891931351760920) (lf 47832447000599) (lf 47832447000599)) (node (lf 65425170161687) (lf 9150512888952648220702) (lf 65425170161687) (lf 65425170161687)) (node (lf 119311441748167) (lf 945847192018108454) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775554745) (lf 135247849947156) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 8043618171440365453450) (lf 6862891440528599253016) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12685107381) (lf 9150512902146787754038) (lf 12685107381) (lf 12685107381)) (node (lf 120410684874907) (lf 1071967772794011722) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056889) (lf 1071941381091901466) (lf 1056889) (lf 1056889)))) (node (node (node (lf 110510650499205) (lf 3227955) (lf 13556596786) (lf 110510650499205)) (node (lf 1384489) (lf 8043681219631762702360) (lf 1384489) (lf 1384489)) (node (lf 50033081294923) (lf 141296371859464) (lf 50033081294923) (lf 50033081294923)) (node (lf 892965) (lf 108861046964236) (lf 892965) (lf 892965))) (node (node (lf 96217938911371) (lf 3408241) (lf 1126010965705195594) (lf 96217938911371)) (node (lf 3288719377) (lf 9297996768450533867548) (lf 3288719377) (lf 3288719377)) (node (lf 14027432137) (lf 1157533965952270358) (lf 14027432137) (lf 14027432137)) (node (lf 8389599349) (lf 1107967979624251412) (lf 8389599349) (lf 8389599349))) (node (node (lf 819742003801809042) (lf 1116999922052169780) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1107989974220062870) (lf 8043708250025619996712) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076770979996205891734) (lf 141300800766002) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204713140443) (lf 9076536757075279380502) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1302559) (lf 8855148807692109463576) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 9298077849736501100602) (lf 4228309023) (lf 4228309023)) (node (lf 6241820701) (lf 137449758998636) (lf 6241820701) (lf 6241820701)) (node (lf 3350935) (lf 747687701452734500) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13624254603) (lf 3473729) (lf 1108000964973576242) (lf 13624254603)) (node (lf 101716168319113) (lf 9150548914451132366872) (lf 101716168319113) (lf 101716168319113)) (node (lf 12249124504285802504204) (lf 1157507577135939598) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 2056427) (lf 675618012786769934) (lf 2056427) (lf 2056427))) (node (node (lf 82209907429036952849072136) (lf 3449251) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16174686353) (lf 7379454321087469649950) (lf 16174686353) (lf 16174686353)) (node (lf 133605361344659) (lf 10805788698) (lf 133605361344659) (lf 133605361344659)) (node (lf 1135043461982863540) (lf 409620) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 972865490711134344) (lf 981902379597906006) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12416622745) (lf 9297996778346138517550) (lf 12416622745) (lf 12416622745)) (node (lf 16711885015) (lf 884769) (lf 16711885015) (lf 16711885015)) (node (lf 68727329366077) (lf 115458787917846) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 105014032031887) (lf 9297915701458217795608) (lf 105014032031887) (lf 105014032031887)) (node (lf 516153) (lf 9372026963314640552008) (lf 516153) (lf 516153)) (node (lf 8523604059) (lf 9126969352) (lf 8523604059) (lf 8523604059)) (node (lf 3440913) (lf 111061680865316) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1597579) (lf 3326235) (lf 1071946878650515492) (lf 1597579)) (node (lf 1351717) (lf 7600869289869380583448) (lf 1351717) (lf 1351717)) (node (lf 9445588753034933305504) (lf 9371927887421373104206) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778321) (lf 111059801817096) (lf 778321) (lf 778321))) (node (node (lf 95118293049483) (lf 3195219) (lf 14093746258) (lf 95118293049483)) (node (lf 11879686309) (lf 9297870667660967264284) (lf 11879686309) (lf 11879686309)) (node (lf 122609439695047) (lf 141297310679060) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507192090831) (lf 9529868302) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 46730922074117) (lf 3473791) (lf 46730922074117) (lf 46730922074117)) (node (lf 103366442524836) (lf 7822257243650597011486) (lf 103366442524836) (lf 103366442524836)) (node (lf 1761367) (lf 1125990077601628196) (lf 1761367) (lf 1761367)) (node (lf 1144050661371822294) (lf 945866977925742612) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 120407060603019) (lf 8043699229632225706000) (lf 120407060603019) (lf 120407060603019)) (node (lf 1126004373065261210) (lf 9298086853637220974644) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 121510733439179) (lf 141300532609094) (lf 121510733439179) (lf 121510733439179)) (node (lf 115457138711701987074490430) (lf 7453223280784909303834) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 22541129293829) (lf 3326247) (lf 7453376409769309945894) (lf 22541129293829)) (node (lf 98967322140804) (lf 9371765728147973521432) (lf 98967322140804) (lf 98967322140804)) (node (lf 1646665) (lf 9372063014101892137072) (lf 1646665) (lf 1646665)) (node (lf 1810593) (lf 84671790792716) (lf 1810593) (lf 1810593))) (node (node (lf 7527046286980775231620) (lf 3473761) (lf 9076707920249398837318) (lf 7527046286980775231620)) (node (lf 97318524477583) (lf 7527091322972686172188) (lf 97318524477583) (lf 97318524477583)) (node (lf 7583965263) (lf 135250735710228) (lf 7583965263) (lf 7583965263)) (node (lf 13577380161132188794928) (lf 945833994321805326) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 1252047979033067543) (lf 981891931620196380) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 101717107859607) (lf 8855419026968287068190) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976631495) (lf 1071947981584711718) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712114361) (lf 1126030756914511892) (lf 16712114361) (lf 16712114361))) (node (node (lf 85835946946058649289785356) (lf 6198817661073102192664) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12685058221) (lf 9150548930943806783542) (lf 12685058221) (lf 12685058221)) (node (lf 8191345281055680184474) (lf 1157562556744679498) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105593) (lf 10335649818) (lf 2105593) (lf 2105593)))) (node (node (node (lf 92919001391241) (lf 3391797) (lf 16375513138) (lf 92919001391241)) (node (lf 10920724719606218145800) (lf 9371846792941266337816) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 120410416455883) (lf 88520081440780) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712081577) (lf 130851279847436) (lf 16712081577) (lf 16712081577))) (node (node (lf 927837190414786698) (lf 3506545) (lf 1099009158747635820) (lf 927837190414786698)) (node (lf 3288670225) (lf 9371864809538799108124) (lf 3288670225) (lf 3288670225)) (node (lf 14027399313) (lf 88520753250326) (lf 14027399313) (lf 14027399313)) (node (lf 8121131061) (lf 84669643309076) (lf 8121131061) (lf 8121131061))) (node (node (lf 963870386419851410) (lf 981891933365026870) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8120639543) (lf 9371765739143089799212) (lf 8120639543) (lf 8120639543)) (node (lf 5973401685) (lf 141303216980018) (lf 5973401685) (lf 5973401685)) (node (lf 9372081034555501134042) (lf 747680008763654166) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 34636696870927) (lf 6420223625954293252120) (lf 34636696870927) (lf 34636696870927)) (node (lf 8523341855) (lf 9298086856935755857978) (lf 8523341855) (lf 8523341855)) (node (lf 14832853197) (lf 1126030759531855982) (lf 14832853197) (lf 14832853197)) (node (lf 3514795) (lf 7748380198661611896868) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1269899) (lf 3211591) (lf 137447141638194) (lf 1269899)) (node (lf 12416524425) (lf 9372062965723380514840) (lf 12416524425) (lf 12416524425)) (node (lf 990906280989769868) (lf 10805690382) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 68727060930637) (lf 84671925010446) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 97316511015049) (lf 3187075) (lf 97316511015049) (lf 97316511015049)) (node (lf 168229171789875) (lf 6862972508620426952734) (lf 168229171789875) (lf 168229171789875)) (node (lf 8929206032956583854226) (lf 1157540563290570778) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2023543) (lf 135247849472020) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 1144046259834699888) (lf 1269787) (lf 1269787)) (node (lf 16711622809) (lf 7896134300734210031662) (lf 16711622809) (lf 16711622809)) (node (lf 14564368537) (lf 15973228654) (lf 14564368537) (lf 14564368537)) (node (lf 114852675792886373586534460) (lf 135249997512726) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 122606218043535) (lf 7600833261072361553944) (lf 122606218043535) (lf 122606218043535)) (node (lf 96718788214909369626001440) (lf 8855419052257054507084) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376054815) (lf 1125974681820758024) (lf 6376054815) (lf 6376054815)) (node (lf 3178773) (lf 134151425392676) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 872488965) (lf 3490077) (lf 9224443983734231646244) (lf 872488965)) (node (lf 3557105701) (lf 9150395792063801491480) (lf 3557105701) (lf 3557105701)) (node (lf 1630279) (lf 9372081009808703979598) (lf 1630279) (lf 1630279)) (node (lf 729169) (lf 134149546344456) (lf 729169) (lf 729169))) (node (node (lf 112709673787525) (lf 3342675) (lf 137453047332946) (lf 112709673787525)) (node (lf 12684992653) (lf 6862963500321660567580) (lf 12684992653) (lf 12684992653)) (node (lf 131405532717199) (lf 141298250317844) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507191861423) (lf 78072573739022) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 46732801122309) (lf 878294296514854936) (lf 46732801122309) (lf 46732801122309)) (node (lf 134153036538020) (lf 9150422816960100646942) (lf 134153036538020) (lf 134153036538020)) (node (lf 65426781003847) (lf 11140382753) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144050111280234678) (lf 1107996566926999572) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 102815008776331) (lf 9371873810140984098832) (lf 102815008776331) (lf 102815008776331)) (node (lf 4094124061) (lf 9372026952319524274228) (lf 4094124061) (lf 4094124061)) (node (lf 121510733373595) (lf 1107994370789785670) (lf 121510733373595) (lf 121510733373595)) (node (lf 140204310257855) (lf 9224110711864247484442) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 40133852274697) (lf 3375405) (lf 7748542329347709157414) (lf 40133852274697)) (node (lf 1324087980348211239) (lf 8043618169236979400728) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 114912455614601) (lf 141301337702433) (lf 114912455614601) (lf 114912455614601)) (node (lf 2105553) (lf 8781388846397831544844) (lf 2105553) (lf 2105553))) (node (node (lf 43432789811215) (lf 3391845) (lf 9224317901636362715206) (lf 43432789811215)) (node (lf 16040452263) (lf 7379535384781250838556) (lf 16040452263) (lf 16040452263)) (node (lf 5436448785) (lf 1157509776696098838) (lf 5436448785) (lf 5436448785)) (node (lf 16577896691) (lf 1107963581578444814) (lf 16577896691) (lf 16577896691))) (node (node (lf 118207768879251) (lf 963877533915988008) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802505322663) (lf 9372026940224896368670) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116164759) (lf 1107976778603741222) (lf 135804116164759) (lf 135804116164759)) (node (lf 69827377979451) (lf 693636813235109910) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 85837127663781805736230924) (lf 6715326495137909162008) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16980091053) (lf 9298140897932261146678) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956382669815962) (lf 1157559258746617938) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3219847) (lf 137449289236506) (lf 3219847) (lf 3219847)))) (node (node (node (lf 756688309946753156) (lf 3522871) (lf 945864778902454322) (lf 756688309946753156)) (node (lf 92919941079177) (lf 7822347312344609701912) (lf 92919941079177) (lf 92919941079177)) (node (lf 120410416439435) (lf 1157509776025010188) (lf 120410416439435) (lf 120410416439435)) (node (lf 16644964520) (lf 738668406630416398) (lf 16644964520) (lf 16644964520))) (node (node (lf 9346855575561) (lf 3228023) (lf 9346855575561) (lf 9346855575561)) (node (lf 11879702697) (lf 9150566931048665137180) (lf 11879702697) (lf 11879702697)) (node (lf 185823237144659) (lf 1157559254720086038) (lf 185823237144659) (lf 185823237144659)) (node (lf 7852433461) (lf 891802890870751252) (lf 7852433461) (lf 7852433461))) (node (node (lf 84628054252200188107210772) (lf 981896882039767116) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 3825541145) (lf 8043708252224643252268) (lf 3825541145) (lf 3825541145)) (node (lf 5973385289) (lf 141304022384690) (lf 5973385289) (lf 5973385289)) (node (lf 9298289549712696230074) (lf 891795194289471510) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 52228882882575) (lf 7379454317788934766616) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114325179) (lf 9298122885732774887482) (lf 17114325179) (lf 17114325179)) (node (lf 16980353237) (lf 1126035157578367094) (lf 16980353237) (lf 16980353237)) (node (lf 3211529) (lf 11006263332) (lf 3211529) (lf 3211529)))) (node (node (node (lf 15944059559941) (lf 3342663) (lf 115462009143366) (lf 15944059559941)) (node (lf 15772016813) (lf 6420178592157042720796) (lf 15772016813) (lf 15772016813)) (node (lf 120960239378572) (lf 1157536164438687758) (lf 120960239378572) (lf 120960239378572)) (node (lf 8389500973) (lf 7453223274187839537166) (lf 8389500973) (lf 8389500973))) (node (node (lf 6493974569610265067656) (lf 3309947) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 31339638579221) (lf 6862999530218191224862) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544308438262711230546) (lf 1157559254988521498) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 69826975031351) (lf 14093533204) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 50031738740763) (lf 6715317483540607893520) (lf 50031738740763) (lf 50031738740763)) (node (lf 67624193450035) (lf 9371873826633658515502) (lf 67624193450035) (lf 67624193450035)) (node (lf 1794139) (lf 16375881844) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345000124) (lf 9002902903167637831702) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8191210140627843104918) (lf 6862972505321892069400) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1564833) (lf 9372026965513663807564) (lf 1564833) (lf 1564833)) (node (lf 14967070935) (lf 84671522357256) (lf 14967070935) (lf 14967070935)) (node (lf 3277079) (lf 7748524313849688014884) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 2483134469) (lf 3522847) (lf 108862791794726) (lf 2483134469)) (node (lf 10773132750418941878276) (lf 7379517368183718068248) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 179225630408775) (lf 9298140915524447191126) (lf 179225630408775) (lf 179225630408775)) (node (lf 1827037) (lf 78074720927756) (lf 1827037) (lf 1827037))) (node (node (lf 95118293049477) (lf 3359063) (lf 16778215532) (lf 95118293049477)) (node (lf 1433647) (lf 6862972507520915324956) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297862) (lf 2105364) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1144046262788374734) (lf 111060204470286) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 10182981059645553156100) (lf 900827138058944536) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 65425170161715) (lf 8043699237328807100446) (lf 65425170161715) (lf 65425170161715)) (node (lf 65427317907479) (lf 891803996489564198) (lf 65427317907479) (lf 65427317907479)) (node (lf 113643749955258445950812216) (lf 1108000964973576212) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 6862900449933387776138) (lf 6198808653873847435288) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8389107765) (lf 9371864823832450269238) (lf 8389107765) (lf 8389107765)) (node (lf 122610245066907) (lf 945866983227408458) (lf 122610245066907) (lf 122610245066907)) (node (lf 9445881518900173848766) (lf 747682207786909722) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 9740205152083120300036) (lf 3506477) (lf 9224317884044176670758) (lf 9740205152083120300036)) (node (lf 100617059377319) (lf 7527172385566955733016) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027399305) (lf 141296371138568) (lf 14027399305) (lf 14027399305)) (node (lf 1925315) (lf 9224119711366920847372) (lf 1925315) (lf 1925315))) (node (node (lf 1216014782356914191) (lf 3285391) (lf 945866979670638666) (lf 1216014782356914191)) (node (lf 105015105872015) (lf 7896044218846057807900) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448525) (lf 141297310908438) (lf 14027448525) (lf 14027448525)) (node (lf 16577880275) (lf 10066509844) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615985488019) (lf 878301994975412276) (lf 100615985488019) (lf 100615985488019)) (node (lf 1107989974287311014) (lf 8043618178033072422952) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 135804116066455) (lf 1318962) (lf 135804116066455) (lf 135804116066455)) (node (lf 1702429936701104186) (lf 90170020102166) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 846764701413228684) (lf 7600770210677578252312) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 4228341807) (lf 9372062982216054931510) (lf 4228341807) (lf 4228341807)) (node (lf 8389369947) (lf 141303216980076) (lf 8389369947) (lf 8389369947)) (node (lf 3285391) (lf 9224263834251578359834) (lf 3285391) (lf 3285391)))) (node (node (node (lf 900812294652559497) (lf 3350935) (lf 1071967769371164722) (lf 900812294652559497)) (node (lf 12416524455) (lf 9298086838244058185752) (lf 12416524455) (lf 12416524455)) (node (lf 8634058124478159274122) (lf 141296640294924) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846282987) (lf 1071934784021889038) (lf 16846282987) (lf 16846282987))) (node (node (lf 26939175837705) (lf 3342711) (lf 26939175837705) (lf 26939175837705)) (node (lf 11879686289) (lf 9372080982320913285148) (lf 11879686289) (lf 11879686289)) (node (lf 133605092925651) (lf 1157562553255018518) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104933028053) (lf 1098968476816801812) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 119307280507017) (lf 1135020368882270286) (lf 119307280507017) (lf 119307280507017)) (node (lf 12416639145) (lf 9372080991117006307372) (lf 12416639145) (lf 12416639145)) (node (lf 5973286937) (lf 13557309514) (lf 5973286937) (lf 5973286937)) (node (lf 68727732084829) (lf 1107967979624480790) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 86441664369572614550765582) (lf 7895963151853741735960) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819226783) (lf 9298140900131284402234) (lf 12819226783) (lf 12819226783)) (node (lf 16980353181) (lf 9076428662987640897544) (lf 16980353181) (lf 16980353181)) (node (lf 3244303) (lf 1071946878650040356) (lf 3244303) (lf 3244303)))) (node (node (node (lf 42334217707533) (lf 3244363) (lf 135253218738246) (lf 42334217707533)) (node (lf 102266259734666) (lf 7379409283991684235292) (lf 102266259734666) (lf 102266259734666)) (node (lf 43435743043599) (lf 1071945231530573838) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826572574767) (lf 9002749776382260445198) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7674638256168252833928) (lf 3416479) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 64324987412517) (lf 6863008537417445982238) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544308438262711230484) (lf 11007172644) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 140204444672243) (lf 16509747220) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1270064576834289691) (lf 6862900443329807499280) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 11585104751533025091610) (lf 9372026949020989390894) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 52232909905947) (lf 17248993398) (lf 52232909905947) (lf 52232909905947)) (node (lf 69827243729007) (lf 1071939182069121046) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 270367) (lf 7822203197156533583896) (lf 270367) (lf 270367)) (node (lf 1548449) (lf 8043744299713359953998) (lf 1548449) (lf 1548449)) (node (lf 14967038159) (lf 9224110701968642834440) (lf 14967038159) (lf 14967038159)) (node (lf 3424537) (lf 7748542328248197529636) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 1204357) (lf 3244315) (lf 9002956954059747770404) (lf 1204357)) (node (lf 1319069) (lf 9371729699350954491928) (lf 1319069) (lf 1319069)) (node (lf 1450145) (lf 8855419053356566134862) (lf 1450145) (lf 1450145)) (node (lf 17114587295) (lf 9224119709167897591816) (lf 17114587295) (lf 17114587295))) (node (node (lf 9887797121270329483268) (lf 3457357) (lf 134153975529546) (lf 9887797121270329483268)) (node (lf 1417261) (lf 8043492070646436053020) (lf 1417261) (lf 1417261)) (node (lf 131405666967751) (lf 1157560353694859278) (lf 131405666967751) (lf 131405666967751)) (node (lf 13503584177088541343790) (lf 7453232281387094294542) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 29139004497941) (lf 3359103) (lf 29139004497941) (lf 29139004497941)) (node (lf 93091568025198314593222676) (lf 7379535385880762466334) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134154915848402) (lf 1157559255659610148) (lf 134154915848402) (lf 134154915848402)) (node (lf 140204310421719) (lf 1098987168514752532) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 102814874558611) (lf 7896026197850478526480) (lf 102814874558611) (lf 102814874558611)) (node (lf 16845889723) (lf 7822338320538517733428) (lf 16845889723) (lf 16845889723)) (node (lf 67626072694811) (lf 1157536168196784198) (lf 67626072694811) (lf 67626072694811)) (node (lf 115457138711704186634747966) (lf 6125057707475405668378) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 90169349832837) (lf 3227943) (lf 134151559610406) (lf 90169349832837)) (node (lf 810742502202318980) (lf 8043600154838469885976) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 113263121064130) (lf 9298239996915272777818) (lf 113263121064130) (lf 113263121064130)) (node (lf 1810649) (lf 1107962482066096140) (lf 1810649) (lf 1810649))) (node (node (lf 7526974222789667537028) (lf 3375457) (lf 137455329034356) (lf 7526974222789667537028)) (node (lf 11879702695) (lf 9297969746852769595420) (lf 11879702695) (lf 11879702695)) (node (lf 8781650092016033906830) (lf 17247862804) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 135249460641806) (lf 1974385) (lf 1974385))) (node (node (lf 47832447049751) (lf 878288799225069596) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424633159703) (lf 9371873817837565493278) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415303) (lf 1157540564095877158) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130777) (lf 137447141638164) (lf 16712130777) (lf 16712130777))) (node (node (lf 8043618172539877081226) (lf 7379400274593406222360) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12685107373) (lf 9298086854736732602422) (lf 12685107373) (lf 12685107373)) (node (lf 138003407855771) (lf 1157555959674814538) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056881) (lf 108861986488346) (lf 1056881) (lf 1056881)))) (node (node (node (lf 92919001325701) (lf 3277107) (lf 14093533234) (lf 92919001325701)) (node (lf 26940786663461) (lf 8855337958876459368472) (lf 26940786663461) (lf 26940786663461)) (node (lf 181424653697099) (lf 1157559253780561928) (lf 181424653697099) (lf 181424653697099)) (node (lf 958501) (lf 111060070252556) (lf 958501) (lf 958501))) (node (node (lf 113811198828687) (lf 3441009) (lf 9076870052035007725642) (lf 113811198828687)) (node (lf 7583703087) (lf 9371783744745506291740) (lf 7583703087) (lf 7583703087)) (node (lf 16174948557) (lf 1157536164975558678) (lf 16174948557) (lf 16174948557)) (node (lf 68727597867093) (lf 1125982378402168852) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 963857191877664914) (lf 1135014320561684532) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1515577) (lf 9372026945722454507560) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061472918) (lf 141301337702450) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204578660539) (lf 91269531746326) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 17044242358287) (lf 9150296712871999160344) (lf 17044242358287) (lf 17044242358287)) (node (lf 8523341879) (lf 9371864826031473524794) (lf 8523341879) (lf 8523341879)) (node (lf 8389369933) (lf 141304022384748) (lf 8389369933) (lf 8389369933)) (node (lf 3416479) (lf 91270471270436) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10403045515) (lf 3506497) (lf 1126015363751493682) (lf 10403045515)) (node (lf 12416524453) (lf 9371909843336049639448) (lf 12416524453) (lf 12416524453)) (node (lf 114912724082829) (lf 1157509776159227918) (lf 114912724082829) (lf 114912724082829)) (node (lf 1925323) (lf 82472901722126) (lf 1925323) (lf 1925323))) (node (node (lf 82209907429036952849055752) (lf 3473785) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8855234388183685070992) (lf 8043537107742221467678) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8929206034056162730178) (lf 891801247240732698) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1117027414004367540) (lf 108856349179924) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 972878685320454294) (lf 1080983770423492698) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 16711622837) (lf 9371783754641110941742) (lf 16711622837) (lf 16711622837)) (node (lf 14564384921) (lf 1319020) (lf 14564384921) (lf 14564384921)) (node (lf 114852675792889672658419804) (lf 10067214358) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 122606218076303) (lf 9371702677753190219800) (lf 122606218076303) (lf 122606218076303)) (node (lf 516145) (lf 9372081006510169096264) (lf 516145) (lf 516145)) (node (lf 6376087583) (lf 891787497707831304) (lf 6376087583) (lf 6376087583)) (node (lf 3457297) (lf 115459727441956) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597587) (lf 3375389) (lf 1125990074984267812) (lf 1597587)) (node (lf 29140078370853) (lf 7822230218754297856024) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630403) (lf 9298239990318203011150) (lf 1630403) (lf 1630403)) (node (lf 761945) (lf 115457848393736) (lf 761945) (lf 761945))) (node (node (lf 112710479093899) (lf 3227987) (lf 130855977467986) (lf 112710479093899)) (node (lf 11879686285) (lf 9371657643955939688476) (lf 11879686285) (lf 11879686285)) (node (lf 131405532717255) (lf 88521021014036) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507192090799) (lf 891790796242960398) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 46732801155093) (lf 3506559) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098981675520925860) (lf 7896044219945569435678) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 48934106587159) (lf 1157562554194542628) (lf 48934106587159) (lf 48934106587159)) (node (lf 1144050661371822262) (lf 111057922768916) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 120409073885339) (lf 9371864802941729341456) (lf 120409073885339) (lf 120409073885339)) (node (lf 1548349) (lf 9298113875234985246772) (lf 1548349) (lf 1548349)) (node (lf 138003542139091) (lf 1071965573770756166) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204578889967) (lf 7748371185964799000602) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 40133315338245) (lf 3424553) (lf 7748524314949199642662) (lf 40133315338245)) (node (lf 98967590576260) (lf 7379535382582227583000) (lf 98967590576260) (lf 98967590576260)) (node (lf 48933166964745) (lf 9372081028500401651824) (lf 48933166964745) (lf 48933166964745)) (node (lf 1777873) (lf 7748326142271943819276) (lf 1777873) (lf 1777873))) (node (node (lf 7527046286980976582788) (lf 3490145) (lf 9224281872839343685702) (lf 7527046286980976582788)) (node (lf 131403519221927) (lf 7896026204447548293148) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436465169) (lf 141303753916436) (lf 5436465169) (lf 5436465169)) (node (lf 16175194321) (lf 9002956941965119864846) (lf 16175194321) (lf 16175194321))) (node (node (lf 1252047979033116695) (lf 878300893987373086) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 135802102669479) (lf 9150566932148176764958) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653068499) (lf 1157555957258895398) (lf 135804653068499) (lf 135804653068499)) (node (lf 9445854497302812229816) (lf 1108019656671526932) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 85837127537679366701088780) (lf 6346391613663047041048) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12685058205) (lf 9298122883533751631926) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956933029675162) (lf 141301337915474) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105585) (lf 130852219371546) (lf 2105585) (lf 2105585)))) (node (node (node (lf 110511187435657) (lf 3424565) (lf 16509747250) (lf 110511187435657)) (node (lf 10920724719606218129416) (lf 7600977376260437671960) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 129206509478091) (lf 141296639574028) (lf 129206509478091) (lf 129206509478091)) (node (lf 16174882985) (lf 134149814779916) (lf 16174882985) (lf 16174882985))) (node (node (lf 927837191354318991) (lf 3539313) (lf 1108019656671527020) (lf 927837191354318991)) (node (lf 7583703081) (lf 8043708243428550230044) (lf 7583703081) (lf 7583703081)) (node (lf 16174948497) (lf 141297311383574) (lf 16174948497) (lf 16174948497)) (node (lf 66528305913909) (lf 1071941381091704852) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1253401) (lf 1144021519950659638) (lf 1253401) (lf 1253401)) (node (lf 3825639465) (lf 8043618180232095678508) (lf 3825639465) (lf 3825639465)) (node (lf 5973401673) (lf 141303619682354) (lf 5973401673) (lf 5973401673)) (node (lf 9372081034555501134010) (lf 8781397859094644441110) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 52228882915343) (lf 6641584554839210524696) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325111) (lf 9371873833230728282170) (lf 12819325111) (lf 12819325111)) (node (lf 16980353243) (lf 1157562559160598638) (lf 16980353243) (lf 16980353243)) (node (lf 3547567) (lf 8781397866791225835556) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13624369291) (lf 3227975) (lf 1108016358136594482) (lf 13624369291)) (node (lf 6789194545579406164104) (lf 9372080980121890029592) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114362968260748) (lf 891801246435426318) (lf 114362968260748) (lf 114362968260748)) (node (lf 68727060930605) (lf 6125057700878335901710) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 114908697059465) (lf 3219847) (lf 114908697059465) (lf 114908697059465)) (node (lf 168229171806259) (lf 7379481342685233922078) (lf 168229171806259) (lf 168229171806259)) (node (lf 8929206034056095482002) (lf 141297579819034) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 69827109511255) (lf 137447141163028) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 32437673631771) (lf 1144052856904466556) (lf 32437673631771) (lf 32437673631771)) (node (lf 9150418326558640242840) (lf 8043708253324154880046) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 16711885001) (lf 15972966510) (lf 16711885001) (lf 16711885001)) (node (lf 139105067245789) (lf 137449020801046) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 122608365592719) (lf 7895981166252251250712) (lf 122608365592719) (lf 122608365592719)) (node (lf 1564861) (lf 9298140910026889052236) (lf 1564861) (lf 1564861)) (node (lf 8523604047) (lf 6051207670890045292552) (lf 8523604047) (lf 8523604047)) (node (lf 3277077) (lf 135250937036836) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1409359877) (lf 3359007) (lf 9224471005331995918372) (lf 1409359877)) (node (lf 2751766533) (lf 9297969744653746339864) (lf 2751766533) (lf 2751766533)) (node (lf 47834058006599) (lf 9298140914424935563348) (lf 47834058006599) (lf 47834058006599)) (node (lf 1056857) (lf 135249057988616) (lf 1056857) (lf 1056857))) (node (node (lf 95118293082253) (lf 3391829) (lf 15972810860) (lf 95118293082253)) (node (lf 97318390243469) (lf 8043555121041219354652) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609439662223) (lf 17247387668) (lf 122609439662223) (lf 122609439662223)) (node (lf 140203773485263) (lf 1071934784022134798) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10182836931263069331460) (lf 878297595049787416) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1098981675520925860) (lf 9297996769550045495326) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 47834326425623) (lf 11141390374) (lf 47834326425623) (lf 47834326425623)) (node (lf 2039929) (lf 1126010965704917012) (lf 2039929) (lf 2039929))) (node (node (lf 120407194820747) (lf 9372026932528314974224) (lf 120407194820747) (lf 120407194820747)) (node (lf 8389107771) (lf 9372080995515052818484) (lf 8389107771) (lf 8389107771)) (node (lf 138003542139035) (lf 1157560357452955718) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445881521099734106334) (lf 91269800181786) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 40134926082057) (lf 3391789) (lf 8781559997477323096102) (lf 40134926082057)) (node (lf 161631296618535) (lf 9150422813661565763608) (lf 161631296618535) (lf 161631296618535)) (node (lf 14564270279) (lf 17247862817) (lf 14564270279) (lf 14564270279)) (node (lf 1712289) (lf 9224110704167666089996) (lf 1712289) (lf 1712289))) (node (node (lf 43433863553039) (lf 3211631) (lf 1126008766681940038) (lf 43433863553039)) (node (lf 12819226767) (lf 7527109337371195686940) (lf 12819226767) (lf 12819226767)) (node (lf 7583965257) (lf 747686058896179222) (lf 7583965257) (lf 7583965257)) (node (lf 16846332147) (lf 1125977980356362254) (lf 16846332147) (lf 16846332147))) (node (node (lf 100615985504407) (lf 981891932425502760) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802505322647) (lf 9372080983420424912926) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804653068487) (lf 1157560355305472038) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727731871803) (lf 9002704744784033169430) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 103914386186381) (lf 6862900447727854010392) (lf 103914386186381) (lf 103914386186381)) (node (lf 16980091037) (lf 9150666024534118629430) (lf 16980091037) (lf 16980091037)) (node (lf 1810525) (lf 1108000967859552338) (lf 1810525) (lf 1810525)) (node (lf 3227907) (lf 7453376403172240179226) (lf 3227907) (lf 3227907)))) (node (node (node (lf 900803498022609028) (lf 3359035) (lf 1071965570347876402) (lf 900803498022609028)) (node (lf 11342766245) (lf 7896134288639582126104) (lf 11342766245) (lf 11342766245)) (node (lf 8043708269824413548682) (lf 747686058225090572) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16107765928) (lf 78068681179150) (lf 16107765928) (lf 16107765928))) (node (node (lf 26939175854093) (lf 3252619) (lf 26939175854093) (lf 26939175854093)) (node (lf 11879702673) (lf 9298140883638609985564) (lf 11879702673) (lf 11879702673)) (node (lf 185823505580115) (lf 1107974029086474262) (lf 185823505580115) (lf 185823505580115)) (node (lf 13724936103172250435636) (lf 909817289648668692) (lf 13724936103172250435636) (lf 13724936103172250435636))) (node (node (lf 84628054252200188107210760) (lf 1144026468625399884) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8120639529) (lf 8855419034664868462636) (lf 8120639529) (lf 8120639529)) (node (lf 8120901717) (lf 13288874054) (lf 8120901717) (lf 8120901717)) (node (lf 9372076526007534436538) (lf 909809593067388950) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 86441664234464075638292494) (lf 7527028270378879615000) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12819292335) (lf 9371909862027747311674) (lf 12819292335) (lf 12819292335)) (node (lf 14832803997) (lf 1157562559697469558) (lf 14832803997) (lf 14832803997)) (node (lf 3178765) (lf 891802890870865956) (lf 3178765) (lf 3178765)))) (node (node (node (lf 42332338626565) (lf 3375433) (lf 13288439878) (lf 42332338626565)) (node (lf 15772115117) (lf 6641539521041959993372) (lf 15772115117) (lf 15772115117)) (node (lf 1695823) (lf 1157540562485264398) (lf 1695823) (lf 1695823)) (node (lf 68726792233005) (lf 7748371179367729233934) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7674566190327676371080) (lf 3342715) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 33538661834789) (lf 7822230222052832739358) (lf 33538661834789) (lf 33538661834789)) (node (lf 12544200349672429731860) (lf 1157560354500165658) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1684415537923153974) (lf 884756) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1270046982769180699) (lf 6862891436130552741904) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 67624193450011) (lf 9371909855430677545006) (lf 67624193450011) (lf 67624193450011)) (node (lf 67626206978123) (lf 16375619700) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153060609606779068) (lf 9076689879462610255894) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 8191210140627843104910) (lf 7379481339386699038744) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 2105535) (lf 9298276018015710412876) (lf 2105535) (lf 2105535)) (node (lf 14967070927) (lf 6125057697579801018376) (lf 14967070927) (lf 14967070927)) (node (lf 3293463) (lf 891802893421166628) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 2483200005) (lf 3178789) (lf 111061815083046) (lf 2483200005)) (node (lf 99517413531813) (lf 7527091320773662916632) (lf 99517413531813) (lf 99517413531813)) (node (lf 179226167279687) (lf 9371927891819419615318) (lf 179226167279687) (lf 179226167279687)) (node (lf 1827033) (lf 738667307118788620) (lf 1827033) (lf 1827033))) (node (node (lf 112710479093893) (lf 3424599) (lf 134156391448686) (lf 112710479093893)) (node (lf 26941189316623) (lf 8043564128240474112028) (lf 26941189316623) (lf 26941189316623)) (node (lf 8191291231262545068174) (lf 108862456250388) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1144046262788374702) (lf 115458251046926) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1237015) (lf 927848735823216664) (lf 1237015) (lf 1237015)) (node (lf 30239992635415) (lf 9298077834343338311710) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426780905495) (lf 1157533967026012198) (lf 65426780905495) (lf 65426780905495)) (node (lf 13872528070710259286072) (lf 1126015363751493652) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 8043492070650799079562) (lf 6420169582758764707864) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4094009373) (lf 7896134305132256542774) (lf 4094009373) (lf 4094009373)) (node (lf 138003676356811) (lf 1157540566511796298) (lf 138003676356811) (lf 138003676356811)) (node (lf 2105473) (lf 9224119719063502241818) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9740205152083657170948) (lf 3359023) (lf 1125991174495895590) (lf 9740205152083657170948)) (node (lf 11678318759) (lf 7600959361861928157208) (lf 11678318759) (lf 11678318759)) (node (lf 14564270217) (lf 10805641224) (lf 14564270217) (lf 14564270217)) (node (lf 1990851) (lf 9395650572) (lf 1990851) (lf 1990851))) (node (node (lf 1216014783430656015) (lf 3309935) (lf 1071967769371443274) (lf 1216014783430656015)) (node (lf 131403384938639) (lf 8043618171436002656284) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448521) (lf 10805755926) (lf 14027448521) (lf 14027448521)) (node (lf 16846315731) (lf 891795194289242132) (lf 16846315731) (lf 16846315731))) (node (node (lf 118208171532435) (lf 954870335466537012) (lf 118208171532435) (lf 118208171532435)) (node (lf 1107989974287310998) (lf 7896107275837910876200) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 9076798002144061571270) (lf 2105394) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1702428837122097210) (lf 7453223278585886048278) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 990895282853224602) (lf 7822131139562495524888) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 4228341791) (lf 9372080996614564446262) (lf 4228341791) (lf 4228341791)) (node (lf 6241869853) (lf 134151224066156) (lf 6241869853) (lf 6241869853)) (node (lf 3293443) (lf 9002956948562189631514) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9597722763) (lf 3375425) (lf 115455969345586) (lf 9597722763)) (node (lf 11342766217) (lf 9371873814539030609944) (lf 11342766217) (lf 11342766217)) (node (lf 1679437) (lf 1157560353560641548) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 1098956382188765198) (lf 16040943819) (lf 16040943819))) (node (node (lf 44533509398537) (lf 3375481) (lf 44533509398537) (lf 44533509398537)) (node (lf 16174686381) (lf 6641584558137745408030) (lf 16174686381) (lf 16174686381)) (node (lf 118211795902611) (lf 738678859909857306) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104933028021) (lf 1107975676205760532) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 119309428007063) (lf 1144027568137027662) (lf 119309428007063) (lf 119309428007063)) (node (lf 12416639129) (lf 7600869301964008489006) (lf 12416639129) (lf 12416639129)) (node (lf 8120901657) (lf 17248632906) (lf 8120901657) (lf 8120901657)) (node (lf 68727732019293) (lf 1125982378402398230) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 87421577519247) (lf 8043537104443686584344) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325167) (lf 9371927876426256826426) (lf 17114325167) (lf 17114325167)) (node (lf 1826911) (lf 639585915219591176) (lf 1826911) (lf 1826911)) (node (lf 3293455) (lf 1107975676205875236) (lf 3293455) (lf 3293455)))) (node (node (node (lf 42333143932933) (lf 3260747) (lf 137452242026566) (lf 42333143932933)) (node (lf 128655344124076) (lf 7526983236581629083676) (lf 128655344124076) (lf 128655344124076)) (node (lf 61028197556239) (lf 1157555955648282638) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129856700463) (lf 9076536752677232869390) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10403111059) (lf 3441021) (lf 10403111059) (lf 10403111059)) (node (lf 64324987412501) (lf 7896026205547059920926) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704738771155) (lf 17248321572) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905775538391) (lf 16778215444) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 87421711769747) (lf 8043492064049366286352) (lf 87421711769747) (lf 87421711769747)) (node (lf 12685107355) (lf 9372080992216517935150) (lf 12685107355) (lf 12685107355)) (node (lf 52232909840411) (lf 16778215457) (lf 52232909840411) (lf 52232909840411)) (node (lf 69827243728959) (lf 1125982378402873366) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 270365) (lf 7895990173451506008088) (lf 270365) (lf 270365)) (node (lf 2105533) (lf 8855401038958056620110) (lf 2105533) (lf 2105533)) (node (lf 17114587351) (lf 91268592222216) (lf 17114587351) (lf 17114587351)) (node (lf 3473689) (lf 8781559996377811468324) (lf 3473689) (lf 3473689)))))) (node (node (node (node (node (lf 1597573) (lf 3277083) (lf 9076743930354720194596) (lf 1597573)) (node (lf 1319065) (lf 6715425574329711493144) (lf 1319065) (lf 1319065)) (node (lf 2105521) (lf 9150566958536455831630) (lf 2105521) (lf 2105521)) (node (lf 778333) (lf 9127215112) (lf 778333) (lf 778333))) (node (node (lf 9887797121271134789636) (lf 3490125) (lf 135253487173706) (lf 9887797121271134789636)) (node (lf 59926403915789) (lf 8855148809891132719132) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912858267791) (lf 1125988427059118094) (lf 114912858267791) (lf 114912858267791)) (node (lf 1648386740299874350) (lf 747675610717143054) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 46731190542357) (lf 3383707) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025317) (lf 7527109338470707314718) (lf 134702591025317) (lf 134702591025317)) (node (lf 134155184283858) (lf 1107975679092113444) (lf 134155184283858) (lf 134155184283858)) (node (lf 135805995245751) (lf 1107994367903711252) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 120407060603027) (lf 9371765723749927010320) (lf 120407060603027) (lf 120407060603027)) (node (lf 138001528610971) (lf 9371864822732938641460) (lf 138001528610971) (lf 138001528610971)) (node (lf 67626072629275) (lf 945864784204152902) (lf 67626072629275) (lf 67626072629275)) (node (lf 115457138711704186634616894) (lf 738675004639838234) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1122313) (lf 3260711) (lf 135251071254566) (lf 1122313)) (node (lf 98967590600869) (lf 9150404799263056248856) (lf 98967590600869) (lf 98967590600869)) (node (lf 117661167575234) (lf 9372026973210245202010) (lf 117661167575234) (lf 117661167575234)) (node (lf 1810641) (lf 6124994649384040972300) (lf 1810641) (lf 1810641))) (node (node (lf 7527046280383705464964) (lf 3408225) (lf 137455463252086) (lf 7527046280383705464964)) (node (lf 11879702671) (lf 9371756723147742019612) (lf 11879702671) (lf 11879702671)) (node (lf 5436465229) (lf 134151224066068) (lf 5436465229) (lf 5436465229)) (node (lf 62129856946257) (lf 137448483930126) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1252030385236410391) (lf 878304192388087836) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 93696104730989123407855638) (lf 8043735266125826129950) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 91270270517286) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130745) (lf 1099009158747635732) (lf 16712130745) (lf 16712130745))) (node (node (lf 1286173) (lf 7600761203478323494936) (lf 1286173) (lf 1286173)) (node (lf 12685107357) (lf 9371900852629469298742) (lf 12685107357) (lf 12685107357)) (node (lf 138003407790235) (lf 1098989370558283850) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105599) (lf 111061009776666) (lf 2105599) (lf 2105599)))) (node (node (node (lf 110511187370117) (lf 3309875) (lf 884786) (lf 110511187370117)) (node (lf 22542605918217) (lf 9150485864056349065240) (lf 22542605918217) (lf 22542605918217)) (node (lf 181425459003467) (lf 1157560353292206088) (lf 181425459003467) (lf 181425459003467)) (node (lf 195720855257124) (lf 115458116829196) (lf 195720855257124) (lf 195720855257124))) (node (node (lf 783713206245908618) (lf 3457393) (lf 1126015363751706706) (lf 783713206245908618)) (node (lf 3288702993) (lf 8043681221830785957916) (lf 3288702993) (lf 3288702993)) (node (lf 14027432081) (lf 945844442500841494) (lf 14027432081) (lf 14027432081)) (node (lf 68727597867061) (lf 10334978068) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 963870386017198226) (lf 1144021519816441908) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 3825655861) (lf 9372080988917983051816) (lf 3825655861) (lf 3825655861)) (node (lf 9076798001593970114710) (lf 10805411890) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 138005018534075) (lf 7305658333195195957270) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 34636696870935) (lf 9297870665461944008728) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228243487) (lf 7896134307331279798330) (lf 4228243487) (lf 4228243487)) (node (lf 8389369885) (lf 1157559260625666158) (lf 8389369885) (lf 8389369885)) (node (lf 3449251) (lf 7305658340891777351716) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1171595) (lf 3522881) (lf 134148204101682) (lf 1171595)) (node (lf 11342749833) (lf 9298140881439586730008) (lf 11342749833) (lf 11342749833)) (node (lf 121509793849485) (lf 1157516373229092878) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389533805) (lf 9002686725987477143566) (lf 8389533805) (lf 8389533805))) (node (node (lf 79724190736521) (lf 3506553) (lf 79724190736521) (lf 79724190736521)) (node (lf 32439284441139) (lf 6862963501421172195358) (lf 32439284441139) (lf 32439284441139)) (node (lf 8043744303020015894674) (lf 1157533966220705818) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1135041812513849524) (lf 111055640870932) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 7969822190145161576584) (lf 1135026965952036954) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12416524441) (lf 8043699246124900122670) (lf 12416524441) (lf 12416524441)) (node (lf 14564368585) (lf 1056876) (lf 14564368585) (lf 14564368585)) (node (lf 114852675792889672658288700) (lf 130851950936086) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 122608365592731) (lf 6420241640352802766872) (lf 122608365592731) (lf 122608365592731)) (node (lf 1056829) (lf 9298086866831360507980) (lf 1056829) (lf 1056829)) (node (lf 6376054863) (lf 945830694041583624) (lf 6376054863) (lf 6376054863)) (node (lf 3490065) (lf 11006738468) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 106662426919044) (lf 3391773) (lf 9003083054849314373668) (lf 106662426919044)) (node (lf 3020234789) (lf 7896017195049270280216) (lf 3020234789) (lf 3020234789)) (node (lf 1663171) (lf 9372026966613175435342) (lf 1663171) (lf 1663171)) (node (lf 761937) (lf 9127690248) (lf 761937) (lf 761937))) (node (node (lf 86321394720901) (lf 3277139) (lf 134154512400466) (lf 86321394720901)) (node (lf 12684992677) (lf 6862945485923151052828) (lf 12684992677) (lf 12684992677)) (node (lf 113813078204559) (lf 141297579147284) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203907735759) (lf 909805195020877838) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 29139004465157) (lf 3539327) (lf 29139004465157) (lf 29139004465157)) (node (lf 134153036562613) (lf 8043618172535514284062) (lf 134153036562613) (lf 134153036562613)) (node (lf 65426915254343) (lf 91270270042150) (lf 65426915254343) (lf 65426915254343)) (node (lf 1117028513516011702) (lf 1071967769371164692) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 102815008776339) (lf 8043708236831480463376) (lf 102815008776339) (lf 102815008776339)) (node (lf 4094124085) (lf 9298140896832749518900) (lf 4094124085) (lf 4094124085)) (node (lf 121510733439131) (lf 1157555959406379078) (lf 121510733439131) (lf 121510733439131)) (node (lf 140204578889919) (lf 8781388854094412939290) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 22541666164741) (lf 3457321) (lf 8781541983078813581350) (lf 22541666164741)) (node (lf 1368103) (lf 7600896311467144855576) (lf 1368103) (lf 1368103)) (node (lf 1477229061658451976) (lf 9372081032898448162936) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 2105561) (lf 6125057699778824273932) (lf 2105561) (lf 2105561))) (node (node (lf 1171471) (lf 3514795) (lf 945864780647383110) (lf 1171471)) (node (lf 12819226791) (lf 8043600157037493141532) (lf 12819226791) (lf 12819226791)) (node (lf 5436448841) (lf 137449758998548) (lf 5436448841) (lf 5436448841)) (node (lf 16175194289) (lf 1071934784022609934) (lf 16175194289) (lf 16175194289))) (node (node (lf 87421443301523) (lf 878304192522305566) (lf 87421443301523) (lf 87421443301523)) (node (lf 135802102669463) (lf 9298140884738121613342) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164807) (lf 1098969579348983846) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056315) (lf 1126035154961088532) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663781805736280084) (lf 6420178589958019465240) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091061) (lf 9371909859828724056118) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956933029609626) (lf 1157555960211685458) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162371) (lf 134150754304026) (lf 3162371) (lf 3162371)))) (node (node (node (lf 110512261177481) (lf 3359031) (lf 16778215474) (lf 110512261177481)) (node (lf 97318121824421) (lf 8043699234030272217112) (lf 97318121824421) (lf 97318121824421)) (node (lf 113813212455051) (lf 1157507577001721868) (lf 113813212455051) (lf 113813212455051)) (node (lf 16711753897) (lf 135249326424076) (lf 16711753897) (lf 16711753897))) (node (node (lf 927837191354310794) (lf 3342709) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 7583703057) (lf 8043744272225569259548) (lf 7583703057) (lf 7583703057)) (node (lf 1728595) (lf 1157555956185153558) (lf 1728595) (lf 1728595)) (node (lf 8389566517) (lf 747687700647411732) (lf 8389566517) (lf 8389566517))) (node (node (lf 13745439023113) (lf 981891933633462330) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825639449) (lf 8043699245025388494892) (lf 3825639449) (lf 3825639449)) (node (lf 8120901719) (lf 135250735710258) (lf 8120901719) (lf 8120901719)) (node (lf 9372081034555501002938) (lf 9076545764274534137878) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 52231030431771) (lf 6715371531134182948888) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819325103) (lf 8043735281518988918842) (lf 12819325103) (lf 12819325103)) (node (lf 14832853149) (lf 1108019659557224564) (lf 14832853149) (lf 14832853149)) (node (lf 3383707) (lf 9076545771971115532324) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1663115) (lf 3260743) (lf 1126030756914511922) (lf 1663115)) (node (lf 12550791341) (lf 6198817663272125448220) (lf 12550791341) (lf 12550791341)) (node (lf 990906280989769868) (lf 1157533965415399438) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 62129722466349) (lf 738668407570071566) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 97316510998665) (lf 3244411) (lf 97316510998665) (lf 97316510998665)) (node (lf 1482805) (lf 8043564129339985739806) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 1157555956453589018) (lf 1744981) (lf 1744981)) (node (lf 69827109511223) (lf 13288128532) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 50029859676187) (lf 6715299469142098378768) (lf 50029859676187) (lf 50029859676187)) (node (lf 1531963) (lf 9150512897748741242926) (lf 1531963) (lf 1531963)) (node (lf 14564270233) (lf 17248927854) (lf 14564270233) (lf 14564270233)) (node (lf 139105067049149) (lf 891795196839772182) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 7010483411371519295630) (lf 6641611576436974796824) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1564857) (lf 9371927886321861476428) (lf 1564857) (lf 1564857)) (node (lf 6375989279) (lf 675614714251886600) (lf 6375989279) (lf 6375989279)) (node (lf 3211543) (lf 137449960325156) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 2483101701) (lf 3408159) (lf 9224480012531250675748) (lf 2483101701)) (node (lf 3557138469) (lf 9371756720948718764056) (lf 3557138469) (lf 3557138469)) (node (lf 1468220762757857351) (lf 9372026969911710318676) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 729121) (lf 137448081276936) (lf 729121) (lf 729121))) (node (node (lf 112710479126669) (lf 3424597) (lf 16375513196) (lf 112710479126669)) (node (lf 103915460010125) (lf 9371720694350722990108) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405532684431) (lf 1318932) (lf 131405532684431) (lf 131405532684431)) (node (lf 131407411798191) (lf 1098956382189010958) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 10182981046451145187332) (lf 878300893584719896) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1499191) (lf 9371783745845017919518) (lf 1499191) (lf 1499191)) (node (lf 65426781003799) (lf 11141128230) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528440393817) (lf 115455969345556) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 120409073901723) (lf 9372080975723843518480) (lf 120409073901723) (lf 120409073901723)) (node (lf 4094074925) (lf 8043618185729653817398) (lf 4094074925) (lf 4094074925)) (node (lf 122610245066955) (lf 1126008769299300422) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445881521099733975230) (lf 7453232287984164061210) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 9740061028098951421956) (lf 3440941) (lf 9224281855247157641254) (lf 9740061028098951421956)) (node (lf 161631833489447) (lf 9297996766251510611992) (lf 161631833489447) (lf 161631833489447)) (node (lf 119310502125705) (lf 137449759055994) (lf 119310502125705) (lf 119310502125705)) (node (lf 9445732885817342951584) (lf 91268860657676) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 43433863667727) (lf 3244399) (lf 9224471024023693590598) (lf 43433863667727)) (node (lf 16040583343) (lf 7600896313666168111132) (lf 16040583343) (lf 16040583343)) (node (lf 5436416017) (lf 1157516373765963798) (lf 5436416017) (lf 5436416017)) (node (lf 16443662547) (lf 9076897040647423164430) (lf 16443662547) (lf 16443662547))) (node (node (lf 118208171548823) (lf 981891932693938220) (lf 118208171548823) (lf 118208171548823)) (node (lf 135801968320663) (lf 7379517376979811090472) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976533143) (lf 1125991177113255974) (lf 122609976533143) (lf 122609976533143)) (node (lf 69827243499579) (lf 6125057705276382412822) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 121506572230797) (lf 7379409281792660979736) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564735) (lf 9372026953419035902006) (lf 1564735) (lf 1564735)) (node (lf 6241869909) (lf 1157560358258262098) (lf 6241869909) (lf 6241869909)) (node (lf 3252619) (lf 7748524308352129875994) (lf 3252619) (lf 3252619)))) (node (node (node (lf 900812294115631236) (lf 3506491) (lf 1098987168514752562) (lf 900812294115631236)) (node (lf 11879653543) (lf 8043708241229526974488) (lf 11879653543) (lf 11879653543)) (node (lf 8634004080183119200394) (lf 10805673996) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16644636840) (lf 9529622542) (lf 16644636840) (lf 16644636840))) (node (node (lf 26939175854089) (lf 3277175) (lf 26939175854089) (lf 26939175854089)) (node (lf 16174686383) (lf 9371927859933582409756) (lf 16174686383) (lf 16174686383)) (node (lf 185823505596499) (lf 1157560354231730198) (lf 185823505596499) (lf 185823505596499)) (node (lf 139104664576213) (lf 90167201529876) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 84628054252200188107194376) (lf 963883583041880142) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8120639513) (lf 9298140892434703007788) (lf 8120639513) (lf 8120639513)) (node (lf 5973385241) (lf 17248600134) (lf 5973385241) (lf 5973385241)) (node (lf 2072701) (lf 945838390623223830) (lf 2072701) (lf 2072701))) (node (node (lf 86441664369572614550798358) (lf 7600815246673852039192) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819292319) (lf 8855419042361449857082) (lf 12819292319) (lf 12819292319)) (node (lf 16980353229) (lf 6124949611188743929864) (lf 16980353229) (lf 16980353229)) (node (lf 3244301) (lf 909817289648783396) (lf 3244301) (lf 3244301)))) (node (node (node (lf 24740957921293) (lf 3539273) (lf 130855172161606) (lf 24740957921293)) (node (lf 15772115119) (lf 6715326497336932417564) (lf 15772115119) (lf 15772115119)) (node (lf 44535523139655) (lf 88520216379406) (lf 44535523139655) (lf 44535523139655)) (node (lf 1957999) (lf 738668411462385678) (lf 1957999) (lf 1957999))) (node (node (lf 7674638256168252850316) (lf 3375485) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 33538661834773) (lf 7896017198347805163550) (lf 33538661834773) (lf 33538661834773)) (node (lf 102762974726248130400632852) (lf 1157562553523453978) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1684412239320891446) (lf 15972810772) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1270064574955225115) (lf 8043483056850111528976) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 67623924949019) (lf 8855419035764380090414) (lf 67623924949019) (lf 67623924949019)) (node (lf 67626206978075) (lf 17248977012) (lf 67626206978075) (lf 67626206978075)) (node (lf 1153060609204125884) (lf 9076707893861119770646) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 8191210140627843072142) (lf 7527055291976643887128) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1548473) (lf 9372062994310682837068) (lf 1548473) (lf 1548473)) (node (lf 17114587355) (lf 90169080578056) (lf 17114587355) (lf 17114587355)) (node (lf 3326231) (lf 9002902910864219226148) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 9463472261) (lf 3309861) (lf 115459861659686) (lf 9463472261)) (node (lf 95119098552453) (lf 7600878297068635340824) (lf 95119098552453) (lf 95119098552453)) (node (lf 179226167328839) (lf 9150666042126304673878) (lf 179226167328839) (lf 179226167328839)) (node (lf 1827025) (lf 747674506507747340) (lf 1827025) (lf 1827025))) (node (node (lf 112711552835717) (lf 3539287) (lf 135255903092846) (lf 112711552835717)) (node (lf 34637770711055) (lf 6862999529118679597084) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781587041621250719886) (lf 111061479538708) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1080995317913600174) (lf 9530343438) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 30238650343447) (lf 954870333587488792) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424633258023) (lf 9371864810638310735902) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038939215151126) (lf 909818394999078950) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13872528070710125068344) (lf 130849266565140) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 8043618172539944263826) (lf 6641530511643681980440) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 8389107757) (lf 8043708257722201391158) (lf 8389107757) (lf 8389107757)) (node (lf 122610245001371) (lf 141300801044554) (lf 122610245001371) (lf 122610245001371)) (node (lf 1056895) (lf 10335174682) (lf 1056895) (lf 1056895)))) (node (node (node (lf 84122371432581) (lf 3162419) (lf 9224443984833743274022) (lf 84122371432581)) (node (lf 12215189671) (lf 7822320290746845429784) (lf 12215189671) (lf 12215189671)) (node (lf 972891882211819656) (lf 945844441561317384) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16242262210) (lf 891789696731332620) (lf 16242262210) (lf 16242262210))) (node (node (lf 1216014783430770703) (lf 3342703) (lf 1098989367538319434) (lf 1216014783430770703)) (node (lf 131404458745999) (lf 8855274910680699322396) (lf 131404458745999) (lf 131404458745999)) (node (lf 16174948559) (lf 17248206870) (lf 16174948559) (lf 16174948559)) (node (lf 1126035163149394130) (lf 909809593067159572) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 118209782145171) (lf 963877534721294388) (lf 118209782145171) (lf 118209782145171)) (node (lf 1107986675685179542) (lf 9298059825442386935848) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 8191327264458147414166) (lf 108862456250418) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1702429936633724986) (lf 7748371183765775745046) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 8117414157133615939724) (lf 7895918115857467949080) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8523341883) (lf 8043681238323460374586) (lf 8523341883) (lf 8523341883)) (node (lf 6241820749) (lf 141303619682412) (lf 6241820749) (lf 6241820749)) (node (lf 3318163) (lf 9076743924857162055706) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10403029131) (lf 3408193) (lf 1071972167417741362) (lf 10403029131)) (node (lf 97318121808009) (lf 7896161310237346398232) (lf 97318121808009) (lf 97318121808009)) (node (lf 59928551710733) (lf 1157562552583929868) (lf 59928551710733) (lf 59928551710733)) (node (lf 1958123) (lf 1107963581577723918) (lf 1958123) (lf 1958123))) (node (node (lf 82209907356971112272592904) (lf 3408249) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 11879653521) (lf 6715371534432717832222) (lf 11879653521) (lf 11879653521)) (node (lf 133605361377491) (lf 747686059164614682) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905641074869) (lf 1125990074983677972) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 119309428007049) (lf 963886881576763476) (lf 119309428007049) (lf 119309428007049)) (node (lf 16711622839) (lf 7600878309163263246382) (lf 16711622839) (lf 16711622839)) (node (lf 14564384981) (lf 14094180434) (lf 14564384981) (lf 14564384981)) (node (lf 68727732019261) (lf 108861718052886) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 105014032031895) (lf 8855193843688383250456) (lf 105014032031895) (lf 105014032031895)) (node (lf 17114325151) (lf 9372026955618059157562) (lf 17114325151) (lf 17114325151)) (node (lf 6376087639) (lf 6051171642093026263048) (lf 6376087639) (lf 6376087639)) (node (lf 3375377) (lf 1125990074983792676) (lf 3375377) (lf 3375377)))) (node (node (node (lf 42334217805837) (lf 3293515) (lf 115462277578826) (lf 42334217805837)) (node (lf 128654538801290) (lf 7600770212876601507868) (lf 128654538801290) (lf 128654538801290)) (node (lf 61028197523471) (lf 1098966829294845966) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826438094895) (lf 9224110705267177717774) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14161207443) (lf 3473789) (lf 14161207443) (lf 14161207443)) (node (lf 64324987297813) (lf 8043600158137004769310) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206611) (lf 1157533966891794468) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204444672215) (lf 909835981346619412) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 87421711769739) (lf 8043564121643404345360) (lf 87421711769739) (lf 87421711769739)) (node (lf 16845873339) (lf 7896026217641687826484) (lf 16845873339) (lf 16845873339)) (node (lf 67626341195803) (lf 16778535034) (lf 67626341195803) (lf 67626341195803)) (node (lf 69827243663455) (lf 9003083047152732979222) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 270361) (lf 8043564126041450856472) (lf 270361) (lf 270361)) (node (lf 1515697) (lf 9150548944137946316878) (lf 1515697) (lf 1515697)) (node (lf 14967038111) (lf 747672312182259720) (lf 14967038111) (lf 14967038111)) (node (lf 3490073) (lf 9076707901557701165092) (lf 3490073) (lf 3490073)))))))
set_option maxRecDepth 524288 in
private def p35016 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf6c1f6861b0c0606f44ce51bf93ea02d451e51b78dde1bcc5314adda012160c8004301871e0d1c17383eb15ba0c028d2ca05016a2972710c9f1016a287a4d3c9ef016a282a4cec99d016a269a70ec30507d62b7642588fb10bd146e3d184fb112a1f1445388df0c32146c38d4611838a05ac08e80290056035c10080af002a004c00b86110e5e38741a283ef07ee469c56e89ab06c20d6c4d889b323660e2c8cf4add87ee0fbc1b38add07162b8270ece21038a0474014802b002a004c00b8027234a2cfc4d58e1d236d201646a8804a3770d448bc4e1d834e387267eccfd19f6102a70ec0d1002a005c008919a8c2338840e2816b023a00b4014802b015e00540098017004e18448dd83ef234e46fc4d58e1d04a2387a8dfc401023a46e28ddc6111c42071408e8029005600540098017004e46948d589ab236f387412a8e1ea36b19344e14161823a05828c8c64f138934361168e1c967f04748d54611834e07140b5811d005a00a401580d70402034405780150026005c0138011236a002405180a51a1a0d141f783f70806469c8dd89ab06c20d6c4d889b3073246cc8cf826f135e0f048c88611138e0c143608b3ea3670e648d94d0d81a2069c00480a3234a34341f883f302c226ac4db829104da0abc3268aed0482270c1ec83cd13920a0c33d865f0cc6404a686c00d02d60a3414982911a16198c31f86bd0205342e6858d0d0815213610391990c5e102a408c1b3060a2044471884ca36b07140b5811d005a00a401580af004e004403091b707de469c8dd91b4a37b1ae431f51bb880246e61b38ae2a36f01848d291ab236b244400751a98d6a44b28d2c16b015e080c0f7816b234a05c48d44adf843a0eac1864add87260d141b1836706ba2b7456f91b385ce0ee48d8c611060146be1d591ad85b2102a8d5c20702c146a61f980af03e20f6c30e85f90c0646644ff80b514ad469e10181eea34b0fcc05781f107a20f6c30e86032332468e51780b513e52b8e57191a18ade058a8cfcae106ce26d2409c81307d61f2c4324b3f8bae1dda0b3c9e302ce2cfa8cec0151de12bb65768167135d466e03080a305223b4280ad0150c82403289fd13f0fdd059e103856f02cd466610381668fb31f644768878a32f111c8b8c87b111945b645188f29c4307148b6802b0052005400991711c4146568698878a327199431f5191874245e28c7c65f0c7d4636207800ea31702fc8c4c825230f23543ed4511881e199422d450d8a22143430c47f3864a1fca8c2c65b0c7d460e390870ea3031e343894429881a10a28bfc7db0f6e209411a4423881a108a8bec65b0d351e2e3cf85ed0f1545ee3cf878aa2f31e842e383eb0366217c8bbc8fb101d45d63d286a922e70fac46388c910c545b60e28029005645b48b8c31d0fe545b60d38011002e0344030916c8f7705ec40387bb10fa11228b7c88d11df2354477516d81460a447e9516b80c20a4405147f3824e1fcc3dd8827046d226e483889aa2d31ae43874611909621343e287c710be20441f586110365459e45d87f2981b1eb43d487a7182619ec60651658c52188420483f5032216b407f81f2a2c718cc314800f22c3007c239515f8c661024203809901ed447635d911ca29b453420d515d914621c2410c81d1041456e00c9135000243f440247bf838605ea3dec0010f7e1ef23e1c7c310554566415841f22af1f0c4395155838a05ec05f880322a723b43ec5115a22a08e28a8c5310295443e18f910f1b75453e3d687ab0ca2194c2158243083608d48a6c871114620a28a5c1c302954526208863ea28f450420f51458a26450e20f84d7228321ac89fc8ed111521ee46a887a908b1ea43d38663108a1d2c35a913d9aee44e63208d689b770c7c17648458cc618a431091250b56103c422863f0d6a44e2681cd030c8636ea89cd1391a9944ee0d48019010d44e63208d48a26f18bc31485008fd723ac3f55135835205e25d0c67f0cf62e82899c31f0a2644aa898c6c70d8a44be175912909a9439e4518890a1af22ec4474845a24a44bc35a86b9108a435a5dac7ad0f561e9c5dd8bb50cf22e8a422cd77226208bc1fa8403067615cc3d687ab108a1eec41390e6a233090c11b48458f561ea4422888f05d2446426a5131863e37443208dc0a25f449431486210b56103c896c6630c7d44ae26b82ed225322444518846a24f0a8411c51258cc6448e20891218d7a18fa88fc8ed108144763d587a708060fd4385870d0a660ce288dc1a90032046a88cc6cd0da22ee288bc237222b208c3d9884105d9444e0868ca8a22318bc3148508a21f08e48698840a21b0ba442087b3104608da885c31d19ad442641f881d91d62072883c30b0dc5441617d82ea8fab23ac3ea510391762112880c44721ff000443d90fd91aa1ed287dc6f1182143e6451887ea1ef11e487ac449083e439443c50f38f561e9c297870aa1e3017407380caa1df090c11a50e38c82374286dd0db1b8d2de68718d9096ef1eb43d38b7716f219e422450ed8352021a875c05d001d43a63218cfca1cf08dc1218652a1cb23b443550e38c82362a5aec7ab0f522d745b786c716e14386605867b1809437e31d863921bb14c427650db8c8236ea86cc66f0cea309286bcdb30c8236b286ac41d08561942869c8ed1045434623c841ea19f1eb43d382b30d39) (ReplayFast.packedGroup 6 0x18441ef83db07ae0f441fa83b709ea080c0f7802d005200ac06b8201002a004c3f989d3133627944e889cf13961e7c1c980b50356275c406880f0c0612f43e787c510aa217c1f5834b063227841bc856d0e6e1ccc31b89dd0b9a278a3f9c61107be0f5c1e883f507da0edc27a8203038607bc08e802d0052035c10080af002a004c45689a5146a180c3f981f0946b0f7c1ed83d707a20edc51a49a5934a292c5168a1b0f3e0e4c0d5880d101e1f3c3e2885510be0fac1a58319148e0de439787370e66290c52486dd0b9a1dca3f9c7f3061e193c4cfc6b30e191fce014802b01a2005400980110616087412a899f1c3e1fcc7124a35840238848df91a5234626743cf83930356203c3e2885f07d60d2c32789a194b202d450048ad8c220f7c1ed83d707a20fd427a8203023a00b401480d70402034405780150026005c00889a1223e180c25e8a3503e21584210853f0c6e0404456511fa23e292a51ac1c3146929ae206800e946b193c1208711005200ac00a8ee10fe63bea456c8ad0346172c0528e229343080471091a3133a269c1a391b28c2313d4101811d005a00a401580d7015e005400980170022469c0fb86210bf217fc30186050c2205f40bf818113420eb42058a3513ca27744eb89d10e6e02d44e582d713be19e477b917d1df928d61d6840b075a098418549a19342244c00749a1946a08044d091bf1a1a2cfa4d0c2010c9e268416989a723460c04710833d0e1628de31e800e9343102c0da8e228c230474057820303ee18142ff85f90c42186c2ee84f503de00a401580d90402005400986111342266c4f289dd13b61e7c2de83e7035a2764406880f0f9e1f1445088a70c3214342a7858913c21cbc39b87310dbe27444f183a30ee528d63cf8a130c9e292a4d0c0110026005408e8611015e469c10181f70c4246bc068899f1c45204e10091a5133a38840d583c50632204a4cfc05f0145221635c870a8c230474057820303ee18142ff85f90bba13d40f7802d005200ac06b80d9040200540098017002246d45098885139a266c4f089dd13b60e643084885805213d408e80af040607dc3028011002e004c00a80d901ae00ac01681ef236a284c2ff85f90c4217748d3820101a222148eb80091342267a509c79f0f4629aa4d0c11d015e080c0fb86050bfe343419e870b0c720a0a4cfca11235a0e344cf83b314260c045158a27134228a41df91ba9427268c51a8a19147228dc1a883c522f12846004883a933f28444cf8a0f142618462de81ab0a9e18428ecc7cd1161475e00880170026005406880af023a469c10181f70c4222142fc806b034546d608e80af040607dc30285ff0bf2188430d85dd040246d44e6899b13ca27744ed839903561e7c2de880d101e0f9c3e787c513b22284453850d0b121cbc39b873113a2278c1d491b98db61dca8dac0af040607dc30286030c42469c10080d1110a193c8df8a4b1a1a447e3cf8b3e9a1b08ec19c4b3f943628241808a2c915b017c71148858406064c41d82d9074a102a41dc0a31a1913d6101811d015e009c27a83ef03ee18740b147efa23e1fba401c71d0f671f1c47046118c32203c47d88a689eb080c0b043e78b6e13d20f7c11d005a00a401580d701b208040578015002e05ac0e2861103de0fbc1fb8401234e0f9c4cc89ab06c20d6c1b489b1136627143d1830102ea200c3d987ef025206f427cc5b50b9e17544e089bd09eb177c27a430187720c021f3c401023a009c8dc43238f460c1442587c510be237c1f583230e3507be30881c502d600b4014802b01ae036400a8013002e009c59f81ef133226ac4db820510760fb41f381bd0baa17642ed89bd1372271c768821d135a0e7c23191b488c308142ec80a1037d0f9e41d83ed038a00a40138013002a080406c80d702d6184459f81ef133208144d881bd0b6a173c2ea85d90bb627044de89b9138e0f9c3d086d1115a1cd43b388fd11fe1f1c3e48897110a13e42c1846089eb152c268861909ea475645391cf91f62252456c3b7136a05d41e683d3100626cc4e487b3068e1e7c3f783eb025221942a585e90f971f2c456861891070f3c8e789b487cf16fc41d83b703de009c009820101b200a401681c50c222cfc08e83e7071e26d40ba83cd07a60f3c40189b313922bb43d980b50fde04a42a585e90de6186445288a70f9e1f1448288830f0e11842c387baa39f0edc1ea83dd136627248e3c79f060120ee0e28029004e005c00980d901ae00ac0b58611167e07bc4cc82051356471c1d681bd0bb2176c67e89b9138e26b41cf883a88c716fc3378462906f1ea43d587ad138e27144e185c1073e1b142aa866d09f60a2444b88e3106d33f61d682d9043a33f28e3c027002e004c00a820101b2035c015802902d607143088b3f03de26ac4cc80111362471c8e791d3876247461168ed0a39f08140de840b0bb2176c16c89b9138e26b41cd883a910f15242b0856d0ace26fc4e289bd06a21b342e0851a9077171433a84638512118c41d88af110d47361f5917b239721748e4c9071209471e00a80170f3a1e9c3d487ab1392271c4e2839b0d8e0d44182884b0f8a217c1f583bf078a05d40938803238b23b43f751c38f3a1e9c3d487ab1392271c4e283c923830e6c1a88e1d8d8e38720f7c027005205ac3088b3f023a02bc10181ef03e2)) (q (ReplayFast.packedGroup 6 0x26e44f789c10b9e27e24f7c79f0b6e1cdc443c619110e1e1a42ac3ad040a175477d81bd0382017c42a84dd0a01271e1d6820505a6102c1ee89c91c3e26cc4df86f30c9e22b24dcc5ed0f3e130c26489b9138616fc33c861922f6221e8e488a48f6f2444100883b0f6e187431285610ada159c4df89c5137a1e8c1f389c1106f1fc4007818b08a606aa3f8c3ad040a061c0de47b7897a244471089bf0c9e27143d1878b137a0f9c4e0834707ea20dc67e89ac8f170eb410285d5037a070402f800f0b130404280438d8f4e1c446564347840a271a094c011004e005c00a80d901ae00a4016817f194605840f7811d040202bc09481d103a602cc2c4878b0a9218bc2b0856d0ace1edc0f38e1f05a608143f88a2314c6297c1a387a30d9a0c041918a31071a324a3f8c125144e28843d183510d9a0f9c28d8a250b7e266c50e41e7823a295470f81e68f6f04743db478b85a604743f8878b097a193c34b8e1f110d1a5e2fd84210d2e279e208853e910f08144438a2314c61e8c1808a31074e0f3c20587a70e2229943778cac910f0494513888713ce1e9c51587110dda32b24f3c20508160f741e78a2b14321bb427c8a25138f173c508488786a21e8c1c683b507d628a442f86c711071f1442583048f170b4c1028e1f143e0d1c441864f14b21e8c1808a2f074e102c3d4878b14b5220e1ee83cf14ba471c51747f1823a245c50586970f6f283c0928e1f140d1a5e25e85fb084214fc2a284a30d761a5c31f45898162047410080af107627bc25e85890a9218942b0856d0ace27f450089fb0f460d4436683e70a3627fc2df89f7089611ac04680a1102608b42eec1871f11162625e80b103a60744100864f14021e8c1a88e2113fa04940d685dd0b121ea4501878b873638722c4c2050b1218da2eec5cf0baa27fc1f389fa8b13153c1a887a30bea18044ff8a050dda13e44f9911f05b2279c1cb83eb1006218227cc3510f461622094c011004e005c00a80d901ae00a4016817f1946058408e8201136213e414d82d3110634344d99191194608140bf802901ae080400a80170f460d4418085dd136a02fc1d387db08161edc3d487f1138e04a41cd86c70a9e0c8a2eec3510f46081418089b5074e102c3d387a90f5a27244e389c3078a1bbc1cd86790a1a1e2a27cc9b1040a047410080af10762bb427c85490c4a15842b68567110e26fc4e289bd138e1e8c1a886cd07ce0ed428d89c1037a16fc0c3818b102626e227cc9b1238612f41028e21137e13e432789c50f46177227cce21137e26c44d9864f138a1e8c18089b509f23b761d384bd040a06f40c2818914d610fa230c461137117762ee84f90c6d17761a887a30bba17d430089c113921bb41e48edd223e26d42c4c38f0e6e162288fc205074e0f342054edd87920d443d182d905c226b44e183970cf64732710c4bd084210fa0b0c20502c1387e1ea8d0c835706ac2d549df8f461e944f0864913bd329e08e91a09947005400980170022388c068919a935f02d405989ae99270f3c2054c598d6a18fa51cc05f001d28d6435841c942f08741854a118bea18da482c5670a0520ee48284f483430b6441d419f834200240cf483b843a0eac41d49f98be618da4f8cc5718b2102a4d3c6210c46102a4d2c6b9067926766518641194d266e2e5844b097a11a2482c0b501662bb2450c06b033520ee6498c910815204e2618a6b0bea112c24e480d87ba0f3c1ea911e8c23197c34e44f5937602c44fc437990be0faa0f3c125143d06b64d980b113e106ae27384e90d7a16ba0bfc1ef023a00b4014802b01ae036410080af002a004c00b80270022080c27a81ab068a0fbc8d381f70bba17e42ff8605035a06040be817f03ce27944ee89db13a21e7c1df873706f20d7c1ac89e1139a1bb41c785898f0e14368e583ea86f327943cf89db139e1bcc18089cd06ca22b20f3c20106c20d6c88f800f0c3e1874206843e835b0474057820307de07dc30285ff0bf2186c2ee840307ee08040f3899b13ca27744ed879f0b7a0f9c0d689d9101a203c3e787c51142229c30c850d0a9e16244f0872f0e6246e44f141e7823a02bc10183ef03ee181430185ff0bf2469c1a2820101a20d841ad83691426079c1ad83690e22284c1b08379031e28443088813236e288c3768a2690273b741488e248c23285c51c830114550de60358361034609bc41d41e7840246944ce89a71c420e641e28813236106ae27a8203023a00a401580af002218441ed81ab03ce244c4e580b513ae180c0f8817d02fe003a0f3c1ab0c220f7c1ed83d707a20fd41db84f504060474016802901ae036410080af002a004c00b801103ce180c0f8817d02fe060c1bc8a4b145a27d450d911f14861e7c39b85e30632269431b8549146a291c377834b0f0e24143e7885d11ba0fac38d83910d822b7c4f44a358ad2158c51f83e7148126962f1879f097e291433d8789134324143e788c10d510de625e8a6b231a12720f3c1ab0c220fb410183790c36079c0de4379805213d430883db002e005410080d707a2468c1eb8e2107be46943cf8301134e00b48df81ab07ea080c08e80af002600440f8817d02fe0de42b0856d236e22b63888efa86f3469471080d10c9e0de44d0885509861bbc3f94855946e1c323f9cedd1c4a087405343798c6e0c660db8e228357) (ReplayFast.packedGroup 6 0x2644c384f5859e118e25c80e488c3161c6ce4453859e12e435543e78742171c38f876b11be0f1647d88f8872f05a451543918c661024203809901f50d1e3e68800809301240074345843a194a191d17711bd0c66314840907fa0702180c3fd07ea21141c542ad9b3211e46e6422580ca06920f7c4d703cf000444788bb0f71074e0ee819c835b23ac3e841ab9056455c20e4193863a44520c6c5310851062e0808065001d05fe2c084d482cf0f440c981f482c31e8c2a785df0c3104a6261843e81b30fd431081f4805b00b4014802b01ae036410080af002a005c013801103de05fc6518129068a100c0b081671356274c0e881d30166275c4ef84bd0316276418c85490c4a15842b689db13c204941f389cf13ba0d644e686cd0a3616fc4ea844b08d6028404682250bba204a0c5c4bd1226100c10285d50ace18dc1a386010bf627744f289db024a273c1af835913c2273437684f9031a27420b3c161068a0804057836106b60da40b381ab03a2074c059818b1236286c5048a470f462cfc0c281e7147e15543668323073629242ed81ac83cf17540d6c3f70719062e1b4835b06c20d1408e818b035a079c15688551446283c53185550d9a0c8c1cb89ed071e09bc51842ad8ac21a5a0f3c36906b60d841a28a0b143e296452987a30aaa1b341808323145e0e5c13789ea835b142c0928855143e281c51385550d9a146c25e87a30b6a16fc3c58a1d0bea112c250846b0d32028404687111456204c11686ed030e3e420c5c36906b60d841fb811d0ace06b40f386971242288c5078a630f460c040c58a3083cf0da41ad836107ee24745058a1f14b21e8c180818b145d06b62b385d506d20d6c1b0840307ee08140928a1f1232281c51384bd068e18dc512860114561bb427c818b143106ae1b4835b06c20d1410089b1136627143d18301233e06ac4de85550d9a0c8c1cb826f135906ae488818d87ee062e2ea8189840a06f40c2c189030a003a0b3c35b02c226bc0d684f502ce02c409289f513fa1584710416782c226bc27a835b035a0da41b0840307ee0d1410089b7136227143d18301233e059c4de85550d9a0c8c1cb89ad031615844df83e70a3627042df818d08c1062e25e8e21068e26fc1f389c082cf26bc27a85d50ace3b720b0c205023a0d9c1ae816702c22cdc0928b3d0aca058a0b3c367040a04745714161840a329a094cca302fe00b4014802b01ae036410080d1015e005400b8027002204a40b089ab13a602c40e880b31396275c0b38c9b075a244c10289df03ce276418c861d0c4a15844ed812507ce273c4ee83d50fe2102c168818b040a06ac0df84530896029a0f3c3ad097a08142ea85670c6e17ec4ed8125139e0f5420582d104523b420b3c11d139a079c3ce87a90f56059c8e089e083cf27344e984bd040a04744ef81e713b20c642a4861d0ac215b44ed89e1024a0f9c1a886cd139e277428d83d50b8216fc4f189d5076a112c20584a1055a0ce218cc9d9097a0d1c71089dd07ce276a0f3c9d30ace274c25e82050baa18dc2fd89db024a273c1ea91d308160b448e841a180be029a094cca3040a05fc0f7811d005a00a406b80d90402034400a8013002e009c00881610252246c4db80b103a2074c05989f5147a0b4c0f383ad0342102c18c83dd079e0f542a48625149628b450d81251482157c2b18a3f148e1bbc4f78a430fe20e440c5c18b001d0e4631283ad071b08140de41a18f5a29143d48a4907ea06844f4866d19490c661d682d3040a102c1ee83cf07aa292c5168a1b024a29042fd8319148e1bbc1c68a3f0aaa27bc5218391068d0e361d682050baa18dc0de81c10976017c1e280a6863328b4102838d147e3b1c18c8637072312fc25d8a4514760e444f483c5843a3b421c8c39108c50e361d686df061d079e1698205141220340f3840b0f3a1ea43d58a492382291a0f3c3a7076a29243d08e1f167d04a60088027002e004c00a80d901ae00a4016817f1946058410281ef023a08040688129075a0e340e881d301660f142a4861d0c4a18bc2b0856d0ace162416981e708160f741e783d50e22215441b8a2314ca28c48db89ef14c2266c3f9483787ba0f543888a13024a1e2c5158a2713361bb43f9cfb103161fca2c4c0b1023a080441d891513fa28044fd87a307ce20dc4ff43c58166074c0e88201015e0f1464d858890ab28840928a5e8b130b4c1d68205023a102c1ee83cf07aa193c50985890d2e29745178a1f14b21bbc1a5885514a615544f78a570b9e17cc31b84c3149a16fc401c619100622a22c4c3ad040a0b4c20583dd079e0f543278a1303ce12f41a385890f16288c5318a651462297c5308555236e27ba3c5c12514420f9c5124589875a08142ea81bd0382017c2c481a4878b074c058811d040220ec48a8e2113fa1e2c4fd854b078a1e743d487ab1406280436285c10f6f18648ea84fa878b12f41a389ff07ce1e8c3278a00871b0eb41028201015e1edc1698e1f13660e3431785610ada102c4df89c507ba1bc4456438d9c3e26cc1e289bb0d2e26fc32789c50de20e344d989bf138a1bc416983ad040a102c1ee88ac878b387c4d989b90f3a1e9c3d587ad139227144e185ed078a1bbc33c89a122f526e670f89b305a60eb4102840b076e0f741e789c9136a17b44e3864f138a1bbc42a89bd0aaa))) (q (q (ReplayFast.packedGroup 6 0x1acc35b83410a82214a4dfc123184126f620183fd062926ee3d687ab080e100c011801f04da194a4dcc509062a0e7e60b839f172526de21c86508c231eb43d38610936718bc319843e935f07fc0ab80e5135b1fec47187e290a73084091839088d711444d6811d0f5a1e9c3d48c2d0f5630ac3ce812f08d604cc09880ff01fa2ccc56c8c2107221c442a786f106960f0c67a8db71aa205bc0b6913117be1c6c18088e906521f3442949ad93361eb43d3896b1357018400749a1920e213a4cdc62f0812100c00f816888d718a420483fd08a203f40de44518812100c3178164889f1eb43d386330c52102420383fd08d61144034806d089e309c07b81bf01b2303c4ca8ad9166602cc0b78c64931b0d5c38d8157130f239c4aac8af0ffd2536034800e83670e840d942899a9a34c420183f519a60ce41444921923a22923f2c7fb11c622a23e4c7c90fc9247648388148d931ea43d38dbf0f5630bc3648c189237055c3f881b292331be442088d191da234248ac4d322520ba2489c321072120ce31786210a8220cc40849118f561e9c38648eb80be0362456c7ab0f4e100c1fa833906761acc29d870a911f209c425d10305d11a5e20383fd05321a5c052483984ce08aa419c7ad0f561e9c41c46758f5a1ea43d38675106630b2400cd491b82100c1fa8800907320d43358c2b0de2308241ac7ab0f521e9c61786f1184520ce3378b5a8ceb1eb43d38674902335448858d34901b1eb43d586588ceb19ac33a8b588ed71eb43d586330c5e10fc328460788060ff41fa833d047603f42e0c38b05050e7e363911286e71eb43d38bf30f522fe43338d6885130c741c841d18f4e1eb45f987a917f20ff420381d105322d443368d01080632941448d4886071f343f4428986160be45c341d190561eac3d681d10ca107563d587a90c5e18a437186e90d6e14020e8c5c100e2082c3d387a917f21eb45f981d5004e013c4c68201059e12e407287e10f8a20d40e88b87043a2d44336839f051107463d381d500a22944027898d0f562fdc3d48bf90d8e07420eac7a70f562fdc3d48bf908060ff40ea86c10d8e0c3c5c341d58b82008c038820b0f561e9c5fb87a917f218cc3178409080e100c181898d01f201740ea8acb0156171c1d0821d170e0d441b9810510190dce0fe881083ab18cc203840901f202bc2e0807104161e9c3d48bf90f5a2fcc3ce862f0c52100c1fe809516a20b24336839f186a310c144883310721f3c3e4881511fe05a465281bd0ed629440a7816b0c0e33340ea81dd163d0c0e2e080230c5210241fe80d10606087405680a700be06f2181c7a70c5e10242018b87101a07463d587a717ee0d443d48bf907361eb45f982cf04021704011820b0f3a18a420483fd0aba07440828acb037a223c3e2884b11f20c0c1b983eb10c21f1c470871e86e71e9c3d48bf90f3a22b458f818103062f145f783730b761d9a456c7a712aa0ef40c28bc4911f1eac3d38bf706a221563ce830591be1c7a0e8c7ab0f4e2fdc2ae83510f522fe41cd87ad17e612e416782010b8201c4105879d0c4210241fa830510961f143f087f910be03840a983eb015e04740e881f7163d20ee32f90ce906f18cc2048407009e03ea2e0c7a70c5210241fe882b0b820704565482b8f5a1eac329480d82d229422e0c7a7101a2e1c3d48bf90f5a2fcc3198409080e0874110826716a203ec2e0898c90271eb43d582550ca520363d587a717ee1ea45fc87ad08060fd417786c7101a36fc3718d490d66194c6e0825510032004694480d8f4e1ea45fc87ad0cce2fca400c33b0fe70c7c1c847f1901e23ec3fc47d18f92231a044c40707fa0224111878b803e0a62044c6330812101c0078697043a015c044806701ed1a5e20383fd0bbb018414c45c1834e0a143368077015a316a28dc7ad0f56194c028865089f304340838aa687cf082c18a439187220e5e3d687ab0ca10e463d387ad176e1ea45de8391173619ac6b443919ad20f9c01387a70f5a2edc3d48bbd0c6618bc314866d0b822d2c1c8898708e601c40508ab10a362e9c1cb854909f10e5e1f380270f4e1eac5dd862f0812100c2ae839689f31ea43d38bbd0742171c3d68bb709720b3c10087ab17761e7420484f88a371ea43d38bbd0742171c3d68bb709720b3c10087ab17761e7420486c50aaa13e638f88df11c21f143e3880f0fc622a40d880e10c3205ac0e680af01b22c0a231c06d001d0f9e3d387ab17761eb45db87a9177a2534319862f0c5235a4336866b16962e6c2e0851b08d211cc0318071013202844c38ab104020b3c2e383a108c61f843e2880f036206cc1f385010a9e15745d78a2b09ba458c27c45c18f4e1eac5dd862f0812100c1ab85c1072d146e3d387ab17762e9c2aa87a9177a1b143d68bb71ad219ac5cd866d16961e7420383fd0e3e23843e387e30a360e446228987059e1ba42318345868a0a6228dc7a70f562eec5d385550f522ef4362879d0e3e23843e387e30f5a2edc6b4866b173619b45a586330c52146c239846380e202644c3820108c517061aa83571672014451545898e3e152636085088a370b341678b39009e261a27cc62f0812100c0b443e782d61e9c3d58bbb0f5a2edc3d48bbd0f3a18cc317862908120ff428481bd0d822ac438f83e703522384336866b0f8e2d2c5cd87e308e6) (ReplayFast.packedGroup 6 0x35e23981d081ab18bc31484090806313c0b485010a1203fc29888ad028d030e3d387ad03fa1eac615879d0c5e18a43fc88df018629a42ae835702a6041c2c48c16818718bc204840302ca060c3d387ab0f5a18cc20484070186265407d804b009a1962061c7a70f561eb461580d7184203545c9813301860d540978b4481871e9c3d680d51726035c610885f03fa1ea43d387ad185a0e843ce88df0f5630ac2a7813307d6229c317840908060ff40b480c300420c54360871e8187100c3d387ab0f5a30ac2a7896b0f3a0ff4061800f02620c3c360871a81871e9c3d587ad1856153c3d48c2d0b8e07f40c1879d01862ccc2f586190966113c0e840c38f5a1e9c3108409026a0e441dc83c117be2dec0618166825f1024201862f02d2009c3d387ab0f5a30ac2a788a70fc21ea461685c703fa25ac3ce8051008a2f8c25b861902c2038c2f58c27015e2ccc09780d9032a003a099c7ad0f4e100c1fe82cb058e2d1450b8b5881af1e9c3d6885f0f5230b41d081fd0f5630ac3ce8137026604e4599839106960f0c1f587a70f5a1eac3178409080605a406b81d7132a012c32c41d78f5a1e9c4b582cb058e0b0c5a28b5916f60114138800e81af1eb43d3804d00a226541658b4481ab217c40b87f90f521e9c3d68c2d074207f40c187ab18561e743198409080e0d440eb8a69063618242a7855918422f8c228813702722ccc1c883c307d6076c05780f7132a035c3d687a70c5e100c1f282cb01aa2d140ed8051166604dc8cc40d78f4e1eb43d58c2b063615645f1854f184218243fc81d714d20d4442f88170f5230b41d081fd03061e74627813702722ccc1c883c307d6076c16580d7168a014461c431b8f4e1eb43d58c2b06a21ea461686c710a90a263ce871e82631e9c3d587ad185604cc0988c210de20e420ebc35103fa1574082815283071ea43d387ad185a1eac615807108d629a40ff855d06ae0a245c9839f06360e7c19187a70f5a060c599846b14d207fc4b5862908120ff40de816b00be06141cd800f17be23dc0c383bd0f9e309c40a85e503ad0e6e3d487a70f5a30b43d58c2b05122e4c363839b064625ac3ce805f030a003c5ef8187184e16ec39a8766873f1ea43d387ad185a1eac615828917261b1c1918183166611ac53483570aba01c44b5879d08060fd408e8121023e30841c8833d0dd61c1c38d88df0f8a203c4e18ad9137e017c00781010dc60e7a4e1c1ff0b8e04140d949bf8c5210241fe81bc937711a41b9482f919220ba48dc1ff12350a26144840307fa204c185499f8f561e9c4cf49b981fa28e23fdc8e30ff50c8e3d387ad08d629a420183fd00460c8c427c30b03a90c8e3d487a70f5a30b43d58c2b0c5e18a420183fd1371060e47587ad0f4e1ea4616896b0f5630ac20183fd07ea060c191833d0276003c011830b17261b1c0ea84f99a0a32a417c8d4c864723ac3d387ad08d629a44b5840307fa0c8c0078023003e0c2c27c86bb21e61daa27cc7ab0f5218bc314839f0a021ba2191c7a70f5a0fd4310840903060a2419b81f302d61bac3d58c2b08d629a41ab855d03fe01c43d48c2d0f3a24440808ad9073e171c1d086c103620c8c38d41838f4e1eb42358a690f56060c38686b30d760e7e3d487a70f5a30b43d58c2b0c5e18a420183fd061e140c1cf4183872223ac3d387ab0f5a30ac2358a6906ae15740ff80710f5230b44b586290812100c1fe84f9001e008c00f830b17261b1c4dd811d030606f418dcad90b8e04140d987f102a5060e08e87a90f4e1eb461683fd11d625ac27c800f0806008c1858b930736213c00f87ab185611ac53483570aba07fc3ce86330812101c0ee80f9132a060c0a98c9518c230ec3fd831b01ae1f1c26dc86107d5060e3d687a70f5630ac475896b09f2003c42786f118420ff4201802306162e4c2358a690f5230b43178629020a043456c8c17013602740c081830a02136c1b98bdf184e1d3c33a873505ce41aa4ddc1d519a631140a78ca889f31e9c3d587ad185618bc310840907ea13e43788c21027a150408081f291d7102402e88ea89f31e9c3d6846b14d218bc31084f901fa040466b8541137d13e6310840907ea13e40f949118c5210241fe817d0379213e6a887ad0f4e100c1fe80230616342465682f9172513e608e8289045e1e9c3d587ad185611ac53483570aba1ea4616879d0c5210241fe83f509f206f43608ad90e36171c1d088dd11be1f3c3e2884f11f20ca43b383b90e5e214e1c58bde85131eb43d3896b0f5630ac4dd828900c2003c07e8853166604ec09e839118421c443788cf51a6a354442283011baa0ddc5ef48538f4e1eb414489bb12d60184007846b14d213e436087ab18560d5c2ae879d10a60c163e2830490a71ea43d387ad185a0ff414489bb12d6018400780fd0c5210240de8ad90742171c2358a6909f21b0407f81ff00e21e74310880f11f206c43b3816f0e5e16b461344f98f521e9c3d68c2d0f5630ac31786290812100c1fe80ff01fa0c3c28181bd1726305c27c86c719510a264dd87a70f5a11ac534896b08060ff465f8061001e0a2418784dd8f5a1eac3d487a70c5e188420183f510a60ce437083910246308426e89110a810a263d687ab0f521e9c5c989c30f521e9c3d68c2d0f5630ac363828893871b8c429c7ad0f4e18bc310840307ea)) (q (ReplayFast.packedGroup 6 0x100c1fe83f50616095410e833916b6267c16485410d561adc33a863f17f2199423441838f4e1ea420484030c5e05a453687ab03061acc38541838f521e9c20183f5030506fe1aa8357168e01445364183867a060c5de41b18a62051203dc07b01aa0dcc33a8d6883071ea43d388350306308a099c1ff06ae15740a989870e3d035e6a8912b1b6d030e359863e80f704cc03d840d0c6618a406181b1115a0e444cf880103ae003c0df80d683af088c0ea41bf81fa040441941b19026030a0c1c12319ad04ce1fe83f502660e2c099840d0d6a09d435a872f0d8210340eb807f06e612c431483fd081206fc3d487a70f3a19d40d88adb152e17143b282c9030509d63198629232611ba0ebc2750c7d04c60988ad7158a05cc5464133881a01ec18d8305068a18e40eb8283050218cc314840707fa0fd423782990a2204cc2468813058104c60988b1702de2f720ebc62907fa10240df807f0f521e9c1b98459073606c4335832303ad0e6e03f87a90f4e2b6c56b8ac50e6a19ac6e2434586360c1431483fd081206fc3d3863303a219942378373068a19d467681b11b8a367c2c38ad6868b1eac3d486e307fa1eb42038344864730a40b88be086371ea43d386b50cc61d32182c6290c4216bc33285ad05131adc0e8c40d0c7d04ce20686330c5204ca0d9c40d01fe1adc86e407b80ce01ea097c7cd103501ee035812f00de18cc203840901ee18a41fe81bf0f4e11bc1b986750362316c03d8978836333b462d81a91949060e47c87c511861aaa09ad1730d5504c60b8816d166104be3d687ab0ca6030c10e81d48187101c1fe829880f701e403d8a9680ff1eb43d3862908120ff40c1807f03822b6203fc1830f4e1eb43198409080e100c1fe83f50186047403f80fb109a2654534830506e601e461c814f189901fe09781830c6618a40e8832303fa1ea43d387ad185a171c1d080270262305c09a828903620c6c53487ab185615741ab81b3020a2e4c061811d030625ac3198409080e0ff403c807f132a2d6407b829900ce008410e800f09ba0d2e158823c86471e9c3d680270262444460b43058c5204bc0c1863308dd074623781d085131e9c3d680270262305c31786290a92203c3e288df0f4e1eb418d8a690f5630ac2ae83570511075e674845f18a506ce0fe8304826b04bc061811d0f5a1e9c31786290c42102420183f502d607cc599816d02de2f7c61385af0e92075a098c12f018604743d487a70f5a30b41d085c70f5630ac3ce862f0c521884204840307ea1b142aa813102d607cc599816f184e16bc2d5872f099e1d9c47e87c7112e13dc08381b282631e9c3d587ad18561ea461680c3023a0e842e3862f0812100c191412f818604743d487a70f5a30b41d085c70f5630ac3178409080604c40b58135004e04bc60b8323836615540fe8357020e0c160ab87f1035d059e0598c78826b1eb43d38135025e305a09ac7a70f561eb4615840707ea0ff420180c3023a213453483570aba1ea4616879d0d8a0c1409a412f8f4e1eb4098812f184e168c89b412f8ae604ba099c48f08e61152097c13100da1eb43d3896b0cca04bc22c4131818604743d687a90f4e1884204840307ea07cc5998131184e05bc18d8a69023e0e440998cf70cc226943a541338f521e9c3d68c2d07fa0fd4397873510a504c6061811d0f4e1eb43178409080606cc3d387ad026219940998c17020e323a098c7a70f5a25ac0b3806f0262003a18dc0c3023a11420ebc1330367059453441338f4e1eb41fa86210186047420481f3166625ac3178121023e30841c884d9026615020b3c7a70f5a0fd431080c3023a10240f98b3302da2f7c1fe838b0b42040a098c7a70f5a0fd431080c3023a10240f98b33038e07f43d48c2d0f5630ac3ce862f0806059c0d98c170d8a15540b2813114d2009c08f8107131a0e44375833c83671e9c3d683f50c42047420481f316661eac3d4862f0c52100c1fe816514d2048461084d90b5a150428186b9220d059e061811d0f5a1e9c31786290812100c010816514d204846108131182e136428041318f4e1eac3d68c2b0812100c061811d0c5e059453483570c66101c0c180fb132a1ea461683a103fa1e7409a81310f8a313461d885f01b60faa099c7070c7d030e061812f83060356319862908e5030e06181830f5a1e9c20383fd06e60a645ac867500fe316a061c1830c6618a4239812f01aa008406187c50c5e18a41b981330366059c28080ff0202322c0d48cb28367060c203840307fa0fd44f8419580de003a0b3c1830f5a1e9c4b586330812101c03c899501ee0586033800e82670dcc3d487a70f5a30b43d58c2b182e1b142aa8133112a171c27d413383061eb43d3840708060ff41fa810714d201344ca807913e104be06a8267101903563d687a701861f1409a8c17101e04bc06a87a70f5a1024201862f02d229a40828b930c66101c0c180fb132a2f8c4068133043a01dc5ac412f8f4e1eb431984070812060c07d89950f5230b42e381fd0c5204ba09ac7a70f5a18cc2038409030603ec4ca880f0f5230b42e381fd0c5204c4097c12f036504c63d687a70c5e10242018107026104ce3d387ad0c66101c204818301f626543178403187200cc098c16914d1035640987a70f5a18cc2038409030603ec4ca862f0c5210fc06a812f80f2) (q (ReplayFast.packedGroup 6 0x1526601867b17f913d60ee80ce89bb23b445a44b5a2b208e2259cc1b0e663072258c7a907222e5c3988b9889571cdc39a804688df11ac6058733181111ae3d487a717922f343988bca88a31ea41b98bc30e622f02227c31704710f065a6873316ad0e7e00c8084873b19fc33e807e87370e5c4be80b712fd0e5e05980b515dd0d563d587a7008e1b0c608434597da2fac3368b4e8647071405f800121fa1f6a18dc1fd020e0d4c0ab43198dae18fa182c3b103090b3616d80f685930ed43ba42758986172c31b41c18f4a1aa20dec7a906ca1b743964185840a07020b3c3a10ed104ce0fd84a7016e186449081da813b0bec17f8ee4809b0d5c2ae86190fca054a023c27502ce013402e80af0f521e9c4b6807f081218a41fe8047004e039c0078997013a080416784b901c62b6c3ef81bd030a24440c3890702d62f8459a8c29102a0ef42f281d8808f011c20183fd0f4e1ea431786290a1230643d58c2f02661e9c3d48409080618bc0b48a6d008e18a42848c1902ce25b41fe8c451952041c0a78adb19a626e40de4167803e008c0b342758f521e9c18c809d15b506fe35c874c813b011c3d487a70c5e18a420183fd0a1230640df8111013906fe3d487a7008e18bc314850918321eac617840307fa04cc6544183835608da045c2b105050136045804d072e10e40b3c0470f521e9c204862f0c52100c1fe831502d209d42848b9514da32a40868c18811b0d54126408b809a1ea43d387ab0f5a102431984070116265c4db80f881170134045843901160084068826700ad022e02387a90f4e1eac617862f0c52100c1fe808d0046022c6548509183204ce366809d861e2e5204bc6bb21e5022e3d487a700e202745f28409080618bc0b48a6d008e18a404b808a813b1e9c3d48409080618bc0b48a6d0f5630bc04e807e811b1e9c3d48409080618bc0b48a6d008e18a41fe81c10266022e1828ada809b022c3d387a90c66101c204804d01f2265c31483fd0382023456d4133989a30ec0698c6081171ea43d3808b15b618cc2038409009a03e40468996813b157425c82cf040200cc072842f0fd221a443b408d8f4e1ea420484030c5e05a453680470c6618a421f850917ca306401981071875022e02387a90f4e25b43178629011a04cc59a808b013a003a099c0470f521e9c4b684090c5e18a431083f503ee07d44dc809d813a026c284834516b502363d487a702662f9431984070812013407c8997000a011c3d487a712da102431786290c42100c1fe8169037a29b44dc8101030e00cc281853f1852310460c84d11845022e3d387a90c66101c204804d01f2265c03f862100c6022c046849d16b62fe4609866f02cd04ce02689b2812f011c3d487a712da1024317862908060ff40b481bd14da017c0078101120a0c3c60c810d172901460808a38809b1ea43d387ab185e0e5c0df8397059a0c6c3d387a9009a265c1008027012e22bc3f380e30306231c46488e50f5630bc3ce8133168e01441338a6d0aba09d438f418380fe1e7435482c91aad04ce121882a812f1e9c3d4804d132e0e5c18d82cd004e1eac617807f0f3a20c446586a90cee04cc117825d168e0d54125404d872e0b3401380470f521e9c3d58c2f081218cc20380f7009e01340388b4714da0d540ff855d012e060c60c834516b6025456d81070646055c1cc87ff172a22bc4de8831041609321a2c7a70f522fe4023807f0cde1b220c1c0472221025e3d487a70f5630bc2ae8071008e18bc3148099012e2d6c56d839d03060c8e08385c312350c6e01380470f521e9c3d58c2f00fe1024319862f0c52101c309860f097212c44cb8bf901ee013c0268099012e01c45a38a6d16b62b6c1aa839d12360c160838182859b01fc3d487a7059a0b3c5a3804f132d0b263d487a70c66188433b847f0946304a099c6330c42101c1fa813284eb011c3d487a70f5630bc317862908060ff418a8509172a1b3460c41d79b7e340417f8ca48307142460c413389460b043d487a7182601fc5be867d0f521e9c60987ad16fa1a8405a8c7c811322bc3f3407b859e12e407040478d821ea43d387ab185e1eb43ce84090c520ff403d8047072e02240e08adb030629b41ab855d0e3e238447187e3026620dc329413383fa009c03f87a90f4e101c1fe899700a60b3c25c82670265060e28d807a811301ec3d487a70112146c536408980e201ec01386c10f521e9c3d58c2f00fe1e740ff83570aba1c7c47088e30fc6022427a899681131eac03d83970f5a013c329404780f6009c36087a90f4e1eac617896d00fe1eb43ce84090c520ff4002801f03aa070456d81fd008e2f9432c84b50ab201140208a6d132e0d5c167871f11c2238c3f180e500ee02245ad40478f521e9c1fe86290812007c0e08adb03fa008401386c10f5630bc03f879d080e011c0218a6d132e0d5c2ae82cf09721c7c47088e30fc604ce072807705322d6a03dc6c10f521e9c3d58c2f0f3a1024319862f08060ff40b48a6d072e060c08e813303aa10fc03d81d700460c2a0ebc7a70f5229b44b684090c5e18a41fe89b9037a2b6c0838c190a0203fc298800f11d605120c1c3970f521e9c3d58c2f0d821024201862f02d229b41ab879d0aba1c7c47088e3118a1dac41581830842304c03f84ab03aa1ea43d3896d0f3a18cc31786290c42) (ReplayFast.packedGroup 6 0x27d63d38c0308fe1d2463a497f88060fd4158895d047a0cf430381dd12fe003a2e2c06b056213d21cec63301b2188424d872f07fa0fd448284b3130e0e7423c838b18e636a403582b10ef617124e5c6290c421cbc2d4862f0a7a265c690847912091ee63dc800092bb0ac412046cd8722375466d86cd0a3a2442489c3911b9a1eb43d586330c42126c6d58ba1055a272a462c84511891c1e14d84f48d930044007403f807e11be0a18707028906fe3d487a7037d118631486210e5e16a431980d9093611ac4c384791a8631cc03386c90c52188439785a90f4e1184674891306ee19e45ee446b88d612ac237495b8f521e9c4ac895b0e622572237c7a90f4e11ba4f9cd4b063e37224f6c067019d20ee06980bc81b320ec3d387ad0cbe1a7415c86330d36188424e80d9081e27b406189e493df007c4dc49ed8cbe1e9c3d6869b08ea1a7414d82b90c66188424e80d9229e103c4f5c0c316f127a6872884093c31eac3d3862f0c42100c1fa83390a7e1c4206cc6330f4e1eb432f869b0c421a7415c849d081e20ec4f089e91076278468e87a70f5a197c34e82b901b218cc34d8621093a103c23a87a91a4a265c20f886b11da210444584d709a615cc27789eb07121d424f5cd110f561ea469c84ab05d60bbc37486bf0c7d27a631f86b713cb34a43208d3093c3036431987a70f5a197c34d86210d3a0ae424e829b08ea20ec20183f506761fa48a78d951b32350418f82391052208c45188ed112221044f085a30962278e1b7911493c30c7c1c887ab0f5236246dd84ab0e66135c3768bb88fd31ea43d38389137a1d4206cc6330f4e1eb432f869b0c421a7415c849d081e0a6c23a883b0f561ea431483fd07ea036488e80c30fd234446708d251a6218fc35c838b1a7216b43ed47e98f561ea43148621108a0c042d6914f1b3235046738d911b121f6e1bb858517b244c45ed40d988121e9c3d6865f0d3a0ae406c86330d36188424e806f081e0a6c23a883b0f5618bc20183f506761fa46338d1d19c21944215841b10d621b447688d50f621f6c00080bf0022071465b800f01fe14f40a4851b8a3605a23f4c7a70f5a197c34e829b0d3611d48a788450fd1277e2c284d493bb0c5c28584b493b7103c31f47e99b2a36646a087e919cd1f7645187dc93b3147420f49d78b0a135a4eacd35054237224e9cb250162264a4c8cb23016226424e8c7ab0f4e274487d839093a31bb43798ba2939f1024319840701f2007c07b47b58f6a00024e5c9cb096927362d1845a8ddf2d7c3d587a716e61bbc5b749cb8dda2e8a4e4c29108e5271e07f814a938b107c37b886f11af22ec46b48f1917623c24dfc4090c420fd40fa80fd03ed26f62d38844936f37246a58321199d1f7e3ef8c02936702bc1fa84070582188431984a30c5e14f440d883508fe15224cacd99132a37524cbc9b31a69261e4cb89871b1d26ce68e85131a4926963bd8759008d265e23e847f1b0926562898db8931b188431980af094637346c78da5131a11ec482498d9b1e144c6d7498788f636924bfc145007e031a4bcc0910531183e0ee860f019111864bc846119d525e62c2858119d125b631486210b5e25ae08085a88e371c6c64444b1896212ac3d4839109621ccc5d9492187ea100c19d83fd1b9a34b46e48d4b1b4a0c7c4908daf02020e2c6778377096124861c887ab0f5216045d98bb10e661bb489549138f5a1ea403f8c250e662f5a488c67b0cf212d2482c7a90f4e3004601873117f523f68a6823889671ea43d384b309562f543988bd2902b205420f48f9901e21b245bc8d5116d23de2c18bfa90a71eb43d38dc91b5236dc23c858110a5231646282ad1b5523ae2c088e1a1fe1122462cdd51b7233dc6d588b58b06451244bcd8f1b3236546c5877b008e199c03f489598be32c400c8dcd1a7237543d6840307ea0d0466d851d064a19f41c88679175121de3bd873e90bf027c23948558b0e1122429d0e116d912ce3d487a709662f42426c6411b6500fe4cd84090c66101c01f483786ee064a41ac3f508060cec3d48dcd1a5a37246a58daf063e144c1c88bad0e661cc4895483387ea100c19d861307221ea46e68d2d1a961f1c5d6873322291f961fa84030676184c1c887a91baa372469a8d511b5211e43f287331749206e1fa84030676363c6cc8d951a3a1bc46a04817863e107c6a9881590da20463bd880f91aa22dc343480d80220fd4201833b07221f9c3bd8d39100308e43ffc7bd10511f9e6ea8d351aa21f9c67a47f99b9a34b46e48d4b19de1fa618f87e786ee44523e6c197019d1f1e6e4851d199d1d963b287cd1b291d963e387648fcb1eb43f245498f5a1e9c2a48b6a8fcb44545d083908fc30a6c88a47df973a1bbc5ff47cf8f5a1eac60f86ef17511f366c4851719851f1e289851d19911f1628a867c8c27184c65b8811064234423b2cdb70a2a335a3a4c73f22de135a38dc3f508060cec63e8c67190a31a4378c77b0fe51b5e07e81dd02951b366ea8d990f5a18bc310854519b614741908ba88d9303f40ee81a48d57147433ec41f0ceb000443588ed0f6100fe01f80fa8cdf23b451a461390220c7c1928cba8c1f10243178403028600fc0b445c59b5236143d3862f0c4213d466285450a3a2dd22c4c77b0d0d15666cc862f0c42151466d851d06422e722aac77b1225))))) (q (q (q (ReplayFast.packedGroup 6 0xab42b9850e855b198c3d487a70e961ad44f2420f81ae00fc1fa8403067618bc310853d01b21eb43d587a90eca184c1c88bab175a2ea41078573137a34b469a8d250cf24512107c6630f521e9c3a8874b07121ad442286c31a61035e01f866307ea100c19d862f0c4214f439780d90f5a1eac2038a05118a01ac1c482830582194432986d70856090c3b28613030500fe06c87ad0f5218cc310840307fa00fc6c78d9901ae3504107881319fe0ab418084a3081e19940618d91061a362c17d8759008e2e4433c8b8a860300fc1568c6f1b12035c6a08d9901b2363c3d687ab0f5218cc3148621093636142d485810602261c50b846b180a301c604836f0cf644c45b68d9104ee030a156c2ad041f00fc06b820f081e19944f5420f81ae278401f8d1d1b32362406c8d8f0c6618a4310840707ea126c6c285a90b02083c63782c1130e0a845b6420f81b2363c6cc83011a821eac3d389eb0c721c2c386850b028204fc18b912b041e08941bb8ce686031eb43d3895b12d219e44b240d7807e036444b403f8f5a1eac3d3862f0c4200fc31c86650ca2194c215824301ae1c2c386850b0a7e04fc18b8337041e0c040c18d3886030364230839c841f1eac3d686530ca218ec319862f04f2244a06bc0d7007e199410780d901ae00fc3328905140218bc310853d0c5216a4319849b080e0fd41608549132e26548a788530542144c63a40d78c66188401f87ab0f5a194c328863b0c721e9c317806701ae1c2c386853f027e244a06bc7ab0f5a194c06b862f0c4214f4314803f0cca16a431980d909360c0201fc03f08131eb43d580d70ca50ab6158823d01af09743b5403f81b210246e68d39007e322423f84b2807f102469c80d7055a27842aa8a1b007d102606b82ad081e030c03780d90c6618a4310840708060fd420484a30582115c22d828304fe457c2b985ad06de065c4158adf0a36156423f8c810c8231e22acc7ab0ab234946338d111a622d746069131132115663d5914f0542303464086c30d9e2e2228dc40f0186036486d4409855a103c06b89e1081218bc201855901fa077431f851b08dd15662ac80d713c20ab42aa8475081e030c3d587a90c5218841fe83f50b5a0e2c508829b229e34946888d310fb633822acc0d713c20ab42aa847501b234b48a7829b007d1556037840f081218cc3148621080e115c22d85ad01fa0774007882b0192024c4fc403f80de103c1fe83f505060e2c07e81dd13b6003c01f80c6855b036415685551b9a34e46448a010965155606c83f5080e0ab416086290c4216a4319849b01ae27843d687ab0c5e0ff41ce8a1114020e2c4ad806b01fa194448986528a330c5c17642ad8c660364310849b01ae27841fe83f500ce146469c8dab055a453c14d828309ea0e2a28cc0d713c2019c31980d90c42126c3d687ab0c5e0ff41fa839d08c20e2c0ee80c90ca2194c027843e873b1eb43d58d2d1a9636bc6d28581073a142c287c4d7111623b443590d4873b1eb43d587a70e161c4435983170ca6371c12182371052208c45188ed1122210426a86d305d1035e06c86330c52188420183f501ae128c41a820f081e01bc22d85ad0a1e0cf41ce8dcd1aa63754644847f0ab1143e3d687ab01fa27ea1cec0d91026188431984a31a0618bc29e840307ea0cf43b289f513fe11fc6348c850aaa318a107c6210c660364251862f0a7a100c1fa89051402083c6ea899511ee1f7c4ab806b067a19f407e86c8841f03644828a010c5218842d488130c66128c317853d07fa0fd41ce846b12b61d9450c838b00d603f400789cf1222143c6db8d0910a61604137823b16a6083c5a1450f8f4e1e7431986290ef6144c28c850f008e01fc6058993186615d425c86191156232446384530cd626ea488c9cf0fbe08fc0a38db7190a09744cd8581188e3174069898e920b18a431085a90c5e14f46e4898d18f920d631080d901ae18bc29e88350e3626cc23f899709670a848a740d78c5e188429e8067120a103c4bf862f0c4214f406c87ad08060fd441a833b01ae34e46a98dd5132a0c7c1c889111751035e1fa84030676036431786210a7a20d448280670c520ff406b86d70b5a0e2c50884b3132e144450dc29b08ea453a06bc3f508060cec31786210a7a1ea4309876507222eb43bd87330e62035a4fdc82b0ca2272e319862f1227012421f490581b218cc31083fd07ea126c482808b13f60e2a482c6290c4216a431980d9093618bc29e830188060fd441a833b06021bc669c8d531baa0c7c489430187ea100c19d89cb060211e46d486f11a850c0631786210a7a241423587650dae0c0250ccda90a26367250bcd991b121e9c31486211b0a16a44c385811815284e03382b1019d022e033808a94231184505c06f05051f3620787cd08b525fe158828307fa0fd44bf838a9413198c89048f78c66188424d8dab055a188431485ab0c5e14f46d58db9132a23dc67b4a058c660364310849b0c5e100c1fa8d2d1a6a348469c84790cc60cec3ef91230a791f7e4e887ab0f4e1f7a501c41109c618fa43fc73f22da21fa500c98708f231ca4ffc7a90f4e30045e38733180527f626f863e93f7100c1fa895d0b8a0cf24fcc04101f527d6037840f0c5e188429e872f01b218cc1fe83f506de0e2c4bf84a308b615cc4fa877b1b6e32144fbc47f2285) (ReplayFast.packedGroup 6 0x1f062068c5882670f1c09947b18f9624323cbc40d0f2d19be03280fd001d044e33783048217044c08582e90fde04aa3d7c45f08891e6e17687998ee222023cbc02313711e562c184d68f1311ec20f478780da1f32026c1ff00991c7e03689cc8637155c18d41678f42059a38ec7a30e3d07f63d1871c835f07f40d747858f3e1e1a3bec79f0f111dde3cf878481bf080406f40e584020392070c20101c1055e0ff815682a707fc0a9415583fe05523b3c7a10ecd1da63d087688eeb21a442c4773915e20622e0c85b0b811dc642d88488ed7216c405476590b61fda396c8a310111c6e45187f48e0f238c44e464791f6191a378c8bb100d1bbe45d87ec8ddb23543eb46cf91da1f4a323c8b30c8d186645886188d9b22ac30c46b191521862354c8a70c31184e452861887d721941f5460f90c60faa000c7af000117063e08000860b1ec400041d983f60762071c20101c5076e0fd81da8137026c18242c98f520b22166c209059901ee100807a88a71e942294559804645aa2aac36115bd03ee10480fa81eb082407a40f3841203ca07cc20901f103de10480f6837708140dd4457881e115a0fbc20303ed07ce10181f28a931eb435844e9882213a2273c41109cd139620884e4884f10342134425881a1092275c41109d513b620884ec88b7103c22d4169840e05a20b1c20702c50596103816488ab103c22a4459881e116228dc7a90eed14463d3879a8a1f1eac39644f581fe437a0f8c20303e107d610181f489c31e9c3cc44b38f4e1e5a252c7a70f29127e3d4877488ef1ea43b9446b8f521dc2204c06f0a21092e12583eb10c20e76471882c87230fac30c91d910cd0d5632190ba861b1764234430190ba0faa162c3eb10d2219a156c1dd01910a8e24b842884f3017407380a6837f03f40ee82248253039c06340d980ca13d206bc44922e2135a04cc5130b02450a022c4a50c3e127a01fc409008a447401f4045807e104450484090089012645085ae808b036440d803f082203643198621080e0ff41fa80d700de199402284a3058227342e0404581ae1994037803f0822012422d89fd01b200fc06b806f037e01242088665139a115c22d83fd07ea0e2c140828305360264201833b080e04a4309882b028e003c022821f04d904a61fa840306760e445da87e70dda1f7c33c87ce81330fd4201833b01fe13848b280c90c2602641c887e70ef62252024c1bf07ea100c19d80d70cca01bc01f841107fa01242d1838b05060a6c0628a03001e04a44fe814a8253184c406404981ae01bc01f84110f5a1eac31786210092151407f89fa8093035c037803f0822199422c87ad0f5618bc1fe83f504f20e2c08086510ca601240944279837e0fd4201833b01ae1994037803f050603144e383f508060cec30984b11aa61b3469c41bf81ae1994037803f01b20ff41fa81bf0b460e2c3fc820f85360a0a0dfc0d91a5a0c346e683f508060cec3d687ab07fa12c41c586510ca610ac12181830a161b5c3e340d7807e03643d687ab0f5218cc310840708060fd424d820f0c721944329842b04860cec15180d70ae606fc160871b130e12cc20d8871114620a413c87df0dde1dec26c82a106aa1b8469842799a6a275411a41bf8c52188406b85af00d625b41fa8403067618cc06c849b007e104431781be81af036415183f508060cec3d587ad041e194c32886330c42126c01f84110c5e035c38d8987058a11ac309827901fe244a06bc3f508060cec31980d90c42126c01f862f07fa019c1ce80d701fe040415685450fca0e2c180439d80ce1eac3d686530ca200fc20889ca841f18cc06c8621093600fc208840707ea083c160871b130e0a8c23b89fd01b218cc310849b07ea100c107833b0e36261c1ce44b39b9236944e890f488ef0fd4201833b0f521e9c162830d073a142c20f886b11da21e423b8da913aa2dcc5bb873116e111de20886ef0ef60a841aa8d3108c31adc31f439d8fbe34d44ea914e861b27cc69642c58f520e445d28731173d0a8e1fa840306761bc2107c63301b2188424d803f082218bc314840307ea019c19d820f0b5e25b40dfc1bf0a8a0e746d28dc91b9a0fd4201833b1a5a27cc1c8877d015e1e7436b87df10661f1c23b87cf058a1aa415188c1120e20f2107c3f508060cec033863301b2188424d803f082218bc06b830d0202083c1cec3f508060cec36b87e50c261f7c1c884790ef636aa186c63301b2188424d806701ae0ab41fa8403067600fc208862f07fa0e2c141829b073a0c042a280ff001e203418f8d39061a34821cecdd51b520c3623c846a86031f7c23c8dab1a420c7c25842ad87ea100c19d83fd1aa634446a88d430ef611e41c889d108d6184c40b87070715035e1fa84030676019c31980d90c42126c01f84110c5e0ff46968dcd13e62484258838b01ae083e2a281bf8c1e003a06bc4110f561ea427686d70d6e1f1c6e38bab0d862eb201fc7a90f4e18a4310803f0cc6035c35c81bf0e960e244ed85aa81af102431786210a7a00fc33180d90c66100c1fa833b01ae363c6a08d951a3a0c7c42283910fd2126c3ef8bb50cf21bb43e740d7807e198c1fa8403067618bc310853d01b218cc06b840f00de083c251845b137a34b469a8c6708fe1f7a107c20f007e0fd4201833b0c5e188429e87ad0f561b5c42289971a4a)) (q (ReplayFast.packedGroup 6 0x12ac0c389b7102613e24dbcb8d142a041c55244ab8806297435983fd061e32a46c087a9136e12ac40984f9171a28545c1810703122a924dbcc15171e043453344e39a9a133c6c087a90c5218841fe83f5071633cc2d6858506ee2f6a023c2b11ad200fc52e80470d661aec42644b182de2b0a023ca5d1b021ea420183fd07ea011c6db86b702020c3c6e88d51195a0e2c67a875905fa0ddc5c14047937e1a6c6c087a908060fd40238c7d1b5e03fc08084b1199e26dc19e8cef0eb2071458040479b021dec02387591ac212c652e8d8108060ff41fa86b709c603fc0808d4d19a60cf41c583210961297e409829890bf18cc314885e94bb025c52dc40f23252966008831714af22a41764a5596c62d943988b609217242c0e04a058c862812529c47508351a6e04b865d0d3528d6247845a812f025c6b4803f081a44b435a861093e3286c05148878be20f2c443499f90d2459c09348ad862e142c3e7479d8d7244b23bfd1c90ef91a9e5648b1b02da2f022a7c1010b4a0672228ca7115d205c45734097812e36021b9c0e700a90d163318389050106862068a08812f35a40d086330c5200fc23487ad0f56194421c84070806194c3978d5d0c4201fc3bd837304da0d146bd89f1012e16a46b08581052211421a2c1a10c6618a401f846900fe1dec39786210a9e0d142d480971af5153e1b981a10c6618a401f846900fe1e043bf86770f5a1eac3288d5d0f521e7420383f50aea161c3988bf117ea19ec353867916d22f9c16080c5084202bc58e8be903f607642a78a3486e7204c874407f80fe0dca228c7ad0f5222b45a78b570cd62d521a2c7ad06e60d142288beb04de19ec5b348ad850a1eb43d490d9068906860d090e91ad106866b481a10c2319046bb41a19ad235bc01f840d0342075635b918e834318a43978d5d0c4216a40d085811ac1068601f8813115a267c0d084b11af6346418f8d3c834318cc314803f08d21eb43d586510872194c3978d5d080e0ff41fa838b0c220ae413780f9068a07544f882210341294618e82e8855b019415649ff8cc628023d3c7ab0f4e27fa526cbdb02da2b52525c53109d911463d4837317da1ccc22843458f5a1ea41a249f1880e100c1fe83f51ad2117c4f84a4980c2029a13cc01f04f1291e033827e80ff01fc33580468e931dec3a44a4580da168c22c4a43961a2bec09189b4948301bc1404a3f8ec60e4251ec291004608a2517c021145d28ee206912c946b04bc30c4a31863e12d2517c253045128b66bb8d6109e2326a4abc24312ad0626002803f081a18a41fe81889237041448d4a298852137c204469b8f5a1e9c246869a944f0cf411f4a25881e18cc3148621080e01a422d85ad0cde077450c80c89443211c1764a1f854208d209dc13b03e5286e02780f89433010c07d4a17878a1aa2508c0650336023c0634a05902634123f9c6b3140a1fcc6bd4a058d6a1acc6c0877b1af51fce68c840307ea0cec3f98d3c940301ac1c48282909f100c1fe884e93ff14ec38849fd8ffe08da4fdc0130f79242e3e8890a93f31a6428843e984021b3435887c90ff6038c1f4815693eb17242d749f3886a109c2b1865093d70b5c2a449e587b607d24f0c5670abe108a4edc6bd0b4a040427546758cea106a4eac42b0ca9274606780c9139f0b5407d49cd8e2a1bda4e5c4790889271e12a88d5047e08ac1ac83d5067926f6300849a93771d9c1e2837893730c5c11f4087803206a404386ed0f6923061338439118208a421282dd10c926ce2d281011129266e19082ec80a31044028418b8822062a4cbc7b90de205da4cac1f3019d264e1d582d10815264618f82e8931b190472649878a7a05124bfc45f1c7925b622f8e3692b70b742a4495785de08aa490c8d7104d244e0a189118aca14f2483c6af0ca524163b185bb072123ee320908e91ef1524476c4bf0849238e320902491ab095411e450d8a1a1df2464c265118f0c1c11548c5804643aa460c2670872195245dc33b028522c687f8675116122ce2858818916311e486888a1089122be00f800e915711e44ec489d8a62063421384bd084e225421a889c9153440c3dc40ad9bee005476840a9815a000c05448a786be143a242c485068710c4212433f86860fbc19f48a582e602fa451c325063e398a450c5730a16225244ec58d0b3218da44bc01d1dc1225635e84ec912303a4051487184b608f2435c25b065608fa434c0150f71219e23c844510f2439486844c5898a1522432c4bf0a91218e224917109a921863208e7a90bb095c11e485b833a08140db86368fbf13c426947518b061f7a3a7c7510c721d3a20bc479082d216600b87bc90af0c9411c48538ee60faa424c57308911fa63f4841e908b1dcc42b483d8ac6143a41ac0171bf920ce17d82e8905b00643de482b848608fa411c41d103745042694819829e005409591670f71205e3de884705d120364408444901700542e0480980ca201e0ee80c68ff3090411e81e3070f0d6c19e438187020e1a3fbc2e9021a134a1c3c38708151fd646f83c50ecd1fbe127823c8fdb00543de408581a602123f4c4750df21de435147e78892142c23a84288fcb160c212842708ea142c3efc44922e21e523edc583232e1e523ebc2bd04791f4e1d9851a8f9f13c417e89148f9b0a6c12047c781a6004c3da86ed0109) (ReplayFast.packedGroup 6 0x2e9600f90ea963f19941f68385163e2c72422c3bd06f621140ec4ba384aa19525d0c00501492e7e14d858890570c5c415821a973b145c3a44b9b8a2e44aa5ccc5130a2a33525cacd730c8a33ea5c9c203040e03f419b81429723145418e87ce971f145418e912a971b10ac1218656971733443208cca9713082410180c8970f199420780c296fb2df46c34b838412080c24780c896fb168c6724b7b99f6190c6b241b18406081c07f81b096f31c843714b778d7618fa5bac7fb09b52dce1d0876696e31c8432b4b6f8a660cea5b5c6cf06092da61ae823e96cf0d841ac823e96cb066c2e7818496c710e42124b5f88f619f25aec05900a61584265831296b7002c16f82d301952d6616784b9038126b631e86e10dca0ebc1b083108a8f0d5c2ae8155135a038a2a1c5470c3a150a5abc411081a158429e4b558c7a001c18486e3076608b25a9c60503ed0a5e2b3855f084d0a5614a829706212d46034848f08ad1a86214869f0d42196c34b4b4f88be111a5a5c65d0926115a198c331048128be28a84d284a7094c01088d5045628bc5a3c23f07aa0d6401f4b4585220a02139c273044d2cd659a8b4508fa11fc8284b45a0b611ec82a4b4387be18140fa4b3f8b9a127a59ec4c101f5285e110823c84e309c4152826f142d2ce61408283051e0a2c59bc2af06212cd674a8e8d08f23a3a138c255000608a413888d4966709541af823e966309bc46a4a1784aa09fc1408ab1044e0abc1ac8a1695c70a445714b2586be0c42571c27f0502112c5714b1b8bae2c6a591c61b08e51d162fb874509652c7e33283dd07a6282a58ec74f0eaa1ad428d4b1b8c6e127c1d48280962f18041ec84b296031994553840915f710942148a658be62992576c5ff13c92b8e0118291147a2b2c571822c942f0e8c18848638b02218a460ca170ecd12160108267118208a402b8485092e0b32571c3a315c52ba632f827e95cf0e240d14ae385a60c4256fc5d903092b6e116836104512b66010826304512b5e010826304552b2e1488023147a0d84116476b8ed62202564c2bd04812b1611483ab04552ac612a823e954f01bc22b44718b02135a236c4710c4e11b2552c28f0ab2008c1d6822c952f180427049f98c0227e2546c367028500f60a7803c81af160406b4a5d80ce0ac432f8a5d011529c614183a504fd29b612e823c94d3197c3514a67899a0b8c2a44a658ac209d2531c47d0891280633182b3140129861bf8280948f08f4523828294bf01bc3328a0b14bb08f4523c27f079a0d6c4f84a41850627c413f4a2d87ae05042ff81f694530f5c3018045094207dc25e8141084d289623e87d988921f6405f4a1b8c0618143514a158cca2902502c0d1019527c616c83a5062126fe2c3873e9377108438549b784aa195a4d2c3cd0505264e10482070042094c02949798412080c44ec2b1018d217e28a914290b70acc12048518bfe07c2427c12d083e1d94439484d8abe17ec18948138f1a1c2a3f9c14d062e051a3d6c5a108b1065e1e885f9032e07ca3d5c2db12f11ea618e89fc8f4f0174073801f04f202941d8838c81eb03ec07a82d5148d1dce034866108b11b6632d8c588c2f183430a86170e660efc4dd469b820a15440a946978bfa0f6438484b28c6f0ecc24f45718ae20dac0b4463385c603ea317c57102c918a634685488c431524308c49f0cb6181e62c851a89f3007c0c244e38a7610a2255c6d9075e18fc32d849e8897018413f83cf0501102e2e585d109d5101e12d832d047d00fe01f8992880700fc44e43fd807e216a1c0c03f070109d601f827487eb00fc88f4313807e18da188c03f0815062618983f70621025e00f815b06e500fe89c803f012e103c89686b51aed01fe2b9847508b5011e3b98850807f35a40238189099e297403f86bf0fe600fc34d8d6e83af15cc2044189807e1a6c52e8d810312352c6a286b70d7635344d28d508313025c037803f14ba18e420786290c420624247840908ae109451485ad03ae19bc0ee8a25012603220ebc03f012e06242478a5d145210a431786210a821acc4264189808e00fc34d809700de297431c840707fa0fd4160827f05060dbc1c5818903ae291442f8a6a83af025c0378a5d0c72101c1fa8047007e1a6c160828306de34946d78c750542445418b831f063a36dc3d38cc8831303f40808d251b5e31d46648187863a0a8488a4047808e090452e823d012e01bc31c840f030e003c30386b32279061e04b806f14ba18e4023828307ea0ff41c5836f04fe08f4203885f043e116452282990ae6138c51686111a92075c8978dac808f011c6b4807f94ba1acc3084047808e35a40c3803f012e297434d8d810f5a1eac31786290d7e28a42848d6f0ca21084273844b00fe1dec87141879026213a06aca4d165d011e2558047099e0014158803f14ba18e404b862f0c52188420183f501aa16b40cc80fd030e29042a0833d0852109c11f844b0312204c34b41898c66101c50d40d58956011c2678005056200fc04b806f14ba18e4319862f0c42101c20183fd07ea116427c826f0716062407e8541067a109c11f89f101a913e652e8639012e011c25584cf0d7e101c1fe8a4114be138e148884e895735a452e86b3095636043ac8a04895729743598047099e1ea4317862908060ff489c84e301fa0594654830f0a06))) (q (q (ReplayFast.packedGroup 6 0x7e410283fb0c6a18ac202855505860b3c5778b2b0c52152432686770d261a4458c8b2102622c7425b85ed093e1df41e087b08aab03740b6857f0412080c4be8393049607e426d83eb0ff602243588b190aaa193c59646c38ece2cba2aac0dd02da080c125820912fa07e42bf839309b61fec1f580890d622c643268b2b058a240c47483fb0c56155428d86c10e39155606e839302da02cc101820507822cbc0b387670d8e19b43608af90aaa1142358c033096e1a9e0ab85eb835203922bfc2030f4a1e8c595864b1659147e01882cb16ea055a06ec20501ba2b54102862b07f6127c28d86b512560b1c1dec6630ea90b1e31183f30e82030c5e240dd8406081454283bd041225dc12586350eae0e5406e8ad306ae157428f874f0afe0b1c16182cf152a2a74568869112b515fe2ae83570f42081420081f907f60b14474871d0d821b1c1878aa28a3f081410180b30c460fcc6e1851f096604c41018205150a17c43d0820912ee07e42bf8ad1059e12e4162839111d21d8438e457f8406081454285f10f4208244bb81f90c6a10142a486770efa2424486890f0f660b1438e82c30ec22a743e58693095a2b3228fc7a1040a08244bb80b3040607e431a86eb03fa237447491c9058a0b1c16182cf152a2a74568895b0d2219dc3bb813081bb1d5c12580dd0e9e02cc6e18205041225dc101851f15a219ac33686a7152a15dc624803300622b1c3278a908aef082431a862b040e15dc327916100a515de10483fb080a081c02d805504ce1e2a28fc205041225dc103864b0c922a441b8c05b0062312206ec7570c62188c20083f301ba1444259850f0cb61ad43a940dd8eae080c1028a85049602cc10386fb0e021bfc5578149023e336406ac6630ea502ce311820507e61cbc05984b309c2035437d87010dfe03741b8851f02da24ac8c7451f840624c48c743718406081c0a4862b07f61cbc24f8b0f17b62f445cb812519961d643908cd081bb1cbc31183f309661bac270862b07f6127c10181f9040e15dc2c2857f06e20dd425887a101ba05bc2f58a43161a15440aac6b10e0e147a06ec7a10406081c0a4820903f2081453c897515522aec08f83490786154428f8ccb113e226c3af83470602184c06e815486e3080c10286c281ab02cc31583fb0e5e127c101820501aa0dc4361c17302e21cd454543718e5e188c1f984b30dd6138410482050c1e0dc42f5816f12ea12e42568abf0d1e2ada1b8c37106e919ee104820312f60b3c588460f84060814589816f158112c61018205096117ae104820312f612e42568b110d1e2c221bac203040a081c4d1816f13690dc62bf8577064f07e406f415380f606a40a940d58e5e188c1f980b309661bac270862b07f6127c101820501aa0ddc1b883750c1e0c9c569816d16590c9e12586eb041207e410287a306ae15740fe88dd11ca23a44d087d1058a19ec06f86c302da17bc2f581c912ee2b34567832705861a643848a988d8719dc104820312fa2d641618b2b0d222bba33dc6770412080c33d816d12fa2d642568b2b0d1e2c8233dc677041208144bb8b59095a2b443478acc8c1f18ac1fd872f093e080c10283c112562b543ad875d1b7a0fa632f80c2878305b42e38b2e8497080c1028207138205b44d440df8f460d5c2ae880281ab19dc104820303f208141038b0f13122f6c55e8a3317b21e842e383570aba07f447288e70fa22d645eb868f179217bc25687ca816718ac1fd872f093e082410181f9040a18d410381310f3e03545f18b0f13122f6c55e8a330be2171c125860f058e0b3c16582c307822f5c59d8a5512b6192c326869317b22efc5e4855d006612dc05986cd07d21f240d480de8c1f081455e862b07f61cbc24f8bdb0b8e0e841018b0f0be20f2c1038a33041226243cf81f90c1e0b14474867b17ae1b0c5ec8649177e12dc2ad83908d8718ac1fd872f093e2f6c1038a330aba1b0c38e467b83f20b14466820916b22622307c203161e17c41038a33041226243cf81f906a60d5c59d8bd90c962f5c25c864f03822efc465855b0f95092e31583fb0e5e127c1018205026203545f18635080a19dc2a48bd70cf6092c52a40e381c61f24307424b8c560fec397849f01aa2f8c31a84050cee15245eb820913120b3c33d877b04062c3c1028abd17b60e842f883cb040e28cc3cf81f907e6214c160822f04962cec11d8b97023e0d2418089a10651092e167803106a6092a429c6770412262431a84050a922f5c1678205157a0e841038a3304062c3c0fc80af0562214c3338d27222a351a429c11f0692214c0ed40d58406081439b873301a92f8e10182050e6212c62588b1497c3188c31a806700de12825efc5130fbd21fe1bb858710aa1dec43f4bdd81fe001412e823f00b2195c1ae862e97ab0a5c1894bd385a20a625e6cfeb09e23b425e5c5f30a7d2f1e2b581688d3f197c34f4bc589661b642884bc38bfe07ca553c665154d2f0616d80fa9777197c15c8282977311f42248baf10f200b48a980bc8fb311f415087d8976f109c25e8428976b0eac1854bb388b212ec22d4bb18f721bbc881811b02e20baa5d7c47d11c1074e002800303a52eb630284b2975700840b04ba9881e040438f85a30c7213b244ac2b5054e0c421b2c6e106ca1b9a426c4bb0d7a102c35e8895109a13aa5d3c65d08b5) (ReplayFast.packedGroup 6 0x25ec20083fb01c601c40728031062a087457040e38c6a18ac23940dd8406081453c83fb0c562dcc58a851b0db62c2c08384fa805301341ba8209040607e410283fb0c5605bc2f2897501ba04c43cf80e3157e12e4014849f0a362c743608661037a183c36d86dd15722a7c2db8557021a1aa464f91cf0b0613da0dec205009a05bc07185e504060374098879f0c560fec014851b0d82127c58e866106ea0d5c2ae8209040a25d455f84b903f218d4315871d11ce1f2c2dc8469156900a61048205009a05bc4ba80e3157e12e4167820301ba04c43cf80290bca0dd405981f909621d3c2dd8dc30cda19ac5498ab5037a183c1ab855d07221f2c3b188e70e3906f6104820512ea15dc624803300622acc3278a8e82af242c3be40e38406081406e81310f3e00a4104804d02de25d449385e506ea02cc31a8405040e152433b807b0efa12c43a78909121a243c2dd8dc30f66038c307864b0c920dc454740e3841208144ba81f906ae157438e87cb0ec612b41628ab705861a4c54d40dd80520824102804d02de25d449385e5016618c4200820303f218d420280dd157e15242f6868f0d1201ec54d8ab7019a038c25882c3016212b463b8c870f421e3436c8c830a1e31fc30787170e3228fa06ec205009a05bc4938375016618c4311840104060fcc103815701ba183c37d83971552052408f8cd90f1a06f206ec677041208140b7897509720b3c3d285e506ea07e42ae80dd040a249c2dd807b1585055e026816f040a00a431183f30a22138437581570c1e071c2dd8ac30e82038a0e3c04d06ea0824102816f12ea12e42f2832682af188c1f98511041208140b7897509720b3c3d289270bca0dd410181f907f618ac10386fb072e2aa40a48abb023e0d2466585510e42146c66889050961038e102892707f618ac2dd85b715862ae418c851a81bb1f2c46581c080530824102804d02de25d449383750166080c1f283cb0396071c1e383c302622a6c55485ed0df62afc30784b90a8e00c401487bd151e20a4366823b046618a469b878d0e0d0136101820501ba2c3c0268bd701c60f2c1e381310bda2d82071c20501ba2af41018b0f129e18d4202804d17ae152403d8a4d0742171c33b82071466038c5ec855d06ae055c1048989016607e40e481310be21df4486890f0f960b1425682c317921a4c5b041c98c6a10142a482091312080c58781f90bda1a3c5b08bc9058617bc256839082a71fd438e407b87f618ac308404d840e037451980e317b2055c4a78205157a08244c48203161e07e41fd862b009a293424f91a90a350136167855d06ae0e8402681cf039a07241f5808912aa054a026c3a10b8e12e4167855d06ae0e4430c81cb038e0c0c03d81a90099038e0ab80dd129e081c5198205157a08244c48203161e02cc318840103f20fec31583c101c60d4c1a4834f16762e5c5c0864b0df62f5c09884b90be20c6c28d850f0c9e29343758bbf0b8e156c443431b840e28cc1028abd04062c3c0fc86c10dbe1b745e78a4d0b86155c460415781ba253c1018b0f016608141fd862b0f3e1e8461b8131149a1d0430340e381ba0f8c1e080e3040e28cc1028abd041226241018b0f016607e41fd862b080a0fac1bc84db0112255412583c5073a2efc1c98b3b00620c6c5e781570a36293432485c702ce09345eb820b097219b40728b4d00e20a621c9c0dd07c60f04071839287c7253c1018b0f040a0f2c1e181310df62e5a1e0c20501ba2af41018b0f07f618ac1cc83a117021c045264393840e28cc1028abd041226240fc83eb0496193c5df424b92aa02242ad86b082af1b0436d8a4d0b8e1d9a071c20913120b2c1678b3b0c962f5a06ec0b30412080c0fc8205049603740b68393126225f407186090c2a18342ab85510ab615745938b2916322cb40ab839702620f041f182c505960b3c572864d16550f8e10183530c9e2b921e0c6310802080c48789030f0a1bac28786c10db61b0a1cbc6310c4610041f986ff037b2f142874157840624c410283b9077e2bfc37d813081c7080c06e816d041225f44988393049602cc20081f9040a0fec0de8ae500620b2c1a983c10262038c59587a509720e5c1dc8aff0df62cb40ab89af01ca04143f18af90f660e7438e808d0d820f9a0abc353059600c4101820507f610140388077035211440ab82990ffa082c417808c872f0d4c165803107d6147c04485ea81c70824101897d03f218d420285490d1e17b459080cd15de12b41cb83bb1862038a1e0c24b06a60824101816d12fa0b2c018839303f218d4202879f077e147c16283eb0352243c04480e50c1612e43be8b2b0cee15220dec20301ba05b4104897d1262092c05981f9040a0fec315857f0aaa0f8c1a48357069e2bfc5968af90c962cac25c86fb026206f43758703165217a43c2890d0f960f04380c6dd0a3506f6101820502da24c437d8131041225f425c83930c6207e40de88a707822cbc3a786c11ba61d9c47f89010fa21f2c3c18b588df718c431183f30e022f14453455581ba05b41018931016608142aa83bb07720efc5778aff026208ec2f68b2b0d9a2cbc31486fb0e0f10041f9833a8df71e343338dc28c53188c1f986288d9b0fec315849f058f0b1c28d46298a22138435c80d48bdb18d420286910a91155606e816d0afe0824101897d0166)) (q (ReplayFast.packedGroup 6 0x29a21a3c4110e3d08ce3328232868b019c5dd432780d22e0a18dc3df17590c661ef8b5284a7264c1294315899a18ca181c06b06890b3e1b5862e85970f4c3a242c98bae18da163c6651415026e2ea809a8587176c164424f8ae6142c276424d847e0904128824f166d092e007805501fa08ee1b38164846701bc22c41fd8766174c24f41f98612089a0e7c66314c107362d9861b0b61072e28e841c83930a848938687038f22dc41241c1866e09020dec5f709c104d616784b90269059e28981578b0607ba0a9d11b0fd60002098c16d154503961018207000a0512071c06308b103863a9874f0d7227e206fc775120502c610482031642263c0588b6c81bb191466e40b58d7614bc27640b389262e9a04fc77b0df1023613382288053080c102819f0052338a044c7210ca101ee3908652809b206c20f40338a2628c2014c20904060814059804d005205cc0b8897100662a1c16784b900f6022433b808d02620efc0ab408d811219dc03d8205009a00a40b98209040605c44b88033150e12e43d2892503f20fec315808d16b2232c3e585bb0b6e2a2c540849f0a361d0418c408980f60814026802902e60824101817112e200cc54384b9059e1e944928207133202cc318840107f618d431580890a362a2c2dd8395013e04c43a783bf1b86372c335867914fa29fc05a85510aba2a0c544850f0dfa11a4226863e816b080c1038205133218c40fc8613072247241a483570f0a29dc54486eb114d027e31583fb0a3618a2046c2050406249410389990aa2157454183971511022603d8205009a00a40b98209040605c44b88033150e12e416787a5124a081c4cc80b303f21b040448a8b0b760e543b389010f96155c2a8855d15022a0c54486df072e29d4098834f0c2d022631583fb093e0134014817302e202243318b1c81130814101862b07f6127c35a89250e8218fa03dc04d005205cc102820302e2249431183f30bbe178c2be857b0bc22a0c0988a7f01c60814026802902e205cc101892507f618ac03d8395071e2a2c53a84ab0a3501ee014804d02e605c410182050bc604c42f08a7f0d3229cc1dd8677040e266449285df15060e5c5448357041225c40198a8709720b3c0fc917480670134014817102e6080c1028635080a152401985e30bc204c43478a7e80670134014817302e2027c0448203040a249431a84050a9201ec54583950b761e841048971040e26640598631080207e43e5890110621d9c360808d14f600cc05a8a890c96143c02d8c490f1a1d3a05ac6c104060814318862b0d8a1424540408d8d82080c10289250c6a10142a4807b151608244b88207133210041fd86490c9a2a2453786c700620b2c04683e714e9027e1018207040a26642ad855d14f6192454440898052080c026817302e208144928635080a152403d8a8b072a1e8433b820912e2081c4cc80b303f2182c25684b714fe29ec06e86930c9204c45398a89077e0b0c1ab850c805301340598209040607e410283fb0c6a18ac2028375005224bc53c897b01ca027c30783570112182c25c84ad16222c242a480dd0d26188433b813115d612c41e482c307421432044c04d06ea027c307855d06ae03941018205005229e42de820912f602cc0fc8635080a022409885e30f9618644868303068e02d42a486770efa0f943588153160a00c43268ae0816b01341ba809f0c1e15740fc8203040a00a453c85bd01ca022409885e30f96232c4738357041225ec588871d0c82114a044c04d06ea027c3078203040a00a453c85bd0c4607e41f98089016a144437580de816b03940268375013e183c2ae8203040a00a453c85bd03f2022430c8303041225ec0de8b0902ce17b457582c3016a071c0704167840600a433b80e5009a0dd404f860f0aba081453c85bd03f202243e588cb02cd06f633b80e5009a0dd404f860f0aba080c102802914f216f40fc80890f96232c06e8167962219ec0e04153868e0c0c35340e38a22138438280e30cc218fa071c6230c6a126c2978d9a811300a4101804d0bc22c2406e867b0bbe2c341ba809f0c1e15741ab820912f6081453c892f0c460fec31a862b07e6022428884e10dd61c140fe88e704962c1421089bd0cc2030c28d8752811300a433d8203162201341ba809f0c1e15741ab820514f216f4104897b125e02cc33b807b16b212c446588c3074202241e2815302ce1b04363866b0cda2bcc58380e308a1037631a84050d1e152204fc0e5040600a4497804d040a06f404f80dd0bbe178c5868397026103961018029125e02cc10283fb0c561e7c3d08c3702620b1c58a409f840600a4102892f009a0dd405985510ab62c3458283970262071c324867b04062c444978397037a08244bd862307f618d43158405040e193c570803106a603943f18089073a232c12681c1041619dc33c8b0908422f8424d8665142a2c7422c82991892027c02941c7840608244bd820514f218d4315807100f211cc58341bd840608244bd84b9096e2c443248b0481bb01341018205005229e42de820912f60dd40fc87cb0d5218644809177239e0c0c1a380dd1622192c3248ae1160a0b2c1a986b081bb01341018205005229e42de820912f60dd405983fb0c6a18ac16780dd0d82146c25881670cd619b4583845101c62bcc4e1810780e211ca071c2030412) (q (ReplayFast.packedGroup 6 0x226e2e081ef11021f9a290c89b0a412a8e87f8854953f160c4704a9d801a1e72229c3f30c560fec1c58452953716045d74a998b0640da54ac2fd08a12a4e2fe84e095030c7419090388a031c8454086e30ba6140228cc51912b92a460e28a8995121ee239bc7370df1263e23a8b9e910b07144c787b88e8318e439088850e821b8a493c9270e152a3e39080890cae0b844324a8d846e255c4c84a89a2ce04b2543c2b30cbe0f22542c6b31501243e1bb82ec825f45ec0ed812f121d2a0e33091bc95031c843724a7f85da29ee14d89bb86de0b1a345c00d01861a2c34a86b301121c844dd4a79852208b253bc7210e1529d6331828294e711d45534a6f8b0e111a1f2c267087228f41f2413f827e08fa534c721045a07f637281fd0dc5299637286e30eda1402530c4310a91297e188889514bb0e0c13d4a5586fa0a4c13d4a51801a46a2526c8d504aa08ac5a3822894970c9411b49258e1e1c2c4928428948f197c5714a4387a6144251fc5d708e518ce57182910c651a8624b82bd0d422b224aac2b1079104f609e8954933319844cc457d8cba15f2507c757141d28ce4e686e4944f19848904a0f85de1b9a506c31d1001282e17e8ff686570f7434c8a9684b30cac12c4a0786de0bb209ec49705720a8c09e89ec839f0a3c0e749f9863a205a4fac2a1017d270e14887e11689262617e82e892ab26244aa49c188ba001400480a7015603440d380bb088605da314c62916ce0c2a4dec52f085126e63ff8a1e892b12542438312936b14d424a84288f931f24176424b8496015a4d7c583112622043f387948237069c08d49a98b4e1162342c7790d09269e1d9874c93471db42d549a181ce02924ccc97b0b3a1644325498f8de205ea4c4c3450572125c0c789ec8fcb10e43f247e184fe0dbc3f0497da1ce23624bdc45b0c6e11624bcc52512ef10dc21343fd864e0ff24bac48f064e2c024b8c31d224d12e64148847097125560048497068a0a8c15c80cf07a22f0a497c19713d9249e387892587b22a5a48cc321013d243621a8525084d0ff65a8848f084a0ff421447a78c4a18b423487a692173d4407f9044921313c426a490588f62382481c3d103e524067a880fd1f3d23fe00d88e9803a388a473c47b21e923967f280ff1e7523761c28282919b071473847bf85721efa465cf3b01fa3e22461c10101fa3d8a460cebb01fe3bca44fc0fd1f5d22767d480ff1e61221e84581011f551efe004828313da0dbc3df48538a2a1e521bdc12d02e60bb206fc0df06f520362e0847b1019213e44089ca909b20bc718483f8c0607ca418c78d0ea920be00d80191da1206e3b1871285ff0bfc0a948138fd620fa0ddc1bb074e200e1d882808ffb392400c8ef48ff7394400c8efc8f0f0d1415c84930f0d1fd62788a2e8fc70acc0e047d1a2a602ea3e5cf89003a3b1a3e4c17b0e5a211a36dc0090db6116a3d9c51d0642213a3d8c29b08ea0c8a3d6cfd30f470074771478b9df200747f5478588fe0a84191477d8b4e116a3bbc35906151dd63e7831f1fd91d9e14d89fe8ec71de4343476181ce028a3afc573225501fe33e807f03dd1d7619682408eb721cc44985468ea714a41a947458562070238fc32112311c6612e89b88e2f0bf408c47098ee223d2383c5c11762224c26a46df850a1b7a380c0e7000a1c02382c58304011c061b9823b8476015a37fc61b0c4e126a0b2c16500a51b6e00480e70db617e406446fd802e00746f146db80121b6a37dc515083d1b7e15c827e8dbb14548a38a2e8db7039c87880c90d9b0f6c0f946c38a2a1072358c513083d05968d581650ade015a354c55f0a011a9e30d86250a7d1a6e05180a70bb20e32344c28d050119ee18889a70c6214fa33cc5f513e919b629884268c97018c23283130902115a324c50b0a0918de24584648c67081410480a28c5f095c188462987560e8c50a4621898e11a230cd12909a5185e1f883ff04ae289a30ac3dd0e1912161e6831088cb1194242461184820e1c11e460f84ba08fa305c3cd0c1504c6307813114ea05c457c413182e604c2307ca9f170205bc579460d86562a3411f460b879e0902284c61b0c3a1422304c78d0e95096612c823e824b2dfc5788121140d048e0918af7023e283a091c125024626c22f1c4e90bc613b2303c47910fd17b60b18a0c8bd70f6c0fb45e985aa03e22dcc5b91cba0be474b45e38b9214222f0c523086a109a2e1c3a5015112b603084ac8b7b0f7427045b985f60bfc72a45b38b06111a2d8d13f025515fe159823c8afb12342bbc45b15f6115a2aec4350a4e109a2abc2d1058115562e485d108b1154617d8a508a8f107c03f84d68a3f16841c8884d08b5141e0308357095a2c941a945058872109a27dc583220113de29d842689b7141c312850489730bb425bc239041f0dbc10744b185da1cfc18b87790e25075e23a81d6895b0a4c0e744ab86ee1614895448588ce0c4a229c5ad005111461bb8585225d0ff6532845a87d70a34154827e8403079c26a4135840204d21f3c3cd06790f962428b6287c7017c1fe427184ee09c21e4ca47048102160098084878b196c8de43c1869e1a6a1d0c2af047903d65e080f4873b297c1204373803e0dca1cbc0ff14950e4e52e8ac8872319843d6437580ce25e21b8c06711390d5e35c918086a71ae440943498566) (ReplayFast.packedGroup 6 0x1c014836f115a10fc32b824305da210486982371a2922b6311862b0b5600a41b78207040605142858143062e114c35a807717fe060c5fc912a8ebf18c4311840104060fcc103853d0676052203bc8ad01fa01dc006875e930318c43118203040e261a456cd5500ee357c1018207081a050c0a2850b115a46a460048ad862e103406e875fa352114a281cc9705f233ea0b7cce30b06356a06ec203040a066c0ce836f0ebd01de4ce80771abe35cc07e80798406081c0a188ad028901de1fd8401061e18ac31885031abe05bc67882fd09e203741048981040a2a8431a862b0ab2314403b8079169227245c24c038ae608020b7cd5f02de0bf46b9416f87f61004187862b0c62140c0b784f11ae52bd645482ea82df080c1028aa115ea05bc0b6912e980301ac229c62308a52ffe318840104060fec1038143028a0c5c19b87030a1614ec6918d87030600841858a6483070824103805300aa090c21581828bc714bc2f14bfd8c46080c102862b0016003420885a903392fee28a851d1b6925be00a8b6a805f0c741928d4e80570824103802f005625ba5fbcbfb1b062fdc6c64bfb88f611fc6d14bf99a3e348c2c18cde9743335465a831f19710e6e104820500122e82058c20904060e6c0584bf788f211f46364bf58c46080c102862b033a066c1c485a897e714540f746098d7218225f8c6230412080c31a80c701920af424d4bef8ae60dbc01447e7a1ce43e43f384d697db15ac0b145418bf615025f5c069019d2fa611f82d3048111ae2358b3f179e127a5f3c2df01f52f967428e8908f23a0a5f1c21d0dcd2f861eb814703e12bc65f08fb515e242a25f0cbe12166161c7db4be18b0616047dd4463881e118a5edd1890171176e2ed851a97b308f419c44cd85aa09fa171c4cd05c52f5e1d8827a97ab0184148827a84bf0a2c12f822897a30e0c1414bcf89fe2e6a0ecc3c703b112161ac8484956b13c417e8ab513112a562788a94917316243bd88b897930cdc11f413d80ce04f400741258246049215bc5c90bee0c4a154c2b705512f0e5e18bc5978a160c2c29088978b424c2c3907e97873ecc7d485811f4d2b7656e8f931f1a16047c54add95ba161c2c28ffa977f28a430189e504812eee5ea84a295332a6481d8f990b0e40ca54cca990b0a16047cb4a9995323e725d8c4bf0d2627aa5d6c06f0cca09fa45cc73f11e222e25cfcb9f03991fbe15287ee900701ac401819a974f407c81284f11dc12e7e2d685cb154d025616d8095053120fe063883f01950c061c7834d06010b8e17180f697371adc2754b9787aa0b5c1884b83829e005408c46098cb618225c0c6e30e1e0eb43bb48ed886223b43284b798a161c4a588c2d116f120ee8c3883a94ff018c0074a5f8f52255c4fc4a559052211c3d2ca7f047117be0328a5e826717bc099464b80be192a09ac7a5026928460028a10948f019c588463380c218ca513c40f144d00f600a803c91870184523489d918622723c3c65d0f0d147e330851e8ebb019c3ae49a980be2952344c0610d110fae03083ea8efb01b44d4439380da1df21bac37507252dfe1b0826c96f306941ed82c092f70a84506464b8c96167c4bd4b75886a09d25b9c1c303492db62b981a48c9725ec2c9864a832b103c0ca438780ce003c31d838696c310348754acf845a2b3c114438792ba0d2c045875d079a0e1a5acc40f15050aa6154831092ab0dd4033895496a70a6c53a4b2b8dde045a3aec2b106ea1d745954b51881a1e725a6c4390cad2d1e2b386e894f71ffc18e8aaf14f608e24adc4c912b518be1a5837503f6096c3174b0f863a14543dc81ef161e2aba5a2cb630a0a10e412e85fb0cae158c2a04b3b881e2aea588c66316212b8e0308ae2966f083c4cd4b2f84ce00841154a8f96c610e45474b2d80ce0a02595c34b056207ec5204b298e420d4a4a6c40f12992c96247842887fb01a41fe4ac3958627524e3c661001a001459289c6964f10f404b46338cc618ca592ca4d04aa21ac1fd822b18b20c3a590c30715ad2c660a68148962b11e445a4b138f8618664c886191b75275687290d30836275411a4b1186ea0ac4045834b04fe0e1412d89f0935319844d4477d8cc21df21b6c26b06d92c3e8b3817302590aee28982bb09a6222c44990d30ee218644c84abd8dee10ac38a86568c330bbc1738abc8577144c30c8dba83ff157c38741fb86660aec120412783f607fc09348399f9e20e470147a18f3e1e8439d4b0d8b0211e442f48538cae0b842a441e783ce214a0ebc1d709ad2c2e32e80c28e93144c3a44a0f941e1ee2584c6b316f12c1e00680c2960b030c7914aff89de283a57dc6b30e421b8257cc4ef0d66283e88188f105d6283c39e4af786422e6a579c25d06952bc62c290ac95df20a450f47398ef61ce2568c51715a12bae08e810295cb160c2244ae18b8226ba56ac921013d03e616f80f895a717f425249258d661c844924ad1864a25f23f0c7e105011c26384873e93ab090c4ea4acf85de090c8864acd86de36ea563c377155d2b0e352868295831ffc8934abf863e449a55cc37715712af688c822a9577198462c4ab98b0a1d224bec581013e25f426b4ab7829e04aa546c7bd1052211c54649c7800a271a280c6b30a0117b608e8027029e17b255ac81302312ace0e2817a955f0c7452b4aa98b02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x357c08088a90ae6112444086c90b8102c6311862b099e16042d480b080ef34ec0c98233154e168c2b984751abe0d24635807705360b1c1b7819902da3454163836f048229640ca416d805e2e3c1508d55091a35aa03bc02f1a7608cc2b98aa708ea064c2d18d5f069210141f9816d091a01dc68a82c1063a278c1634077954e064c11985a30ae611d46af834918d612cc1fd8209040a15644c98c5700ee30f426fc83b0f6912ce0178d3b0cca103c18b8321047e35e4061825517290fee69d8cfb0a06325c00e881682db00bc6af847502d90d26017832702d9064e01786230412080c1fd862b07e60e2c01485730b5e2a9c1638475053634ec6718d7f06ee45546358371032634521a0c6b714b505b642f8d54824b006464b40e58eae2c2206ec2b315d100be0248cbc8057019c8928d3b01ba03940178049020600aa017c3890b4e00a2015c20904060dc468a80dd005e00ac5d5804907f6198c62c8401061e10141f9867b0412080c1b88339018e0a6c5c48475040e46f40b68503024905b60248cc10ebe137c25a40dd8cc6103462c82070056082421c80550022080c063829b06e2345469d8049141a2e2a015c20904060dc43318049187a00ac20683270192031c14d8c591716103406e866308ea34ec0b691bd063a08e4414882721f2440c6bc899b06de2124014416d863a198c2068c591b4e08e441391031312327a06ecd0f009232d42068209040a05b467c85590f3a315469991250642348c28b801301b905b6331840d18b212ca015c02f0f3a00aa017c40f01c900ae61e802b0412080c1b880490c62188c2a283491052211c46c88ad02da00bc68783211a6505b645686630e5e0824101837108020fcc0248341015e081445d836f05060d1414d82391a1e34cc695851d0df20ba457e8aad0f060e3c0b68844917710041f98049068222ec1768d4e91770824103851d133626145118d0f006208da456c20904060dc4331804919aa32d4456823905360a0c5668cb8915b082410183710ebd0d261a48c3c8ebf01245d0434986921ef226fc04917322fec663402b987a082410183711a7e00ac014836f0092330468d831d0ebe2882015cc3d00561d7c414402b89be0124660820904060dc468d8d3f063a10041f983390cc61e746c988ad046e211c01587bc89bf103c006841117ea137a456cb3710ad1d7e3f68c9c81cb188c10482030c6a039406444df8c4618ac20784110b5512ce3228d2e88a72dac01b4417862e27f21a4c013002e00541048205189615646484049809234ea089c50b022509de35b84e8835706ac11c41b18ffe08d20c1c47515c905be23e8ae481cb031c15c849a80ef271c62b404980ee081c10180ff028a104431182050c56039401484df130e464c02440e581ca01dc0d88207040603fc0a28533117631b40a1831702de188c1fd863507e60dbc0c1816b07160bb442390f904ee15cc2d082cb1b0612741a48bf7089109de0b5898100ed060e67280af1b26133c3118209040618d41f988a90ae62df42d2849d1b2e12cc1a48d8d17ee1dec4e988b882df01dc07f840104060fcc1038183028903963af8077036203fc104820307f61014103899d0006039422981430a16137c18b816f115a008400f825d00b608f421582770532105a20cc2f9102d105e5f882b30cc60a041b782ed1082439420c8c71082e31ea13bc4110c46080c102862b0b5e066c13b863e915b01dc07f81b10ebe26742298203040e050c07284df0c6a1044318843f115a009446a863f17461a3450348ad862e008c456416f862e00442d189c9004605ba4e4c5a3062e00444e4802102dd272620886310c6a10fc01282550c7e195432e8a06933b1d7c03b80ff08222674504800e915b27243de884711592826311862b00d606542d74a078c6a10142a449c9815a005c61e475f87f60fcc014875f133a0e2a4e3c013187926768928076930f104489648bb80ee03fc200820904060fcc103837111751d7e101807701fe1d7a4c0c02908220fec1f98a09071510665fb84189153080c3afc20500d60672229c07701fe100410183f3040e03940c1cb6f028505be45482e905da0dbc01485a102de0be46578377191905be20083fb080a0fcc685837719b902268bf80bc80ef01dc6af4079802e22a203bc07700f2003407e879d08a501e60448079192d03760f787bd0ae6211c5038028811302246b94077811201dc20986310c46080c103853d0ebe03940a4831701ba35cc23a816f0306262464b41838826188c10482030c6a211c873837109460acc46a818282df08241038db119422624420884721ca1ef420d80150856015461f40dd9abe01dc209875f040e080c31886230a7a05244c080fd08a6002418b808902de271c330845b0ae603744498771115b140c174416f80ee104c10382030c62188c29e8149130218ac04480fd062e16ac014836f05da211c873816f01b9060e3228c9117be341a06ec4d709aa144c6e784f11955022603b8413115a03f44c088ad0d6603f40448c0114b62fd2044c8ad00ee357c101820701fa050c0a2850b062e2e4c31a840501ba000c00583c50a92022420986310c6a10fc0c18d14915b114c03b841314a226042298a510406081c0a183370406081c2298a5102860c5c39086b500ee104c31886230c6a18ac52d91a90b56) (ReplayFast.packedGroup 6 0x2d2e00185f50bf2033a549c70f0e1a0f4c549410f86ee161c224887d11021bc4881817905d6043c2e0462180120014051862101552d2631c86e48a83109c2a084249673074c0df83a7030904fe09f8426966f091c45640c189820302580c3cd07ae066a552caa50d35224602e889095fb1af4208918495cf2b9c6f180131c452b9e00c80151bb11f4606987d106092b8e0e1850b029528d60348a34959b00143f8c52f0bc713b4266c4e908522edc2fa85c9052e0b32242c6bb0bc50f0603184cc835f0e8c2424105820a0e641e087f1035d2aae145820907a60f741414a618ada143a4f4c65714c2194a409c2d307fe0fc433183c88ba71c843598a850ba61b8a2b4c063096507fe2b481fe82a700640a947ed85d2204c5c140a98fda02a24ecc9d913d2266a2f4c1a5033a0e9c56f40c1818217a2246c48d07352a8656d802915d12a1e4f2814a94fb031c4cc80ce94b32ec432c4a4d80de12ca302c19d0c0a068a4edc06b13b6169418183890136068a511c06b050209fc1c1837d144529061c4834492ef149c4bb4a3980da169c5734a23854a08221efc9d90a3a21bc46b891883e70f7c0f94a2185c20d6c10448858f1a196c34e467f8cc22212097c5f1016e19fc0974a098c5a158c21384a2940f17d425049f787160f3c13f49f18c863ee24f1c247063e22b24e9c31f102d25862b082cc873b0f341ce43a9875208222fbc411081e17dc2d44943801a180c2fd81448e3b0da410446d1874a1b1e1c282088d8b1b1449e86c712c11b1636886c512850d461a8871c83eb17e40fa460587a207da0f9c60503e5074e0e9866e9393174426182cc938f007c02e8279076202922e1c3a70b8526c61d183cf041126b6035854e933b19941c989ff0b4e0e24070499989822f9a4cbc51313ed264e1fc83ed050209ec32f82c0930f019c0f481dd018a0a0c538838a8aab2ecc2988405091e122c27385550b5d1c7e38f899a930b15b425e82cc930707740a149819ea6144c7ab49738bfe14f24b5cf471e9e144c7a448c39fba190c83448bb8c8a3ada45cc37715e922b617c910c91532f840fa4895979a3f92442c59108b12116845909709e23bd227bc43909ed20ee1d281a290631dc44d7480387f20ffc18747f78bea10a23f3c8570ad707148c54115828a052c2b581148f0707740a24675831a0e5c29883130aba17d433a8bb70b1e0b323abc3370a761d5a3b9c60507be1386331865f09c11d7e1be88028eaf10a42138241047e193c8b4832b0e211b2614682a504f519ee420888b0fed19e635c865b106119d6274867909d9192e3218faa8c6f10e402b46358c863e22318c66107f918ae23d80d68c47002406542a9a2b208d2014c029055117be0148b96856f00a415b4485805212122d7c029177515f60148b748aef00a43254559805229322a7c029150d151601485ee8a3f00a4461450780522b8a281c0290aed12560148494899b00a44cc44b38052147a232c02908c9114e0148636888b00a42834405805215f2126c02904990a560148294880700a44d6440180522ce21fdc02916b90fce014889484e300a413843c9805229021cec02913e10e6e0148b00870300a41ce432780520f2201fc029007d0c4e0148402862300a41c04275805209d2166c029062508260148310816701a4059420788f619d2102c01f147103de07b82cd0999080e0ee86d7024b051408ac35d02d1041e35d918e81c7053c22940b18f7a02a6423899a80fb16040f7407788f6111203ac6bd09c9012623c8854805f11f4222402b829e21a43778114805300ac3158635020e00a2015c07d18ad00a60178209040a012401486610efa338c03a8c6b0056315c03180e3014a115c2b9801108ea0fea015c07518d60124014877d0056338a03ac029009200bc034832701621dcc1c88d5508ea15cc42f8d5e8057049410380748053012401780a918ae00ac1f98389001a04040148d5f192e15cc00c81ef0a2e1e746bc402b809200ac63580a918ae00bc101820519c6071403b8a7d040f06a464b40779ab602a403b8c5680eb00bc3dc86f100e902a669d8049005e10041048203040a081c1cd80a9080a008c00f802b07e6325c5da8503187a31ac671814f038a26c2202c209040a018405243fb910a0c8c1b78b5287e7080c102806b0a9e2fd203ac1c502ea2fbc03a408d804202321a4c581220106662c391008327161c442416d80d22d2a058c069171101f610482050ab22dea03bc45f1ac901d60e289968093064c035802f00921004104820507e634ec03b80b10672345418e816d06de2abc00880a518ae01d44c18073155501d6104820500fa01d44b9416d8c46080c102862b005225ac0cd40b19afe01dc6ad8193005e188c10482030c6a0dc463580b105360acc2508d6b08fa05b46aa81990202357c2c0885e83330824101837118d60acc6b5847d053600bc03582051152066c2b9826f177211240548c3d1102315c4c9882f0b8105b6104820306e231ac23e806b040a10a428580d71abe040429788a9033635e42b9836f117102c603b8d5b1afe064c5fe8d3b0092188c200862b07e602c41208317067a05b42d48d5f005216041b787e7144105b603581010a5e22a400784290ae6004423a88e081630824101837118d601dc6ad8d7f03262ff403586230c6a12746aa847b0162)) (q (ReplayFast.packedGroup 6 0x1b7e32f86de924b14bc4924c798c863b2a271c7210d6631e435981d109c614ec34a8a7698f3138c29d892698ef0be41744c758ba6127a427c5c1109d31ce135805295870c5c5c644dd89ba2b0a638c50b0fbd026623c809898df23441824c6d8c863f024e6c8d1139931ae109881698d31414285807c98cf14c40d94811902220924e6c9cd17193136626842695db19147d744cd8a620e5c07f84cc8287050c57681468d1b145c3464c6591121fac5c149cf85de3194517468d939e027a16bc6b300f61c840e882d70d1a27a2154c47f05420aa2546c31f151931962778a8498c724342804c5d8e42317453b4c61875e0c2c5424b8da1ca434c20e8b8d046d317e2b1865083671adc07f84cd03653136626842498bb1c3c1ec88c90671316e35d87f091f3434423c88f893d708f44f5807a947f0cdc307458d8b1a2f3a22cc459176628fa11dc23b00a9136626c86a898af14c407f84e698ab0c7c18e8f76945b28b418cc3190e15314e12187a898a30be457a49618be625820f2c1e501912d965b281a4989f2d941124c4d8a461252153c2a72039305618e8c14894b18042524c15a2b208da454c5810b0e3e820a2c8a902892916321906a900714c407f8124895f0ecc59f823282ab12bc0aa44f586ee0baa241c4831829115603685a3148a115427a8802989703fc5d54c4981fe4542092c1250295046e08d81a2898f03fc08a409385be131c049804101f5311e3bd870897a73c2476483771dc9288627684e70d6e14223f6c31d0fd923de150910e85c30b8432688f6881701a42c582cd08aa119420581010d99200e2478802939f236438d8ab68e97198c06a8a210e9526565e98a748d9b1b3407d89cf07e22652622caa70b2208ca50cd04f0ef6412216ac66f00ca036406482d51431310e18c85fe98831454473459380da164c22d4c3d987a3d9261fd09b0c863fba31ac6351f5530f63218f3a9877395c00a8de098733ebc3208faa8afb15f40f7447388e6115a2c5c5970b1515f6285857c92430c9442b89210df130de32086431fd530d661a801b002637da61ace31002e37622bec57d084530ce2e8847298630f541e683f107da0a6413d4c2f861208224e3c0e7138d1c7616c871c8b5b01a40b680b30926172c06c80cf03d616b2596c31f14a91e262898788854f40a42c0901e807f0a9c15a803f13622cb2075c20907e6019c075883e8a6f14dc3fb4c2d8a161b5a58bc697162e10a2615c47b013130a6289875a8ad70a842b58970984f0714612c5150259308e18b914a984315cc8ad4a7f803e29fa1d4c3cf0751279e20689e6983f0a4c0308992983b0ecc5e94c1b80ca033a60cceb5216a11ec8614c178ac214fa53fc40f14fd2a26163840906de15cc559480195121704439841f016e200260ac4910599065e0cb808b08ea0dbc4ec4c13923223644688c118e3619ee33d812a9577003455d4c0f8bb646aa05dc4750175303618e83211f9d1c1e00a870696d315941b945db86ce2da21dac3b50bb5302e7d580fd1ec930267b580fd1f61301e00c87b8980b145c190812c864f0a6c1934c0188be006427d4bff8b06242240dc31710352f9e157820893ef0c745f3485387a2031a3b4c8690dde2e0a126c32d0499065e33284091426065c045465190a6194239ac9f70501162e2c582cc837b1c8453b870f07b206f209dc3d70275037e39a80df0ed12ff616882d50d352fee02e8a75095a0fca5fcc33702951d063a08a6896171c8403d8657099210fa28dc5cd0a35155607f8554900704044014a098ada28223e8c0130fa12aae1478aaa840703f4101444587d611122f7c3590bdd19d607f86748797103c58541db8796076a53bc6b314ed1b2603086c88f0703f43c14acd801a18fa12fc02104bd18ce0118632862703fc189439d86b60e72532c4970849272635d8acc8f7f159c4e443eb8cbe0faa2fec6b514c9132e32f87be85ff006417f43af8e421acc37083af150903e638785fd0e19013e265804f01f12fde010819497eb40845f8c6431f892fbe82386431fa52f9e19090268bff1c4c38686a716a617fc2b182cc97c3190c7864bdf8c8639625ecc0090a9d2f363218e9e9777190c77a4bb9800a40742ac8fe2974700142ac434988be0d225d0c2d508960b025ccc5fb0bfa1a8a2f8c01d1099076e2f881da972f0c7c1908f4c9487032424c8a42972b3b8c278904485f709ac1fd409d85f6415c04e8fd49727416428a906292d725ac5c990310a2a40e25c9c5170a3a40b24c0c31f064a2602505cf79063e3d5a17dca0b05f20bec7824a0b94163b4a5c5d05d0c863f625c4c64321812e163218f228c27007477d45218a42184a5bec6452139290e24482cc944317f452145ef87460f342f78a2117b116462fa859109020b32199c02905050cb6199832d04112dee00f8b608fcf0a843f347098e12266a5bac665081e2dda5b7c6bb09d92dae3328506912f225c7e24b5d80ba039c41f402b802a00aa4edc3f70526288a16ec2dd00f5200e2d1806d148a115431c848b090213ac27686050abe175416647d3863e08da3cfc2810e9e175c3e9474781661d1c1a246cd81921b34065477f882201ac4ed800e878f3da47b184f11d7507b6005849903da0afc067412f878e04ba286c79f0a190efe401822686031e7c1df877f06012d4e30f862d0a7d) (ReplayFast.packedGroup 6 0x1e1435286d90016218682184b717111a96862905b1b422182342c7bd117a0c1423f82a1158219f44ea83170a161a9434287128f0b0c148a985c110e611fc1508785158219f435880bf1eee22be18b8ae290c31ef446c88471052144c42e857b04891a262c189048bd711fc15084dc86030c048398663081a316464b4301979a0c042e0888100aa17ac206868902de198c0308c590c861ef442388290c8a198c83390cb096e0f148664689881a01543318c59050d19fe20688ae8bd7170444087bd108e20a4838858302de198c0309041096e07bc285863120ee2ca483d44b7863e12dc6dd45e98c863aa22b4c64321790c0602a8c9d0602155e3218e4886031704440830108ca12d423385278c8a425a25ac45f09f5119e20691a888cb190c8404301a0e241d42c18b4e850f19148424245863e2afc3e98dbb13221be4122830081430c745484055944e0152036c47f0cf9018e59184a280ab01547f2806300da02842b481010c95028602a8c9c80db0224031805500da0284715801b149a0a1c2968fb081431984716801b081e19142968fbd01863efa036c0631f3d015603680550efa0e4c2d38465071227fc18180c50142067a232c22f0efa119c2d383930cc212b41c489ff163e1a2458e8699058110163be8a3901420c0a02ac40500aa192a22bcfa5091a3eb2202c0551f1101b604480551f12022403680550cc2103c7cf83c1237a3ec2036c06d00aa19841fe89f083bf0c7428a84b480db02240ef806d00aa19841e0840f237a31b20efc1df0113169c1c489ff060630744ce83dd0e9d01b6330822f0112101422b85a700da119424683890a8d11967218e991ebe006c3de831d155e2b041b790770cf2324a22bc405011201547358fa51c563cc4246801b063a2b047d64405811201540ef806d0b4e0e4c820848d091610144808b591d1638f4824882f209a10de1928ac0880b0e244ff85eb0349077e02a8f9e81130154044840501fa01b40ef44059cd63e94715848d00361ef47d6882915de2afc6f984f71f61077e2d3838913fe0c0c0d28c1d03be2672044c055011201b47cf408980aa08bc08e89011f3e1df42d385e92082077c20289ff0aae0c0a02ac063099e01542938457011205ac2078465015909d621b82748b3b218473b454794ea2654140405580aa151c33083c100c61672293c063109a02221e0c06f01ee2cb2044c0630a8e14b42ce40558a8e018c33f8e711fc212341e08fe90542329402a8b271e7501560088527015a056c21b805900aa108c12180d108ea0222652c2a1141a157479d467f8a8e018c7f0884d0cfd2c9e2468fe90ad623a623a839a8cff018c738848d1fd22b0418f859d96b23fb22a3c0631fa503de873915d0a26151a031c8e901ee018c25986610d7a2b32241d08f01864242232cba5164e040a07bc0f71939115e03186610906115c22d859d08c9120e03184910906119433f4c9d8c86422a62fc6431ec903de474806301ee19842078ca71952007464e8c2918be0c7c3b88ca499531984207852d1889329e3219046994b084417446db881e1b6c5d24ca38b8230a20a4c1c3029132863219098993f46f47964c9da37a3bea62fcc290f861f4a5bec6431d65242e32190cc91d3242c71e88e90cc2103c2968b7c9217006c07b866118be242c2968c9d21221af45668a4c993b198420786b901862b345268c978c8a423a485d0450b4229342048287121611d4355904c98bf006c2e0806f0cc2103c6148c458c8646f484c4ba18c863a4a5bed1bd1c9d26e63218f16850f1ae43308acc81ef198464883fd137203dc64883c10cc2103c62c86fd050d26e607b8c9719211f7e5d0827e8c6f10dc3168c5e81ef324433083fd01ed0bfe3218e0e81ef324407b8c35091a19842078c5916fa326c12389b917990a1e2ae82871d1629ec73242878aba123414387bd108e427482485511ecd0a1e2ae8aef1be229ec70340f7992219841fe8c9105fe3274622845d00de19842078c5916c6120407b863700220a1a31bcb63090210e4282840f0cc23164246863704d62d6441e8650850f141428587b50f722eec37690d70fbe393484b828721d93276648806f0cc218b407b843712f21234330840f18b214142b2805500b600441218c9513721ef48248b2d213d326e3228e12992f0f0421a862d091a317e62f8504992b191475147478cc2103c3a34c93a0822cb483d499585a20b041f689949923190c83a40eb81d60fcc1c28a74991f122c2ce8408991b190c755452d8f7a2cb2284c52d0a121392318c64520f10bfe330840f191e31645138c8d081e19845ac8c5902d618c464882ff078215740814c918c62103c3308b5918b20bfc53f8c9319290bfe17f8c91192b19147564c91992220a455f909099273834577c24710b22bba5cac64320b90bfe7209061172a0bfc7744c918f7a006c7234c8f8cc2103c62c8a27191e123432290c8991f103c3308c59191b191485847478e8e18fa645c06705722ba2644c01b11c1321e23e8c8585421622641c87321a1177632f82b30c2e216c438833d07da0f3414185dd04f932062898b5e90bb144c0f742ab855621723ebc25d14da10e45b18bb10ca91a8653286a10c9a1f5a450c67d1142238258bcb170d3931fe03088ae969b09745a64c7d8642205a626c2cd0862313263dc01d0f79))) (q (q (ReplayFast.packedGroup 6 0x67404d8c568a8f01ac0808c5b0bc2151c048c6b70b6223b45a684110202003c048852b0b1d151e0808c5b0c2e1044035800f0bc2178c29587d7012210c447684250b6211d4395854708220404035800f17361814012809b036a082430582af04f502461668091004920868118baf1d01206632190208f0b399472b88191bc11a7e2988bb7031a03fc5038a21094116c628788a704b608fa242c1010909163e2cd8a20892f191481244858b1e2f3a09ec52f0d7602d40de848482171ef445e409180be040430d81b70b1e1812021c40d027a125c532806705721a7c065827f0992010c0488bc08213042c48a84d3021216c233dc86f21ca459c33d477f82021dfa3a1c06714e90d4e28a831d08f2434460a886f0426212a089c3890c69028606a80a10226267452880a18142329c1a98303050a27fc14d8bbb003a0be43218e0f048e08d4410821a8143329c1a980a100aa1d0c3228643212d1d0e3bf8465193a0e241a2866313fe20f464886b50536190c84a847903be00cc7b28ca1037e21643c2874315f521765b8895b00f521663bf89ff0712198c0df88590b2a1aa242cc1dd0f061d7c0ac83f2907b01945b18b7b018a1d7c627467f8a5631322d2c1d30baa2ce216ac1dd05a915ee18e830513f2434c2b5c213046d146e14d81c318350d4e8928c9d01aa18d41a985830a36055c42e86430a1615ac2938b29213115ae2e08881048a154632190948a370d4c31a851b0c8a2b8483c451b8d6a198c0e88c9086a7015423242dd84d20b720fac4ad0d8e2fea050c0d50142044c528899c8227003433191bd00121ef43228829108e12dc62c90a28143028406ac01d177502865e68055014218d408980d508ca0c0c142866300be1ef4322881f1052211c25b8ca117761ae417c821b0c8607441219075212e2dc421582068227155c050863503ea035417c81130f7a0c148a9884705d60dbc1a98c9108f601ac4ff829b017e32241dac1c316d90d4e17c89d3081a198c622411381aa07d402a80a10c6a391417c8c070f7a274c881881f210e198c18186450d720a1484281d104360ba4390907104860c5c38781130cad07d602a8be101aa028431a87bd060a20a4423915303ea3bbc23d866300d60e244ff829b017e070c3af8b6483eb1034331806b18b2191425b8c9e81ab1e8c050863503ea146c1c489ff06060a6c06a8353174211ec2a88b950c860ed22a8c6b90f1a1e142a843b5990241a206ac38900d6104435e85a50db203541da81a28aa3196c35c878d134e27521a9d0410c86103436c83528a8f15cc470451b83ea01540508635045e198c035838913fe0c0c2a3830105a20a4c2b982c107de0f7428d8b3511c1146e206867f18b2146c136874d0d7227a4530883d0caa2ec421143538c8a419a180c06b071227fc588830283eb0154821418394763dc2050d12506020154050818303ea1544646801d0ad60d4c006879d1cbd15ae2b5800d0f3a3baa2b5c583001a144c87b8e5b0db215a64ca8e968aa307d40c18c8d0b822204006858310ba190c1228eaf0db20f1445d424588f22b920face9b030705ac0c1801d08ca07d457588c083eb11ec00e800d0b0615a48a281f50db20f143228f2c83eb00343ce8f288307060c3448c9c83071ef44238829001a002433191bd10c10286180805503ea0284122801703063a62122c5c11d3226bc74e41839d3a1f946f040a1860201540fa800d0012060c123801715de216441482450aa21f4c050842908ea2a7c84683c5212115462e08893001a411482486d920962ffc7714245802e09120c1c30100aa07d40068183003a15ec4f08b1d1c1a230428281c50ad60c74285908d025a1b648e2908f1082154258ec7e50df9278670387e5208917a628587508af717a40c1c00d0012170444082450306028428286452352384a050c7bd108e20a428580a102ae3d8c29d8663096e42420c1ce07208a060c5b14245801a1704440907302de191483b86d920f107d674d81f5004e091c42c8829001a278482183c50fa6421a0fac72f03ea007477841f58f7a2364423882920fe382c8388d592086141428581ef014215ec7b082450a76421a08ac6bd072e14c42cc84e9028a04545e383ef03e92b8e08a84e893c3382c5779082890b14bc05a848509d218b450389e0958719147b44a918f861dc425b49f1860a434c18f8c6b0fa515ae23e856a8f2b0be44fc41138856044a180d12506010d4e28989f10f290c061a9830113bb007472b49958c823a4a46ec1c50f651e163908a7713ba1c321a9cc9d060201543c2801d0036119423d85830ad2450c8a2850b1dee198c77d835306ae0d7c71184ad00c2111401488dc8f0b0c044ca8a91081a160c00b801b15862b8c3ce8e4f0f0a3852571c017003a27c426b850b0a0a378a561ce070f0a38f2548c5e9060128e601488dd041127c644987711116434c3e98211132127563c686b90cb619e428d874c933b191482549958602005c00d805520e23914705878580c219fa2f4c01d1ddd15a60b7887921a6085450f4301993a0c042b480550bd2170444088930f0a2b9423c86450c861e547588eaf0a162ca23c2c5e90b0621745be46a5862e0cbc19a87e10d0b0a34104456980aa0c043448287060a1ad435287210d0a15a43c683530e1a142c56146a58cc61ef442388290e5e) (ReplayFast.packedGroup 6 0x18461a41e19fa6005c703405180a239940f083e500a230ec04241e180a202140f08e811ce23a941cb8e8a83c31f5c028808503c2377c00e8ddc83c3005c00a8e5280a3021402881e10b1a0f946f780151d71163602883e503c201442c685991ed60c7c0c1459983c20144220835f1e8916360f080851c52004c6f841e180a20f940f080850adf381c00a8ee28ad3381c0098e3c83c301441f281e089fb385c00a8efc889f385c0098e5083c30784028844f09d30c740c1444f95ce021214fce0f0c82384a10cc2191bb600646f442198026005471241e180a20784220835f2051078602883e500a2078470a8085002a3bea0f0c321053e0784220835f1bf907860428015043207847634219810a004c220835f1c6d014604280510865085618f82150432223c3e944339e76007475d4397863a085410c888f1495014604287ad0fee0144042434d802e00746f54051869a3fbc008884d00a218d40e283770b0e0a7c3dd832108fa40421a6c01d1dfa004447f80510c6a07141bb8587053e1eec190847d213d0c4e76d86411dad0a7e0e2811586ee161c3e4409b863e2b3a042c11508822044042809b1cc9060e0118291159d045604281079d3e1904751409b820e026c0428693022a02147454115823a0c743d489f904860bbc11580050042178c2858784820f1adc31c80850d26026c2b487a913f20d341074085853e2d4404d8107022a021484f88a71ed50456083829f0d7a026c34983130ade060c29880ff072e26cc274858d0ae6166408a84fd089e0b340108433084611d4260844900ae21e412190d30fa641220c1c6bd08261ef44148f51157e060a2b7c107053e1a4c04d83250f7a15bc4238a0d13362a3414d836f000629d2189c6c1053e0c4c1bc46c181360c9408387bd108e2b0445d856e853f041c14f86c112ae11f435d84cd0a5e133c4708f6d0ae6161c44e8b6e92af1aec2668f66889f0a8453187d910f2070c869844f1891229e3da91871582229c18b81c3189122ee84f909d063e262477b48118d6e19d2360c441020e1a7c083829f01361ef445e8f671ed6321c7b64107820e0a7c360881118ce3d42408c8ed0d832044360481b9dea190477c46c181361a4c14f87bd108e20a41bc84cd0c7219a48518641213119a64e987d305de090c1158647800612da1bccf690c823d921a6c00312ad0a7e14f88bb0136021435d852f0f7a22f4824847d0542206c560429f810a026c34989c914bd021604d88bb010a170444087bd117a0d34192906d20d211f4150829e869b15bc04d429f805e0a763348682810b026c349820b063a2abc4fc87b5060a2b04177838f0dda471409389d50d821ea45068243069a0a7414f822b044e008401182851ada38447258379010a117c32349d581360c7456089a7a13a190484a49958cbe0ec245dc693013622ec48ac65f076223b68258641208d22ee4fc82ef1176000c629822a9177197c1074107881a041a453c47d13e921867ee897b202121666508fec904310348c746939042149c220852f0d2629da41ecca71cdd20865f78821179a39c2410c5270fee208404d8c671e760c745608fe89043319c04d89f11ed625ec84f48118cbe0a223fbc40d03aa149a3f8c47d0542204455f479f95863cea34ac99d1fa5167664a859c8d271aec297840d0c7e10a45db86928adf2b04824420f955e083c5064527986e149c7f341458ade0512349c6010d2a1282258c58710aa0ddc43e910311e212c230bc83d1fdd078601180508137110404d81e106bf0f941af41e1a032026c1f2844103c20d7e12a85e1156208f42ac89c904ee21ac0c68c671006143c51486930ca509de5588255047a0f5430b833d06be0acc4f441e1a24a078413b8f4518ce238a13bc5c11102078404d82771e9640f47cd818d0f3711d442a42779d0e0f947a58dff031a15743cb8475100638e40e187d083c309dc0f045bb8c72141a13bc5092042026c080806b0f72459c08e833f07ca1104206800f1bfa27dc7708023102e053c17e8ab708da25b450e90250a162fb413b41e1a0523a040f08f948137449404d40df8b76037a3a0c6b30e8112be3598a6885930b24257467f87f22ff22aac5550319193630e8a0889b317cc3fb44618b9213621d8c41108c102561d880948143082c05045dd8d662e022d8c6630f3d125e814809b0b6218d424b86b706ee161c47084750852151c27f8a0e8b63040424b84858d6e12142f185478a4619fa021c65f008506ce1bb879b10a904f65518634813704f404d85310366125a284c6bb02021fc209ec13d0136197c1448497892e3f1209ec09b027a18d48148587104104f62208101027a3f1480c90271e8a0c8440b82f91dc1026e04d86350a1214c426684270eae18e42a382b30afe216c3268b168a8f14c42148475036603fc2208bbf22a20c5c2a38aa32029151e41e885510fa440c487899c8a1311042ee85b10a12151c7378e611cfe39f473c83770b0e311a284c52f0d7614222a3c5dd0b62151c7f745b18b622f322eecbd918b6177241ec645214914264de8bb70a1116c62a3858f8c86426a2a3c5870a8e0ddc0c98baf1ecd151e5d790488a1324945038509094107861bb81928137110404d85468123040462d85e10121026e208810100d6003c4d68531099a10a45db886b0c7212845038a2303c2)) (q (ReplayFast.packedGroup 6 0x51401680430f3e44940428f6d0c6a0ddc2198051092e1464058c84311de211c87c8a6f0b0e02c439e86711ef5061e03382b112ba21c4618833c828b17840a2822f067e09dc1f281630642060c01683e50086449405d82cf15ce061c40d435f931a39220c3c32113f20bf44d390a5030e384a167c3e50642060c57386b7224a00b43d489f9151a090c1778005044e178c147854708d613fc3734277a24a149c042863504ee02b42bd8aaf06ee3fba13bc321005a010c2828b630872142c24386510e2a0b3c37b837311ae17c43dc4145864200b402185e104ee0f940f8912502c60cfc05d81451dc205d46fe4289804629e213bc0a9224a149c13b8289112e125a144c4651f9109de1448321005a178415887d706962574438833d07da0f5c4f684950eee13fc0568b490e2a193c213850b18de1bda13acf6d06ee3cc20f8c06705620d2c4ae825310e20cf430583d717aa29f20c3c77b02eb053c5154145a0461dec81440bb95a6129421440b18ef626fa054c5e1005a123c1fe8b2501522d8c31c852b0815024619e81e3034902160808485005901464268f3c805b00b402886650512041a039c77b0e3d00b6028840d00de01cc13b802d00a22dd4332848d0122104c05890232092115c84f8b9702020d7c0428b2d1c2227ec72540b184ee00b40288b750cca02440588fb11ed6409c826810106be0c742838219158102c6028866501620ec41bc40b181761dec0288b7504ee0cfc0168665016240647cf82a110ae0d1c4128475101d02c63bd805116ea27dc058877b00de19941508abf1522248441388bf11b6142c88185890dea0ba423a86cb175223fa058c05116ea02c40378665091a3e548108455068e2c6c1d884a5177a1d6481240bb84ee00b40288b750162199424680911f6640a48538f6d214204041af83250a0e113c560402d80a22dd4037840d005a01ce07f8145001d00b613b80b100a219942468091005a42848118f672092427c192852d165a02140e28377222a1f743968e4b053605d45448073017500b613b833f01620144332848d012211340c3904d1ea2406450c81c5054210dc3f38921005a11d42858409154e108c2cb8274830f0ddc0f89027030e3daa0f8c3770ef607c447b8f4483e30ddc0b5848d038a27dc38485730812122c25281f11605113681490a71eda413c1928437010a1fea13bc091089a09da231cb43234e0f5c389444d93921564048435f8042118a058ca2700a3014474d80b100a23d846338480868708ac5628727061d02c61af844d034202441f280512112382c82188210cbe147c35d8e45210e004c058834286bf0d7c028869f1ec10d7e226809106be0f940289043063a060c573888e890342043209084889b02441af805120390d0e107806b1f4d02d63de8829108e19a2054c48106850246048848d105d0246048883d016a024405484cd0b16051479c40b58122412408e80910152001400184cd0966162c7ef80b51f8611342918f868b170244653452380221ec41cd44cd812201448214091812202a44e480050006004402884cd1ffa404429181451e81148e0288ffd0966404c08e80b11f1e11362d18455089a18e42818bb30916148a266c551012302447388bcd012302442668a5b0aab1adc29344cd80a23f8a048c0a901221334453409181220a84054801114190246054859d0122133662f8145800a000c29884cd176e19b40c68639091615542d181450b151676453809181222062291c6050bb216bc166852309cd024605480911021113622a85a30bc60744275852b089a1efc21240918022047400189570122296a054c0a90b3a3f4a05ac2a1106e3e1c2d180b51fba1dec49086950a161adc276483796ea3f7419287e7158211d45b181e08b3b329c054c0a9105e068445d8fe90b3a20dc7f740b186ee02c241bc4cf1f8a0a840ca810101fe23947c48837158d22ee054882f034222ec0ca80ff020242848118ef71f5a3d9c00e8ac691831dc417648bb905e167445d80ff020202a40d084cf133a26cc150883712f6230445c8f30906f1f2c41b843293673e5444b88b91dc1267607f90291eda3bf4150801d141916762ce8665051123fe1448fae815320bc05488ff1fa52626530865291ff296c35b899c9177065441740a9815220bc0ca80ff14b61adc3cf40a9815239c45e680a9905e068445d88ff1fd206540808f8906ee02a45ba8fec81533b443bd80a90e3e19246fb48b985f222e247fc82f032a040447f895794b60e041cd86b7053611d41918aec91ff296c32286b70f1522ee45d8fee8f631ec41c048bb9dfa007417c8c7d16ea429a453c0511099223e841897b203921367b08c67050d20be0288fe31023014423244c3814e028c261830c8fef391400d8fe28f93190481047ad9dee005470847859c96006477b46139c9e006477d45099dc2006471b40518342014227ec6131fd900b6703802d0ad2406427e829b05424124030829115d113f65ed8856810b01844e1405180a214bc28280510d7614bc04284fd0ade14243c284b108ea26f23c2cdf3002a3b1a360cdfd002a3b82056c6fd01591a4e1a68fee872f27747384051872e0f9420680850022014407f800f00c22b9a2cccdfd002638da1cbc599072d17c641785f11c451666028858d8a6214121cbc40d010a004402880ff001e) (q (ReplayFast.packedGroup 6 0x11e41618e710b3a3fbc352863502de160c0e086688d4b0c0c4ff82d10d72198c73886a506020b042b983dd066a2de48a146a5853628fc43582af1bee082426f89db1c6116767f285810c56298c0e0c50b10f2434c0e08fc50fb2308c89341c18382167414d81c314490b0e7f1847900ce1d147e282c30d4a18d42c18ae50cd221e443e850b22061c041b78a7505361372380c7bb18460bb2352c663071227fc0ee81bf0ebe15cc1f984b1a2860cbc61642c39fc611e47f785812286142c1618635153e12c4008863d02c10b0e7f18fef0b02450c28582c30be22382161c7451f8a019c0ee86d70d4a0b0c29346a58ebe1a922eec5eb06090b0e31c8a77037a1c843b9819d05861772373c01311c11a7e34f808a8d87137c71846b182b614a43c1469f8cca103c2cbc0c30a4d0f7e332806f07da0fe41608a70876b37ec73f8e35076a3f42026c75b009a1dc436982ea876b0a8426f408b8116165c1ef869f1fda3f8c23c83b48d3f401c7fd83210a3a11e445589c513b221b4437836f10f6440c46b82e90df21b2c3bc90050d6a21241de43b590be1ecc4ec817306de18d4035885f076a1eca1efc3df0a2a1a7c1908fef12fa3f8a1efd009200e3fec23c83de8d3f405c5868ffe8b2f022c08e806f0cca165c02a80890d3e14543ad87651fda3f147c48c05032e233234fc665023a401c7e58f8d032e39d423f88dc8b2f1994037808b1fca162c7f68fef0a57246407b88d8811714ac3318fe50b163fb42cb8fe308f222d47c4806b071227fc14d8a311f8a022c738899716be23e42b980110ef228dc1de4597832a00442cb806d1ce1165e02a8a471f89163623c8a9e880b01b433e84791ce5022620280888a573f942c58fed1e763fbc04c8fe307823f142958ab91f1114ae7f68fe501323f8c332806f082603dc46c852b062e165c738847f0f9a16322cbc5c50922165a346c58506ee1d22345c5f30b52189429e467588f223aa1e0c665078119b6768867b0df6434423a83931fc519a623c8750880f101c63046518a3a01ca324c3771565071e55f81c709c1182e79d8fd31fde0f7c7f645a5802243ac61a44eb8822169427540bf96e602fa2f4c5330dad178e23c8f3b1fa614543e2871902123b422f0c8af02f516be18f852a8b3b142c5fc858a8b2f077448986d68b1b162c40a8fec8b173f942898fec8af7160c62045478a662dba29dc6bb11c2093c33e44df8026137a29bd10309e914d638a8b4889670ddc25945318e521942297c3770b0a44d2295c513013d146618e86c30a2a19ea27fcaff13bd13de3908a9289c311fc64244cd88fe1ac2259c58522b5129641884f489430c843464471912611c2243c1bf03ba14dc243405183e2014400b82ff0c86226c2c0909a85ff198c3e08526812301940df809080a3110402882fe830b0df40c2819c892f08544f84483805a103424144878b52173c0cd4485805a3272235c7d1076a238222ac1dd14f9113e1be827a8687035c1a1904281af0f9406b444d8b02413a06bc343081611342828b630a1611d47e980a101ae413a226c02d1715102e1a187d720310d0e1f2821980a208647f1424b881a0d0a10cc05108c9081655f9195005d01461f280510432102c22682050be2113c235850516c6142c29d847501ae3bf43ca8f6c840b1034102801f00be27bc4bc850508722d8c29a824b0e0203c4250868b0a4d113e0168fe51de6141417c801d0a7627e47b1444d80a2102c22685f1089e1154235cc691fdd11562f8844f0a0a2d8c285847501ae27c4853444f8be200b47f289f12121113610c802d00a2102c20689ef00be113422786431fde3fb479d858115a2145c26b8fe91126197c548444f8c863f92226c02d00a2422c2828b630a1611d406b909a886f0be44c844278f7a20a442384b680a3102c1f280a1045e00b420680510cc614143e091bd0a163fac3ba8ed088470fcc3a1421984320f9431a440b8fae0f945fa42cf8a0a183c3818b4c84330864167904286870fa454742cf86860b3c10c840b081a1e74844842309ee3d82211c31d0845102e10c82cf0686421c205831f01424224211c6490955102e1f28fe2868708643eb901c859f0864016907e84ef0824157833084eb01742e585cf134108663f283e503e300b40dccc9d1fc906863b88b12831b44d477041758bd212c205dca8114163d22028d01f01423f92016c0510a6200b459280510cea15740c6863901760684028802d130e200a0b1c0670f061b5c1ae8c31067502ee2c68051805a01442978427054627244de86bb224a249c05d81630c9e0d0a0b1c02d00a214bc1519125124902ee01680510a5e109c4da89bd0d760a8c8928927130a103431f8c5b0012149c35d872309fe13942e686e706162ed41f683a309c209ec38982b1067102c600c8ee2815306a401540858372068a028c051209a00b404281f1067e01440219019224a02ec1f285e102c644947a8802d00860c947718e07143205d2042cbef00a30144054808501623daa0a2c02100ce0a440738aa4816300b403383e50162083c31c83e5063a1ea418289f904864714177822b000a38542f1850b156e3bea058c31d03060862054c051005a02140f89026810b2164028c14500a202a40168043224a0de40428f611eda09d479880b11b7501460a2802d00a207c47a240518152) (ReplayFast.packedGroup 6 0x18d43a281d301220aac0c2837b07ce3baa155c9550c76058400882ab1dfd0dee0c2868d1709061678a8b151e5d03ee0c280fb0b89070675c8b0d1dcd03ee1c3875d0cca03ea0c2c3210309024604881c10402101c0e58c908557163464841c1840200744ae83170c861144835409186f611040c28387012203ee1a5806705620dd431782ab04ba07044d48b4b01f616a2048c37b088202421bdc201064206142e286450c860dec85f45c58642024615883750121061603382b106ea17140ee86ff018e130424d861d0bea17ec0c280e7040516c60a7899e8b47190c792459f81460eb434d459d8a2612aa2bec0e7003e05922a3c64308a3205c17c8f2487cf0264773412581ce007c0294091855609044388a6d024a166c1f386ff09460242092c06503ba04942a3857c880f190c3258ef5208e149c17c840709de11422c9c2f909e9072e42c86431f56426c3468ca682db147455e81ca8127262432a406980d2124c15e809302d911ce2c98472887709745b8843b13d503ee31386ff01f6032a2cdc7f91835024e0658093047915f60d283f503391246034861f092227422a3c68b0b52187410141258c36189429e81248a4b2b5411c42018cee0802210c4210ca9140e1b7887689f303fc2a342ff8f821a52100c1d305fe0802273c2fd0ed1138627887168403022c100802d1fc113663b59134898f00b40e9448f856226a450886c903c621c410442019fa6074c24783430402131c7f784d91fca3b447388a9506ee3f147f582a1222a0c7c5c38fec89b3074c3eb848e898f074c196848f9fa63f947f78201015a3b441dac3770b0a17043de87b91126211c37883b513bd08061008f8889170ddc4ae831705da1dc44d78fe287bf19942478a3509b22e7a1dac179022213d2100cfd30402074c19683430fae19941da86370aed0ed62f88fc51ce23f9c5608641063e3fac1258fec865b25d41a14201815a08040e981f1052f2aa47f742578696095c13b4201815a074c7f18fd30cca08042bb862d0a4e10d42984201852e25d4012832b065a080473a8fcb12f63cfa196cdf51bbe25ec6f64201852e25d4012832b07be05ac196847509160ed426384e109ce13e42b98b87112a080227cc06b04662b7c30244e7919625ec7e2432d954e10242b9859f0af90cae07e8194852f199403589550702140c314829b08ea139c03586650a060e0419582a512aa15dc4ed86250c9a0a5c24f86e9065a1afc0e8432d865a149438844e79ce21b0c6fb44e19ca639b4730814f063a2ad45c38e7a898f131c7e78e7d10c23d0a263c4c709c212846068ac11d9d13862968f36898f394c2508e60894717d42d4418580d606140d244058536089623a84de83d3173c2d441d381163f820c5d0ff0091023e0c5806b011e07741b8822500820d2a045c08b1fd1065e08584e0827b07a41c540eb8a3a2462045c04d0822133c0458011032e1dfc7e98f89027a3f8c23c81d3001203fc47285f1015a03ac73888dd0b6103ae25680e701d60fbc5ae87a705360ac411d8fc508560c7447e41d3809a074c0454197811601347e98fef032e3f8c23c81d302023b44087863483a7004420889ab0be1065e7e98fef099e19940cb810111ca1f2c1bb86511fda1aec566419780220652045c04d011610447e9813d1fc611e40cb86ab0b61065e26788e5114104f63bf8f890cc6104426785a1149a015420480ff11ca3f1423a8a831fda065c46e8e708117022c23c8fef027a0134080808b03a611e429d43478b7a0a0a0e9c08b08f201347f7860b03a603fc2aa834683a7074c7e94225856229f411e41d388f23fb443f8f89044a0132047c1dd082219bc50983710982023c24d859b03a508960ee84110cde03fc33e88e10a1615cc0e9822509ce0e9c2ea84f9098d093e1278b5e868f11e42208405049f093c470408b9fc601345ba859d1fc60134209806f0cca0d1c7e98fef1fda3f9c7c48e710ef60ddc3de847f117a23cc04543478202168c1a38bb3094617ec510459d8b3a3f8c7e9866500ce109c7f6459d9fc60c847e2433185360cc2031c23308122ecc031433190d619940378331079208f22c5cb8d1082222c4e782e886f70ac41c3862f03820ebc5a585c90b510a36146827e864319944aa404d9fd201347e9407f80de144c332807e809b01340068fe506f63fbc331859d1fc611e42c585150ea23e2433683210b631e747f6458b88f23f9400688cb0ea246f42c5459d86f63fbc7f3864116763faa1bdc37b1fc914ae28a852a86f73f9c1bd8fe308f22c342c0809911963fb43208377048a3fac43e8af910c50dee7f3866506f6232c28a8ed10c8205d47f58b071fd90dee00685850c820ddc7f5874901863fb213bc86b04ed0b0e2d886b50779077e1d98b0882eb0c84609416f88f205d2045c73b0cce1a02026c08b02de04740ef8fe51ce2145423f841f10e61f0c4b88fc5009a3f8c5af85e301590136738847f0a2a107c437910322ce450c2b9841300de19942048bb3094617ec3018601009a3fbc35c80890e263e2418b837a809b103c2b9847f0b0a3e2406181a51fd60dbc02641df82de022c7f2851505863f8c23c8b0d0ea23fbc7c4866313fe1d7414d81df1f890b0e28a80670cca1d6c3ae87c30ee23f1418e87a48383019c158862f06fa2f5c0d1416f81161a7c7f28f3b1fc6))))) (q (q (q (ReplayFast.packedGroup 6 0x3b541da89ad0c6904ee1008ffd1cf237e409d8e3281831bc488180c081bb0acc2bf885b01ba0e74141411b8ae6046a00dc01b1921042e22e8a7309bd006e00d8ba10216006c0168b948217076c08583430036410c0f08aa88217076c0fd805b00360784246838107360a6c23a810b20923e7c3de8323117a3d442c48757209907ee02d801b1c0e0e6c23a83810536137c71e41db803604c4522401b80362f32060d0d706ee16144eb85e105d9006e00d8219026207c406081fb002e076c5549083135a0a1e42d8635062e0ddc52b41fb80a2382a060c01b03e2086409880c1002e163c54d8464827f145c48c40c19c16385c2c086fd1135006e0168131091a016c00d908d005a016c0fd90930cca01bc1cd832708ea170432288bf0b12120a02dc02d059e141412e860f08722d1409f813900b6195453f82e2803704c400d848d2142384400b838107360a6c23a84df1c96042c22b83b51ded006e00d80c10c8618a4143810b1dea1bf41da864a850f1bf43328dd91c4600941da82f9032a38ac14380fd094238a2143c02d081a37647278757121a030c7148e4d09b613c42f640c1873611d41c080c1054a0a6c3498e5102163ecc1918f6d0aba09dc22982930b862852085c381054a0abc1cd8665091a276c2bb8209086a193412d8a5880370e6c23a83810536199400d84df1c2e0a1c0858588850f103470a80c3193504ee1c08405073504c609890410262198c17f4131827604c45ec816e827704c409d8fe0817f1ed48c38baf08fa15cc05f413b9ce200b4331813b03e20864056816f135a18d47f187c1112a1c1209dc2010112323c2468381032a3e3c4f282af054a148c7a087570c1a144410484ad0276009212cc2011db104c6023813082770e0415282af00de0e6c331897704b21644104845906fe1d3a098cc910cc61f040288286822b13c438340fb822a329c07d4115808244940208131020203ec31a811506ee257418b82ed108e31ec5dd413186ea2bcc07d855100d204c423c80410822169429d4131862203ea08ac58f01f70dd40454069948e01a2047c02d192101a60478069194d023e7e9806980d21104020808f020218d407f806705620dd407d802d048229b4308831707da0f341eb877704f6284c1b884750982025424d85f502620be40d98547002e37aa047c0410822058400882b106ea03ec0348441048229b418b808f0c6a151c1bb82ed022a211c0e190f90f36284a07dc041005a0dd40e9409195fa022a034c2e1012201a4232409185c23f8c034c13b00d1023e2088067001e0ac4438895d005a023c07d809085c30b84188c32108c90b862638040857b080480540e981d21a6a042c5950622021212bc2011fb50106523804083f7007400b8de6831f19144854187913e3da20c2c4790f5d013617c882b18ed011e59d8526808301040f88375008232740264041808e257418b8975008218d40c38ca712ea06120c3cfe31fa63fbc4d7837711810106023897506860ac4438834b0d4201040b780ad030e07ec2c782572086411c1a48e3d1352082416f86c9031e0dc212bc0ad0d4205bc4ba82b100121194317837d1352095c77a83491c45061e02380410d4203f41a582e112aa18e4158887112ba061c19e859b13e626a41c181e3092a15040db864f033e172459f86e10a4d0aae0f0889a83cf286482641dba1120144827416f84023fa2023c32106ea011c820904903ce1d140b74047864230fc02380af99223f82023c3750082022c0ed804706ea1542023c375011602bc1178b0d05560124023887d05e214da155c63501fa317a0edc37508ca022a023c3770b0a0264024887d0de2440c478817b05da1cfc1e181db008e0ca212bc2f9003a0ac413d828512ba0d2c18b824318ee442410d423d81fa18d20c8c01d18a104ee15e8ac90166124c32e8beb0322286c09d406980d22532026c04d1fe5079e8278f51161a410a0b7d04f209a0264821409182de077404841c18dfe128a052c5cb014905be120861107ae02460328c1b018e266411e404186ea010404881c102de42320e0c201090a329c15883810c6a06160c280511de106161588241062e0e0463b8771135e1192048c04100ce29ac048818505620e041a1862f135200920c2c2b110e209040c380fb867a0e0c247409180820ac41c0837504ae02440b7818520be03ec801418584022e54028835482df18d40b7837520920ac41c0837501f6122c809416f85620e04100846500a2329a07dc2b107020144232409180ce0df4243404186ea074c07d8321008218d484689b907ce2e52020c185070e004407d832106ea01040488f031d823b340f38f0e81230dd404882ab03a5024682a8f5920b6079c7d14079917218d2020c0fb030a0e1c008832106ea074c03382b1012218d4228875d03f618e441f895d0696010418b80791dca0704776407982de2f4c6f2807905d905be203816f0956145475f44518b3a101c22881c08b3b2bc47838f0917a62e7475e4451880e1a347618b0d1e25101e76281e71e29061607d832106ea074c3a28635030a42345ca83e71e023c7478586071e350f9e4ae831705f20ba43218847215e431c85d837ba1f201220c2c0fb12aa18ec0b0801112ba0c5c1ba86350e8a074c0c2904905563c0c795859d1e510aae4ae83170831061607d83750642) (ReplayFast.packedGroup 6 0x1402191c0c10f710c8643284c5154d0c460358a5c838f422484181c7210d0bfe2088b7685eb3d947b08f6d1be2004c71442f1a14a190484d42eb80d600a40fd42e7863a445a171c06b051e0df44c941e987c206940cd879303d10b8618e84b8859f019c1f981fa81eb019c06780c7098203d20fdc28303f609fa15dc713034a1c945e542b38c823922158c66f1ec10abe821848d20910aae14a8228854b1b4421142979ed60f047b042059d3241c483a907b20ee390c22f8204850f0c7c15d8513034213bc46d8a3284eb23ec845425da0f2096e320907480770c7401d425780521a8a127ca6f0f3213d2120c28b04c20efa01fc03f04fd08c60338a6a8077295428a803a84370dbc14d8bd4843328f414882610a890436150810c840f00a432f806b15420a0c0fdc28b07060822009c013069102161fb808483ef00b41ef41f18c5a14c20f0c0fd09d5037e1ca80de837b1acc0de418f831e3fb20edc5511fd10146105805083af110420541cb803e09d207dc0fb003501a6034801a81af110406b40418082006a0d6c0610fbd00e601c8e7082e3144c5488470807305c401c8fe482ab19843e0403980723f840b7865f0a4e1f040aa848d1fc505562468343015a0a5a0a4c80b1126242208ac85108c5044e100900e807305c47f2803900363f1201cc52702e2044c08a80391fa611ec0a491451fd905262c1863513fe0a6c0198fec8073022c0b885270226045401c878d11ce142c53b41159fa604547f6808b0cbe11ec2208789063e45148ae84b900d62b7208ac08b0d66197c061872100163fbc23d862b0b02142c224870f21f2034a089c1131fa63f8c1e088588227045404540d3862e12e205cc37d183d00ee873915d03ae107a01cc5730b06044c33c40378a160c5c00081ad0f6a461c0698037082a00ec01c8231029a052405c4037862e004c00081ad01a6137c3e8823103862c6401b407788f6081c5af85c111c2177c2a688810aea055403b4171805a05c47f041958cc628e20b8c55502d3022c32f9148822b149c1e58fe280b71c8429340478c86191479040258bf207da00dc0251fa60094738816902e2006c012808b008e016c08a4169808e006c012808b02d2216c4d6805b062e18d43fb8fef08f606ca0b8c01b004a05a40454047803600940458afd004a3f9400d8025008e3f8c045817108f6160c8a28fed01161f8c2bd8f3a82e3280431a4115803600943de85c1108e220408a8e352002067c80641158036009404589ad10b618d418b890e81130bf408a402581aa2f34044801b004a05c40ca419f88f61eba0cac6432102081c293842b0d6e2f740d341718112199432286430762425a044cca70112006c0128465193a149c23d868904ba238431a87bd0afe15cc2c088bd02e2163a044c08902d301bc2a740898882006c0448195193a05a429340898882009400d81950aa23274293843b0395009637e8ca7179a149c012801b0112067c35b8101034f11ec127419f8a4e022435b8a5b08c9065602384648113327400d8527004a022423d87bd11c222f42b985810b1e27fc15981718d6a198c4ff83890eaa0a6c3b18550811300944d6801b004a149c044846502d301ac20786650186199442c85510b1e144c295847f102a0cc462f40898d6a0224232413b8a16460a044c661159a022209ac47b11d504c614d819e804b009465341238cba18fa03cc65d0761013674e8c291d49009637e804d17be0094143804d18f200941bb87bd108e0bb418b804d04820a6c03c40bd88f6215203cc01b0f7a211c27a82f505e20c148a985c1117e190c78f847f0d061a1c05e87810269013603c80248057161c89a4025804a0d3401285a3004a3a9c012801b060a454c3de8847103e0be401586350c86205c175831704820a6c861847b114a2412015c2f9102e0bac18b836f047e285412182850435009637e802517be00940158643224a3aaa015c4cf05f20094331801b08261ee400088170c8a440c40e831705d60134120836f050a0abc0158281234e303c00591bd2352150c73381890245009600d80250a9e216c005806f062e1ef431a884710661064098912523523c62098c84710661a248d48f10804b00948928c9c804b006c012863502760dbc3de8847103e1704439866302d21a240158f0f0c8a133409883371e2500ae0268c77050a0c5c1408009005505a609d836f0f7a211c40f85c110e6198c0378a150c8a30a4142804d02620cdc59d8f2c82771ef442385c110e60bac176910505f20c5c098c663005600348de91a91e4e1334796402b8482050c2ed81690c3a159454340258036009431a8689008e3d843dc91670a2a2fcc613806d02e20b9c70c802b1e1d043623f84de804b009425687bd108e0bb418b8241047e2fa4157825b0411009626781030c6a006c3de8689108e0bac17c8025032a3bc202dc0610a9d006e00d8fe1003600b402d8fd902623f7c0868fd70b020d0c155410d8036016c246825680b7006c02d80610a9e05ba02dc10d00b60d0a086cc35027607c455481310036080461a813b03e2076c73f8e351dbe37ec06987bd060a211c367810c833f15cc00087d5060a454c06984df0172110c0e18083034e067a086c1f10afe216c4d68243062e18d401b82e9021a1c120edcaa9202504ee61a801b026204ec24681f12002)) (q (ReplayFast.packedGroup 6 0x422c3fe8e4900021adc20887bd108e20a412e909508f219f4470850b0ae6139427684ef000a221c0a98a8d05de42643a082fe84bb000432f83e92132096e3238618807f00fc00c845f0b82213c440819f0f5e11d412d80190f6a1bb48468e9d00ce322c15c8285140a0e7a12dc18708be00642e08881088e15cc0cf884f04b63a84033825d1f5a06648508663084e0c9a12ec0010d6e104408081e117563d9c21d8e10807f061c0008e4708221adc01f918f1c9611e42e0867d11c22204285857309da00140808a8d1c56393c3ce83c4807f000472386b708220044573825f00c6463c725847904ba38ac597808d04ce0bbc42e8613063e21fc1748e51108200fc86991271c350976008841100d604040074187830e411c058897f09f638f41a485c1109e3e7c827888120920e240cf83451d15081e32f88c9040e0b8c1754187a08e02c44bf884f030e001c82282632091061e71e825d01621704440897f088e213c3d7819f00020a7c12d8b351f46019c0cc8087030e41ba14fc8a91d22419413ac8c902910976058897f109e412412e8007208a098e0ea800084bb02c42e08881033e000412d8e911192081a12dc9950001081e645828f040d090626c85b28293019c0a4418782460d5401f4149807e048e14588130451042e12f8063007f019c331803f051e0a9201fc03f0459018e13188c68003000440d404984be00845d68a1515b226c4116400180921994283804900c61234332822f00020ff41f28123050a0d7c84e8e131d460a8408587c68003018c1f2804915ce05241af88ed0c820bf427881531c1e3eac1b8800106563d92091cbad142a0f3c16082d3077d018e12e8049081e19940a4806311da0f0409191bd2145048e0a4806306be23b40c380490292018c476803b07820e74120812306420de407e90a3213a09d42ee8ea2824701241ce84cf0cca01bc207822f0f0e048c17186bf05d6099439386530cae1704356842b10e6294c2394063829213c41af88ed05fa054c61c814909e20d7c47682fd02a601241e08b9100321994120806f04b60c8432083792132302c13a8c0300c509d620786650c7e2eac0ee846f0ebe15c416782650ca5096e2078665099e01bc11780d70f0e048c17186bf05d6099439386530cae1ab42158473104611d4347850b08361c44069d15d01a5061e85284b31f5d0386332806f07120e4c2d389ff08b2018c15a80e08293052413a80490cca0bfc8258e4d0032199403784272145052613a80490cca0bfc47682b30c82426406fc82d165901d633282ff00de1af42d08afd07222ecc22c8c330e9601d206bc06f0efa0e4c2d3838913fe1a6416140498902035c06f804900c20a44011904b03060c74847850705122b2c51e863b061e090c1d683a301562f5422e829b001e08d441490f90b66061a06bc04901be0524011822f11da09d4278864104b618cc1448acb01ae426c187829f152a0e8c60f837118162d820a4c0df0092008c117864111da09d4319850705122b2c5c8909b0c760c3c54a83a3183e302c0b040df81be1202000c2fd0001037e02480df05e223b41af827520f2103406b839d060a434c3dc9103212e052425a8663237a30e4851806b096d0bc61ce835f04ea1704440909708be12d41a4819f109e30e41788ea31482427206fc0490c821ff482382fd0b822bd44e988171126233c1dc909904ea211418b834d09a613545ff82f10a16037c8b487150da90f0e573834307290dee2b48019068638fa024c04909010dc617e87ec820f0064722404991da00b4117810706e20dec31982891596147c51e830f04860e8c60f8bd5086a0a6c11a818310520c7487c8f811efe3cd40248f7286f70dc408388ed005a08bc320863305122b2c28f8a3d061e090c1d18bd5183e0a6c21a8183046a0c744148f7d1ede3dec1bd8f3286e3041c0168371073a0d7c1e19079212e117c57e884f21390f0e84b845f18720664178402b86ee00aa1b8c10711da104417e86410ffa274c1b8879d21310dc657a8c3906ee426a083c10711da08bc0c1831d06f20a24565843505c60c3a083c02d020e41e4016825b020f23b41e1839d00d60404208835f0f6a21ec0078021053e10ec1bc8371020e067c84b437180d604040ee8371212e428c22f8427109e197c84e443b80d60c745578a0d0b620dbc14d81c304f60a3c5b243c391da0bf43bf84cf07860bc43208d631ace27e44e9881700ee3d9484c83170bd23a7a21cd04903163e7a21ac41101fe2312211c05d0ec1046e08d90988833117c83a4415a33a382a155c0230555102e573907f1f52422c723909308be0662203c265044d0526573848110360d7c178829f0b020524203406d958200dc03644078692425a202c05d01ce0afc06381e30d350f9e2788c650fe90f7e0f081dd08c22b8a1e2ce510092392a1e1c6410ff90ed632986570d5a10fa074c05d00460a540748208816302c471e439d9c9a006477c43959c860064777438784ce21740464109863a145408441758a2e05d208dc3c52129000657a836f000a000c00087eb029213c408d4381a37a41ea1b8c6bb0a662b8a1aac28515b50d362c08908866f426c554908086633a9c5548e9a865314041108b0a83ff1acc3de884715ea0bb417781fe864f0bfc57e909e837b14cc35b81bd09d907fe18b8a8503fe) (q (ReplayFast.packedGroup 6 0x41c380e8820f01f410387fb049e3b1a03dc00115ce01ec1a4807d1df903360178eef00021adc208805f005e463c711845f019a2cbc1c382ef01d33bdc77d89cb063e212c43e40cd80021adc208918f15ce01ee22f884f1ded017e771802f80f6017c821831f0306017c0178343005a01ec20a8001081a46a482180e9019a39142ae831f20fe422484184b315823e9c74d806b0406077428585250536201c22a8c1b062a1082074c02f00be00b403d8343000210348d49043019a41fc844908302ea0bd2066c07b00be00bc1a184152086197c05a407b80be00bc016840d0002119c84386b307d2033400184e318c6088411182d700f609ec2f784f6819b00bc02f800101d2119c843802f00be103400083e909c612bc066821d159e0c747b040e9a086017e017834300be041c074410d8a3e0a2431985bb011a0fc4390810d02762f52083ca3d04860a241778123002a041a091c28905de18cc27481231c2e37c43cb84a51be5048e0168e0c81d300bc20980010786017c07487bd108e20a440588db110210348d4802d02a60014091833711362f0c2bc8581087639447b68d7d0f5e138c23a90a7084a10a418f8dbb13a61f4c21882d50a1608e437c82f305ee092419883bb05421432091c02f00be03a40a98005000210341a191a9005a104c1e187bd108e202c46d88811c8e422c849840b08be1ebc21d844708ea048c214831f1b76142c39b4153800210341a191a908260f0c52f8a8d02460bd4271889b0b02429a091c02d2122138c7b140e9805e104c1e18343000210348d4802d1bb2383c70683491c2d017e017802d0686000402f86330a3e381c2b78a3d048616ec148808d10161ef44fe88f510520c5c11a829b17aa0c441b784f7209e41245e188772099017e017840d082600041bd91a9005a38f482290470692413a017c02f0046017c07482910246026c843412380be410a074c00101d20e1c02f84150d6600bc046872102760fc40118123095e04345ea413b87aa1852091c00100460334121808d0e421acc3c784170e19043635981af09ed03a628f802e80bf00bc319805e819b2174114408d8046232414a82ab045a0984617405f805e03a402f82910a3e28f4121808d1d3241dc7048a1f002a1ffa02fc0e900be00bc00085bb05122b2c28f8a3d06120fcc5ea80cd035e13dc1488023013641ea074c05f005e008c00082910b76147c51e809b048603a40468183062e048c08680150f5a385409d82a882470a440468c3b021b28f4121828905de041e57a821b036103a60178001147a0a2418480230522141c31d851f159601841f98bd5019a151410483d102c2033c37f838d0c4103361f98bd50522008c1f882df112203a452481b70302033202fc05f2081033623484bb0199017e0178291011a00bc0008a3d04860a24184851f15960a4413082091c0e00540d8805f05360c4202fc439209d00fe02f80e709320792017c03f20e200fc1ca8123021a0004083807d1c8641cc017802100c60e1c0a48204805f000403e907720ea10643318e091016300405a88811f4a41ec1c0802f13fe0c0c390885d16aa3a6413283f2824704340838afd082200fc3ce8663072a41ec1028067084d043601f9040820f00fc82083951c8641f483a8107069241ca083c03f1c8610641ca800108221adc8c79077020e00841c38a5f040a312c7af410780021adc1ca8e09101606644408fa5005e111c080843b1d3215cc0f08f5e80fb1ad48c7800b000e232409181cf032900fe03e803f020e054c0bc90831c8a041c0d08e0b030e043474d41878002198c0338427210e1e740038274821700840854179807e4224083807d02a6420c2e088db02f241fc0c385af210d061e01f807d1c8a41fc2598fa7020e00040a99083060a1c842f58e9b03fe00fc083807d02a600040d08e0b030e0014194843b0c5a18740f88f6109360b520c3ca5f056105e6083908903421ed440287bd108e39140c38fa703520ddc0bc8aaf1b7615cc7b084f9210d06860008021011a099c546885d210d061e080806b00021adc08390892106170446d8e0b08763d840de9087038e0c7c213877b13a63a6c37a82ef07be14d20a9c65f00021ef4414884704b6421c1f4800b02a505c6183840680fb410c01fc03f030e08bc03e81710342083c84a84790b1a19d43e288e11f56426c7b28c0b0ae609761c481bf0601083e2e0888118020d2422f884f1f5a42840cf844700d6198c1c48ea10ae6083c0df8f668343068472541ff8c76001c5aa88c9059d06862c68e2b08f20c1433a84dd0ece39420b8c00100222b9c3c2808d04ce217430985130342320a03ec0010cbe01f43fe87bd1052211c12e825b001642640a9c4b9062e18f4003800b0cbe1c844648b550e1a2aac550407d8cbe0004117815300fa30041a485c10f7a22044148847033e096c0b88007040e23247d981491cd505c61f486d9214d01f632f807d001605c42138e4e82e301f4003800b0cbe133c0008721119207fc5aa836f066501f600083e9231e393c35a851300fa39420a9c65f00020044573801904be018c0a9800b0c7a098c309828702e20c240ca8e5084c700040088ae700c6097c32f8b2f011a1c841848aab005208244d2870c83f30a3c0fc4153802200041f4918f0c261ad428981a108e21fea01fc187007e) (ReplayFast.packedGroup 6 0x7c050805b01ce43c406381e3067202942ff812f83c22a5c1f5820880b7028408a841100ba003431e800b081e04bc19c8b0107b20f341eb81b7034a16a42f9805b0e1504be0508115008a104431e840d001618ec00f8c43025e05941468208814b002c09d81b7014904ee208863d081e04ea0b2c411001a18f4005840f036a066c0ce83a50156172c09dc5a90bee17cc389412f882218f42068c4301420454022800d0016103c1c181e8822b01140978173022904be208863d081a002c0738b5d018e06840f985fe822b011404f86350c7a0454206840f08220734375800b0c76073c1418a7107160f4c38687130ac614fc2fd8bc5127224c44a5896912b20c74097404588220174005863b003e018c0b98045017200a409d8281035a05c40b2413b8822003431e840d00160b44137820907aa0f6c1ee813a80c7002c31d801f07e60a4c0318280808b103c20881cd0c6a0a6c31e840d03ce0b441378293041200a41ea83dd008a1c4c5a986a70a92127c23481e5129e259c4ac896512d2254c399866b1831079e005863b05021cd41d18039081e104431a81e710521cb43de801d08660e5c77e8bc30c923b8a0f3c0390c6a103c20881cd03ca43bc0e441e58822103c5e2413b857604ea0f0c1b51076108a0e7c00b0c760a0c538827f079a1a120e4c941126a083449b41bd837a071e1ae835b024906f61e6801f07ea08241d284228377039c00583a3035e26c44298208835f0d8c1b081248343002c1ea83d7018d065e16c857c830f0e6448d418384aa09cc46a4181891a0d0a0bcc50f136d05de1288b67044d05d60d7822682e70004050803882e30f3c16982c082a7406c0218e8080bf017c1c5414386c60d9c115412381b22cf440340dd80de037200dc01b0eba01a203ac63300e901560008054822f08047e641138802041e1bf86c681ef0cbc0a140ed86ea006a075c4db0a862e9c4b5895e80bb094c020403f81ce01740ee82ad007e290c24481cb07c50386000831d007215ac17440cb80ca032a069c0b10123034c00080a10121034e0508001011600e415c89ff0c6a034c000808b00720d141b78fe50b0644cc7f640d3814200040458039068a0e14033865b057229c464586b90f1a221435186af08ea0a640ca84450e4e142c38680d3083d02c607080eb0002028415e80a10cc619043e080b081d7028400080e103a503a6050800103a5038600080a100721cbc02180011fc2028483e40df85720d143a38493016616b449740d78c5a12f411d40cd9032082c020802d01f63242062d02902fe190444490250fd6138c5c18f44816b27dc40b40b18002044a04fcca7013700047e94079800218d2036c1cd039600fc2d44063874e108a02fc2bf10a5013616680ed148500be2938001805e2dac00040378cba124c36d400180020f940264001806e00bc000809b0cca3b8c7778efb07820ec4779404d806e026c0178ee315ce14b477d403b86ee161486b84fe806f00bc332803700021f0401d8019005e199404d803700f225d405a802f005a013400c90a721223a9425982a114f630245fb839b044a3852026c48d01be427a01dc02f0cca00dc00087c100f200dc04d802f091a19947278e4b1ca20c7c3bd83fd0736386c23a81c8806f01e4036802f009a01d403c80370dd62cb441680b0806f00bc026809f000201d4332806f00f2110406680b12122184c84c8fb100760a5c0d48c07105a170437786f1117a12e43ad831700be3a9401b8e1500420124031825f050a0a3c0ca8087213e11fc150829c80bf1ad403a805f018a0ffc183872b04ca0c8437285fd0ace1962066c02f16b20132062c50b029200140a58147038605340bb84d1022d027e06b80e0809b013403c806d813641ec72180df005d013606280cd013601e4017804d01be42447d884b3214d013606280cd00320004017807901361994037816b013e01b41e0831f1522424c84687e11582236c147804d01d60b3c7b1889d060e2b5c074406d82d60064017866500de01e422080012122427c01d829718122fdc70a80e900da3a92074c1dd0ebe03d45b282cf04de05c204fc09b005e0004117809e819b00bc03c809b018a02c204fc05f013d02c672383c11c9d026e0178665081e030c0004079805e01e44ba83e51c7a00bc22082af1d16381c15088e909bd01e6017840f000201bc33280c300f201d482080b1013501e6820802f00de19942078001018602c403c809a813f199410382e305d60084183872b04ca05c41da865705922d1a04dc02f208a328c8264079a082000401780790136199420780c301624124826904f032e3a2a04dd041005e199420780010186031471e805f00de4114824904d209e026c07b851302d6236404f8317064a3d4448081dd0dae2eac4c18491122103160008341005d026e017866500de06ec000840f0186017c0589047209241340f3904f1f3e06a460387b511e21bb404d87390e7615cc0b989bb081211640628a8a813719cc338913a80f70fcc067405f8cca02cc249834505720b2c351402f805e3bc403d805f005e00040118291021a026c77d407b805e3bd403d8413078600bc016840d000246a47118ef306923bf203dc02f1dea00bc0668eef005e388c22f802f00be388c000822f1de601ec0108b2f05de03a4103810709f63b1a074cb2f05de)))) (q (q (ReplayFast.packedGroup 6 0xf4c49882570d3a12fc094841100ba0034206840f1d0212740e285fb02963d1202bc00b0c76015c04b83eb00522f441044097807e104402e80639032045a02bc41100ba017c05c4053807e014c066803880a700fc02b81af00da014c042806304d60492031c41100ba10340af85fd01d5014e02b815900a5015e005863b00c60a340fa4053807e104402e840d0016049402b881303ea0cbc064804d9032022c7e34045812e0ae403180a502b2015a01fc09f00a60114055804d007e0296073863d012e018c19781590e4e02942de870c812f039c005863b21e2261c063405f801618ec1fb806314e100fe02680ab00a6039c022800d001600fc64583450526017a01fc6b1007d013602680a10156014c022800d081a1ac401f81d2809b0284026808b016101360558053008a013404b856d0ea5013602280ab01760cd4029800b088a039c29c813902820494063804d05a6072c0de867881770284055805301ce0114206800b003e02ec0748529019214e40ac8137018e013415f867f039608243b78608819304941b9863d0f1a193c38640bb86ae074a055c05301ce0114208805d081a015c0ac815b015602ec0ee897301921044206840f1fc641c483f90870142144c0e68bc312c5032620881dd081e18d400680d3063607345e1896312d2252c37984fd21220c8c85340bb88220034206800b0192052c2fd853c80af039c208805d001a04941b980a516ae051c02b80ab83420cea052c00b03d6250c064405380a600e42078465082205cc20680a51d164104827904518564132052c03902e602945e6840d092e13f483d80a7826a429a052c41119390276005863b14e20a0c1e8820880af00340ac835b028d014e02983ed07de0c2c02b405b98ea2c2202bc63b00a6112c0b985270c7a1c840fe4053808a002c31d805300ae027402d8a710411027602b800b081e007c052820907560eb405580a3031203c404e83ae814b0114006832f02b2051c285803902e61044206840f0b1e327464884650c562f3202dc32f02b2016a04ec5d108d1016e393836c80af149c16e80ef00a6007c13480570016103c17280a70146132418640538016103c00f805301de0b4416984c300ad014e02981730072104402e840f041202e41498c1f039a0e8c02d8941042e24da02dc1730822103c5e14053808a18f4393832f0e1e14a40b9800d02b203dc07c805b027617342e4805280b701140ac801f18e6003431e800b003e03c416681b7034609bc05585d10bae014e1b28526808b104402e863d003e01141f783ff07ee016c04281730e4e0274065835906ba0d6c052805301e202ec3858105022a035c32941058bee1894208840f039a17dc15b816b0b6a06dc2e983c7125224f44af8105123d04560b9800d001618ec141827f071602540ce40d78d220b0205dc045003e016c04280cb06ba0d6c02c842b00a603c43938359062e10340b983f7082218ec28586a707f6158405d80d70ca5032e2068727082218f4065409d803e011402d8727082218f4206809d01971c3c07c86a713ce057c17d409d803e01141ae835b00b210f402d8045003e1c9c1ae835b00b210ac0298317013a1044206863b0ca6032c285853f01af06ac14d8b9914cd032e022835d06b6016c0428727014a0d6418b809d019600e420885010b72035c28a8c9c81af24cc1088800814b18f4516409d803e011402d8727010a05cc1fb863d014a0d641ae835b00a60164078843d01760c6400f8085014a0d741ad805301e201641ac872707ee104420680bb0a020274065c93f125a048448b40bb881a104434b86a712c2104420686a90a0211dc04e89451282251c3628731216d029639384110c7a103462183ff07de104431e840d0e1e03e4353853f0aca157c1fd840306c2027449d892d023e245a042c4110c7a103403681c70e1e03e429f8c1716d101b61b4836b0249016e208805d081a150c19f805b014a016c208805d067e3d8c208840d0a86035a02dcf6b0822017419f840d0a86016c08a9059063a02ec4a4405b88224242022c41100ba10340228543067e016c04280cb1ed64244208840d081e045482c90b921560c742c0894b00da018c0e090f0822b14544a4831d1185032e208804500ba0cfc2068543014a032c06bcf5f0a26252418f8f50819710447b140a58822103419289490a3a145c83940858822011402d805d067e10342a18039014a252406b80850196147428b905281971044206840f1cc63d540658f5681af125c05dc4111ed64244206851520f50296208840d081e029406b831f18aa0c7405d8f751cd218ac7c140d788221034207904d064a228c5058f5501973d4c6158f5c814b10442068981010a0c747b54085882210345c98f5a80b705cc02d808500c62d72042c05b014205cc20681d301ce104431e800b0c76103c15f81ed0f22031c4818755039616aa02dc17301ce0284206800b00b6078c06382bf03a5016e0b980e700b6018c065405b82e6039c00f80d702e6016c006800b081e0fe44e3808508d1016e0b980a100b6065c104405b881a103c00f8279084617640da857d03a610141048b5b091211a2022c41100ba18f4206800b008a045402d803901ce43c406381e3067217fc4ff841100ba0ce4073800d0016007c052812e80b70454022841100ba003431e840d0016) (ReplayFast.packedGroup 6 0x16c4208847085e471486990e710ea309411c84d7123a17940ec40498076006418e8001009231dc42088d100b6191432180750102020e1a18e0e8103190c050909b091a190c01d80150032154484b8e0f027e2a3c84c40758076006418e80011922012202dc03b00320c7459b4049803200e47f0816f03020a8c4598df6807b00ec00c831d002a145451786dd1116224c23a91c521a61dc409682390a36038201dcbef006e000480c403781920052015c001045e09b45bf83f700b5005600a809f002a000404e802d0056074c01c8037016619745014037802a000404e81010c6a00ac01c802d03a6006418e8009068a322c32f82b906de0e9417f80370e5e0e2c1e880cf08ea06cc7f889d91ffd00de01580150002027401681d30cbe0bfc01c834506de006418e800905c20bb4173915d1082090c468802b002a000404e802d03a6006418e8afd1ff205b480b402b80762eea00ac015000a027405880b901b9005677080bb013a02c4080802d002a00ac0e98df5006e2bf47e8403780723e1400c811d06ee00f480e803701663084717403d86ee00e4087858708ea456c71782b921e100ae06e804900ea00ac80e803d0a1240a428f810f08f2408a03ac02b00bf18cc284402b807a40742e0888100be01d404080871d0200ac71d8e3912da0662015c7b5100a170444081a900561ed4376903d08be1ebc0c2808308ea40fc06882b90c45021e05e847b207a1ebc71d408180321ed4402918702020a440a28e81038a27044064075a03a18cc03a810b00ad01d674080a31019017e2e08881001237fc02f8e050c66375c22f819f030a021c74086df1c01017e00c87b5100a0ddc08785870326062c23a8e8109963802024c03d0032001402486c10cca01d42838e051bae0ddc4168af5108e0bbc4cd82ff1071012602f85090522012202fcb2f05de006433282ff016900f60808f94802b005400c809d016204040028fc51f2a345c689803d1c6e0a44116805f0452034412180e280bf040400280090b3d00f600a80bb0032027405880dd000a02a40d487b505de0bf417982f700be1bb4116822b204a13bc14282430d6e2f8c0438081007a1b941d985bf01b610b438e84f3076e0b1444c40bb813a02c406e80bb20310376016901b005a0014004854f0ab2074a058c819041603ec04e802d00763bba04ecc9d013a3f92055c6b3003204740028c5c813b02c4000901e812f1fbc126403b993a329c016820b0076324407d881880770be400e803a8113006418e82e910b2210428e89cc807727e400cc03b0002006406e80ff193a239201dc0dd01fe0064072901e8033037400c803b0112025c000807f0226085429640978002329c03f408981fe000403f80a101fa0d0c31a8bc30dfa022444d90428113000403f83430dfa226c37e80a11de222e4844407f8072010c0b7403b8032039406e80fd1f2a406477080f71f8a408404b90290c6638dc600901d07ca05546fe808920490066072811f1032041408f80e50032407407880eb001a01fc81090230c8202ac1229025204e21f4359803b024101fe03f811f01ca006480e810501d6147c04e8e810a121a2204ec07f0a3e041408f80e5003240742c1834506de3b848108e3712da090203fc11f01dd006607580dd01fe006401c80df0115006608f810501d6039433285071c6e006403f800d2042027481381218f3a40a2078c0f1023f000408f8fd30002047c01c80eb01160d141b780dd01fe037c082800d1da23f8c2c180d322663fbc7f68a9507d23faa08fc105194e02843218ef503220ddc2c7411999321eda08ac5930b1d044e42c85270cca2c1a023c643160a011a082c10501ba000411e410581ca037407e8f9481ef039440c40f181ca4062077c0e51f8903ae072901b015f000405740e98d6600ea073c7ef0cc6044a072c0dd01fe02c206ec005187a00042ac8f4481af0a3c22740cb851e0932064c4cf016102ee00280b98ab203ea023c047062500f64b7803c81632e8c02040ab962a406c81080972052198c32087c12049029628980990fb6408c28f80a392da408204ed01917e2238c1bb8585013a2014052888d2046275c1e58513204d02762c2809c812f40642c286431f8a025c80e848d0c82408c81280a3014b0ddc402872d108623cc27a88770e7a0bbc0729026814716141bb809d96d6063471b40978c863f1480c81d70b0a12941778289010b166444d406d8fde01bc332825501ba0c840368ab102ea2852036c2550ca62cc459984008033006477040639666194a02fc14f165621a202ecf51209241148218b0d209d015e3e4902480a7197c0358ae905020df4014401f803e31fa027c7b90dde205c3f9811880971c8438783d914ed011600f8ba4804b068c012819a803f18ec283801e804f009c815847d205d009e23f847b2069007e01f841100ba018c01f841100ba007c7408053081a103c0228897004e4072022c03f0822017480f4027a03604d4814401f803e0ffc029803f0822017431e840d008a322c1a281bb00da02140fe80ea803f00fc208805d081a01341f5840d0822017401f8057009a014c2078a99039a18d4005863b003e01c40138097052629c402f8281075200e41d383a312ce028c49589410392171c027804b12a2248c2ad834f030d025e104800b0c7600a414181cf013a)) (q (ReplayFast.packedGroup 6 0x24006901d00e2009c811902112da219c2898387204d009e03885990016001c0348009001a40748118dfd08f21f1433a86e71e8a40a42b980848017015c003851f00163a0417180371642166471b8009001a407423d800700d601346fe806d0dce0e24153400b80ae147c32f800700d601a4004800d203a290415c8c8b205200d41458581164200f42cc8bf300b2389a003cf9500ae2fd4031902900fa01a4004800d203a002c3448e8100ce015c5fa8063205218cc35a8413009a042c013800702920fbc1fb814315b60c1c463871d06b61b8c37285fd0eda1aa4316861d00b6126c366402780d20024006901d0016018c8148bf50c6613ec0b3858d12da046a005c00b001a4074034858300ae2fd403190290c661ad43318009082601342cc825f1642042c0838e81004e15ec45a8f45204e43d4285806104fa0a3c104878f066a0ef43a683e10bf2268a030c2c107b60cd4030400b80ae2fd403190290c66198c8d485990016097c5908107032a0a3c1404063810e003480e800900d2013444b8057013a1b04044872f039a16040398063008a0232039d01d0b02104c013844900e621f204ec057112e147c026800d0e5e073480e80690b02002404490270d66463c046c46d0146254a044c0a51f29021e034800d203a00242c080570f7207bc2898073a0323e54074902680d3013480f4059801a40740048a41205216045f983491e950026006800920350136026802d20350136026841103aa015a026d023005a013402c87c9204a1adc006901d00be142400d405f80d6003480e828905222b2c51e8309011a0864133838306223a04360829b00e5016602c902300be3e5200dc47911c2006c33e405f801a407423c8ee100d2017c814810f203101a60c5806920510166016804c8037142c2b98058801b006c00686650f920ec48124005800a0c8a012c00500490216002825c810300140b0407b800a08c203ac005018101ce00280be80df00140d3406d800a11aa034c00511610196002875e80c700145d54045800a0112030c0050295016e002814680b30014276400f800a003a024c00503390036006901f00371994036801a801b0124006404f843e0a3c1d08208809709440314049899e01b4020400da0320014037840f001a406c00780050092133c0088023004238dc6fe8ee1009640945d382fd07ce3d14603804f21ae31c2025c01100de199420780c31946409a024c819099e00e406f8116807f019c03d403d80ca048a01ac03503f5009e0138be480770a2c06540378cbe0baa01ac06b01ad007e359804a8033000401f4015800a007a009c06902c5003600280090cca01bc006857308b608cc51a847508ba3a040668fc517ee37f40098bad0536137c71b85bb03a1004e14282910f8e38da006c00d16d62fd2006c40d001a40a48d48056801b00144ba8e8117ea2fdc6fe85991c6e1234811800d204e0e6c23a84df0b820a6c47a8503058d0036332840d00e50026002901d005a407c20980091e8a003471b83431bfa166400985730b060a9c7ca825d13fe0e240988152802700b4042901e801b00142068061001e008c5fa4009868637f4016901f2032407420686c11dc21ee444d814f0dde0a9c2708048800b00dc01a8819006a00dc00a8013000a0064811803b001a002401e8bb90cca296c3e490250d6a030c814852b204d00f601b8015000a004c00c8035099e408c0068479161a1b7481491a9174d004e01a8037002a133c80d803d2052016c1a1901d054e37f402c80751f8a40840098e370512043477082ef174e031203ac035002a00dc80d805b068600f426782a7203a20d444d405b806e00d402d9027001a1994039c0c300ad016e01a8015006e00f4814901b000a408c01d80190a2e04fc03988d306de22dc1cd898f058d00f601b8035007a2aec02b403d806e00d480d8343203a37f401e8a9d00b3006401a8037002a00ec81389f700a2145c57b84d71116224c8e288d10ee22adc09586f705d20d3c0a886cb06a20e3c44188de807b00d400a8037203600ec00c800d1dc200f454e89f70f9e01268d49024807b00dc01a8015007640843218fc51dc20d0c6fe80190a16145c26890270156139c8124005806e00f40028049040e00dc01a8056809300dc01a8bf4807b00542678aeb003100d601e80491052016401e80011da200f401a8eef0076012400c831d002a1914050882722060ba417788d7007a133c77e8ef9027e318c77d4049807a00d401d8019063a000402482371da23bbc02c824712e2378c1968e5680b300d40008ed11dde3bdc0c086fd0f79012601e803b00320c7442382e90002016411b40358076006418e8001009208e411b8035108e0ba402cc2131da100d6121829b0032005428a803b063a0014004915d0e36107437d8c25025610ac23a81c3016e053401a80cf00b23782024c019002a145401d831d1052209c8ae871b21ce440c20e86fb024e309451784d705d2154c25485e50b6e1b4c08c403d8076006418e80150092145401e882921a6304201ec0010092016c00c801500762e447f58039063a145433d841f08ea146421584cf023a040c01e8413006e002411c82370536090c0678b7102fa0cfc2a1808902222ab202dc03b002a006428c831d0a2a19ec20f84a9099e0474081803d0aa60424400816b18ee) (q (ReplayFast.packedGroup 6 0x1e00380270029001e001802f005a000c0038031003e1c84004831d0a2a162a004c0090cbe002c0048015003a197c00386b314b6000c018801f01420092004c0070d66296c0108031003e000c00a80a10002030c00980190be200a4004858f179a04d4232402998be0052009c01518be001c010806b00261c840018031005a0054050800100560c5c19780290fc22ed40ef402b8e421acc001870f0a522c2c01583ff05b2014a014c32f066a00a410483c9120d00c6003840d0d6600b400180150142138c8c7824b0c86317c707831d048e22b40054009801a001c00180150142077403580010186004c0328c8b00120b7400c8298805b329c00ac00d0006000401c80071fca3e247e9816f00fe00545208c8b068a0ae400f8fe31fde0dbc1be83830b022e3c79d880901b20b6c23a84b10411001e003802d0037003400d8002800f000c00080ad09fa001c01c82150f4500b60018001006200b45f780150006000401a865f006605ba01ac003063e019c0098a9100860ae443988db003e144c3f440338006028432f84650aa2163c0288099003d00c6018802d000605cc0008039006a007c00783430066014422640358006000401c8035006e125c0014037800605cc745904f026a410a01ac003000200d401c40318006000401c8031001e007c01680358782329a018c00302e600c400f8035210e029c75240358006000401c8513228a135c4498771006a410c21b8ef0806b000c000803908f62f32018c003000200e41a18031113600ce00190431de2278c7054031a09a01448434027801a3272012c00103b6119433a858e804301e4001400f891a003a00fc0af0005005e00b8a9f0e0a07bc27d8497155e129c2a585e70b7e148200dc0010371005600680df001d003600d86b7082200348c7800a801b006c35b8015004e003400f801d00dd006e0188015004e003401280030042007c05084cf003642946ba8d71092e01da00dc025000600043c5400d801a2f3400f400d801a18e432f84110102004400d402d805a000a00dc027003e0054321801a801b1044033800d03aa004a018cca7003d0096322801e8043009c00f8015004a1aec01084110c86463c00dc01b212900b60008858804f023c00f40258042000c00a802d004a27e401385c110e6413482088ab2091009e0018021004a27e448a40258042000c00f83050426434c3d48a4b2099008606a801f80421adc001800102d2007a010c0210006000401c801f01160d141b7865f00ce0bfc012831d05ce0b84176824322ba2104468816d031d0096012800300023cea012c0150006007c01080910002022c32f803900ce0ae45388c8b068a10440408023130e1eac063402381b204f406740218136000a00fc02d0006000420881d31fea19040ea8ff6802b00541a0800c802b119400180011fc5004e00980030002076a009c02300060084050800f001600040138015208241c483e82f90c62007c83d8ad1063e278c4be89910fe23d7c704850b108e3a64022872d0026390c2978634803f000c00087210d66007c18b82e9108e439c0bf84ef18c20d6437240158042003c32180152101007e07c870d15260d1a00ac021004e000c01180a1003e0054012858e803f000c0108023004e002c018835308f20be4050801d000208bc57a836f05060a6c019803505020b4433a867d0582185c853850b003d00d60018001001600742c6863508f202842ab8c890cea15cc0df8f6c804b000c00584790b02450c285801d153600042c6863500620d4c62f8025179900c600180a1099e002c00e800f0002410c827805d0b1a11e454d85810c6a3a2c64491431c7a142c0228024804f009c6538020804f003c0108465193a00840058003003a008c01382ff084e41ea013c2ff0042002c00e86450006109c00d86b72145009600781dd04061e0c032862d0c3a057424d803e8047003c0108ca700a21192010c003000205ba007c00f0cca002c00180010042000c00080390cca103c2cb88590046329a010c1db00420802011c003000200e400e852c80430ff4648400f8cca000c207800b0002022c00e8643194e165c2969098801b00bc001400b800600045dd8258800f000c00080450be1000e0018027001d000e003800f0022000c005800d044e0bbc11f8317102e23b2006c00f04aa001a005c00d0015000e0018007001e1fbc027400d8006001c00787ef142e0c245f3400b8016003c0c1800680170ec40064003800e000c2a7800b001d003601b800f0046003423680070006153c01080110fde095446a8ab1001600d41a583a1179209c418b80e7012e00ec0798c0f044e0bbc1d68025039a2f0c018803d102e410a01ec03d102e25fa01ece9f2116426c54d909480632d044c58031149d00de00380030a9e003c0108011001a382c7068e1104aa002c1a580e71bc22a6c70b4035800e000c2a7800f04aa002c1d080070006153c0078ab1001e001c12a87ef067a00dc04980350a91002e0058176806f001c00787ef04aa07e413b40358c5a13240bc40278ab2001a007c007008200b407680cd03a5002e0258b3312b626da003c00717e900260ee806b0cbe0d1415c8c8b00ca0e0c07a880901b20fac04a87ab09320824024800f167e16a431e85c906c9001e004800b00ae001c811805f1c6d0026005806900ae) (ReplayFast.packedGroup 3 0xc00080070036002c0048039001a3f8c0698fef06ee003c045801f00f6004455780051e75003e00580070012000c000800d1fc6034c7f783770036160c01c806700860d1464582b9003e0e945c78f3b004601d423a887d15c9003600680030002002401c800702d6015406f81f703a500260068007000602840048bc50c86006c00590810b1e358c6b38377001e005c041801e8013002406a80030036002c1e087bd108e199420780030142002c0038001022a011a007c00b000e0ddc00d858500060354587870502ae13ec54f87bd0f722bd42a585bf11e61bc410987a102f604cc0d8400b813e000a004c00f003d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35016 : (runProg 6 (evenMask 217) (s35016,get4 s35016 0) p35016).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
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
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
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
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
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
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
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
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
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
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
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
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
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
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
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
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h3 h5 h9 h34 h50 h67 h74 h85 h89 h98 h115 h116 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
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
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s35016 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3439,Z7545,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u48 (R u32 Z797 32) 48),Z4976,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1653 96),Z5826,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2435 112),Z6814,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R Z268 u5 5),Z3670,(R (R (R Z7743 u34 34) u98 98) u118 118),(R Z268 u5 5)⟩,⟨(R u85 (R Z1093 u81 81) 85),Z5066,(R u85 (R Z1093 u81 81) 85),(R u85 (R Z1093 u81 81) 85)⟩,⟨Z2004,Z6160,Z2004,Z2004⟩,⟨(R (R Z2808 u51 51) u53 53),(R (R Z7097 u34 34) u98 98),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨(R u65 Z450 65),Z3878,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1328,Z5256,Z1328,Z1328⟩,⟨(R (R Z2184 u74 74) u98 98),(R Z6384 u118 118),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z3032,(R Z7258 u74 74),Z3032,Z3032⟩⟩,⟨⟨Z647,Z4831,Z647,Z647⟩,⟨Z1502,Z5603,Z1502,Z1502⟩,⟨Z2312,(R (R Z6568 u34 34) u98 98),Z2312,Z2312⟩,⟨Z3226,Z7396,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3498,(R (R (R Z7592 u34 34) u98 98) u118 118),(R u65 Z64 65)⟩,⟨Z923,Z4995,Z923,Z923⟩,⟨Z1796,Z5859,Z1796,Z1796⟩,⟨(R u112 Z2475 112),(R (R Z6906 u74 74) u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z293,Z3733,(R (R Z7765 u34 34) u98 98),Z293⟩,⟨Z1167,Z5120,Z1167,Z1167⟩,⟨Z2027,(R Z6206 u74 74),Z2027,Z2027⟩,⟨(R Z2838 u115 115),(R (R Z7133 u34 34) u98 98),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z519,Z4100,Z519,Z519⟩,⟨Z1376,Z5287,Z1376,Z1376⟩,⟨Z2214,Z6420,Z2214,Z2214⟩,⟨(R u116 Z3080 116),(R (R Z7284 u74 74) u118 118),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z668,Z4909,Z668,Z668⟩,⟨(R u32 Z1535 32),Z5683,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2338,Z6613,Z2338,Z2338⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7437 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z179,Z3555,(R (R (R Z7688 u34 34) u89 89) u98 98),Z179⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5015,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1871,Z6004,Z1871,Z1871⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z6985 u89 89),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩⟩,⟨⟨Z336,Z3826,(R Z7810 u118 118),Z336⟩,⟨Z1199,Z5145,Z1199,Z1199⟩,⟨(R u112 Z2065 112),Z6258,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2946,(R Z7184 u74 74),Z2946,Z2946⟩⟩,⟨⟨Z557,Z4452,Z557,Z557⟩,⟨Z1411,Z5385,Z1411,Z1411⟩,⟨Z2238,(R Z6500 u89 89),Z2238,Z2238⟩,⟨Z3133,Z7316,Z3133,Z3133⟩⟩,⟨⟨(R Z723 u74 74),Z4932,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1577 32),Z5720,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2360 48),(R Z6684 u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3327,(R Z7481 u118 118),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z3616,(R Z7715 u89 89),(R u85 (R u65 Z226 65) 85)⟩,⟨(R u116 Z1028 116),Z5042,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R Z1946 u34 34),(R Z6104 u74 74),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u113 Z2724 113),Z7054,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z377,Z3860,Z377,Z377⟩,⟨(R u96 Z1245 96),Z5197,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2122,Z6300,Z2122,Z2122⟩,⟨(R Z2993 u114 114),(R (R (R Z7217 u34 34) u74 74) u98 98),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R Z612 u74 74),Z4664,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1450 96),Z5537,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2273 112),(R (R Z6544 u34 34) u98 98),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3175,(R (R Z7354 u34 34) u98 98),Z3175,Z3175⟩⟩,⟨⟨Z763,Z4949,Z763,Z763⟩,⟨Z1624,Z5752,Z1624,Z1624⟩,⟨(R u48 Z2403 48),(R (R Z6738 u34 34) u98 98),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3393,(R (R Z7522 u34 34) u98 98),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3447,Z7551,(R u65 Z28 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4981,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1657 96),Z5830,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2457 48),(R (R Z6839 u34 34) u98 98),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z276,Z3697,(R (R Z7747 u34 34) u98 98),Z276⟩,⟨Z1121,Z5070,Z1121,Z1121⟩,⟨Z2013,Z6168,Z2013,Z2013⟩,⟨Z2815,Z7103,Z2815,Z2815⟩⟩,⟨⟨Z473,Z3883,Z473,Z473⟩,⟨Z1351,Z5260,Z1351,Z1351⟩,⟨(R (R Z2188 u74 74) u98 98),Z6396,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3044,(R Z7264 u74 74),Z3044,Z3044⟩⟩,⟨⟨Z652,Z4854,Z652,Z652⟩,⟨(R u85 Z1512 85),Z5629,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2318,Z6576,Z2318,Z2318⟩,⟨Z3235,(R (R Z7401 u34 34) u98 98),Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z152,Z3505,(R (R Z7596 u34 34) u98 98),Z152⟩,⟨(R (R Z932 u81 81) u114 114),Z5000,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5868,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2479 112),(R (R Z6922 u34 34) u98 98),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z297,Z3760,Z7769,Z297⟩,⟨(R u85 Z1178 85),Z5127,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u48 Z2035 48),(R Z6224 u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2865 u52 52),(R Z7147 u118 118),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4164,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1385,Z5298,Z1385,Z1385⟩,⟨Z2225,(R Z6432 u118 118),Z2225,Z2225⟩,⟨(R u116 Z3092 116),(R Z7288 u74 74),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z676,Z4916,Z676,Z676⟩,⟨(R u96 Z1549 96),Z5694,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2342,Z6624,Z2342,Z2342⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7446 u34 34) u98 98),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z183,Z3561,(R (R (R Z7693 u34 34) u89 89) u98 98),Z183⟩,⟨Z995,Z5019,Z995,Z995⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6026,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2671 116),(R (R (R Z6996 u34 34) u98 98) u118 118),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨(R Z348 u67 67),Z3830,Z7827,(R Z348 u67 67)⟩,⟨(R u32 Z1216 32),Z5160,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2073 112),Z6268,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u50 Z2960 50),(R Z7193 u74 74),(R u50 Z2960 50),(R u50 Z2960 50)⟩⟩,⟨⟨(R Z563 u67 67),Z4492,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1419 32),Z5436,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2242,(R (R Z6516 u89 89) u118 118),Z2242,Z2242⟩,⟨Z3151,Z7325,Z3151,Z3151⟩⟩,⟨⟨Z737,Z4936,Z737,Z737⟩,⟨(R u32 Z1581 32),Z5727,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2375 112),Z6696,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3335,Z7493,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3620,(R (R Z7725 u89 89) u118 118),(R u65 Z233 65)⟩,⟨(R u116 Z1034 116),Z5053,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R Z1971 u98 98) u118 118),(R Z6128 u89 89),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R u50 Z2746 50),Z7066,(R u50 Z2746 50),(R u50 Z2746 50)⟩⟩,⟨⟨Z382,Z3864,Z382,Z382⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5217,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2133,Z6320,Z2133,Z2133⟩,⟨(R Z2998 u114 114),(R (R Z7241 u74 74) u89 89),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z617 u74 74),Z4708,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1457 96),Z5557,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2280 112),(R (R (R Z6552 u34 34) u98 98) u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3182,(R (R Z7359 u34 34) u98 98),Z3182,Z3182⟩⟩,⟨⟨Z767,Z4956,Z767,Z767⟩,⟨(R u32 Z1636 32),Z5805,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2407 48),(R Z6762 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3399,(R (R Z7527 u34 34) u98 98),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3454,Z7562,Z35⟩,⟨Z897,Z4986,Z897,Z897⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5836,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2463 48),(R (R Z6844 u34 34) u98 98),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z285,Z3704,(R (R Z7752 u34 34) u98 98),Z285⟩,⟨(R u85 Z1127 85),Z5083,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2018,(R Z6178 u74 74),Z2018,Z2018⟩,⟨Z2822,(R Z7121 u89 89),Z2822,Z2822⟩⟩,⟨⟨Z478,Z4056,Z478,Z478⟩,⟨(R (R Z1357 u74 74) u89 89),Z5264,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2202,(R Z6408 u89 89),Z2202,Z2202⟩,⟨(R Z3050 u115 115),(R Z7269 u74 74),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z657,Z4880,Z657,Z657⟩,⟨(R u32 Z1521 32),Z5648,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2329,Z6592,Z2329,Z2329⟩,⟨Z3252,Z7409,Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z158,Z3514,Z7603,Z158⟩,⟨Z941,Z5006,Z941,Z941⟩,⟨(R u116 Z1850 116),Z5883,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u112 Z2483 112),(R (R Z6949 u34 34) u98 98),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z308,Z3764,Z7779,Z308⟩,⟨(R u85 Z1186 85),Z5137,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u48 Z2044 48),(R Z6232 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2890 u118 118),(R Z7164 u118 118),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z541,Z4236,Z541,Z541⟩,⟨Z1403,Z5306,Z1403,Z1403⟩,⟨Z2230,Z6440,Z2230,Z2230⟩,⟨Z3108,(R (R Z7297 u34 34) u98 98),Z3108,Z3108⟩⟩,⟨⟨Z695,Z4924,Z695,Z695⟩,⟨(R u96 Z1559 96),Z5699,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2346,Z6642,Z2346,Z2346⟩,⟨Z3319,(R (R Z7451 u34 34) u98 98),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z187,Z3578,(R Z7697 u89 89),Z187⟩,⟨Z1017,Z5028,Z1017,Z1017⟩,⟨Z1906,Z6042,Z1906,Z1906⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R (R Z7000 u34 34) u98 98),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩⟩,⟨⟨Z353,Z3852,Z353,Z353⟩,⟨(R u96 Z1229 96),Z5183,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2084,Z6282,Z2084,Z2084⟩,⟨Z2965,(R (R (R Z7205 u34 34) u74 74) u98 98),Z2965,Z2965⟩⟩,⟨⟨Z574,Z4572,Z574,Z574⟩,⟨(R u32 Z1426 32),Z5480,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2249 48),(R Z6528 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3155,(R (R (R Z7343 u34 34) u89 89) u98 98),Z3155,Z3155⟩⟩,⟨⟨Z741,Z4941,Z741,Z741⟩,⟨(R u96 Z1601 96),Z5738,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2385 112),Z6704,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3351,Z7500,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z247,Z3649,(R (R Z7733 u34 34) u98 98),Z247⟩,⟨(R u85 Z1071 85),Z5058,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨(R (R Z1975 u98 98) u118 118),Z6138,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R u50 Z2751 50),(R (R Z7085 u34 34) u98 98),(R u50 Z2751 50),(R u50 Z2751 50)⟩⟩,⟨⟨Z392,Z3870,Z392,Z392⟩,⟨Z1309,Z5235,Z1309,Z1309⟩,⟨Z2146,Z6338,Z2146,Z2146⟩,⟨Z3009,(R (R (R Z7249 u34 34) u74 74) u98 98),Z3009,Z3009⟩⟩,⟨⟨Z628,Z4751,Z628,Z628⟩,⟨Z1476,Z5564,Z1476,Z1476⟩,⟨(R u112 Z2287 112),(R (R Z6557 u34 34) u98 98),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3206 u118 118),Z7366,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z772,Z4967,Z772,Z772⟩,⟨(R u96 Z1645 96),Z5812,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2411 48),(R (R Z6769 u34 34) u98 98),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3425,Z7531,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3465,(R (R (R Z7578 u34 34) u89 89) u98 98),(R u1 Z40 1)⟩,⟨(R u50 Z903 50),Z4991,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5852,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2471 48),Z6859,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z289,Z3715,(R (R (R Z7761 u34 34) u98 98) u118 118),Z289⟩,⟨(R Z1147 u118 118),Z5103,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2023,(R (R (R Z6195 u34 34) u74 74) u98 98),Z2023,Z2023⟩,⟨Z2833,(R (R Z7128 u34 34) u98 98),Z2833,Z2833⟩⟩,⟨⟨(R Z483 u9 9),Z4076,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1363,Z5272,Z1363,Z1363⟩,⟨Z2206,(R (R Z6412 u34 34) u98 98),Z2206,Z2206⟩,⟨Z3056,(R Z7275 u74 74),Z3056,Z3056⟩⟩,⟨⟨Z663,Z4904,Z663,Z663⟩,⟨(R u32 Z1531 32),Z5661,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2333,Z6600,Z2333,Z2333⟩,⟨Z3261,Z7416,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3531,Z7616,(R Z163 u3 3)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5011,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u116 Z1854 116),Z5956,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2515 113),(R Z6966 u118 118),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3822,Z7796,(R (R Z321 u3 3) u5 5)⟩,⟨(R u85 Z1190 85),Z5141,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u48 Z2050 48),(R Z6250 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2930 113),(R (R Z7177 u74 74) u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z548,Z4404,Z548,Z548⟩,⟨(R Z1407 u89 89),Z5362,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2234,Z6448,Z2234,Z2234⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7309 u89 89),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z707,Z4928,Z707,Z707⟩,⟨(R u32 Z1573 32),Z5705,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2350 48),Z6652,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3323,(R Z7456 u118 118),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3596,(R Z7703 u89 89),(R Z191 u67 67)⟩,⟨Z1023,Z5033,Z1023,Z1023⟩,⟨Z1922,(R (R Z6064 u34 34) u98 98),Z1922,Z1922⟩,⟨(R u116 (R Z2680 u114 114) 116),(R (R Z7048 u74 74) u118 118),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨Z360,Z3856,Z360,Z360⟩,⟨(R u96 Z1238 96),Z5189,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2110,Z6290,Z2110,Z2110⟩,⟨Z2979,(R Z7211 u74 74),Z2979,Z2979⟩⟩,⟨⟨Z599,Z4632,Z599,Z599⟩,⟨(R u96 Z1440 96),Z5505,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2259 48),(R (R Z6537 u34 34) u98 98),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3163,(R Z7349 u89 89),Z3163,Z3163⟩⟩,⟨⟨Z748,Z4945,Z748,Z748⟩,⟨(R u96 Z1605 96),Z5744,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2389 112),(R (R Z6721 u34 34) u98 98),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3384,(R Z7515 u89 89),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z262,Z3663,(R (R Z7738 u34 34) u98 98),Z262⟩,⟨(R u85 Z1088 85),Z5062,(R u85 Z1088 85),(R u85 Z1088 85)⟩,⟨Z1989,(R Z6152 u118 118),Z1989,Z1989⟩,⟨Z2795,Z7091,Z2795,Z2795⟩⟩,⟨⟨Z404,Z3874,Z404,Z404⟩,⟨Z1315,Z5242,Z1315,Z1315⟩,⟨(R Z2161 u34 34),Z6350,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R (R Z7254 u34 34) u74 74) u98 98),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4767,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1489,Z5580,Z1489,Z1489⟩,⟨Z2306,(R (R Z6562 u34 34) u98 98),Z2306,Z2306⟩,⟨Z3211,Z7381,Z3211,Z3211⟩⟩,⟨⟨Z777,Z4971,Z777,Z777⟩,⟨(R u96 Z1649 96),Z5816,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2431 112),Z6802,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3433,Z7538,Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3443,Z7548,(R u65 Z20 65)⟩,⟨(R u112 (R u96 Z813 96) 112),Z4977,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1654 96),Z5827,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2436 112),Z6816,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R Z269 u5 5),Z3672,(R (R Z7744 u34 34) u98 98),(R Z269 u5 5)⟩,⟨(R u85 (R Z1094 u81 81) 85),Z5067,(R u85 (R Z1094 u81 81) 85),(R u85 (R Z1094 u81 81) 85)⟩,⟨Z2007,Z6162,Z2007,Z2007⟩,⟨(R (R Z2810 u51 51) u53 53),Z7098,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3879,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1329,Z5257,Z1329,Z1329⟩,⟨(R Z2185 u74 74),Z6388,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3035,(R Z7261 u74 74),Z3035,Z3035⟩⟩,⟨⟨Z648,Z4840,Z648,Z648⟩,⟨(R u85 Z1506 85),Z5606,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2313,Z6570,Z2313,Z2313⟩,⟨Z3228,Z7397,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3500,(R (R Z7593 u34 34) u98 98),(R u65 Z67 65)⟩,⟨Z926,Z4996,Z926,Z926⟩,⟨(R Z1812 u115 115),Z5862,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2476 112),(R (R (R Z6907 u34 34) u74 74) u98 98),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z294,Z3756,(R (R Z7766 u34 34) u98 98),Z294⟩,⟨(R Z1172 u21 21),Z5122,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2028,(R (R Z6214 u74 74) u118 118),Z2028,Z2028⟩,⟨(R Z2839 u115 115),(R (R Z7134 u34 34) u98 98),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z522,Z4104,Z522,Z522⟩,⟨Z1379,Z5289,Z1379,Z1379⟩,⟨Z2217,Z6422,Z2217,Z2217⟩,⟨Z3082,(R (R Z7285 u74 74) u118 118),Z3082,Z3082⟩⟩,⟨⟨Z669,Z4910,Z669,Z669⟩,⟨(R u96 Z1546 96),Z5684,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2339,Z6614,Z2339,Z2339⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7440 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z180,Z3557,(R (R (R Z7689 u34 34) u89 89) u98 98),Z180⟩,⟨Z989,Z5016,Z989,Z989⟩,⟨Z1873,(R Z6012 u118 118),Z1873,Z1873⟩,⟨(R u50 (R u49 Z2529 49) 50),(R (R Z6992 u34 34) u98 98),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩⟩,⟨⟨Z340,Z3827,(R Z7811 u118 118),Z340⟩,⟨(R u32 Z1209 32),Z5146,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2067 112),Z6260,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u50 Z2957 50),(R Z7186 u74 74),(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨(R Z559 u67 67),Z4460,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R Z1412 u89 89),Z5392,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2239,(R Z6504 u89 89),Z2239,Z2239⟩,⟨Z3134,Z7318,Z3134,Z3134⟩⟩,⟨⟨Z724,Z4933,Z724,Z724⟩,⟨(R u32 Z1578 32),Z5723,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2361 48),(R Z6686 u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3328,(R Z7490 u89 89),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3617,(R Z7716 u89 89),(R u65 Z227 65)⟩,⟨Z1029,Z5044,Z1029,Z1029⟩,⟨(R Z1950 u34 34),Z6108,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u113 (R u85 Z2725 85) 113),(R Z7057 u89 89),(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩⟩,⟨⟨Z378,Z3861,Z378,Z378⟩,⟨(R u96 Z1247 96),Z5198,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2128,(R (R Z6310 u34 34) u98 98),Z2128,Z2128⟩,⟨(R Z2994 u114 114),(R (R (R (R Z7238 u34 34) u74 74) u89 89) u98 98),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z613 u74 74),Z4676,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1451 96),Z5540,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2274 112),(R (R (R Z6549 u34 34) u98 98) u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3176,(R (R Z7355 u34 34) u98 98),Z3176,Z3176⟩⟩,⟨⟨Z764,Z4950,Z764,Z764⟩,⟨(R u32 Z1628 32),Z5785,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2404 48),(R (R (R Z6754 u34 34) u74 74) u98 98),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3394,(R (R Z7523 u34 34) u98 98),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3449,(R Z7557 u118 118),(R u65 Z30 65)⟩,⟨Z883,Z4983,Z883,Z883⟩,⟨(R u96 Z1658 96),Z5831,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2458 48),(R (R Z6840 u34 34) u98 98),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z281,Z3699,(R (R (R Z7749 u34 34) u98 98) u118 118),Z281⟩,⟨(R u85 Z1122 85),Z5071,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2014,(R Z6172 u74 74),Z2014,Z2014⟩,⟨Z2816,(R (R (R Z7118 u34 34) u89 89) u98 98),Z2816,Z2816⟩⟩,⟨⟨Z474,Z3884,Z474,Z474⟩,⟨(R (R Z1354 u74 74) u89 89),Z5261,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2189,Z6398,Z2189,Z2189⟩,⟨(R Z3046 u115 115),(R Z7265 u74 74),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z653,Z4871,Z653,Z653⟩,⟨(R Z1515 u89 89),Z5630,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2326,(R Z6584 u118 118),Z2326,Z2326⟩,⟨Z3236,Z7403,Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z153,Z3506,Z7597,Z153⟩,⟨(R (R Z933 u81 81) u114 114),Z5001,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1818,Z5870,Z1818,Z1818⟩,⟨(R u112 Z2480 112),(R (R Z6936 u34 34) u98 98),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z298,Z3761,Z7774,Z298⟩,⟨Z1180,Z5129,Z1180,Z1180⟩,⟨(R u48 Z2038 48),(R Z6226 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2866 u52 52),(R Z7153 u118 118),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4172,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1394,Z5303,Z1394,Z1394⟩,⟨Z2226,Z6434,Z2226,Z2226⟩,⟨(R u116 Z3093 116),(R Z7289 u74 74),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z692,Z4921,Z692,Z692⟩,⟨(R u96 Z1556 96),Z5695,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2343,Z6628,Z2343,Z2343⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z7448 u34 34) u98 98) u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z184,Z3564,(R (R (R Z7694 u34 34) u89 89) u98 98),Z184⟩,⟨(R Z1014 u52 52),Z5020,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1899,(R Z6034 u74 74),Z1899,Z1899⟩,⟨(R u116 Z2672 116),(R (R Z6997 u34 34) u98 98),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨(R Z349 u67 67),Z3831,(R Z7843 u118 118),(R Z349 u67 67)⟩,⟨(R u32 Z1218 32),Z5164,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2074 112),(R Z6274 u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u50 Z2961 50),(R (R Z7197 u74 74) u118 118),(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨(R Z564 u67 67),Z4496,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1420 32),Z5453,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2243 48),(R Z6520 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3152,(R Z7327 u118 118),Z3152,Z3152⟩⟩,⟨⟨Z738,Z4938,Z738,Z738⟩,⟨(R u32 Z1582 32),Z5730,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2376 112),Z6698,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3337,Z7494,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z3644,(R (R Z7726 u89 89) u118 118),(R u85 (R u65 Z237 65) 85)⟩,⟨(R u116 Z1035 116),Z5055,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R Z1972 u98 98),(R (R Z6130 u34 34) u98 98),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2748,(R (R Z7072 u34 34) u98 98),Z2748,Z2748⟩⟩,⟨⟨Z385,Z3866,Z385,Z385⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5224,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2134,Z6324,Z2134,Z2134⟩,⟨Z2999,(R (R Z7246 u74 74) u89 89),Z2999,Z2999⟩⟩,⟨⟨Z618,Z4720,Z618,Z618⟩,⟨(R u96 Z1458 96),Z5560,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2281 112),(R (R Z6554 u34 34) u98 98),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3184,(R (R Z7360 u34 34) u98 98),Z3184,Z3184⟩⟩,⟨⟨Z768,Z4958,Z768,Z768⟩,⟨(R u32 Z1642 32),Z5807,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2408 48),(R Z6763 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3412,(R (R Z7528 u34 34) u98 98),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3456,Z7563,(R u1 Z36 1)⟩,⟨(R u50 Z898 50),Z4988,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z1765,Z5837,Z1765,Z1765⟩,⟨(R u48 Z2465 48),(R (R Z6845 u34 34) u98 98),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z286,Z3706,(R (R Z7753 u34 34) u98 98),Z286⟩,⟨(R u85 Z1129 85),Z5091,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2019,(R Z6180 u74 74),Z2019,Z2019⟩,⟨Z2823,(R (R Z7123 u89 89) u118 118),Z2823,Z2823⟩⟩,⟨⟨Z479,Z4060,Z479,Z479⟩,⟨(R (R Z1358 u74 74) u89 89),Z5265,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2203,(R (R Z6409 u34 34) u98 98),Z2203,Z2203⟩,⟨(R Z3051 u115 115),(R Z7270 u74 74),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z658,Z4882,Z658,Z658⟩,⟨(R u32 Z1522 32),Z5649,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2330,Z6594,Z2330,Z2330⟩,⟨Z3256,Z7410,Z3256,Z3256⟩⟩⟩,⟨⟨⟨Z159,Z3527,Z7605,Z159⟩,⟨(R (R Z957 u3 3) u17 17),Z5007,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1851,Z5926,Z1851,Z1851⟩,⟨(R u112 Z2484 112),Z6955,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z309,Z3776,Z7781,Z309⟩,⟨(R u85 Z1187 85),Z5138,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u48 Z2045 48),Z6236,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2921 113),(R Z7165 u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z542,Z4292,Z542,Z542⟩,⟨Z1404,Z5309,Z1404,Z1404⟩,⟨Z2231,Z6442,Z2231,Z2231⟩,⟨Z3109,(R Z7302 u118 118),Z3109,Z3109⟩⟩,⟨⟨Z697,Z4925,Z697,Z697⟩,⟨(R u96 Z1560 96),Z5700,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2347,Z6644,Z2347,Z2347⟩,⟨Z3320,(R (R Z7452 u34 34) u98 98),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3579,(R Z7698 u89 89),(R Z188 u67 67)⟩,⟨Z1018,Z5029,Z1018,Z1018⟩,⟨Z1912,Z6044,Z1912,Z1912⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R Z7039 u74 74),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩⟩,⟨⟨Z354,Z3853,Z354,Z354⟩,⟨(R u96 Z1232 96),Z5184,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6284,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u50 Z2966 50),(R Z7206 u74 74),(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨Z588,Z4604,Z588,Z588⟩,⟨(R u32 Z1430 32),Z5483,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2253 48),(R Z6532 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3156,(R Z7344 u89 89),Z3156,Z3156⟩⟩,⟨⟨Z742,Z4942,Z742,Z742⟩,⟨(R u96 Z1602 96),Z5741,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2386 112),Z6710,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3352,(R (R (R Z7512 u34 34) u89 89) u98 98),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z258,Z3651,(R (R Z7734 u34 34) u98 98),Z258⟩,⟨(R u85 Z1072 85),Z5059,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R (R Z1976 u98 98) u118 118),Z6140,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R u50 Z2752 50),Z7087,(R u50 Z2752 50),(R u50 Z2752 50)⟩⟩,⟨⟨Z400,Z3871,Z400,Z400⟩,⟨Z1310,Z5236,Z1310,Z1310⟩,⟨(R Z2157 u34 34),Z6340,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z3018,(R (R (R Z7250 u34 34) u74 74) u98 98),Z3018,Z3018⟩⟩,⟨⟨Z634,Z4756,Z634,Z634⟩,⟨Z1479,Z5565,Z1479,Z1479⟩,⟨Z2295,(R (R Z6558 u34 34) u98 98),Z2295,Z2295⟩,⟨Z3207,Z7367,Z3207,Z3207⟩⟩,⟨⟨Z773,Z4968,Z773,Z773⟩,⟨(R u96 Z1646 96),Z5813,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2428 112),(R (R Z6783 u34 34) u98 98),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3427,Z7532,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3467,(R (R Z7588 u34 34) u98 98),(R u1 Z41 1)⟩,⟨(R Z904 u17 17),Z4992,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5855,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2472 112),(R (R Z6891 u34 34) u98 98),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z290,Z3716,(R (R (R Z7762 u34 34) u98 98) u118 118),Z290⟩,⟨Z1148,Z5104,Z1148,Z1148⟩,⟨Z2024,(R (R (R Z6196 u34 34) u74 74) u98 98),Z2024,Z2024⟩,⟨(R Z2834 u115 115),(R (R Z7129 u34 34) u98 98),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨(R Z484 u9 9),Z4084,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1373,Z5280,Z1373,Z1373⟩,⟨Z2208,Z6414,Z2208,Z2208⟩,⟨Z3075,(R Z7276 u74 74),Z3075,Z3075⟩⟩,⟨⟨Z665,Z4905,Z665,Z665⟩,⟨(R u32 Z1532 32),Z5679,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2334,Z6602,Z2334,Z2334⟩,⟨Z3262,(R Z7418 u118 118),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3533,Z7617,(R Z164 u3 3)⟩,⟨Z967,Z5012,Z967,Z967⟩,⟨(R u116 Z1863 116),(R Z5964 u74 74),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u113 Z2516 113),Z6970,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3823,(R Z7798 u118 118),(R (R Z322 u3 3) u5 5)⟩,⟨Z1191,Z5142,Z1191,Z1191⟩,⟨(R u112 Z2058 112),(R Z6252 u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2933 113),(R (R (R Z7178 u34 34) u74 74) u98 98),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z550,Z4424,Z550,Z550⟩,⟨(R Z1408 u89 89),Z5368,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2235,(R (R (R Z6494 u34 34) u89 89) u98 98),Z2235,Z2235⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z7310 u34 34) u98 98),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R Z718 u74 74),Z4929,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u32 Z1574 32),Z5706,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2351 48),(R Z6676 u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3324,Z7460,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3613,(R Z7708 u89 89),(R Z192 u67 67)⟩,⟨(R u116 Z1024 116),Z5034,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1923,(R Z6084 u118 118),Z1923,Z1923⟩,⟨(R u113 Z2718 113),(R Z7049 u74 74),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z365,Z3857,Z365,Z365⟩,⟨(R u96 Z1241 96),Z5192,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2112,Z6292,Z2112,Z2112⟩,⟨Z2984,(R Z7212 u74 74),Z2984,Z2984⟩⟩,⟨⟨Z600,Z4644,Z600,Z600⟩,⟨(R u96 Z1444 96),Z5508,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2260 48),(R (R Z6538 u34 34) u98 98),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3164,(R Z7351 u89 89),Z3164,Z3164⟩⟩,⟨⟨Z749,Z4946,Z749,Z749⟩,⟨(R u96 Z1606 96),Z5745,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2390 112),Z6729,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3385,(R Z7518 u89 89),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z263,Z3665,(R (R Z7739 u34 34) u98 98),Z263⟩,⟨(R u85 (R Z1089 u81 81) 85),Z5063,(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨Z1990,Z6154,Z1990,Z1990⟩,⟨Z2796,Z7092,Z2796,Z2796⟩⟩,⟨⟨Z405,Z3875,Z405,Z405⟩,⟨Z1316,Z5247,Z1316,Z1316⟩,⟨(R Z2162 u34 34),(R (R Z6362 u34 34) u98 98),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3026,(R (R (R Z7255 u34 34) u74 74) u98 98),Z3026,Z3026⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4773,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R Z1490 u21 21),Z5583,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2308,(R (R Z6564 u34 34) u98 98),Z2308,Z2308⟩,⟨Z3222,(R Z7388 u118 118),Z3222,Z3222⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4972,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1650 96),Z5823,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2432 112),Z6805,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3434,Z7539,Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3445,Z7549,(R u65 Z21 65)⟩,⟨(R u112 (R u96 Z819 96) 112),Z4978,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1655 96),Z5828,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2437 112),Z6817,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R Z270 u5 5),Z3675,(R (R Z7745 u34 34) u98 98),(R Z270 u5 5)⟩,⟨Z1095,Z5068,Z1095,Z1095⟩,⟨Z2009,Z6164,Z2009,Z2009⟩,⟨(R Z2812 u51 51),Z7099,(R Z2812 u51 51),(R Z2812 u51 51)⟩⟩,⟨⟨Z471,Z3880,Z471,Z471⟩,⟨Z1333,Z5258,Z1333,Z1333⟩,⟨(R (R Z2186 u74 74) u98 98),Z6392,(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨Z3037,(R Z7262 u74 74),Z3037,Z3037⟩⟩,⟨⟨Z650,Z4843,Z650,Z650⟩,⟨(R u85 Z1507 85),Z5618,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2314,Z6572,Z2314,Z2314⟩,⟨Z3233,Z7398,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3501,(R (R Z7594 u34 34) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R Z930 u81 81),Z4997,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5864,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2477 112),(R Z6915 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z295,Z3758,(R (R Z7767 u34 34) u98 98),Z295⟩,⟨(R u85 Z1175 85),Z5125,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2029,(R (R Z6216 u74 74) u118 118),Z2029,Z2029⟩,⟨Z2840,(R (R Z7135 u34 34) u98 98),Z2840,Z2840⟩⟩,⟨⟨Z531,Z4124,Z531,Z531⟩,⟨Z1380,Z5291,Z1380,Z1380⟩,⟨Z2223,Z6424,Z2223,Z2223⟩,⟨(R u116 Z3086 116),(R (R Z7286 u74 74) u118 118),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z670,Z4911,Z670,Z670⟩,⟨(R u96 Z1547 96),Z5685,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2340,Z6616,Z2340,Z2340⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7444 u34 34) u98 98),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z181,Z3559,(R (R (R Z7690 u34 34) u89 89) u98 98),Z181⟩,⟨Z990,Z5017,Z990,Z990⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6020,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R (R Z6993 u34 34) u98 98),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨Z346,Z3828,Z7813,Z346⟩,⟨(R u32 Z1210 32),Z5147,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2070 112),Z6264,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2958,(R Z7187 u74 74),Z2958,Z2958⟩⟩,⟨⟨(R Z560 u67 67),Z4464,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1413,Z5414,Z1413,Z1413⟩,⟨Z2240,(R Z6508 u89 89),Z2240,Z2240⟩,⟨Z3147,(R (R Z7322 u34 34) u98 98),Z3147,Z3147⟩⟩,⟨⟨Z735,Z4934,Z735,Z735⟩,⟨(R u32 Z1579 32),Z5724,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2362 48),(R Z6688 u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3331,(R (R Z7491 u34 34) u98 98),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3618,(R Z7717 u89 89),(R u65 Z231 65)⟩,⟨(R u116 Z1030 116),Z5046,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1954,Z6112,Z1954,Z1954⟩,⟨(R u113 (R u85 Z2726 85) 113),(R (R Z7058 u34 34) u98 98),(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩⟩,⟨⟨Z379,Z3862,Z379,Z379⟩,⟨Z1250,Z5203,Z1250,Z1250⟩,⟨Z2130,Z6314,Z2130,Z2130⟩,⟨(R Z2996 u114 114),(R (R Z7239 u74 74) u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R Z614 u74 74),Z4696,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1452 96),Z5541,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2275 112),(R (R (R Z6550 u34 34) u98 98) u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3179,(R (R (R Z7357 u34 34) u98 98) u118 118),Z3179,Z3179⟩⟩,⟨⟨Z765,Z4951,Z765,Z765⟩,⟨(R u32 Z1629 32),Z5788,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2405 48),(R Z6755 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3395,(R (R Z7524 u34 34) u98 98),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3451,(R Z7560 u118 118),(R u65 Z32 65)⟩,⟨Z894,Z4984,Z894,Z894⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5833,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2461 48),(R (R Z6841 u34 34) u98 98),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z282,Z3701,(R (R Z7750 u34 34) u98 98),Z282⟩,⟨(R u85 Z1124 85),Z5072,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2015,(R Z6174 u74 74),Z2015,Z2015⟩,⟨Z2817,(R Z7119 u89 89),Z2817,Z2817⟩⟩,⟨⟨Z475,Z3885,Z475,Z475⟩,⟨(R Z1355 u89 89),Z5262,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2193,Z6400,Z2193,Z2193⟩,⟨(R Z3047 u115 115),(R (R Z7267 u74 74) u118 118),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z654,Z4875,Z654,Z654⟩,⟨Z1519,Z5636,Z1519,Z1519⟩,⟨Z2327,Z6586,Z2327,Z2327⟩,⟨Z3248,Z7404,Z3248,Z3248⟩⟩⟩,⟨⟨⟨Z154,Z3510,Z7598,Z154⟩,⟨(R (R Z934 u81 81) u114 114),Z5002,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1827,Z5871,Z1827,Z1827⟩,⟨(R u112 Z2481 112),Z6939,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z299,Z3762,Z7775,Z299⟩,⟨Z1181,Z5132,Z1181,Z1181⟩,⟨(R u48 Z2039 48),(R Z6228 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u116 Z2872 116),Z7155,(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4204,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1395,Z5304,Z1395,Z1395⟩,⟨Z2227,Z6436,Z2227,Z2227⟩,⟨Z3101,(R Z7290 u74 74),Z3101,Z3101⟩⟩,⟨⟨Z693,Z4922,Z693,Z693⟩,⟨(R u96 Z1557 96),Z5696,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2344,(R Z6636 u118 118),Z2344,Z2344⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7449 u34 34) u98 98),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z185,Z3566,(R (R (R Z7695 u34 34) u89 89) u98 98),Z185⟩,⟨(R Z1015 u52 52),Z5021,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1900,(R Z6036 u74 74),Z1900,Z1900⟩,⟨(R u116 Z2673 116),(R (R Z6998 u34 34) u98 98),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨(R Z351 u67 67),Z3832,(R Z7846 u118 118),(R Z351 u67 67)⟩,⟨(R u32 Z1219 32),Z5167,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2076 112),(R Z6276 u118 118),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2962,(R Z7198 u74 74),Z2962,Z2962⟩⟩,⟨⟨Z565,Z4512,Z565,Z565⟩,⟨(R u32 Z1424 32),Z5459,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2247 48),(R Z6524 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3153,Z7328,Z3153,Z3153⟩⟩,⟨⟨Z739,Z4939,Z739,Z739⟩,⟨(R u96 Z1599 96),Z5731,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2377 112),Z6700,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3339,Z7497,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3645,(R Z7728 u89 89),(R u65 Z238 65)⟩,⟨Z1036,Z5056,Z1036,Z1036⟩,⟨(R (R Z1973 u98 98) u118 118),Z6134,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨Z2749,Z7082,Z2749,Z2749⟩⟩,⟨⟨Z386,Z3868,Z386,Z386⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5225,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2135,(R Z6332 u118 118),Z2135,Z2135⟩,⟨Z3005,(R (R Z7247 u74 74) u89 89),Z3005,Z3005⟩⟩,⟨⟨Z621,Z4732,Z621,Z621⟩,⟨Z1463,Z5561,Z1463,Z1463⟩,⟨(R u112 Z2285 112),(R (R Z6555 u34 34) u98 98),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3190,(R (R Z7361 u34 34) u98 98),Z3190,Z3190⟩⟩,⟨⟨Z770,Z4960,Z770,Z770⟩,⟨(R u96 Z1643 96),Z5809,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2409 48),Z6765,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3417,(R (R Z7529 u34 34) u98 98),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3460,Z7565,(R u1 Z37 1)⟩,⟨(R u50 Z899 50),Z4989,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨Z1770,Z5845,Z1770,Z1770⟩,⟨(R u48 Z2466 48),(R (R Z6846 u34 34) u98 98),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z287,Z3708,(R (R (R Z7759 u34 34) u98 98) u118 118),Z287⟩,⟨Z1133,Z5097,Z1133,Z1133⟩,⟨Z2021,(R (R Z6192 u74 74) u89 89),Z2021,Z2021⟩,⟨Z2827,(R Z7124 u89 89),Z2827,Z2827⟩⟩,⟨⟨(R Z480 u9 9),Z4068,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R Z1359 u74 74),Z5266,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2204,(R (R Z6410 u34 34) u98 98),Z2204,Z2204⟩,⟨Z3052,(R Z7271 u74 74),Z3052,Z3052⟩⟩,⟨⟨Z659,Z4900,Z659,Z659⟩,⟨(R u32 Z1523 32),Z5652,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2331,Z6596,Z2331,Z2331⟩,⟨Z3258,(R (R Z7413 u34 34) u98 98),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z161,Z3528,Z7608,Z161⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5009,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u116 Z1852 116),(R Z5934 u118 118),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u112 Z2485 112),Z6958,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z310,Z3820,(R Z7790 u118 118),Z310⟩,⟨(R u85 Z1188 85),Z5139,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u48 Z2047 48),Z6242,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2924 113),(R Z7166 u118 118),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z544,Z4296,Z544,Z544⟩,⟨Z1405,Z5312,Z1405,Z1405⟩,⟨Z2232,Z6444,Z2232,Z2232⟩,⟨Z3115,Z7304,Z3115,Z3115⟩⟩,⟨⟨Z705,Z4926,Z705,Z705⟩,⟨(R u96 Z1561 96),Z5702,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2348,Z6646,Z2348,Z2348⟩,⟨Z3321,Z7453,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3589,(R Z7701 u89 89),(R Z189 u67 67)⟩,⟨(R u116 Z1019 116),Z5030,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1919,Z6050,Z1919,Z1919⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R (R Z7042 u74 74) u89 89),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩⟩,⟨⟨Z356,Z3854,Z356,Z356⟩,⟨(R u96 Z1235 96),Z5185,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6286,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z2969 u57 57),(R Z7207 u74 74),(R Z2969 u57 57),(R Z2969 u57 57)⟩⟩,⟨⟨Z590,Z4620,Z590,Z590⟩,⟨(R u32 Z1431 32),Z5499,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2254 48),(R (R Z6534 u34 34) u98 98),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3157,(R Z7345 u89 89),Z3157,Z3157⟩⟩,⟨⟨Z746,Z4943,Z746,Z746⟩,⟨(R u96 Z1603 96),Z5742,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2387 112),Z6712,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3372,(R Z7513 u89 89),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z260,Z3652,(R (R (R Z7736 u34 34) u98 98) u118 118),Z260⟩,⟨(R u85 Z1077 85),Z5060,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1977,Z6144,Z1977,Z1977⟩,⟨Z2754,Z7088,Z2754,Z2754⟩⟩,⟨⟨Z401,Z3872,Z401,Z401⟩,⟨Z1312,Z5240,Z1312,Z1312⟩,⟨(R Z2158 u34 34),Z6344,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R (R (R Z7252 u34 34) u74 74) u98 98) u118 118),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4757,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1482,Z5576,Z1482,Z1482⟩,⟨Z2303,(R (R Z6559 u34 34) u98 98),Z2303,Z2303⟩,⟨(R Z3208 u118 118),Z7368,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z774,Z4969,Z774,Z774⟩,⟨(R u96 Z1647 96),Z5814,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2429 112),Z6793,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3428,(R Z7534 u118 118),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3488,(R (R Z7589 u34 34) u98 98),(R u1 Z43 1)⟩,⟨Z920,Z4993,Z920,Z920⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5856,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2473 112),(R Z6903 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z291,Z3719,(R (R Z7763 u34 34) u98 98),Z291⟩,⟨Z1154,Z5110,Z1154,Z1154⟩,⟨Z2025,(R Z6198 u74 74),Z2025,Z2025⟩,⟨(R Z2835 u115 115),(R (R Z7130 u34 34) u98 98),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z512,Z4092,Z512,Z512⟩,⟨Z1374,Z5283,Z1374,Z1374⟩,⟨Z2209,Z6416,Z2209,Z2209⟩,⟨(R Z3077 u52 52),(R Z7277 u74 74),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z666,Z4907,Z666,Z666⟩,⟨(R u32 Z1533 32),Z5681,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2335,Z6604,Z2335,Z2335⟩,⟨Z3264,Z7422,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3536,(R Z7626 u118 118),(R Z165 u3 3)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5013,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u116 Z1864 116),(R (R Z5990 u34 34) u98 98),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u113 Z2518 113),(R (R (R Z6982 u34 34) u89 89) u98 98),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3824,(R Z7808 u118 118),(R (R Z323 u3 3) u5 5)⟩,⟨Z1193,Z5143,Z1193,Z1193⟩,⟨(R u112 Z2061 112),(R (R Z6254 u34 34) u98 98),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2936 113),(R Z7179 u74 74),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z551,Z4444,Z551,Z551⟩,⟨(R Z1409 u89 89),Z5376,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2236,(R (R (R Z6496 u34 34) u89 89) u98 98),Z2236,Z2236⟩,⟨(R (R Z3130 u53 53) u57 57),Z7312,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z720 u74 74),Z4930,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1575 32),Z5707,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2352 48),(R Z6678 u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3325,Z7471,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3614,(R (R Z7713 u89 89) u118 118),(R u65 Z221 65)⟩,⟨(R u116 Z1025 116),Z5035,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1924,Z6096,Z1924,Z1924⟩,⟨(R u113 Z2719 113),(R Z7050 u74 74),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z372,Z3858,Z372,Z372⟩,⟨(R u96 Z1242 96),Z5195,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2113,Z6294,Z2113,Z2113⟩,⟨Z2985,(R Z7213 u74 74),Z2985,Z2985⟩⟩,⟨⟨Z601,Z4648,Z601,Z601⟩,⟨(R u96 Z1445 96),Z5513,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2261 48),(R (R Z6540 u34 34) u98 98),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3166,(R Z7352 u89 89),Z3166,Z3166⟩⟩,⟨⟨Z761,Z4947,Z761,Z761⟩,⟨(R u96 Z1607 96),Z5746,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2401,(R Z6731 u74 74),Z2401,Z2401⟩,⟨Z3388,(R Z7520 u89 89),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z265,Z3666,(R (R Z7740 u34 34) u98 98),Z265⟩,⟨(R u85 (R Z1090 u81 81) 85),Z5064,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨Z1993,Z6156,Z1993,Z1993⟩,⟨Z2797,Z7093,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z443 65),Z3876,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1317,Z5252,Z1317,Z1317⟩,⟨Z2165,(R (R Z6364 u34 34) u98 98),Z2165,Z2165⟩,⟨Z3028,(R (R (R Z7256 u34 34) u74 74) u98 98),Z3028,Z3028⟩⟩,⟨⟨Z645,Z4779,Z645,Z645⟩,⟨(R u85 Z1500 85),Z5586,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2310,(R (R Z6565 u34 34) u98 98),Z2310,Z2310⟩,⟨Z3224,(R Z7391 u118 118),Z3224,Z3224⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4973,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1651 96),Z5824,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2433 112),(R (R Z6808 u34 34) u98 98),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3436,Z7542,Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3446,Z7550,(R u65 Z23 65)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4979,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1656 96),Z5829,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2456 48),(R (R (R Z6829 u34 34) u89 89) u98 98),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R Z272 u5 5),Z3677,(R (R Z7746 u34 34) u98 98),(R Z272 u5 5)⟩,⟨Z1114,Z5069,Z1114,Z1114⟩,⟨Z2010,Z6166,Z2010,Z2010⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7102 u118 118),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z472,Z3881,Z472,Z472⟩,⟨Z1348,Z5259,Z1348,Z1348⟩,⟨(R (R Z2187 u74 74) u98 98),Z6394,(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨Z3041,(R Z7263 u74 74),Z3041,Z3041⟩⟩,⟨⟨Z651,Z4848,Z651,Z651⟩,⟨Z1508,Z5624,Z1508,Z1508⟩,⟨Z2315,Z6574,Z2315,Z2315⟩,⟨Z3234,(R Z7400 u89 89),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z141,Z3503,(R (R Z7595 u34 34) u98 98),Z141⟩,⟨(R (R Z931 u81 81) u114 114),Z4999,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5865,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2478 112),Z6919,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z296,Z3759,(R (R Z7768 u34 34) u98 98),Z296⟩,⟨(R u85 Z1177 85),Z5126,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u48 Z2032 48),(R Z6222 u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2843,(R (R Z7136 u34 34) u98 98),Z2843,Z2843⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4148,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1383,Z5293,Z1383,Z1383⟩,⟨Z2224,(R Z6430 u118 118),Z2224,Z2224⟩,⟨(R u116 Z3087 116),(R Z7287 u74 74),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z671,Z4913,Z671,Z671⟩,⟨(R u96 Z1548 96),Z5692,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2341,Z6618,Z2341,Z2341⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7445 u34 34) u98 98),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z182,Z3560,(R (R (R (R Z7692 u34 34) u89 89) u98 98) u118 118),Z182⟩,⟨Z992,Z5018,Z992,Z992⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6024,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R (R u50 (R Z2548 u34 34) 50) u52 52),(R (R Z6994 u34 34) u98 98),(R (R u50 (R Z2548 u34 34) 50) u52 52),(R (R u50 (R Z2548 u34 34) 50) u52 52)⟩⟩,⟨⟨(R Z347 u67 67),Z3829,(R Z7826 u118 118),(R Z347 u67 67)⟩,⟨(R u32 Z1215 32),Z5152,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2071 112),Z6266,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2959,(R (R (R Z7192 u34 34) u74 74) u98 98),Z2959,Z2959⟩⟩,⟨⟨(R Z562 u67 67),Z4468,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1414 32),Z5417,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2241,(R (R Z6514 u89 89) u118 118),Z2241,Z2241⟩,⟨Z3150,Z7323,Z3150,Z3150⟩⟩,⟨⟨Z736,Z4935,Z736,Z736⟩,⟨(R u32 Z1580 32),Z5726,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2364 48),Z6692,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3333,Z7492,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z3619,(R (R Z7724 u89 89) u118 118),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u116 Z1031 116),Z5049,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1959,Z6120,Z1959,Z1959⟩,⟨(R u50 Z2745 50),Z7065,(R u50 Z2745 50),(R u50 Z2745 50)⟩⟩,⟨⟨Z380,Z3863,Z380,Z380⟩,⟨Z1255,Z5211,Z1255,Z1255⟩,⟨Z2131,Z6316,Z2131,Z2131⟩,⟨(R Z2997 u114 114),(R (R Z7240 u74 74) u89 89),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z616,Z4704,Z616,Z616⟩,⟨(R u96 Z1456 96),Z5554,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2279 112),(R (R (R Z6551 u34 34) u98 98) u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3181,(R (R Z7358 u34 34) u98 98),Z3181,Z3181⟩⟩,⟨⟨Z766,Z4952,Z766,Z766⟩,⟨(R u32 Z1635 32),Z5794,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2406 48),(R Z6757 u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3397,(R (R (R Z7526 u34 34) u98 98) u118 118),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3452,Z7561,(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R u50 Z896 50),Z4985,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5834,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2462 48),(R (R (R Z6843 u34 34) u98 98) u118 118),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z284,Z3703,(R (R Z7751 u34 34) u98 98),Z284⟩,⟨(R u85 Z1126 85),Z5077,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2016,(R Z6176 u74 74),Z2016,Z2016⟩,⟨Z2821,(R Z7120 u89 89),Z2821,Z2821⟩⟩,⟨⟨Z476,Z3886,Z476,Z476⟩,⟨(R (R Z1356 u74 74) u89 89),Z5263,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2197,(R Z6406 u89 89),Z2197,Z2197⟩,⟨(R Z3049 u115 115),(R Z7268 u74 74),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z656,Z4878,Z656,Z656⟩,⟨(R u32 Z1520 32),Z5645,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2328,Z6588,Z2328,Z2328⟩,⟨Z3250,Z7407,Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z155,Z3512,Z7601,Z155⟩,⟨Z936,Z5004,Z936,Z936⟩,⟨(R (R Z1844 u34 34) u52 52),Z5872,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u112 Z2482 112),Z6946,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z300,Z3763,(R Z7777 u118 118),Z300⟩,⟨(R u85 Z1185 85),Z5133,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u48 Z2041 48),(R Z6230 u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u116 Z2873 116),(R Z7163 u118 118),(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨Z539,Z4212,Z539,Z539⟩,⟨Z1396,Z5305,Z1396,Z1396⟩,⟨Z2229,Z6438,Z2229,Z2229⟩,⟨Z3105,(R Z7292 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z694,Z4923,Z694,Z694⟩,⟨(R u96 Z1558 96),Z5697,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2345,Z6640,Z2345,Z2345⟩,⟨Z3317,(R (R Z7450 u34 34) u98 98),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z186,Z3572,(R (R (R Z7696 u34 34) u89 89) u98 98),Z186⟩,⟨Z1016,Z5024,Z1016,Z1016⟩,⟨Z1901,Z6040,Z1901,Z1901⟩,⟨(R u116 Z2674 116),(R (R Z6999 u34 34) u98 98),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R Z352 u67 67),Z3849,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1221 32),Z5178,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2083,Z6280,Z2083,Z2083⟩,⟨(R u50 Z2964 50),(R Z7202 u74 74),(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z567,Z4536,Z567,Z567⟩,⟨(R u32 Z1425 32),Z5476,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2248 48),(R Z6526 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3154,Z7330,Z3154,Z3154⟩⟩,⟨⟨Z740,Z4940,Z740,Z740⟩,⟨(R u96 Z1600 96),Z5733,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2378 112),Z6702,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3341,Z7499,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z3647,(R Z7729 u89 89),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u85 Z1070 85),Z5057,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1974 u118 118),Z6136,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2750,(R Z7084 u89 89),Z2750,Z2750⟩⟩,⟨⟨Z391,Z3869,Z391,Z391⟩,⟨Z1307,Z5230,Z1307,Z1307⟩,⟨Z2136,Z6336,Z2136,Z2136⟩,⟨Z3006,(R (R (R Z7248 u34 34) u74 74) u98 98),Z3006,Z3006⟩⟩,⟨⟨Z622,Z4739,Z622,Z622⟩,⟨Z1466,Z5563,Z1466,Z1466⟩,⟨(R u112 Z2286 112),(R (R Z6556 u34 34) u98 98),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3194,(R Z7365 u118 118),Z3194,Z3194⟩⟩,⟨⟨Z771,Z4966,Z771,Z771⟩,⟨(R u96 Z1644 96),Z5810,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2410 48),(R Z6768 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3424,(R (R Z7530 u34 34) u98 98),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3462,Z7566,(R u1 Z38 1)⟩,⟨(R u50 Z901 50),Z4990,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5849,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2467 48),(R (R Z6847 u34 34) u98 98),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z288,Z3710,(R (R (R Z7760 u34 34) u98 98) u118 118),Z288⟩,⟨Z1138,Z5101,Z1138,Z1138⟩,⟨Z2022,(R (R (R Z6194 u34 34) u74 74) u98 98),Z2022,Z2022⟩,⟨Z2829,(R Z7125 u89 89),Z2829,Z2829⟩⟩,⟨⟨(R Z481 u9 9),Z4072,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨Z1360,Z5267,Z1360,Z1360⟩,⟨Z2205,(R (R Z6411 u34 34) u98 98),Z2205,Z2205⟩,⟨Z3055,(R (R Z7273 u74 74) u118 118),Z3055,Z3055⟩⟩,⟨⟨Z660,Z4903,Z660,Z660⟩,⟨(R u32 Z1530 32),Z5658,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2332,Z6598,Z2332,Z2332⟩,⟨Z3260,Z7415,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3530,Z7611,(R Z162 u3 3)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5010,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1853,Z5951,Z1853,Z1853⟩,⟨(R u112 Z2487 112),(R (R Z6961 u34 34) u98 98),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z320,Z3821,Z7795,Z320⟩,⟨(R u85 Z1189 85),Z5140,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u48 Z2048 48),Z6244,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2927 113),Z7170,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z545,Z4352,Z545,Z545⟩,⟨Z1406,Z5353,Z1406,Z1406⟩,⟨Z2233,Z6446,Z2233,Z2233⟩,⟨Z3121,Z7307,Z3121,Z3121⟩⟩,⟨⟨Z706,Z4927,Z706,Z706⟩,⟨Z1572,Z5704,Z1572,Z1572⟩,⟨(R u48 Z2349 48),Z6648,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3322,Z7454,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3595,(R Z7702 u89 89),(R Z190 u67 67)⟩,⟨(R u116 Z1022 116),Z5031,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1920,(R (R Z6062 u34 34) u98 98),Z1920,Z1920⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R (R (R Z7043 u34 34) u74 74) u98 98),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩⟩,⟨⟨Z359,Z3855,Z359,Z359⟩,⟨(R u96 Z1236 96),Z5186,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6288,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2978,(R (R Z7210 u74 74) u118 118),Z2978,Z2978⟩⟩,⟨⟨Z591,Z4628,Z591,Z591⟩,⟨(R u32 Z1432 32),Z5501,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2255 48),(R (R Z6536 u34 34) u98 98),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3158,(R Z7346 u89 89),Z3158,Z3158⟩⟩,⟨⟨Z747,Z4944,Z747,Z747⟩,⟨(R u96 Z1604 96),Z5743,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2388 112),Z6718,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3375,(R Z7514 u89 89),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z261,Z3660,(R (R Z7737 u34 34) u98 98),Z261⟩,⟨(R u85 Z1083 85),Z5061,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1978,(R Z6150 u118 118),Z1978,Z1978⟩,⟨Z2787,(R Z7090 u118 118),Z2787,Z2787⟩⟩,⟨⟨Z403,Z3873,Z403,Z403⟩,⟨Z1313,Z5241,Z1313,Z1313⟩,⟨Z2159,Z6348,Z2159,Z2159⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R (R Z7253 u34 34) u74 74) u98 98),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4763,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1485,Z5577,Z1485,Z1485⟩,⟨Z2305,(R (R Z6560 u34 34) u98 98),Z2305,Z2305⟩,⟨(R Z3210 u118 118),Z7375,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z775,Z4970,Z775,Z775⟩,⟨(R u96 Z1648 96),Z5815,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2430 112),(R (R Z6796 u34 34) u98 98),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3430,Z7536,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3495,(R (R Z7590 u34 34) u98 98),(R u65 Z62 65)⟩,⟨Z921,Z4994,Z921,Z921⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5857,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2474 112),(R Z6904 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z292,Z3724,(R (R Z7764 u34 34) u98 98),Z292⟩,⟨Z1165,Z5116,Z1165,Z1165⟩,⟨Z2026,(R Z6202 u74 74),Z2026,Z2026⟩,⟨(R Z2836 u115 115),(R (R (R Z7132 u34 34) u98 98) u118 118),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z518,Z4096,Z518,Z518⟩,⟨Z1375,Z5284,Z1375,Z1375⟩,⟨Z2212,Z6418,Z2212,Z2212⟩,⟨(R Z3078 u52 52),(R (R Z7283 u74 74) u118 118),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z667,Z4908,Z667,Z667⟩,⟨(R u32 Z1534 32),Z5682,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2336,(R Z6612 u118 118),Z2336,Z2336⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7434 u34 34) u89 89) u98 98),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z178,Z3553,Z7629,Z178⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5014,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R Z1866 u98 98),Z6002,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R Z6983 u89 89),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3825,(R Z7809 u118 118),(R (R Z326 u3 3) u5 5)⟩,⟨Z1194,Z5144,Z1194,Z1194⟩,⟨(R u112 Z2064 112),(R (R Z6256 u34 34) u98 98),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2942 u89 89),(R Z7180 u74 74),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z554,Z4448,Z554,Z554⟩,⟨(R Z1410 u89 89),Z5380,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2237,(R Z6498 u89 89),Z2237,Z2237⟩,⟨(R (R Z3131 u53 53) u57 57),Z7313,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z721,Z4931,Z721,Z721⟩,⟨(R u32 Z1576 32),Z5712,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2359 48),(R Z6680 u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3326,Z7472,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3615,(R Z7714 u89 89),(R u65 Z225 65)⟩,⟨Z1027,Z5036,Z1027,Z1027⟩,⟨Z1934,Z6100,Z1934,Z1934⟩,⟨(R u113 (R u85 Z2720 85) 113),(R Z7051 u74 74),(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩⟩,⟨⟨Z375,Z3859,Z375,Z375⟩,⟨(R u96 Z1244 96),Z5196,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2121,Z6298,Z2121,Z2121⟩,⟨Z2988,(R Z7214 u74 74),Z2988,Z2988⟩⟩,⟨⟨Z611,Z4652,Z611,Z611⟩,⟨(R u96 Z1446 96),Z5524,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2269 112),(R (R Z6542 u34 34) u98 98),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3167,(R (R Z7353 u34 34) u98 98),Z3167,Z3167⟩⟩,⟨⟨Z762,Z4948,Z762,Z762⟩,⟨(R u96 Z1608 96),Z5749,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2402 48),Z6734,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3392,(R Z7521 u89 89),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z267,Z3668,(R (R Z7741 u34 34) u98 98),Z267⟩,⟨(R u85 (R Z1091 u81 81) 85),Z5065,(R u85 (R Z1091 u81 81) 85),(R u85 (R Z1091 u81 81) 85)⟩,⟨Z1996,Z6158,Z1996,Z1996⟩,⟨Z2807,Z7094,Z2807,Z2807⟩⟩,⟨⟨(R u65 Z447 65),Z3877,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1327,Z5253,Z1327,Z1327⟩,⟨Z2168,Z6368,Z2168,Z2168⟩,⟨Z3031,(R Z7257 u74 74),Z3031,Z3031⟩⟩,⟨⟨Z646,Z4821,Z646,Z646⟩,⟨(R u85 Z1501 85),Z5592,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2311,(R (R Z6566 u34 34) u98 98),Z2311,Z2311⟩,⟨Z3225,Z7392,Z3225,Z3225⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4974,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1652 96),Z5825,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2434 112),(R Z6813 u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3437,Z7544,Z3437,Z3437⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35016 ok35016)
