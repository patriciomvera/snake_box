import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s12722 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 111058593857586) (lf 2113540) (lf 2113540)) (lf 1646729) (lf 3473729) (lf 137449758998598)) (node (lf 46732801122309) (lf 14497276114) (lf 6346391609265000529936) (lf 909804095509004300)) (node (lf 161631833538599) (lf 1810649) (lf 8043591150937750011934) (lf 16375513108)) (node (lf 12416622745) (lf 69827243729007) (lf 141296640294924) (lf 134151425392676))) (node (node (lf 40133852274697) (lf 14027432139) (lf 3391821) (lf 74768267247624)) (node (lf 1269787) (lf 50033349713947) (lf 9371648634557661675544) (lf 909805195020632078)) (node (lf 1433647) (lf 136355549610152) (lf 9371927861033094037534) (lf 90162503909398)) (node (lf 8389107771) (lf 3227907) (lf 88521021014038) (lf 16375513126))) (node (node (lf 42334217805837) (lf 7583965257) (lf 3408241) (lf 9002749773083725561864)) (node (lf 33537051025421) (lf 8389369947) (lf 9371657643955939688476) (lf 78072708431886)) (node (lf 168229171806259) (lf 139104933028053) (lf 9371765743541136310324) (lf 901142)) (node (lf 9371806279240076607646) (lf 3490065) (lf 1318950) (lf 13556596786))) (node (node (lf 7600842271574581174406) (lf 119861130453138) (lf 3219847) (lf 74771488718856)) (node (lf 270353) (lf 14967070935) (lf 8043681221830785957916) (lf 1098968476816801812)) (node (lf 30239992635415) (lf 69827377979451) (lf 9150566947541339553850) (lf 115459056353306)) (node (lf 2105521) (lf 3309863) (lf 2105454) (lf 13556957258)))) (node (node (node (node (lf 9799024774) (lf 111058056986694) (lf 9799024774) (lf 9799024774)) (lf 181424653697099) (lf 3211591) (lf 115459526410322)) (node (lf 47832447000599) (lf 8120901717) (lf 8043492064049366286352) (lf 738667308058443788)) (node (lf 26940786663433) (lf 1777825) (lf 7527109338470707314718) (lf 7382384660)) (node (lf 67623924949019) (lf 140754602934462) (lf 88520216068110) (lf 90167335862308))) (node (node (lf 900812294652502150) (lf 14832738445) (lf 3277139) (lf 74770146295816)) (node (lf 50031738740763) (lf 138003542139083) (lf 7527046284777389129752) (lf 9529868302)) (node (lf 3288719401) (lf 69826572574767) (lf 8043618180232095678508) (lf 1098968476816801814)) (node (lf 8389107741) (lf 3318163) (lf 17247387670) (lf 115454224416806))) (node (node (lf 918828891648401546) (lf 14027448521) (lf 3506545) (lf 74771488620552)) (node (lf 1302559) (lf 8389369933) (lf 6862972507520915324956) (lf 3355623444)) (node (lf 64324987412517) (lf 138555110105268) (lf 9297996782744185028662) (lf 111055640870934)) (node (lf 1564857) (lf 3211543) (lf 17247879206) (lf 16375513138))) (node (node (lf 82209907429036952849055752) (lf 14564368595) (lf 3473789) (lf 74774039019528)) (node (lf 1319057) (lf 17114587351) (lf 9150566931048665137180) (lf 4697931796)) (node (lf 12752191671) (lf 139654890217658) (lf 88519813005320) (lf 90163309232164)) (node (lf 1671368) (lf 3391789) (lf 2105462) (lf 137453047332946)))) (node (node (node (node (lf 1409392645) (lf 945866980341727306) (lf 1409392645) (lf 1409392645)) (lf 119860593524939) (lf 3342663) (lf 137449758998646)) (node (lf 1252047979033116695) (lf 8120901657) (lf 7896125277042280857616) (lf 115458116829196)) (node (lf 12416524453) (lf 958573) (lf 9150422816960100646942) (lf 137447141326868)) (node (lf 104466222637210) (lf 1056889) (lf 90170758299668) (lf 1125990074983956516))) (node (node (lf 13624254603) (lf 43435743043599) (lf 3318163) (lf 1125974681820758024)) (node (lf 6862900449933387776138) (lf 122610245001371) (lf 8043618169236979400728) (lf 9530359822)) (node (lf 7583703081) (lf 13577380161132323012656) (lf 9150404811357684154414) (lf 4697931798)) (node (lf 12684992669) (lf 3449251) (lf 10805788698) (lf 137447141326886))) (node (node (lf 43433863667727) (lf 1728595) (lf 3309943) (lf 9127215112)) (node (lf 52231030431771) (lf 14832853149) (lf 7896026204447548293148) (lf 84664945688596)) (node (lf 134702859460773) (lf 69827109511223) (lf 8855364996966898057270) (lf 945866977925742614)) (node (lf 1548473) (lf 3408153) (lf 2105394) (lf 14093533254))) (node (node (lf 7674638256168252833928) (lf 16443482325) (lf 3473791) (lf 1125974681821560840)) (node (lf 2751766533) (lf 761945) (lf 8043537107742221467678) (lf 134148203528212)) (node (lf 3825655833) (lf 68727732084845) (lf 1125988426656464904) (lf 1098968476816818212)) (node (lf 179225630408775) (lf 3309875) (lf 17247879218) (lf 16778215532)))) (node (node (node (lf 1122313) (lf 119860593516682) (lf 3244363) (lf 630578717978099720)) (node (lf 84628054252200188107194376) (lf 14564368537) (lf 7526974227183351070744) (lf 76973062275084)) (node (lf 103915460010125) (lf 16712081609) (lf 8043735266125826129950) (lf 7382859796)) (node (lf 137451571470490) (lf 2105593) (lf 10805411860) (lf 13556596774))) (node (node (lf 1155085) (lf 122609439694991) (lf 3539297) (lf 738665108229881864)) (node (lf 8043618172539877081226) (lf 138003407790235) (lf 7895918118056491204636) (lf 909805195020877838)) (node (lf 16174686353) (lf 8389599349) (lf 9150548926545760272430) (lf 409622)) (node (lf 4228341791) (lf 3211535) (lf 1098966830100152346) (lf 134148204101670))) (node (node (lf 113809185431687) (lf 120410819158163) (lf 3473785) (lf 9127690248)) (node (lf 1318945) (lf 16980353181) (lf 8855274910680699322396) (lf 90164651393044)) (node (lf 134152768102564) (lf 13872528070710125068344) (lf 9372080996614564446262) (lf 84665751093274)) (node (lf 1515697) (lf 3277083) (lf 14093533217) (lf 966726))) (node (node (lf 46731190542357) (lf 47834326425623) (lf 5829873768000938803216) (lf 738667307118788620)) (node (lf 12080971941) (lf 1827033) (lf 8043555122140730982430) (lf 13556596756)) (node (lf 8120639529) (lf 114852675792886373586534460) (lf 88520081850380) (lf 111061680865316)) (node (lf 1477229061658451976) (lf 3350935) (lf 10805411910) (lf 111055641034802))))) (node (node (node (node (node (lf 1138823) (lf 1126010965704917042) (lf 1138823) (lf 1138823)) (lf 14027399305) (lf 3506497) (lf 945866983227408458)) (node (lf 10182981059645284720644) (lf 14899937495) (lf 6862900443329807499280) (lf 84671790792716)) (node (lf 1384489) (lf 2105565) (lf 6863008537417445982238) (lf 966676)) (node (lf 16711622837) (lf 69826975227999) (lf 1098966829160628236) (lf 11006820388))) (node (node (lf 110512261243017) (lf 14832738507) (lf 3457357) (lf 738665108095533064)) (node (lf 32437673631771) (lf 67626072629275) (lf 6862900447727854010392) (lf 78072707710990)) (node (lf 34637770711055) (lf 8389533805) (lf 9371765736944066543656) (lf 11006148630)) (node (lf 4094074909) (lf 3252619) (lf 17247289366) (lf 966694))) (node (node (lf 112711552868493) (lf 5436416017) (lf 3441009) (lf 738665113598590984)) (node (lf 51129237069837) (lf 6241869853) (lf 6862945485923151052828) (lf 78073245302798)) (node (lf 1482805) (lf 139104933028021) (lf 8043618184630142189620) (lf 16375513110)) (node (lf 499761) (lf 3178773) (lf 2105382) (lf 14093533234))) (node (node (lf 7600842271574514024582) (lf 1744981) (lf 3277179) (lf 909801896485994504)) (node (lf 1319071) (lf 14967070927) (lf 9298122869240100470812) (lf 90167872618516)) (node (lf 65424633258023) (lf 69827243499579) (lf 9298140900131284402234) (lf 10335649818)) (node (lf 2105505) (lf 3326247) (lf 16375513121) (lf 14093746258)))) (node (node (node (node (lf 872488965) (lf 137447141638214) (lf 872488965) (lf 872488965)) (lf 181425459003467) (lf 3227975) (lf 141303619682412)) (node (lf 1252030385236410391) (lf 5973385241) (lf 7895981161854204739600) (lf 738667309400621068)) (node (lf 31338833174537) (lf 2105553) (lf 7822257243650597011486) (lf 111055641034772)) (node (lf 11585104751533025091610) (lf 2105473) (lf 945844441963970574) (lf 90167872733220))) (node (node (lf 900812294652559497) (lf 990906280989769868) (lf 3293523) (lf 74771488473096)) (node (lf 1270046982769180699) (lf 122610245066955) (lf 7600842268271616311320) (lf 9530032142)) (node (lf 3288702993) (lf 69826438094895) (lf 9298140892434703007788) (lf 90167872618518)) (node (lf 16980091067) (lf 3326211) (lf 17247879190) (lf 7248330790))) (node (node (lf 918828892453707914) (lf 14027432137) (lf 3539313) (lf 74774038757384)) (node (lf 17044242358287) (lf 8389369885) (lf 7600842270470639566876) (lf 4697800724)) (node (lf 64324987412501) (lf 136355885252788) (lf 9371783759039157452854) (lf 111055641034774)) (node (lf 1564849) (lf 3277079) (lf 17247944742) (lf 966706))) (node (node (lf 79724190736521) (lf 14832804051) (lf 3506557) (lf 7748542312855034740744)) (node (lf 1351717) (lf 14967038111) (lf 9298140883638609985564) (lf 115454224154644)) (node (lf 1507511) (lf 1144052860663316666) (lf 88519813414920) (lf 90164651409444)) (node (lf 1736904) (lf 3162419) (lf 17249026170) (lf 901228)))) (node (node (node (node (lf 2483134469) (lf 111058594152522) (lf 2483134469) (lf 2483134469)) (lf 981897982156300426) (lf 3424585) (lf 6051162634893771505672)) (node (lf 1253401) (lf 14564384981) (lf 5829873772398985314328) (lf 9396125708)) (node (lf 11342749833) (lf 892965) (lf 9297996769550045495326) (lf 111058056986644)) (node (lf 137451705696443) (lf 1056881) (lf 90168610816020) (lf 1125990074984349732))) (node (node (lf 10403045515) (lf 61028197556239) (lf 3408225) (lf 9126985736)) (node (lf 8043492070650799079562) (lf 138003407855819) (lf 6346391615862070296604) (lf 134149948997646)) (node (lf 7583703057) (lf 13577380161132188794928) (lf 8043618181331607306286) (lf 115454224154646)) (node (lf 16980091053) (lf 3482023) (lf 88521021374490) (lf 115455969345574))) (node (node (lf 1216014783430656015) (lf 185823237144659) (lf 3408249) (lf 9127378952)) (node (lf 105014032031887) (lf 14832804045) (lf 9371765730346996776988) (lf 90162503909396)) (node (lf 103366442524836) (lf 66528440148023) (lf 9371900852629469298742) (lf 111058593857558)) (node (lf 1548465) (lf 3424537) (lf 573473) (lf 884806))) (node (node (lf 14161240211) (lf 1098999269854716114) (lf 5756068777307456864272) (lf 639588114242846732)) (node (lf 3557072901) (lf 1056857) (lf 6862963501421172195358) (lf 137447141064724)) (node (lf 3825639465) (lf 68727329366077) (lf 88520081440780) (lf 90167872634916)) (node (lf 179226167279687) (lf 3326259) (lf 17247944754) (lf 16375513198)))) (node (node (node (lf 40133852209157) (lf 1679437) (lf 3260747) (lf 630578721870413832)) (node (lf 101165808427144) (lf 16711885001) (lf 7895909108658213191704) (lf 9529622542)) (node (lf 103365905588388) (lf 16712081577) (lf 8855419026968287068190) (lf 84664945688598)) (node (lf 137451705688218) (lf 2105585) (lf 134151224066068) (lf 14093533222))) (node (node (lf 24740957921293) (lf 122059751022794) (lf 3244399) (lf 90169080578056)) (node (lf 15944730714125) (lf 9224371956933029675162) (lf 8043492070646436053020) (lf 78072707956750)) (node (lf 32439284441139) (lf 68727597867093) (lf 9371909855430677545006) (lf 573462)) (node (lf 8523341883) (lf 3244303) (lf 88521021767706) (lf 7919747110))) (node (node (lf 6420178585566483398790) (lf 119861130461395) (lf 3506553) (lf 9127706632)) (node (lf 270367) (lf 8523604059) (lf 9150422815860589019164) (lf 945846087204503572)) (node (lf 134153036538020) (lf 1153058410180837560) (lf 8043681238323460374586) (lf 84667093270554)) (node (lf 1515681) (lf 3211559) (lf 14094180434) (lf 16778215494))) (node (node (lf 29138736029701) (lf 65426781003799) (lf 6862891436130552741904) (lf 76968364245004)) (node (lf 12081004709) (lf 1827025) (lf 6862972508620426952734) (lf 14093533204)) (node (lf 8120639513) (lf 1153060609606975708) (lf 945844441829752844) (lf 115459727441956)) (node (lf 1712329) (lf 3375425) (lf 134151224066118) (lf 7382548530))))) (node (node (node (node (node (lf 1204359) (lf 115455969345586) (lf 1204359) (lf 1204359)) (lf 1663051) (lf 3522881) (lf 141300801126474)) (node (lf 30238650343447) (lf 14899929298) (lf 7526983229984559317008) (lf 738667307253137420)) (node (lf 26940786663461) (lf 1810593) (lf 8043600158137004769310) (lf 4698030100)) (node (lf 12416524441) (lf 115457138711704186634616894) (lf 88520082243596) (lf 137449960325156))) (node (node (lf 900803498022609030) (lf 13758980237) (lf 3195219) (lf 74769340989448)) (node (lf 50029859676187) (lf 121510733439179) (lf 7895918115857467949080) (lf 738668407570071566)) (node (lf 61026049777679) (lf 68727060930637) (lf 8043618178033072422952) (lf 90163309215766)) (node (lf 4094009373) (lf 3260675) (lf 270358) (lf 16778215462))) (node (node (lf 112711552966797) (lf 7583965201) (lf 3457393) (lf 9224110701968642834440)) (node (lf 990895282853224602) (lf 8389369941) (lf 8043537106642709839900) (lf 90162369576980)) (node (lf 33538661834789) (lf 136905641074869) (lf 9298122882434240004148) (lf 966678)) (node (lf 96718788214909369626001440) (lf 3277077) (lf 17247387686) (lf 884786))) (node (node (lf 9346855575561) (lf 64327135158293) (lf 3391869) (lf 1125974681821003784)) (node (lf 1319069) (lf 17114587355) (lf 9371909845535072895004) (lf 1125990074983677972)) (node (lf 65424633258007) (lf 1702428837122097210) (lf 9371927876426256826426) (lf 945840591391571994)) (node (lf 9445588753034933305504) (lf 3424553) (lf 966689) (lf 14093762642)))) (node (node (node (node (lf 1409359877) (lf 134148204118086) (lf 1409359877) (lf 1409359877)) (lf 181425459019851) (lf 3260743) (lf 137449758998636)) (node (lf 1252047977422454807) (lf 8120901705) (lf 9371765723749927010320) (lf 9395552268)) (node (lf 10920724719606218129416) (lf 1712289) (lf 8043618172535514284062) (lf 7248330772)) (node (lf 138001394393243) (lf 1056895) (lf 88520216461326) (lf 909817289648947236))) (node (node (lf 9597722763) (lf 1695823) (lf 3342675) (lf 909801896485748744)) (node (lf 1270064574955225115) (lf 138003676356819) (lf 7896026202248525037592) (lf 111060204470286)) (node (lf 7583703085) (lf 1648379043718479918) (lf 7600878309163263246382) (lf 1125990074983677974)) (node (lf 12685058221) (lf 3350935) (lf 17247944726) (lf 7382548518))) (node (node (lf 1171471) (lf 14027432081) (lf 3211639) (lf 74774172975112)) (node (lf 52228882915351) (lf 14832853205) (lf 8043591149838238384156) (lf 111055640641556)) (node (lf 93091568025198314593222676) (lf 138554908508340) (lf 9371846809433940754486) (lf 7248330774)) (node (lf 1564833) (lf 3293463) (lf 137449758998566) (lf 16778215474))) (node (node (lf 7674638256168252850316) (lf 16443416787) (lf 3539325) (lf 909801899438981128)) (node (lf 29139809902597) (lf 17114587343) (lf 9371927859933582409756) (lf 7248068628)) (node (lf 12752191671) (lf 139654822838458) (lf 141296371859464) (lf 945846087204519972)) (node (lf 1736908) (lf 3195187) (lf 10805100594) (lf 16375513196)))) (node (node (node (node (lf 2483200005) (lf 1126010965705277514) (lf 2483200005) (lf 2483200005)) (lf 113263389532298) (lf 3457353) (lf 630578717172793352)) (node (lf 13745439023113) (lf 14564384969) (lf 6346382606463792283672) (lf 134149814779916)) (node (lf 90673421238059478307602444) (lf 958501) (lf 9371783745845017919518) (lf 1126010965704917012)) (node (lf 1126004373065261210) (lf 2105599) (lf 1318932) (lf 409638))) (node (node (lf 13624270987) (lf 61028197523471) (lf 3490145) (lf 74771488489480)) (node (lf 8043618172539944263826) (lf 120410684874907) (lf 6862900449926877265948) (lf 9530425358)) (node (lf 11879686289) (lf 140753663295664) (lf 9297996778346138517550) (lf 7382286358)) (node (lf 16980091037) (lf 3514795) (lf 945844442769276954) (lf 115456640434214))) (node (node (lf 1216014783430770703) (lf 185823505580115) (lf 3424633) (lf 111059801817096)) (node (lf 122608365592731) (lf 14832803997) (lf 7379535384781250838556) (lf 11006148628)) (node (lf 1098981675520925860) (lf 69826975031351) (lf 9372026953419035902006) (lf 90170288537626)) (node (lf 1548449) (lf 3490073) (lf 1318982) (lf 901190))) (node (node (lf 14094123155) (lf 1761367) (lf 6346364587667236257808) (lf 78074720927756)) (node (lf 99517413531813) (lf 106390194915959185433296928) (lf 7527046288075924013086) (lf 409620)) (node (lf 3825639449) (lf 114852675792889672658288700) (lf 738678858970333196) (lf 11006263332)) (node (lf 179226167328839) (lf 3391797) (lf 111061479538758) (lf 966766)))) (node (node (node (lf 40134925950981) (lf 59928551710733) (lf 3293515) (lf 639585915219591176)) (node (lf 118759605141657) (lf 1794139) (lf 8043483061248158040088) (lf 78068681179150)) (node (lf 103365905588364) (lf 16174882985) (lf 9150566932148176764958) (lf 10334978070)) (node (lf 4094124085) (lf 3195139) (lf 10805493780) (lf 884774))) (node (node (lf 42333143965709) (lf 999913480378728590) (lf 3285391) (lf 738665109035188232)) (node (lf 33537051025429) (lf 9224371956933029609626) (lf 8855148809891132719132) (lf 909805197302775822)) (node (lf 168228903354419) (lf 68727597867061) (lf 9372062977818008420398) (lf 13556596758)) (node (lf 4228243487) (lf 3440913) (lf 11006910500) (lf 137447141720102))) (node (node (lf 7600770206283894702214) (lf 117661972979858) (lf 3539321) (lf 134149546344456)) (node (lf 270365) (lf 6376087583) (lf 9297996768450533867548) (lf 90167201529876)) (node (lf 1098981675520925860) (lf 2056315) (lf 8043735281518988918842) (lf 84670314496026)) (node (lf 2105529) (lf 3227943) (lf 884769) (lf 13556875338))) (node (node (lf 46730922074117) (lf 65426780905495) (lf 7895909104260166680592) (lf 9395404812)) (node (lf 161631296618535) (lf 2105567) (lf 7600842271570151194654) (lf 884756)) (node (lf 16711622839) (lf 1153060609606779068) (lf 1157540562351046668) (lf 11006738468)) (node (lf 1777865) (lf 3408193) (lf 10805493830) (lf 134148203790386))))) (node (node (node (node (node (lf 1204363) (lf 7382859826) (lf 1204363) (lf 1204363)) (lf 1486237360290627659) (lf 3547567) (lf 141301337931858)) (node (lf 47830836387863) (lf 5973401625) (lf 7895918111459421437968) (lf 90169349013516)) (node (lf 22542605918217) (lf 2105561) (lf 7379535385880762466334) (lf 111055640870932)) (node (lf 1531963) (lf 1153061709118423230) (lf 10805690382) (lf 90164651507748))) (node (node (lf 900812294115631238) (lf 14027432077) (lf 3227987) (lf 9126969352)) (node (lf 50031738724379) (lf 138003542139091) (lf 8043492068447412797464) (lf 9529769998)) (node (lf 12752126127) (lf 68727060930605) (lf 9371765739143089799212) (lf 90164651393046)) (node (lf 8389107757) (lf 3293443) (lf 1318934) (lf 7382384678))) (node (node (lf 918820095555379338) (lf 14027448525) (lf 3482023) (lf 9127116808)) (node (lf 990895282853224588) (lf 6241820701) (lf 8043555121041219354652) (lf 180244)) (node (lf 29140480991253) (lf 138555110105300) (lf 8043618185729653817398) (lf 4698030102)) (node (lf 1564861) (lf 3293461) (lf 115459526115366) (lf 901170))) (node (node (lf 82209907429036952849072140) (lf 12544308438262711230484) (lf 3416479) (lf 909801896486158344)) (node (lf 1319065) (lf 14967038159) (lf 8855419025868775440412) (lf 311316)) (node (lf 65424633159703) (lf 139654890217690) (lf 725156514947497992) (lf 11006165028)) (node (lf 14295867593) (lf 3457321) (lf 1319030) (lf 14093828178)))) (node (node (node (node (lf 2483101701) (lf 945866979670638666) (lf 2483101701) (lf 2483101701)) (lf 120410416455883) (lf 3293511) (lf 17247944814)) (node (lf 1252047979033067543) (lf 5973286937) (lf 8043618164838932889616) (lf 9395650572)) (node (lf 11879653541) (lf 9445732885817342951584) (lf 8855274911780210950174) (lf 7382548500)) (node (lf 138001528610971) (lf 1056893) (lf 1125988427059118094) (lf 90167872897060))) (node (node (lf 10403029131) (lf 61028197556295) (lf 3391829) (lf 1098953083653881864)) (node (lf 1270064576834273307) (lf 138003676356811) (lf 9371765728147973521432) (lf 9530343438)) (node (lf 3288670225) (lf 1648386740299874350) (lf 7896026214343152943150) (lf 311318)) (node (lf 16980091061) (lf 3416479) (lf 137449758998550) (lf 7919419430))) (node (node (lf 43432789811215) (lf 16174948497) (lf 3252619) (lf 1098953083654029320)) (node (lf 52228882915343) (lf 14832853197) (lf 6863008536317934354460) (lf 7919026196)) (node (lf 134702591025317) (lf 69827109511255) (lf 9371864823832450269238) (lf 7382548502)) (node (lf 2105535) (lf 3326231) (lf 1318962) (lf 13556596806))) (node (node (lf 7674638256168252850312) (lf 16443449557) (lf 3383707) (lf 945830695786921992)) (node (lf 3557105701) (lf 9371950412022486253726) (lf 6862945487022662680606) (lf 7382286356)) (node (lf 1556663) (lf 2072701) (lf 1157559253780561928) (lf 90167201546276)) (node (lf 1468220762757857351) (lf 3277107) (lf 115459526115378) (lf 966764)))) (node (node (node (lf 9597689991) (lf 119860459298954) (lf 3195211) (lf 76974940848136)) (node (lf 84628054252200188107210772) (lf 14564368585) (lf 6862891440528599253016) (lf 9396207628)) (node (lf 97318390243469) (lf 2040009) (lf 8043681222930297585694) (lf 115455969345556)) (node (lf 1126004373065261210) (lf 2105597) (lf 10805100564) (lf 573478))) (node (node (lf 13624369291) (lf 114912858300559) (lf 3514795) (lf 693629111956094984)) (node (lf 8043618172539944263818) (lf 138003407855771) (lf 7526983236581629083676) (lf 78070023602190)) (node (lf 16174686381) (lf 2007157) (lf 9371783754641110941742) (lf 7919157270)) (node (lf 4228341807) (lf 3547567) (lf 88521021685786) (lf 7382859814))) (node (node (lf 96216999387271) (lf 185823505596499) (lf 3449251) (lf 115457848393736)) (node (lf 122608365592719) (lf 16980353229) (lf 8043618171436002656284) (lf 90163309215764)) (node (lf 134153036562613) (lf 1684415537855774774) (lf 9372062982216054931510) (lf 10335076378)) (node (lf 2105533) (lf 3244315) (lf 13557309514) (lf 16375513158))) (node (node (lf 15944596496389) (lf 65426781003847) (lf 7526956208386795044880) (lf 76967290503180)) (node (lf 11544101029) (lf 1827037) (lf 7895981169550786134046) (lf 573460)) (node (lf 3825541145) (lf 114852675792889672121417788) (lf 10805673996) (lf 11006427172)) (node (lf 1646665) (lf 3359035) (lf 115459526115398) (lf 16778215542)))) (node (node (node (lf 22541666230281) (lf 12249124504285802504204) (lf 3342667) (lf 78074452492296)) (node (lf 972878685320454280) (lf 67626072694859) (lf 9297861658262689251352) (lf 78070023356430)) (node (lf 846773498580074636) (lf 16711753897) (lf 9298140884738121613342) (lf 84670314397718)) (node (lf 4094124061) (lf 3219847) (lf 137449758998548) (lf 901158))) (node (node (lf 42334217707533) (lf 7583965261) (lf 3309935) (lf 738665112927502344)) (node (lf 51129237069845) (lf 6241869909) (lf 9297870667660967264284) (lf 945833994321805326)) (node (lf 168229171789875) (lf 7852433461) (lf 6863008549512073887796) (lf 884758)) (node (lf 8523341855) (lf 3457297) (lf 90170758578212) (lf 573490))) (node (node (lf 7600842271574581174410) (lf 119860996235410) (lf 3187075) (lf 9127772168)) (node (lf 270361) (lf 8523603999) (lf 9371783744745506291740) (lf 90167335747604)) (node (lf 65424767508503) (lf 69827377979483) (lf 8855419042361449857082) (lf 10335174682)) (node (lf 1450145) (lf 3260711) (lf 1319022) (lf 13556891722))) (node (node (lf 46732801155093) (lf 122060287959250) (lf 8043483056850111528976) (lf 76969169551372)) (node (lf 161631833489447) (lf 1826977) (lf 8043564129339985739806) (lf 901140)) (node (lf 12416622761) (lf 1153060609204125884) (lf 88520082161676) (lf 11006754852)) (node (lf 14564270217) (lf 3440961) (lf 17247944774) (lf 111058056986674))))))
set_option maxRecDepth 524288 in
private def p12722 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xd62070c38d070901a607080688133037c04c409781be025a1bac38f06e900061fc8000873b0fe41f9439b87f20f3a1ccc43107990e5e21883c6872b10f41ec438b887a0f1217ac43305e9071620181c4871310040e24001875600020bfc39d000101b6074806c80cf038403340c78726031a0aac17f02a901be074806e866b0e6c19a409d81ce02721bfc39706fd0e1e1ca838886b70e641ad437d872a0e1a1bdc39706f90de61cb837a86ef115c1f24369838a0bd41db840486a70c4c407432b87f60712192c1c5080e1012185c21b10810c1e1d2800085fb206c1f641e184fa07d20eec3a10001075e21e8462839f0a7c0b4c829041902de1c0844f08760cba038c3a707c1008e0388395072e0da41b3829d064a07840e7812707360c2c17e81dd03ae05a40c882b9047602dc011832b060e14b42ff8604864b061c2e4860f0b36181c2f88163106609ec2d540b7864a168c05b81650b8901c62f085eb0bd20e04038435183ea0d3e000840908c20e720a9c46102a50c9605b816302ce16a2038c5e903c2073c0ee81d70b8201c42e74307860e0bf40ee81cf050605b41cc8395064a0d4c1a8834f0a5d0d4e1ca8399064a008c1a9853a86ab211408043498a520d84295433b81960154000853d0775037606e807902ee0262199c021025600ec0d343318726215a036c13500d90c9629883550a710c0e12582cf061d0bee1c9833085ef0e5c0c1834306b50b260d48376858b0bdc17d822a851b0a541738249061d0a261f180fe805f01cc0174241886e0f02033c133048a019a10fc21f09da137c05484c0843f087c28a80a50ac9087e05380a30a4107e622383e6805f00bc00441e388ae0f4a0e1c3ff0389069e06f809900d20f4c22b83bc82f310dc1ea415d87660efa098c461089904b612988310279045608980f8816f17cc2d685ca813f08040f4407182d2058c011404587661112011c39b07320e5c1ca838b0ab215542ab80230a9a0904146809f0a4e04b4193833308860ec420981f9008a00e41ca8843095e008c2a6830b03c6078400c802100e21232022c39507361554011854d04820e642ab83970ab2027c2938327071604b41998441075e0fa4022860b067a15040d381dd03ae0454075815c813f0e5402283990aae008c1cb855903ba075c04f833d0a8205741cd839901ea0c8204fc3950732155c42184af02f601141cd8555004615341468241072e15641c5860b06b20c9422c854f076610540fc8395108612bc011854d0032008442c848c808b0e541cd85550732155c011854d051a09041cb855907160c1c0f181dd066e0114293812d064e0ccc22183b108aa0d640bd809d095d01161cc83970736008c1a4832103ba075c05b4023872a0e6c2aa80230a9e08fc1cb8559064a0b241cc8557071607740eb80450072087c2108423075e0ecc22084690666070c096813106f2149c2918337067a150407a815c808b0e54011854f02f2006418581e303c201c4233848c8047008c022860b03ce0e641cb8346808b0e541cc8557072e156419d81e70aa5008e1ca839b0aaa0e5c2ac83270a4e008c0bc80190732155c1c583070606078c0ee81d703ce154c19d8289058a0d6422983af085e099c04f84af00f20112233c395073615541cb8559064a160401e882d09a505e6233817880470e541cc8557060e078c0ee817b0046216a0bcc3950732155c2a983970ab20cec10083470add008e0bc817b0a46008c2574467872a0e6c2aa83970ab2079c2a78325040215b2063c133048a0cca022c4d3008a031a232c46708c9216e04f84ae90b30c2c0f181e1008601c242bc1310665210e18381e303ba0272416c30303c6075c063482384ae10a60008429087a0e922cdc397072a0d9c15b882287c70f8c42181f28b3301cc01980088b070a7c12a457f872a0bb418740c581ca03120a9c40903e502de07a8152816b02dc00380b4841f092410742e38afe0c442c1423d8b320c442cd420f85c620b411e820f052e0c3a416c2cd059e07b21fec3fd038908f6124823c8873059425643b7876e10e21e4c82d079110d6233842e876b0ed421a82f487eb11841e4414d829a07141fa846707f90f5e22783d682ab03d40d681548137039c04d4855801a1b9a2e8c7c506221f222e7c5d10b9e07922e1c3110f3917062e085c303c9214e37e83110e0120e641c83c890a3086c10543b98772118420b484f8832109a41ec279107a07ca426c05507ba212e22783ba88df07c41cfc409073e105c10443f788de0fda1d1c3bb07460f7407e48498062089402343cb887a0f2a207c431081d211e00883a9815e000429e83d6874f00041d483a6875b0eb41f1484587c607d4421c3ad0821210613181ec907f07d441ec2571077102441cc4610849106622784188aa3058c0a0445f844a07b21e1c45f078502be05d80ae86570cac1948550885710c4215420f841e07b241bc43d085120d608180fe90470e5c1ca88229067095c0a08831885610c41f8482f824a0402411c82306d120b623083ec8bff183c11785fe87b704f41f6839f07b603fa2d6c1610b590fbe21e83ee9057082c414c001083214f622783a086ab0d5429e441d88621072413c20d104b07d440d84169047075c0e78190904300b440fc01700112076016800890371184204481988c20f6a40bc22f03e9) (ReplayFast.packedGroup 6 0x14340ea8305034606a42a1828508b1055607384b101ca135c074848f01b20714097831f0ab504be0bc8241051e0e42095c337068211641658374814703a4247812f0266149418d855e80c30ce407480e301b20d2409580a3033e122403082f305e20a2c14782910a32145c28e815503c60bdc192812f026613c418e851a85ef038c0bb831f09e1078e18481db01c611b41ad833706820cf20aac0e301ca06ec0be406181c604ac05180e502aa13c4030817d8946087a030c34902ee03a407180a3091204bc00f819f01b20c340ef838d037601840e280bb048201a412281e282ab038c09580a306920ce41c7815502e205ec0ba85050a3a140418d817d0a350a161a1837e82fb038c07280a30946087c0748489048a067c18480d905ee05f41b1851f06d60cdc308837508d211ac02283b507060a120aac12b0146038c0aa81b7098213fa191c3230c19055609580a301d2038c244830d03be055409981e3866a146a0aac12b01460e3c07480e30912067c1a480d9038607140f182410722145c0aa831f0a390cf61ba851e82ab04ac05180e3069203a424480d9071e067c0e181e3038a09041c88517063a146c192846d08ba0754182815506fe0cdc1ac41558256067c051833901c603941b1851f05920dd419e8327066e14040aa848c872300841218099017601a21c7c0e307260e4428d831b0a39018600f812f00c20262095c0e5025613ac18281d506f6128c1b6412b81c6039425d81b901d211fc1a4830d034212e4274838f025604cc263841509cd0e3e148817b071e03940ed80d903aa0c9422e8359066e0cf40ab84cc898b0c340ef833489730dbc1a484a306d60ce407280e908fe038c25d84a70ae2008400f84e1063e1312253c4a7040203a40738024894f005c2c780cb0b5d128e17f81cd070d0ce617f81cd06ba0df419c449d81d2038c24181330a1d125e07180e50a22029426d42d181c60394168444b81c603940738497014a128a1cfc0670176025a1b1c0a30596147a1a4c0e301ca039c25380a309390ce618281d506ba0dec07480e301ca0c3410f8363073e123c25c8339025604cc1a484150abd0ce607284d7060a07541ae837b0ac60b2c0d480e30a1a0b7c0df80e7096203a4247838d01b2134c192845d0896157c19c85610632156c121828f06d10ce618281d506ba0dec2b180e709620a4419c835888970364192844b01d20a1424744d381c6143416f80e7096203a4247838d01b205dc0bd85250ac20c6c2af8245063e0bec2ad8449051e0ed225cc30503aa0d741bd80e301ca087c1b1839f061a077c19a855f065212e4260c1df039a049a1b1c0e301ca0d8c1b084d2873f038c072835f05a3130428941ef845e07ac0f681f704360e7c0f741b185a206c2293c26f04e2066a291c217048e0862187c2cf0455084e1128212826b091c09a8261061e097a290c26903d501860f181c280bf06a41ba400380be000c03042f984620d42142c133048a0bea140c28505f20a0208cc22503d1045e08b81190331145613c825289f313e428a8233046a1fe228ac7ff04621fea27cc6bb0d6e08bc35c420f85c2083a222c44506e913ce14f8256852b0acc130420f852a083a276c2330419137e13c883e8887064c05843d587361042187c29305ce066a181c2b3042d0a9e0b08442836306c406241b383660dea09ac2cf05a6097a025c04b008e04d4037402380460f52146c023054d0636011818c841f008c18141e580460a320e8c023041d066e011830e8333008c0f2415b8332071c0cd415982b607440ac44dd853a08b410c44d388b2147a260c0a509b90d9e1b38140897314d429b835f0a65126e112809e810b12e4042849a895f01cc15b80b2891b12cc27c80a709e5119e035802488c708bc237446183ee07c222cc563014613aa22bc0c90242018a22ac031044a0852229c1f7089f08c423744138206104a226c0cb00a9111e09280fc888b119417a444380e203fa220c2b700e6097a21ec34f03e110ee1178208886f0adc0398260886705940a040ad860e0e5405644318afa15ec0f2442f82c604f20a7c27d029d108e0898201005203e40f5842183020a6404e4415826e0cd2209c14301f1102613d81670121093613b81f2829f059c1df41118222053c07c406d849a01b2203c829069e08bc40b82ad04190eae100840486cf0fbc18341ab86da0d9c0d5837e82fb05f41ad41c984620eaa0b7c25b04ea0fe20b5c16f039205aa1d5c3ab03e1101613681ea855b0a7413a8260854f0a9c156830e880709b40f64401845e082420b881b102d0ffe427825487f70004216825304c6000420883f983e607dc0f543f384ca094a1f4c42904a50f9e10081ea87b308bc40b840b08320f6410443c9845e09dc1ec83c883df08bc0f743e5801e0e9a1f1c16702010f6610d83c687ab07ac0f4829305a60c3a1e9c1f7079f098c0f543cd80220e9a1e4c82504110f1e0f481ed03ee098c1e2c1f3078320ec12943bf812a00341dec08f07960c1a1ddc3a707e204f20c7c00d000106360c6818e876f04f403f8252831f063c0f24229845207b21d9c00d074d0ec613b827b0e4d0ebe0818028875708240a9c1f7043607a2040c15302fd01f6040807d074b04f41e4808e8743087410443858542095a199c2430665037614580dc85930e3c16443598722)) (q (ReplayFast.packedGroup 6 0x11da055c0cb01560bd4056434381d2038c0728343096e00ec242434381d2038c0728041007e11e21a0c29f10550cf6151882a807b03a407180e509ea12cc01e8480867703940738495007a12a219cc5f7006e16ca056c0cb015900de0398036816707dc202403781c6039415a803701650cde2d0827d0b750cce119820c865716cc2cb80bb0af10c7623e848b008212420c8c1d5039a0acc00f8191063a07540e6803703210ca62b4800b0ae50c9e1d18052864b0a7441140d185fe034218fc00d0022159a18dc011000108ee13c827d0c1101de18f81df039a049c17f830d0476038c07280e70bae177c2ea85a70b2a08c418d84cb095613f403b8323810e0d4218fc0e901c60bfc186823b03be073409380030b0d0c7607180e503aa073403984af08850c6e0ed81d503be073409285c08633044c01542fb862e0d1a17bc01f032707540e6819285eb0a740c3801e84e70b4c139429987aa07ca004c0310011027604e829903d50b9628a83d3025d0b3616682e503350bce0ce82f285ab0b5406242f382e60caa178c005037a097216ec13d07da206c0534083812a003404142db84da09720dec1bd03d50b46189879c8597148c2bf82188593083c11181e5043106f60f6820f04bd05e615384130389053601b81bc821700dc0bc4109821604240a6429181f60a4407b42c7862a1f22010c22d00410a1e206841107de0eb409dc42f02761542095c2770256094c212842d10320e74217813b828604ec143412b84ee04ac2a8424381b6037c04541e3853e08bc26f41d782c2090a09fc3ef03ae04fc0f1836485870f8422342c184f6208a106c2a104190a460a1810307b5047e10d811e80e301c4417428f82c620ba143c83501f10a1604a808e84af0e9c1f083f104ad047e15083ff023d06560b0836681a3073418281d5032a0342133c39d085d084e0b28212848f032c123830684af03fc209842e848f0f2c0484245832a007a121c0ff082604f2120c2a30415087e0b380fe84271c7c0b0875c83c70dbc0f141f983121e120f1c143069907160b083ba8387052c09e402780e2111a012c025004d06f615c82168377058441741b3846205a20d4c231104d069e03986da834b107c21d41a3825e20ec28a41a187860faa0cfc149028e1c020bec2970532119a0bdc235024a0cea0bcc2b9043103d6208842d01e905de049808282e3052c041415584f2020205ec06b000a02f2066c2a1019902f623380bd004d04ce13c81f4825f09e40f9412b9062094a08fc2a10415046e41c808e821b0b34169821681eb07d426e825681bb0acc181813504310366150882a81a30aec00f40cf84f20fa2066c42904a9031e1478332816b091c05a40c383fa1482060c031042502fe16b81b2804b009405ec185013902d612481e8815308d40928354814f09f40f940a3844207a4124821481330264133843507a1025e1c481f90219019e018821680c30e041ab401f81c6039405a801f0b61017e08980f680730c442db4021878207d200fc2ff039a0e1c02f83370042039401c801f015203a407180a708f2131425e824502660e4c0738493067203640ea8305043e0db40dd837b097e0b040d0837508d611b41da83250b9a1804143828f02ee05c4144405f85fe07341c38039003e02a407180e5014e0c140ea837f097e131425e833906d60c8a010c03901ca038c04b401f81d2038c18681df0042120c00f8245066a143a00fc30d03be0cd401c844b003e125c14880d901c6039401084b50586019c251821f05b60ed4224845b02f603a4241850f06b20c44063401f80ce038c010803901ca018400f805f012f0b6c0be406781c603941c6817c803f038c01080e50072112c145828f0a16141c251821f00ce0c6424e80e30a1e0184074848303be073418f84ef003e01a4120844905f60ca409384fa80cf038c074848301ca12d401e81e70a11018607180e909060914121850f0632141a02fc03901c6039401084b5058603641da82f508d610d401c80e301ca008425a82c308960ce418481db00be0cdc1ad405f81c6039425a81d5060a017c289837f0682142c03c82668043075418284a300420db41bd402181d2039401c80a508f6131426c82450266038c251821f071a018416e844b06720364168836b05821834010849702f60a441b483b506e6116c1ac402181d2039423d84a70ae2008400f84d5063e130a030c0e5007202940de84c1099100e6030830d03be028c0738061096200e42b0829102f6037407284d701d2123c071850d01b207540ef8133048a06a403381a3034a02f406085430a52069c00f852501ea046a033c0cd048a04cc1b481c5017e030c120817900ce032c04b40cd8266034406780cd038a09040bc839e8073037403080e709620394074848f01c6143419c830903b6067c01c817702ea14942a1831b0946157c10f824505be0d6c07384b101ca135c071850d01b20cdc1a283430aba1164163828b08890376030830d03be0e4c051c3350abd00e603081a9033e028c07384b101ca135c074848f01c6143419c80d903aa0c140ef81c507fa070c1208179025e11941bb855b02aa149400f80dd0aba04ac1bf845906320b2c164810d0abe03ac122832700d214a401c811e82ab01840d4819f014605520d4c0e30a1a03940df817c833f039403084d701c6) (q (ReplayFast.packedGroup 6 0xf40d5822d03f2056c0cc81390a7d025e010877b00e61d52010c005000e00843c787730e561b8c3c5827902c203d41cd83ad011e0a1407f8093012e190a010c005000e0ec401087870e4a1b5c3b4816701ea0e6c1d6816d050a03fc049863d012f040c09a40218eee0ec400380970da603d4010831b0d09025e1d8800702c603d41d681010e460e742a88163027a06741d681d902e606dc094839b04861b542de8285012d048606c808e821308940a640fd875e087a070c2a5007502b614b80ac81930b3c16282bc811b084c10740638062066a028c2df01c100760838108803710b4000842504f20034373800d10320fd440d8005000e07cc0fa801d003608b407f80fd011a058409080c900a2018c34e421d843a0d02101c3130d5d074e101803a818b074c0624215820603a208bc117042a1ebc13c87b4842b09ec13e87a8841f1c6c0b1871e840b1dd40fdc3130f89079e02d826083cb0acc10841e1813e0f9c100805f022a044c02181df884200aa0edc2b1018107660b180fe815309f40b380a8837f001c00141398e521c940a586c481c306fc0704079849e04e419a402380f20b8401141d5844200ea0e8c3150cb9066e22a811908be09240cd41bd84da097a044c035011106c6135803a80930c4432e4047808e06c402440998516026206fc2370429036e2e981d10bb2036c13681bc81b7169406f80db03d607dc0ea82990119075613e85e483a3037c2d281d101b6174c04683f5084a0f2c20682e483a3174c13c85a4839b09dc12941bd8bc60c442ee41a9853a06a20dac63f062219020d0c0310111047e131811e8337021c0f382af042d020e09e81a1010506660f082fd0865027604e8028832f08b408541938566097a0c8c3150ff90636083816301d1061e0b183ba82e309a401d416d82ce09f404740af84da02ba0afc235024a0c9a0abc249007504d61008028824f05840b186ce822f1cc439b82770e6503a60a383da81cf07f401d40e58552085a071c1d303b2055a06ec0cb109903661f68425076d008622f845504c60082068c2d9036a0312063c1fb03d1000e13680028047089c01140038006097205dc1ed03d6086c2294003800606f2058c003059502be00182f0815b000c16640ab80060b22044c00301b9021e0018526810b000c08b40798006083a03bc0030269008e001802280b7000c146404f80060632020c00303c900fe00181d0807b000c2bf403b8006066a01cc003033100de204845707c5007e118843c80070394074831f060a00ec186822b0baa000c01b803d030e007c14e80390bb500f600180370b4e0c6401e85c7032a17ba01ec5d50632169c0008411000609e401e810b045a04ca01ec319064a0bda01cc5a704f200e201dc05b0b0e15dc001830905fe07540ef8077006e021413f829d023a01e418c85a7007a00ec0278323007d00ee2d3803d0076021c07480e5063900ee07480e70076010405640858006053417b405b80b601da01fc03b007e0cea02dc003006603a407180e503be073404280b1000a049c02d4085800605340c940798bda0c640008079085a165c05585f5083e09d40578089017617dc13280848177000c039825c811301e42cb8319060e0e2c0448275000605c412a85fb0bee01cc16d40af8b2e0c64183838b0112098c0b882550bf609b42fb40ab80f2169c00180a1067209ec2fe408980f2000c05083190b4e02242f680ab067200041dd842d04aa01fc2cb40ab80f2169c2f68089063217d400083a70b2e10b420f83f1038602162fd885103da100c13182550bed01e603b8003006e0c6441185f680730c64411400385fe075418281cd000609142f3803901ca03a442480790af20c642d381dd07ae000c30082ff039a0df40ea830501ce0cac2cb837b0bf20c4c2df82f50ad60254250849f06c20d7c05740798b4e00e407280e91092000c17f831903aa0c140e6827d010207dc0cb801f053a0aec20282e300f2076c18482ff0506000c0e685a701c60394073859f017602140b684d080f3000c18281d506f608f417f81cd00060df418482830632039405d83a909ca0d842714039800603442d98337063202040fb8405007216e2001c0030b66169c03b8319032216d4185830703ee20dc1e785148007179c03b80790322169c074831903b6038c0ea81df039a175411d834306a20f84116800302420f8c2e0407986120bfc141807701ca03a44248359069a03642d380cb01ca03a442482050632038c073800104fa02ac21683510102091c252822d02be0d5406380bb00f2094c1a440c781c603a424380e7094a07540ef80c7023a13da1a6c0e501d201dc424834c86b3169c03b830905fe0a0c18c85890b1a09f40bf830706a2206c41b822d06aa162c12982630b4e09f41fc4355852a0acc0038218869b0c642c2858d0b3a02ec055430b8632169c11d808081b30c642d9832b01561622066c0d9061603321a4c1db01d203940ea81df039a180c424843086870c641d34329853e082a122c2bd048908261198208863303940748319063f212403b431986320c7c00880130b210c7e18c8575002a15ca18cc2f5063e0ca217ac0e901ce080418c41a384c6068a020c04108e902b607480e501ce00ec24a803f08e502ae2d38307072a02aa01ec343007900ee07280e7093203a407384a90076) (ReplayFast.packedGroup 6 0x18b418a80a90c5d02d602c8065002a003c315406580b200fc0108065016a037407340b5807e019406e80b4819b0c5438040b580b200843ff802104ca198a032c059007e0084066811f0002107c05a827500ca18d4132874e81cf04d4336826501cd04d60bf8819051e039a08fc66704ca2022066c05904de1fea05ac26105b60a74276815080b302d400a80cd00b21b1c37f80a38466028a05ac0cd00b202d401f40ed828e071205ac0dd02fe206405a81bb0fa9039e40981870e25033601080ed019a039a084c6f9030e1f82076c021019a016401086f9028e07143a5405980b200fc01081b701ba1f02073c73d02f61f7a06ec23102d1016601f83e704da064201fc05904d6016401f800f01ba187a055c27701560e1206ec059007e008400a80b10d41016601f81b1007e037402c80150dfd039611a80a281bb008401f80cd802a1be2062c00f03aa02c604f811f07cd02ae216839d084a20640ec80ed085d01661998417103203c4223403f80b209ac01f802100b20d4c03bc00100e3104420f81c880b300fc02c8021006a0a8412b826880b3008401f8041054206ca020c3130fb900fe3e88021019a1f3a01ac3130d79008601f8059034200d401040078566001c1818041043101960b0824680b300d401f82b30042098412f8293016204e201fc03500b21dea01ac035021201c201ac03f006a01dc0328059047901de15983030432148c11c8171015500fe01f807180b201dc15c810b029a01c4086407780ca016403b8761018a1a0a020c0b1044607ac020825a818b004c159871d02be05840cf83ba80ef01943af407180e601da02cc0e700e2031402c806f021608b41a882770f050316038877680b301643aa807184e601c401a83130f8a1fbc06286fc816b0c4c3a64071852e01c405a810b045a004c1a88277052902d602c813480e31efc13f86ab0e76058403887d480b3037402c80b481bb00fc05ac0b500ca01ba05ac0b500ca09243c140b580ca1dda050c1290c26003433c406f8d0e004436a40678d16004436c405981420162032c065014201640328031014201ba02cc031044a115405a80670332016402340c5828e099c06e406f844a115405a806701ca066c0e9804b018a01ba0e9c22500ce0abc01880e503a5055e00a800080cb055c03286910566057c18a869480cb09cc0328157006a1a3c34b80dd02c60e7409e81470cf90a5e189869282af09cc0328297002600d415280010822055c3e187e7030f051c0c342a58df60d3c0ab429780ca09cc00980350002037414a428786261bf2134c3130d85055e1598303016205ba086c3130fc5019603286a90cea004c1d386b507e2058c09e81470d350196139810d02ae0194159815f050d0436139815704d21a3c30b8697020e0f94086426984e6055c0098001052e09941524157813e0f9c13182a902ae02c43484157802602c43e187e704d21f92058c22105a60acc0ab800701610aa6156869704ee0aa41f442ad8026000421681cd052b0c4c3f740658cae041c03241ab86261c5a0abc2b3037a0a540d581568557004c154c0150cf906ae17481aa854b0a343fa42978cbe0a362168411049b09341e981cc80cb1a4403287e485171f0c3f3828f0fc90a2600783130c350a1e18a865d0d6609943f9410d87c2076206fc22501be04320e9c1d3023109fe00983130d3109ce18987d281cf039c01fc119044a115401f806684df1adc132866081cf00c408c845f08aa02d4073426b86261afa0afc15f02cd02ae0f580ab04b5054618a880c827304e40a8426982c601c2132c10707ca0b0a12ec313100909660fb821b08dd095e13b882282d30d441568168849f051c09e41a5800206920d7c3e7035e027a124c27707f5091609a8754847b0c4c3b240b7816e0f7211dc275080108de13c8161051108a613c8161025904ae143812b07a6093210bc16304ad029e13e80a707aa0a12109c16505b907fe04a816c83a707fc0e9421184da100c0f5821b03ee118a058c22b04da09a405881aa841f0c4c3f541f582c605843a941e582c2211407f41d5862619a20dbc0150de906c637d80150ef500de13d8005000e206c1fa881903ea08b401b41af8436098c10581ad909e160a0d4c26f08bd066e0188046812f08dc04b4199821a20720b8c2d302e1016e02d825a82e70d2c0b98346817f02fc1bd81af01f505ce0d7837a81c7038c08ec1ad0239059e136825a810705840414137826e0c820abc293036100ee01d826b045105460a8826b03ca055c0f4415f837e100c055840482a3088c0ea413985c20b9c10840df806a037a09ac3130ec504a600880130016188a070c2ab01c100e60a8803880cb01940af40fd83d609cc0f440f58816109c17240dd84ee03d2054c2db037a09d40d440a3824a03740dd409184f20242036c04300d900f613b83c4804300840028007007a1c9436b878701461e243c58769015209f40b386a5021a1a241e6801101020ef41df83e103ee024c07e863c821b001c22f811908aa039e0868297012f08e401d403d807a1db4003809708be089412c8216812f00f43b587730da61c84342816504fa0f34008808107e207dc0e181eb04da1dc201ec7770ef61e0c04b8007014600f40f681eb044602ac12d82ab01cd00f600380a302d6058c050826d04b209a413581590432)))) (q (q (ReplayFast.packedGroup 6 0x1c403c80271022007c3a9407980e2009c01b80490fc2058c13681e103d6195439e81f7014d01c60138801004e00dc0f08749029e198a02fc7cf004f012401b807100b2017c03c804900f6009c10b87f480f7003432d80ff045e03c432b40398222021407b80fb021e00e2038c7bf006e012402c805f0ca203643e3405f80be044c08a83e7040210540384079816200343294053880609b402982fb03d501c61a283208057044c08a8201002e060c0c0832100f200aa024c8530ba201c403d81e1020a0ecc0244017802e01b201bc037016b044c02f811504020f9c071811d068a04da058c2170fb101b6089805f022a080404f83e700da077a038c03700be038c08a4037806e194401b86170c4e00440bc8632806f00dc05a85d0806f00dc058807102461efc06487c280e300dc05887bf00e2040402287c282031efc064c2490f9501c63e2868f0f9a1f0408080010f86104403880af04da100c0b786a90b32032205ac1210169048e1368003080607ac00382c504960c3c115816706020a0a01bc03702430034005867c816b085c05a403782f2085c3a2401f82c209e401b801f0209047e0d68328823705841df40f7810a03da05ac6970e8a02d432f410d83e607c413a822d05dd027620d8189027d005e0898201002e0272084c7f70fb604ac3f4410587c20fc40eb410180160872070c1d1036901060b2804080df0aac037406784fe019a034c29f035d0116136815f00d2011407081730536101207fc65b0cbe0f2432a40f184da100c12c81ea81db01cc00140e78462073a072c26d08bd037e007863081bb030c01d40db8f220c4c40540c785320a12044c08901be001a062c0210eed016611380c6804b08bc1508059082e106c40d883704aa098c23081ea80431dfc3ba8021018a1de436a8723004a08441f88781038605843b340d9801a009a062c77b00421de43b38723045e09e40b08133006e1b52030c27907b100863ba87670efe008436a87850efa0c443c080c50ef601843c140cb82c204bc13c803680c3058c13b806108a204c41cc80d902da1c8a062c02104da0f9c22f863b0d0e03143aa81f9108e0a740c7841102dd031603982b5037902fe3be83110f0102f608c845f03ee068a05bc23903b502a618987b28147028c0a380a8816b002c0bc40b1816200340088618816318a4005867e815719ec00586248143028409482888153052c3b840a38da60524378404980921962045c639001a1b4a03ec6e106221b7203dc73f06221d0a035c125016e0a3a034c22103d9014e16b80be808b088c0f6401381d6004a020c27b00fa04b4129807b023500de206881b07960482019c26302ed0096207841d0081007e21582e4802701140078015002600dc019801f004a05840544025800a19dc310806b07ce08040be8024808b09cc01b808b0002104420f804100890146189873e806f1efc0458033003e00dc06180510002104420f804100d100de01b825c80a3004c00a800f0cfe18a410080bc808308bc21d815303e100de3e58033003e01041398037084a09340e6841104c60eb40f5821f03ee03c40aa40418e8e09dc364801507f500ce02980a3086e09d415b801f00660084028881f037a010416381d1020e02ac0b081e501d208bc37f40ab862a1d0a028c0530146094418a8050815303c407983da814704340fd801f00a600cc40f802104e60c4c3ee8659020e028c07481610e7d028e36386ff04f208bc0f2409384f20fea032c16102fe071440c805581de03fa029c053001e00540098055003d014e029827300420104203820e80a7043412280530126003c03280c5015602c432f40658126008400f800f002600540324093848a022c1398001083e0c4c02c87ea8117008402040698626201a032c681104218b2029c01f00a6004c00a800f0cfe208431440558cfa20843134053848a014c150873905821f2a029c0210f81007e00f8015050d007e1018021003e09140fd827300a6015403282f904ea10dc3f3406580421f8202ac055074e0be41f08275086e0a2a02ac055051e1f7a02ac16307be0fbc09e81470df1014e14a8277074e058c1ae83e107e211440ec8101085e15441ab8105024605141c6818b01b60fdc17940518fa21f5c1368440807f0c4c18a87ec806b0c4c386401f804200d4028801f002a003c01f805500a61a6a02ac3130e31014e05186c6807f13e434e86c90e1218a410081e9024a086c22683b90875007e0288035007e014c00f86b1004f08bc0d281530879007e0bf83f5000a0d7400f802703ee1d040b080cb054e022c0818107012600a432d405380ee1aa2028c03500a2005438286cb0e1e028c34f40518d560d740328027008b1d0407686fe804f07744258001083e0e9c21f83e1024a08cc1328027051e082402a8053065a0cbc0828051047e11c40ae804500d20e8419840658ff607744258125046611343a340358042019401a80150d421b3438980e50e0d00d60108065006a04243a4817b0ffd01963568065002a1c2a032c3a707c21fe43ef81bb0e950166117820c807f02a406e800f00ca016405a803e81bb019402c803f0042037400980150c3a1a84339809f0186086c11386a30476079a06ec05900ca00fc05480b5880e0c4c36040a98042016401a40658d56016605a8065001e005402c803f0042) (ReplayFast.packedGroup 6 0x432c873f020e007c3f7401780061f8c35780e70fba117c08c826303ee00f43f7401184e61ddc0048796801f0024037400d80a61e62003c85500ed000e01b8009000600fc05f400180022082002c0b900030004017800f000a192437480950046009c128816b022e1ebc140816500b212b40188057013500060118251005e01d4002800f004e003428a826303d607dc000864d0dde017c3dd4001804600bc1288075001a145413181eb03ee003c0978411000201843cc4001800a003c00e800700010036017802304f20014006800f084a006c40d864d102e04cc0cb8798800b0034007802304a200bc1f38263000a004413c8515084a206c010807502660c4c11687b70216205c3cc4011800a003c139876a800b0014211400d801e00a400680110ed600ac3244011801e005c3d080350052009c0118251005e09e400887990032027c10083e70056088c07e876f014605641bc829306e2151200cc00f001a005c01d4011801a003c00b87a1008a00d40348022801b003c00b87a1004600bc008827900360fcc0064011801e005c00887a0802f003c013802304a200bc00b80190086044404d80410dd202540b5811700c61eba020c023005e005c00c8035001e09e400d84f30f3202f402040438052003c01040178052003c010800f0222005c3234041800e024a01ac00f006a00bc01187b1004e01043de4035801e1bca014c00f05a1007601180bd005d003e0138023006a00bc00780cb02c200741278015028e0c4c07483f10206041c1cb80290cd100760048027004600d4017800f01961dda007c035004600bc01381610012003c13c8049046e07cc41e840d057e0f2c1f782430122023c09e8141037205d419f80ef033a02642c9801c801f00240074035805e009c0b0800903ee07ac1318049008603141278034808700240fb804303d6098c1f880490232019c1d34043805e07ac1318049004e058400480430e161e341278015028e0fc404183970cce085401440438086011a024c027005e008c28a8425085a20641ce8054808f07a410d81eb04c6008c0178009004e047c02382290126018407986de808f002436c80130e21010e013802f02c2002401883bb002a0312018c027028e0312013c79500120812011c0270086002401880030045009e0138042808b0c443254043806200de00185c30f4100c6018803300ea06ac0d34031804e00cc37580310ed900ce004879a804f009c0188033006e000c017816101d2041c0818147002a03ac09e83f1072e00a40704037800600da019c03100060b1a018c25d015200bc0b080e9020e040c0a38015027a0fc418983970cde00a6002820107ce00cc014402f8e7e1cbc00483130e45008e066807c80230c443d54007800e02aa006c3110dd9001e00680110c29000e001800700121e52003c003008a1f0400184030436001c0768046800709b41f38403043601140218275000e09b40118009000607ac03981f70f320124018875a8047100c10d80450086001c1ae826d015e012c01782270046056c12280dd03120ba4175816b00921e640fa85470a06152c052835f099e03442a4404985460122025c0070806086c022804304ea09b4050804b10561e6439e86f902361952025c29d04be01cc12282a303121e640ca873c808b001c1ae8044809302741204047848a1dd437a80150679010e0b3800706ba09b40f682cf080a0c5c0b9400f806a1b62003c0470f4a011c1d580b30806086c007804b000e113c02187ac800f001c3cc4043800e1e64007804b0412107c10886e9031e1922003c26d03260394003400f8246003c057826d03d6100c1258089037e1e640fe80dd00b60bac13a82e700ba010c07d81430f2e07ac0fb81ef0e6a1e9c10987ba80631d6438d808d0da2031c31b400f84da07ac201821b011207dc3cc800f0822107c105829d04b609d401081f30061003e00786e902ae1daa007c04900020054007862480931c84045877304fa0202023c009008e002406d807100d609b41f38631009219c40c3866480e301ac004826d07ce1912035c00900d61b94396814f0f2501ae00c826d0092011420181eb043607dc040827502ce0a744158715102a063440140418082059413c80cf077601fc1de4063850210e2010c0210ed5016613d805880bf09f40b280c680b305941d2404b80961a9a02bc181030a03e202ac00902c2031402a813c80a70024010404b8012011e009802106ba011a024c0150026037a023c0090eee004c3ed403b8c960c443274037862a0c4c3dc403186261eaa013c0090189007e10f83ad0519002601d8049003e00dc01380090072071c0188063044a117c08c80590936042402582d503ee021c0ed82ed045a011c3ec87d500d61aaa023c01f0562012401b803901aa04342068411081e0fbc1d6810502761d1201dc0270f7e1f0c00f803708be046413181f7007a1f2a004c027009200dc00f80390062018c112845f023206a402c8271010e025c05b80d70182056c02380ad02d601d40e080570011009e00f803701ca012200fc01f0df2009c00f803b0dee1bec09587028077007c37b80370092100c00f80590186009c0938291008600ec0df826d015e02ec029805b05ce0bac02e869a804f1bd400fc05f004e01c403c801f006e04ac0f087510cd607fc1cc8104803f)) (q (ReplayFast.packedGroup 2 0x1d9c34680b50016191a004c0110002014a003c01100020314004804d00da191c0078001018a002400980070019004e00080c5001204643cf81f7046a215421e400f80020314004804d00da191c346800b801609243d1400185a200040fd800f00ca0142000c00306260b4400987e30dfa1fc400a8011002e) (q (ReplayFast.packedGroup 1 0x443ce879f001600043b3802d0e5e09e407a83c708320c4410d82250f4200340888039045e00940f181cb040e1d5c3d2829d01a6013c002400b8002) (ReplayFast.packedGroup 0 0x3000a0004019877a800b001c00486a70012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12722 : (runProg 6 (evenMask 217) (s12722,get4 s12722 0) p12722).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h50 h66 h74 h75 h85 h89 h98 h115 h116 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u119 := (R u116 (R u115 (R u113 Z2602 113) 115) 116)
  have u123 := (R u116 (R u115 (R u113 Z2603 113) 115) 116)
  have u99 := (R u116 (R u115 (R u113 Z2604 113) 115) 116)
  have u83 := (R u116 (R u115 (R u113 Z2605 113) 115) 116)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s12722 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R Z7710 u89 89) u123 123),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,(R u116 (R u98 Z1860 98) 116),Z3617,(R Z6598 u99 99)⟩,⟨Z479,(R (R (R Z2239 u75 75) u99 99) u123 123),Z4769,(R Z6909 u74 74)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R u112 Z2477 112),Z5242,(R (R (R Z7235 u21 21) u74 74) u85 85)⟩,⟨(R u96 Z1451 96),Z3222,(R Z6084 u118 118),(R (R Z7509 u21 21) u85 85)⟩⟩,⟨⟨Z159,(R u98 Z1951 98),Z3672,(R (R Z6748 u74 74) u75 75)⟩,⟨Z618,Z2313,Z4920,(R Z7045 u74 74)⟩,⟨Z1148,(R u116 (R Z2680 u114 114) 116),Z5306,(R (R Z7307 u75 75) u83 83)⟩,⟨(R u32 Z1523 32),Z3321,(R Z6234 u75 75),(R (R (R Z7575 u21 21) u83 83) u85 85)⟩⟩,⟨⟨Z267,(R u48 Z2047 48),Z3827,Z6803⟩,⟨Z679,(R u48 Z2351 48),Z5072,(R (R Z7163 u118 118) u119 119)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z2984,Z5597,(R (R (R (R Z7339 u21 21) u75 75) u85 85) u119 119)⟩,⟨Z1624,Z3397,(R (R (R Z6402 u21 21) u83 83) u85 85),(R (R (R Z7635 u21 21) u85 85) u89 89)⟩⟩,⟨⟨Z351,(R (R Z2135 u97 97) u121 121),Z3868,(R (R Z6830 u89 89) u99 99)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u112 Z2428 112),Z5152,(R Z7212 u74 74)⟩,⟨Z1374,Z3109,Z5744,(R (R Z7427 u21 21) u85 85)⟩,⟨(R u96 Z1656 96),Z3505,(R (R (R Z6480 u21 21) u85 85) u119 119),(R (R (R Z7665 u21 21) u85 85) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z7772 u99 99) u119 119),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),Z3644,(R Z6646 u123 123)⟩,⟨Z522,(R u48 Z2254 48),Z4779,(R Z6948 u89 89)⟩,⟨Z995,(R u112 Z2483 112),Z5259,(R (R (R Z7244 u74 74) u89 89) u119 119)⟩,⟨Z1485,(R (R Z3262 u119 119) u123 123),(R Z6134 u99 99),(R (R Z7518 u89 89) u119 119)⟩⟩,⟨⟨(R Z191 u66 66),(R u98 Z1968 98),Z3703,(R (R Z6753 u74 74) u89 89)⟩,⟨Z634,Z2329,Z4957,(R (R (R Z7107 u21 21) u85 85) u89 89)⟩,⟨(R u32 Z1206 32),Z2796,Z5459,(R Z7317 u75 75)⟩,⟨(R u32 Z1535 32),Z3326,(R (R Z6252 u75 75) u89 89),(R (R Z7598 u83 83) u99 99)⟩⟩,⟨⟨(R Z296 u66 66),(R u112 Z2061 112),Z3831,(R (R Z6809 u83 83) u99 99)⟩,⟨Z724,(R u48 Z2362 48),Z5104,(R (R (R Z7177 u74 74) u75 75) u89 89)⟩,⟨Z1316,(R (R Z2994 u114 114) u121 121),Z5661,(R (R Z7345 u75 75) u89 89)⟩,⟨(R u96 Z1644 96),Z3424,(R (R Z6436 u83 83) u119 119),(R (R (R Z7640 u21 21) u85 85) u89 89)⟩⟩,⟨⟨Z379,(R u98 Z2164 98),Z3877,(R (R Z6851 u99 99) u118 118)⟩,⟨(R u112 (R u96 Z823 96) 112),(R u112 Z2433 112),Z5184,(R (R (R Z7218 u74 74) u83 83) u99 99)⟩,⟨(R (R (R Z1408 u83 83) u89 89) u123 123),(R (R Z3153 u117 117) u121 121),(R Z5962 u74 74),(R (R Z7490 u83 83) u89 89)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z3528,(R (R (R Z6488 u21 21) u85 85) u123 123),(R (R Z7672 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z7801 u123 123),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z1918 u97 97) u117 117),Z3651,(R Z6710 u123 123)⟩,⟨(R (R Z538 u3 3) u9 9),(R u48 Z2261 48),Z4870,(R (R Z6975 u21 21) u85 85)⟩,⟨(R u116 Z1030 116),(R u50 (R u49 Z2527 49) 50),Z5265,(R (R Z7264 u74 74) u99 99)⟩,⟨(R (R Z1513 u85 85) u89 89),(R u48 (R u32 Z3283 32) 48),(R Z6178 u74 74),(R Z7538 u99 99)⟩⟩,⟨⟨(R u65 Z227 65),Z1990,Z3756,(R Z6763 u74 74)⟩,⟨Z665,Z2336,Z5007,(R (R (R Z7114 u21 21) u85 85) u119 119)⟩,⟨(R u32 Z1219 32),(R Z2865 u52 52),Z5529,(R (R (R Z7323 u75 75) u83 83) u99 99)⟩,⟨(R u96 Z1559 96),Z3333,(R (R Z6302 u21 21) u85 85),(R (R Z7604 u83 83) u99 99)⟩⟩,⟨⟨Z320,Z2083,Z3856,(R (R (R Z6818 u21 21) u85 85) u89 89)⟩,⟨Z740,(R u112 Z2378 112),Z5132,(R (R Z7189 u74 74) u83 83)⟩,⟨Z1351,Z3006,Z5683,(R Z7370 u75 75)⟩,⟨(R u96 Z1648 96),Z3433,(R (R (R Z6452 u21 21) u85 85) u89 89),(R (R (R Z7653 u21 21) u85 85) u99 99)⟩⟩,⟨⟨Z405,(R u98 Z2179 98),Z3884,(R Z6883 u123 123)⟩,⟨(R u50 Z899 50),(R u48 Z2461 48),Z5203,(R (R Z7224 u74 74) u83 83)⟩,⟨(R u32 Z1419 32),Z3163,Z6026,(R Z7498 u83 83)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z3560,(R (R Z6520 u89 89) u119 119),(R (R (R Z7681 u21 21) u85 85) u118 118)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z1923 u97 97) u117 117),Z3665,(R Z6720 u89 89)⟩,⟨Z591,(R u112 Z2281 112),Z4912,(R (R Z7004 u99 99) u118 118)⟩,⟨Z1138,(R u116 Z2671 116),Z5293,(R (R (R Z7283 u74 74) u118 118) u119 119)⟩,⟨(R (R Z1517 u85 85) u89 89),(R u112 (R u96 Z3309 96) 112),(R (R Z6214 u74 74) u118 118),(R (R (R Z7570 u21 21) u83 83) u85 85)⟩⟩,⟨⟨Z247,Z2018,Z3764,(R Z6793 u83 83)⟩,⟨Z670,Z2341,Z5067,(R Z7120 u89 89)⟩,⟨(R u96 Z1247 96),(R u50 Z2957 50),Z5574,(R (R (R (R Z7332 u21 21) u75 75) u85 85) u89 89)⟩,⟨(R u32 Z1575 32),Z3384,Z6338,(R (R Z7624 u83 83) u118 118)⟩⟩,⟨⟨Z333,Z2116,Z3862,(R (R (R Z6824 u21 21) u85 85) u118 118)⟩,⟨Z777,(R u112 Z2390 112),Z5144,(R (R Z7206 u74 74) u99 99)⟩,⟨(R (R Z1357 u74 74) u89 89),(R Z3078 u52 52),Z5707,(R (R Z7412 u83 83) u89 89)⟩,⟨(R u96 Z1652 96),Z3446,(R (R Z6465 u21 21) u85 85),(R (R (R (R Z7658 u21 21) u85 85) u99 99) u123 123)⟩⟩,⟨⟨Z472,Z2204,Z4751,(R Z6903 u74 74)⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R u112 Z2473 112),Z5217,(R (R (R Z7230 u21 21) u74 74) u85 85)⟩,⟨(R u32 Z1431 32),Z3184,(R Z6066 u99 99),(R (R Z7504 u21 21) u85 85)⟩,⟨(R (R Z1844 u34 34) u52 52),Z3613,(R (R Z6582 u99 99) u118 118),(R (R Z7697 u89 89) u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z7711 u89 89),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u116 Z1863 116),Z3618,Z6602⟩,⟨(R Z483 u9 9),(R (R (R Z2240 u75 75) u99 99) u123 123),Z4773,(R (R Z6934 u21 21) u85 85)⟩,⟨Z989,(R u112 Z2479 112),Z5247,(R (R (R (R Z7236 u21 21) u74 74) u85 85) u123 123)⟩,⟨(R u96 Z1452 96),Z3228,Z6090,(R (R (R Z7510 u21 21) u85 85) u123 123)⟩⟩,⟨⟨Z187,(R u98 Z1955 98),Z3675,(R Z6750 u74 74)⟩,⟨Z621,Z2315,Z4926,(R (R Z7049 u74 74) u119 119)⟩,⟨Z1165,(R u50 Z2745 50),Z5362,(R (R (R Z7308 u21 21) u75 75) u85 85)⟩,⟨(R u32 Z1531 32),Z3322,(R (R Z6244 u75 75) u83 83),(R (R (R (R Z7576 u21 21) u83 83) u85 85) u123 123)⟩⟩,⟨⟨Z289,(R u48 Z2048 48),Z3828,(R Z6804 u123 123)⟩,⟨Z680,(R u48 Z2352 48),Z5077,(R (R Z7165 u118 118) u123 123)⟩,⟨Z1307,Z2985,Z5603,(R (R (R Z7340 u21 21) u75 75) u85 85)⟩,⟨(R u32 Z1633 32),Z3412,(R (R (R Z6404 u21 21) u83 83) u85 85),(R (R (R Z7636 u21 21) u85 85) u89 89)⟩⟩,⟨⟨Z352,Z2136,Z3870,(R Z6831 u89 89)⟩,⟨(R u112 (R u96 Z813 96) 112),(R u112 Z2429 112),Z5181,(R (R Z7213 u74 74) u123 123)⟩,⟨Z1375,Z3121,Z5745,(R (R (R Z7429 u21 21) u85 85) u118 118)⟩,⟨(R u96 Z1657 96),Z3506,(R (R Z6481 u21 21) u85 85),(R (R (R Z7668 u21 21) u85 85) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z7790 u99 99) u118 118),(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),Z3645,(R Z6680 u118 118)⟩,⟨(R (R Z533 u3 3) u9 9),(R u48 Z2255 48),Z4807,(R Z6950 u99 99)⟩,⟨Z997,(R u112 Z2484 112),Z5261,(R (R Z7257 u74 74) u99 99)⟩,⟨(R Z1490 u21 21),Z3264,Z6142,(R (R Z7520 u89 89) u123 123)⟩⟩,⟨⟨(R Z193 u66 66),(R Z1974 u118 118),Z3704,(R (R Z6755 u74 74) u99 99)⟩,⟨(R (R Z639 u5 5) u9 9),Z2332,Z4971,(R (R (R Z7109 u21 21) u85 85) u99 99)⟩,⟨(R u32 Z1215 32),Z2807,Z5501,(R (R Z7318 u75 75) u123 123)⟩,⟨(R u96 Z1549 96),Z3327,(R (R Z6280 u75 75) u119 119),(R (R (R Z7600 u83 83) u99 99) u118 118)⟩⟩,⟨⟨(R Z298 u66 66),(R u112 Z2067 112),Z3832,(R (R Z6813 u83 83) u118 118)⟩,⟨Z735,(R u48 Z2364 48),Z5107,(R (R (R Z7179 u74 74) u75 75) u99 99)⟩,⟨Z1317,(R (R Z2996 u114 114) u121 121),Z5662,(R (R Z7362 u75 75) u99 99)⟩,⟨(R u96 Z1645 96),Z3427,(R (R Z6444 u83 83) u123 123),(R (R (R (R Z7641 u21 21) u85 85) u89 89) u123 123)⟩⟩,⟨⟨Z380,(R u98 Z2167 98),Z3878,Z6856⟩,⟨Z883,(R u112 Z2434 112),Z5185,(R (R Z7220 u74 74) u83 83)⟩,⟨(R (R (R (R Z1410 u75 75) u83 83) u89 89) u123 123),(R Z3155 u117 117),(R Z5994 u99 99),(R (R Z7492 u83 83) u99 99)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z3553,(R (R Z6492 u21 21) u85 85),(R (R (R (R Z7678 u21 21) u85 85) u118 118) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z7813 u119 119) u123 123),(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1919 u97 97),Z3654,Z6717⟩,⟨Z565,(R u112 Z2269 112),Z4904,(R (R (R Z6977 u21 21) u85 85) u118 118)⟩,⟨(R u116 Z1031 116),(R u50 (R u49 Z2529 49) 50),Z5266,(R (R Z7268 u74 74) u119 119)⟩,⟨(R (R Z1514 u85 85) u89 89),(R u48 (R u32 Z3284 32) 48),(R Z6179 u74 74),(R Z7566 u123 123)⟩⟩,⟨⟨(R u65 Z231 65),Z1993,Z3759,(R (R (R Z6767 u21 21) u75 75) u85 85)⟩,⟨Z666,Z2338,Z5058,(R (R Z7115 u21 21) u85 85)⟩,⟨(R u32 Z1221 32),(R Z2866 u52 52),Z5537,(R (R Z7325 u75 75) u83 83)⟩,⟨(R u96 Z1560 96),Z3335,(R Z6314 u99 99),(R (R Z7613 u83 83) u118 118)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),(R (R (R Z2107 u9 9) u33 33) u57 57),Z3859,(R (R (R Z6820 u21 21) u85 85) u99 99)⟩,⟨Z764,(R u112 Z2385 112),Z5137,(R (R Z7202 u74 74) u83 83)⟩,⟨(R (R Z1354 u74 74) u89 89),Z3009,Z5692,(R (R Z7375 u75 75) u123 123)⟩,⟨(R u96 Z1649 96),Z3434,(R (R (R Z6457 u21 21) u85 85) u99 99),(R (R (R (R Z7655 u21 21) u85 85) u99 99) u118 118)⟩⟩,⟨⟨(R u65 Z450 65),(R Z2185 u74 74),Z4733,(R Z6884 u74 74)⟩,⟨(R u50 Z903 50),(R u48 Z2466 48),Z5211,(R (R Z7226 u74 74) u83 83)⟩,⟨(R u32 Z1424 32),Z3176,(R Z6034 u74 74),(R (R Z7499 u83 83) u123 123)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z3561,(R (R Z6528 u89 89) u123 123),(R (R (R Z7682 u21 21) u85 85) u119 119)⟩⟩⟩,⟨⟨⟨Z156,Z1924,Z3666,(R Z6726 u118 118)⟩,⟨(R (R Z612 u74 74) u75 75),(R u112 Z2285 112),Z4915,(R (R (R Z7041 u21 21) u74 74) u85 85)⟩,⟨(R (R Z1143 u85 85) u118 118),(R u116 Z2672 116),Z5303,(R (R Z7294 u75 75) u83 83)⟩,⟨(R (R Z1518 u85 85) u89 89),(R u112 (R u96 Z3310 96) 112),(R Z6222 u74 74),(R (R (R Z7571 u21 21) u83 83) u85 85)⟩⟩,⟨⟨Z261,(R (R Z2024 u99 99) u119 119),Z3821,(R (R Z6794 u21 21) u85 85)⟩,⟨Z676,Z2344,Z5068,(R (R Z7124 u89 89) u119 119)⟩,⟨Z1255,Z2958,Z5576,(R (R (R (R Z7334 u21 21) u75 75) u85 85) u99 99)⟩,⟨(R u32 Z1576 32),Z3385,(R Z6342 u123 123),(R (R (R Z7628 u83 83) u119 119) u123 123)⟩⟩,⟨⟨Z347,(R (R Z2130 u97 97) u121 121),Z3863,(R (R (R Z6825 u21 21) u85 85) u119 119)⟩,⟨(R u48 (R u32 Z787 32) 48),(R u48 Z2404 48),Z5145,(R Z7208 u74 74)⟩,⟨(R (R Z1358 u74 74) u89 89),(R Z3101 u123 123),Z5712,(R (R Z7414 u83 83) u99 99)⟩,⟨(R u96 Z1653 96),Z3500,(R (R Z6466 u21 21) u85 85),(R (R (R Z7659 u21 21) u85 85) u99 99)⟩⟩,⟨⟨Z473,Z2205,Z4757,(R (R Z6904 u74 74) u83 83)⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R u112 Z2474 112),Z5224,(R (R (R Z7231 u21 21) u74 74) u85 85)⟩,⟨(R u32 Z1432 32),(R Z3205 u118 118),Z6074,(R (R Z7505 u21 21) u85 85)⟩,⟨(R u116 (R u98 Z1856 98) 116),Z3614,(R Z6590 u99 99),(R (R (R Z7701 u89 89) u99 99) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7713 u89 89) u118 118),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1871,Z3619,(R Z6624 u123 123)⟩,⟨Z518,(R (R (R Z2241 u75 75) u99 99) u123 123),Z4775,(R Z6946 u83 83)⟩,⟨Z990,(R u112 Z2480 112),Z5253,(R (R (R Z7239 u74 74) u89 89) u99 99)⟩,⟨(R u96 Z1456 96),Z3234,(R Z6094 u123 123),(R (R Z7511 u21 21) u85 85)⟩⟩,⟨⟨(R Z189 u66 66),(R u98 Z1957 98),Z3699,(R (R Z6751 u74 74) u83 83)⟩,⟨Z622,Z2326,Z4931,(R Z7084 u89 89)⟩,⟨Z1167,Z2748,Z5368,(R (R Z7309 u75 75) u89 89)⟩,⟨(R u32 Z1533 32),Z3323,(R (R (R Z6245 u21 21) u75 75) u85 85),(R (R (R Z7577 u21 21) u83 83) u85 85)⟩⟩,⟨⟨Z293,(R u48 Z2050 48),Z3829,Z6805⟩,⟨(R Z720 u74 74),(R u48 Z2360 48),Z5083,(R (R Z7174 u74 74) u75 75)⟩,⟨Z1312,Z2988,Z5641,(R (R (R (R Z7341 u21 21) u75 75) u85 85) u123 123)⟩,⟨(R u32 Z1642 32),Z3417,(R (R Z6408 u83 83) u89 89),(R (R (R (R Z7638 u21 21) u85 85) u89 89) u118 118)⟩⟩,⟨⟨Z354,Z2146,Z3874,(R Z6838 u89 89)⟩,⟨(R u112 (R u96 Z819 96) 112),(R u112 Z2430 112),Z5182,(R Z7214 u74 74)⟩,⟨Z1376,(R (R Z3130 u53 53) u57 57),Z5746,(R Z7469 u118 118)⟩,⟨(R u96 Z1658 96),Z3510,(R (R (R Z6485 u21 21) u85 85) u123 123),(R (R (R Z7669 u21 21) u85 85) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z7791 u99 99) u119 119),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3647,(R Z6686 u118 118)⟩,⟨(R (R Z534 u3 3) u9 9),(R u48 Z2259 48),Z4848,(R (R (R Z6959 u21 21) u83 83) u85 85)⟩,⟨(R Z1015 u52 52),(R u112 Z2485 112),Z5263,(R (R (R Z7260 u74 74) u99 99) u118 118)⟩,⟨Z1502,(R u48 (R u32 Z3274 32) 48),(R Z6162 u123 123),(R Z7531 u99 99)⟩⟩,⟨⟨(R u65 Z221 65),Z1977,Z3706,(R Z6756 u74 74)⟩,⟨(R (R Z640 u5 5) u9 9),Z2333,Z4996,(R (R Z7110 u21 21) u85 85)⟩,⟨(R u32 Z1216 32),(R (R Z2810 u51 51) u53 53),Z5524,(R Z7319 u75 75)⟩,⟨(R u96 Z1556 96),Z3328,(R (R Z6288 u75 75) u123 123),(R (R (R Z7601 u83 83) u99 99) u119 119)⟩⟩,⟨⟨Z300,(R u112 Z2071 112),Z3852,(R (R Z6814 u83 83) u119 119)⟩,⟨Z737,(R u112 Z2375 112),Z5122,(R (R Z7180 u74 74) u75 75)⟩,⟨Z1333,(R (R Z2997 u114 114) u121 121),Z5671,(R (R (R Z7365 u75 75) u99 99) u118 118)⟩,⟨(R u96 Z1646 96),Z3428,(R Z6446 u83 83),(R (R (R Z7642 u21 21) u85 85) u89 89)⟩⟩,⟨⟨Z403,(R u98 Z2170 98),Z3879,(R Z6861 u123 123)⟩,⟨Z897,(R u112 Z2435 112),Z5186,(R (R (R Z7222 u74 74) u83 83) u118 118)⟩,⟨(R (R (R Z1411 u75 75) u83 83) u123 123),(R (R Z3157 u117 117) u121 121),(R Z6012 u118 118),(R Z7494 u83 83)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z3555,(R (R Z6498 u89 89) u99 99),(R (R (R Z7679 u21 21) u85 85) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z7817 u123 123),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1920 u97 97) u117 117),Z3656,(R Z6718 u83 83)⟩,⟨Z567,(R u112 Z2273 112),Z4906,(R (R Z6979 u21 21) u85 85)⟩,⟨Z1121,(R u50 (R u49 Z2531 49) 50),Z5267,(R Z7271 u74 74)⟩,⟨(R Z1515 u89 89),(R u112 (R u96 Z3300 96) 112),(R (R (R Z6186 u21 21) u74 74) u85 85),(R (R (R (R Z7567 u21 21) u83 83) u85 85) u89 89)⟩⟩,⟨⟨(R u65 Z233 65),Z1996,Z3762,(R (R Z6770 u75 75) u99 99)⟩,⟨Z667,Z2339,Z5062,(R (R (R Z7116 u21 21) u85 85) u123 123)⟩,⟨(R u96 Z1241 96),(R (R Z2890 u118 118) u119 119),Z5540,(R (R (R Z7328 u75 75) u83 83) u119 119)⟩,⟨(R u96 Z1561 96),Z3337,Z6322,(R (R Z7616 u83 83) u123 123)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R (R (R Z2108 u9 9) u33 33) u57 57),Z3860,(R (R Z6821 u21 21) u85 85)⟩,⟨Z766,(R u112 Z2387 112),Z5138,(R (R (R Z7203 u21 21) u74 74) u85 85)⟩,⟨(R Z1355 u89 89),Z3018,Z5704,(R (R Z7399 u21 21) u85 85)⟩,⟨(R u96 Z1650 96),Z3437,(R (R (R Z6458 u21 21) u85 85) u99 99),(R (R (R (R Z7656 u21 21) u85 85) u99 99) u119 119)⟩⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u89 89),Z2189,Z4736,(R (R Z6889 u21 21) u85 85)⟩,⟨Z920,(R u48 Z2471 48),Z5213,(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89)⟩,⟨(R u32 Z1425 32),Z3181,Z6046,(R (R (R Z7501 u21 21) u85 85) u89 89)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z3564,(R Z6570 u99 99),(R (R (R (R Z7683 u21 21) u85 85) u119 119) u123 123)⟩⟩⟩,⟨⟨⟨Z157,Z1934,Z3668,(R Z6731 u74 74)⟩,⟨(R (R Z614 u74 74) u75 75),Z2295,Z4916,(R (R Z7042 u74 74) u89 89)⟩,⟨(R (R Z1145 u85 85) u118 118),(R u116 Z2673 116),Z5304,(R (R (R Z7295 u21 21) u75 75) u85 85)⟩,⟨(R u32 Z1520 32),Z3319,(R (R Z6226 u74 74) u123 123),(R (R (R (R Z7573 u21 21) u83 83) u85 85) u118 118)⟩⟩,⟨⟨Z262,(R Z2025 u99 99),Z3823,(R Z6795 u89 89)⟩,⟨Z677,Z2345,Z5069,(R Z7147 u118 118)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z2959,Z5585,(R (R (R Z7335 u21 21) u75 75) u85 85)⟩,⟨(R u32 Z1580 32),Z3394,(R (R Z6355 u21 21) u85 85),(R (R Z7632 u83 83) u123 123)⟩⟩,⟨⟨Z348,(R (R Z2133 u97 97) u121 121),Z3864,(R (R Z6826 u21 21) u85 85)⟩,⟨(R u48 (R u32 Z793 32) 48),(R u48 Z2405 48),Z5146,(R (R Z7210 u74 74) u118 118)⟩,⟨(R Z1359 u74 74),Z3105,Z5733,(R (R Z7421 u83 83) u123 123)⟩,⟨(R u96 Z1654 96),Z3501,(R (R (R Z6473 u21 21) u85 85) u118 118),(R (R (R Z7662 u21 21) u85 85) u118 118)⟩⟩,⟨⟨Z474,Z2209,Z4762,(R (R (R Z6905 u21 21) u74 74) u85 85)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u112 Z2475 112),Z5227,(R (R (R (R Z7233 u21 21) u74 74) u85 85) u118 118)⟩,⟨(R u96 Z1446 96),(R Z3208 u118 118),Z6076,(R (R (R Z7507 u21 21) u85 85) u118 118)⟩,⟨(R u116 (R u98 Z1858 98) 116),Z3615,(R (R Z6594 u99 99) u123 123),(R (R Z7702 u89 89) u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z7723 u89 89) u118 118) u119 119),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1892 u33 33) u53 53),Z3620,(R Z6640 u119 119)⟩,⟨Z519,(R u48 Z2249 48),Z4778,(R (R Z6947 u21 21) u85 85)⟩,⟨Z992,(R u112 Z2482 112),Z5258,(R (R Z7240 u74 74) u89 89)⟩,⟨Z1466,(R Z3260 u123 123),(R (R Z6122 u21 21) u85 85),(R (R Z7513 u89 89) u99 99)⟩⟩,⟨⟨(R Z190 u66 66),(R u98 Z1963 98),Z3701,(R (R (R Z6752 u21 21) u74 74) u85 85)⟩,⟨Z628,Z2327,Z4932,(R (R (R Z7095 u21 21) u83 83) u85 85)⟩,⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z2749,Z5453,(R (R Z7311 u75 75) u99 99)⟩,⟨(R u32 Z1534 32),Z3325,(R (R (R Z6246 u21 21) u75 75) u85 85),(R (R (R Z7584 u83 83) u89 89) u119 119)⟩⟩,⟨⟨(R Z295 u66 66),(R u112 Z2058 112),Z3830,(R (R (R Z6806 u21 21) u83 83) u85 85)⟩,⟨(R Z723 u74 74),(R u48 Z2361 48),Z5097,(R (R (R (R Z7176 u21 21) u74 74) u75 75) u85 85)⟩,⟨Z1315,(R (R Z2993 u114 114) u121 121),Z5658,(R (R (R Z7344 u75 75) u89 89) u99 99)⟩,⟨(R u96 Z1643 96),Z3418,(R Z6422 u83 83),(R (R (R (R Z7639 u21 21) u85 85) u89 89) u119 119)⟩⟩,⟨⟨Z377,(R Z2162 u34 34),Z3875,(R Z6848 u99 99)⟩,⟨(R u112 (R u96 Z822 96) 112),(R u112 Z2432 112),Z5183,(R (R (R (R Z7215 u21 21) u74 74) u83 83) u85 85)⟩,⟨Z1380,(R (R Z3152 u117 117) u121 121),Z5954,(R (R (R Z7489 u21 21) u83 83) u85 85)⟩,⟨(R u98 Z1749 98),Z3512,(R (R (R Z6486 u21 21) u85 85) u123 123),(R (R (R Z7671 u21 21) u85 85) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z7798 u118 118),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1899,Z3649,(R (R Z6696 u119 119) u123 123)⟩,⟨(R (R Z536 u3 3) u9 9),(R u48 Z2260 48),Z4854,(R (R (R Z6971 u21 21) u85 85) u89 89)⟩,⟨(R u116 Z1028 116),(R u112 Z2487 112),Z5264,(R (R (R Z7261 u74 74) u99 99) u119 119)⟩,⟨Z1508,(R u48 (R u32 Z3280 32) 48),Z6166,(R (R Z7537 u99 99) u123 123)⟩⟩,⟨⟨(R u65 Z225 65),Z1989,Z3708,(R Z6761 u74 74)⟩,⟨(R (R Z643 u5 5) u9 9),Z2335,Z5001,(R (R (R Z7113 u21 21) u85 85) u118 118)⟩,⟨(R u32 Z1218 32),(R (R Z2813 u51 51) u53 53),Z5526,(R (R (R (R Z7320 u21 21) u75 75) u83 83) u85 85)⟩,⟨(R u96 Z1558 96),Z3331,(R Z6290 u75 75),(R (R (R Z7603 u83 83) u99 99) u123 123)⟩⟩,⟨⟨Z309,(R u112 Z2076 112),Z3854,(R Z6815 u83 83)⟩,⟨Z739,(R u112 Z2376 112),Z5127,(R (R (R Z7186 u74 74) u75 75) u123 123)⟩,⟨Z1348,Z3005,Z5679,(R (R (R Z7366 u75 75) u99 99) u119 119)⟩,⟨(R u96 Z1647 96),Z3430,(R (R (R Z6450 u21 21) u85 85) u89 89),(R (R (R Z7652 u21 21) u85 85) u99 99)⟩⟩,⟨⟨Z404,(R u98 Z2176 98),Z3881,(R Z6864 u118 118)⟩,⟨(R u50 Z898 50),Z2453,Z5197,(R (R (R Z7223 u74 74) u83 83) u119 119)⟩,⟨(R (R (R (R Z1412 u75 75) u83 83) u89 89) u123 123),Z3158,Z6020,(R (R Z7496 u83 83) u118 118)⟩,⟨(R (R Z1786 u33 33) u51 51),Z3559,(R Z6506 u89 89),(R (R (R (R Z7680 u21 21) u85 85) u118 118) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1922 u97 97) u117 117),Z3663,(R (R Z6719 u21 21) u85 85)⟩,⟨Z588,(R u112 Z2279 112),Z4910,(R (R (R Z6980 u21 21) u85 85) u123 123)⟩,⟨Z1133,(R u116 (R u115 Z2662 115) 116),Z5272,(R (R Z7273 u74 74) u118 118)⟩,⟨(R Z1516 u85 85),(R u112 (R u96 Z3306 96) 112),(R (R Z6198 u74 74) u99 99),(R (R (R (R Z7569 u21 21) u83 83) u85 85) u99 99)⟩⟩,⟨⟨(R u65 Z238 65),Z2007,Z3763,(R Z6780 u83 83)⟩,⟨Z668,Z2340,Z5064,(R (R Z7119 u89 89) u99 99)⟩,⟨(R u96 Z1242 96),Z2946,Z5541,(R (R (R Z7330 u75 75) u83 83) u123 123)⟩,⟨(R u32 Z1574 32),Z3339,(R Z6330 u118 118),(R (R (R Z7623 u83 83) u118 118) u119 119)⟩⟩,⟨⟨Z332,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3861,(R (R Z6822 u21 21) u85 85)⟩,⟨Z770,(R u112 Z2388 112),Z5143,(R (R Z7204 u74 74) u89 89)⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R Z3025 u51 51) u57 57),Z5706,(R (R (R Z7411 u21 21) u83 83) u85 85)⟩,⟨(R u96 Z1651 96),Z3445,(R (R Z6462 u21 21) u85 85),(R (R (R Z7657 u21 21) u85 85) u99 99)⟩⟩,⟨⟨Z470,Z2203,Z4742,(R (R Z6901 u74 74) u75 75)⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R u112 Z2472 112),Z5216,(R (R (R (R Z7229 u21 21) u74 74) u85 85) u99 99)⟩,⟨(R u32 Z1430 32),Z3182,(R (R Z6054 u21 21) u85 85),(R (R (R Z7503 u21 21) u85 85) u99 99)⟩,⟨Z1818,Z3589,(R Z6574 u99 99),(R (R (R Z7687 u21 21) u85 85) u123 123)⟩⟩⟩,⟨⟨⟨Z158,(R Z1950 u34 34),Z3670,(R (R Z6736 u21 21) u85 85)⟩,⟨(R Z617 u74 74),Z2312,Z4919,(R (R Z7044 u74 74) u99 99)⟩,⟨(R Z1147 u118 118),(R u116 Z2674 116),Z5305,(R (R Z7305 u75 75) u123 123)⟩,⟨(R u32 Z1522 32),Z3320,(R Z6230 u74 74),(R (R (R (R Z7574 u21 21) u83 83) u85 85) u119 119)⟩⟩,⟨⟨Z263,(R u48 Z2044 48),Z3824,(R Z6801 u118 118)⟩,⟨Z678,(R u48 Z2349 48),Z5071,(R Z7153 u118 118)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R u50 Z2966 50),Z5587,(R (R (R (R Z7338 u21 21) u75 75) u85 85) u118 118)⟩,⟨(R u32 Z1582 32),Z3395,(R Z6366 u99 99),(R (R (R (R Z7634 u21 21) u85 85) u89 89) u99 99)⟩⟩,⟨⟨Z350,(R (R Z2134 u97 97) u121 121),Z3866,(R (R (R Z6827 u21 21) u85 85) u123 123)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u48 Z2411 48),Z5147,(R (R Z7211 u74 74) u119 119)⟩,⟨Z1370,Z3108,Z5743,(R (R (R Z7423 u21 21) u85 85) u89 89)⟩,⟨(R u96 Z1655 96),Z3503,(R (R (R Z6478 u21 21) u85 85) u119 119),(R (R (R Z7663 u21 21) u85 85) u119 119)⟩⟩,⟨⟨Z475,(R (R Z2237 u75 75) u99 99),Z4763,(R (R Z6906 u74 74) u89 89)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R u112 Z2476 112),Z5230,(R (R (R (R Z7234 u21 21) u74 74) u85 85) u119 119)⟩,⟨(R u96 Z1450 96),(R Z3210 u118 118),(R Z6082 u118 118),(R (R (R Z7508 u21 21) u85 85) u119 119)⟩,⟨(R u98 Z1859 98),Z3616,(R (R Z6596 u99 99) u123 123),(R (R Z7708 u89 89) u119 119)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12722 ok12722)
