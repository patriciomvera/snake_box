import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s33246 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342701) (lf 9076680881059448520742) (lf 57349)) (node (lf 30239321546759) (lf 6346436649659320827928) (lf 30239321546759) (lf 30239321546759)) (node (lf 1663051) (lf 294945) (lf 1663051) (lf 1663051)) (node (lf 2056427) (lf 7453367389375915655182) (lf 2056427) (lf 2056427))) (node (node (lf 900812294652559497) (lf 918823944382414872) (lf 891820483057057842) (lf 900812294652559497)) (node (lf 11879702697) (lf 981877088212811804) (lf 11879702697) (lf 11879702697)) (node (lf 13893198023) (lf 82472499068936) (lf 13893198023) (lf 13893198023)) (node (lf 9298262528114529304756) (lf 14094073938) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1187857) (lf 1116987276527599660) (lf 1108019656671527016) (lf 1187857)) (node (lf 12416639145) (lf 7600869298665473605672) (lf 12416639145) (lf 12416639145)) (node (lf 9003002018649834406084) (lf 7453124193896525578252) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3285391) (lf 10067181590) (lf 3285391) (lf 3285391))) (node (node (lf 119309428007063) (lf 116559171993684) (lf 119309428007063) (lf 119309428007063)) (node (lf 466993) (lf 981901280690208844) (lf 466993) (lf 466993)) (node (lf 9298154428528259072156) (lf 8707754992490189996044) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3227955) (lf 1126034055449444378) (lf 3227955) (lf 3227955)))) (node (node (node (lf 2483101701) (lf 3473785) (lf 1125991174495862822) (lf 2483101701)) (node (lf 89464347826477860678582280) (lf 6641611576436974796824) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8634058124478159274122) (lf 13557047370) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507057627309) (lf 945833994053369870) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 42334217674763) (lf 837759151358033948) (lf 129749620686898) (lf 42334217674763)) (node (lf 64325255864371) (lf 981901277468983324) (lf 64325255864371) (lf 64325255864371)) (node (lf 7583965257) (lf 891787497707962376) (lf 7583965257) (lf 7583965257)) (node (lf 136905641107641) (lf 1098986071150985284) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14161191059) (lf 927840490224205876) (lf 14161191059) (lf 14161191059)) (node (lf 11585104751533025091634) (lf 9298086847040151207976) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1777753) (lf 675616913275142156) (lf 1777753) (lf 1777753)) (node (lf 3293453) (lf 882787997316579350) (lf 3293453) (lf 3293453))) (node (node (lf 33537051025421) (lf 5829855753602429288464) (lf 33537051025421) (lf 33537051025421)) (node (lf 1630403) (lf 747672307484598280) (lf 1630403) (lf 1630403)) (node (lf 761945) (lf 81373390323726) (lf 761945) (lf 761945)) (node (lf 3547567) (lf 108856349179940) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617368583) (lf 3383707) (lf 129755526299716) (lf 2617368583)) (node (lf 11068532865974057410572) (lf 7379535382582227583000) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 112713566560397) (lf 134149076582450) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 1098960782383546390) (lf 1974385) (lf 1974385))) (node (node (lf 112710479126669) (lf 900809546275553310) (lf 1107993268392362052) (lf 112710479126669)) (node (lf 34638307680295) (lf 981877088347029534) (lf 34638307680295) (lf 34638307680295)) (node (lf 22683484243) (lf 107761266884616) (lf 22683484243) (lf 22683484243)) (node (lf 9298289549712696230074) (lf 82465788215318) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 7822230220957683957892) (lf 1135007172595253302) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8389107757) (lf 900815588757667886) (lf 8389107757) (lf 8389107757)) (node (lf 16711884953) (lf 7231871351402665394188) (lf 16711884953) (lf 16711884953)) (node (lf 3195163) (lf 107756703219738) (lf 3195163) (lf 3195163))) (node (node (lf 17044242358287) (lf 7379454313390888255504) (lf 17044242358287) (lf 17044242358287)) (node (lf 8412670172895966150788) (lf 747686058359308302) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925349) (lf 1098956382188814350) (lf 1925349) (lf 1925349)) (node (lf 3260747) (lf 111057654333476) (lf 3260747) (lf 3260747)))) (node (node (node (lf 79791760533807327459983364) (lf 1080953530431176720) (lf 137452510462026) (lf 79791760533807327459983364)) (node (lf 105015105872015) (lf 8855392002071987912728) (lf 105015105872015) (lf 105015105872015)) (node (lf 1695823) (lf 7231763262812585050120) (lf 1695823) (lf 1695823)) (node (lf 66528305913909) (lf 137448886583332) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 81605370651179753903570950) (lf 92369916182568) (lf 1062960569982451786) (lf 81605370651179753903570950)) (node (lf 855785096552431766) (lf 7822320294045380313118) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 119311307530437) (lf 891787499989942280) (lf 119311307530437) (lf 119311307530437)) (node (lf 1139544861982818492) (lf 91269531746326) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 100615985504407) (lf 1080973872671359048) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228309039) (lf 981896881435672634) (lf 4228309039) (lf 4228309039)) (node (lf 6241820749) (lf 882782497342373900) (lf 6241820749) (lf 6241820749)) (node (lf 3195173) (lf 13556596762) (lf 3195173) (lf 3195173))) (node (node (lf 270367) (lf 981870490874511384) (lf 270367) (lf 270367)) (node (lf 57729796874309) (lf 10805739624) (lf 57729796874309) (lf 57729796874309)) (node (lf 974919) (lf 9529868302) (lf 974919) (lf 974919)) (node (lf 3490133) (lf 11140923430) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1138821) (lf 3457393) (lf 8707755006783841157158) (lf 1138821)) (node (lf 95668787273890) (lf 6862945483724127797272) (lf 95668787273890) (lf 95668787273890)) (node (lf 181424519471114) (lf 11141390374) (lf 181424519471114) (lf 181424519471114)) (node (lf 68727060930637) (lf 7453376396575170412558) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5033271307) (lf 89620398915608) (lf 1062957271447273522) (lf 5033271307)) (node (lf 11879686289) (lf 981883685282676764) (lf 11879686289) (lf 11879686289)) (node (lf 14966972615) (lf 675614717875765256) (lf 14966972615) (lf 14966972615)) (node (lf 7986667575) (lf 16509993078) (lf 7986667575) (lf 7986667575))) (node (node (lf 82209907429036952849072140) (lf 837765199141748782) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416622745) (lf 7600896320263237877800) (lf 12416622745) (lf 12416622745)) (node (lf 9003002017000365523092) (lf 9002650696090946486284) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3350935) (lf 137449020801046) (lf 3350935) (lf 3350935))) (node (node (lf 7969714099905612644488) (lf 1135023665269669972) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1564861) (lf 9298239993616737894484) (lf 1564861) (lf 1564861)) (node (lf 6375989279) (lf 9002920912068589207564) (lf 6375989279) (lf 6375989279)) (node (lf 3391797) (lf 91266444738596) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630814725) (lf 3219847) (lf 13288128562) (lf 4630814725)) (node (lf 828759099802173576) (lf 7600842268271616311320) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 42336231399437) (lf 852001) (lf 42336231399437) (lf 42336231399437)) (node (lf 9298240007368016167116) (lf 1098956382189453326) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 24740957888517) (lf 954852741669879836) (lf 1108019656671526962) (lf 24740957888517)) (node (lf 11363464596172608782372) (lf 1080983767806246940) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14027448521) (lf 1107960283042971656) (lf 14027448521) (lf 14027448521)) (node (lf 136905573990584) (lf 1107994369917370438) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 99516071190675) (lf 1080962877555081268) (lf 99516071190675) (lf 99516071190675)) (node (lf 137451705696443) (lf 1134999473396301864) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973401625) (lf 76968230076428) (lf 5973401625) (lf 5973401625)) (node (lf 3440913) (lf 909809595080851478) (lf 3440913) (lf 3440913))) (node (node (lf 10478164998020239958042) (lf 7822104113566684741648) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 46734412161093) (lf 909815644542287880) (lf 46734412161093) (lf 46734412161093)) (node (lf 106390194915959185433296928) (lf 81373390766094) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3260741) (lf 135247849472036) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4765048839) (lf 756694357259911184) (lf 111063962566726) (lf 4765048839)) (node (lf 103365905588364) (lf 7822320290746845429784) (lf 103365905588364) (lf 103365905588364)) (node (lf 130306155323589) (lf 135247849914401) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175177937) (lf 9932963866) (lf 16175177937) (lf 16175177937))) (node (node (lf 6346382602072256233604) (lf 119857707466782) (lf 7748542346939895201862) (lf 6346382602072256233604)) (node (lf 65424633258007) (lf 981879287370317854) (lf 65424633258007) (lf 65424633258007)) (node (lf 981901281160872082) (lf 9127657480) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 114852675792889672658419772) (lf 82470351618070) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 30238650343447) (lf 954865386523361338) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685107357) (lf 9298239972726016966702) (lf 12685107357) (lf 12685107357)) (node (lf 138003542139083) (lf 8707610877302113878028) (lf 138003542139083) (lf 138003542139083)) (node (lf 3326235) (lf 135247849357338) (lf 3326235) (lf 3326235))) (node (node (lf 52228882915343) (lf 7379481334988652527632) (lf 52228882915343) (lf 52228882915343)) (node (lf 5839069255) (lf 891801246435426318) (lf 5839069255) (lf 5839069255)) (node (lf 1990891) (lf 891790796242845710) (lf 1990891) (lf 1990891)) (node (lf 3457357) (lf 1108000964973576228) (lf 3457357) (lf 3457357)))) (node (node (node (lf 79791760605869320014209028) (lf 734173610880778264) (lf 135254024044626) (lf 79791760605869320014209028)) (node (lf 1450033) (lf 1116976278525362200) (lf 1450033) (lf 1450033)) (node (lf 43435743043599) (lf 675621317093015560) (lf 43435743043599) (lf 43435743043599)) (node (lf 1675407238955171892) (lf 891803995617148966) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 96216999387275) (lf 1134999476013858856) (lf 9224434997425697816650) (lf 96216999387275)) (node (lf 1107989974220062870) (lf 9150485867354883948574) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 134705007206611) (lf 1098953083654569992) (lf 134705007206611) (lf 134705007206611)) (node (lf 2056383) (lf 7453232285785140805654) (lf 2056383) (lf 2056383))) (node (node (lf 100065759912082) (lf 927853684363739212) (lf 100065759912082) (lf 100065759912082)) (node (lf 12819325103) (lf 1080983769819512890) (lf 12819325103) (lf 12819325103)) (node (lf 6241755165) (lf 76972793675788) (lf 6241755165) (lf 6241755165)) (node (lf 3326245) (lf 16375513114) (lf 3326245) (lf 3326245))) (node (node (lf 1319071) (lf 6641539518842936737816) (lf 1319071) (lf 1319071)) (node (lf 119310502125765) (lf 10067386390) (lf 119310502125765) (lf 119310502125765)) (node (lf 7584161865) (lf 115458251046926) (lf 7584161865) (lf 7584161865)) (node (lf 3473751) (lf 137450094542886) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1204363) (lf 3178869) (lf 9002920926362240368678) (lf 1204363)) (node (lf 26940786663461) (lf 7822176175558769311768) (lf 26940786663461) (lf 26940786663461)) (node (lf 129207314784459) (lf 1318962) (lf 129207314784459) (lf 129207314784459)) (node (lf 1639371844329504812) (lf 9002902898769591320590) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 9597722763) (lf 1116982327987077144) (lf 108858631045170) (lf 9597722763)) (node (lf 16174686353) (lf 7822320292945868685340) (lf 16174686353) (lf 16174686353)) (node (lf 1712209) (lf 747672307484540936) (lf 1712209) (lf 1712209)) (node (lf 2039929) (lf 111060607123506) (lf 2039929) (lf 2039929))) (node (node (lf 97316511015049) (lf 954858789453594670) (lf 97316511015049) (lf 97316511015049)) (node (lf 16711622809) (lf 7822320299542938452008) (lf 16711622809) (lf 16711622809)) (node (lf 65426781003847) (lf 81373256105996) (lf 65426781003847) (lf 65426781003847)) (node (lf 3514795) (lf 945838390623223830) (lf 3514795) (lf 3514795))) (node (node (lf 32437673631771) (lf 138549404860502) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548473) (lf 10805739649) (lf 1548473) (lf 1548473)) (node (lf 1827023) (lf 9003074034455920082956) (lf 1827023) (lf 1827023)) (node (lf 3391803) (lf 13288128548) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000375941) (lf 3342715) (lf 15838576690) (lf 10000375941)) (node (lf 828759099802173576) (lf 9150368770466037219352) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 59928551661581) (lf 16375513121) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298226494919463764140) (lf 747680011448008726) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 81000834017446539126980612) (lf 1080953531236483100) (lf 909834883848290372) (lf 81000834017446539126980612)) (node (lf 134702859460757) (lf 6346436652957855711262) (lf 134702859460757) (lf 134702859460757)) (node (lf 16174948557) (lf 7305658325498614562824) (lf 16174948557) (lf 16174948557)) (node (lf 207816020156474) (lf 1098989369685868618) (lf 207816020156474) (lf 207816020156474))) (node (node (lf 117108525703317) (lf 900819991971561526) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094124085) (lf 7527109346167288709164) (lf 4094124085) (lf 4094124085)) (node (lf 8120901705) (lf 945832893064888332) (lf 8120901705) (lf 8120901705)) (node (lf 3211543) (lf 9076743922658138800150) (lf 3211543) (lf 3211543))) (node (node (lf 121506572181645) (lf 5829873768000938803216) (lf 121506572181645) (lf 121506572181645)) (node (lf 1459208065542299652) (lf 88520081571852) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1826977) (lf 82472901722126) (lf 1826977) (lf 1826977)) (node (lf 3227975) (lf 1107993268392067108) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13745036271621) (lf 837759150552727568) (lf 134153707094086) (lf 13745036271621)) (node (lf 1062952877965025420) (lf 9298059816646293913624) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 130305886822541) (lf 630578717978099720) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846332147) (lf 107762072191012) (lf 16846332147) (lf 16846332147))) (node (node (lf 7527046286980775231620) (lf 810740302842593320) (lf 945864780378947654) (lf 7527046286980775231620)) (node (lf 93696104730989123407757334) (lf 981883685416894494) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1744981) (lf 137448081276936) (lf 1744981) (lf 1744981)) (node (lf 139105067245805) (lf 82466727821334) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 30238650327047) (lf 1080966176089964602) (lf 30238650327047) (lf 30238650327047)) (node (lf 16980091061) (lf 900818887292551220) (lf 16980091061) (lf 16980091061)) (node (lf 138003407855819) (lf 108861046964236) (lf 138003407855819) (lf 138003407855819)) (node (lf 3473693) (lf 891803990382395418) (lf 3473693) (lf 3473693))) (node (node (lf 86441664369572614550798358) (lf 900799096083251216) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12027664488512367419398) (lf 10805739546) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1089999767986520226) (lf 1107963581577854990) (lf 1089999767986520226) (lf 1089999767986520226)) (node (lf 3162451) (lf 1108015258624950308) (lf 3162451) (lf 3162451)))) (node (node (node (lf 92919001391241) (lf 774708756306296856) (lf 16509747304) (lf 92919001391241)) (node (lf 7583703087) (lf 7379409283991684235292) (lf 7583703087) (lf 7583703087)) (node (lf 12322848423588720590862) (lf 81372987670536) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 136905641205973) (lf 1062940781457539110) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 113810124955787) (lf 837764099630121004) (lf 1062964968028962898) (lf 113810124955787)) (node (lf 3825655833) (lf 981901277603201054) (lf 3825655833) (lf 3825655833)) (node (lf 134704470319253) (lf 666610819571761164) (lf 134704470319253) (lf 134704470319253)) (node (lf 1056893) (lf 9002758787979561713686) (lf 1056893) (lf 1056893))) (node (node (lf 10330573015638421454856) (lf 1080976071694614604) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12819292319) (lf 8855365006862502707272) (lf 12819292319) (lf 12819292319)) (node (lf 16980353243) (lf 7305793435686459179020) (lf 16980353243) (lf 16980353243)) (node (lf 3440941) (lf 134148203626522) (lf 3440941) (lf 3440941))) (node (node (lf 1368227) (lf 7526983234382605828120) (lf 1368227) (lf 1368227)) (node (lf 114912455598217) (lf 270362) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047028777) (lf 135249460641806) (lf 7047028777) (lf 7047028777)) (node (lf 3440993) (lf 91266444836902) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597587) (lf 3375481) (lf 9076743931454231822374) (lf 1597587)) (node (lf 57727112241161) (lf 9297915701458217795608) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634058124478226456770) (lf 13288874054) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 139104396091621) (lf 8707773007988211138574) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1155085) (lf 774708756574732316) (lf 1062960569982206002) (lf 1155085)) (node (lf 168229171789875) (lf 9298059818845317169180) (lf 168229171789875) (lf 168229171789875)) (node (lf 5436465169) (lf 747672307484622856) (lf 5436465169) (lf 5436465169)) (node (lf 113643749955257345633878072) (lf 134150351650866) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 7674638256168252850316) (lf 819754099167117364) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 34638576115739) (lf 9150485872852442087464) (lf 34638576115739) (lf 34638576115739)) (node (lf 65426780905495) (lf 1062930885316018188) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227913) (lf 1107967979624480790) (lf 3227913) (lf 3227913))) (node (node (lf 1270031589472165898) (lf 1117024659922944112) (lf 1270031589472165898) (lf 1270031589472165898)) (node (lf 1515681) (lf 88520619261960) (lf 1515681) (lf 1515681)) (node (lf 778329) (lf 81373390127118) (lf 778329) (lf 778329)) (node (lf 3440961) (lf 15838576676) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1543577607) (lf 3441021) (lf 108864805060676) (lf 1543577607)) (node (lf 59926672416805) (lf 7379517368183718068248) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306155323595) (lf 16510099574) (lf 130306155323595) (lf 130306155323595)) (node (lf 16174932143) (lf 891795199524126742) (lf 16174932143) (lf 16174932143))) (node (node (lf 112710479093899) (lf 810737553727979550) (lf 945863680867319876) (lf 112710479093899)) (node (lf 134153036538004) (lf 6862945487022662680606) (lf 134153036538004) (lf 134153036538004)) (node (lf 16174948497) (lf 9002758780282980319240) (lf 16174948497) (lf 16174948497)) (node (lf 16980599003) (lf 134150351650920) (lf 16980599003) (lf 16980599003))) (node (node (lf 6641530511650192507012) (lf 100066497577014) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4094074925) (lf 981886985025568814) (lf 4094074925) (lf 4094074925)) (node (lf 16711885013) (lf 891789696731217932) (lf 16711885013) (lf 16711885013)) (node (lf 3424537) (lf 1125982378402840598) (lf 3424537) (lf 3424537))) (node (node (lf 990895282853224596) (lf 6346391609265000529936) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 8412670172896167502018) (lf 88520082128908) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1777873) (lf 9529671694) (lf 1777873) (lf 1777873)) (node (lf 3539273) (lf 108858631045156) (lf 3539273) (lf 3539273)))) (node (node (node (lf 40133852274697) (lf 927831143100301328) (lf 13556842570) (lf 40133852274697)) (node (lf 1360121175480778766) (lf 8855364980474223640600) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 8707800064226900869260) (lf 9224002615577585745928) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16846315731) (lf 9932963876) (lf 16846315731) (lf 16846315731))) (node (node (lf 43432789811215) (lf 900827139132686376) (lf 1098987168515031110) (lf 43432789811215)) (node (lf 105015642742935) (lf 981886983951826974) (lf 105015642742935) (lf 105015642742935)) (node (lf 64327135158341) (lf 1107960283043086344) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664527069) (lf 82470351699990) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10256632915856673923078) (lf 927851487487967304) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1564735) (lf 900819986804178998) (lf 1564735) (lf 1564735)) (node (lf 1126021967399051466) (lf 129751768203276) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3440927) (lf 1125991174495322138) (lf 3440927) (lf 3440927))) (node (node (lf 999887088878010510) (lf 5829873772398985314328) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1646665) (lf 1212449) (lf 1646665) (lf 1646665)) (node (lf 134156258156740) (lf 7453232281387094294542) (lf 134156258156740) (lf 134156258156740)) (node (lf 3293523) (lf 107763280150566) (lf 3293523) (lf 3293523)))) (node (node (node (lf 756688309946753156) (lf 819744752580083736) (lf 137454792163436) (lf 756688309946753156)) (node (lf 3288670225) (lf 7379454319987958022172) (lf 3288670225) (lf 3288670225)) (node (lf 14027448519) (lf 1098959682066612232) (lf 14027448519) (lf 14027448519)) (node (lf 9298276040563618513108) (lf 1212466) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 927828394321764490) (lf 954857689941966892) (lf 9076897078030818508882) (lf 927828394321764490)) (node (lf 3825541145) (lf 1135026963469008926) (lf 3825541145) (lf 3825541145)) (node (lf 134705007206597) (lf 78074720927756) (lf 134705007206597) (lf 134705007206597)) (node (lf 3195139) (lf 107762206408726) (lf 3195139) (lf 3195139))) (node (node (lf 84122774184073) (lf 113260637110350) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564831) (lf 9298113886230101524552) (lf 1564831) (lf 1564831)) (node (lf 14832803997) (lf 9076680866765797359628) (lf 14832803997) (lf 14832803997)) (node (lf 3457327) (lf 1098989367538040858) (lf 3457327) (lf 3457327))) (node (node (lf 1315079681179164676) (lf 981871590386155544) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 936859236700815496) (lf 115459526115354) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 66527500509225) (lf 78072305303566) (lf 66527500509225) (lf 66527500509225)) (node (lf 3539297) (lf 7305793449980110340134) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 90117) (lf 3285391) (lf 9224254833649393369126) (lf 90117)) (node (lf 3691323431) (lf 6420223625954293252120) (lf 3691323431) (lf 3691323431)) (node (lf 181424653697099) (lf 1318948) (lf 181424653697099) (lf 181424653697099)) (node (lf 1925323) (lf 882783599270068238) (lf 1925323) (lf 1925323))) (node (node (lf 1138699) (lf 927831143637172248) (lf 909834881834975282) (lf 1138699)) (node (lf 11879702673) (lf 9297915703657241051164) (lf 11879702673) (lf 11879702673)) (node (lf 113813078204559) (lf 675614714251886600) (lf 113813078204559) (lf 113813078204559)) (node (lf 9298276040562678857908) (lf 1212520) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 9346855575561) (lf 1135001675037114412) (lf 1126035154961088616) (lf 9346855575561)) (node (lf 12416639129) (lf 7379517376979811090472) (lf 12416639129) (lf 12416639129)) (node (lf 8117540287063797563540) (lf 7748272099076415275020) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3293443) (lf 129752439291926) (lf 3293443) (lf 3293443))) (node (node (lf 101715094446217) (lf 119860995842132) (lf 101715094446217) (lf 101715094446217)) (node (lf 1056825) (lf 8855392031758801862734) (lf 1056825) (lf 1056825)) (node (lf 1826911) (lf 9002902897670079692812) (lf 1826911) (lf 1826911)) (node (lf 3277107) (lf 11140382756) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4630585349) (lf 3506553) (lf 9076861025044543668262) (lf 4630585349)) (node (lf 89464347826477860678565896) (lf 6715398552731947221016) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1679437) (lf 14093533217) (lf 1679437) (lf 1679437)) (node (lf 139104127590573) (lf 9076743918260092289038) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 24740957921293) (lf 900809546141335580) (lf 134148204068914) (lf 24740957921293)) (node (lf 33538661834789) (lf 8855392004271011168284) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436416017) (lf 909801896485879816) (lf 5436416017) (lf 5436416017)) (node (lf 136905708437720) (lf 945864783331737670) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 14161207443) (lf 954862087988478004) (lf 14161207443) (lf 14161207443)) (node (lf 12752224443) (lf 9298113868637915480104) (lf 12752224443) (lf 12752224443)) (node (lf 5973401685) (lf 7231799293808627335180) (lf 5973401685) (lf 5973401685)) (node (lf 3326221) (lf 9076680872263355498518) (lf 3326221) (lf 3326221))) (node (node (lf 51129237069837) (lf 6641512492847125954576) (lf 51129237069837) (lf 51129237069837)) (node (lf 1663171) (lf 747672313591545864) (lf 1663171) (lf 1663171)) (node (lf 761937) (lf 891794099609845774) (lf 761937) (lf 761937)) (node (lf 3178821) (lf 111055640870948) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4764852231) (lf 734170311808974864) (lf 134153572876356) (lf 4764852231)) (node (lf 90673421238059478307602444) (lf 837753099346460696) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306960629963) (lf 909835987185123398) (lf 130306960629963) (lf 130306960629963)) (node (lf 13577380161132188794928) (lf 1107967981638303766) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 112711552868493) (lf 900827138461597726) (lf 1126007667170279492) (lf 112711552868493)) (node (lf 65425170161715) (lf 9150341752166807830558) (lf 65425170161715) (lf 65425170161715)) (node (lf 22683500627) (lf 108860778528776) (lf 22683500627) (lf 22683500627)) (node (lf 2072701) (lf 747680004065935382) (lf 2072701) (lf 2072701))) (node (node (lf 7822230220957885309060) (lf 900822190994817082) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8389107741) (lf 981894681607077934) (lf 8389107741) (lf 8389107741)) (node (lf 1117012018828214424) (lf 7305658327697637818380) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 3244315) (lf 115454224138266) (lf 3244315) (lf 3244315))) (node (node (lf 34636696870935) (lf 7600815242275805528080) (lf 34636696870935) (lf 34636696870935)) (node (lf 1630279) (lf 9529729038) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 9529753614) (lf 1990885) (lf 1990885)) (node (lf 3293515) (lf 1107996566926999588) (lf 3293515) (lf 3293515)))) (node (node (node (lf 79791760605864921497911300) (lf 1116982327450206224) (lf 14093713490) (lf 79791760605864921497911300)) (node (lf 12819226791) (lf 9298113859841822457880) (lf 12819226791) (lf 12819226791)) (node (lf 44535523139655) (lf 7305550239107557474312) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727329169461) (lf 11141283878) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 81605370723245044590043142) (lf 119858043052072) (lf 1098989367538286666) (lf 81605370723245044590043142)) (node (lf 1107989974287311014) (lf 900806792664645662) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 134704738771155) (lf 909801898499457032) (lf 134704738771155) (lf 134704738771155)) (node (lf 2056439) (lf 747680004871340054) (lf 2056439) (lf 2056439))) (node (node (lf 100615985488019) (lf 1080973874818842696) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228309023) (lf 981897980947316794) (lf 4228309023) (lf 4228309023)) (node (lf 8389369941) (lf 891789696731332620) (lf 8389369941) (lf 8389369941)) (node (lf 3227941) (lf 14093533210) (lf 3227941) (lf 3227941))) (node (node (lf 270365) (lf 6198817661073102192664) (lf 270365) (lf 270365)) (node (lf 57729259970569) (lf 135249863385206) (lf 57729259970569) (lf 57729259970569)) (node (lf 974887) (lf 107761669537806) (lf 974887) (lf 974887)) (node (lf 3539285) (lf 129753513033766) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 9002902911963730853926) (lf 1204357)) (node (lf 100066833784994) (lf 7379454317788934766616) (lf 100066833784994) (lf 100066833784994)) (node (lf 181424653688842) (lf 909818394999078950) (lf 181424653688842) (lf 181424653688842)) (node (lf 68727060930605) (lf 7748524301755060109326) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1812062219) (lf 107212584960024) (lf 1107993268392067122) (lf 1812062219)) (node (lf 16174686381) (lf 981884784794320924) (lf 16174686381) (lf 16174686381)) (node (lf 122609439662223) (lf 9002686722688942260232) (lf 122609439662223) (lf 122609439662223)) (node (lf 16712130803) (lf 16778428538) (lf 16712130803) (lf 16712130803))) (node (node (lf 82209907429036952849072136) (lf 900815593925050414) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16711622837) (lf 981886984622915624) (lf 16711622837) (lf 16711622837)) (node (lf 9003002018649834291348) (lf 81373255991308) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3416479) (lf 882787994900512790) (lf 3416479) (lf 3416479))) (node (node (lf 7969822190145161576596) (lf 14631067734) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1564857) (lf 1135039055815114838) (lf 1564857) (lf 1564857)) (node (lf 14967070927) (lf 8707809035685718540300) (lf 14967070927) (lf 14967070927)) (node (lf 3424565) (lf 1107976775717404708) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9463472261) (lf 3244411) (lf 13556596786) (lf 9463472261)) (node (lf 101166882300070) (lf 7822203197156533583896) (lf 101166882300070) (lf 101166882300070)) (node (lf 59929625469003) (lf 1319016) (lf 59929625469003) (lf 59929625469003)) (node (lf 9298240007368016167084) (lf 1107963581578412046) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 42334217805837) (lf 89620667351068) (lf 7748524331441874059332) (lf 42334217805837)) (node (lf 11363716799950966136882) (lf 1117012564825276444) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16174948559) (lf 91268592222216) (lf 16174948559) (lf 16174948559)) (node (lf 2056315) (lf 945866982354993226) (lf 2056315) (lf 2056315))) (node (node (lf 117108257235091) (lf 1116991674574110772) (lf 117108257235091) (lf 117108257235091)) (node (lf 16778756283) (lf 9298239969427482083368) (lf 16778756283) (lf 16778756283)) (node (lf 5973385289) (lf 9395453964) (lf 5973385289) (lf 5973385289)) (node (lf 3457297) (lf 9002920917566147346454) (lf 3457297) (lf 3457297))) (node (node (lf 85837127663781805736280076) (lf 684626313969074192) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 42336097181701) (lf 74773770280968) (lf 42336097181701) (lf 42336097181701)) (node (lf 1827037) (lf 1062930885450235918) (lf 1827037) (lf 1827037)) (node (lf 3293509) (lf 137447141163044) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1122313) (lf 774708755769425936) (lf 115462009143366) (lf 1122313)) (node (lf 129754989985965) (lf 900803494129762328) (lf 129754989985965) (lf 129754989985965)) (node (lf 130306155323533) (lf 5239505895649074839560) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177905) (lf 91269397528612) (lf 16175177905) (lf 16175177905))) (node (node (lf 7526974222789667537028) (lf 1134996726899245086) (lf 909835983359918150) (lf 7526974222789667537028)) (node (lf 65425170161687) (lf 7379481342685233922078) (lf 65425170161687) (lf 65425170161687)) (node (lf 1089987672217763986) (lf 129751499767816) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 114852675792889672658288700) (lf 1107967979624284182) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 47830836387863) (lf 102265520832570) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980091067) (lf 7379517383576880857140) (lf 16980091067) (lf 16980091067)) (node (lf 122610245066955) (lf 9076545758776975998988) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375389) (lf 137447141048346) (lf 3375389) (lf 3375389))) (node (node (lf 52231030431771) (lf 981886983012302864) (lf 52231030431771) (lf 52231030431771)) (node (lf 4899528711) (lf 909815644944941070) (lf 4899528711) (lf 4899528711)) (node (lf 1925283) (lf 909805195020763150) (lf 1925283) (lf 1925283)) (node (lf 3490125) (lf 1126015363751493668) (lf 3490125) (lf 3490125)))) (node (node (node (lf 92918464454789) (lf 878288798956634136) (lf 137453047332946) (lf 92918464454789)) (node (lf 3288719405) (lf 9298239960631389061144) (lf 3288719405) (lf 3288719405)) (node (lf 52232104534031) (lf 81372987555848) (lf 52232104534031) (lf 52232104534031)) (node (lf 134706483601589) (lf 909818394126663718) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 96217938927759) (lf 783720904101576748) (lf 9076897073632771997770) (lf 96217938927759)) (node (lf 1515577) (lf 9298059819944828796958) (lf 1515577) (lf 1515577)) (node (lf 121510330785941) (lf 1107960283043528712) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023647) (lf 7748380190965030502422) (lf 2023647) (lf 2023647))) (node (node (lf 100066162573463) (lf 954875282128011340) (lf 100066162573463) (lf 100066162573463)) (node (lf 12819325087) (lf 1117012566838542394) (lf 12819325087) (lf 12819325087)) (node (lf 8389369885) (lf 1062926485121548300) (lf 8389369885) (lf 8389369885)) (node (lf 3424553) (lf 16509747226) (lf 3424553) (lf 3424553))) (node (node (lf 1319069) (lf 6715326495137909162008) (lf 1319069) (lf 1319069)) (node (lf 110514274869385) (lf 1107967980363235350) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584161833) (lf 9530310670) (lf 7584161833) (lf 7584161833)) (node (lf 3318163) (lf 882796790993535014) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335435) (lf 3277173) (lf 9076707902657212792870) (lf 1335435)) (node (lf 31338833174565) (lf 756688306053644312) (lf 31338833174565) (lf 31338833174565)) (node (lf 120410282221707) (lf 13153894433) (lf 120410282221707) (lf 120410282221707)) (node (lf 1639378441399271468) (lf 9076689875064563744782) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 13624254603) (lf 1134996726496591896) (lf 1098987168514752562) (lf 13624254603)) (node (lf 32439284441139) (lf 900805693153017884) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465229) (lf 9127018504) (lf 5436465229) (lf 5436465229)) (node (lf 66528440393833) (lf 115458653700146) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 114910844559503) (lf 95668451065902) (lf 114910844559503) (lf 114910844559503)) (node (lf 1531963) (lf 900812290222784552) (lf 1531963) (lf 1531963)) (node (lf 47834326425623) (lf 882786900220870668) (lf 47834326425623) (lf 47834326425623)) (node (lf 3547567) (lf 82470351814678) (lf 3547567) (lf 3547567))) (node (node (lf 32437539397643) (lf 131956026400880) (lf 32437539397643) (lf 32437539397643)) (node (lf 1548465) (lf 10805583898) (lf 1548465) (lf 1548465)) (node (lf 14966972575) (lf 9076861010750892507148) (lf 14966972575) (lf 14966972575)) (node (lf 3350935) (lf 13556596772) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3375485) (lf 16375513138) (lf 13221601413)) (node (lf 101166882300040) (lf 7379508360984463310872) (lf 101166882300040) (lf 101166882300040)) (node (lf 100344827939109294114947084) (lf 16375881844) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298240007367613317292) (lf 10067542038) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 81000834017453136196747268) (lf 1134996726765027356) (lf 9002920942854914785348) (lf 81000834017453136196747268)) (node (lf 103366442524820) (lf 6420223629252828135454) (lf 103366442524820) (lf 103366442524820)) (node (lf 14027432081) (lf 7453232278088559411208) (lf 14027432081) (lf 14027432081)) (node (lf 25368158266) (lf 1107996568940625994) (lf 25368158266) (lf 25368158266))) (node (node (lf 117108257235077) (lf 918834390481076278) (lf 117108257235077) (lf 117108257235077)) (node (lf 4094124077) (lf 981886984891351084) (lf 4094124077) (lf 4094124077)) (node (lf 5973286937) (lf 76972793479180) (lf 5973286937) (lf 5973286937)) (node (lf 3277079) (lf 1062931982680129558) (lf 3277079) (lf 3277079))) (node (node (lf 121508719730837) (lf 6198808649475800924176) (lf 121508719730837) (lf 121508719730837)) (node (lf 1459212463588810756) (lf 9395511308) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1810649) (lf 7305586271203111387150) (lf 1810649) (lf 1810649)) (node (lf 3260743) (lf 1126007667169984548) (lf 3260743) (lf 3260743)))) (node (node (node (lf 22541129293829) (lf 900809545336029200) (lf 135253218738246) (lf 22541129293829)) (node (lf 1433647) (lf 7822347312344609701912) (lf 1433647) (lf 1433647)) (node (lf 130306960629901) (lf 7231754255613330292744) (lf 130306960629901) (lf 130306960629901)) (node (lf 16443662547) (lf 108861583835172) (lf 16443662547) (lf 16443662547))) (node (node (lf 7527046286980976582788) (lf 819747502097350696) (lf 9002956972751445442630) (lf 7527046286980976582788)) (node (lf 101717107859607) (lf 7379517371482252951582) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972369477) (lf 882780298319118344) (lf 48933972369477) (lf 48933972369477)) (node (lf 139105067245789) (lf 891795194289356822) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 47830836371463) (lf 1116994973108994106) (lf 47830836371463) (lf 47830836371463)) (node (lf 12684992669) (lf 7379535399074901999670) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029675210) (lf 111060070252556) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3490077) (lf 91266444738586) (lf 3490077) (lf 3490077))) (node (node (lf 86441664369572614550765582) (lf 8855337954478412857360) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 113263121064130) (lf 10805739556) (lf 113263121064130) (lf 113263121064130)) (node (lf 16443613413) (lf 91268994875406) (lf 16443613413) (lf 16443613413)) (node (lf 3195219) (lf 1108019656671526948) (lf 3195219) (lf 3195219)))) (node (node (node (lf 110511187435657) (lf 783715955561054232) (lf 16778215528) (lf 110511187435657)) (node (lf 3288703017) (lf 7526983236581629083676) (lf 3288703017) (lf 3288703017)) (node (lf 114912858300615) (lf 882786899952435208) (lf 114912858300615) (lf 114912858300615)) (node (lf 136905641074869) (lf 1098969578476568614) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 113811198697611) (lf 900814494413422636) (lf 1098993765584797778) (lf 113811198697611)) (node (lf 8120639543) (lf 119857371332638) (lf 8120639543) (lf 8120639543)) (node (lf 134704738771141) (lf 5534662810227242549260) (lf 134704738771141) (lf 134704738771141)) (node (lf 1056889) (lf 9076545764274534137878) (lf 1056889) (lf 1056889))) (node (node (lf 10330573028833030774806) (lf 1117004868713644108) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1564855) (lf 954873077937373256) (lf 1564855) (lf 1564855)) (node (lf 14832853149) (lf 7453367388276404027404) (lf 14832853149) (lf 14832853149)) (node (lf 3457325) (lf 107759119400986) (lf 3457325) (lf 3457325))) (node (node (lf 29140078370853) (lf 7600770210677578252312) (lf 29140078370853) (lf 29140078370853)) (node (lf 119310502109321) (lf 1318938) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642313) (lf 137448483930126) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473761) (lf 1062940778772709414) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 873787397950750852) (lf 3408249) (lf 1062940778773151782) (lf 873787397950750852)) (node (lf 26940786647049) (lf 7527046284777389129752) (lf 26940786647049) (lf 26940786647049)) (node (lf 8043708269824413548682) (lf 13288611910) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507057823917) (lf 9002920913168100835342) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 42332338626571) (lf 783715955829489692) (lf 1107996566926999602) (lf 42332338626571)) (node (lf 168229171806259) (lf 981896879422406684) (lf 168229171806259) (lf 168229171806259)) (node (lf 5436448841) (lf 9127100424) (lf 5436448841) (lf 5436448841)) (node (lf 136905775554777) (lf 909834886801080388) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 7674638256168252850312) (lf 837768497676632116) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 67624193450035) (lf 9298059825442386935848) (lf 67624193450035) (lf 67624193450035)) (node (lf 103366625961301253300994070) (lf 1098959682335047692) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3260681) (lf 7305793441184017317910) (lf 3260681) (lf 3260681))) (node (node (lf 1270046982634954762) (lf 1135039058432458864) (lf 1270046982634954762) (lf 1270046982634954762)) (node (lf 1450145) (lf 88519813054472) (lf 1450145) (lf 1450145)) (node (lf 778321) (lf 81373390209038) (lf 778321) (lf 778321)) (node (lf 3473729) (lf 16375513124) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2617319431) (lf 3473789) (lf 111063828348996) (lf 2617319431)) (node (lf 59927477723173) (lf 7600878297068635340824) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912724082829) (lf 16778215457) (lf 114912724082829) (lf 114912724082829)) (node (lf 1925327) (lf 909809598033641494) (lf 1925327) (lf 1925327))) (node (node (lf 112711552835723) (lf 819744752982736926) (lf 9076743947946906239044) (lf 112711552835723)) (node (lf 1499191) (lf 7379454321087469649950) (lf 1499191) (lf 1499191)) (node (lf 8855378520966094717072) (lf 9076545756577952743432) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16980598971) (lf 135249863295080) (lf 16980598971) (lf 16980598971))) (node (node (lf 7822122132367603810436) (lf 119858982576182) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4094074909) (lf 7527172397661583638574) (lf 4094074909) (lf 4094074909)) (node (lf 14564368537) (lf 1062926485121433612) (lf 14564368537) (lf 14564368537)) (node (lf 3473689) (lf 9076861016248450646038) (lf 3473689) (lf 3473689))) (node (node (lf 990895282853224588) (lf 7379409277394614468624) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 7822338331541218279556) (lf 1098966829160628236) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1777825) (lf 78068681228302) (lf 1777825) (lf 1777825)) (node (lf 3162443) (lf 1062958370958917668) (lf 3162443) (lf 3162443)))) (node (node (node (lf 40134926016521) (lf 954852740864573456) (lf 129755928952906) (lf 40134926016521)) (node (lf 97318524477583) (lf 9150512885654113337368) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898132620) (lf 666610819303325704) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007157) (lf 129752305074212) (lf 2007157) (lf 2007157))) (node (node (lf 43433863553039) (lf 918826693899681832) (lf 1107994367903989830) (lf 43433863553039)) (node (lf 135802505322663) (lf 9150422816960100646942) (lf 135802505322663) (lf 135802505322663)) (node (lf 12544200349672429731908) (lf 7305793433487435923464) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 139104664527037) (lf 1098960780235407382) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10256777031044749778950) (lf 954873083104755784) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 4228341815) (lf 9150485880549023481910) (lf 4228341815) (lf 4228341815)) (node (lf 1126020867820241098) (lf 134149814779916) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3473695) (lf 409626) (lf 3473695) (lf 3473695))) (node (node (lf 999903581619609750) (lf 6198808653873847435288) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 57729259987013) (lf 1319060) (lf 57729259987013) (lf 57729259987013)) (node (lf 974953) (lf 747675610448707598) (lf 974953) (lf 974953)) (node (lf 3342675) (lf 108862791794726) (lf 3342675) (lf 3342675)))) (node (node (node (lf 900803498022609028) (lf 837759151089598488) (lf 135256305746036) (lf 900803498022609028)) (node (lf 7583703081) (lf 7600815248872875294748) (lf 7583703081) (lf 7583703081)) (node (lf 114912858267791) (lf 1107966881321369608) (lf 114912858267791) (lf 114912858267791)) (node (lf 9298276040563618513076) (lf 13154549828) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 927837190414786698) (lf 94568939438124) (lf 9224480037820018114642) (lf 927837190414786698)) (node (lf 8120639529) (lf 6641611585233067819048) (lf 8120639529) (lf 8120639529)) (node (lf 121510330671253) (lf 639588116256112652) (lf 121510330671253) (lf 121510330671253)) (node (lf 3219847) (lf 108861718052886) (lf 3219847) (lf 3219847))) (node (node (lf 101715094462613) (lf 119860593188942) (lf 101715094462613) (lf 101715094462613)) (node (lf 516153) (lf 1080973869248593992) (lf 516153) (lf 516153)) (node (lf 16980353229) (lf 9224254819355742208012) (lf 16980353229) (lf 16980353229)) (node (lf 3506479) (lf 115455700910106) (lf 3506479) (lf 3506479))) (node (node (lf 1315079681447600132) (lf 8855148807692109463576) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 972888033719779464) (lf 10805379098) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1941739) (lf 1062927584633176078) (lf 1941739) (lf 1941739)) (node (lf 3178861) (lf 7453367402570055188518) (lf 3178861) (lf 3178861)))))) (node (node (node (node (node (lf 90119) (lf 3375473) (lf 7748524314949199642662) (lf 90119)) (node (lf 3691307015) (lf 6641584554839210524696) (lf 3691307015) (lf 3691307015)) (node (lf 1486230763086635018) (lf 111061479538724) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 16846250187) (lf 9002893891570336563214) (lf 16846250187) (lf 16846250187))) (node (node (lf 1006739467) (lf 927848735823216664) (lf 945863679390810162) (lf 1006739467)) (node (lf 16174686383) (lf 981879287236100124) (lf 16174686383) (lf 16174686383)) (node (lf 14966972619) (lf 7305586267904576503816) (lf 14966972619) (lf 14966972619)) (node (lf 2023543) (lf 15838904428) (lf 2023543) (lf 2023543))) (node (node (lf 26939175854089) (lf 810743601377476654) (lf 9076897092324469669996) (lf 26939175854089)) (node (lf 16711622839) (lf 7600878305864728363048) (lf 16711622839) (lf 16711622839)) (node (lf 9003002018649834406036) (lf 639588119879991308) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3318163) (lf 134150485868566) (lf 3318163) (lf 3318163))) (node (node (lf 119307280490633) (lf 1080980469741125716) (lf 119307280490633) (lf 119307280490633)) (node (lf 1056817) (lf 9298239990318203011150) (lf 1056817) (lf 1056817)) (node (lf 6376054863) (lf 7748542315054057996300) (lf 6376054863) (lf 6376054863)) (node (lf 3309875) (lf 91262820859940) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2483134469) (lf 3539321) (lf 9224480013630762303526) (lf 2483134469)) (node (lf 97318121824393) (lf 7379481339386699038744) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535388921925) (lf 14094180434) (lf 44535388921925) (lf 44535388921925)) (node (lf 130307497500845) (lf 9224317870850037137422) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 42333143965709) (lf 918823944650850332) (lf 135247849914418) (lf 42333143965709)) (node (lf 64324987412517) (lf 119857237114908) (lf 64324987412517) (lf 64324987412517)) (node (lf 7583965201) (lf 945830694041714696) (lf 7583965201) (lf 7583965201)) (node (lf 1121531563521802424) (lf 1062958373643583558) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 115458788458643) (lf 98966985949236) (lf 115458788458643) (lf 115458788458643)) (node (lf 137451705696443) (lf 119858042421288) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973401673) (lf 7748308127873434304524) (lf 5973401673) (lf 5973401673)) (node (lf 3211535) (lf 7748524306153106620438) (lf 3211535) (lf 3211535))) (node (node (lf 10478020867438799962124) (lf 7379382255796850196496) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1728707) (lf 9127075848) (lf 1728707) (lf 1728707)) (node (lf 1056861) (lf 909808498119360526) (lf 1056861) (lf 1056861)) (node (lf 3195205) (lf 115454224252964) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617434119) (lf 878285499884830736) (lf 135253084520516) (lf 2617434119)) (node (lf 130304007577741) (lf 981886983549173784) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793849485) (lf 945866983227408458) (lf 121509793849485) (lf 121509793849485)) (node (lf 13577380161131920359472) (lf 9932406810) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 112711552835717) (lf 918823944785068062) (lf 9224434994127162933316) (lf 112711552835717)) (node (lf 30239992635415) (lf 7379472335485979164702) (lf 30239992635415) (lf 30239992635415)) (node (lf 133605361344659) (lf 111059801817096) (lf 133605361344659) (lf 133605361344659)) (node (lf 68727732084845) (lf 10066542614) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1237015) (lf 918836589504331834) (lf 1237015) (lf 1237015)) (node (lf 12685107381) (lf 8855337970971087274030) (lf 12685107381) (lf 12685107381)) (node (lf 121510733439179) (lf 7748380185467472363532) (lf 121510733439179) (lf 121510733439179)) (node (lf 3277083) (lf 6979616794) (lf 3277083) (lf 3277083))) (node (node (lf 52228882915351) (lf 756683908007133200) (lf 52228882915351) (lf 52228882915351)) (node (lf 47834058006599) (lf 10805690382) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876163) (lf 78068681310222) (lf 1876163) (lf 1876163)) (node (lf 3342667) (lf 1126010965704917028) (lf 3342667) (lf 3342667)))) (node (node (node (lf 79791760605869319544422404) (lf 1134996725959720976) (lf 129756465823826) (lf 79791760605869319544422404)) (node (lf 11745419407) (lf 119856968679448) (lf 11745419407) (lf 11745419407)) (node (lf 44535523139599) (lf 7748272096877392019464) (lf 44535523139599) (lf 44535523139599)) (node (lf 1675407239156768820) (lf 91269397626918) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 81605370723245044522893318) (lf 1080956280485314600) (lf 1107996566927245386) (lf 81605370723245044522893318)) (node (lf 1107989974287310998) (lf 981894680533336094) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 119311307530389) (lf 945830695518486536) (lf 119311307530389) (lf 119311307530389)) (node (lf 16846348511) (lf 7231871356900223533078) (lf 16846348511) (lf 16846348511))) (node (node (lf 819742003801809042) (lf 1117002669690388552) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4228243487) (lf 981901279482249274) (lf 4228243487) (lf 4228243487)) (node (lf 6241820701) (lf 909804095509250060) (lf 6241820701) (lf 6241820701)) (node (lf 3260709) (lf 851994) (lf 3260709) (lf 3260709))) (node (node (lf 270361) (lf 6346391613663047041048) (lf 270361) (lf 270361)) (node (lf 99135754527527676485877768) (lf 10066599958) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 581671) (lf 108861181181966) (lf 581671) (lf 581671)) (node (lf 3359063) (lf 134151559610406) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335429) (lf 3506545) (lf 9076689888258703278118) (lf 1335429)) (node (lf 100067236438178) (lf 7527028270378879615000) (lf 100067236438178) (lf 100067236438178)) (node (lf 120410416455883) (lf 91266444738593) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129722466349) (lf 891790798524825614) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5033287691) (lf 119857707417624) (lf 909835981346619442) (lf 5033287691)) (node (lf 11879653521) (lf 981886983817609244) (lf 11879653521) (lf 11879653521)) (node (lf 13893165199) (lf 9076473698983914684424) (lf 13893165199) (lf 13893165199)) (node (lf 16712130743) (lf 107762072191026) (lf 16712130743) (lf 16712130743))) (node (node (lf 82209907429036952849055752) (lf 900827139535339566) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416524441) (lf 7527172394363048755240) (lf 12416524441) (lf 12416524441)) (node (lf 48934106587159) (lf 747678911399510028) (lf 48934106587159) (lf 48934106587159)) (node (lf 3449251) (lf 891795194289471510) (lf 3449251) (lf 3449251))) (node (node (lf 7969822190145161576584) (lf 131952334995542) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1564849) (lf 88520082333708) (lf 1564849) (lf 1564849)) (node (lf 1827035) (lf 9076743917160580661260) (lf 1827035) (lf 1827035)) (node (lf 3359031) (lf 409636) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000343173) (lf 3277179) (lf 14093533234) (lf 10000343173)) (node (lf 96768366002312) (lf 783709903817916440) (lf 96768366002312) (lf 96768366002312)) (node (lf 59928551710733) (lf 1056872) (lf 59928551710733) (lf 59928551710733)) (node (lf 8855504637150434525356) (lf 1125977980356329486) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 80999653353768227677749252) (lf 119857707450396) (lf 891820485338775620) (lf 80999653353768227677749252)) (node (lf 11363716799950966136868) (lf 1135026963334791196) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14027448465) (lf 747672308289945608) (lf 14027448465) (lf 14027448465)) (node (lf 25368166523) (lf 111060607369290) (lf 25368166523) (lf 25368166523))) (node (node (lf 99516339626131) (lf 1135006073083625524) (lf 99516339626131) (lf 99516339626131)) (node (lf 16778772667) (lf 6862999537914772619308) (lf 16778772667) (lf 16778772667)) (node (lf 8120901717) (lf 76969169600524) (lf 8120901717) (lf 8120901717)) (node (lf 3490065) (lf 9076707893861119770646) (lf 3490065) (lf 3490065))) (node (node (lf 10478164998020239958028) (lf 981868291314352144) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 46734143692805) (lf 725157614727577612) (lf 46734143692805) (lf 46734143692805)) (node (lf 1827033) (lf 1098959682469265422) (lf 1827033) (lf 1827033)) (node (lf 3342661) (lf 909834881834975268) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13745036271623) (lf 810737552788455440) (lf 13288407110) (lf 13745036271623)) (node (lf 129754184654988) (lf 8855337958876459368472) (lf 129754184654988) (lf 129754184654988)) (node (lf 130306960629957) (lf 630578717038575624) (lf 130306960629957) (lf 130306960629957)) (node (lf 132506990543024) (lf 1212452) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 7527046280383705464964) (lf 774711505823563816) (lf 9002920943954426413126) (lf 7527046280383705464964)) (node (lf 65424633159703) (lf 981880386881962014) (lf 65424633159703) (lf 65424633159703)) (node (lf 8929206032956583854226) (lf 134149546344456) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 114852675792889672121417788) (lf 747680004066017302) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 30238247673863) (lf 119859251011642) (lf 30238247673863) (lf 30238247673863)) (node (lf 12685058221) (lf 981886985428222004) (lf 12685058221) (lf 12685058221)) (node (lf 138003676356819) (lf 9395650572) (lf 138003676356819) (lf 138003676356819)) (node (lf 3391773) (lf 11140382746) (lf 3391773) (lf 3391773))) (node (node (lf 34636696838159) (lf 7600959357463881646096) (lf 34636696838159) (lf 34636696838159)) (node (lf 5839118407) (lf 945844441963970574) (lf 5839118407) (lf 5839118407)) (node (lf 1990851) (lf 945833992576598030) (lf 1990851) (lf 1990851)) (node (lf 3359055) (lf 135247849914404) (lf 3359055) (lf 3359055)))) (node (node (node (lf 92919001325701) (lf 756694357796782104) (lf 15838576744) (lf 92919001325701)) (node (lf 3288719401) (lf 6198817663272125448220) (lf 3288719401) (lf 3288719401)) (node (lf 100948774286038799349235726) (lf 747678911131074568) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104933028053) (lf 945847191145693222) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 113810124972175) (lf 810742501865848876) (lf 9224471026222716846154) (lf 113810124972175)) (node (lf 3825655861) (lf 981896879556624414) (lf 3825655861) (lf 3825655861)) (node (lf 134704470319301) (lf 1125974681821446152) (lf 134704470319301) (lf 134704470319301)) (node (lf 2023615) (lf 747680008495218710) (lf 2023615) (lf 2023615))) (node (node (lf 100066162565266) (lf 112161125482572) (lf 100066162565266) (lf 100066162565266)) (node (lf 1564859) (lf 1135026965348057146) (lf 1564859) (lf 1564859)) (node (lf 14832853205) (lf 1098955282677383180) (lf 14832853205) (lf 14832853205)) (node (lf 3522857) (lf 16778215450) (lf 3522857) (lf 3522857))) (node (node (lf 1319065) (lf 6862900447727854010392) (lf 1319065) (lf 1319065)) (node (lf 114912455614601) (lf 1125988427595989014) (lf 114912455614601) (lf 114912455614601)) (node (lf 8121032777) (lf 129751902421006) (lf 8121032777) (lf 8121032777)) (node (lf 3375457) (lf 891803990382493734) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597579) (lf 3309941) (lf 9224281855247157641254) (lf 1597579)) (node (lf 22542605918217) (lf 981877087944376344) (lf 22542605918217) (lf 22542605918217)) (node (lf 129207314800843) (lf 13154656324) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104127639725) (lf 7748542316153569624078) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13624270987) (lf 734173611149213724) (lf 1107994367903711282) (lf 13624270987)) (node (lf 1378133375436881971) (lf 981894680399118364) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 5436465225) (lf 74770146344968) (lf 5436465225) (lf 5436465225)) (node (lf 113643749955258445950812216) (lf 9932963890) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 97316510998665) (lf 119858445705262) (lf 97316510998665) (lf 97316510998665)) (node (lf 33539064487963) (lf 981894681204424744) (lf 33539064487963) (lf 33539064487963)) (node (lf 65426781003799) (lf 909808497985142796) (lf 65426781003799) (lf 65426781003799)) (node (lf 3178761) (lf 1062931982679687190) (lf 3178761) (lf 3178761))) (node (node (lf 32437673615371) (lf 136354072911992) (lf 32437673615371) (lf 32437673615371)) (node (lf 1548449) (lf 137449759055994) (lf 1548449) (lf 1548449)) (node (lf 1826975) (lf 9224434963340837355532) (lf 1826975) (lf 1826975)) (node (lf 3375425) (lf 14093533220) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221666949) (lf 3391869) (lf 16509747250) (lf 13221666949)) (node (lf 1417261) (lf 7600869289869380583448) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114897932) (lf 16375619700) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1974479) (lf 82473304604694) (lf 1974479) (lf 1974479))) (node (node (lf 86321394720907) (lf 756694358199435294) (lf 9076707919149887209540) (lf 86321394720907)) (node (lf 134153036562613) (lf 6641584558137745408030) (lf 134153036562613) (lf 134153036562613)) (node (lf 16174948553) (lf 7748380183268449107976) (lf 16174948553) (lf 16174948553)) (node (lf 16980599027) (lf 1126010967450140746) (lf 16980599027) (lf 16980599027))) (node (node (lf 117110136316053) (lf 927841589735833654) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094124061) (lf 1080958476085805100) (lf 4094124061) (lf 4094124061)) (node (lf 8120901657) (lf 9395535884) (lf 8120901657) (lf 8120901657)) (node (lf 3375385) (lf 1098960780235964438) (lf 3375385) (lf 3375385))) (node (node (lf 846764701413179532) (lf 7379400270195359711248) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1459212463857246212) (lf 10805673996) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1810641) (lf 675618016410648590) (lf 1810641) (lf 1810641)) (node (lf 3457353) (lf 909835981346619428) (lf 3457353) (lf 3457353)))) (node (node (node (lf 40133315338245) (lf 900827137522073616) (lf 137452242026566) (lf 40133315338245)) (node (lf 1360121175547961382) (lf 927825091894034456) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 8707854109071898132676) (lf 7748263089678137262088) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846348531) (lf 111060607123492) (lf 16846348531) (lf 16846348531))) (node (node (lf 1171471) (lf 837761900606865448) (lf 9076743949046417866822) (lf 1171471)) (node (lf 135802102669479) (lf 981884784928538654) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327403610195) (lf 891787497708077064) (lf 64327403610195) (lf 64327403610195)) (node (lf 139105067245757) (lf 909809593067274262) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 47832447049751) (lf 1135009371618508858) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091053) (lf 981886985562439734) (lf 16980091053) (lf 16980091053)) (node (lf 999920078253867210) (lf 115458116829196) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3522845) (lf 1098969576328445978) (lf 3522845) (lf 3522845))) (node (node (lf 122606218043535) (lf 8855391997673941401616) (lf 122606218043535) (lf 122606218043535)) (node (lf 13423403202) (lf 91270270844966) (lf 13423403202) (lf 13423403202)) (node (lf 15906676933) (lf 747675606824828942) (lf 15906676933) (lf 15906676933)) (node (lf 3227987) (lf 1126035154961088548) (lf 3227987) (lf 3227987)))) (node (node (node (lf 110512261177481) (lf 878297595049787416) (lf 134156257230956) (lf 110512261177481)) (node (lf 3288702993) (lf 981871590654591004) (lf 3288702993) (lf 3288702993)) (node (lf 14027448523) (lf 945837294735736840) (lf 14027448523) (lf 14027448523)) (node (lf 139104664461493) (lf 1107976777731325990) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 113811198828687) (lf 918828892922937388) (lf 1108000964973756498) (lf 113811198828687)) (node (lf 3825639449) (lf 1080983767940464670) (lf 3825639449) (lf 3825639449)) (node (lf 119311307415701) (lf 639588114645499916) (lf 119311307415701) (lf 119311307415701)) (node (lf 1056881) (lf 9224119716864478986262) (lf 1056881) (lf 1056881))) (node (node (lf 84628054252200188107210760) (lf 1135019267223158860) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819226783) (lf 8855392028460266979400) (lf 12819226783) (lf 12819226783)) (node (lf 14832804045) (lf 8707745985290935238668) (lf 14832804045) (lf 14832804045)) (node (lf 3506477) (lf 1062957271447273498) (lf 3506477) (lf 3506477))) (node (node (lf 1315079681447624741) (lf 7822131139562495524888) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 972891882211819716) (lf 10804936730) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 66528037642281) (lf 891790796242960398) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490145) (lf 1098969576328544294) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1089541) (lf 3424633) (lf 1098969576328986662) (lf 1089541)) (node (lf 57727112224777) (lf 7600833261072361553944) (lf 57727112224777) (lf 57727112224777)) (node (lf 8634004080183119200394) (lf 13556596769) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104396091597) (lf 9076707889463073259534) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 24740957888523) (lf 810737553593761820) (lf 115455700910130) (lf 24740957888523)) (node (lf 1482805) (lf 981897978934050844) (lf 1482805) (lf 1482805)) (node (lf 7583965261) (lf 74770146426888) (lf 7583965261) (lf 7583965261)) (node (lf 136905775554745) (lf 945863683820109892) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 7674638256168252833928) (lf 900818892459933748) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 67624193450011) (lf 8855364989270316662824) (lf 67624193450011) (lf 67624193450011)) (node (lf 103367511432038939215151126) (lf 6124994649384040972300) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178765) (lf 7453367393773962166294) (lf 3178765) (lf 3178765))) (node (node (lf 1270046982769172490) (lf 1135043456478969976) (lf 1270046982769172490) (lf 1270046982769172490)) (node (lf 855787295642878112) (lf 74769206878216) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1056863) (lf 747678911533727758) (lf 1056863) (lf 1056863)) (node (lf 3506497) (lf 16509747236) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4764803079) (lf 3506557) (lf 115461874925636) (lf 4764803079)) (node (lf 59926403915789) (lf 819738700836945944) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793849541) (lf 16778535034) (lf 121509793849541) (lf 121509793849541)) (node (lf 1695919) (lf 945838395052670998) (lf 1695919) (lf 1695919))) (node (node (lf 112709673787525) (lf 837759151492251678) (lf 1062957271447568452) (lf 112709673787525)) (node (lf 31339772796967) (lf 7527028273677414498334) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728595) (lf 9224119709167897591816) (lf 1728595) (lf 1728595)) (node (lf 16846250203) (lf 1099008061383540844) (lf 16846250203) (lf 16846250203))) (node (node (lf 7822230220957885309074) (lf 1080963977066709046) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8389107765) (lf 7600959373956556062766) (lf 8389107765) (lf 8389107765)) (node (lf 16711885001) (lf 91268860657676) (lf 16711885001) (lf 16711885001)) (node (lf 3490073) (lf 9224470997635414523926) (lf 3490073) (lf 3490073))) (node (node (lf 8117414157133615890572) (lf 7526983229984559317008) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8412634141899923931268) (lf 88520619311118) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1712289) (lf 891790796242763790) (lf 1712289) (lf 1712289)) (node (lf 3195211) (lf 1107994367903711268) (lf 3195211) (lf 3195211)))) (node (node (node (lf 40134926082057) (lf 89619862044688) (lf 134153975529546) (lf 40134926082057)) (node (lf 11879702695) (lf 9298086838244058185752) (lf 11879702695) (lf 11879702695)) (node (lf 8707854107422429315212) (lf 639585916293333000) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727597867093) (lf 134150351650852) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 43432789794823) (lf 927833893154439208) (lf 9076897071433748742214) (lf 43432789794823)) (node (lf 135802505322647) (lf 7527172388865490616350) (lf 135802505322647) (lf 135802505322647)) (node (lf 12544308438262711230546) (lf 7453367386077380771848) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1139548161054572732) (lf 1107967979624366102) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10256777044239291965446) (lf 109962102227016) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4228341807) (lf 900822185827434554) (lf 4228341807) (lf 4228341807)) (node (lf 1126021967331868874) (lf 135249326424076) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3490079) (lf 13153894426) (lf 3490079) (lf 3490079))) (node (node (lf 999903581619609742) (lf 7379400274593406222360) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 40136939708425) (lf 108862456889414) (lf 40136939708425) (lf 40136939708425)) (node (lf 860231) (lf 9076545759876487626766) (lf 860231) (lf 860231)) (node (lf 3391829) (lf 111061815083046) (lf 3391829) (lf 3391829)))) (node (node (node (lf 900812294115631236) (lf 878304192119652376) (lf 137455329034356) (lf 900812294115631236)) (node (lf 7583703057) (lf 7822176177757792567324) (lf 7583703057) (lf 7583703057)) (node (lf 14027448463) (lf 675614713312362504) (lf 14027448463) (lf 14027448463)) (node (lf 9298276040563618382004) (lf 13288767558) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 927837191354318991) (lf 119858311487532) (lf 1099008059235991656) (lf 927837191354318991)) (node (lf 8120639513) (lf 9150368779262130241576) (lf 8120639513) (lf 8120639513)) (node (lf 134705007206549) (lf 7231763265011608305676) (lf 134705007206549) (lf 134705007206549)) (node (lf 3227907) (lf 111060741341206) (lf 3227907) (lf 3227907))) (node (node (lf 119307280507029) (lf 1080977171206242382) (lf 119307280507029) (lf 119307280507029)) (node (lf 499769) (lf 1117002666804428872) (lf 499769) (lf 499769)) (node (lf 14832738461) (lf 7453376395475658784780) (lf 14832738461) (lf 14832738461)) (node (lf 3162419) (lf 129749620686874) (lf 3162419) (lf 3162419))) (node (node (lf 1368103) (lf 9150296712871999160344) (lf 1368103) (lf 1368103)) (node (lf 972891882211819656) (lf 91262015537185) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16846266603) (lf 1098956382189010958) (lf 16846266603) (lf 16846266603)) (node (lf 3244397) (lf 7748515307749944885286) (lf 3244397) (lf 3244397)))))) (node (node (node (node (node (lf 141837671120900) (lf 3408241) (lf 891803992664358950) (lf 141837671120900)) (node (lf 100617059377319) (lf 6715371531134182948888) (lf 100617059377319) (lf 100617059377319)) (node (lf 1486230763086635018) (lf 11140382753) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 1941613) (lf 9076680867865308987406) (lf 1941613) (lf 1941613))) (node (node (lf 1812045835) (lf 954852741401444376) (lf 107759119401010) (lf 1812045835)) (node (lf 11879686313) (lf 981880386747744284) (lf 11879686313) (lf 11879686313)) (node (lf 13893197967) (lf 7748308125674411048968) (lf 13893197967) (lf 13893197967)) (node (lf 66528440148023) (lf 16375775348) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 44531361898505) (lf 819750800632234030) (lf 44531361898505) (lf 44531361898505)) (node (lf 12416622761) (lf 981884785599627304) (lf 12416622761) (lf 12416622761)) (node (lf 9002984002601856041108) (lf 8707502790911056789516) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3326211) (lf 135249997512726) (lf 3326211) (lf 3326211))) (node (node (lf 6789122479188201341064) (lf 1117009266760155220) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 96718788214909369626001440) (lf 1080980466318360660) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376054815) (lf 909804097522712588) (lf 6376054815) (lf 6376054815)) (node (lf 3326259) (lf 882796790993436708) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 13153894450) (lf 4630618117)) (node (lf 101716168335497) (lf 7527055291976643887128) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928551710789) (lf 14093918290) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127393965) (lf 1062927584633618446) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 42334217707533) (lf 927831143905607708) (lf 1108015258624950322) (lf 42334217707533)) (node (lf 64325255864357) (lf 1080949679992782876) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027448525) (lf 74773770305544) (lf 14027448525) (lf 14027448525)) (node (lf 136905708208312) (lf 1098987170662613062) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 86321931657363) (lf 119858848358452) (lf 86321931657363) (lf 86321931657363)) (node (lf 137451705696443) (lf 1080956277062549544) (lf 137451705696443) (lf 137451705696443)) (node (lf 8120901719) (lf 8707538819708075819020) (lf 8120901719) (lf 8120901719)) (node (lf 3244303) (lf 891795196571336726) (lf 3244303) (lf 3244303))) (node (node (lf 10478164982626875817996) (lf 7600743184681767469072) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1613893) (lf 10805641224) (lf 1613893) (lf 1613893)) (node (lf 1056857) (lf 945837295138390030) (lf 1056857) (lf 1056857)) (node (lf 3227973) (lf 6979731492) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4764917767) (lf 734172510832263184) (lf 137452107808836) (lf 4764917767)) (node (lf 130304812884109) (lf 7600959361861928157208) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886871693) (lf 111061479784522) (lf 130305886871693) (lf 130305886871693)) (node (lf 111225898279994892218925104) (lf 1212442) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 112711552966797) (lf 89620801568798) (lf 9076897070334237114436) (lf 112711552966797)) (node (lf 65424633258023) (lf 7527046288075924013086) (lf 65424633258023) (lf 65424633258023)) (node (lf 1089990970819895490) (lf 115457848393736) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 114852675792889672658419804) (lf 82466727739414) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 17044108140551) (lf 927843788759089210) (lf 17044108140551) (lf 17044108140551)) (node (lf 12685107373) (lf 9150485876150976970798) (lf 12685107373) (lf 12685107373)) (node (lf 138003542139091) (lf 747674510937079820) (lf 138003542139091) (lf 138003542139091)) (node (lf 3293467) (lf 129749620129818) (lf 3293467) (lf 3293467))) (node (node (lf 34636696870927) (lf 9297915697060171284496) (lf 34636696870927) (lf 34636696870927)) (node (lf 5302198343) (lf 88520215904270) (lf 5302198343) (lf 5302198343)) (node (lf 1876131) (lf 882783596853886990) (lf 1876131) (lf 1876131)) (node (lf 3440973) (lf 115455700910116) (lf 3440973) (lf 3440973)))) (node (node (node (lf 79791760605869320014209030) (lf 734172511369134104) (lf 134154512400466) (lf 79791760605869320014209030)) (node (lf 855780697969049742) (lf 1080947480969527320) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 52232104534087) (lf 639585920856735752) (lf 52232104534087) (lf 52232104534087)) (node (lf 1675405039931916340) (lf 882796796362391590) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 87420906365067) (lf 1116985077504344104) (lf 1126010965705162826) (lf 87420906365067)) (node (lf 1107986675685179542) (lf 8855337962174994251806) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 121510330785989) (lf 9076743914961557405704) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056415) (lf 7305658333195195957270) (lf 2056415) (lf 2056415))) (node (node (lf 86871620378770) (lf 1135017068199903304) (lf 86871620378770) (lf 86871620378770)) (node (lf 12819325111) (lf 119859250380858) (lf 12819325111) (lf 12819325111)) (node (lf 8389369933) (lf 945832893065084940) (lf 8389369933) (lf 8389369933)) (node (lf 3309861) (lf 15838576666) (lf 3309861) (lf 3309861))) (node (node (lf 270353) (lf 6420178589958019465240) (lf 270353) (lf 270353)) (node (lf 114912455614661) (lf 10805755926) (lf 114912455614661) (lf 114912455614661)) (node (lf 8121098345) (lf 111060204470286) (lf 8121098345) (lf 8121098345)) (node (lf 3424599) (lf 135251071254566) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597573) (lf 3539313) (lf 9224263840848648126502) (lf 1597573)) (node (lf 1384489) (lf 7600815246673852039192) (lf 1384489) (lf 1384489)) (node (lf 129206509478091) (lf 409633) (lf 129206509478091) (lf 129206509478091)) (node (lf 68726792233005) (lf 8707754993589701623822) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5033385995) (lf 1080953530968047640) (lf 945864778902454322) (lf 5033385995)) (node (lf 16174686377) (lf 7600959364060951412764) (lf 16174686377) (lf 16174686377)) (node (lf 8191291231262545068174) (lf 9224047651573859532808) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136356019716278) (lf 108861583835186) (lf 136356019716278) (lf 136356019716278))) (node (node (lf 79724190736521) (lf 918829992434565166) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622825) (lf 7600959370658021179432) (lf 16711622825) (lf 16711622825)) (node (lf 52232641470487) (lf 9933258764) (lf 52232641470487) (lf 52232641470487)) (node (lf 3482023) (lf 909809593067388950) (lf 3482023) (lf 3482023))) (node (node (lf 7969822190145161560200) (lf 136350381572182) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1564833) (lf 88520216551438) (lf 1564833) (lf 1564833)) (node (lf 14967070879) (lf 1107962482066784268) (lf 14967070879) (lf 14967070879)) (node (lf 3506487) (lf 13153894436) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221568645) (lf 3309947) (lf 852018) (lf 13221568645)) (node (lf 101166412513416) (lf 981880386479308824) (lf 101166412513416) (lf 101166412513416)) (node (lf 59928820162629) (lf 15838576673) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298240007368015970476) (lf 82473304490006) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 81000833945388945089052676) (lf 119859854934044) (lf 7748542345840383574084) (lf 81000833945388945089052676)) (node (lf 134702591025301) (lf 9298239962830412316700) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027432137) (lf 7231871349203642138632) (lf 14027432137) (lf 14027432137)) (node (lf 207816020156474) (lf 1062960572666839114) (lf 207816020156474) (lf 207816020156474))) (node (node (lf 99516339658901) (lf 837769597188259894) (lf 99516339658901) (lf 99516339658901)) (node (lf 1548349) (lf 8855256905078282829868) (lf 1548349) (lf 1548349)) (node (lf 5973385241) (lf 882782497342177292) (lf 5973385241) (lf 5973385241)) (node (lf 3522833) (lf 945838392099880982) (lf 3522833) (lf 3522833))) (node (node (lf 103914386137229) (lf 9297843639466133225488) (lf 103914386137229) (lf 103914386137229)) (node (lf 1459212463857270853) (lf 81373256753164) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1827025) (lf 6124994650483552600078) (lf 1827025) (lf 1827025)) (node (lf 3211591) (lf 107759119400996) (lf 3211591) (lf 3211591)))) (node (node (node (lf 40134925950983) (lf 819744752043212816) (lf 129755660517446) (lf 40134925950983)) (node (lf 129754989961356) (lf 9150485864056349065240) (lf 129754989961356) (lf 129754989961356)) (node (lf 121509793800333) (lf 76974940848136) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577896691) (lf 9932521508) (lf 16577896691) (lf 16577896691))) (node (node (lf 7527046286980976582794) (lf 783718705078321192) (lf 9076707920249398837318) (lf 7527046286980976582794)) (node (lf 93696104730989123407855638) (lf 7379508364282998194206) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1089990970752647314) (lf 135249057988616) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 114852675792886373586534460) (lf 10066624534) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 47832447000599) (lf 119859855179834) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685058205) (lf 7822320306140008218676) (lf 12685058205) (lf 12685058205)) (node (lf 138003676356811) (lf 107761535320076) (lf 138003676356811) (lf 138003676356811)) (node (lf 3440925) (lf 882796790993436698) (lf 3440925) (lf 3440925))) (node (node (lf 52228882882575) (lf 7822320286348798918672) (lf 52228882882575) (lf 52228882882575)) (node (lf 47834057990151) (lf 1062938032275816462) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990819) (lf 78072305188878) (lf 1990819) (lf 1990819)) (node (lf 3457359) (lf 137447141605412) (lf 3457359) (lf 3457359)))) (node (node (node (lf 110512261111941) (lf 878294296514854936) (lf 16375513192) (lf 110512261111941)) (node (lf 3288719377) (lf 6346391615862070296604) (lf 3288719377) (lf 3288719377)) (node (lf 12322848423588720623630) (lf 9933225992) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 139104933028021) (lf 91269398069286) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 113811198713999) (lf 819749701120606252) (lf 9224480033421971603530) (lf 113811198713999)) (node (lf 3825655849) (lf 981897979068268574) (lf 3825655849) (lf 3825655849)) (node (lf 117112149942421) (lf 9224479997138087886856) (lf 117112149942421) (lf 117112149942421)) (node (lf 137455464071358) (lf 8707610882799672016918) (lf 137455464071358) (lf 137455464071358))) (node (node (lf 1253401) (lf 119860458971212) (lf 1253401) (lf 1253401)) (node (lf 12819292335) (lf 7822347338732888768584) (lf 12819292335) (lf 12819292335)) (node (lf 14832853197) (lf 1107962482066341900) (lf 14832853197) (lf 14832853197)) (node (lf 3391789) (lf 108856349179930) (lf 3391789) (lf 3391789))) (node (node (lf 1319057) (lf 7379409281792660979736) (lf 1319057) (lf 1319057)) (node (lf 119310502125705) (lf 10804822042) (lf 119310502125705) (lf 119310502125705)) (node (lf 8121032745) (lf 134149948997646) (lf 8121032745) (lf 8121032745)) (node (lf 3408225) (lf 945847186716246054) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335443) (lf 3252619) (lf 945847188192903206) (lf 1335443)) (node (lf 57727112241189) (lf 9150341748868272947224) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410416439435) (lf 13288128545) (lf 120410416439435) (lf 120410416439435)) (node (lf 130307900154029) (lf 909805197034340366) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 111060205011083) (lf 756694358065217564) (lf 111057654333490) (lf 111060205011083)) (node (lf 168228903354419) (lf 8855337961075482624028) (lf 168228903354419) (lf 168228903354419)) (node (lf 7583965263) (lf 74773770223624) (lf 7583965263) (lf 7583965263)) (node (lf 113643749955258445145505848) (lf 129752305074226) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 114908697043081) (lf 1135002774548742190) (lf 114908697043081) (lf 114908697043081)) (node (lf 67624059232283) (lf 8855337967672552390696) (lf 67624059232283) (lf 67624059232283)) (node (lf 65427317907479) (lf 945837295004172300) (lf 65427317907479) (lf 65427317907479)) (node (lf 3211529) (lf 1098960780235522070) (lf 3211529) (lf 3211529))) (node (node (lf 10404224882845128286218) (lf 138553096167548) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1515697) (lf 725157614459142152) (lf 1515697) (lf 1515697)) (node (lf 778333) (lf 9076897039547911536652) (lf 778333) (lf 778333)) (node (lf 3408193) (lf 852004) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1006706695) (lf 3416479) (lf 16778215474) (lf 1006706695)) (node (lf 26941055082509) (lf 810731501582188568) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082885) (lf 16509747233) (lf 114912724082885) (lf 114912724082885)) (node (lf 1974447) (lf 882788000269369366) (lf 1974447) (lf 1974447))) (node (node (lf 95118293049483) (lf 774708756708950046) (lf 9224281871739832057924) (lf 95118293049483)) (node (lf 134152768102548) (lf 6715371534432717832222) (lf 134152768102548) (lf 134152768102548)) (node (lf 14027399313) (lf 747672311913824264) (lf 14027399313) (lf 14027399313)) (node (lf 16980599019) (lf 129752305074280) (lf 16980599019) (lf 16980599019))) (node (node (lf 117110136348821) (lf 954863187500105782) (lf 117110136348821) (lf 117110136348821)) (node (lf 8389107771) (lf 7379508373079091216430) (lf 8389107771) (lf 8389107771)) (node (lf 14564368585) (lf 882782497342259212) (lf 14564368585) (lf 14564368585)) (node (lf 3408153) (lf 1107967979624923158) (lf 3408153) (lf 3408153))) (node (node (lf 990879889489035404) (lf 981870490337640464) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 117111747322053) (lf 9396297740) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810593) (lf 747675606019424270) (lf 1810593) (lf 1810593)) (node (lf 3490121) (lf 945864778902454308) (lf 3490121) (lf 3490121)))) (node (node (node (lf 22541666230281) (lf 918823943845543952) (lf 115462277578826) (lf 22541666230281)) (node (lf 1360121175547961358) (lf 981897978665615384) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 8117504253868195217548) (lf 8707493781512778776584) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577880275) (lf 115458653700132) (lf 16577880275) (lf 16577880275))) (node (node (lf 25840603766799) (lf 900812295390167080) (lf 1062958370959196230) (lf 25840603766799)) (node (lf 135802102669463) (lf 7379535385880762466334) (lf 135802102669463) (lf 135802102669463)) (node (lf 51132995625029) (lf 74773770420232) (lf 51132995625029) (lf 51132995625029)) (node (lf 139105067180221) (lf 945838390623109142) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 47832446984199) (lf 927851485340483656) (lf 47832446984199) (lf 47832446984199)) (node (lf 16980091037) (lf 7822320307239519846454) (lf 16980091037) (lf 16980091037)) (node (lf 1126021967399051474) (lf 9396092940) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3359007) (lf 1107976775717404698) (lf 3359007) (lf 3359007))) (node (node (lf 855771900802154638) (lf 9298239956233342550032) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 13826056386) (lf 91269398274086) (lf 13826056386) (lf 13826056386)) (node (lf 16443547845) (lf 7231871352502177021966) (lf 16443547845) (lf 16443547845)) (node (lf 3277139) (lf 11140481062) (lf 3277139) (lf 3277139)))) (node (node (node (lf 110512261243017) (lf 810737553325326360) (lf 135255768875116) (lf 110512261243017)) (node (lf 7583703085) (lf 6420223628153316507676) (lf 7583703085) (lf 7583703085)) (node (lf 114912858300559) (lf 81372988112904) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104664330421) (lf 1125991176240840742) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 783713206245908618) (lf 927836092177694764) (lf 9076861049233799479378) (lf 783713206245908618)) (node (lf 8120639541) (lf 1117012564959494174) (lf 8120639541) (lf 8120639541)) (node (lf 134704738771093) (lf 639588115316588556) (lf 134704738771093) (lf 134704738771093)) (node (lf 3162371) (lf 10066739222) (lf 3162371) (lf 3162371))) (node (node (lf 10330573028833030774792) (lf 954876381639639118) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1564847) (lf 9150539933640156676168) (lf 1564847) (lf 1564847)) (node (lf 16980353237) (lf 9002893890470824935436) (lf 16980353237) (lf 16980353237)) (node (lf 3359023) (lf 1098987168514752538) (lf 3359023) (lf 3359023))) (node (node (lf 1315075283132653572) (lf 711652309779857432) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 7969930299079227113608) (lf 108862456250394) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129453998121) (lf 909805195020877838) (lf 62129453998121) (lf 62129453998121)) (node (lf 3514795) (lf 1107976775717503014) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 872488965) (lf 3449251) (lf 1107976775717945382) (lf 872488965)) (node (lf 89462576903014139050622984) (lf 8855211858086892765208) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 8634058123378647646346) (lf 13557309514) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 139104396091565) (lf 9224281842053018107918) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 42333143932939) (lf 819744752848519196) (lf 1108000964973576242) (lf 42333143932939)) (node (lf 31339638579237) (lf 8855364982673246896156) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436448785) (lf 882780298319003656) (lf 5436448785) (lf 5436448785)) (node (lf 136905775325369) (lf 107762072485956) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10134659219) (lf 918833290969448500) (lf 10134659219) (lf 10134659219)) (node (lf 67623924949019) (lf 9150512894450206359592) (lf 67623924949019) (lf 67623924949019)) (node (lf 103367511432038939215052822) (lf 82472767504396) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3244301) (lf 7748515298953851863062) (lf 3244301) (lf 3244301))) (node (node (lf 1286173) (lf 5756068777307456864272) (lf 1286173) (lf 1286173)) (node (lf 1614019) (lf 88519813136392) (lf 1614019) (lf 1614019)) (node (lf 778273) (lf 9933275150) (lf 778273) (lf 778273)) (node (lf 3522881) (lf 16778215460) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1543626759) (lf 3539325) (lf 13154189380) (lf 1543626759)) (node (lf 11068316686594672459788) (lf 981884784525885464) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 130305886871749) (lf 16778272890) (lf 130305886871749) (lf 130305886871749)) (node (lf 131957100495022) (lf 82473305047062) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 95118293082253) (lf 878304192522305566) (lf 1098986069003403332) (lf 95118293082253)) (node (lf 31339772796951) (lf 7822176178857304195102) (lf 31339772796951) (lf 31339772796951)) (node (lf 185823237144659) (lf 9127215112) (lf 185823237144659) (lf 185823237144659)) (node (lf 16846119099) (lf 1126034057194324084) (lf 16846119099) (lf 16846119099))) (node (node (lf 7822230218758660702340) (lf 1116992774085738550) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4094009373) (lf 7822320302841473335342) (lf 4094009373) (lf 4094009373)) (node (lf 14564270233) (lf 747674507313201164) (lf 14564270233) (lf 14564270233)) (node (lf 3522841) (lf 294938) (lf 3522841) (lf 3522841))) (node (node (lf 1302559) (lf 981871589849284624) (lf 1302559) (lf 1302559)) (node (lf 8412670170696942895236) (lf 88520215789582) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 999920078052524192) (lf 909805195020681230) (lf 999920078052524192) (lf 999920078052524192)) (node (lf 3244363) (lf 945866977925742628) (lf 3244363) (lf 3244363)))) (node (node (node (lf 79790579942186610048679940) (lf 119857707352080) (lf 135253487173706) (lf 79790579942186610048679940)) (node (lf 11879702671) (lf 954846689658306584) (lf 11879702671) (lf 11879702671)) (node (lf 8707854109071898083468) (lf 78074452492296) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727597867061) (lf 135249863295012) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 43433863667727) (lf 954855490918711336) (lf 945866979402203210) (lf 43433863667727)) (node (lf 135801968320663) (lf 7600959365160463040542) (lf 135801968320663) (lf 135801968320663)) (node (lf 12544308438262711230532) (lf 882780300735184904) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1139548160517701820) (lf 1125982378402283542) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 100615582834835) (lf 119860190535752) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228341791) (lf 981894682412384314) (lf 4228341791) (lf 4228341791)) (node (lf 1810525) (lf 137448349712396) (lf 1810525) (lf 1810525)) (node (lf 3178789) (lf 13288128538) (lf 3178789) (lf 3178789))) (node (node (lf 1318945) (lf 7822122132363240767512) (lf 1318945) (lf 1318945)) (node (lf 57729259986953) (lf 111061480144970) (lf 57729259986953) (lf 57729259986953)) (node (lf 860199) (lf 9224119712466432475150) (lf 860199) (lf 860199)) (node (lf 3424597) (lf 115459861659686) (lf 3424597) (lf 3424597)))) (node (node (node (lf 900812294652502148) (lf 900809545872900120) (lf 137455463252086) (lf 900812294652502148)) (node (lf 11879702701) (lf 756690505076899868) (lf 11879702701) (lf 11879702701)) (node (lf 122609439695047) (lf 6124994647185017716744) (lf 122609439695047) (lf 122609439695047)) (node (lf 9150688575524852891828) (lf 13557203018) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 927837191354310794) (lf 1080958479508570156) (lf 1108015258624950376) (lf 927837191354310794)) (node (lf 12416639157) (lf 7379508369780556333096) (lf 12416639157) (lf 12416639157)) (node (lf 134704470204565) (lf 7305550241306580729868) (lf 134704470204565) (lf 134704470204565)) (node (lf 3260675) (lf 115458787917846) (lf 3260675) (lf 3260675))) (node (node (lf 119307280507017) (lf 1117005968225271886) (lf 119307280507017) (lf 119307280507017)) (node (lf 499761) (lf 9298239987019668127816) (lf 499761) (lf 499761)) (node (lf 16980353181) (lf 7748524300655548481548) (lf 16980353181) (lf 16980353181)) (node (lf 3195187) (lf 134148204068890) (lf 3195187) (lf 3195187))) (node (node (lf 30239724216359) (lf 9297870665461944008728) (lf 30239724216359) (lf 30239724216359)) (node (lf 972891882211803272) (lf 91268122460196) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 15906726091) (lf 1107963581577969678) (lf 15906726091) (lf 15906726091)) (node (lf 3309933) (lf 882796793409601574) (lf 3309933) (lf 3309933)))))))
set_option maxRecDepth 524288 in
private def p33246 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x158c28b4ae98ace183c56ec243086a1dd43e5c7f70f952b3e0f3810500a20704094804b0042007c011810700a6015411f81d713d227640f589ef13c60514080801d073a0a1c147828113ca27ec8b383390dea036c4f98ac5157206ec2af85790afa15fc4fa89f113fe198c30782430d9e1dcc405883a957307ac0d88ab8958b162c4fc4ab9895216fc29b813f0022048406689f9081a1552538c8290e61075e0258021003e008c0f38107020a014c0288055038204a411f814501aa07a40eb81d906e20dd42c985a51406036c50745a5871a012c114820d83e20832154c33105da0a4c1c385a505511dc641b8788847f051406a81ed030e457c29085ad0b6614ec29f854103b22aec5718ae115d229c4379812f159e198417b823f0a2e15842b18add15d60d5c1ce81bb06b2031c56283390b9b0ab41c385a58f1220dc3cb45178de6137c3ee870b0fde206c2d485170d2908fe1438ac506720ab43c5870d0ee208fa094c1c1028a0144029810503ce035400f80210b9a1aac09482eb07160e448be8ab913c60c1c18089e913d61694194917295730e441c5830d22f60ca455c4129825245528cac53d0d4d464e26088c1833a1d0e3ea866b902e1d0a094c04b00a2051446081c100aa0074010801f0046079c08380530b9a04a40258051118201544f7805313c604040118021003a3934355819f04660a1c064801102763e3c0cf83b709de13ec06580930ab627e2094c14503da457c094853f0cd6462455d5191896a19328c7c5fd0c611736010801f0b9a34d252bc393046527b6143834d049119ae0cf814522be295c290853b0a7e15045628ae315c22ba419f85650de606b43a6874f0e161c343f787df22a6136a2e6c1c1028a01540288053020a079c06a801f0042012c00e85cd0cd627b22d2c33b0b4927b6080819f002203240f380d5118227b41c78129231b278c8c4c38d046504a60c3915f231204a429f833b159d461e0f6839c93db27b419a9187231307b40c3915f025204ac29f8541159e2b8457482f70aca19848c1c1ad055a1d3c8bfc81f0f153ece32a85d094af07b48c18186918303540f48a5703ad17360e0814500a2014c08281e701aa007c01085cd0cd70bac1c5839122fa0c8c8b9833522f6278c183830113d216944f545cd9182067c0e0814500aa0144029810503ce040406a8023003e0084025801d23120e3c2e68a5713de19ac72645cd8b9a170c0cf818722be16b42d985b90a7614fc0ec814115c20efc2b28fb301a603245628093067e45fa7d9d18b0ca23eca8c4c19f028a45f48c489ef0cd6393c730865505ca397c16489ea8cd704ec09c866b0a6e462c8bb80d2a3170d3415a51898b9a170c0cf81ed030e457c8c185b30b7214ec29f80d301922b1457083bf01260cfc2b2917f88aa06b4303875304861c443ba48c1833e07040a2805100a604140f380d5003e008400e88c107160e448be832322e645ec4f18307060204e44f489eb0526393a8bdc33505d60c241868303156a2adc2d2c29306b6169415448c1804239340cf81c1028a015402880530202035401180210096007446080d301920054049917b0712462c1c7838d028a457c2d6853f03b208cc55d517b833e45f48bd917d033e457c29d917f0281230606a918907120e341c7824b1182462e09d8139056a13fc7c748c1a2be16b429d853f0a8207640a088c311820ad42e986790c2a17428c4d17d2306461e4f19185850e08ca8c1c1ed22be14ec29f8141157646061a68287073927b68be8ad7068e27b28bfc13522be132c2d685b30a7e15545724a57871e03540ec83750b5a163c2c9915f145e036c52b517d83d2075a8bdc13b13de45e629b9177895e45d61db83fea2df17f42e84ad7864645bc0eb89ed93da063456b517395720c344f651718ea60e1c388879ca2df07a40f689eca2db30441ce516b98120e721b3c367064545a61d0801aa2cf2b2c0c689e6a283130c8a08730a2cb3f0c2ed8fc0a2c72f6c1ce51618baa17420c6c1ed0a7e06328afc1ed031945760f4836b03ad456e20491598f7e1f528abc003033a1ac43a387eb105d455600f80211a69453e1a1914e8e4f205c39351538a1e14342d451518c0217421e9c3a107a5453e378856b070e06b43cb914d906e1d328a5c6f50c8a45261c3880910161e6a380c003033a1d1438087c10815451e3ea882b902e20aa3f2c5df205d1f6642087e48f9b21043e643d787420f5a382c7d90cd21c1440a47fb904e1fea2d2c7890f161c2c38687970e9e0e1c2d281ac8e67200c3995121a242102a37ec6fd000d44ae048912a8e07001c3828702a28b07040ce80e50e821c964148724a287048c0b647af8f5e450641487d28f7f205c3df4769805207ea384c7090ed144fe1d1803308820f0289ec7a30fa14446003911103f544ee14c9139a25e130289bc7eb0fb144d640187d6a267047c00d513189860a6c897c7d90fd61e12896c8290efd44ae019801aa2530b1c14d51278efa1d7e413875ea24b0a9414c471d904e1c723c1c8030f05448e2049121800e1efc40b86fca23f024407d511d805207da88cd11907611f0e3f587c2a237109c20451198f761e8e41387a2a22f024408780faa22b07e4889c00722231d7c41386f6a21f024400d510d90521eba885c1f104cd4426250827b0bee1912883c2070455) (ReplayFast.packedGroup 6 0x277652a823122f524362b9918c8edf035c0f5814503ce03545f78a210ede14842d685b30a7a14dc5168a3114560bdc3308517145e15845138773881a2ddc7a0476f8952035c2e6c76f03d617342df476f8ae628ba2e6c58b145d073600e804b0042007c0118107020a014c028805503b206940d38b57039908c61408207046107364f481eb028a079c08080d517de07340eb85b315d627fc1ab81b886930d241b4c1eb037107364f481eb039a27f417b81d70a4216b42d9853715d627dc4fa89ff0cc20d5c0dd851715720aa62b089fb13e1075e0f584a9158a075c2df41cd895214f435483ff0bae46244fc41a783d605140f3818722be06340978131024e14842d685b30a82069c06b81cd0ede0a041b485cd0ee60aa417682f716b517361b78a4085531dcc48682a90de62df40aa8b5a86d30d241b4918685530aa4558833116b619842e6490d96a605545ae4773969605545a8476f83ce2b2c59f8b41121a2cdc5a3866105ee145c2b08b4316761c2e206823f967a15520d3c19f047d06960ec812900aa0144029810503ce007c0d282eb034e1dbc5058abb14f20c2418881cd15fe1c2c58c476f85d60c1c186830f146627bc4ee8773149d069e0d281d9025201440298105003e069c3b789e301ae0364501863d141d1dbe17580d506120c0c188876f13ce0e5c1c58ace93cf0e5c1c5910a93b70e441c583228edf079c3b780d7039a2bec53b870b15f91dbe5368ab515862adc559833b0de60d843b741a78252069c7234773839a1c2e19d86f30edd073e06d80d913cd069e0d2830d060e04a4080801f0042012c00e8139028600448bc80cb1a5106960ec8129028a01540288053020e079c00f804b145206945058abb14f2457c0e785210a7615045888b190aca1bcc0d341a594520764094814500a2014c082810703ce0404011801f0042012c00e818d13c6035c06c8a03141e069472242438ca217420d2c145031a278c6948145031a06941b78a0702aa284a0d2c145031a276c8cb919b14120cd40d2874d0ea21c2c38787ef0ee6090c00881210192032c13f8f41069a113c22091710aaa2852121c145031a276c43691972336282419a84a9027645a40498b931402034c12183b70aea181c22a4b9384fe3d041a680bb073a13bc5068bf9172615a48a98a12a3370d1419151698a6e12a48b480cb23330edc1fb51978272050c00880cb076e3d028c6c58b0b7d2fbe5f789f2a3130e7c254858b15ba2ddc2df840d0a6e0f028b8c5b10739459e1db857508ad2fbe06d80d922cd2b762b6856f07812af632a915094532b740ec805500a2012c5148a2593de035c5ab8a249453462455e49f393e6035c51447978f2e0e1a55ed171002204a4080801f004200748c68bef1579463609480211c8a008400f802302520074080917100223d0456e8143076e032c6955171a2e246260259188a30b098c118517b82aa28ea8b8cadd03b20154028917113de035c06c8a250c7a291a8b8cadd0252007c010804b003a45c25bbc4a916ee16fa511c9eb01ae288a8b8d1711c8e04ec0808bef22f2034c6944bef97de46028b8c1391c892b76025918915b92cf626484cb15bf19642ac4add809605140ec812900aa007c010801d22be14fc08080d515ba2d5c5654adda2be14fc29d85b90b5a07b40c38add0282460469480c9002a024c1ea848e95972b7c06d80d915952b7e56f80d716792d5e140823295bb00448c28abd819234a22d2c39f077d07660a280d515ba2af40f4814500a2014c06a8b5706ea169450180db03b2283a2d2cb5706ea0dc42d2515583e208a20ecc59303b144b60f481d896ef0fa42474b57828a03548be4b4f858a39d2574c7130ff1290610382e0947328e4519878914812af60a280d500962af456ec38b22f92b3e10582668e6344b4398481d8e1a20720d3c1a7157f16a43a688370fdd2af60f4814522be16b40ec4ab196ee2d3c5ab86f305511dbe8b881a48df720dc3b741d78ae627e2094c1e7020e0414029805100aa070409481d701aa05141c5917d0df6278c18789fd00420c1c4f4830113d61bcc3c4917307220c8a3c4c35b05511bee1cc839105d6051401180210096000c0008309061a0c0c1888a6d15762adc55a8ac30a7e06240988abf0cc214b4165833906622ac40cb89fb0e822af437d85610e62145c0ad42cb8de60ab43c4870b0f2e206c1c382cb0d2927ee0f5857d018e06ea0ebc04b0042007c01181e7020e0414029805100aa0704094823f03ae46344fd4a578fde1f7641b87dc8feb1c443fa85a893f70704028804b0042007c01181e7020e04140298055025208fc0eb89d903d6278c52b834f13f606e42be857f230a27c44ff89e506822ba24fdc1c100a2012c010801f0046079c083810500a60154094823f03ae276452b834f03d6278c434886b01aa0074096813713ea46144f2839d051e27ec5678add13e215f48aa81ba95bb15843068adca2ab02e400d4ad78b5a123a567c04b00a201540a2805313c627641a7918513ca0ccc56b4a578096008400f802303ce041c082805300a201540e08129047e075c4f189d913d22b3c52b81eb03720e742be857f050e27c44ff89e5067a2ba2567c1c100a2012c010801f0046079c083810500a60154094823f03ae278c52b8ace95d7148429e853713ee27f44fa82f70cc2)) (q (ReplayFast.packedGroup 6 0x1a37cc6f9000d29de1cf912a83a307840e8410b83ce042a0e9c1e103a5191e2508646946b07bc51a4a2f873e28ba20dc3a30835198e19e8662945b0e7c5164a1383ce284a41ac39f106922161d2888494db0e7c56e41058a6e0412094c1eb025129a6257916694cb0c1c8c5411d83de047208dc1ef02350ef61cf83bc823307bc08c41b783d606da0dac1eb036906ee0f581ba883b0e8c20e41db83d2076a1ddc39f07750f061cf83c089970e9426544c9874a1322263c3a5098d27ee37a910887730e7c1dc43d587420f52266c3a50999133e1d284ce88330e8c20c4421874610820c7c1ed031d06260f68188831707b40c5420983e2082220fc3a3083d082e0f8820a83bb07a40ee479986a627ea3b5c3870f32207c3b5479f870e16a4574879e8f2b1e541c34a5d870e1e843cf4a5b891a0f5a52bc091021e0332420c10f01ed1dde420877694ab048c17246ff8dfe001a0fac2a503e91fa63e7880b0fd120b6401882c949f023c2054a438d66451c2614a3f81b2036c56647b983c60be40bb473f82ee0f943dc873e9477016413a80a30595191e37a827b0bee191a1fdc183027d0fe61fc85b907f528e61ab86de946f12bc2b785be8c8b1bd43224a35896e0462519c30b0cde1a920dec1eb037928c61a186cc82871d5c39a413d8286002c09e4a2f8baa0ef2516c5d5078128ae1d4849b086921d62d4887503a528a6294814b02e5289e0f380a50ad206b2512c1e3067e028c0d646638de2158c33186ce94470a947474a218ca60e9409084f109991cae17e85350b521cac0b9441b8126106a50ec03500350efe1dd83bf0baa116a389c7130765088e17d82229433024c065472f8e5e1ee63d087b8942f15943854a15901a1cb63fb872c942709f42528108942315ac46c8a0b0d9d283e1d0802f07d60ef24eec1e505fa14d40b989dd0d3128362b583430d9e06a4505c83d0ea71fdc3a94a098c9e1742503c5d70ba128161d081230ca6133a501d1490c8d27f61f5807c8e1b0c7c89844dd90721c3426e49f7805a006a26ec7df09b91c2e0f2870a93e709e416549f1809608ca4f5c38702ea1e6439cc81f0e7127963cc8386820f041c1c342cb83ca0b2a3f0c739103e1ca2388c7110fc11e36420878c93bb208c39ec7f70e79243604a801a91b30d0c0d648858242132a43ac7570fd91cae39c881f0fe11c3e387872a8eaf21043ab486f873e175441ac03507811c2e0bb870b035920268978296839b073415547d782f2047c0b447b583e208aa3d5c1370cf11e2e0eb83b08ee70ed40ebc1d703f11db60f191828e9b0b048a5471587621c4e0eb81f68e171d3441b87368c671c3c404462f8c661704317468390161ed233ec6830b8619f22e6c7130ed9145e018801a882f024c00d42cb821a1ca4386873902ed0aa61a1856b0d321b3c40d81d9906e20d20ebc767039f1fac3d541cd8f16207c41c41b98e261cfa037c06f0035069e0468406834b130c0c3c0070fae200c37f4065800e019437b812d904e1c52094c5730375041e40e8798820b12bc8cc4055957e06b2029c05500a2014c082810703ce03540118021003a04a40ec81a503d604b417581a7030e278c50580d9141e06e450881d70a4216b42d9853d1426285c0aa8a07142a0bfc50286610a2e15843b98a0c837312a429b81cc830f069c0f3830706020c3c0dc818701b2073c52786f313b628e20e7c2a90c7a0c3c1808307072e0e441758885146a28ec52d8a530a5a19841658339067a28740e78a5c85530c3c1808307055228f451b8a690de61e244ed8a42855314dc1808155147612a43b78a3e830f0c3c180830703ce27a44f5818713f9073e124824b018e188c1e08f4083730c040d38a230372035c0aa8a2c8373069c1808a23061e0c1c1c882eb03ce27bc4f489fd037227d4296866105960ce44f289f70552145a0dcc1cf13e612a40f585790a6e06320d3c1e7061a0c0c0d380d903722c0c0aa8b1283730c44181830d061214fc0dc84a90ede2c940aa8b0683732c7c5808b050de61e244ed8b08834f0c44181830d06122ad455b8ac3030f1bcc3c489db22e504b60d281d900aa0144029810703ce0404011804b003a069c0c389e31416035c06c8a03141e06e41a7886f03d624340eb85ad0b66284c0aa8a07142a0dbc096839d04fe07ac11f81bb082e103406641b9940a282c0f58145037228440eb85210a7a284c50b815505ee1984503851706de158c50c8357073a097417041d7895207363b78a148373282c29b8a0b095207ac2bc818d8b2216fa0c3c1eb028a079c0c3915f031a04bc09881270a4216b42d985411576236457f8b1116322c4c06c866105ee2c3c28b8b150ac21c2c58641a7834a076402a805100a604140838023003e008402581a7144a00740258021003e008c083810500a6014402a81d9034a069c0f58145039a0d3c0eb85cd0b5a16cc29b81b9050227c20dcc0d7028a2fbc43a8873037228ba2e6c0d90b9a0d3c0f58281073a0dbc4ee84a90ede29940aa8a3e8b9b035c0a285cd17dd27fe2d48a5709bd173625485cc83af2d5c434886b17de075c2d685b30a6e27e40dcc12d0036105c11f412d869e07ac09681b8921b0d3c0f58579026e06e23b7c1eb121907360258021003e008c083810500a6014402a81d9034a069c09481cd16ae1dba4f8d1850739) (ReplayFast.packedGroup 6 0x8ca945c30705fe082a944c5c30b920d341a88630a50f15cc0de424f9b360704722424d849a0e4c127528584fa129432247e185fa14d40ba87e102154a0e2de85bb07e94a0606b836503a508c61808230875b0eb425f527f8a6e0f5293ec5590b160f5a93dc4bf227b44f41d952798122098407b8371041949de04a8483083949d63028fb2a4e7180c938c487083949be16c820ca4db144c25f526b8606082a934c3ff07a9499e1bc859503b9499632f8f16a4c70f6c1d8526189b2492292fc58d0d7e1bba92ec3730ddd0a16142864ca4b710a41d8521f8afa06f2588c4c1243e2c4292cc7490f89495e0818062a4ab0994106445da1220f74843445988ba16d422c525387ba0ec2928c30d02c9493e2c584ce8ed71544884421f8ed6087a926c7a70f7e069a925c43d07d216fa924c3b5248f44f42605245806a04ea921c4ef099549062a8841e8e2700a4389523f860a1aa291ac60b246948f6091923b8cae132a91cc30f0d5148de1ad82ed0f2d1bee37d8240a46b09dc32151d3887e474a919c5410622063a918c53f02d148be2a0818aa45b06bc0188138a457150435452298aa2196420f80110999454e2289152a44f15bc2ba84cc865b0344065828902350cae2d981b109d6050409d830922bd0ae6195838906590ade15c8391056d4896015817f242d488e384911ca443482c57c521fa26e205290ec7870531075e01481d70765486e47488e50c16233290cca9b15da06445b05217821e01ea90ac2fd0a6a1a5c909c645242318cc410520f8c8a2854085520d858a0a5a905cb6d03222ab252bc02b14ad1cbe39783e4a4131efc527520780520ec2902c4d90765480e3c18296a40300c4899c5c70b8a44ca8ffc7f30c2147f604a80fea28b022c01f9144a3f7022c5f751f98126110420e51f780b20b2a8fac1f10ba147ce01a83bca3e300a41da471580521c5251dc025147547be0149118a3db174c2e851eb8bf617428f4c1f11f65479e152877380521dca404c2a5101147963c2829aa3c7022c38151e1839e477e26c91dda3520eca8edc16303b547660ec879c9483021452051d788c2100a8eac5ff0126111c20e51d38bfe10728e8c3050d4d473e0f387ef0fda1c3c39c810b070205da8e6c1b703760d3c09f51cb8ada15628e4c1db03ba047c48651c786ea07728e2c077061a063a8e1c36f06060b8a56ec25315b91c8e39187c4a3830aec10551bf86d60c8a8dec027234546ee01f91a2a3731bfc3a28198a36f0d3413f839ca36b00dc8d14bf997f20e728d9c4d90cd146c61638296a35f136473943af875e1e9c3df8ac5080d46b629d818a96a714545a951ab8f7e10228acc5e322b10ebe1d791a987b20f528d3c02300721bf28d2c4270769468e37e8bef0f7e2aca8d0c29b233f1e0c37f40d398d6008c72840cf81a60024067519d8cb2132a8cdc47916854666015807ea32f0b2414d51878bb63f1a879c5db21e50ba61f583d485cf0ba41c582e6a30b13b42d25183963e0ed28c0c5db1f1145ee2eb84ed078145e632c917389de22128b8c3b115672acc2035169858e320a8b3c5470a9a16fa8acc5e10bb6401a8a9c0330779453e2eb83bca29313b4895c4cb2217002c1e051098cb2133a7a0c2af0cfd3a3e3d183b097df2c7c1d84b9388162df68ac84c096ef18045034b5d85922c925adc4d109812d4e166804502b92d46198879e969700bc1f585a4968f0bf43cf4b4387ce0f4a574c21515d12ae60108ab896831f4c538815c967b1d741c34b3b82f22cde016807e964b0a9414b4b1f8f46001a58cc2e30606059a58ac2bb041e082a588c6930ccd2c3639986fe961305e403c4b07806e1c0a582c7030f0a0a5a581c6510c021b0437486d507392c062a0813e9037206c0ec86ca95ff113c1e04afd8f0e0a5a57dc5110a2a3b4a575c21d15d300840fb4add85760832567c40b158b11841eb4ac3881645642614abf87d60eea55dc4610f7e102a55cc0390e052ade1328208956b12341e94ab387b211841e94ab18ca21b4c3604a41806e040c00f86fd0e3e02c251dc2a514630a5c515d12703f528a601281f6940f0e7c3288a06942f05e409d4a11a2b6130a506c7870f8927f6230840a93bb190c31987ee91b313fc2eb8834906f15bc2ab473f8a661cfa02ac1e300a920a62518a3a877f0e7c1df472b83ca1caa413c1e314211db619d876c85531bc4154481f8a5e285a40bc1e31419204e0f1914e8f7314bc3dc43fb805a0fea408c6f313b9202e01789fc9007079451447fd8ac228aa3fbc6f114611fae0f188d88f6f0c1c8c047a18602290234cc6f30d311a5e37986968357078c0d541a983c606a20d6c1e303591a5637986948d931bc4364410d83ce0432084c1e7021105de0f2817682e307940b8417383ca05ca0bac1e502e91b2e37886ca8d9f1bc436746c78de21b1a366c6f10d99190e37a86428eab1e843aa47938fee1eda3aec7f70eb91c1e3c987068f0f1e4c3c347498f261d22391c7930e451d1e3f587468e431fac39047cf90161f3a3e4c80b0f911de640587788fcf207c3f347df903e1f7a3c8c8370f211fe640188128e8b200c3a247f3902e1ff238fc8170e3d1c5e41487168fe3209c40845a98ff216a23f7c7f30b511fb63f885a88f3b1fbc2d4479b8fda16a21c3c79d070d1bde3cd8386800f1bdc00347078e0e))) (q (q (ReplayFast.packedGroup 6 0x47b2556cbf3155a2daa578cbf303d207ac9104ae583222a22556c1e903d64bba382c2a50e0a12fa555c093083d27c632b84ce93cb121c95a49dd84fa190a40dc27d094a27723f1c535168d01360268bf28f1b2e6c1f18bfa8e57024495346b78dc61a9a33bc365039718dc59c404d809a16f41cd81cb25d50c5e5b186391671081e40d8698839707b40268a45040e2dac29a82fd062e07ac54681ef139607a456c81df072a0e6c13e84a50396068c19f824b1665072e0f68a4503de272c0f48ad9038f071c0e1836506c61f8459c8b550096015c1188b0a8347072c252827d0f3e0e1c0d1872d0e7a284c0e08172839709f40e545e784fa14d417e83430bce072e0e581c52531179e1a1856b094a09f429a82fd0f3e070c3954207862e01340f68a45040e0bc43c64317809a16f41cd86f525d5081e0268795040e179c0f68a4503d62a340f789cb03d22b6418b85bb0732077c1c387970e7a076435b8b0b00ae1ee45b286770d511ade0268795040e179c0f789cb062e4ba435b84a516d11e560f48ad906c61e360288b54840f07ac0268a8d03d22b641ca85b706760d0c5a6820724151ade0f68a4503d62a340f48ad90b76077c1c387970e7a076491c867716ca1594297879f038a05ca33bc65b0cda482c2b586ca8bcf07bc4e5827d25d22da2026c1e913f2179c0c8804d0a522bca07ec1e906b6014456a404d83d2179c0c881ef137e0cd44fc804d1582015c13c82f901fa2bd425282cb03d20e541cd80990146094456444db85f21ada07ec1ef03d226fc0ef86350c6e2bbc07e8acd093228fc1ae8b8f25cd01360f485e7032227e402682f105fa2b540288af6840f19bc37041938b760e6435340518b760e6434686a6809b179c0c881e9009a0d741ad8acd15aa081c1cc839b045501362f3819103de07a44df804d04fa1e32026c5e7032207a40288ad113f207bc4df81df0f2a0cd44f28739070e27c49748af50ea629743f1883f03260e542db8aab0dc2196c33b8af10aca0132028c1df0bce06443ca833513ca1ce44fc84db02ed01360bb8a2709be01340288bee9557179c0c8831703d20e541cd92ed15f21fdc305824b159127c602c81768f2b07a437a878da5d22bd226dc1e90bce06442de839b09b61bd43268af489b7179c0f4819113f207bc4df804d0326014438387db00b22b94025829d066a16ec0ef81eb0b7a29744f283870fc61ce43a98173144e486426d917515e1136e51381ef03d207ac2de85b703da13442b2813d144a06b404c8a4108be116c5de83a7012a4a8c26d8bdd0dbf144c26145e793f20e640f781e903be07ac1ca85b7073607b453a89b706be1e3455686e10bce19bc3368a89027a2a8419882f50a5e2e4435b8a8125d22aa413e89e50e7227c40bb46b780ae09e433ad29702ed179e2db839503d61e3455686df0dc219440f48a7506be22bc45689f90b7a0e6c555864d15521adc2f38331151219d42e845e783d607bc4db827d0a6a0bf4379865b03be297441285e70d311e360f481eb14ea0d7c4fc83370f1a2aac17e81eb03de26dc0ef85bd07361934554827d094a452c0f5839b0b7a19342f38aa88f1b1b0c2dd85b107320e3c3c686ef0d4a180432886c08f1b07a40f58a7513f20c5c0f6868d151605ac0a486e317d90b3e3ca878d059d0c5e2d881e903d60e3c0f686ab0dde0c5c346816b16ce27e49798191154a2a2c0aa8be6a5e707a40f6816b15aa2bcc0a78be696cf07a40f685b7072a1aac36f81ef03be07ac2de839b15b2272c5b68a8d148a2d9c5aa86f10ad60d0c294858705e20d8c3268b6904fa12943cf52f18fda1f9c28e43178d5616c41c786ef0d0a16dc1ca86df03de07a40ef85bd073607b432692f5062e2b644e58b6d148a2dac5b486f106860bf429a827d094a4bc40dc8a5d038605ca18bc1ef03d2077c18b831d13f2064457b8af9137e4bcc57a52f583de077c0f581ed151a2ab455589b713c22aa418b831d25e71bc417e853504fa129452e92f1904a203c34a86c50c854bbe555819115ed4bb60c8856b15f127e60f481eb03da27e40c889e0a5d719345b452e98b7a0e6c32652e782164b9638786f6967b05241788b3d03a54b8e220803323f2107c93b918907794b862b78ab0a5bf15cc1b4424f849e38ba96ed2dd1cb9482690487d4a5bb13647285269a59a49a28dcc1e503c2144c0ad4c0d83c607848dc4bab861204d429d818e974330345d582171741303610a821d181916a629285850b51466608c919902354b6e18586730d514b66144811ca5af022c38352d589e613e42df52d3887e107a968c2df24a94b3e0478ac2a59b0f5425483d6a5970d3415952c9838205628f6c64f23d94b1e1aa827f0491230646084c2a58b107c2538420a58717f432886d10d814b0601783baa4a7008c92952bf8f8a102a95ec4d102814aee12688f4a57316543774aff80662bfa95bc3e90b494ad63018420a56700ac88751478982451c35852b1a3a6162c20f52af830601e2956c00b01952ee62ee8bb8945308f451452ab83de07b4015807aa553145489852a783de07a407c52a583de07a4951c48301f14a861078078a53f085438a529da52a032a94dcc1907ba2e9a94cc173252f1ce44f25295976a4a4e0188399072a0e6c1c7916286530e541c78328a5230d0c365528f890e03e2946c3990736) (ReplayFast.packedGroup 6 0x14f491c45e7862248aa2d3c5d522a51686188922e8abb0db492f455b8a7e4712236c57f14710e0601183e307650dfe256811886f70e848fa431d8bba373a18bc1f9054a36b2120c5b50b7212a41de83bb0bae1412118c38d072e0b820e3c4a5021228544ee41c58aba16ac2ad41c384ba08320d1c2df0419068629c86a88327079417a8796821b0ccc13a8a5c81fb05dc26f87dd0e6d014608587290e7205da026cbf3009a16ec1cc81ef03d603f445788ad151a26dc028827504fa2a14554861b021a2ab43548af70d4d043607e805103d607bc4db810d04f22a041378a87070207a453a81ed13c20e3c29a819302ea05140a487a11515064e07e8051168e2bc40f581ef136e09d4542804d17e62a3413e8aa90c422a6c2b3849f06fe0e140f48a750c0e077c39b873903b21fb4366858903462a72086c1eb03de26dc13c810c80a307a40f580fd14ea07bc4db805101ae0364543863d1539041629a82fd13d5014608281eb01fa22b4457804d072a16dc02886ab0dba174c57a405183da07ac07e89e103de26dc0288057021b2a04025928c80a3041408681eb01fa2a340f48a7506be07bc4db804d0b760e640ef810b0e5a064c0d08aad0d4a014451992c315122e541988386834307ac0f780fd136e04340f48a7503da06844f0419383d607bc07e89b7021a042c39681e914ea07b44f08193155a06860d087e0832704140f580fd151a07a453a835f115a22bc02681df00a2064c1c38333150a1854311868b0ba1064e0f580fd151a22b44578bf3009a1bd45ca8aa90bfa1ad430c85d080a307b40f580fd13c20bc40288a8a820b07ac0f480fd14ea07bc4db8105153a064c06b863d150d064e07e81eb15e2064c0f48597151a0cdc3788a7506be07b44f081df167a2a2c0288aad05fa0e1c3ae81d30343052c552410583d603f457881930ac62a840f48bf30ace48642cb8a8d066e1bc40868a7506be07b44f081ef136e077c06c8b3d1516014455682fd0dee1c3c3e7810b0212012c02c8099152a29a40828401078611b20c9c1eb01fa2a3457883370de204340f48a7506be07b44f081ef136e077c0d081a3153a03642c48b3d0fc6064a0d1c6ab0b620e3c0f58bf301fa1bbc34288ad115e01342dd83990c6a18ec8f686a925e906860f580fd151a0cdc37881e914ea0d7c0f689e1009a181c0ef86cd107e297417882fd03270714545410d83d603f454681ef136e2fcc2528499155218d454e40fd97e6013430381e9032627e40c881a3038606841bd831d01fa2ab429a810d15e24bb43fb88390e7205dc5f98193032207a40f789bf13f2068c0e181a106ba2b341ad81c715a904365f9819313f206440d181c3034203f4556853503d20d74566835b15aa07bc4df8335009a181c0ef8637155212940868ac90c4e2bb405285690462203439687cb0fea0424219846b0c7a2bba118c1ef03d226fc0e5c4a513b9043625280a304821dd4396810d038f012c02b82311581070e0f781e917e6064c0c889bf009a07ac37a86f115522be430e861f15da033c0528b8c834707bc0f48bf3032606444df826f04fa2b3431b8aa8834307a45f98193032227e40d082f105fa071456a41a183260cd40ef86f70f2e18cc0d081a317e6064c0c881e903de26fc02686070c862aa431a8637147e2bba0d1c1df03260cd43cb81a10dee18cc38781ef03d22fcc0c889bf009a181c0f581090146029456492190c42277455441a183de07a45f98193032226fc19a804d0c0e07ac24f84a524322aa43108ac901461bea0c9c04d129e25340c985d325862bd20c9c1ed148a064c55685350de616840d081ef139607a456c8bf303be070c5b4827d094a071c0d141c383d22b6433b8193155a1bcc2d081c3034207bc4e5804d0c0e077c0f581cb14ba0c5c41f8b3301462eec067861d15e2168e2b586ce839707bc4e5826f0395064e2dd83990d5201342e9894d129e064a2d0c1ed148a0bc417e8b55038b014455641c383da29142dd865b03860bc417e8b55247e2ab20e1c1ef139607145998275034207b452281df0386169c2d08535144a2ab43a98795070d070e0f789cb038a2ccc051827503da29145f985bb03d207ac2de882916be070c2d185690aca0b2c90c8b65009645d20e1c1ef139607b452281c51666028c13a865b034207a456c8bf30b76077c512870b0e9e1d4c02b8739161605cc91c81c3155a1bcc1c341c58cb606840f789cb03da29140f48ad917e601342dd839916c62bc4378856b062e0e0413e8b690d5218845568b610a6a127c05281ad00aa1d3c0e2873902e50c5e5b18af103de272c0f48ad9009a179c5b4862116c2127c0528a270e1e042406b80d9062d289e0f789cb009a2d8c57885e716d218845b081a10ea2289a2f3c6f103de272c0f68a4503d22b645f985bb0732077c2f386a915592d8e0d081ef1396013430f862716d22d84052856916c61d440d64b6383de272c252827d009a181c1bec6330c8506865f9804d06fa0dfc19f81a106760d0c5998b4d16da187c5b48b6303de272c25281ed148a16ec165852f0a6a2d9496d8aac96c707bc4e581ed148a0e641cd804b00ae08cc5854a0384fa12945014b4783d607bc4db8a8d17e6013413a827d150a187c5544af58b620e3c57b86ee955307a40f58aa903222bd20c9c19315ef193c8f54af38bf6)) (q (ReplayFast.packedGroup 6 0x20dc7c48fcd1cb2111425e85c10022047c7a28ed90116070428987b108c2108437187628f63010c1e887b10f661c9c39992ed81ca2b740ae4e49823e392241bd2b116d2490441b92709ce339c408f8eee906f12f400885c1090e19f4210858d106d48ae74b811f1e2920de2e08011084212f421185e10bba48ac1ee92070f5244d42618513106e4a9e08f8e82906f20dc79b522b99d620de3718836a44b136491551ff87b6329a33ec10f088a002c00885c1090e108495391170b1a099412f8a2523fe155c912817f0d7214dc29e80790cfa0c1c11552eb841208341808232a5d33e9c10c8f84a5cf011c64152b1a5622da2971c11f1e2d2d5626c8b5496db13645b652db823e3b6a969c3e3043a1c5288ec07b00f20f6410787148f4f18442fb911c8bd317a438a92070bd61e9a3b1c58d0aad17c60a891308bd317c42f4911d0ec6184289ec3bb07b244f295cc2df04154ad609380caa4e300442e08b6913c249c2958c0110b8249c2955c5dd210d47fe20691fea54b1e1c41852a387e64b0294cc5dd21614a5e023851315dd4a462ee90e2a51b177483150df8bba437a92fc4d924a3023c4df524b8bba3ab2920c5dd1f2d3e262f285dd1f1148de2ee8ca6a3ff004491b47a7a3fe1e9a91bc10f246e163c07c523f804231ca91bc011246d278622089e0a473136475349dd8b8247e44ee5237821e445c07c837503b548be243922b802217048d5c41d084649225c8c48723a9061e023818724d92a968d587a6822f0a24125407d80fa2da45c88aa5022e00c4572829d074e170c1ea83d70996133c966926907b2134427581350b1616fc0f78bbf00f2083c0eb411797222a9457283a70b86045a914c4530b7d48862c591ca9b33023c6dc4b919b322e4255dcabb07ad486671085db1c452ace0e787c31566481a90bc1cf23b92b262f18ac8a41b085c10a8c66a417024c51285bf08e61072901c4272345472670d84d91c29471623f8a24a3830d3412551b9856a0d3c09d51b183d607bc0645175833e066a897c785224937fe023870296d700a45b54da1a5160ad2581c30902751fce0d8813a8ec71fcc3b14aa582420ada540c78715010b5689784be80fb170c552807d09a22c0c16a88851b3345d46f74b478362034216acd9b1b32272c0148da105aa1f0c6d28b3d87ae0c5e2308a4e85ab0c5c3b38785168e0b52581c4d10b862cf44428dff160645d626c8de8a2a7467c14c514987ba2fba89ec093083a11843d7c4c30f5e0f42705c7c5078e101a6ffce1109b2382a6eec2db04c608321a5c34b0645289621d8a24969b11fc1eb4ae58b863772568cb4d15ca2b426fcc3ef07a9377693f84ca96af2d5c1064dd185a649441054bbb84c60dcc1064b8f844e082a33bc3c51b65045e2658117099d01f65dd807d0cee00c45c74dcf836205025f6c1ed03d604e25c7c1210b8622141eb92cd099e13ac93f858b0ede16fc0f68138966737e42ed8dfe8cef2a9433b807c95fb37ac546c5db1be129d66e785db1ba119de1ea83d91b3600a418b83b303ae1eb43d4820f0f0e1fe410582bb052e37f45468df8863b0a0c08d4317971e36b216ac1f9062e2e3c6fe41178ada142a03ecbbb154a2cf453a8b33063a38ac1528029227a2ccc18e8e2b054a0aec57e8ddd005247c41d9842307b22fb416a82df05b60484955807d041208941ce81af048e48b403880ce80fb04842e280310b8e006c33b807d00fe02d408b8185028213ac37585bea27b082c10781f903ae1d943fc86670bda37aa715cdf50bba37e2709c1f924061d9257ecafd0f5937766ee8e130bb638326eec5e10bba38aa6edc247048a0e725f6cbed18c60e047064bed8bba0f746334bbb96d22e465c88de897371c243c38b60972b0f6489e4b919b86491c01491dc971f0a946d04b8d854a2d825b6d24707652dae3af87a30fe207e41d985f90ccd2da65af8de496cf1d9c5b1c78516c32d1c0fc4b5f8bba37aa5aac2a5005212fc38287d10ebe1e8c0fd860f23e12d1e10791c1052d2cf66d185dd1b512cce7088b038bba38a218ec31d1b912be63ed87ad097e0f241d94af787da0f4a57ac04515a92bc62b68575083d2bbe56a8aed8fb6130a56ac08f0e0d2b3656685e30bb6376a566cddd1593177c7154ac1854a46c2556c031027d2aa6049847508761072552ca8b1ba52a762b685be952b1eb48ee4a8d8bde199a545c5df1bd52a262ef8e16950f1d7c3be9124950b023c8914a8184060a5a284c2a52419141e28485b30a0d29d61d385d894d3177c6fc4a3fa33e449251cc2bb0d221a3a519c42323e1289e289870c944b11142df4a038aae01324fcc2a513d70c7c89d49e1888e17624eed1d50bb1272e24083d6937f061c26040fd8a5e03f2082c1e5020926de0f38a029037079c40d44db83ce136a457c3a323911cfe0f2873e821b079c086483981264b8a2d4c4950b5120a61989236904f0f9c925432b80620caa40bc04d16051fde1a188268483129c12041c784fa071a3fac04723711fae21f92b08fc7047c4fb47e18056485a3e5c5d722911e8637888168f2f0c3c0d047958ad64a423bac5ff25a508be2eb803509fe1692116c22f072e08b2394c09525451bee09184ce8dbb181492046b58c0a48a2354c56b0fed1a2e2b587ea8cef0dbc3d04623812a4a9230dc379257118661bc917c8c2b) (q (ReplayFast.packedGroup 6 0x1d143dd87a3011e00a42f49207150a306c11e823b07c2054c02a8198a69f10bc21393351eca4d1c9a6c0291f2d4d2e0ce815505354d263a2819ca68f4214747c3d50f760f6474751bb811a46ea610cc2120b1471621091c5083d4d161b78266a67f176c82953399c922d9a999c05320a137262438dc8a3bb00fc4dfc08b137d392689b84c0885f4ccc99c933f1f2610bc610c5df1fb910be0298c21209210bc52d8de6885f00a401f808b03824d0c38186f90f5a2d9c1eb82a308c2392421791dca68700fc96b533fa66612f40a28125267e272c9a0c0531f214cfe99c89cb267d10be37e866b09ae134c287931b033210c42178054a67f4cfc02985df1fb54cfe029933f1bca22be00b800b002209942438bbb01fe1654457533f8052014c2ed9053011600fc37e866b0382014c0ce933d8dc64cee18f9054a673416499bc9cb266b014c82653339ec2272c998c0531ebd4ca6218931f847a290298dd1a917dd4bfe24183d6a59f16540ed52bf811e446a842c08f08113c2e7858123210943f6213915a9e1f023c23492ef257d3a46787811f1d213df61b581da80a71774029902e962b40b409181211c69014e029924094af295c091931e94af3bfc3ffc1211c651c16382879f8246047c73647059dd60484718405380a64bda33ece7f023e3bf2332cec5023e391a233ce7b023e3be2205c4c3079a102a1e5cef9024640f211cce87023e3c12029c05304720f2c2ee846689ab0afc81e446788ce42e40908e9e88cf1754994405380a608e41e585e51fb217547f140538a26014c11c80470796177423382a509aa023c36f92cf0faa1f443ed81a508d21efc3af8787004a0084204829708460aec105820f03ea08d433285d520d919966a78de314ae330226acf730baa3df2233c67d0bae175487e4295962a0a52029c053079608e482d85d52075118e3ff905a8473177411c8e0a857f048473d4239a6363d9404792ff054a179428984c3259e1f4c3ea87d10fb6118c2338a710f7e1d7c3f887870fea1024892829708560c5418c82bb057e08e40fa820f04163f8211cc2a50472183c382866509aa1bcc3cf52ff8bba4bfa95ac10f256a1f8297fc3cb25fe41ba997c2ed0ed94cb61e784c2a6574cac090811f1dad4cae71781231cad0f2e1e5802924814ca675b812121e14c9e2ee906ca64b3e642e98f9aa627174c83749dda26e2d9a1e5c9dd0bba0f2a3ffc5d320b90f2e1e5805320b21ffc26c8e83023e3d9404781871e011ffe991811f260a4c4c04781a50a261ffa991ceb70ba63ae2990ce55023e3b52705ce831423048483143cba5b64c6c0478427079600a47268121023e3e54767851314210f2e96d931b011e109c1e58e0aa63f047c74043cb88121eec1e58e8ea2b7023c8ad931d89b2130298dc05326294c6605987210ecd4c5e72a81211f7d4c562ee90589c172fbc3838e0aa627011c7805311811634c2987c5d70ba635d2986c5dd1e014c2e2ef8d44a613164c0ed5307847a4442982cf7f0ba63df2981c1211ec54c06218823d01654bfe2eb83ac80a7014c80e52fd810e1c1a97ccd35004e3e3a953c079146a01fa929c4d91d710886145864c80a74904110802500a6449e2ee8d56901f449c14c41b9837220fa3ffcf330ba64be2110d2db1182047c02985dd0442355c78080871bfd08862ee85e50442175c3ff42218bba179411087ffa0de3f84308c2a516cd08863ff87670bba17942e9903f1aae3c0483692a7010e011c14f8707000e1eb438e823d086207dc308920724a602c413c89fb0442173440752eb8862498a973c2a51d0d4ac60438702a54f1d9c5b381fb23c73f8c11e8d3ca27b1364743511f810a1c0a886c72501c142fe0ce87470f0940762ee902e9ef70aec92a4bfb8bba41ba5b4c5dd1ef52aae0b7815893c300f4973405380a627764608121251923062ee8e8287a3010c8f1405387a2014a33ed0bf0ba642f21e8c5dd254d0eb62ee903e80a7177402983c325622da41d6865b13c10eb62f28441075a12f485f8fff090e19f41328ab7223e0a34975415b863e2302029d01d0cb6179474185c113ba27842308aab0b163c042e08043075a026428984c30fa644343928a7107a20f645fd808b03824bb472480e501c205740ad8ff100a6128c13782bf0a660b2a5fdc00b00223dcc5fd83bb15522bc427a85bea03b44f426880430bca4bf479a851324da1f4c4ee901d1efe118404581c11c9144f697e8f3500860eb400585130b8242fc4f0913ca5fb0eb42eb903ea5f73ae42eb8e9ea5df010c96b52e3a5c63a623d7c10f01910eb697783ad0f5d20de727811f1da11ebe2ee83c99cb2047c76c43ada5de00442e083c9083a11841e188370a26010c1d687aea5f33ae408f8f34a5df4bbc97bc5dd25eb3a0c979c11f1e014bbe1e1883700524b6c976c51300864bb296dc5dd1ec93b2608f8e44888b4b6c72e43c9878620dc021844507b20f741ed85e5078e0f241d680291d921ec4976c08b03493b260148ec91ec93e2614e81f89d93002c04581c10dfe1bf437c87330e4e39240ad80e1196e05bc080807a875b0f241e383db00863e2472c811f1e8a3b6404581c11c921f4c1d686f89c931c9453892ec8f670cd440f444588460f0c41b80430bba1114014920717de1ea404591350986144c3d8ce491d9111162ee85e10786) (ReplayFast.packedGroup 6 0x4477e91331cfd156e16f855b07a94826735811f1dd1156e105855b02d50f8602092d680fb01f409083e11c9947261628b04a377176c81a51178bbe418a803c5df1d293fde08a839c9eff0b148d047fb80461fea70dcff10bb63fda3fdc3e300722fba03ec07d07c23e523f0c44b2451122e2ef8e2087c3122c09083e11cf117a62ef909c89170f8403e902c84b7002c008810f24f21f842458ddb04b60324231c1af07390f86231865b005217a470d83e1008a14243c287030bbe022c043808f20b24bfc3fd43e19c36118c2f4865b00fa0f840458087011e1fec97f9057024239fa1f0c4630bd201f47bf803f1a5a048403e8f7f007e0f842f44f7f854a00a43818b671c573f7c0908e629c3711ec03e93031d0131063848787171917a603e85e91881384686885df2009122e0878011222e03dc24581da9a73023c8154bf5a62641b2286c5df2099118e69c8bf508c6143452d8ded0ba637ba286cbf51a72118c70881210a1a39fa708c12125fe367a231c12108c63a142e98e869beb2f5c1c3446388c604843bc4d398bd22fd264ad357209d17a609085e8986b023c9014bf5986a325469c8bf49b77122c1eb4d3980fa118c696ca5b1bd1325664a8c3497eb01f45fa4c9580fa272c82b4c4180a6412a61ac05300fa412a5fad0650ba6419a23dc1211c8d118e0148427237501f603e8bf484ab177c7cb41278bbe3d1203ec25500fa118c093808f241611ea287c0531fb511ee0298db714b63d42093c12704aa01f4029850f008a11ec7f0450f824e1364014807d00a61c0c0038dc90f0a143a23dc47b1fda296c6ea447b89b200a41528b6b0efa1f4469c8006824f38442e9807d08c611ec047812688f700a403e8e110ba6118c61a8c4100a6011423d4c4180fa38442e98fe4986b01f470885d3024f049c70d8f5484ab09545fac07d1f2e177c7c1425588c6023401f807d00a600a43838703000e1e1412a84d9152a143e2878b6b0bbe0a947f6450fa1221424803425588c6023401f80291c22174c03e825500a611ee715935284ab09547bf407d88c601f423d808f1e7d11ee03e847b2682296c6e1447b88f6136403e850f0382464c7c68f97063e3e7c2ed86e31f39143e03e8f3e88f701f40939324862b49640ce407d9c22174c2318053062a023c046808900fa296c7af43158a1e37d41eb846108c63eec25e8145024a00a428783151bea2a543848787171a0f5c2318c41007200fc7088c9517ea36ec23d848b075e10a46968df9186a16fa6fac463062a143c6208039007e00a425e814500a64c743e887db0ebe1e8c3c383b507662e34211842907b2002c00881251bea335495a8d629a7312fc0ab8296988300a402987070e06494454a87670f0a2e347b7450f9c22174c2318c411a72472470885d30a1d34e68e48315005200fc6e443159c22174c23184d9062a31060478f68986b002c008810f0362114c0654315a6b2136470885d3062a143e52d8dee862b4d6426b84d309b200a470885d308c600fc38386fd0fb619ac2878c411ee2070418a450f805200fc381935909ae134c26c8b67054600a401f86fd0cd61c1c3ed8e110ba6118c7b48c350382130c98d81990a1e34e28eec1450249472670885d3266542fe85f829a954b2a941da50d78bbe41b2708ce110052049c7cc50098bbe389a7ddd209263938460938e1126aa296c6f64ea5811e38ae3838b3d8f8a2cf270dc5df260938469aa84631bef023401f8dd98e0e372e3e28ace9b931c1c54a4315898606740cc850f066a0f541ec83151a7310a42128054915f16fc2f7c48907ad118e2f784630052272c7c944638bde118c4e588af14b6372a457c5ef08c6272c52d8127097a38646fb85d32392386c54a82a50e121e1c0fc82970a12083c15d820b1bb11f860058227255d118e2f788af08c61f847b04463824e136423148af939617be093805323ba17bc01480271f6a3eec69c85d324e117be8ee8053209222bc0938ea50ba638449128e2b115e049c75285d31c2248940298dc900a6392415287670f0a205499c866703f214242f790069d4b014c9178e0e915f014c26c935700a6049c7528e0f00a6435c2ef88af201147768ee805326b700a47c851dda6b2014c8ee8f5ea6b3014c26c935526af174c8285355824e48e6029904e9d4b48e42e98ea4a6a7402c86cc5df21b14d462f68666a69f021c68053479e9a482e2ef8f6499eb177c848407d80fa33d2865c5df212d3e162ef90ca9c57121c7154e1180a648bc70847fb80fa33e23f0d343152908ee2ed9094824f049c11d8f8c8f4f109c9a3442f8bbe3e12093d20b0052109c11d842f23f646ec00580110ff64d3c8428a850f7600e43d187a7240e08d411e83d9197e35346f087e1021e049c064534f84763d6a3fdc23b1cf11e9e3d192070ff61d7c3d3520ba41608ec998c9cb2055482e11d91fb80a640a28e2d1c50a9e15249054779939639fa2f4c0531cf910be11d902e862b00fc8fd42558bbe3d5211dc42f084e4d3c11d85e9011e42149a383af0f7a1f040008029004e135c2ef87250e8a0f5c23080e594b6370c0e0819d033203840728315063206b413782550ef21d422f4cf3f047610bc21380292376296c6dc450d884e00a48dd83e194b6367a11dd34f085e014c9988f91084e42143e091350982135c261850f0a1a))))) (q (q (q (ReplayFast.packedGroup 6 0x5c03e80190ba2193c332803f14b636fc6e087b0972b3d8455dc08d1b311ec699783d68ccb37643838f7909b22a52222c5fb01ca3d9a1e4cabb234d0a863328029265611141eb8665172a005c03e80190ba219543278003004e00a415083c9023e1ec424083a70a0e071418f85df24a64d223d8c01700fa00642e886551f0111163328003004e00a400b807d00322e542e886550c9e0a8401485df1db10f263328003004e00a400b807d00322e542e886550c9e1ec4150c6851d92111426c83c9063e27ac260919305421f543ed866b0f0e066c14d836305a21e3c3a9868b228d2e560728b951ce2047c2ef85fb1d6d39c62fd80e50bbe3cca5cac0e52666156c738466594ae2e5403e8019002e45bc2e886550c9e199479a811f07aa3afc4fc8e869d7f0f6475f4f358cca005c03e801922de17443278b951e7a3ce44fc85df1e693ce679e801700fa00648b785d10caa177c79c4f3d8cca005c03e801922de17443278655172a3cf44fc8f04a4131f6428f49f989b227e279ecef51e7a13641529338a2df45bc9994b9594ae2e541ea83d900fa006400b92090ba2193c08f92aea6930ae45b252af96da3a1a75fcb6d1d7d48265ca916f823e17ec0728e84a02b006400b865522dd3eee8d48b6c972b2e54760c5df1e01280e1c785b7072a0c9c5014b9580fa006400b8ec1172a405408f83d724121744327870508c212047358fbb1ce548260728e718bf639c280acb951d82039400c80171dde3bac2fd91ed202a136426083d70faa11843df8a4f139648225cacb950d0a4aba5cac55b2666005c03e80190ba2193c2ad8f0526920f5426c8b94a66703949995349a63a3c129a0c6b108521fdc0cd53338bf63c0a760cf4d0ab63b02997c46117254c5e14491c0820f041c34a52af9dfe3f7c834855b823e156a8d9c5e320693d5e2f190ea9d1f0b7c0924e559dc20b247f34e4985320a5c18f8f09058a3fa261ac7ad0f8a3952540c2c91ead03960728e8f266119f677b811f1cf1039600b807d00324abc2e8867d0ca6195c0908e491502039401489cb14b61e9c6d28eb31d62022c01f919f16b919f64e5867d186a415a724c67d08f530d633e847b150203940148c35007e34b223dc47b1ec52a0652b867da55e0394724867d15020b2428a8e8f0e1a2d5403e89cb23650cb6045803f03820cb437f51b38032005c2e890610ca2417280ace73023e3bc27c0cf09023e3a2a33ece8f139619f2724ce8f13963d82540ce8f255e2a046efc9cb20bd2a06072802900fa006400b85d10c9e3a3c6ef8a811eb1377e7248e8f002e01f400c85d10caa03940148f8109b20a941eb932f13d6405473b83d50906047c1ec8ddf1dea0ecc9a187ac9f033a3c00b807d003217443278f5993964172724c01700fa00642e8864f01ca00a47248f691503136415283d507b20ecc0eb8a810f59392600b807d00321744327865501ca3d647c084d9054a1b14724881523653e0600b807d003217443278f689eb33e0426c932f1eb14abe98b92aea65f03940149325854a4c865cd8a94a62f3a3c07280290c06180452d867d20c2379c989c31f2563022c01f81c126921bfa957ce8f0c063d82747c42701ca00a41eb84611d1e100a6e0c4d91b813f4e01392b09e5b3cdc08f8eba9ceb3acc08f8f2c906f39d408f8ef281cb272c072432d8e660572127c5790659049e28a81a481cb093c03e8019002e039441b93211d92109c04790fd257e0f541d784450f761f041ec84d70f461d143c183b1004e049c18f83c90f7b18041214127811e4abc7e940e59e7e093c7c98427024e023c95f83d5075e1ef43dd87c107b2135c39287a30e8a0ec4000802707ae11847c6808f01c94c1618f829a8f63177c3d851d78bbe41628b8c5e321353f0627e868087933b7c08f8e60824f272c09385df0791049e7e081269fa70a6c3c287c323ae0f5a7e0cfc10bbe3e9a7e0c24f00fa006400b82c51f8243f495f87c10bbe178c3c1829b063e3f3c3008abd0ba219447e94fc18bbe3f02764cec91d81382e02091a2849f093c7054f438bc63aca72ac427011e45c2727c65922a139160ce815105350c561b982e0849f093c03e8019002e4cac7d28f430bb6272c7e4931714b62af4213808f1b9a3f2c0e0831f062a1022127c9cb0246048403e8019002e393c72a8e450bb6397c52d8abd049e0f5c3d38e6108c20c7c3805303811a37a2971c08d2345471630291c4a44b00dc96b455b8ab6068c91283d70b26471a95ac5db1ed548be2ed8f06a457005c03e801915793d5e76582c51ead08063618200a4070c7c7cf4201853a1a0203ec053040201f4748c11f1cf92c560478427154901f6100807d00a63bea100c2011eb6080403e83d71d22080403e8b15240648ac2e992e307ae11847dd4e9189023a42901c20100fa480c4e58e90a407480c01487a6a4531aac15c522587ae156c07a81a2a417176c84f5203840201f441b51338082480a100c07d040219926e4c5c30d1d080603e920b011e44cc9128029054a48bc26c91e11b921d9c3c28b6703f20a5c1009228a267482c03e922500521e9c00580110472174c8998f02a44b01f491252af83364cbc14c5279a0d249c62ed9062a26744cc742525985a62e3a917c07d14ad48a600580111dc244cc73152258016004476791331c99482e4e5807d0016) (ReplayFast.packedGroup 6 0x49c0148254865b4d6c09341519962177c6704127a12e2bbc2f88151011e1e9c92f832d14b6049c6109077264a37b2093ce45151a00fc09392ae9c8b41c49928dea865b497c0a88e45255214541648a5b065a37ca92fc5f102a21b8c3d38e4503e20e8483c8a5b0bf647b46f9907d007e497a0a8c1511c3f2acc82c4c218ca217f42e9837a82a31b8c0a8931320c105466f385f1057212f40e281f10742051416a8dbb04c2076c70f81510106021c00d8d53006239fa0a8c31f02a22b640a98155234117c661085f1265e4ce67f385db1fc14cbe610932f0be317c418f933926931b8c7f4534194b6374a99cc5f1063e023c02291c915aa494414e87c509a2136495f85df20e641bc5fa906d0caa30ca6ccc34706452bbe8d28aef267a17c2577d097209117c604785f115de1bf46cc86fe8be3023c2f8819d0cd61e043ea829b02ae130a2f8c1530be1425e4e591a51396425a555c08b007e1be453884d103824ac414e82931555495e1f1821d24ad425e84b8de526261b8c82a5097a12e09840a29333812a099424392cf01fd4cbe0ca8b7c95572aac09f51038bbe440a995c7530359425e4e5909682a31c340a881a4a64b00fc09352fd8bc2333a957d07b24be417a954d07f1c8a417a0cac5151bbe1e148cb914103292d4e8898ae8832b01145a98195024d27de1d089f69c8b023c18f8b3d0e921e1c7228ad4a39301148e44a3989b20a943338a39052d4a960438e451efd49ee04581c1058a42fa93cd2a50d61494e0f8890d874624328c7c6d1231d491e2f09034a457178482f51a78bc2177483851a5a0a6464e2ed904c93f317847ce42db8a223e7216ac9f90c020b6c16a512f805249ea7a2c4af0b7d0b567a282d51d233a4477d42d593f2180416a82db8bba005c00c807d13f23ecc2f0907085ab005c00c807d13f23ecc16a8f4516290b56897807d13f23d1416d87bd23260b5482851939e8a414a16dc9f900fa006400b8fb284c30b6c130820ca30307840f2815893f327e496d9180a30f17847b551819e8a27e47af516fa48e4692521c5dd204127e64fc8a430bba41ca84ac5e120fd290e4fc8f4520a927e6521901d13f140563018a08948727e497b831f0a26290a7ddc5dd1fc13dfe01392fc93f33d144fc9028962b42542ed909093f33d147bf912f13f200a47a2807d0032005c73e811f1df63eec8298af31412193c827860320924afc58a90150f8127e64fc912f9e8a3e424fccf4513f2414284bc50d1fb5405626882018f0620b414c82010d613eee16492a89f030b2428a832c9eff0c7c8144f798a22130a7a2c4bd1e89385e2ed8e168f6313643d84f4582564cc47a2812b1eb62cf452d8de11f1a00a49a14f49896e0ffa7a2c12b0cf93cf62ed90969d7f4a943594e71807e056e0468702825704ac0ad92789c2b461c7e44df78bc63e726efc5151bbd37c618082e29bbf44dc261483781160c7c738415b82b6178c0ad8837008a3cf4014812b1be23a946ef4df182563daa41bc15b0bc6056c09581fd106e3cb216ac51509b20b545ae4dbf80fe01ec146822a8f7b006400b87bc82b736fc0a2812b01ca01f470a8f3d1be23f8c7f38e550a2a3afc3868fe504863fa20a8c15102b537c6014812b1b0e37c416485150e1a0cb46fb8a5b1be537de072807d14b637b41218dee9be3361c01480e500fa41dc83d824320fe0c7c6fb905f25fe4ac46f84df7805237dc52d8df09c3f296c70f4f3d9c2a36fc0958a5b1f3a370c5a0c2c90a2a130c01f81c116813afe01484d91d7e2d7270acdbf025638540148a5b13963d846fb8db89e7302346ec42438032005c1214f35a3023e2a764cf9d0bb63e5a70acf490bb63d126e0cecf023e3932121c5fd048536fe97a812b0bb6309a6c3c02909b24c92671c36d064530ce3688680984f3a2408f8f0696fb177c83848378bbe176c41b4ab38bb6417a332c5db1d1111ee01b8ea484b7023c0458e148257272c095825b00523e52150c1c10339096e23d812b00fa199480a825b1866338c1508e711fbd096e03e8665202a11ec0958c3319c604ac23d866500fa40547ca9057184e41ac12d8703225e361a12dcc2505420514092803f16fa37a412d8d5508522acc20487850f821d147224d8781ca1c0c37e91a3105e19ac9a04ce3811e415a619c31f20d52df601c8cc68ccb04ac072906488f704ac23d44458032005c57943c996fa4212095c9cb088a36fc332801700fa00642e886550542051409281c5079230cc001802919c60ae4901812a99c700a400b807d19c530ce7dd801700fa00642e8864f20ba005c03e80190ba2193c0a2808f07aa37641ec8045007e361c6e08429186637bc7f2825b1ab5361e00b8ce3803217443278f9a8793005c03e80190ba2193c32a83c90006008c66682b919a20c7c09543c9802e01f400c85d10c9e3eec82e83c919992d962ef8d86948b177c671412b89b24c748c98b650fb604ac3c38a4502920a6a75fc7871529199600b807d0032174432a864f01ca41d483c89f90cc936fe6df85fb005219926dfc603088a48ac2fd8dbe9ce301147bf4dc1a3de42126dfc2a11b7e039482d4dbf81ca023c6ec808f167a1d243c38e45063e41e26ccc66b0f064d2a1e4c08f079119960728f98888b11140148f3e888b111415089cb0cc92e56186915e8ccb199452d8b948ccb)) (q (ReplayFast.packedGroup 6 0x1554357c58d009d100e8d5854f080517b60f88f830052013c6048013084e10c49a58fdd1a7a162c8e285bf1e9a3f6c23b92ef1ba513ce0f88f83001a171c00985cb046a034431891e2809f07c473184f3132a013c26881f1079a3e0c27f84f11fb23f7c01484c10fa21e8c1d981f10bda3f82027c1f10026172c027841f1fba173c1e685c709e619e400683c11fb21abc2138fe30da23fa43d48fd689e7013c4b788af06160f3433781f1001a013c2e384f307823f64997853d0026172c20f8fdd181210a42138d3d1fc618c431492cb096a0fd42f785bf03621602457c1f10b9e13cc006804f0b8e0f047ec80130b96107c7ee83cd1fae1a0435784271fc61b447f487a99e9a0ae472a46af809e25ba279c04f12de0f34336932f0a7a07c400985cb009e107c7ee8c090b8e398c27e84ff1fb2109c7f18629096a22bc1fa4403895616fa027c1f11812173c00b8423099e3f7c02784031fce2eac3578fdd09e64d4c3d4934d0b7d4d4e0f885cf002e133c7ef840317564d260b6816706063f4e1b982e29cab0c7c4a647a983e2164c0ea83d71ba63f6c234851112f113ce1e6801703e23d142798fe08d5f004c2e58421258a07c42e78017099e3f7c2018bab009e108c1e68c091fc21ea435784f3802e07c42798169246205fc1ea93591fb513ce91483cd03e23f5c2e780170b8e0aec14b8785039e13cc33c867f05fe0d4415982e302fa0dc40b344f3879a07c47c184d109e639523d4c7a91e8b1a842a0816902ce39261b882e28f5316fc8e8859302d91abe24285be8807392402781f10846302400985cb0d5e3f4c7ee86e31fd21ab4417898b0f86100c23083d71fb60f144af86eb1e891abe0f886e31fd21ea43575229879a07c42e785c7053a19fc8f8c4f71cc51abe2e783cd0d361a3c15d8e4903e23f5c14d878110561b8c3578fe89fa74b140c684209c9307c42e785cb0d86392418986c10f523fa2724c94d03e248a47f48e490d8607c42e7836d079a171c7e991f105c60bfc182867aa3e30f342e780170b8e05a4897867b0cf20d141848135056544be2a083110d4d3f4e0f89229269139568f88fd89c93173c0f88017099e3f7c3718bab83e23b847eb8fe705ce395428a89388ccf3eec7ed404f879a196c2af857d0aea15ec9ad8667115a265c1a1804f0c0e116404c81ad0ea620f436586ab0f522ac615c894c8f5307c47eb831f1e99013e2ba857d002e00340f885cf099e3f7c9ad8fd91cc604ec2bd8997115a171c1e68681053a3f5c211865b1f06172c3d087f7024e3b840bc8cab009e0a64189831f15623fa2027c0290f0a1df40e78fd30ebe481c02781f88cd3481c1ec932e8ccf16cc2d581f118123e0c2218a2517550f3699783d903e23e0c7f28fd7054a0f347ec80290cd23f7c26c912f07661eb43d487870ff24d7433346698cd20adc0f88f83079a3f64014932f07b24d4c7f28fd7054a30242e780170996133c27584e509a204d42df91670766163c3d681671e9a1e1c724466983e23e0c1e68fd900524cbc1ec93531fca3f5c1528c090b9e005c492866909a214dc1d987ad0f521e1c3fc866726ba3f7c267935f8ada4d829aec1f11f063f5c15285cf14720a5c3438fe68cd307c47eb8f83054a173c00b84cb124613647ef43cd83e2398c334935d03e23f5c00b932f26a63e0c7f282a5001a4d7c4928141027e14fc3b783d712420f347ed535f8cd24d749ad81f1002e173c2658fdf26c60ad417f830b06124d7c0b4868f1dc214547f35363801a4cbc9a981f11812005c1a7813b0a7e4d862c685bea6bb07c42e78fd71f063f9415285cb124e4d7415a8351068a1b044a68f4d063e3fa29aec1f11fae173c00b82ff06160c240b4935d12754d7e0f88fd70b9e005c17f830b061224e40b4935d8d1e39529adc1f1001a171c1e08f8314da2bfc2268bab9a7a09347f1823d11f919a60f88fd71f063f94152800d0b8e19a453684fb056e249a334d32f0a6e4d4c0f88c090b7e19a41f593248fe316342674669a65e0edc0f88fd71f063f941528cab004219a43be935b05761fc472a86e51c923d323f8c01702da05a42c78bab124d19a626881f11f063f947eb82a5001a171c00985cb0ebe1fc40fd8669046a1b0c3188fe30c1e08f448f8d3d056e04dc068535b83e23f5c5928f82a6b307c47c1822d19560f7c10e88d6a6af247449083c512494d562c985bea6a707c49a6cfe103e217749668fdaa69700342e381f10026172c21183bd1fb210742138fdc9f7707c47dd532f83e20f54992cfbb1fb54bae22083bca55f07c400d52a989b23a02555c5df155549d6362904ea4bf009c97540fd8aca03f240dc6f5103526de37a89b6a21f07c45045097874649d2195c12106551fde37887f68487174c12147eb8bfe1faa3e5c6530f952aa63018aa895db14fc1e94aab9eca049e09385dd269a17c4093929720b117c609385dd269a049c2f882d515da002404180951bfe061c7cb8deb0ece1e145b08aab1d052bb609385f103e20e8c023851305aa006c5768f7f1aae00c474145f1824e1774093832d8bca3f82093d097065a17c40f881270052009c00e800305aa34d47228dc303823e5c7c985db167a3e743a4819d0dc6480a84bc32d0742049c00e82d50be207c400d8029004e024c69a4e458742443a577c5df1aad17c609380291f06) (q (ReplayFast.packedGroup 6 0xb7416982d917b2047c0bc89e300f2267c112846285bb01bc61b85e3180d07560f281e303c221a443589d9016a1f8a088c3711be101be7368197030a2f940f281df03ce0aec16f82d705ba303c6038bd9023e05e4600811103aa2f0c02089e3135201bc27f8fe893c7045458682b1073901be0f281e7108601ec03c884500de020c6068bf083ab05e40f281e7021e024442188450fc504460ef8c0717b205e460081e503c6079c5d9802503aa0a741588297073a1e143918bc3022226a409b899e8e47010488f41d583be047c0bc8c01180e07940f0813f09fa13dc3918c290456085c03f807913c612dc51a81d50b7d1c8e08f817907262eaa143c353073a0a1c3914e6d830a012c7364197830a012c0cb8e6d801200340078e6c832f06145f2819709a22f6408f8179027e04ec17f834f05691fd60bc8bd8832f30c460781970fe92c369168ff68feb0aec6078005184644e414b4723851201e20c2cbd9000a308c15d87f5030a020c7dd8c13002a004c3fa802d03c6079c7f18b0d008a00fc6038bc324a64acc60e8bb30852102439180ae961b2c348c04fe39f763f8c609514197e2049c6074fbb85d2205a3fac2d518261fd41748c168feb1fd42899140830b06140f889f7102f305c3e9c5dd1851061615d8c07030a30c46078045230229c43bf85091801061615d8c07008a4604538877f030a0a7414b8c0e830b0014611802d181e06140a084ff1826049c5f8476f8bca305a0c2c2bb000a308c6038045230229c43e981e503be07840c2876f09a213f427b813124da305c4fb92cd07ae4d54434476f8576301c022918114e21dfc14d8313028a08c41fd8bf1063e205c61d4185805a130426184d10a2604fc60b8185259a1dbc1eb4005981e00145ec8c01054a30c44f4c65309e222124d1c1e303c2020c0cc8bf08e63177c6034197854a3002002c2bb181e2f647dd83a503ca078c0f082970f0a1d1c4d18c3b13d22f943988bf1000a065a4f4c1e503c607840bc88770fc6020c5f88197863e065a4d1c2bb181e2f6401681211f760e940f281e703c246ac5f2817910ee04e44f489a30fc6039c05a876b012d46ae14b87850e8e07940f181e10e622fc400281989f772f64090829d181e0e940f181e703c20aec5f891ab025e46bc0cc808701163eec5d98bc3021e211a8d7c66b0f020a5a8d5cc0f17e2048414e83a503ca078c0f082bb2356219c7dd82970f0a1d1c0cc51ab97e204841d282bb026e0d3c2648573025246ac1b8858f0996076c11f85cf01261f8a8d5c1e503c6079c0f0804b10d226847dd92b3016a06645e18e6d0e8200fc53881589fd300a46094fe3805230027ddc08701162ecc9598bc29cdb2f645f287e317492d1e04991b10b7e28945a34e55a58616342b6855484c7098c9374731852e1cc40ac4bab827204fc2bc81ba8fa304d40c542a181160a823d4c56f081a1562357c5150cd345040ae46679cce46bc73645ed81ee4c2407d45538cbe0aa2279c12f06d111b62c980ed2259100e1488118879f14f435143cd8ca21a0433c853d06161a9a100c65309da132a04dc1f10cce4b34027c09b079a07c40278fd909fe398a027c20103e23e0c014840303e2013c100858b07ae3f6c2368fd70a9a152c7f482b91e9a3f74047831f0532252c4a38785079e1c0a201c1f11f0600a41d3804f0b1616b404d856d09a2004c2e58fdf0a06100c8d581c48403013c04d856d079a07c460491f10b7d055e18f8200813f19e41a882b28137154c236804f03e230247eb8f830b9e005c00685c70026132c7ef85ed0d5e19a47dd8fdb259a0f542df876f07b228dc536857109e63f640148a3103f61d9c0e791370762130c73183ff02f201cc77080cb02ae34f4888809b013e211a334c1f10fa117b6027858d03e230242a9804f002e00342f6813b0ae616fc2e784cb0026172c9978a37095210742aa45ed83e2398a1abc35706d1154e2e7801709960f342e385cf0aa619e42d685b3009e1ae42ab4553879a173c00b81f10d363d1426586688a9f2c0433f446d879a07c400b800d053a398c236922909ee2c02236c7a90aa607c4731829d009e302400b800d0026172c2368a37083a12a42df876f15e20502236c7a90aa607c42f68fd90a9e3fa47eb8e63053a013c1e68c090b9e005c00685c71e9a0ae418f894317561a040a089490ae211b41d485bf087225125d5c56d09e2155a3d4c1f10a9e3fa40278fd70b5a162c3d483d71e9a0ae47ed831f1296250c1e289468aa71abc2a781f11cc6013c1e68bab0ada13c42a94bab8a9e0a7402783cd0b9e171c34085710ab12aa604488af885210223e8c3d726491ea6027858b07ae16bc2f683f48cd32eac7ef45ed83e2398c14e804f079a30242e7800d0b8e08bc27f867f078214f42c68a368a9f07c4731829d009e0f3460485cf002e00342e384030cfe04fc2a0854f1fb216941e08a370b160f5c333454f83e20f342e785c7053a398c20186810cfe003400b813f0a821b5402785710282302409486691fba1dac2a78fdf0bda16fa334c1f11e9a3e0c1e685cf0b8e0a7473184030d021b447f18427011e10243dd87a30cd117b62d7804f097a2aa42aa4403809e0f340f88c091f06171c00985cb09a215b427f84f109ee3f647ef8029098249243e887db08461e8c1d983d90bda3f8c36886290806) (ReplayFast.packedGroup 6 0xfc285808507320e541cd838f17f22154461851313962fda42ac38f072a0e641cd81a517f117c62f88bf28e13144c38445f193c604f44618855012a21ec5e685f1178d21564f1813d0dba21545378bcc90ab04f44f18605083a120409e88c310aa144c5378bc890ab142c04388c318321c2602381a48a172ed409e8093252a02ea128c29d22a507a60f489b8827b04f45f941e983de07a40f5825114e6028c4de425183de07a40f580ab014e26c209ec13d158e3dfc3e28087115e307a0a3c5d3231d04f64618045181204f442a88c300722e9c004813d03de07b403d8a5b250504f6461803f0072011c02289e303de07b45e08bc9172e2f2c5df8147001201e403d820f07b209445e78c210a162eb42149207177a1eb409e87091f11142e00880090a150946461803f00722e5c0f681ef001201e41078bbf008e2f245e58ba9158d051e461803f008a2f0401c8b97177e011c5e489e3072a0e6c0f68a03175a10a45e88c2104a22f3c11e8a1b028e26e25e8c395177a00b46d0813c975308f49118c3496b300e401f8b9696a700a45d84ac783de07ac30b8bb494df025493949b983de07a40f58ac714de02944dc4b0d805a4aba4f1c1ef03d60ca44f18bb501264a724f1cc110652230c0f781e9182a30f45f98027063e4ac44f18bc4960302a43814ae380861c0a569c02b15a6280a56fc5fd073e4582532c5d323d526b609089ac827b16ec0f585b703da299409e4ad386f646c2461c8c317cd2996280812117d9295638a8062940707bc0f5802b019527d601481f893df175431840bb83de07ac8d880bb0195142e0f781eb019e032c049850a90f70e541c7855110f5278e04a928e8c2f185c06749d9802645424d6c1eb03da13bc92249a3887e28ba4b1c021042a44524acd1250042467a262c8bf212e1312461cbdb023e07a40f68166917f16c4501487d957a0ca2435c86b16b2052c569486b829e052457147158e2e1be2389cc390bb630aa262c5b10b6e131230bc1ef03d60e541cd824b04921c5430b850b073e175401980cb00261c4a30bc1ef03d60044956450b8e2a0e6c1ca8249049607bc0f5850b0c2e032c00980150e270ca42fe887d0ba113162aa84c4801f003400785d08c2f0e6c1ca92930491142e38a839b072a092404c81ef03d64a741cd83950496305411a839903d60e3c0f680090c2e300c285813b22c5142e61581ef03da134428587130ece01ec0e78381174d211601b911315d51c4e2dd81ef0b7a07b41ec83ff25421c4a30bc39b072a002412585d3182a07bc0f6802300522e7c5e9807914ca2fb2285c5bb0b6e174c0fd86170a150ca62d885b70ab20ca238ac37b072a0e6c125824908a23052312cbdf011e2f42310c03b16a5185e14e8bec86f70e541cd80bb04910ca6194804c818b008c5cc40bb817603141bd8423072a0e6c12584470c2e189438a437b874e08d421185bd0b6e100422a84570c0e185c3128621018a02ec422837b180521560f781e911850dee1bd809903de07a445f886b10aa230e13280f690ab16f41d385bb07ee10042d881ef03d2123c94d88c310aa258c4ac80d9038d22fe8fa840110f9222e01e914890fb16c42db84c515be16c42db8554898b0e541c7887a86f707c41d0837b00360b546128395071e1312422c5b70b7a0e9c2008457018a108c601823507320e541cd838f108a45ac5d3929f07c630aa422c23510d51c5611a8c0510d630141ca838f108a07c438a83a106f6006c16a8c45098b131443dc32300991c565d48c4307ba1c5410e8c4690d707bc0f6911c908b2ea46028c0b253e0f8c62347f582fa13dc09d47d58f862b3a3e8c72f15fe4adc2df472f89ea13ec2df47218a722c0235dc4291549173635385390995140e29d84ca89e714ec3e844bf87ea0ff40178a2c88e32bcc326446386e205a4896440382d2076a0c5c68f0ddd04be184812f03150b7635d861a85a70bb414982aa850f140c8a7850483bf14c402d85f90e5e042a0eac3c507c906de1e28470836b06d40168baa832f1734412418583e20b820b1c87b10fa006a0afc289049102be45e88bf003502b626484c70cae2952037c34f09e500160c28be50fea0014611818517ca065c03784d102be07940f181e703c20aec5ec802d027e0a746008c0f052e1e14390816310d221ac4d0801b03aa020c5d98025015e02b42118235047a30bc2e98a2d18260ea421489ef183a12dc2ff8095080618b20b1c2bb000a308c0cb8bd900de13440c28be502be00b409f8c0f053a0a5c3c281cf18020ac417f813b03be0dc4143839d02c6304c0148e13041e01fc03c83d913c60a441d88bb3084610c42148c2f183a174c2ff862c82c700b409d85d7078207940f3857d239a0304421846282bf07940f181e703c2002c08f82d502c6057c60989d91342175c1e0857d018206da037c18517ca07940f181e105a601bc08f816302be27d44ec8579036d01be0ef818517ca39b416e8005184601bc61b8bd902f2211409c8197027e13dc2bc8167097e144460b83d507ae0fb49aa44bf83ca222c25f92af0faa19ac4d149a987aa305a422c2bb181e0014611806f186e30041698bb3004a0a7414b8785039e44dc25f8511182e0f5417483d90766304a231c1e503ce07844d08845256607742c789ac85a739b40cb818517ca07940f181df03ce)))) (q (q (ReplayFast.packedGroup 6 0x16ac0ed81dd02f249dc1fb438d92aa254c32e894886a3027400b800d06a215fc1c682b716060ad21c6c5710af6027400b857f06a204d42af800d0cb619bc36c86d30fe60acc1c6813a8ffb22a41d488a48fbf34ac11e8f66871b23f44ca898312de22b419f852d0156078c0d6874f0ea620743ef84df0752257c1c683250ffa25321c6c6f306b20e344ce88e304e60bec1c3499d80ee45523fec1f1071e09a43fe82fb11c601dc11647fd8de607c41c3869506b61a14171893a8fe7003400980d10b96107c2e383c1055e23f44b788ad0156345468c84271a251f1e47c80ab12d51dce05180a511e904d63b981350af615fc36c89e28ee70d3404e8017001a0adc8c5839706121fcc124415f8b9618fa09ac15f026a15f43a8c56f115904d61a685cf013a171c33c830b0566196c09a855f002e003400983c106fa06c43b980cb027622a445286070ea21f1c451415f869a173c04e85c70cf20c2c159865b026a157c00b800d0026067c09d815f132e26242b78a6d12ea0df43b980cb0c0e1d444b387c78a560ea43fe84df0fbe1f1a3a8c5b50b6601cc1ff437d8b8e172c4ce824c82bf067c09a85ab0fee1a2c3038751049a47043878773071a0a2413f828b0ade217c48a89931426035406b81dd119104d61a6855f0b8e172c04c824d02be09243038269072e0a2c15a865b0db218a42be856f115a264c4cb885f06861294367837d107502762e385cb0aea15dc09a8099013a09341a6899d8c520a2c124413593ca15b42bc85770aea172c2e389ad026a18c427e867325960e2c175830905fe22b44468a191362267250cc65b0fed280e191816293cb15e42ba8607013a278e3b9824c826b0adc09a856d0af215dc2ba85cb0b8e26b4318918b07160bac18582ff115a265444689b18a6a26c44cb49d986461b024d8c5ab0d161d3c39c8173028a076c49d8149119126b62bc85751ab21dce006801301964c5c068409d813a15b447e43af886210b481d409d801a004c2bc857501a215b42bb85cb15e2134414e85b50b56157c4d682b7009a13ac09a89b1117e1dcc04e80ab047a026c7c98f8f0bca0ebc7c847739a6a0cfc04d8d531aaa353c6a68d5b084e1dcc5aa888104260854294870a9363172c2e38631001a004c06889b1114a26f66ac89b9a0b610a482049b18b96171c318800d002603444d849ad8b96171c2bb85750c620034009857901a215b44d688ad13633564055896e935b13f446185cb0b8e15dc2ba86310b6a26b44ba860d0c9a266a4d6c5750aee13f446185cb0b8e18c42da860f0c1619344b848c387260e5c15948bf9166183c45248af83e2390473982c51d310c560f8831490fb07c411688cd120223e42e78017001a171c476867f027e19843db8e5d043a3ae243dccb719d60b1c66b485583e200145d08bfd04322e7234bc2fb0bea1a5a0dac27d021502de008800902f204e405b83530369005600a89d89073005c02985d0904f0b7c3fdc3d70c7a08323f0c11f02f2059a3e8c225044e0e3a1abc57f06ad1ede635878d98e20a9463c472f99d2329c1528cd68e57132c91084ce8e271b6434046dd87220c1c5d5446d8b2603b4256846d03ba0e341b887d7023519c64fc8f908c4b02342348ac28c47004407d46178b860dec37d404d809a1cba2f8c04d0fa116fe026935e8b7b01343f045bb809a28922dbc04d1bb516c602692d48aa3013441c450b809a209a262c04d236d117e0269166873b013451b439b809a46220c6c04d03190e6602687b6872b01342df438f809a0e721bdc04d07ae162c96684cb15ca2a720d0c2df04161a3c187867103410ca604a89e4864f030c96c41ef812a1faa0f6c04d0ada4b348c683d683d70f642d241e9873e175c88741a78bfa47a2026c04d0e250316302876b0aa2004421040bb88d2069a026c5b10b6e031402680bb00a61b8c2ac89cb183101361ca838f009a04f63718326817702ec0628399072a175c15a8bdb017600d45f640c58176031409e81e9135a07ac4e58bdc83d717945ea41e98dc622fa09ec6e30651031605d839f03e2131432b85d10c0602ec1cf81f110f902ee05d83d907aa07b205dc0bb03da188c46180c5007e2f12062c0bb027a031422381e9182a108c5f78029004e2ec2062cc15017616dc2de813d08be024c56985bb06f616c40f580c503da188c1cd81e908464c6a0f6c0bb027a30541bd85bd0b6e07b422f8093252646c20f6cc1903d202ec09e8447182a07b40138bb883db230c023813d182a108c38387ad24c630aa0f4cbf301162f1405d81e9010e2ed20f5c031168d02ee05d8625027a02ec60a81ef0846230c5cc87fb17c102ee60a81ef017600a40118b9e817707bc2db85bd027a115c60a8031017602441cd81ed03d6004409d84d10106108c8c1439b96b2230a0f7c5bd03de16dc09e8457005607b460a8ad300f60f6404880830736305409e842311862f4c0148bef007e2ef21cdc5bd03de16dc09e8457005607b460a8ad300f6004403c820f07b207ac5f6813b053a13440eb8c0283d3121c395413d982a04f4014802703d22ec40f781eb0c2d07a609e8027003a07bc0f58a1916a504f646183950736142c04c85f1027a070412481e8827b17c428589e3027a215436e86b50012134404288c3007e1c1c3d681ef03da0ecc1ec807b0f19215609e88c30be2) (ReplayFast.packedGroup 6 0x262c49d87570b0e05540e8413587ee02a42b782b9075e173c1a8809d0b8e0e3433c830b0cb604d415887f70c0e182c4a6800d0026264c464819104ae0324148838f06ee18d448a80ff12f6037c6dc4171802602a42b783af0b9e0d4404e85c7071a19e4185865b0b6a05c415887f70c0e182c1428992886702a42b78ab0850b499c1bc838f050a0a4431a80fa82e3127c1d7834107ee02a42b782b90b9e0d4404e85c7071a19e418581350b56157c0f888c305660e240ee81db028a151c0b884330452160439b914d03591606446858111c505c61a08017001a07c400981ad0e9e05c439c804b04521ff40b188d50b0314bc17c817282e3005c00680130e9e1ce43fe81630a5e05c22a3c5ab07ee173c1a8809d0b8e0e3433c830b05660e240ee81350b66063c219849f015215bc15c87fd1299127e1d78341071a196c2af849e8867003400987ae875f02a42b7813511f902a61fb8351026a02742da800d0b8e004c2e583c10b0203443188433015223d4481889911e2151c052884b075e182447f82910cdd0ebe1d78549a06241e418f8f66875f15241d789b88a8f04d41a880a912060fdc44c8343086623c4006801301a20e3432d855f112a1aac24fc795265620f2054c4330b96171c09a83510c62003400983f701a202742c083c1015222cc4ba89550156356418d854911290c6e2d48d4e84af1f7c69440a98866172c2e3813506a218c4006801307ee03441c6865b053a157c1a08547114a251412b849f0d9e356483c883f0152078c1a086f101363e64818823706360af652e8213057a384a24fc2570866151c1fb88a506a20034009813501a2172c2e386310b6a182c4b8849f0ee6215c148864c893f25146af8d351a9a0c7c3ef42578866151c4a283f7114a157c1a8838d0cb60034009813501a2172c2e3863106821aac3ca8833107a1ddc3a98257035a0d7611e82550135095e24f8191118a499c06a8d590ee6215c075890f04d60d7412b45478b96171c09a83510c62003400983f701a202742c083c10c1e151c2a489bc8a8f183c14e835107ee0034009813501a2172c2e38631086641e42a388a1015635ac75f82988a8f127c18f903088670ae41a8809d07ee1afc2c043f78b9e0d4404e85c7071a19e41858135069e15f42b982b30362265c2e585c70c62004c20f800d078223f42a38432871b0d4409a809d0b8e172c15b838d069e15f42b981b1056a18c41c5832311fa172c2e786c10b8e00341e083f7132d10ce6ac8433132d16a62138d5287ef172c009841f07ee151e21989b912dd10ce307896e871b0adc1a88135013a157c2e78017001a171c0f880130b9604ec18482b507120cbc1a2843303c60e34360856f01a218c42d48903131225d44aa80ab0a8e06b43068753133618dc371891705c609ac1ae894101362edc6a682bd070d16a60068013026a172c04e82b7002e04ec18482b5068a173c1a8838d0d8215bc0688433065e0e4c1c485b50b56157c2d4883d0ea61a2c0d487730fe602ac4a28857032204743aa88c48fe716d42d588f11096064408e88b70eab05e40ed45a98b9604d41a8809d056e003400b813b06120ad41a285cf071a1b042b786ab086616cc35487950eaa23e432e85a912011d562d9860f12d619744b985a98dc61a921c6c433013a0adc006801702760c2415a8345065e0e4c1c48351026a171c1c68a6d15fe20d4226899711fa2534378881d10be028c1fbcd590fe6357a1c6c43303c6027415b800d002e04ec18482b5068a0cbc1c9838906a204d42d985ab0abe173c009838d244e15bc4cb88fd1306253437888bf013216f406481ad0eaa0fdc46481911ec63db47b484d90d8a3dd21fbc5b50b6616ac2af81db03ba03b40bc83d712f6262c1fb85a912bd22fe37885ab03e2207442f80a304ea356c45f81911192076c0bc8161045224ec471835b05de204a45fcd2f09b234c240ec1e30b6a16ac2af81f1023a05e403882e103b6238c49d88c904e60d6c1778191070e1ca63a981a8871b10cc04e82b7001a005c09d8309056a0d141a88135002603441c68729103a2254055823d12ea3e6c3628f9e912b1ff46af481d92aa183c4a247fd9a9a0c7c69547f38d8a356a394c38d0b96171c09a83510c62003404e82b7002e04ec18482b5072616d447a89030c12193447f466f91ea0294218842d10960464537903a871b172c2e3813506a218c4006801301a210cc04e82b7002e04ec18482b5072616d41c688f511f23564052884b023a01cc47983a920810e362e585c7026a0d44318800d0026034404e8433056e005c09d8309056a0d141c983890b6607c43378945129202ac6c88d751ad635241c684d90d4a362c91e82e11a4e0b14497466f8b6a16ac6ac80a30156215c08e849f02f206440ed88c48867027415b800d002e04ec18482b5068a0cbc1c9838906a204d42e380130b96226445688b3115222842b78a6d0de2034431888a5117e151c219849e8a8f00342e38a6d0a8e15244dc8d911aea13646c5449f8fbe3d1a219c8a5001a005c09d849f0ffa228c21989b91b2a0c7c6b5449fa18a0c7c8444433880222942af81f10b96267444b82730cde22540f0835f0e5205e403982e1108e227c24f80a705de10cc3e486f68e5322542da85b303e204741fb88470e52029c1338d0701ae226a337c5b50b66)) (q (ReplayFast.packedGroup 6 0xc14185869d03620f041fa804f072a0e5c6dd8a348363005c006813f00fe01e425b835d0096196c1758391072e06c451a8249243e15341d383eb0a8e05a42af8981126e248c47c8573110d157e00b81690abe03f444f8899113a22ac2b9c1f3029e38ba2afc87710e222240f98e5f15f6395a2a6c04f07ea4bfc22b41b18b9e171c340800d00fe01e4025865b05d60e441c580990186030408789e70abe06c430e86d1064a153446f886d11a2233444b8339103d15362bc854d1136227c44c889d1162219c2b988a08a9b15942bf881f0a9915fe19a833f06762cb22bcc911126e248c47c8985110e25242b9c27103e61bd40f287888abf005c006813f009607c41d3854702d2157c4888937110e15cc4c0455f802e05a40f8855f1136227c45588670ae707fc0a78e308abf159407e854d90ee21c40f9876c8a8f237c43680fd112d13f60f883011fa513ae2ef90a487ef173c00b83f689d32df404d44e58b9e005c24fc4e50995118e2f29052889b24e41e289308867179404d43f78a6e132a1e4c54d0b8e172c22f839d0c920ebe35c862886fb005c0f88167238605b21aec5cf002e132a1aac5cf002e493c1eb434783e23bcc18dc5df1e6d0a9e0f8804b00ae08b4468409f8b9e171c15b8309013d06c602784af07ea06c422a425783e208b2123c1f11c9639446358e5907c6086446b422187f206cc1108c9f19420f6c108422183e206cc10c8f8707c608464b285f512c106ce47288e70be6235a0d8c04f095e06ae5a68394819725fc1e28964813b118c0ee404f8b9602742bb85c70aea032c12b8631001a004c2bc80d115e2013c0d58f931f3210b41ae92ba835702742ba80cb04ae0034009857901a2013c69a4117a4062532065c5cb013a15dc2b6804f0b9e1b044a681171f1a0c7c79f409d809e02742e78017001a171c0d5857b0ae215fc1e084cd0282032c0b88982819706ac2b885cb002615ec20f85c7001a0f042bf86d3068e032c15c824d115a25bc47e894d01560c6c3fe90788357173c04e85c70d02013c00b800d0026172c7cd8e4d035605040d9857d0ae63cfc1be83c1083e13343188f8f1f263e5487e8f9882e34b7472b41179f56480c7a5404f809e045c0b88607013a00342e380130b9615ec2b885770196247c20f83c1049a23b411e831a809f16d4027811702e2181c04e85cf002e00342e3892d0362247c913857d0aea1a0449181411d0e19741a8892b089e169430a824d11a223b410b823d1aad06c604e8117125a05c430385b50c12183c494822111d9045e1c68171013a173c2e382a50422091c0d88355054e1a040d581171ab50a9e1aa8211071a0a940b885b50b56134402684fd09d6410c153906686ab091c108838d02e202742e785c725ce1a0427c84e909a239ec74082a7805245ba0d4ca0b0351091e10881710c0e027400b800d0af615dc2bf80cb0282045c6874211813a005c00680130b9608442bd85710aee15fc20f81411cfd08461c682a5013a173c00b800d0b8e004c2e581b104222bc420f86810ae605049734211813a173c2e38e7f1f8241720d8c38d013a173c00b800d0b8e15f42ba81410d024b9a0d5c09d002e00346e741178c0e08f421692ba81970034009857f01a2032c1aa811682e302742da85ab002e003400985cb02e206c457885750aee15e42b683af09fa013409c83c9054a40c481590270b96171c318862905160a9c152809b115a265c4b7865f085226546a687970622091c471916d042206aa1e4d05d208625bc21483c8875f06c42b685790aee15d42e5801315e213440b885b50b56171c7428631071a0a949738e7f0b6213a473d8e81075e0df404c83c9915a1fdc4cb43af848e343c723842907910e363f2809a836305c40d88e85068e4b9c73c4347813a173c2e38712836305c404e85cf002e00342e385cb028206c40d9857d0afe0df43408631063340c4152907482e3027400b800d0b8e004c2e5834702e205040d881b30afa15cc2bf837d123e0f0420f8631137905c604e83470b9e171c0b883190d021b647424171813a0d1c2da85b30b9e005c0b884cd08be0ae448d8e471d160c7c73c4359a04e411c18f8f5c82e302741a3892306a205c47424351a55239ea18cc5cf002e0c648338351068e13321a8d033013a16d42d9845f057241f47b4831f12350d1e04e8346863341d404e8319068f15b44934319813a248c0b882bda27a410a154c52f05fa19741544237846e3ae2148c3550c3e0a2c12542859d2e0a9475e4257868e338a11bc2a51d2906ae1ac881282e300342e3844d078104d69a289148153085410b8cc8813b0e3405485cb013a4b841a28ce2813b0ebc054856f07ee173c1a8809d0b8e0e3433c830b002e00342e58135013205c43788341035610cc45680a310be08dc18f81911f1a39e4464823d0276499c1bc80ed01d640c440e864b0c7d08de054856f02e20fdc4568135075e0e3432d82370c0e1e8211bc0990fbe3cfa0d5c0a90ade0ae44a6855f075e05c41a0838d0cb61b2c41f81351eda1bc414e809b187640dc7cf8319004a08dc15e417186a202a42b78996826b02a42b78351132e02a42b7809d02e204d44c1417187ee1d440544135875e0d04054856f0b9e0d4404e85c7071a19e418585ab0abe05c409a82b3071210cc464835f03221bbc0d5868d0e96) (q (ReplayFast.packedGroup 6 0x160464e42d383ca030c068869d0d42196c00b800d061e0c2c182831105d60e441c5813f0cda153416983550b7e24c448e896710a61bc413c861d0c3f0c8c4a1461d8f120a4c2c045bf86aa013c00b800d027204fc1e985cf0b9614cc1438323037602642df86c10c3a21444a3849913e5187604d85a91936085c64b45a9863e3342169c8d311a2235c47488490a660cf402c81770e6e1dc4169857f864623522a6c017001a04fc27883d30b5e05a42018547070e32041aa88dd11ae0f14470435580ae017442940fd8a6601740bb87370ee203f42af81f306720ab207ec05d03e2328465882170e7d030e068869d0d42005c006830f06160c141888391072e0e2c061813f027213c427f866d1e920f4c07e83550b5e12e425983d30b96171c314824b0b52173c2e589d90b96004c20e804f0aa90d567a485cf0b96047405f83230b5216fc36040fd90f221dc4368017001a004c1e9854d10fd030e06886a1002e0034009830f06160c141888391071603f41aa83d30afe030c43f887910ee21b42a6c28706bb0a4c50142878b6a11742c040c38d4203f4182831107220e5c2a6824b0492030c143866d06b90a1e02780170b8e172c31484b9072a18542c78169050d18562e78017099d15361c8838b064615322d4c3250b522464468891d00ba326c2c0809b042e0b1c675458183e216022d4c5a911a6235c46a829308ba334c66a83db19ad117622e83df07c642022dacc9d1f420f7c7d345a983e216a4478892f128607cc02e8c9d0b5732a41638c988b5307c42d4832700ba0a4c47981f325d116a60f88c9b03e623bc1498581995a085c66b454d8d42034407e8355009e0c3c185830507220da42a688a3113a225c44f88a11132017414981f31939153635080d101fa0d54187830b060a0c442a64355809e12dc1fe8355072915362bf82470a9a234448e805d18dd15fe00685c72309153600b854d043e279c07581650b0207cc46988d50afe22d22c0c8ef11e222dc2bfc293029215ce0c88ec68a9b07c42a681f311de23c447981ff05260174656454d91a623541498e78843f233c0f988ea81fb1a8402780fd09660e542ca821e876f0b141638e42864f234c02e8930843f034435080fd09660c44182869d002e05a4185830f064e087c143c54703e238c42ef8e3e843f21dc436887103e606b64418879002e0f5c0b4888907fa21fc1e28fbd1da60b247d040fd81a21a74350865b009e005c00685c7061e0c2c182831105d60e4410f83bd07a60a1c0b480fd10f221fc44088871112220c1d483c5035a3c6c162908081fb0f4c2e3800d077a005c0b480fd055605460f883b70af201740a840fd87a6171c00683bd009e4d5c15580fd04d606f405f854d0abe15cc2bcc8d3029e23822b9c05d03e648da2afc8f7078a23ea155c1f11262235c4ae814f03260aac123454d8abe0f1446e854d11ed157e47088fb0a9b01740f98c7c870f151c1db83868a8f151c49c8149118d151e0a5814f11750ede78d8f2707c632121c3c1f110d6235c4ae81931da6085464242ab842a31a207ec2ab078a23744b480fd12ed0aae470898112da03f602e83a901f909ae45188ab078a229a10fc0d10d4212dc0d8c3d707f9034634e86a10cb6013c00b800d03e20c3c185830506220bac1c88397009601e403f84b7072a160c068866d0362087c1fa83a7076e13b427f81690b2209ac1558991112623a40a78529032605d40ff8735122e1d5c4f380eb01aa232c1b181d28557003403f807907220e5c19e8387055622044418567092612742a386cf086a1f2441d45478c0e182430791910496287a24ec04f013209240de88710156219a1c3c04f07220e5c4bc896d0ace124c1c386cf10761f2421a8099049206f447d80ab11550e1e1c883970c0e1824307919104962cd2155c1e5009607c41758391072e053c294819302ea1cdc39c81d90556159c2b588db12de22940ff9287121e043c4f342ab8de21fb4367860723220aac4b4849712e10aae249849d12f909ae43c8933128224e449a81e50ace124c378833d0a521e740ec86cf0c0e1824307919104962cba10fc04f001a01fc03c84b70bde0e520d8c04f001a01fc03c84b7072a0bac468892d036217bc1fa41b18de221dc0f289190b06012c00b81f1076e0fac276891f0ace05a4492814f0a5205d439c81930fda07fc249849d120a248431c892883273b9c77985111dd503463508311001a0c3c03c804b0d3a173c00b85c706160c141758391072e0e2c340813f0362151c08789e70326034410f41ad83e2399a068c0990cb6005c0068013033e1594068824b0da20c94135833b035a207c3a7887902c645fc169426b90ee1ecc48d421f8cb6087c48c890511a207fc04d421f801a01e402581f1043e234c43688cf112e07942978361017e05dc46687370e7a0ce41358771070e0aac5eb82c717c5087e0f8821f10f2219c43981ff017e21c40f98e4a843f07c40f2852f02ee1cdc39e8771043e0ce42a6855f03fe39941518e4a843f07c415681f30a9a09b410f855f91de02fc44f454d91d602fc44d421f83fe0d846fa41938132005c006813f00f2012c0f889371246237c443896b1222079413681ff06c2064c45480bf11f207cc19c8bff043d064e19d8569035a2f5c8a681928a8f0c44006830f00fe01e425b86a10b8e) (ReplayFast.packedGroup 6 0xc2c4688055001a0c141888079055b21b400b81690af231f464182a519150546187831110da079418588d1060a234c175839107160ce40a88685055a12dc25a884911ca09f437a857906462354149835b06620b3a156c86d055a234c00685c707a6235c02c884909660ef422e82930afd05460a880550d45112e16383619e1a14447884339861e054402782cb872a1634471415180960c3c188886d002e00342e383050a7a14e40b4857911ae0f542d2815107ba0f7c79042ad895a12a4424829180b2235a137c355109e24c449e82790a6617dc65381f311de0b2c04c8248843f0b241628cba835b07c40d68c88843707c407e86d3035b31f410b8c7e81fb07c406380c31d9a034610e8eec818708540d6405580aa034434e86a1061e0c2c182831105d6030c13784ad095212ac10d80fd06aa2474494821f123109be027818c81fb015425483d501f9087e2fb86d281fb03441758311060a0c2c18786a10d3a015406184ad0952086c1aa85810b8e003425383bd043e0a8c07e421f83e232a464c861d058e24c210dc055094e12b424883110522220207ec69d00aa18f42e384a9001a129c1de84ab095a034432d830505d603f402a84a9095a14cc2df40fd86aa05dc39b873b0ee218cc15680fd126227ec49e40fd86aa07c4369868b042e214c4858ba306c2136a061c04f001a171c469886d11a207940c6863d095a12a423c84ab094e233c42488d711ca0ef41b0826f0a66016430e86f50da61c4c151867480ab0c3c02a80c311ba161447040c380aa0c2c06189210b0a2492061c38b05d60c44182830b061e196c34e80d100aa030c350804f0b060e541c8844b01fa160449a82930646251a07ec0d1060a0c3c34e80550d42013c2c1839507160bac188830b0cb6030c22585810b36166400985cb07220e5c07e84b7095e086c20e8279059605dc04c873b04921c3c08580d508d6036c4f3821f194503f602a8585060a0c3c34e86a1009e160c1ca838b05d60c44185865b01a2030c2258017001a03f449c8339027e13fc2a640fd81a20c14187869d00aa1a840278583072a0e2c17583110616196c061844b097203f419c8931127a17dc63b40fd8d42013c02a8583072a12cc25c83d307160bac188830506160c3c32d869d01a2030c2cd8017001a171c2e58391072e04fc3368629049603f44ae444b83e2017402b80c7043612dc193895f052615744a1421b909e217c149855d10a106b610c82c71f99031e9748215043a3fc2061c59f0b3a165c2c18017001a07c4009887910ee21b444686ef0aba1ae4355816311260a4c1ad83310b021b2c974883f0436297202ac0d10d3a1a8400b800d061e0c2c182831107220e5c061805510f221b4421888309320a4444081ad10e2092c12480c708a2112c09c83ff067210d602d887e835b0c4402a80c31106210c24c829111020c3c436830b10ee0c1443c80d10d3a1a842e785c703e207cc0d6868122ee0f4c43f805b0b5616d20d6c30f06220154436830b10ee030c441884309320a44440830510f2034434e86a1002e0034336813f035a0ce636c8580835b07cc02d887f095e06b2169ce4b04323962148c31110860c3c436830b10ee0c1443c80d10cb6005c006801305d60e441cb838b08460b4c336813f093a0a4443880cd03e6342a148c017001a07c4009824b0522181c368888f064a058c149835b066216044db821d25d10b4e421827903ce0bac1c8839711261bc419e856705a621c412582490c0e0264367883b107e1c3c52e810906c203544f3887285a7108c00685c70026172c11a81f3014e183c06686311a75015606180d10d3a1a8432d81f1061e0c2c182831107220e5c169849311a6234446e8849093219bc12488cd06721d3c46d80a700aa19b447484350c1e35246b582c71b2501560278017001a04fc46f81bd0a5e158444b8baf00a919be187849311ba030c424849905a60344350866f0e9e236a337c099061e212418588d1060a234c0f280d10d42196c006801305d60e441cb838b0846033412584350cda1b4414888df064a2394297856111aa1bd413e8750886b181c21185c70b9618a421a88e8892719bc16980c301a21a8432d800d0b8e004c2e5830b060a0bac1c883970716015c427884d10b21d2c04c874f10ae0334249824b0c0e1d4c33688650c5210d619e8567096a1b3c1ff883b074e1f2421a4753909a07942e785c70d02216c36882910a5e1584192886110a21bd413d875186b62d423a7c4af03611d2e42681f10492212c0f992e905260c8c428466f85a6030c06886a1002e00342e380130b960c2c1888391072e19bc09f84ff0cda0ffc25784b50c52092c0668baa8cdf034434e830f060a19bc46986d918e119be3378c77042e31aa36cc6d90cdf07c463642d38186034434e800d0b8e0c3c18283d305a6169427f874f1262235c1aa866f0da61d2c10b8c9c8e9f1d3c02e805910911d3e1e9866f0e9633642f08cd48e971cfc36c88d3042e31da39fc5e5194119be1e981f11976178465842d387a6030c068869d03e20c3c18282d30b7e19bc469884900b21b4c38986d918d91c4e66983db19a91b661638c7a8da707c443d468b842e32bc1ed8cb08cdf07c41aa861d18ee18e610b8c6c8c3b32848ff8c9e8b7f0344187830b060a24c446b891d06aa276c4a182930b03)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e948cd83d507b20fa41eb8593181e0e54070871b00ce0874600406780d2000403340e180be304c3c18297053a2f6401a84fb027d01865ec8bf100be304c0f381e1006a05e40b0806103e230045d0822d116a212423683d680c32e9402f8c13073e006c041816d01c22ecc0308bc301e20f5a030c01f03ca079c0f080370d421be4230871707a60f6403040e18106078c0f381e1012203820b0c179174a017c609803517e20e7c0f181e703c2058461482230036020c28b80e1978600dc0cc87410e4a2b14070451783c607844868c1d03321d143e08ace844707840f88855045a22d202fcbd90e9e2e9401182d503ca079c02f809b0fa6305c1d083d507ae0f64230822300d21c6439387bf0a2e2f0c97f8c1d149e2fc228bc1e703c200dc35080e11766020c28b4223974a02861118c0080bf1dbc3a78ba505aa45045f28753186230040f280230076079c10a805f0e2e1d84574823513ea0a7437c80830f4a1d4426883a70bc630dc1ea864f07b2481c21180a1176600c490080cd0a9e3d223a9c74f174a136460087518076008c0f281e7042a017c38b87a507660f641ee89a881df12b4077474f800a45045f287d717b1088e10e8c28832f17e429882f7032e088a3a5c5db19b11cee01480231935102e3e1913708151cde2ee8cc8819f033c1ab8630882f0e8c20b47218cb20e948a847138bbe31da377ce9d004631d236cd07f0bb641ca369c5e120d11b3e2dc8ad68d5f0b24357427f84fe092c8ea82488d4b163c8e346a1810a00dc081910d0df11a7e0df816c8d3b133c33ac4cb07ae4b342c5856d24fe0e52337c667042a05c230fc53f0a7616e42d983bf08ad16fe2c584a7072916d629c868e8b57181450345a387120e4c133459f8bba3d4227bc6510d4213dc7a0431d873e006c2e3927f0b4903be077831c8b3b0bfc17183890569166e02a82d70d1d0ffe1ea87e102ce05f41ff4599a46249a216cd26f05b20dd40b245978ece27d22c4c07f00f212dc1fa4581a37204fa2bfc393072e0ad22bcc3dd042a1e2a2aec2df02d2179c347454d87c608743c545339f6e0a9486941a18b86068491e413ba39a04ea1bdc5c306f6133a295c3d709bb4b340c644db86f24b3a0e8c80306be161c0a587350eae07420dbc495036d12d604881dc893b0fac1e943b7876e087c718449986ee1bba21ac4e70869124e31492c70c59116e10b9114886b131c26485c3221506ae2408b4309ce13840d54385a50a28540da4383a39e0e0c1c2805082ef072c406873d02e605dc02c886a879f0d0c2d1435d83c615ac8ec86a886ab14ac1d489fe85ef0bdc34c4327890e116a192c3251536158455043258aca15a45c0431183c2126406c858910e90c3e0b092ce860b150418886a4836f16140db41b5894a06d217acf91209e08f46a842cb85ea05da156c14b02e90aae25182f523ed09be26e86ca83ff474c2ea87750736268a061c023004e313202ac0c30b22030c027830f060a0c440ff887902a20c9c02a41518a7a12a41ca405586160c140ff8919062221e4061815100aa013c00b800d061e0bac1c8839700fe1edc3908395092212b4255826e83ff030c0a88055009e0c3c185830506220b2c1ca8491095a12a425582cf06720aac426892903fe17dc48e41ff84f207c465b832503fe2412155c581002e07c415682c505550ce61aa843510850b2e0a88017001a07c4187830b060a0c4434f853d0e4205a403f821b0362031c10fc2c9169d06c60f8821f0b01030e0a8804f002e07c41828311027a030c16583390b0206c41ca869f043e0aae0b481ac8363030c0a883390b020b2c09e805503e20c2c18283110b5a0aac0d881ad07a60b14156935719610ce609e8055009e0034187831106710b2e061813d00aa013c00681f1061e0c2c182831112320b2c19c82ac85970c4409e8055009e003418782cb067301fc29e83cf0dd60e52165c3050616246406180550bbe1cba08dc11b22d23232139c27b04e623fa155c01702d1046e0f8821f059a3362061c13d02a2013c188804b01860e5408d82ab1086016c0d8887e855704f402780c3072a046c025815103620d52061c04b02a201542e78017001a171c187830b060a0c4434f853d0a721c841eb81690b4a132c061805d0555030e0f880c710f2221c0618666854f0cc419e895482370e5c09e804b02360a9c0a881f1061e0c1418883910716031c165833900ba0c9c149861e8673005c006801307220e2c1ae8878854f012c09e8151009e0c2c188839710ee0a9c02e884d123a046c29e8395059714f46dd83fc827b05441858311059604f443b82a700ba213425b891c85970c44185830f059e0b2c43b83051232054400b8169124a053c0d6432593ce035490742cf801a01e425b807e827b04f425b8311060a0c3c0a882cf0b72015400b800d03e2004c1c8838b0d46031c3718293064a214402b8162827b0c44182830f02a20b3c2dc805503e20e441c586a3018e0a4c19c805d027a250a19cc017001a004c09e81628647220c02e8956859f21e41938057096e213a165c1f100aa0ab40a8872f042e326a156ccad19720a9464c415180aa0b2c351815106160c3c4688055001a0c14188853d00fe0ab2165c69f061e013c0068311059e0c8c03f84b705950c8e0a8830b061e234402a830506220ab2167c30f02a2) (ReplayFast.packedGroup 6 0x7c4144829d057a222402a898f0516252c2e785c71272151c149898b0d722644176c67b24c90af602a898f0516252c2e785c703e20c0c18489390d1e2494149898b0d72264433d865f1e2e0a3e7fa82cd21510a2e35f898a85131b8c17342859f2214447ca42459ca60a94753421f83e23c341668fec839b196c33686730262264449288ab05da0cf40e687948373023481541b188be442209bc137056d0666162809a82ef48243cd41758c1a183c4cd4147850a396a09ec1f111ca258447f8473125104662b38569116503164a681911191014637a86f31331003e32886d10332174c33c830b001e0d34028828b0dd20e3a040c68b0c39014636885fd0ba618a41228199001e0d3432886790616181c32d86ab0dc61a9c89783cd0b7216b42908147027a087c0bb8447018a1e6408c805113da0bc2028c799041e020402881b103ca01740ba8289057a06e42c28495051e0be44eb41b9953e06e45c242f983ca16141478aaf1692159406d8382857b2a9c5c581b98f7206e4354428993aa2a8c5c48b871706128c37882bc82eb017417c85f70c8e339464b8cd719be2034093873d02e906c610780810362128c14489df14c2298c52f8a530dea0af62c2835c8513128c0f3828914d6299c1aa8a588513016c25185f70c8e33ac40687930bc20f92028c79900a206c45248a511496293452381e7073104661448119071e02541bc80fe80a347d40284177833219442e986d10cf20c2c007834d043e16e42d9817708ae0db42db405183ca1e641e7805106f2499c17182bc80a301445ba89cf16e62dbc5bc8b3f15c21bd42b5831080a3159402889d316f62dfc5b88b4515ce1bc4188c36502960c42028c6f500a227244e689bb092e0d9406f89d103ca16140a5887480a309ec17c80571596129402843cf936a2a5c5478a9315322a441ccc4a506ab161427d42f187320d544e08b1b16262c5c587856b05e10d56206835509461bc41e7835d107618cc0e58b270b0a2c72206c9c513861d4c4e3439994f629e44d98a7d14fe2a0c2c2849503ce0a3a1aacb2316522c84595856505e3161440d41b19356267c4d389a50ea626ba09ec5d30da219442fe8629027a1b0420681778332003c1a686510ba61b4433c830b0566221423b413d8ca2174c368867903320c2c37186a70a420f3489785fd0c520914007834d0c0e0db41cc85b7071e0a245328081048607c409e82e31e8a121c8ae817706720d540d8854710f105de469884911ca21b4178817686ab0ce40d642d386aa188c16944fb8a460a3a262c1bf0a8e055443c428f8de2158c14742458332003c1a686510ba61b4433c830b0bfa0e8c1cf83a508ee131414582450c521adc2d985b908ad1316185836d071d11de2fe86c10b1a15542d986b6851f1e740ec86c6828f0ddc262400f8dce003c1d283a3028e0a3c2b78554851f17f42e986d10c56194433c828f03310a1e28a82cd127109be6db8dd51b5e049c6eb421f845e0aca007c26f028e17f42e986d10c5612c4328867903320c2c23b856f0b1a0e542a0853d0d36090c00785d10c6a1ba432585a503e20f5c171822b071e3d1403f82b109f6238449c895d050e087c10d44fb89f6144c28a8ea889f712f427d44778bfa174c368862b051f0c2c147426f8bfa174c368862b0ca219e40cc830b04de0a3e961836d068a11da137c5d30ca217f42e8804f03e209bc3288243099617f42e9800f028e1b4431584b1084619e40cc830b053a16341ca85410a7a1a6c147807f0b4a0f547a286e90c960e3c15886ef0af2384428c8ce71f9243d42a690ba8af33b5c7758f251e3e15e464347538b0a1254378835c84df051c2fe85d30da218ac258865104de14843738395009e1742137c5fd0ba61b44328865b0d5617444c0899111f60d042b1826e8ea310dc66f8217195d1d3e152823d224a00945154741887e17544d1853707811cc62ea843f23a61fac39847338d1a4972398c83523e612a402644f3861213ca393c5b107811c96048810f0bd911660f883a10256006a09ec6510b8e003402785a508b2115c36885b90cf204f4353471b8a160f0225bc179096d1c661d2865723d51a8600882008c73008458343b58e3a1e8c05983b5033e4af2311c215043a39ba27dce3909f6390a297ce410a5e38f22a7c21d046d14be26c8e3682d707740b54517828a076a27dc5111c790b2e16581b90cc512de004807a88ef192c1c7447383e611b2147c28f045511b621b861d07c60f747dc42cb8a5e0b2a21bcc9f1f5e08647c3435598ee18e46354351893615841aa42bd8c46100a14bc351057a419a129ce931d32136474642238bbe43820f7c4370729078e66183a71936026c0f88cc9045a0fe410b83db11ad066632885d3186505860208c5e8267002c16f868f02d204cc919415988e62d0a07ac1ef012a16c423b91d281df333c2ed8cc881c7109c8f7840881c311fc28583d4814312a425b80f880d3177c66440678b4a170c442406183c607840cc4005800a205a02fc5c700a6006a002c05f182607940f0800517ca0f541f583e918522e9401c80610e321c6c393873302b20aec3988be5174a00e40f281e703c20f5c105820d08c2094c07780e3178603d45ca89a0800b001408f8bd880c307940f383d90142019a002c05f182607940f3806102d2059c61482bb000a)) (q (ReplayFast.packedGroup 6 0x173c00b85c70cf60bfc18484028333005c0b4819911ce234c4368687029e0d1a0ccc1f1032603440cc81a9127e0a3c49e410d8b9612b408680eb0c7d044e2e385cb0c5a266c43289750226240a07ec07501fa499a089c0a70c1a0bd46c985111b1504360f885cb095a046c31f410586b6043207ec5b90d4e07340f8807506f20b8c966849101aa11f4089822b071e0cbc10f863701d603f449c898f11c2263442e82f3020a17d414781e7056903f602881f104ce03f449f899910c645640da42b5a2960e1416180c6850f1c3c3e78633021211bc21681ca836b0a1c04d81e704f60bbc10b82191f5206d416092e4850f07c414340fd89220ad407e8935059a25f215ac2fb03e2213c43086870bea09ec624901f0e9a429207ec49101fa12bc15a893112c20b36343828e856b09e41e281de851f07c414740fd83e2004c2e5841d01fa24cc15a897081fb079c2c285270b5e124402786ab059a1ae42aa84bd05da1a1c49e80fd12810bb629392f10a3a159c3ec899b10321a5a166c1f11276264c15ac687051f17d4143d01f1f9a08541c2426789221aac46988e711ba239442485270d0e16140f38267095e236c07e88e90d72238a133c8d703660f1486d421f88fa004c2e580fb097218fa089c47d0026044a0e6c5af00ea0de428b411384be044c07d41a9858a3ea410b90a4833305141438519051e3edc868821711a506463ca856b035103f62b386f50c124764366407580ea1b8c2744075802e07c434293490d0a01d496680fd0b9e005c0f882e7039a12f488484cb0d7e066410d851904ce0ad410f8f6f117624bc0c8889e856b0b2445d892f113e06447af426782624b7c1c891ac83331a1434481f105ce004c45d892f033224d431e84ad120e213c07b80d71b61066645d835f03e2099c6d880df0331099e45d85870026035405081d312621d6429283c50fce146a0e6c68503e201d496682b501f9066606c8907109e0ddc08dc28304cd01d607e85cf002e07c40cc816d00ea046c1ea81cd0a82140c34781930bc60ab215ec5cf002e140c0f882b58bc6064a156c5cf0a821a3c0f880170a060f54231819383260ab4806851320310ab628a851920090a3e16382cd06c1046e03a804f0a7e046a109c1f10326112c1a341cd809e046a0d6c65d040d046e373839480eb03f40cc821b002e05b402785cf001a171c0f8807500aa046c37283950d3616d429e84cb0b4a16040a1852f045a034446f411b80aa086c00b816d0b9e00342e381f1232a173435383d50a72064c2d28143045a034408d88d708ba320a0a1c00d03e236fa08dc1f1045a0344469886d11ae046c163838707ba3c8a03ac0fd0332086c00b816d0b9e07c434781ad00ea08b446988b511ce21b4293868705e63bcc0a1873502e5050e2c387d90bca147a03ac5cf03321a3c07e821b002e05b40f880751de6176c77640758b9e066434780fd0436005c0b6831b009606b40cc80fd0436005c0b6821305120a2c1b082c7117621e449f88d30b0e14a417e82ad00ea050c0e6428b809e0fbc2954289802e44241fb845e842706640d6821301fa086c00b816d001a07c41ea807f00f60a34115830705123c342888f112212117c2728e348513004c16388bb10f224fc4988919054a20442f9893d0c6e18d448380ff126a037c33b42138096173c34780fd0436005c0b685c703e23b747688ed9058e22ec43c893f11a6161c29482fd055a1a4c39a8edb0eae0734146807504560f541838afb0cf63b5c35c9108839b22ec0f88013109e4a0448383770c7a0a0407c8266835b173c0cc868f01fa086c00b816d001a083c068807f035a3b3c107800d002e05b410d80d100fe012c2e7868f042e084c79b8f13058e22ec43c893f0a520ab439e88230d32196c1528919056e0a241f783f7039a3c9a144c0d1041e013c2e7800d0a5616247939173039b144479741ad802e06640b680fd009e07c40d6852b072a064c2c69108835b07c41f783f7032503460f881ad01a2073210dc4c50a8e21a20ccc01703e2066418181670511034610a80d0839b07c40d68ecd04323b620ccc373009e173c00b800d0b8e07c417082e302ce1b94346839502fa14fc281853b02fe027c2d282570cfe04bc47388d111be235c3db81710cc208dc1f18ea0825f07c416940fd802e03f40b681f106e6059c18186e305c503f6371828b03e21aac173893901fa263c4c586b9025e066404d82c71e0d0666355828b01fa263c4c586b9025e07c478c85e31dc504be4a58991066e07c41738939118e173c2e3814911120c142a085a10cb606640e689810d02158c09786cb115620f40c88728833307c41738199127103f607e828b04360a3c35c898a851f1a440f882e71272252c2e785c713220ad4492867b0526197c14742b59322231c0f882e71272052444486911296173c2e384f3056a260433c88ab0cba06445408f7084371a4407e828b1296231c4c586b904360af415a857311550af64c886910b9e171c1768924843707c417389391296231c1498925056a22ac0c8821a856b173c2e3834f05661eac15a421b9d860b1c76540fd918e0a2c4a5835f0b9e00341cb839100aa263c15e888905e2249417f83071272151c34788e1020a03f419a8333115623ec12480bf00f2086a082c26d04f6244c31b898c81fb1bcc07e810485e3) (ReplayFast.packedGroup 6 0xbac06688ed12562274468892d124624a419f85f5035903361c8804f0dc20e5c125800d03e2051c90d82d300f203b493340ab8722013c3708593072a1484006801702720e5c125807f0c9a033407e80ab06721eda07ec0ed2331033602a82eb11ce234444b88e90366486c2a940a580a2013c03a80570b260e5409b82ff02520e441cb824b00aa0e2c2e7800d0b8e004c33f853703ba01fc076864d019204640528d59189e0ce407e88da80af003400b813705fe04e40948391072e092c02a82eb0716014403a804f0b9e171c00985cb07ae05d432d867b0cfe16541ca81dd0b6214dc03f864d027a1ae4210863f08aa03ac0668109029e015c4b9826712d905d603a8391026e0bfc09483970496014402786e124ce19340ba41ad8aca06b20ccc05505d622a44c489870ad6197c1034175801a005c09c81f10b9618fc07580790156051c169921a8157004c00680c911da22744688929125a2134051860b015504de03a8595071601d400b84028253005c1808169014d04660278326814f136c03a40a5814e029447a4113822626642fb8964822717d42fc896080a31b8c028410d8bea4852085c55f11e504260f8822d0b8e172c31680a51ab20b4c07ec8e50c1a2332052c0a7014a2262053c0a7014603f2053c847014e2292083ccb70bca338207ec0a510ad02ae0f88d491a76085462b40a58ee602ac425407183e20a34038822880b7173c2cd405791c2233446e810711ad014603a8379002604340cc8075021603f402a8051133204dc1c8839700ae240412582490c0e02640e3405781fa01540288999026e01d41bc810d00ae25cc09484af250a259408489fb0365015e053860d038d014609b81e701fa0154028807506f204341c883970b7212440278017001a004c0ba880d0c661cb402d84230396035423e84bb039a015c293910907921ae412580cd037604640ef405781fa04dc0ba880d0e5a016c0e580d5039a01d410f847d084618cc02a805106f2043402b8391072e4b342dc8491001a004c05281130132033450982350369044e21181e7009e171c2e5849304921b84089856703bf1fbc2c288f712fa029c50941cd87220e5c4c68a130132029c12488fa814b013c29385350a5a263444489811426141404c80a5014e04c412488988397499c03a417b802e00340bd816905fe04fa02dc175026e03f403a8379021a0e441cb812900b623d44b8824b0492181c04c81c702170354933405b901a1cb440287cd0922172c25384af0c7e279c06a805b021206a44704109801a07c40e6405b87220e5c13c81090216026402d824911e504a640381d9101a1cb409b807506f2043402b80fd0722124402781f10b961aac13a8129094e12bc31f89e701aa042408580990146012c11681bb112e016c45141a991ba06dc46b4129846a013c00685c70026172c4b880cd0c5a1b844ba860b0d522294094896e82eb04dc03a8379021a015c07e8391072e013c0d4898d250a072c2f9860712ba092c37084af11f605d44b641a9826e01d41bc85af021a015c07e8391072e16e40d481df0426092c12486070b7a072c4b8421391fe23d494284af0be623ca0efc3910922013c13a81df250a072c91a85f30c0e1b844ba84af12cd077e248800d03e2172c4b884a7095e18fc4be896113ce0f1406a81df11ca0736186807b045906a609b80fd00ea0de40868057072206a42118391072e013c0da81cb0c12181c12586e1120506d61c883970b8e172c47f8993075e092a0d4c423009e00342e380130b9608d405380cd0c5a1b840ba8d58826f03f403a83790b5e043402b8391072e16e42e385cb0d56217409b884b049609242de86290d72217a09bc05510c621841c88491009e171c2e5823504ee04dc43286e10c0e18b432184a7095e201431f885910a61f344f380d5036d04de3058341246a201c0ec86c90d52197c32e8847109a04dc42d410d8972043202bc0750026015c0ccc4ab0c6e03ec933414f90ba212c42c8853020f0f1417a40578cb603f402a82eb07220e5c96684910b9e005c0d486b90da2133c125805710ba2184431884b0a4e09dc08285f510920c04186884f02d2210c0a78212820b484c34c405783521b4435c807505ba196c07e8391072e092c00b85cf099e015403a8379259a1aac0da805705fe0c241838169059e186406a819880af1aac1c88397049606d40f3805500a20bac966807500ae0ad4293828f020a24f44a888ff12521a1c198835b04ea041a082c1b505d6015415a852700a2124413e82c30d0e1a5441088250c6619140e585f3039a23b4082891a839b09f40f381cd11e20cc41ad8a5c839b073430682cd928a12bc4a142c38b5e005c469830d08050ad6028893f1332254c48081cd12550a3e133893d12a223fc49482930d0e07cc7d4405787220e5c125830106060b3c14788e511fe24a444781f300ae326a147c30107220e5c125805505d6238c133892b120207cc14742678a4e17d41338698851f0c0418182cf00aa238c0f8828f1122015c39f8c98851f149c2fa82f704cf484494241b583ce01540288491131e26344a588fb04fa0ccc0da8925039a24e4180830311c20b3c44485f503e6015c65341cd866609f40f3835b052620a43c88320836b01544c782eb05fe0c1c49c88e106b617d48a541a981fa01542d7807506f2))) (q (q (ReplayFast.packedGroup 6 0x409a0f0c5db2115077e03e8e7a83b701f481f41d58bbe40fa0e6c5450729072e1528196838f01441d081bd8ca229920dac67b0d0214e48e841b387ae1f840bc8593013906b61b891da83530b7c0b6419984822d0a0cbc21d004207e20c8ce55001d060601b925682f7008c445417587d20c720b9c08f081505c601885f082930d0c0c84061811e01820a3c3a3202904f608f87f480bf171402f41378242127a094c371061d030e01480c28237006441c411980520eca089c03325d5043e2b785be820b048c30b4005800a308a07ec39f143903b6106837522f9035e008826501fd03262ee832c818f08cc1168301041903062c587a880eb01d466440bf847a37b2053c1e103ca21a2052c00d00f6095a04fc3010455020600b8165117224644918877029214ba03ac1130365016e45e885101ae242202bc1f1023501460278017001a07c403a805100ae02041ca811900b6150429e8539013e0f541b882e30d36029202dc051009e02041ca805700ea1b8c060805b013e05f426d409f80ea005c087405b80ea015c37180c100a2013c0408395002e027c02d9231014d027e03a80570dc60304028804f01020e542e780170b8e027c36a82b3025219fa04fc5cf002e171c33c867b0a760acc1c4840280b701d402b86e301820464028804f01020e5402d80fd09b5016e08c808100ea013c2e785cb00b6027c3609267090e155204fc05b056e01d402b86e3018201440278081072a005c00685c70026172c1b58f7d069236640ee840302fe121c07682570192187c09786350c62041202dc07500b60adc1ea807500ae1b8c0608051009e02041ca800d0b8e04dc2a185a5013e05fc12b80c7025e02fc46988d50526234209bc051009e02041ca8075002e04a629d810e823301440278081072a015c03a85cf002e140c37180c1021f05a426d4109848a424c5118fa0820f0de42a0868d080502962c08143056e08b4083805d83e208b415b800d0b8e16943db80bf048a02944ad805d11bd02960f881710cde08dc1ef88d6813f01440278081072a14ec2a0809f00ae01d406081090b8e173c33f80a482130af4156410591a2486c0a340fd87ae173c00b800d0b8e05a491885410a7605fc0be85a504ae027c33f812f11c2234446b88dd11be0f141228252818307c472440818b2a01d202dc36b0695015e02b838b00a201d40278595072a06040ed405780aa0e5c1c5805100ea013c00b800d00ae16541ca840305fe0c04060805b00fe150c04085a7009a047406380cd86722124148886c8103015403a838b002e1654201830100b6003403f83d500ae0bfc0608051009e0e5404084e5018e02fc09788d111ae09141ef8237048d01760f8805d08da153c43b40c78f6e24ac46881051239020602a8051009e01d41c88595072a016c2a1838b002e100c180800d00ae0bfc06081db028a077406a85210a0e04e45d580cd0aaa020408440bf83e2117406388d681030bac1cb8081017e21b447088d702e6016439a88490f9a03f40d440bf801a01fc1ea81f1067202fc4af805d08da07cc4384081801a01fc1ea872f11c607c4040895e82130154006807f125621dc468891d00ba04162fc8cc8819b005c03a838b0722165420182ff001a015402b80c100a2013c1ca805b0a86141c5d58b9103b9016e027839100ea0e2c00b859508060bfc0068051072a14dc09f83690512015402b80c1060214840ee82eb072e296c02d86b90652033429b800d0b8e0f043138104819b0fe40258079021e092422b8325052e248c44388a906761f1c385405b80ea0e2c1c891bf0b2a077452d8057002e100c1808055009e0bfc0068051072a14dc09f8369051203040ed805b0c0e173c2e586ab0d8215543a083f90096026c08c81090199046643688d111be0b2c47441098212085c0b882851301033600680170a6e04fc290805502320a9c0668198823324ac43b892d12460aa444e41099d76085c72f4105801a005c29b813f00aa0e441cb85c703e20f041f9887d08a2047490f8105020f0b4c468410583e20b4c47388df1092225c33080a31a3503360f8866702e2085c11b40cb852e237c4c389850bea08dc7cb40c18b9e171c368867a8157177c6a540a5931e24e44c089250cc222ba02bc39700a2193402b8391072e092c02a838b00a201d402785cf002e172c05586e10b2a46fc1b481bb03ba136c1ca84030d82139404c805b02f6148493f853709ea13f417f855514de0304052884910da233446888d704ea0aaa055c38b00ea005c05583010b2a100a055c0570722013c05582af06d102ae02a865b00ae0e441cb824b0b9e00342e3867b0cfe02ac1eb80cd00fe041c089827300aa0bac0658109020a1a644c6896112fa223c410805d092a1a0c0ea41098a4e14c44ae40cb87ae263c4b28891019601746704105820a255c49088f7064607cc0cb410585d6125c082410780aa0bac43688dd119a239c47281b3092e09dc29a8104819b014429b83f509fe0d5a055c5c70b9e015433f805707220e5c125805100ea013c0068593072a16c429084f724fe14dc0de807f01fa026409e80a510da233446888d7109209dc15540a5801a01fc0f88339020e07c4110868b0421015e02b813705fe04a402880750d56029431a804f0b260e54055853707221b84290800d002e04e41cb824b00aa) (ReplayFast.packedGroup 6 0xbce2f1909e839b152c0e642f1888610e41ca42ed9c96009468642dd8bb640fa169c5db21710b3e2f18d9685970b2c012801f193d0b2e69b802118a50ad60148023194907ce0f990868507085421b428198fe32d40938c908483177c66f420d8bbe42e2032c03700c902fe67c80bf1b8503d604a843f0e821dd41e08a6d01ea14120ebc5b90b5e09020e7c281220d05ae5788537072902ae05582b481d303a40e785d31ada05ac6ab81cf03ae03a42ea8d61041a174c02985c30bbe34fc2ae8a5b1a4233ec01f91a9005204643d68707139602346b2420d80a6170c26884d90996359a0ebcd570bb63572055c5db0155073e0748d6a82d7355c2ee80e91ac503ce0bc8baa81d303a407980291a6903ce6ac85d51a9d03a60748d591aae175407985df1a8103ce0748d591aae175407985dd1ae103ce69a80e905060a946ac85d516ce296c67e80f30baa056c4e58d7281e703a46ac8d570baa174c02985c3007e348c2ae85db1af103a66ac85d31ab634d46ab85c500a60a9489380f3041e087410b816b164a1e143be8b6b09a213640e782cb1afe345c62a8209161a020c074870302f2349401f8a5b1a05073e6a182b31a8905ae6ab8d3501e6085c10782a50b860aec105816b16d6134426c8d0d110a35120b5d1271aae34d40798217041e0aec1058d430b861df40b582c91a960acc6a291e1102a28e20b5d1271ab2355c69a80f3042e083c10585db0ba6352c68e816b1a8503ce07984d103ad03ce1658d591aae34d489380f307b2073c0ebcd591aae34d489380f3054a07e43b287f926a1073e26c83d51afd03ce15281f90ece073c90281d709a20b2c2e982a51c2607e416787670576170c0298d7f1a2e176c6c6855d1a4a03cc62a8ab914b6272c9818d8481e7083410580530b8e2e3c01689f70b02020c03b870307a600fc0798d02859f014c2e184cb26150b2e02982c38b86132a15ec38b03b90a0e9878d910baa35da074c00900fe01e4074828314690ad66a385e31b1d0ace029837a855f014455e42ad8052468a155c02b082d0aa64078768854f00a4148c6fd0f7e446a147c34506cd0a262e986810c62134451942858fa20822139c4ef09e21762127c05300160044220913f022609cc20d8a0f24fe0f9c241847f049e0e52139c0530aa210541eb407d8bbe3b32029c05300fa3702029c05300fa3e32029c07d00a63e4452d827284f33f3c2ed8fd484e709cc090807d1c9909ce03e82731e7e07046e14273828a07944e5807d04e609d63718ec884e7071415c8ad924063cfa0aec231268901f603e815d23f5099e242839480fb01f40ae8f5a849742842ed90a680fb092c0ae807d1bc2099c65f83eb1569099e0ae824b1bc24bfc815867d004200e4752424b8496057403e867d007e2cf41ea8ad507d6008465f424b82ba4cc2114c021004a3142103c3e907a90796896859307ad077e186926a82bb05740ef807d0bae3da20efc15d00fa175c029905103be01f452d81fd03ca047c0ae85d7040e2cf41ea8f051bde4d0c1f580211999081e0ae807d0bae3d620aec05302ba4134125822902ba077c52d820720e22d746ef8784849705740ef81fd25e60792114c15d03be07f450881e4844300dc123415d844205740ef807d1396296c1038ab304960f543b383eb0396176c667422182ba077c52d8207042505760ef81fd03ca047c03e85d500a6057482782210396330c1328bbb156e1c941078a291aa108863b287831ef62c920b5c5ef1b92296c2f386ed02d5077e0ef85df0451077e2878f4d03ca047c77089cb0442077c59287851fba092e04787d483bf0b241148221054a272c0ef8fdd011e2cf40cb878719761b8c892831f197908de22783ba84533f8411092f50a121e1c7b2933720b22cf499a4221844201f42eb906e844301f42eb80530bbe0794805811f1eaa3bc41109011167a0f541f58cb9004200e456a422180fa175c2ef80531396402a103c9cb00fa175437182071eda3d9c6dc8f610d8a02343ea882f0d59081e37189cb00fa175415281fd03ca047c10382211dfa41840e09313063e455c362905a84430a9403e8b3d07aa1e1c5cd83eb224a00842d442079bce37cc59e831f24390576090811f00fa175c02982071ebe412c77d90511bca05745ae9125267a414a0aec03f0382014c03e85d720a21dfc3c08a711056057482986e320aa1b14356420780fa175491c41e5840e0792109d2b51ec9081e0298e7d00fa175c3bc92e71d06199403e8a5b1b3e0234741855b1c66065c1748c6e83cb014c73483d700fa39bc2eb8e7300a639a44e58e6b091a367404681e518da081c0e541e580a639a40efc2e900f9076e2eb8fe480fb01f409081de80fb076c0f281df00fa177c11480531ff2272c7fd8221046e084c08f8ee51e9e00fc0e086af2002092c15087491679092e18f86e320050886114807d044108a60f28267045209cc13a8481046e084c125808d00fa40f401f8f5d03821abc8228279228a2b7485f4279863e1b8c823415d8a2a0b240ae42778bb63c8a13ac46104e70f5c1144267845201f477c882704a7176c822424b80fa40ea124c08b048f001c381875f16c509062de862e846f01f40298a5b207108a603e8053207108862ef8ffc842701f46f14197832e2ae43b34211832e081e31c876683e7177c7f541e580fa)) (q (ReplayFast.packedGroup 6 0x1944a580af128a01744a185870936001402882b9001a004c00b81630a5201d41c6809b1df636c47628ef917d2012404583ab0e061bf43c2866b2252066c2b492f080cb014403d807e80b701ec00b8005013a014415c805b00fe017600b800d002601bc0b1405b83e201d402b8005002e027403d804f00b202fc1ca806500ba08c40ae85cb002601442ab841f0572037c484808108820dfc02d8db081030034009801702c61a142e785c703e202044a986350dda2544170827105fe0c0405188d5128603441a683fb129219fc29740a3894217cc90a4081802e003402a85390d3625242c0852e80bb013c2e78017001a171c2da868f00aa054434d85a50286160415b805d0101019602780510aae005c002809d00ea0ae40f882e700ca151c10d888880f7272c02c4075800a078a02cc0570c7a0162037c94b029602ba032c0df1299016602c80570696001402785cf002e06340f186cf24fe133403280df0211019602b834b002e013c02c818d0d9e49fc04d8635002600340ba85cf002e133400281e300ae1644933838d00a20ae4027800d0b8e07c41ea80a502a20a2c11880c7062a0e4417582ff027e19fc1b480cb15a221dc48d892503a222e202cc057000a0e3402885af095a12a493381e300ca1ccc02c80a501350166006807b00a20ae400b801301be32040b1894300b22142032c00500ae12b400684a900f612ac12b80cd00e90016002805700ca11d40278267013614fc1ea85e51ebd019602b805100ca01bc03fc433067901be244847901b5019602880570b9e005c3958108800b0e340b7805708c2014415c804f013601fc00280d90696028c4a6831f187e41846f9906b1576010408580db0b06164c06288c9115a070403780df124e0a9474581310fc2260c2d482150042489403287c506a21012085c0510572253400685c70952129c4af83bd12de0d641d583a924a1036e0278395091e14fc1ea40d980fe026c1c6805700a2013c00685c70026172c05f80d9083e108c06d831f1be641ac045810b072a14ec29f83d50b4a0cf41ac8aab02f6037c0bf85a88217121402b40db80ae01fc05f81ef01b3162c06c40bf80a2013c00985cb0b5e155c962407f80ae014402785cf002e140c03f83950c2a11d42ac40a3871a014415c811680ff173c00b924e80af015c03f80a300a202fc0e2897a817f173c00b87f080af015c02883d7067a028c1c680bf1b7211a47b040bf80a20c7c83084691be501fe051805700fe05bc1c68051009e02fc06d9203063e026c8308df3157611a499d83d315da0f641ca919b07da0d6405485a90052019206dc0bf0146015c0288db91ec211a41eb833c817f013c02880a30ab225ea051c5cb0026108403f80a30b1a0362051c5cb0026107402b8051009e07c421d84b1096610e4257824d112a0f4c19e815f0b4606ec0a7826b0146042a02bc07f00a20ae400985cb128e04d420e842100ae242406d80d9087610e405f835481b704d400985cb0b1a108206cc051009e173c00b85570a060e5205fc23507ae004c2e5841d087612cc21c84af029e036c05f40578b96004c09a8421083a014415c894700fe07c42d1827f11e2005c00980510572003435280af009e173c2c683770aae015c28188510b760bc406c80be826b0144027813503df0144558407f80fe078e00b926702cd05760f8815c81bf0e340288ec5063e3c2203fc07f00a2013c06f81358b1a156206fc61500fe499c02881c50572037c4a6410980a20ae40e2894c81bf01440e2838d01be0c7c7848df30382232206fc09b00a207141c681f11d8a36e4162897b119224ec06f8231026902962a382c5043628f203fc0510026172c03f8421009e1d8a03fc5cb0026108420e80510572013c00681f10a9601fc1ca81ef073a12cc1e9807b014a03340f183590506235203fc4e50b9e005c03f84e3099501fe1fb83d300a2172c00984210a960d24084833d0b720e3400681f1056e4d5c149835704620dcc170830100fe466406687b686af113449a410987ee0f4c02882b91286251c1ab8109078a252a1abc38d00a20ae400b81f109c648ec17383b7125d0d5612688f0869b004c2e584a902d50d2e028804f0b161562084c2b700a20ae419e810912350d262e780170a060d1e04e8166864307c419043439df639146d84341831e06241819142867f17fc4f743358c06106423a826685870c7c14c41ab806a13bc09082c3078104760d5811c864f138495143258c06107420f8475039908fe0288720835713841f4832715ca0ee208ec11d02b20cd40e6847f064904762e085c9035644aa033c03509de019a05ec33b09de04842b7858b047d01ae14684b3017a01ac08e433da0524cec7af433b89de0484264433989da194c2634337805e4aba19ac159039a1062199c24f0066105a198c4ef005e0fac1988b4b064e0eec1df85c3244d08de01984e7046d0cc61f392c1094e2d0a196d17502810ca61f88394864f002c02985a483df10f40f74325886a0e52191c44907e200bc51743218ca6299218ed23d09a22a9218dc7c50f5a101c1e383b086231f1488d430f8042188216ec2dd20890c2e01f803918bd0bf617e8d0e8613177c7d742838ea210dc141821d1ffd0c1e2ef8da8860b430c2ef900285fb009400f8c6a85f7177c70142f9847a355217bc5e31c45) (q (ReplayFast.packedGroup 6 0x3abc51482171d59084e10981e304f61c1c3e2827d1afe2aa4864427d84f61bfc38387c5226a09f46be931d257e360c6c08283801e09fe268925084fb09ec38387c51552412213dc08f01164d3a138c5e5209509b626c91e6822700cc1cd811284d713441964269805248fa0f1c5e503c5099e888829d0769097e2ef8d0482ff05fc1a342578bc644020b0c03b02c108c6043808b19f108ae3a1819a844b0a9409842218062042a10fc10d20a1086e54381fa842701046f240f5812a1cc407a4203805e07fa0f8c5e321b907be2ef90ac83cf00a40128d4e83c7177c4e5904c83a30f6403841b1824606c20b3c0891a5504f6017801a80f7077c119404d9ec23cfc09e807b1d8a059c10385ef14b6466c1ca8abb1b7200fc6ec801d004a00846958e471926113c0268abe837718ec05f41af8caa45ca09ed3470426209c0b3413b82f206ea009c5d7006a08bc27f811f01fa01d41e084af07fa16cc0be813d027606bc00941cf8a2206920ddc4d10b0106de32c808080f701ec7ae41858742036203dd2db00f505d6213831a80f73d7c7b0807b268e084c0dd8f3e80f74d1c0ba8213036e3cfc25e81c500f60ae47b7833d129e04bc06d8f76829702440a5407b80f606120dec7c5155106de79f8213268e3d840db8f5f037700a44138ec514b62aec6dc803f2346109c7b341b7a68e05d479f8f5f184206120d9c0371e7106ae229852a83270a940108220831b109c971418b884e4c7a0c2cf5b1b0e3da20bacf631eba084c96d81751ebe04a47b3417582ea014c084417580aa3d7a0b3d2db1ebd058e1528e7116cd057e3b38785052a27d20aec2a5059202345824155806e25620a8c2c9007e2c120a7c3a50641052e018801a828f0e7c0a1c5d701cd04d632b9242826300ec4b14117823e03f204eca5b022e4b342f7817d013a0ffa097c2a509b244ea094c0e500a904661598108822f296c0d9926881ef00c407b4005800a0d0a08ac0051c9d043e0028332821b00142d5410b800a105a07ec00501f904260028718820f001453240ff800a11c207cc005028d03de0028e4481e300144fb40eb800a3eca073c0051411037e002909681b7001457940d9800a47aa068c0052565033600287e2819700148f640c7800a281a062c00514ed006e002801a817f00142e840bd884e0ab205ac029222a080c58240af856608fa053c2a5222902960d5839f017a0f5a051c005073e17548f540a1800a2dda04fc00515bd01c600287d700e227da04dc4270175020637d81230ce901fe00281bc80f700142e9864f074247aa03cc4d900520a9490b859680eb00142eb802f073e05e43f1811f09fe0f0450b813f069e004a038c4b716760a3404f4067800a195c1d28123247a06844f885d10b1a1af48e5405d963e0e0200bc02f00ba0cec03387e10b8629b42c7801680df001401687e102f21f8c3eb837100f2167417180e702720e5c05a92a680cb0f7408c405d8246490a02dc3390f96081c08783d680b3194c09186751409015e0108215058a384a02ac6570d3901461eb81b301e21f82027c39509ba2bda024c0050555005e1f98328802715f405c81ba801b04541128078800b00142ef809a800b00141c680511eca0c7c8394005800a014415c804f0b9e005c009804900b21bac376800d043e0e5402a89510c6a03fc083818a80ab014415c8005001a172c32080570c7d00361c6805105720164497800504be012437686eb0b9e062c02a838f065e017431b89510dea003402d80eb10a2079c3da88d505de1bdc160809a80bb014415c8005001a03ac428804f00921bac2e780590dda062c00b8107072a016c31e89471296161431b8951092e03543e78287036e0b32006c051057218f44a3894b0b0a012437585cf00b21bb40c5892f000a03540278017001a004c057836302aa074c3ad87cf036e250c29e80a10729016602882b900ba01644a9405d8d1a012202cc05900a20ae402e863d0c6a2424138895080bb01243768059000a014415c81f10026017426d82e101fe0c0431b88d504f6254202ec0510572251c02486eb1296149c02c8685000a035402780170026051416b80651286017402d8167014214fc1ca405d84d207c4484826d0456235202dc00500a20ae431b80eb12a209f4428405980921a1402882b9002e0034009868d1296254c02d812909b6058c16b80590c7a18dc4a38951092e48542fa81cf11a9016626d81450a4e01243758685000a035402882b9009e087c1ca805d128e01944a183f700b101962c283c5036e1fa428f405d800a014415c805680b7014415c80490d1a254c4a58527000a1bb4375804f002e004c02d818502ce017410f80f7072a01c40bf817d025e235202ec0490d0a001402882b9002618f431b894701f22544038849711aa1a5c2fa921280b7005c00980510572003405780490d1a254c4a58685000a035417583030602058c02e88d500b60d94484863d0c6e251c4a884970219016e2c381d30eb21ce440140598aae2532024c0510c360e3402882b9009e173c00b81f100b212641bb85ad0b1a14ac4a5804906fa133c4978193058e13a202cc0510572004c00280ff00af121c1a5894c8093005c0f88b1905cd001602c8057090a0164002805700a20ae42e78017001a171c009809d014e01ec02d84bd0c2a132c060834d077a) (ReplayFast.packedGroup 6 0x3d62ea80f480a3047c0284167811e059a12fc43f067d0036015800c8187030c1654257804e0ed20aec15d1fc2016c20082e9009a023c8178deb1f2e41bc0c98cc8831b00fc123415d82ba0f5c02c84611fc241cc81f906f205e3e5c20082a5009a0c7c52787c302bd05761d28fe102ba0c846f5903f04be0634836415d880212f4159815d00aa04246f5825700990576817815d04bf37ac01f8f0082bb37ac7cb8f0120e20574837425784be039412b8f0284bf0f2c1ac92b084af4d0c9588c350a9109060de90268477176c78c422380a61ef2022c5e50bbe011452d904c8437023c02642179aae034466441c78bbe071a028c05101e107c60148e9a83c702240de41d1a306134426c800e832b024400d4087810e354a0a4c4d1001d04f6152821a826300ec6ec4115847a10c4133404583c6011402640eb855e414a059c03b18c902c62f29048801f4144007904e8157001c38e8707100210b411e8613222202cc152814880d30e7c09e4045808a01a42f280b10156008401485df1c1a03ac70140b18156008401480450fca02c42ef80c7a1a242e41748ce48163177c01080290002014c00c80b103821abc1578ceb21820ba486d40b180a6006415780b08157078c02280ab018e122c029800b05aa177c7068e0300e200ec075c2e918cd031e0f180450156014c00c87e5018e177c2f180ea818f177c02082d502b61e1402980190c020abc05881950a12430406391008163178c79640ab8bca02c40148021015502c68658a8900a60064020808b0e061e141578f43023e1ef40f8406980a608fa022c0450dc62b22022c06903a2011405891790052008412040b183a202c4034c1150116085c0e880450cb20e940348601017e04c415285df17ea181c13984ca822b179402283a519ea0acc08a4217851607440229007011601a410a85df00821c0c3b38659074a180405f81f9054a4bec148932283a3179402281d10bc600542ef823a83a3011432c85e30bca3a240e88e7c842739ec1748e7c802b005407841f19dfa142482e41ed866234420f5c4ef2339005632c837b002907561c9857f175507464f88df903da132a0e3c5e31e6d03ae15790f4808b179402240e98bbe335a022c0450042143407482e900d103a601481d48163008438940ab81563e141748a448157078c07440458bca445c0228a8a813f0a741354045808a143404580410e0e1f140f191d701560e9c0588a4f08c211942358a850856127405485df222a1bfc3a28061205e30b40d282a5013d02c6045804120da085c88a80a1063102ae0f191d70116010438387c521ae4afc0ea409fa4a2148c4ff4071a4a213441e0842315090116020804503c601c40198451145a1344928809f01160104381878503e202aa038c1e3008a01c40f180b10116010400387a30bbe42c40e391df21c501c60208f8501d600cc228807081d73e1404580410dfe44d492884d1001e436498e90388163022c0f740aba056417c560905c80e309fc5164063a22628a2022c06300e2078c055804504be078c13d8287201208f421690850f761c743af80b103ee0404107880b2419011613d8e0919fe383c216823d03a20c3c022908518c636cc3dd802f0e3a1d7c0588a291b4604041078b088157018c0f1827b15de010438187670156074486b40ab844628a410b905880c701c403180ab013e0bda055c06300e2078c13d80ab013e078c13d81c700821c0c3b382f305d2178c87a90f90396339a055c041211e02ac2999115042e4342055c00f09fe3a8a031c07100c607f404f80aa80c701c4031809f1591018e03885d503c609ec02087230f0a03ac04f82130506018c92884d1169604b456082a5222a04c410b8cea825b177c12b40638082001c09685d524a213445a585df0082335c74a8215020600d40f580628427027c0f88212813f195404f42138e461e1402091711eae2b04152845b21c907c62fe80c681d709ec02087230f0a17541cf80eb050607c41098ac1054a445410b823b8dc6436a109c39f21220abc11d41f1855e07c2075c7230f0a17f407590cf211a2b0489490cd062606420f7c0411bb107462168a8480e301c417d807103c609ec02081ef1bb203a62ef90b080e3084c0f1827b04fa074414680711a0636148998d8a80e3078c13d81fd01d234046838427257e038c3e28a8507b22bd401d8cf300e2312a074c3a100821bfc38391350f8a2d9498e92bf01d236443288601017d0a366aa81e3051a09ec14a82ab24a200ec1498c4a8557134426c800f1a110a5630380e9074201040e386ff226a4c7415782ce851b09ec6c28d010082001c3d191df038e36220e8c27d04260a2c14681d084cf099c00341d18852078c13d8a85008200ec02281fd0bbe389c6338db503a2038a146c42903c60a3415582ad00760a52156c27b23450aae0f1827b0852382a14acc650527025c078428da4c20e8414685df00fe38a2146c04115090a2e0f191d684fb084c13e80411b4e01040f1827b19e20104145842924c236b492484d1001e36ac8d480e2851701046d2428783c6379a13ec27d1aaa09f414381e304f606f2143c1e31d5509f60f1827b0e0e1f1437f9135042609f498e92bf037a346c0e38d1884fb09ec68a86ff226a1c0c3b3828b050e09f2145c4c109b23ac2143cb5b001d06f638381bc84fb))))) (q (q (q (ReplayFast.packedGroup 6 0x482c84e4163811e000c70a81b7030a00a402282a5031e058c80c418f8bb605447104185a1e643e20b1c1631c4502d605e8003030a2cf43c380b503c2063c0f881ec816b02d47d841f196ba41120f6ce051682431a05ec08f0742194408382dd017a2ccc59e83d507b2046401480e326863c5205ec08f017a049c1ea83d903da176c76e80e31e7507b676c80e31e6502f60478003017a06de79785db1e6102f600181b70bb643dc7e480bd1c4506de0018e2121e23f1c05ec03f0179061616990ba825b13641528b108253023c096411d807616a2084c0891a7903960448d4e81b3272c81d40d3804e016a067c12101f902be01386ba8007296c00140ada0fa2c947cf408183da3c62037caa90f821f143a287832549016e2149119155101660428d2a80ab077c8af401581163d82001c9cb002a000c02a80ad1c39015602c8015802a016c02a8003015a417a02ac01500aa016e08e83d507ae11fc2854055802a0154091804d015e016c001806f20c1015600a804d00aa0804040806f8d560ae434280032056416482e8efd063e1a4c0e0820703ca1a8c56d4055800602bc83040158006272c00a908300de015484d406f93960e8432b81290566036484c405593963cf200ac0031396005402a806f1c3901564e580030cae0154159818501a501be4e580598006385a00ac9cb0006005402c8ed50006272c09180e480b300544e58003009a022c08481b7063e033c0f8812300b20154037901321d6010451f406f8246015411d9011224a1e1431c8cb300de39aa11dc041233e44a20f8cee900821c0c3c291251e5627a471d40cf9396013400a808b1396000c77e83d700b2033c82e8193198a1f8473f41b7802a000c4e58efd036e4182084c9cb000600a401081f11e3a014466e40158006272c00a8f9281cb01548b2401593960134001801501ca20dc014903a81cb01144e580030bbe439a00ac00313960134045803f002a0c7c072812103e21c0c3c2829b05761fec73540e59396013400a800304a5005604589cb0006005413b8053024208fc11d90b721de039408490e884a7015418f808b007e09e4381825323c909e64e58029216a176c85842778006005402a8253007e022c381878513962c94159869d047e194c876425393960b2482f4015939600a401081f1216e005466e423b807e1c0c3c29197063e3ad2109c08b1bcd034e70080e51c31007e686801f18d9000e05780ad0005013e13480d28007013c00183c30476094c109806f82460e8403742538006013c1e183d7019e1f84109c21300523932088c401012d01be3f087d713d20444037423b80061004040804f046f1cec114ccc100423e3a001c22905d2000c53a8003009e00a470385db1c0508a6001804f04a608a4200823b046d094e62d80211b3508ee195927d067508de39d8dc700423182114c22900420094625422998ba007c67b41ed8bb63c4a0f0c2771e41071e2f19102814b40942ed90208007013c00180a51dba176c76c40a5804202941748c8d0042176c64440a580523be2001c04f014a000c08c84010042071c11b8cd90bb6335a0e3c02503da08a2001c1e104f2013c7ce8003038d078602780a5004200940f0823b046e094c677423787d6081c1e9823709b9094e2ed8cec84770ba462c41e1809e100402681c1063e2b1438041c788020b2402681bb838204b618f90be814b013c052812d031f422c2ed9086825b00a408ccfa90bb63e9a052c04f014a046416490448233000c200804d06b2070485f40b58bb63eba052c04f0052000c2008f9d059201340e09203217d02062f780a4802b08fc0298014809f02d4040804f13d20c1a05ac08100b627a4329804f0742041c2ef808d00823a7c1488eb6810302d408c8080816b02d48d9804e816b013c0fe8401031e17bc0528acd1bee04b4152808d0082178c2ef80b52181063e0278ac9038e02348e485e30bbe3f341529100810306ec027818f0cae0204760418f809e07f456681bb009e10040e383d507ae17bc1ec846103c2029609182e9040e0d1c0528341057a063a0f0c5e30bbe43fc8608427050506ee0dd80ad8cae0e8405641bb809e07f40dd8acd09d639c42ef87851f9a142488041bb8bc6013a0aec089011a33e2082c38f04ba0a12067c59304c60772027c0af0742013c32b80ad87ae0acc0dd4073949e0c7c3e0882d0d65013e0278a8d1bd6013e13e80cf009e057401b80ad00e61d2c17481e080e71d2c92c83d708c20f541ec80810b92041409182830bb6108c21484271ade429c131848903ba16dc1a387e100e502b601f823a809f033c027815d006e176c66782e92089013e0678037007e09f40ae804f00b248ba027c08d0bb63c1c1ea83d707b2118414184230852109c12980810b920f5c0828ccf1aba49646fc82630912013c2db81dd0c62450c2b885770159094e2ed8dcb1fa2310488240cf819e46ec0ae40cf850e09f40ae815b019e016c129428b8bb641da143c27d02ba0a1c04682910bb6053c83b4287a376056c067c5db20f618447ce407380e6033a141d24d076109f6057827c84ff176c03f902284fb09f413f80550242367213fc27d011a12f402a83d708c2448401f870484fb3f9c2ed815c826b048409a427b804e4c020bfc5ad02fd09ce16f87d684cf0c3436e4181804e06020f3c1e725f1) (ReplayFast.packedGroup 6 0x289c76741dd9f463f147e181c98a221c320e3c5e121f506a62f081a8836f00f40238c8e80d701ac92941ab8bba42f20d4c5dd1e6d0256742823d1a1d01ae04a848704ca01ac53740fb808e144c334406b81f601ac1044039807201c20cac0511f7d063e01d807082d30e94091818e80f70b7c95c81c300f605a2099cf8f05aa3e52061c31f054101b616f92b900da04ca00ec01d032a030a0c7c095003506160d189f10d4a06a2036c06d02d104ce32b8133247905fe15d869e82ef194c8b9416d89fe21ba07ac00b002203d40ff40d3887e1f2a05cc32706490296019810a80ab100410d8054813b4b9c0508e8a80ab027452d80a5004202d4200802b040e015405c81b31bb200e46d840b98ab60b7c0b440a594b602d4200804d167a1d24413802b18be320415086e30b51015602a81df05be2d5c95c409d8802086c05c80a500420144001816d025602746ec803714b6367204ec0211bb200e401b83d507b2034c04e826f01ee34720b6c0b91cce02e405280211bb200e4772811f013902e6200821b080200ac05a8171014a00846ec8039006e296c6d840a58802086c200802b016a029405c8c6d14b605b40b8c55b07aa0b7c2cc416d98b600fc63440b9880200ac00180b9195e04ac04e828081730144200804d005602d441380b9024e320205cc40100563302052c401014a1c1c05c40b5816a296c57e416580e201320b1c08d032504b61ec8a548233356c6f7842901df00a404691b481bb410c03f9040816b02d405ec08d006e00846ec40b9967a013205ac401005603ba052c40100561cec6604081806e056a03bc19320cd01460018f9500061004015804d00a210047ef8cc7008a08540e2906b05720c7c1168b0a80a3000c7ca8401009a000c02880771a5a000c200802b198e008404780d50326419c52b8243028a07b48354051800610040158cc700a20134047906500ee014c696800320c6087431c87671d0228a48cd8d5500fb17bc0b84077800610040158cc700a201340478d2d004203540c9863920ce1d9c3c28e810bae2d8401a80fd09fe0a7404b83c101720502028c40103fa00ac0288003056a01347ef8cc700ee35546968429011e46d203bc0031f2a0264696808f00060e8431c80370326489441786fd20ce30d4335906500fe41ac18f86b10fee066a039d1a901a500ae02682e900e600ac815407380e600ac8eb4073805601cc7ee903b024e3bf44138e1e80e700ac001905680570ba40154061804e496a015ca5b0055016e0018ffd00060832028c003207900ae039802b00a2016c0db808f074200a403087b107aa2cf41ec870701c601dc0208a6880ef3fd406d8ff280c300a4599808f03de386a02dc0031fde000c2f44051805601cc047805100b6209c0308dc51da200fc0c78dd880c3209c04783a100521ec41ea8dd907b2038c0308dfd01b637ea030c3a1007e04b202dc0730056014404783d5167a0f641f781191666038c014934304961ec402d85fb02fe174c040925904c6041436d80bd1ade176c6b44051800640b2015c0730056023c001812b00ee02d4093806100a20c7c1ea8b3d07b21d243c3819d053606fc15d816d00fa000c095808f0e9206740df82bb02da049c1d08029025e038c38382051dde036c7784051824e029476f80511cc102960938029011e2cf438380a50082177c71640a59dea014473b4061805601cc03b80b5014a058c5668029063e049c001812b011e0f0c1ea8b3d07b21d243c392d700c2067406e829a814b00ac03b81c7014902d605a80031f2902d6047802903c20c7c1eb83d508c20f643d38a4f00b61f043a28783105a066c89287f70d6101de0158073016a05dc001812b011e3e7c18f83d5167a1d243c3819d053606fc15d820b00ee05940c24177824e07f404780291b0e05dc34288271e120c7c1ea8b3d07b21d243c380e300b6066c0ce82c305360a8c14f83630fee0b448a3878f09ae4caa0bbc029024e000c095808f07861b6418f83d5167a37641ec87490f0e01840ce829b037e0aec105807701ba05946d840dd857606fc014808f039203745618b9305061a2426b84d3084a05b45f58176817b16dc0d58630816b000c05e8dcd1c4a00a418f81dd104e02d20eec003243102f600181c5017a3f2c18f81f1104e07940ee8ed683e3000c70a40bd817a209c01481e103db0c7c00180b483c3000c8354073805607840f9830507ae118403941e180560b746f18827167a3be43a48359054107760e082b915b106de2178fa680fb01f476c4185824e3b3a096cf1501b63c5a015c6e3005502d66f492b11dfd00ae05a802b025a058e6fb8f34825b098c37381dd0fc23932015c0bd05ba023c1d0804500560f541ec80e302c604b470d41638ca2041c13f901a825b3f9c7f0812d1fc900ae05e82dd0052023c1ea83d901c6058c0158b6d02ff428c2ed90a8805702f405a82dd011e0f541ec80e30056058e30083a10cb6194408380bf05162fd2015d25904c604143008d8724b20b540bf8003074241d4015802900060a5c9739320801b0b64006838e8057033404b802b0dae05e42c0922d0a0215b42ba834525121b0205ec00320d2000c93840b5817a02d40b18185167a2ccc08c8029268602020c7c0291f1906160938ecf008a3c1426c8d87054a3bb45888ef282c702d405e800302c6)) (q (ReplayFast.packedGroup 6 0x46604c905d0232333209ac129184204d40b880b5198a379c09bd32920b504d677e8db11902062c7814129a0ba3c140b880b4822b01a4080c9cb005501a601290391bca02140348cc3006e1be438b8181209901a6023904b207201a41d18f5f024e3bec080905102f200b46f28085004a026492c82d900fe413c17a8431020a0e4c15892a70272083c0cf9319145104060bc802d004a026432d82a501f70754953820f1c260aec3eb4069805a37940428025209210a40348efb007e012c0e84069a09210a40168025013205e41319259020a0e4c953820f04da4144158813f09a24922031c0370e2a0602023c04700061dac8244047808e018c00190530006464a031c02500c6000c03490391bca10a4001831d037a034601f8efa80d3026420083a5006a025c95740478006011c0c28efb035e01a2056c193198501a60318003074a40e46f28029007e001c38182910ebe1e1482781a7171a3252023c659008e490c031865900060e9411f90391aa2379477d803104c604dc00d81b10b5e12d46e88069209e325432485b70326075c66186d7020901a6131802900060a9c18880371736330c14e8179245a0412023c1eb008d018e001808d011e36f2023c23f1576000c82990391bca00a40a8803f054a0a4464a401d807a011c090801d1cf1011e00e803d074a011c6a6814b1cf1011e01e80cf0252007477b804700d640ac034802501120904035902b0112009455b820f0cae028c031903080d33e3400ec0cf0dc60072025c0250229007601e801d024201ac0268e8b01f639fa00ec0ad24aa0aec035803d019e04a492083a5003a034402581e702a64c52025c04b24aa0aec035803d02520e94034804d01060c7c14d85dd0f0a3c0410b80251bfd007605680cf020204d400e803d074a052c460401d807a04a4035925505760e9400e8153a61a011c0268167063e468209ac06b262904060679241156e083c035803d0252195c06280a3026a0bf471980471cfe343c04487030ece28a474240ad807a0e9408080d1156e083c92a82bb00d6033c094924120c23c246af8047004a022438187670f0a28a405680db20f1040601e80cf248204a40db806b074a41840a9810102963a2a0a9c1351d1504a6036816900cd0406080904703c6357a080c029004a35ea07dd25505760402067c03d0006469c8d24091a086033c743406b812201aa01eca5b007903560fe8054818f008463a403d807a035400c805301f6031c84782af03e5031e07d80d500a6006401e9255156e088c15782bb041e04a47db853321aa384c01480210bb6031a094c0d501f6014c01e8019055e1b4a07dc0d500a6006401e82af01f62c5400c8053055e491a07dc0d500a600f400c82af0446495415d80fb1f2241448298b250f0a377c74840fb80a600f400c82af0446495415d89f90bc2309c83d88090dbd035606a803d20961b8c36940d581aa00f481486e3248d0356035803d01aa04a492a8ab70576083c07d8f9120a20a947098029004a07c481c40fb8dc603ea094c0d500d600f402691a51f224b4477d8129024e40e2094d2550576031405082f51aa228ec82840fb8ca206442e986d1051e06d206ac03d0dc6469a01ec0fb205a00f407d80d5009a495415d906b20ae040618f829b02521e140df87c3062e035a07dca5b01aa00f416a80fb207200f416a9027208e013423385131ef61c3207dc0d5007a495415d80fb209240a482a8f5f011e4cec094829b037e1e1406b87c313f903ee08080d5203a00f402692550576014c00580fb0e1a0c7c288851305361e143e19137098213441e08423210a3bf4968905e81f7495415d8265007a00448308153023e3c24289929701f644c40128021037e16a4420889482a73a3c84a403980a6002c010803882033e4406a925505763e7c0268f8d03c20b6c38640d5807a02461329255090e47f42ca81ac810f40b40289056807b00f4035804d24aa0aec835902d063e3afc14d403d94b601ac0e2803d03de495415c82bb010e0cf44a7814b209240a46a8829b141a2aa2043c03d01aa00a4035804d156e083c92a82bb057209940e281ef02a605cc13092d1010e02440a587250bda253c080831f197e34e44f083dd14a9021e01480870e123bdc18f829b0f0a07b477e4173805205cc2f081ed0f0a4c1481a4173a056072482f4153807a0354035804d212a4b448308153024e3c220a9c029252e3bda06acf9100d6495415d804d1f3e078402681dd01aa05cc3c240d5a60a3e3201eca5b007a07bc102806b038a03540fe82b9041a099492a8ab7009a0aec107808702a640a48158d4d004a4a5c77b81a3248d054e18f829b0e1a42fc59c87850efa161c1b282590e8e44dc3af877b033613043ae87110aca148c0e984df0a26054c0fa8b011aa1021e0478086807b07bc102806b041a411c82a8f6d20c240dc6af808f004a4a5c784925525a20aec83f8511034a130c898803d0fb616a43c380750159083615c81c501220314018801b06b2253a102ca5b0ce209849689333009a07847c841dd83ba3ed20ffc5e1208906560ca8fa483e7178484f41df805a077c9458227166e0fec29b858883df296c0f78e7c83e303146a841ef9d0201ac8d3804d24aa4b4415d8e330a263a2c3868e7883db023c3e191370e064cb452741e19f3e3e3492a92d10576) (q (ReplayFast.packedGroup 6 0x37c83d4013808e324c0308cc707864bb40098c8080c3010c12482a51999011e649804301160f443c28061014216a414c8047039e31d2030c78d048d011e3c68c7b0c0607a201fcf0f1d6100ce2348a4e802b0f445b34009874a027a000c0091f2200040048f8c800300246e180091396013400082b9002a0c7c00181c50066209c7644033809a079456c81c11d9d005600480011f3d002600a8009205100363a2878300a9002600a8de500660e940238001002a00240568e7d013e0cf40268097001a00a4030803f010249d2006c12125623bec0bc800d245a0a745cd88310d65020682690390bb6028c32b905280c341440bb9038808f000400a80090066415473e9049067a0134040804702ee0182040ccc3010220bc3594033802a00240008033015a412473e904d038a0cf402682b9015602340a281bb03820aec0768ad881573bec139933e8067005482580ad002a002482480330042330a019ccc3011a00dc38387db09821f142048561034a148c890846b08ca0204417881718361e740ec87dd0d5a158404087850ece02340c98b6106a2137c07186628013002401980151cfa048411040338156002400a8033207239f482582d5044100ce01984410bae0f0427f8e7c8173022c37e866b04d626fa055c0151ebe000400a800920aa024c1d1933b011602ac05c80610092027c091824505861e1481c802901a21c0a05cc093088202e403040ab802a000400480ab017a012481c82d5209502f6000801526760182055d33b00c2018e024860301dd01860458cc302aa414201fd2792249004607780a4801300546a8806120964134056800100c6330c05e9039015600240088f5f067a0ae473e81df007e0a94828814f1442413c17a824d082610c4598403f9cfa3544042802505860aa40af877d05ea1c0c0a7803f20a23bec09d8b6a817b00546a88025000200bc05586a1067a41443a7813d209e08d421f83230e82097c51681cd0aee0cd2055c3a3013e39f2031cd51010a413403180ab0422413c15280d320a102b600a800120a9027e0908b0c80c300540008061013e3544042903905aa02b40048f5f067a049c0978e7d1df641440bc81df04c60414158813f027213440cf822b098102b616a83a3161a39f204fccc300c73544826805d2071018600a80611986354404286390ece413405581cb209e414473e843f02d90186000801520aa12f41d1802f0c06354401280630406175407a843f145a3d7c19e84d1262627ac8a38efb1cfa0a74361806101e5018e6a88025209e3d7c19e93130e9e3bec82880751cf90176042802500c5005600a8de1002a272c0158cbf017a40aa00ac015139603546f34055863e037414d401593960054001800101d600a409580ad006e015406a8e7f20b20f8c10e80051aa600c422c804d01060c7c37f821100ba1d1404f4005806e001202ac1fd00aa4182056c02b015903ae06a903a81bb05fc0ce407d823e0882002c085000901a66af82211d1500564e5802b03fa015405680691aa6005403e4069810a064c0348e7e816f022c026407da336064c82e8e7f0bae01f2055c021010a08f44224061817e18c494480b680bb00dc02e400582062952000c001205200046f089cb2056040465f8f8d009a008423d4001800a00047c880030266000c029801905d201840ca8dc3193600dc79f8dc103821abc1578f9c800300140558de500a6006406e80011cfa3a447af81210382412c35780ea81bb014c06e823f20950376029801901ba03aa077c053002247e42208113083d03767af8f811d2102ae0058011000611640558de301ba00ac81d82290366330206ec0110006002c22c805301be0b72055c0610c02014c00c91e9016a387a030c05300160044302815907ae11fc1ea816b0e35011e014802119b5001613a8005008e39f406a8e7e808f00144e58e7c8037021498840058036011c0558101000a0184087810d1ab5018606a80a120b9001607e8083000a043c67c8193189d001615280fd010600d40568021032601846f58de7032e02d44138004815b035466240aba09a176c3719052808f006c04c8025008e03f4041810100c203540558de7021a37ba055c9cb00d30094662905d20b200dc081822f043a04b2030c2a501fa020c01a8069032637ac10e8e1305760182034c0d513963312023c01b00d2412410f801b006a37940428025054a063477d8047015901a600d80fd01320442030c20b0386099c1194047854a196c012809902f203ea00dc04700c201a4055810101de00c4085804d0036378c660822908f640ea00dc3a10062006c041810b009a00a46c381270252308406e8171016a33146f392250c722a543b3878509a22d8414e8aad02fa49a206ecdb119023bf406e8f0281df353c67c8c4f1b0e356c6108d5901ba272c6a940dd884e03ba055c08704423552034c04700c240e46f2904b1aa201a46618037006200a40859049011a058c37e87bf1ebe494495f814880d3011c82580691df6049c7af406982f201a4828800d056248b2034d31d054a00a44ee400d82f249640064061808e01a41d0811500c2378c6608085032618e406e8767047a2bac81f40619396009435580871b0e04d4093830b023230840308de71bda02240554061810a018409b8cc480c3009400387a30156018466583e320d9) (ReplayFast.packedGroup 6 0x4aa009c03d0001004612a80011f0500261d286530bae02fa003c0031f2100160918184800300049208033008e000400380110002004c2348005002a0024003804d003623042ee801720e60c7c38081c11e01006e8bc88c0802b000494680050002004c8d385dd0c4a144c74182731e01004e00493150001002600380010012004601483ac801300140318001000e0094893400780022d7c0238007000200440a780090086056c02a40098022001c0a78009000202dc03440118012001c00a80050002004403e928d002611a400d401385aa2b8c5b3829d00861c1c3d685fb078648ac925802d00d2174c3278ddd03be041436d8681051213441a983b3030e04e41ed81791e51004681e804300262b8c3b38785171a39ec94c85e1208a0f0c5b3829d0022174c06d864f003237740ef81050db61a04268925100990046008804c8037010c8904013811a40ea004c005000e0004009814f00360024041806480374b9c5b383d125b5004e0028007000200540098ae30ece1e145c680430e0e1f6c1d185dd20de036c8388f7920c5004e0178074800f011c0008015000e02dc009804300ee416a009c013016e010c38387c501364c52009c0b700f5001e00380050002004c045860300b2012408d8657230d004e00093270002001400a80070026010c57187070ece1e143d6860316c2006c01681210442012c893401ba5ce194c08d8e830092497c68740138026022c7ae40138356010c571876700260afc02440138df229c473d801b041e082412e8012803728a46a74013805a082c95382bb02de05e477c92c91eb9001e0098015000a000400392ab0372010c00d80772131006e38381752055001e8168007010a409c00d8d4c800f4aac16a80492062010c00382d51a9a08f402e8431053a39e401682568027000402f801280fb023498a407b80861774858807788d2448202fc05f251a000203ac08b1ec5017e00080050c06010c00a802f15c61c1c37e87670f0a1c7c5c68b61053a17842ee88c1005a017c16a8af9009213440a0813f033e05e403a81271a5609ec7b340759a3e09ec781405f80be410a017c08b00b23d7400dc2d5009100560238033003600140008015005e02342008043009a4b5c3e2806522f6108c05d4015803600140008015262901a657187670f0a2e34948401580c6005402c806595c601563b38785171a2fea00dc033003600042008f0f0099006e0198005003600040319314807f417c06d905c80370004002803f003601dc57187670f0a2e3402a90df087e05b48334055808601dc38387db15c61e143b3802f0bc201540268b8d0bf60e7c04b92ed019a0cdc73a80cb1e55015621f8b5b1459006e01f8005000200bc02a801b15c61d9c03281f703f6083c152820b04120dbc12e92a7030605e417290670bae03e482b4055807e00141cf800100aa013404b92ed019a3bf202ac05915c61d9c3c28b8d005e180c5dd80550fbe07dc107820b04120974953818302f20b940a38f6880ab4bb402a80750bae03e40d4405595c61e143b38b8d00861bfc3a280691e0a08e402a907c80d32b8c3c28767171a1784371907a807f0014000806900ee2b8c3c28767171a010c3838323005e3a043ed839f0bc201ec026803f01b63aca03dc3c313461d0421f8b5b097d01de041808b04060132034c00100b22b8c3b3878516c202540fb820f04160aec723829b063e0272032c2f920c90166118805880c302146a9405fa07e07a4838405d810a4c1a002c005008f40740004005800a0004010873680672d7c000400580022d7c00080050027013402192d70f8a00cc98a40119e1e42ca002c00525b60002002c0010086022c37f874525ae1eb400883a30e6e004c032817b09a2108c35a80050ca6180c05f85dd234e41cc0d080c31e01001639b804325ae1eb403284d1011605ec21186b507ba0f443c28767171a41f418f829b1d0e0aec10581210442083c0028d5a8027000400983ad002b194c1d185d70c0602fa009c3d10f0a1d9c5c6801307be41ba009c091012641bc6ad821d00090046000801316d2000400880131eba0b5400a8ec50bc201ec7b5401585aa391c11080590e11004e00080110026005481e80471aaa017483140478c06022c02180771d021bfc3a283a30062024c110805f0446295c88780c3038d0056021808b0dfe1d141e887850746005402385ff0ba6443c030807f03fe0b542f0805520fd01861d681270351011e021808b0dfe1d141e8804700c2047c03e80690bc201ec83b93291ab901a62f0807b208901863c2808b1cf63a1416a85e12652015474486e300d1011e0458047075a049c16a817b1e0608842188d1e808f39ec0938e32802b010c04586ff0e8a0f443c280610102181c00a811f00aa01f40c990431ab6178402e8bf5008d0206045801500fa064c82190752652356a00ac08b0326410c0938f048027331c00080111982049c16a8c8100f64bf2008c0010026020400a801109fe175c89f8835084610fc3ef8059148221146994015802a13fc2eb913f106a108c21f85d70bc20e8c30180e720ee4c7c6ae4015802a0a945fd40818002020404f85d70746000430180e7230d027e009808100233da4301819300220162040c0611d02175c02192d70fb60e8c30180e71ef23a22030c08b00864b9c1234047a0fa)))) (q (q (ReplayFast.packedGroup 5 0x540198401009a00e4655407780ee3e2a03ec5db00c701240314077816a01fa031c0451fc101860308015097a004c7ed8045802a12f40198145012201440198061002a0b5403180450bbe430c8568f73063e49ec52d8e0280c7005416a830880c301240644051a05e177c7eb8049802a12f4009401580a21794024801480a338ac00a801d0093000c0908e7c802b004c7ef804900ae1354816801504e101268ee80338126048c024803300c63c2c97b90ab00a20182031c67d002a025a019c0950092024c09180630bca024c09180330092412a031c07d006701dc17483d708c2272c52d80490126048c08f8033018e0134031825b0dfa1efc5278eaa80ef024c02480950f3d012604b8049009f296c0084049812e272c04b8049012a3f74015804f0126047c52d8dd3036631b2027c049009e025c04a8093023e0bb4010824f005631b2024c0971396013c04b802b0092020c0268f8d00ee03a2041c049219501de029800b0042063a024c0950126025c027802b045a047c0918081009a0ae40e2804900ee326c9018f9704322c2a03bc08100a6002c03b80a900e20474585404f812e0b540498083013a0134027808f2075013e08f802b009e0b5404d8fad0262327a04dc11f013502764e58096813700ac13482d51d36376401d8c72810702540414097812e02547f085dd1d21025e2f28e90812b024c091801281271ffc76080131dc1024602b812480ff272c7ee40098ca6175c27683392256002427685d70ca644ac19c856f00fe1aac10080c1000615642c78093016202447ee409380fe13b42eb86532256108c049804d210a055c3e0409382ee39e2048c0d7000101fe03f80a10006007482a407f80fe02840018a43201d01fe00185e500fd00262088008811b15d42bd868081134ce47ee842901120e8432781071f063f84214809923c64b4c0808caa81133f944e58fdd22b63d32043c31f0116094405c406b80d60002042cfdf01070b547ec40818bca011400886ab14b601fe7c8804520a901f680285dd202d01ee1d0814280ef0084637407588624a7a036c0e52075003600686fe80d34cc48144065811210a48de402788520224013912280c701040594061939642ba02fc0030095017610385ef23360e5202bc04b13960954023802b006a177c0248cc90076008402b85d702c9015e817906f00ba089402b8083022e3c0202ed06f054a40ba02cc3d3091a025a02ac15d00c2379a025c5e50a1901262ef89cb20b1011e001808680870224057403d80060662019c003032900be091806c805b04247ee4029811e084a00ec01d0001006e0678000802f100401540158006) (ReplayFast.packedGroup 4 0x3f5c655821d004200dc05381db00e1006e0009324802b000402b82e92649003e0268f531396167a006c04b264900260018012800f000c74080571fbd000600a8000800b34e47ad4003801a000c00d8005003a001c8144005805e0012003c007001a000400180391aa200940079039001241441528043041e3dec709404380a60032007c003001a014401c80491aa241240268053041e003c19e806e801f00940018aa900861eec268875f03f228a4152800e80a72adc00040398006003400083a5007239f2028c06b001b03240064049a61a000c77d400580ce05a400240459aa608f482d400d80be000c7ed400b8016003201ec00b010d00e6005814a8067002c052401f801603da00cc00b01e10056062800b802a12f40228049010a01f40248061008a01dc0248063008a002c7f2806105d201440198019054a007c6558197139600b200fc049008a018412780391fb9006602480451f05002e02480451f06011402484450c9e014c03082e9045a081c03180510066051400c800b00f600f40c4807f00ba0f040418395089e023412691e3005a007c14e88c3222228c407f814d143e17ac50040838bde018202ec06109f2017203fc06100a6002c1eb80e108fe1c9a03dc06100f6012402288d900723f7420783d6807301841748049008a)) (q (ReplayFast.packedGroup 3 0x49c0408001005608dc020808b07c2002c7848d1f006200f2005c00b167a4182004c003000e00347ef80091fba022400b8d3d1956007c0118f4d08f6374a004c9cb0019001e00380011fb1001e000800d01b2000481384010002003402d802b0102411c11b8cc10076001c018801f1eba00f46f14007807610040368dd88003003c00480571fb6001c00083eb0032272c02c400f8786002400740078006004c0078007009d003e02b9324800f000400380571a79001e0008057264a32ac4e5802d000e00dc9a0400780ae272c7ee80251bb10006000800700ae00040078033002a006c00f80111ba600d47ee808f1fc2) (q (ReplayFast.packedGroup 2 0x3312002c03b000a01947c940058132178c1d08215000a003c02a8ab500f20f6401f804500ea416a007c225061e00fc022400b878601a465f80058076009a000c0010012003401582370786002c0348cbf007600146ec400b809a00340048001005608dc0058a5b1bce05840148dd8801700340048047000e) (ReplayFast.packedGroup 1 0x3002600142ef80011d05001673180018006004c00689cb0012001c006802b008e0004005800500e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33246 : (runProg 6 (evenMask 217) (s33246,get4 s33246 0) p33246).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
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
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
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
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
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
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6483 := (m.poolC false [20, 57] [63] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6523 := (m.poolC false [24, 57] [63] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h9 h10 h21 h45 h50 h51 h57 h67 h77 h82 h85 h89 h107 h116 h119 h127
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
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
  have u55 := (R u119 Z2787 119)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have good : Claims4 f s33246 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3817,Z7595,(R u1 Z3 1)⟩,⟨Z944,Z4937,Z944,Z944⟩,⟨Z1871,(R (R (R Z6353 u21 21) u82 82) u85 85),Z1871,Z1871⟩,⟨(R u119 (R u113 Z2718 113) 119),Z7129,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨(R Z192 u67 67),Z4086,(R Z7688 u89 89),(R Z192 u67 67)⟩,⟨(R u96 Z1232 96),(R Z5083 u45 45),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u119 Z2015 119),(R (R Z6767 u21 21) u85 85),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2997,(R (R (R Z7231 u10 10) u21 21) u85 85),Z2997,Z2997⟩⟩,⟨⟨Z353,Z4358,(R Z7840 u116 116),Z353⟩,⟨(R u96 Z1444 96),Z5344,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2183,Z6893,Z2183,Z2183⟩,⟨Z3324,(R (R (R Z7337 u21 21) u85 85) u116 116),Z3324,Z3324⟩⟩,⟨⟨Z601,(R Z4650 u107 107),Z601,Z601⟩,⟨(R u32 Z1636 32),(R Z5797 u45 45),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2399,Z7004,Z2399,Z2399⟩,⟨Z3557,(R Z7487 u77 77),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3862,(R Z7622 u116 116),(R u1 Z38 1)⟩,⟨Z1014,Z4966,Z1014,Z1014⟩,⟨Z1923,(R (R Z6463 u21 21) u85 85),Z1923,Z1923⟩,⟨Z2776,(R Z7152 u116 116),Z2776,Z2776⟩⟩,⟨⟨Z257,Z4146,(R (R Z7718 u89 89) u116 116),Z257⟩,⟨Z1311,(R Z5173 u45 45),Z1311,Z1311⟩,⟨(R u48 Z2047 48),(R Z6797 u82 82),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3094,(R Z7254 u10 10),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z441 65),Z4438,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1488 u21 21),Z5395,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2242,(R Z6921 u89 89),Z2242,Z2242⟩,⟨Z3378,(R Z7356 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z679,Z4734,Z679,Z679⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5977,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2461 48),(R (R Z7042 u10 10) u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3620,(R (R Z7513 u82 82) u89 89),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3881,(R (R Z7647 u21 21) u85 85),(R u1 Z100 1)⟩,⟨(R Z1119 u21 21),Z5002,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1957,(R Z6523 u89 89),Z1957,Z1957⟩,⟨Z2840,(R Z7185 u10 10),Z2840,Z2840⟩⟩,⟨⟨Z288,Z4214,(R Z7757 u116 116),Z288⟩,⟨Z1371,(R Z5203 u45 45),Z1371,Z1371⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u45 45) u57 57),(R (R Z6819 u21 21) u85 85),(R (R (R (R Z2108 u9 9) u33 33) u45 45) u57 57),(R (R (R (R Z2108 u9 9) u33 33) u45 45) u57 57)⟩,⟨Z3156,(R (R Z7293 u77 77) u82 82),Z3156,Z3156⟩⟩,⟨⟨Z510,Z4506,Z510,Z510⟩,⟨(R u32 Z1534 32),(R Z5545 u107 107),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2287 112),Z6961,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3443,(R (R Z7401 u77 77) u82 82),Z3443,Z3443⟩⟩,⟨⟨Z735,Z4789,Z735,Z735⟩,⟨Z1763,Z6118,Z1763,Z1763⟩,⟨(R u113 Z2507 113),(R Z7079 u77 77),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3666,(R (R Z7540 u82 82) u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z163,Z4034,(R (R Z7666 u21 21) u85 85),Z163⟩,⟨Z1191,Z5038,Z1191,Z1191⟩,⟨Z1977,Z6738,Z1977,Z1977⟩,⟨Z2962,(R (R Z7214 u10 10) u82 82),Z2962,Z2962⟩⟩,⟨⟨Z322,(R Z4290 u107 107),(R Z7803 u116 116),Z322⟩,⟨(R Z1407 u89 89),Z5270,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2164,(R Z6850 u116 116),Z2164,Z2164⟩,⟨(R Z3210 u128 128),(R (R Z7320 u21 21) u85 85),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z544,Z4574,Z544,Z544⟩,⟨(R u32 Z1577 32),(R Z5720 u45 45),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2359 48),(R Z6982 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3489,(R (R (R Z7426 u21 21) u77 77) u85 85),Z3489,Z3489⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z4916 u45 45),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1830,(R (R Z6210 u10 10) u116 116),Z1830,Z1830⟩,⟨(R u51 (R u49 Z2589 49) 51),(R (R (R Z7107 u21 21) u85 85) u89 89),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,⟨Z3713,(R (R (R Z7572 u21 21) u85 85) u116 116),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3829,Z7600,(R u65 Z20 65)⟩,⟨(R (R Z985 u67 67) u115 115),Z4941,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R (R (R Z1896 u33 33) u45 45) u53 53),(R (R Z6402 u21 21) u85 85),(R (R (R Z1896 u33 33) u45 45) u53 53),(R (R (R Z1896 u33 33) u45 45) u53 53)⟩,⟨Z2748,Z7137,Z2748,Z2748⟩⟩,⟨⟨(R u1 Z201 1),(R Z4098 u107 107),(R Z7692 u89 89),(R u1 Z201 1)⟩,⟨(R u96 Z1241 96),(R Z5122 u45 45),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u119 Z2020 119),(R Z6773 u116 116),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u51 Z3019 51),(R (R (R Z7236 u10 10) u21 21) u85 85),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z377,Z4378,Z377,Z377⟩,⟨(R u96 Z1451 96),Z5365,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2187,Z6898,Z2187,Z2187⟩,⟨Z3328,(R (R Z7342 u21 21) u85 85),Z3328,Z3328⟩⟩,⟨⟨Z613,Z4666,Z613,Z613⟩,⟨(R u96 Z1643 96),Z5848,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2410 48),Z7013,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3564,(R (R Z7495 u82 82) u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R (R (R Z7634 u21 21) u85 85) u89 89),(R u1 Z45 1)⟩,⟨(R Z1036 u82 82),Z4971,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1931,(R (R (R Z6469 u21 21) u85 85) u116 116),Z1931,Z1931⟩,⟨Z2781,(R Z7160 u116 116),Z2781,Z2781⟩⟩,⟨⟨Z264,Z4162,(R Z7730 u89 89),Z264⟩,⟨(R Z1328 u10 10),(R Z5183 u45 45),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u112 Z2061 112),(R Z6804 u82 82),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3104 u116 116) u128 128),(R Z7263 u10 10),(R (R Z3104 u116 116) u128 128),(R (R Z3104 u116 116) u128 128)⟩⟩,⟨⟨Z488,Z4454,Z488,Z488⟩,⟨(R (R Z1516 u77 77) u85 85),(R Z5406 u107 107),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u48 Z2249 48),(R (R Z6932 u77 77) u82 82),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3394,(R Z7371 u116 116),Z3394,Z3394⟩⟩,⟨⟨(R Z694 u10 10),Z4744,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1723,Z5998,Z1723,Z1723⟩,⟨(R u48 Z2471 48),(R (R Z7047 u10 10) u116 116),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3637,(R (R Z7520 u82 82) u89 89),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3986,(R (R Z7652 u21 21) u85 85),(R u1 Z104 1)⟩,⟨(R (R Z1142 u82 82) u85 85),Z5014,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1962,(R Z6665 u116 116),Z1962,Z1962⟩,⟨(R u119 Z2869 119),(R (R (R Z7196 u10 10) u77 77) u116 116),(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z294,(R Z4234 u45 45),Z7769,Z294⟩,⟨Z1376,(R Z5217 u45 45),Z1376,Z1376⟩,⟨(R Z2131 u107 107),(R (R (R Z6823 u21 21) u85 85) u116 116),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3180,(R (R Z7301 u77 77) u116 116),Z3180,Z3180⟩⟩,⟨⟨Z518,Z4526,Z518,Z518⟩,⟨(R u96 Z1548 96),Z5582,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2329,Z6966,Z2329,Z2329⟩,⟨Z3449,(R (R Z7409 u77 77) u82 82),Z3449,Z3449⟩⟩,⟨⟨Z739,Z4816,Z739,Z739⟩,⟨(R u51 Z1773 51),Z6134,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u113 Z2515 113),(R Z7086 u82 82),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3675,(R Z7550 u82 82),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z167,Z4054,(R (R Z7671 u21 21) u85 85),Z167⟩,⟨Z1201,(R Z5044 u107 107),Z1201,Z1201⟩,⟨Z1990,(R Z6748 u10 10),Z1990,Z1990⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7218 u10 10),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z329,Z4306,Z7811,Z329⟩,⟨(R Z1412 u89 89),Z5274,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2168,(R Z6871 u116 116),Z2168,Z2168⟩,⟨(R u127 (R u119 Z3252 119) 127),Z7324,(R u127 (R u119 Z3252 119) 127),(R u127 (R u119 Z3252 119) 127)⟩⟩,⟨⟨(R (R Z562 u67 67) u107 107),Z4590,(R (R Z562 u67 67) u107 107),(R (R Z562 u67 67) u107 107)⟩,⟨(R u96 Z1600 96),(R Z5743 u45 45),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2363 48),(R (R Z6986 u89 89) u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3496,(R (R (R Z7431 u21 21) u77 77) u85 85),Z3496,Z3496⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4924,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1846,(R (R Z6247 u21 21) u85 85),Z1846,Z1846⟩,⟨(R u51 Z2634 51),(R (R Z7111 u21 21) u85 85),(R u51 Z2634 51),(R u51 Z2634 51)⟩,⟨Z3721,(R (R Z7577 u21 21) u85 85),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3842,Z7609,(R u65 Z28 65)⟩,⟨Z990,Z4945,Z990,Z990⟩,⟨Z1905,(R (R (R Z6450 u21 21) u85 85) u89 89),Z1905,Z1905⟩,⟨(R (R Z2757 u50 50) u53 53),Z7142,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R u65 Z221 65),Z4110,(R (R Z7699 u89 89) u116 116),(R u65 Z221 65)⟩,⟨(R u96 Z1247 96),Z5150,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2030,(R Z6780 u77 77),Z2030,Z2030⟩,⟨Z3052,(R (R Z7240 u10 10) u89 89),Z3052,Z3052⟩⟩,⟨⟨Z385,Z4394,Z385,Z385⟩,⟨(R u96 Z1458 96),Z5375,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2203,(R (R Z6906 u10 10) u89 89),Z2203,Z2203⟩,⟨Z3337,(R Z7346 u89 89),Z3337,Z3337⟩⟩,⟨⟨Z621,(R Z4686 u107 107),Z621,Z621⟩,⟨(R u96 Z1648 96),(R Z5887 u10 10),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u127 (R u112 Z2435 112) 127),Z7028,(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,⟨Z3591,(R (R (R Z7503 u21 21) u82 82) u85 85),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3872,(R (R (R Z7638 u21 21) u85 85) u89 89),(R u65 Z66 65)⟩,⟨(R Z1040 u116 116),Z4976,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1943,(R (R Z6481 u21 21) u85 85),Z1943,Z1943⟩,⟨Z2785,(R Z7175 u10 10),Z2785,Z2785⟩⟩,⟨⟨Z270,Z4174,(R Z7742 u116 116),Z270⟩,⟨Z1352,Z5193,Z1352,Z1352⟩,⟨(R u112 Z2070 112),Z6809,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R (R Z3130 u45 45) u53 53) u57 57),(R Z7269 u10 10),(R (R (R Z3130 u45 45) u53 53) u57 57),(R (R (R Z3130 u45 45) u53 53) u57 57)⟩⟩,⟨⟨Z498,Z4474,Z498,Z498⟩,⟨(R u32 Z1520 32),Z5455,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2259 48),(R Z6939 u77 77),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3424,Z7381,Z3424,Z3424⟩⟩,⟨⟨Z715,Z4751,Z715,Z715⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z6046 u82 82),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2476 112),(R (R Z7056 u21 21) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3645,(R Z7529 u82 82),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z152,Z4006,(R (R Z7657 u21 21) u85 85),Z152⟩,⟨(R Z1147 u82 82),Z5019,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z1969,(R Z6720 u89 89),Z1969,Z1969⟩,⟨(R u113 Z2924 113),(R (R Z7205 u10 10) u82 82),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z298,Z4262,(R Z7776 u116 116),Z298⟩,⟨Z1385,(R Z5242 u45 45),Z1385,Z1385⟩,⟨Z2136,(R (R Z6828 u21 21) u85 85),Z2136,Z2136⟩,⟨Z3189,(R (R Z7309 u82 82) u89 89),Z3189,Z3189⟩⟩,⟨⟨Z529,Z4538,Z529,Z529⟩,⟨(R u96 Z1558 96),(R Z5611 u107 107),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2338,(R (R Z6973 u21 21) u85 85),Z2338,Z2338⟩,⟨Z3455,(R Z7414 u77 77),Z3455,Z3455⟩⟩,⟨⟨Z747,(R Z4862 u107 107),Z747,Z747⟩,⟨(R Z1787 u33 33),(R (R Z6174 u10 10) u77 77),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R (R u113 Z2521 113) u115 115),(R Z7093 u82 82),(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,⟨Z3697,(R Z7559 u82 82),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z184,Z4062,(R (R (R Z7676 u21 21) u85 85) u116 116),Z184⟩,⟨(R u32 Z1210 32),Z5063,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2002 u55 55),(R (R Z6753 u10 10) u89 89),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2986,(R Z7222 u10 10),Z2986,Z2986⟩⟩,⟨⟨Z341,Z4326,(R Z7818 u116 116),Z341⟩,⟨(R u32 Z1419 32),(R Z5293 u45 45),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2172,(R Z6884 u10 10),Z2172,Z2172⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7329,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z587 u10 10),Z4606,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u96 Z1604 96),Z5764,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2377 112),Z6992,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3530,(R (R Z7441 u77 77) u89 89),Z3530,Z3530⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4928,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1857,(R (R (R Z6301 u21 21) u77 77) u85 85),Z1857,Z1857⟩,⟨(R u51 Z2638 51),(R (R Z7116 u21 21) u85 85),(R u51 Z2638 51),(R u51 Z2638 51)⟩,⟨Z3760,(R (R Z7582 u89 89) u116 116),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3858,Z7616,(R u65 Z32 65)⟩,⟨Z999,Z4950,Z999,Z999⟩,⟨Z1918,(R (R Z6458 u21 21) u85 85),Z1918,Z1918⟩,⟨Z2771,Z7147,Z2771,Z2771⟩⟩,⟨⟨Z247,Z4130,(R Z7707 u89 89),Z247⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5155,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2039 48),(R Z6793 u82 82),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3078,(R (R Z7245 u10 10) u89 89),Z3078,Z3078⟩⟩,⟨⟨Z403,Z4422,Z403,Z403⟩,⟨Z1478,Z5379,Z1478,Z1478⟩,⟨Z2209,(R Z6912 u10 10),Z2209,Z2209⟩,⟨Z3353,(R Z7351 u89 89),Z3353,Z3353⟩⟩,⟨⟨(R (R Z640 u9 9) u45 45),Z4710,(R (R Z640 u9 9) u45 45),(R (R Z640 u9 9) u45 45)⟩,⟨(R u96 Z1653 96),(R Z5962 u10 10),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2457 48),(R (R Z7038 u10 10) u77 77),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3616,(R (R (R Z7507 u21 21) u82 82) u85 85),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3876,(R (R Z7643 u21 21) u85 85),(R u1 Z90 1)⟩,⟨Z1108,Z4992,Z1108,Z1108⟩,⟨Z1953,(R (R Z6486 u21 21) u85 85),Z1953,Z1953⟩,⟨(R u119 Z2823 119),(R Z7179 u10 10),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z282,Z4202,(R Z7748 u116 116),Z282⟩,⟨(R (R Z1358 u82 82) u89 89),Z5197,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨(R u112 Z2076 112),Z6815,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u127 Z3134 127),(R (R Z7280 u10 10) u116 116),(R u127 Z3134 127),(R u127 Z3134 127)⟩⟩,⟨⟨Z506,(R Z4490 u107 107),Z506,Z506⟩,⟨(R u32 Z1530 32),(R Z5537 u45 45),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2280 112),(R Z6950 u82 82),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3434,(R Z7387 u116 116),Z3434,Z3434⟩⟩,⟨⟨(R Z720 u77 77),Z4769,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨Z1759,(R Z6078 u116 116),Z1759,Z1759⟩,⟨(R u112 Z2481 112),(R (R (R Z7070 u21 21) u77 77) u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3660,(R (R Z7533 u82 82) u116 116),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z159,Z4018,(R (R (R Z7661 u21 21) u85 85) u116 116),Z159⟩,⟨(R (R Z1174 u21 21) u55 55),Z5032,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨Z1973,Z6730,Z1973,Z1973⟩,⟨(R u113 Z2936 113),(R (R (R Z7209 u10 10) u82 82) u116 116),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z309,Z4276,(R Z7784 u116 116),Z309⟩,⟨Z1403,(R Z5263 u45 45),Z1403,Z1403⟩,⟨Z2144,(R Z6837 u89 89),Z2144,Z2144⟩,⟨Z3201,(R (R Z7314 u82 82) u116 116),Z3201,Z3201⟩⟩,⟨⟨(R Z533 u9 9),Z4560,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1572,(R Z5666 u107 107),Z1572,Z1572⟩,⟨(R Z2345 u77 77),(R (R Z6977 u21 21) u85 85),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3463,(R Z7422 u77 77),Z3463,Z3463⟩⟩,⟨⟨(R Z772 u77 77),Z4904,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1818,(R (R (R Z6185 u10 10) u21 21) u85 85),Z1818,Z1818⟩,⟨(R (R Z2574 u82 82) u116 116),Z7099,(R (R Z2574 u82 82) u116 116),(R (R Z2574 u82 82) u116 116)⟩,⟨Z3704,(R (R Z7568 u21 21) u85 85),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4074,(R (R Z7681 u21 21) u85 85),(R Z188 u67 67)⟩,⟨(R u32 Z1218 32),Z5078,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u119 Z2009 119),(R Z6761 u10 10),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2993,(R (R (R (R Z7227 u10 10) u21 21) u85 85) u89 89),Z2993,Z2993⟩⟩,⟨⟨(R Z348 u67 67),Z4342,Z7830,(R Z348 u67 67)⟩,⟨(R u32 Z1430 32),(R Z5305 u45 45),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2179,(R (R Z6889 u21 21) u85 85),Z2179,Z2179⟩,⟨Z3319,(R (R Z7333 u21 21) u85 85),Z3319,Z3319⟩⟩,⟨⟨Z593,(R Z4626 u107 107),Z593,Z593⟩,⟨(R u127 (R u96 Z1608 96) 127),Z5772,(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨(R u112 Z2387 112),Z6999,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3540,(R Z7465 u77 77),Z3540,Z3540⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R Z4932 u45 45),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R Z1867 u116 116),(R Z6322 u77 77),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2648,(R (R Z7122 u89 89) u116 116),Z2648,Z2648⟩,⟨Z3764,Z7588,Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,Z7596,(R u1 Z4 1)⟩,⟨(R u51 Z945 51),Z4938,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R (R (R Z1892 u33 33) u45 45) u53 53),(R (R (R Z6354 u21 21) u82 82) u85 85),(R (R (R Z1892 u33 33) u45 45) u53 53),(R (R (R Z1892 u33 33) u45 45) u53 53)⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z7131 u116 116),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z194,Z4090,(R Z7689 u89 89),Z194⟩,⟨(R u96 Z1235 96),Z5086,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2016,(R Z6768 u89 89),Z2016,Z2016⟩,⟨Z2998,(R (R (R (R Z7232 u10 10) u21 21) u85 85) u116 116),Z2998,Z2998⟩⟩,⟨⟨Z354,Z4362,(R Z7842 u116 116),Z354⟩,⟨(R u96 Z1445 96),Z5353,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2184,Z6894,Z2184,Z2184⟩,⟨Z3325,(R (R Z7338 u21 21) u85 85),Z3325,Z3325⟩⟩,⟨⟨Z605,(R Z4654 u45 45),Z605,Z605⟩,⟨(R u32 Z1638 32),Z5819,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2401,Z7006,Z2401,Z2401⟩,⟨Z3559,(R (R (R Z7489 u21 21) u82 82) u85 85),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3863,Z7625,(R u1 Z39 1)⟩,⟨Z1015,Z4967,Z1015,Z1015⟩,⟨Z1924,(R (R Z6465 u21 21) u85 85),Z1924,Z1924⟩,⟨Z2778,Z7156,Z2778,Z2778⟩⟩,⟨⟨Z261,Z4150,(R (R Z7720 u89 89) u116 116),Z261⟩,⟨Z1312,Z5174,Z1312,Z1312⟩,⟨(R u48 Z2048 48),(R Z6798 u82 82),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3099 u116 116) u128 128),(R Z7258 u10 10),(R (R Z3099 u116 116) u128 128),(R (R Z3099 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z447 65),Z4442,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5401,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2243 48),Z6922,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3380,Z7360,Z3380,Z3380⟩⟩,⟨⟨Z680,Z4738,Z680,Z680⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5979,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2462 48),(R Z7044 u10 10),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3632,(R (R Z7514 u82 82) u89 89),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3974,(R (R Z7649 u21 21) u85 85),(R u1 Z101 1)⟩,⟨Z1121,(R Z5006 u107 107),Z1121,Z1121⟩,⟨Z1958,Z6570,Z1958,Z1958⟩,⟨(R Z2864 u55 55),(R Z7186 u10 10),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z289,Z4216,(R Z7758 u116 116),Z289⟩,⟨Z1373,Z5205,Z1373,Z1373⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u45 45) u57 57),(R (R Z6820 u21 21) u85 85),(R (R (R (R Z2109 u9 9) u33 33) u45 45) u57 57),(R (R (R (R Z2109 u9 9) u33 33) u45 45) u57 57)⟩,⟨Z3158,(R Z7294 u77 77),Z3158,Z3158⟩⟩,⟨⟨Z511,Z4514,Z511,Z511⟩,⟨(R u32 Z1535 32),(R Z5546 u45 45),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2292 u107 107),Z6962,(R Z2292 u107 107),(R Z2292 u107 107)⟩,⟨Z3445,(R (R Z7404 u77 77) u82 82),Z3445,Z3445⟩⟩,⟨⟨Z736,Z4791,Z736,Z736⟩,⟨Z1765,(R (R Z6121 u21 21) u85 85),Z1765,Z1765⟩,⟨(R u113 Z2508 113),(R (R (R Z7083 u21 21) u82 82) u85 85),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3668,(R Z7544 u82 82),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z164,Z4038,(R (R (R Z7667 u21 21) u85 85) u116 116),Z164⟩,⟨(R u119 Z1192 119),Z5040,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1978,Z6739,Z1978,Z1978⟩,⟨Z2965,(R (R (R Z7215 u10 10) u21 21) u85 85),Z2965,Z2965⟩⟩,⟨⟨Z325,(R Z4294 u45 45),(R Z7805 u116 116),Z325⟩,⟨(R Z1408 u89 89),(R Z5271 u107 107),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2165,(R Z6857 u116 116),Z2165,Z2165⟩,⟨(R u127 (R u119 Z3248 119) 127),(R Z7321 u89 89),(R u127 (R u119 Z3248 119) 127),(R u127 (R u119 Z3248 119) 127)⟩⟩,⟨⟨Z550,Z4576,Z550,Z550⟩,⟨(R u32 Z1578 32),(R Z5727 u45 45),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2360 48),(R Z6983 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3491,(R (R (R Z7427 u21 21) u77 77) u85 85),Z3491,Z3491⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4921,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1834,(R Z6227 u10 10),Z1834,Z1834⟩,⟨(R u51 (R u49 Z2590 49) 51),(R (R Z7108 u21 21) u85 85),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,⟨Z3715,(R (R Z7573 u21 21) u85 85),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,Z7602,(R u65 Z21 65)⟩,⟨(R (R Z986 u67 67) u115 115),Z4942,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R (R (R Z1897 u33 33) u45 45) u53 53),Z6418,(R (R (R Z1897 u33 33) u45 45) u53 53),(R (R (R Z1897 u33 33) u45 45) u53 53)⟩,⟨Z2749,Z7138,Z2749,Z2749⟩⟩,⟨⟨(R u1 Z205 1),(R Z4100 u107 107),(R Z7695 u89 89),(R u1 Z205 1)⟩,⟨(R u96 Z1242 96),(R Z5133 u45 45),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2021,Z6776,Z2021,Z2021⟩,⟨(R u127 Z3026 127),(R (R (R Z7237 u10 10) u21 21) u85 85),(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩,⟨⟨Z378,Z4382,Z378,Z378⟩,⟨(R u96 Z1452 96),(R Z5368 u45 45),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2188,(R (R Z6903 u10 10) u82 82),Z2188,Z2188⟩,⟨Z3331,(R Z7343 u89 89),Z3331,Z3331⟩⟩,⟨⟨Z614,(R (R Z4674 u45 45) u107 107),Z614,Z614⟩,⟨(R u96 Z1644 96),(R Z5858 u107 107),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2429 112),Z7017,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3566,(R Z7499 u82 82),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3869,(R (R (R Z7635 u21 21) u85 85) u89 89),(R u65 Z62 65)⟩,⟨(R (R Z1037 u82 82) u116 116),Z4972,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1932,(R (R (R Z6470 u21 21) u85 85) u116 116),Z1932,Z1932⟩,⟨Z2782,(R Z7161 u116 116),Z2782,Z2782⟩⟩,⟨⟨Z267,(R Z4166 u107 107),Z7734,Z267⟩,⟨(R Z1330 u10 10),(R Z5184 u45 45),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 Z2064 112),(R (R Z6806 u21 21) u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3105,(R Z7265 u10 10),Z3105,Z3105⟩⟩,⟨⟨Z489,Z4458,Z489,Z489⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5413,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2253 48),(R (R (R Z6934 u21 21) u77 77) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3395,Z7374,Z3395,Z3395⟩⟩,⟨⟨Z695,(R Z4745 u107 107),Z695,Z695⟩,⟨Z1725,(R Z6005 u116 116),Z1725,Z1725⟩,⟨(R u112 Z2472 112),(R Z7048 u10 10),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3639,(R (R Z7521 u82 82) u89 89),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z141,Z3990,(R (R Z7653 u21 21) u85 85),Z141⟩,⟨(R (R Z1143 u82 82) u85 85),(R Z5015 u107 107),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1966,Z6713,Z1966,Z1966⟩,⟨(R u119 Z2870 119),(R (R Z7202 u10 10) u82 82),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z295,Z4246,(R Z7770 u116 116),Z295⟩,⟨Z1379,Z5225,Z1379,Z1379⟩,⟨(R Z2133 u107 107),(R (R Z6824 u21 21) u85 85),(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨Z3181,(R Z7305 u77 77),Z3181,Z3181⟩⟩,⟨⟨Z519,(R Z4530 u107 107),Z519,Z519⟩,⟨(R u96 Z1549 96),Z5588,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2332,Z6969,Z2332,Z2332⟩,⟨Z3451,(R (R Z7410 u77 77) u82 82),Z3451,Z3451⟩⟩,⟨⟨Z740,(R Z4854 u45 45),Z740,Z740⟩,⟨(R u51 Z1775 51),Z6138,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u113 Z2517 113),(R Z7087 u82 82),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3677,(R Z7551 u82 82),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z179,Z4056,(R (R Z7672 u21 21) u85 85),Z179⟩,⟨(R u32 Z1203 32),Z5052,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1992,(R (R Z6750 u10 10) u82 82),Z1992,Z1992⟩,⟨Z2982,(R Z7219 u10 10),Z2982,Z2982⟩⟩,⟨⟨Z334,Z4314,Z7815,Z334⟩,⟨Z1413,Z5275,Z1413,Z1413⟩,⟨Z2169,(R Z6872 u116 116),Z2169,Z2169⟩,⟨(R u127 (R u119 Z3254 119) 127),Z7325,(R u127 (R u119 Z3254 119) 127),(R u127 (R u119 Z3254 119) 127)⟩⟩,⟨⟨(R (R Z563 u67 67) u107 107),Z4594,(R (R Z563 u67 67) u107 107),(R (R Z563 u67 67) u107 107)⟩,⟨(R u96 Z1601 96),(R Z5744 u45 45),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2364 48),(R Z6987 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3510,(R (R (R Z7432 u21 21) u77 77) u85 85),Z3510,Z3510⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4925,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1848,Z6287,Z1848,Z1848⟩,⟨(R u51 Z2635 51),(R (R (R Z7112 u21 21) u85 85) u116 116),(R u51 Z2635 51),(R u51 Z2635 51)⟩,⟨Z3756,(R Z7578 u89 89),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3847,Z7610,(R u65 Z29 65)⟩,⟨Z991,(R Z4946 u107 107),Z991,Z991⟩,⟨Z1906,(R (R Z6453 u21 21) u85 85),Z1906,Z1906⟩,⟨(R (R Z2759 u50 50) u53 53),Z7143,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R u65 Z227 65),Z4114,(R Z7702 u89 89),(R u65 Z227 65)⟩,⟨Z1255,(R Z5151 u107 107),Z1255,Z1255⟩,⟨(R u48 Z2032 48),(R (R (R Z6781 u21 21) u77 77) u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3054,(R (R Z7241 u10 10) u89 89),Z3054,Z3054⟩⟩,⟨⟨Z389,(R Z4398 u107 107),Z389,Z389⟩,⟨Z1466,(R Z5376 u107 107),Z1466,Z1466⟩,⟨Z2204,(R Z6907 u10 10),Z2204,Z2204⟩,⟨Z3339,(R (R Z7347 u89 89) u116 116),Z3339,Z3339⟩⟩,⟨⟨Z626,(R Z4694 u45 45),Z626,Z626⟩,⟨(R u96 Z1649 96),(R Z5895 u77 77),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2436 112),Z7029,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3613,(R (R (R Z7504 u21 21) u82 82) u85 85),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,(R (R (R Z7640 u21 21) u85 85) u89 89),(R u65 Z68 65)⟩,⟨(R (R Z1041 u82 82) u116 116),Z4981,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1948,(R (R Z6482 u21 21) u85 85),Z1948,Z1948⟩,⟨Z2786,(R (R (R Z7176 u10 10) u21 21) u85 85),Z2786,Z2786⟩⟩,⟨⟨Z272,Z4182,Z7745,Z272⟩,⟨(R (R Z1354 u82 82) u89 89),Z5194,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u112 Z2071 112),Z6810,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R (R (R Z3131 u45 45) u53 53) u57 57) u63 63),(R Z7270 u10 10),(R (R (R (R Z3131 u45 45) u53 53) u57 57) u63 63),(R (R (R (R Z3131 u45 45) u53 53) u57 57) u63 63)⟩⟩,⟨⟨Z500,Z4478,Z500,Z500⟩,⟨(R u32 Z1521 32),(R Z5459 u45 45),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2260 48),(R (R Z6940 u77 77) u116 116),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3427,(R Z7383 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z716,Z4752,Z716,Z716⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R Z6053 u21 21) u85 85),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2477 112),Z7059,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3647,(R Z7530 u82 82),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z153,Z4010,(R (R Z7658 u21 21) u85 85),Z153⟩,⟨Z1148,Z5029,Z1148,Z1148⟩,⟨Z1970,Z6721,Z1970,Z1970⟩,⟨(R u113 Z2927 113),(R (R Z7206 u10 10) u82 82),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z299,Z4266,Z7779,Z299⟩,⟨Z1394,Z5248,Z1394,Z1394⟩,⟨Z2138,(R Z6829 u89 89),Z2138,Z2138⟩,⟨Z3190,(R Z7311 u82 82),Z3190,Z3190⟩⟩,⟨⟨Z530,Z4542,Z530,Z530⟩,⟨(R u96 Z1559 96),Z5653,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2342,(R (R Z6974 u21 21) u85 85),Z2342,Z2342⟩,⟨Z3456,(R (R Z7417 u77 77) u116 116),Z3456,Z3456⟩⟩,⟨⟨Z749,Z4864,Z749,Z749⟩,⟨(R (R Z1812 u107 107) u115 115),(R (R Z6178 u10 10) u82 82),(R (R Z1812 u107 107) u115 115),(R (R Z1812 u107 107) u115 115)⟩,⟨(R u113 Z2553 113),(R (R Z7095 u21 21) u85 85),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3699,(R Z7564 u82 82),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z185,Z4066,(R (R (R Z7677 u21 21) u85 85) u116 116),Z185⟩,⟨(R u32 Z1212 32),Z5064,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2004,(R Z6754 u10 10),Z2004,Z2004⟩,⟨Z2988,(R Z7224 u10 10),Z2988,Z2988⟩⟩,⟨⟨Z342,Z4330,(R Z7820 u116 116),Z342⟩,⟨(R u32 Z1420 32),(R (R Z5298 u45 45) u107 107),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2176,Z6885,Z2176,Z2176⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7330,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z588 u10 10),Z4610,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u127 (R u96 Z1605 96) 127),(R Z5768 u107 107),(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨(R u112 Z2378 112),Z6993,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3531,(R (R Z7447 u77 77) u116 116),Z3531,Z3531⟩⟩,⟨⟨Z894,Z4929,Z894,Z894⟩,⟨Z1859,(R (R (R Z6302 u21 21) u77 77) u85 85),Z1859,Z1859⟩,⟨Z2645,(R (R Z7117 u21 21) u85 85),Z2645,Z2645⟩,⟨Z3761,(R Z7583 u89 89),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3859,(R Z7618 u116 116),(R (R u65 Z34 65) u67 67)⟩,⟨Z1001,Z4957,Z1001,Z1001⟩,⟨Z1919,(R (R Z6459 u21 21) u85 85),Z1919,Z1919⟩,⟨Z2773,Z7149,Z2773,Z2773⟩⟩,⟨⟨Z251,Z4134,(R Z7710 u89 89),Z251⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z5160 u45 45),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2041 48),(R (R (R Z6794 u21 21) u82 82) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3081,(R Z7249 u10 10),Z3081,Z3081⟩⟩,⟨⟨Z404,Z4426,Z404,Z404⟩,⟨Z1479,Z5380,Z1479,Z1479⟩,⟨Z2211,(R Z6914 u10 10),Z2211,Z2211⟩,⟨Z3355,Z7353,Z3355,Z3355⟩⟩,⟨⟨(R (R Z643 u9 9) u45 45),Z4714,(R (R Z643 u9 9) u45 45),(R (R Z643 u9 9) u45 45)⟩,⟨(R u96 Z1655 96),(R Z5970 u77 77),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2458 48),(R (R Z7039 u10 10) u82 82),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3617,(R (R (R Z7509 u21 21) u82 82) u85 85),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3877,(R (R Z7644 u21 21) u85 85),(R u1 Z91 1)⟩,⟨Z1113,Z4994,Z1113,Z1113⟩,⟨Z1954,(R (R Z6489 u21 21) u85 85),Z1954,Z1954⟩,⟨(R u127 (R u119 Z2827 119) 127),(R Z7180 u10 10),(R u127 (R u119 Z2827 119) 127),(R u127 (R u119 Z2827 119) 127)⟩⟩,⟨⟨Z283,Z4206,Z7752,Z283⟩,⟨Z1360,Z5198,Z1360,Z1360⟩,⟨Z2079,Z6816,Z2079,Z2079⟩,⟨(R u127 Z3135 127),(R (R Z7281 u10 10) u116 116),(R u127 Z3135 127),(R u127 Z3135 127)⟩⟩,⟨⟨Z507,(R Z4494 u45 45),Z507,Z507⟩,⟨(R u32 Z1531 32),Z5542,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2281 112),(R Z6954 u82 82),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3436,Z7390,Z3436,Z3436⟩⟩,⟨⟨(R Z721 u77 77),Z4774,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1760,Z6090,Z1760,Z1760⟩,⟨(R u112 Z2483 112),(R (R Z7071 u77 77) u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3661,(R Z7534 u82 82),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z160,Z4022,(R (R Z7662 u21 21) u85 85),Z160⟩,⟨Z1180,Z5033,Z1180,Z1180⟩,⟨Z1974,(R Z6731 u10 10),Z1974,Z1974⟩,⟨Z2946,(R (R Z7210 u10 10) u82 82),Z2946,Z2946⟩⟩,⟨⟨Z310,Z4278,(R Z7785 u116 116),Z310⟩,⟨Z1404,Z5265,Z1404,Z1404⟩,⟨(R Z2158 u10 10),Z6839,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3202,(R Z7317 u82 82),Z3202,Z3202⟩⟩,⟨⟨(R Z534 u9 9),Z4562,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1573 32),Z5669,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2346 u77 77),(R (R Z6979 u21 21) u85 85),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3464,(R (R (R (R Z7423 u21 21) u77 77) u85 85) u89 89),Z3464,Z3464⟩⟩,⟨⟨(R Z773 u77 77),Z4905,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1821,(R (R (R Z6186 u10 10) u21 21) u85 85),Z1821,Z1821⟩,⟨(R u51 (R u49 Z2577 49) 51),(R Z7101 u116 116),(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,⟨Z3706,(R (R Z7569 u21 21) u85 85),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4078,(R (R Z7685 u21 21) u85 85),(R Z189 u67 67)⟩,⟨(R u32 Z1219 32),Z5080,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2010,(R Z6762 u10 10),Z2010,Z2010⟩,⟨Z2994,(R (R (R Z7228 u10 10) u21 21) u85 85),Z2994,Z2994⟩⟩,⟨⟨(R Z349 u67 67),(R Z4346 u107 107),Z7832,(R Z349 u67 67)⟩,⟨(R u32 Z1431 32),Z5327,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2180,(R Z6890 u89 89),Z2180,Z2180⟩,⟨Z3320,(R (R Z7334 u21 21) u85 85),Z3320,Z3320⟩⟩,⟨⟨Z594,(R Z4630 u45 45),Z594,Z594⟩,⟨(R u32 Z1628 32),(R Z5775 u107 107),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2388 112),Z7000,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3542,(R (R Z7468 u77 77) u116 116),Z3542,Z3542⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4933,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R Z1868 u116 116),(R (R Z6326 u77 77) u116 116),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u119 (R u113 Z2708 113) 119),(R Z7123 u89 89),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,⟨Z3810,Z7589,Z3810,Z3810⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3826,Z7598,(R u1 Z8 1)⟩,⟨(R u51 Z956 51),Z4939,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R (R Z1893 u33 33) u45 45),(R Z6370 u82 82),(R (R Z1893 u33 33) u45 45),(R (R Z1893 u33 33) u45 45)⟩,⟨(R u113 Z2724 113),Z7134,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4092,(R Z7690 u89 89),(R u1 Z195 1)⟩,⟨(R u96 Z1236 96),(R Z5097 u45 45),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u119 Z2017 119),Z6770,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2999,(R (R (R Z7233 u10 10) u21 21) u85 85),Z2999,Z2999⟩⟩,⟨⟨Z359,Z4370,Z7846,Z359⟩,⟨(R u96 Z1446 96),Z5355,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2185,(R Z6895 u116 116),Z2185,Z2185⟩,⟨Z3326,(R (R Z7340 u21 21) u85 85),Z3326,Z3326⟩⟩,⟨⟨Z606,Z4658,Z606,Z606⟩,⟨(R u32 Z1640 32),Z5833,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2406 48),Z7009,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3560,(R (R Z7490 u82 82) u89 89),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3864,Z7632,(R u1 Z41 1)⟩,⟨Z1021,Z4969,Z1021,Z1021⟩,⟨Z1925,(R (R Z6466 u21 21) u85 85),Z1925,Z1925⟩,⟨Z2779,Z7157,Z2779,Z2779⟩⟩,⟨⟨Z262,Z4154,(R (R Z7721 u89 89) u116 116),Z262⟩,⟨Z1316,(R (R Z5178 u45 45) u107 107),Z1316,Z1316⟩,⟨(R u48 Z2050 48),(R Z6799 u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3101 u128 128),(R Z7260 u10 10),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R Z455 u77 77) u89 89),(R Z4446 u107 107),(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R Z5403 u45 45) u107 107),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2247 48),Z6925,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3384,Z7363,Z3384,Z3384⟩⟩,⟨⟨(R Z692 u10 10),Z4741,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5981 u21 21) u85 85),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2463 48),(R Z7045 u10 10),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3633,(R (R Z7515 u82 82) u89 89),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3976,(R (R Z7650 u21 21) u85 85),(R u1 Z102 1)⟩,⟨Z1137,(R Z5007 u45 45),Z1137,Z1137⟩,⟨Z1959,Z6602,Z1959,Z1959⟩,⟨(R Z2865 u55 55),(R (R (R Z7188 u10 10) u77 77) u82 82),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z292,Z4218,Z7762,Z292⟩,⟨Z1374,Z5212,Z1374,Z1374⟩,⟨Z2128,(R (R Z6821 u21 21) u85 85),Z2128,Z2128⟩,⟨Z3163,(R (R (R Z7295 u21 21) u77 77) u85 85),Z3163,Z3163⟩⟩,⟨⟨Z512,Z4518,Z512,Z512⟩,⟨(R u96 Z1546 96),Z5547,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2326,Z6964,Z2326,Z2326⟩,⟨Z3446,(R (R (R Z7405 u77 77) u82 82) u116 116),Z3446,Z3446⟩⟩,⟨⟨Z737,(R Z4793 u107 107),Z737,Z737⟩,⟨Z1770,(R (R Z6122 u21 21) u85 85),Z1770,Z1770⟩,⟨(R u113 Z2509 113),(R (R Z7084 u82 82) u89 89),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3670,(R Z7545 u82 82),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z165,Z4042,(R (R Z7668 u21 21) u85 85),Z165⟩,⟨(R u119 Z1193 119),(R (R Z5042 u45 45) u107 107),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1981,Z6741,Z1981,Z1981⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7216 u10 10) u89 89),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z326,Z4298,(R Z7806 u116 116),Z326⟩,⟨(R Z1409 u89 89),(R Z5272 u45 45),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2166,(R Z6863 u116 116),Z2166,Z2166⟩,⟨(R u127 Z3249 127),Z7322,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z559 u67 67),Z4578,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1580 32),(R Z5733 u45 45),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2361 48),(R Z6984 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3493,(R (R (R (R Z7428 u21 21) u77 77) u85 85) u116 116),Z3493,Z3493⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4922,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1843,(R (R Z6245 u21 21) u85 85),Z1843,Z1843⟩,⟨(R u51 (R u49 Z2591 49) 51),(R (R Z7109 u21 21) u85 85),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,⟨Z3716,(R (R Z7575 u21 21) u85 85),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3831,Z7603,(R u65 Z22 65)⟩,⟨(R (R Z988 u67 67) u115 115),Z4943,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1899,(R Z6425 u116 116),Z1899,Z1899⟩,⟨Z2750,(R Z7139 u116 116),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z207 1),(R Z4102 u45 45),(R Z7697 u89 89),(R u1 Z207 1)⟩,⟨(R u96 Z1244 96),(R Z5143 u45 45),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u119 Z2022 119),Z6777,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u127 Z3032 127),(R (R Z7238 u10 10) u89 89),(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨Z379,Z4384,Z379,Z379⟩,⟨(R u96 Z1456 96),Z5373,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2193,(R Z6904 u10 10),Z2193,Z2193⟩,⟨Z3333,(R Z7344 u89 89),Z3333,Z3333⟩⟩,⟨⟨Z616,(R Z4678 u107 107),Z616,Z616⟩,⟨(R u96 Z1645 96),Z5879,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u127 (R u112 Z2430 112) 127),Z7020,(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,⟨Z3572,(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3870,(R (R (R Z7636 u21 21) u85 85) u89 89),(R u65 Z63 65)⟩,⟨(R (R Z1038 u82 82) u116 116),(R Z4973 u107 107),(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨Z1934,(R (R (R Z6471 u21 21) u85 85) u116 116),Z1934,Z1934⟩,⟨Z2783,(R Z7162 u116 116),Z2783,Z2783⟩⟩,⟨⟨Z268,(R Z4170 u45 45),(R Z7735 u116 116),Z268⟩,⟨(R Z1333 u10 10),(R Z5185 u45 45),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2065 112),(R Z6807 u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R (R (R Z3126 u45 45) u53 53) u57 57) u63 63),(R (R Z7266 u10 10) u116 116),(R (R (R (R Z3126 u45 45) u53 53) u57 57) u63 63),(R (R (R (R Z3126 u45 45) u53 53) u57 57) u63 63)⟩⟩,⟨⟨Z491,Z4462,Z491,Z491⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5432,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2254 48),(R (R Z6935 u77 77) u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3397,Z7375,Z3397,Z3397⟩⟩,⟨⟨(R Z697 u10 10),(R Z4746 u45 45),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1727,Z6030,Z1727,Z1727⟩,⟨(R u112 Z2473 112),(R Z7050 u10 10),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3641,(R Z7523 u82 82),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z146,Z3998,(R (R (R Z7654 u21 21) u85 85) u116 116),Z146⟩,⟨(R (R Z1144 u82 82) u85 85),Z5017,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z1967,(R Z6717 u82 82),Z1967,Z1967⟩,⟨(R (R Z2892 u116 116) u128 128),(R (R (R (R Z7203 u10 10) u21 21) u82 82) u85 85),(R (R Z2892 u116 116) u128 128),(R (R Z2892 u116 116) u128 128)⟩⟩,⟨⟨Z296,Z4254,Z7773,Z296⟩,⟨Z1380,(R Z5230 u45 45),Z1380,Z1380⟩,⟨Z2134,(R (R Z6826 u21 21) u85 85),Z2134,Z2134⟩,⟨Z3182,(R Z7307 u82 82),Z3182,Z3182⟩⟩,⟨⟨Z520,(R Z4534 u45 45),Z520,Z520⟩,⟨(R u96 Z1556 96),(R Z5603 u45 45),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2333,(R (R (R Z6971 u21 21) u85 85) u89 89),Z2333,Z2333⟩,⟨Z3452,(R (R (R Z7411 u21 21) u77 77) u85 85),Z3452,Z3452⟩⟩,⟨⟨Z741,Z4860,Z741,Z741⟩,⟨(R u51 Z1782 51),Z6142,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u113 Z2518 113),(R Z7088 u82 82),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3680,(R (R Z7555 u82 82) u116 116),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z181,Z4058,(R (R (R Z7673 u21 21) u85 85) u116 116),Z181⟩,⟨(R u32 Z1206 32),Z5057,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1999,(R Z6751 u10 10),Z1999,Z1999⟩,⟨Z2984,(R Z7220 u10 10),Z2984,Z2984⟩⟩,⟨⟨Z335,Z4318,Z7816,Z335⟩,⟨(R u32 Z1414 32),(R Z5280 u45 45),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2170,(R Z6873 u116 116),Z2170,Z2170⟩,⟨(R u127 (R u119 Z3255 119) 127),(R Z7326 u116 116),(R u127 (R u119 Z3255 119) 127),(R u127 (R u119 Z3255 119) 127)⟩⟩,⟨⟨(R (R Z564 u67 67) u107 107),(R Z4598 u107 107),(R (R Z564 u67 67) u107 107),(R (R Z564 u67 67) u107 107)⟩,⟨(R u127 (R u96 Z1602 96) 127),(R Z5745 u45 45),(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨(R u112 Z2375 112),(R Z6989 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3515,(R (R (R Z7433 u21 21) u77 77) u85 85),Z3515,Z3515⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4926,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1851,Z6290,Z1851,Z1851⟩,⟨(R u51 Z2636 51),(R (R Z7113 u21 21) u85 85),(R u51 Z2636 51),(R u51 Z2636 51)⟩,⟨Z3758,(R Z7579 u89 89),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3848,Z7611,(R u65 Z30 65)⟩,⟨Z992,(R Z4947 u45 45),Z992,Z992⟩,⟨Z1911,(R (R Z6454 u21 21) u85 85),Z1911,Z1911⟩,⟨Z2769,Z7145,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z233 65),Z4122,(R Z7703 u89 89),(R u65 Z233 65)⟩,⟨(R (R Z1275 u9 9) u17 17),(R Z5152 u45 45),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2035 48),(R (R Z6782 u77 77) u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3075,(R (R (R Z7242 u10 10) u89 89) u116 116),Z3075,Z3075⟩⟩,⟨⟨Z391,(R Z4402 u45 45),Z391,Z391⟩,⟨Z1472,(R Z5377 u45 45),Z1472,Z1472⟩,⟨Z2205,(R Z6909 u10 10),Z2205,Z2205⟩,⟨Z3351,(R Z7348 u89 89),Z3351,Z3351⟩⟩,⟨⟨Z632,(R Z4698 u45 45),Z632,Z632⟩,⟨(R u96 Z1650 96),Z5951,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u127 (R u112 Z2437 112) 127),Z7030,(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,⟨Z3614,(R (R (R Z7505 u21 21) u82 82) u85 85),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,(R (R (R Z7641 u21 21) u85 85) u89 89),(R u65 Z70 65)⟩,⟨Z1095,Z4983,Z1095,Z1095⟩,⟨Z1950,(R (R Z6483 u21 21) u85 85),Z1950,Z1950⟩,⟨(R u127 (R u119 Z2821 119) 127),(R (R Z7177 u10 10) u89 89),(R u127 (R u119 Z2821 119) 127),(R u127 (R u119 Z2821 119) 127)⟩⟩,⟨⟨Z275,Z4190,Z7746,Z275⟩,⟨(R (R Z1355 u82 82) u89 89),Z5195,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u112 Z2073 112),Z6811,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u127 Z3132 127),(R Z7271 u10 10),(R u127 Z3132 127),(R u127 Z3132 127)⟩⟩,⟨⟨Z501,Z4482,Z501,Z501⟩,⟨(R u32 Z1522 32),(R Z5495 u107 107),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2261 48),(R (R (R Z6947 u21 21) u82 82) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3432,(R Z7385 u116 116),Z3432,Z3432⟩⟩,⟨⟨(R Z718 u77 77),Z4758,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R Z6054 u21 21) u85 85),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2478 112),(R Z7062 u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3656,(R Z7531 u82 82),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z154,Z4012,(R (R Z7659 u21 21) u85 85),Z154⟩,⟨(R (R Z1170 u21 21) u55 55),(R Z5030 u107 107),(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨Z1971,Z6724,Z1971,Z1971⟩,⟨(R u113 Z2930 113),(R (R Z7207 u10 10) u82 82),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z300,Z4270,Z7780,Z300⟩,⟨Z1395,(R Z5253 u45 45),Z1395,Z1395⟩,⟨Z2139,(R Z6830 u89 89),Z2139,Z2139⟩,⟨Z3191,(R Z7312 u82 82),Z3191,Z3191⟩⟩,⟨⟨Z531,Z4546,Z531,Z531⟩,⟨(R u96 Z1560 96),(R Z5658 u45 45),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2343 u77 77),(R (R Z6975 u21 21) u85 85),(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3458,(R Z7420 u77 77),Z3458,Z3458⟩⟩,⟨⟨Z768,Z4885,Z768,Z768⟩,⟨(R (R (R Z1815 u67 67) u107 107) u115 115),(R Z6182 u10 10),(R (R (R Z1815 u67 67) u107 107) u115 115),(R (R (R Z1815 u67 67) u107 107) u115 115)⟩,⟨(R u113 Z2554 113),(R Z7096 u89 89),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3701,(R Z7566 u82 82),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z186,Z4068,(R (R Z7679 u21 21) u85 85),Z186⟩,⟨(R u32 Z1215 32),(R Z5068 u45 45),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u119 Z2006 119),(R Z6757 u10 10),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2990,(R Z7225 u10 10),Z2990,Z2990⟩⟩,⟨⟨Z346,Z4334,(R Z7821 u116 116),Z346⟩,⟨(R u32 Z1425 32),(R Z5303 u45 45),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2177,(R Z6886 u77 77),Z2177,Z2177⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7331,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z590,Z4614,Z590,Z590⟩,⟨(R u96 Z1606 96),Z5770,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2385 112),Z6996,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3533,(R Z7448 u77 77),Z3533,Z3533⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4930,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R Z1865 u116 116),(R (R Z6306 u77 77) u89 89),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2646,(R Z7119 u89 89),Z2646,Z2646⟩,⟨Z3762,(R Z7585 u89 89),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3860,(R Z7620 u116 116),Z35⟩,⟨Z1005,Z4958,Z1005,Z1005⟩,⟨Z1920,(R (R Z6461 u21 21) u85 85),Z1920,Z1920⟩,⟨Z2774,Z7150,Z2774,Z2774⟩⟩,⟨⟨Z255,Z4138,(R (R Z7712 u89 89) u116 116),Z255⟩,⟨Z1307,(R Z5167 u45 45),Z1307,Z1307⟩,⟨(R u48 Z2044 48),(R (R Z6795 u82 82) u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3082,(R Z7250 u10 10),Z3082,Z3082⟩⟩,⟨⟨Z405,Z4430,Z405,Z405⟩,⟨Z1482,Z5393,Z1482,Z1482⟩,⟨Z2212,Z6919,Z2212,Z2212⟩,⟨Z3372,Z7354,Z3372,Z3372⟩⟩,⟨⟨(R (R Z644 u9 9) u45 45),Z4722,(R (R Z644 u9 9) u45 45),(R (R Z644 u9 9) u45 45)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5973 u82 82),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u48 Z2459 48),(R Z7040 u10 10),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3618,(R (R (R Z7510 u21 21) u82 82) u85 85),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3878,(R (R Z7645 u21 21) u85 85),(R u1 Z92 1)⟩,⟨Z1114,(R Z4996 u107 107),Z1114,Z1114⟩,⟨Z1955,(R (R Z6490 u21 21) u85 85),Z1955,Z1955⟩,⟨(R u127 (R u119 Z2833 119) 127),(R Z7181 u10 10),(R u127 (R u119 Z2833 119) 127),(R u127 (R u119 Z2833 119) 127)⟩⟩,⟨⟨Z286,Z4210,(R Z7754 u116 116),Z286⟩,⟨Z1362,Z5199,Z1362,Z1362⟩,⟨Z2083,Z6817,Z2083,Z2083⟩,⟨(R u127 Z3145 127),(R Z7284 u10 10),(R u127 Z3145 127),(R u127 Z3145 127)⟩⟩,⟨⟨Z508,Z4498,Z508,Z508⟩,⟨(R u32 Z1532 32),Z5543,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2285 112),(R (R Z6959 u21 21) u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3437,Z7396,Z3437,Z3437⟩⟩,⟨⟨Z723,Z4775,Z723,Z723⟩,⟨Z1761,(R Z6102 u10 10),Z1761,Z1761⟩,⟨(R u112 Z2485 112),(R Z7073 u77 77),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3663,(R Z7537 u82 82),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z161,(R Z4026 u107 107),(R (R Z7664 u21 21) u85 85),Z161⟩,⟨(R u119 Z1181 119),Z5034,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1975,(R Z6734 u82 82),Z1975,Z1975⟩,⟨Z2958,(R (R Z7212 u10 10) u82 82),Z2958,Z2958⟩⟩,⟨⟨Z318,Z4282,Z7794,Z318⟩,⟨Z1405,Z5268,Z1405,Z1405⟩,⟨(R Z2159 u10 10),Z6840,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z3207 u128 128),(R Z7318 u82 82),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z538 u9 9),(R Z4566 u107 107),(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1574 32),(R Z5711 u107 107),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2347 u77 77),(R (R Z6980 u21 21) u85 85),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3465,(R (R (R Z7424 u21 21) u77 77) u85 85),Z3465,Z3465⟩⟩,⟨⟨(R Z774 u77 77),Z4911,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1822,(R Z6198 u10 10),Z1822,Z1822⟩,⟨(R u51 (R u49 Z2578 49) 51),Z7105,(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩,⟨Z3708,(R (R Z7570 u21 21) u85 85),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4080,(R (R Z7686 u21 21) u85 85),(R Z190 u67 67)⟩,⟨(R u32 Z1221 32),Z5081,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u119 Z2013 119),(R Z6765 u82 82),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z2995,(R (R (R Z7229 u10 10) u21 21) u85 85),Z2995,Z2995⟩⟩,⟨⟨(R Z351 u67 67),(R Z4350 u45 45),(R Z7834 u116 116),(R Z351 u67 67)⟩,⟨(R u32 Z1432 32),Z5337,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2181,Z6891,Z2181,Z2181⟩,⟨Z3321,(R (R Z7335 u21 21) u85 85),Z3321,Z3321⟩⟩,⟨⟨Z595,Z4634,Z595,Z595⟩,⟨(R u32 Z1632 32),(R Z5776 u107 107),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2389 112),Z7001,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3553,(R (R Z7474 u77 77) u116 116),Z3553,Z3553⟩⟩,⟨⟨Z936,Z4934,Z936,Z936⟩,⟨(R Z1869 u116 116),(R Z6349 u82 82),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2712 113),(R Z7125 u89 89),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3813,Z7590,Z3813,Z3813⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3827,(R Z7599 u116 116),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z967,Z4940,Z967,Z967⟩,⟨(R (R Z1894 u33 33) u53 53),(R (R Z6401 u21 21) u85 85),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2734,Z7135,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z199 1),Z4094,(R (R Z7691 u89 89) u116 116),(R u1 Z199 1)⟩,⟨(R u96 Z1238 96),(R Z5110 u45 45),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u119 Z2019 119),Z6772,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z3009,(R (R (R Z7235 u10 10) u21 21) u85 85),Z3009,Z3009⟩⟩,⟨⟨Z360,Z4374,Z360,Z360⟩,⟨(R u96 Z1450 96),(R Z5358 u45 45),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2186,Z6896,Z2186,Z2186⟩,⟨Z3327,(R (R Z7341 u21 21) u85 85),Z3327,Z3327⟩⟩,⟨⟨Z612,Z4662,Z612,Z612⟩,⟨(R u32 Z1642 32),(R Z5839 u107 107),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2408 48),(R Z7010 u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3561,(R Z7491 u82 82),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R (R (R Z7633 u21 21) u85 85) u89 89),(R u1 Z42 1)⟩,⟨Z1023,Z4970,Z1023,Z1023⟩,⟨Z1930,(R (R Z6467 u21 21) u85 85),Z1930,Z1930⟩,⟨Z2780,(R Z7158 u116 116),Z2780,Z2780⟩⟩,⟨⟨Z263,Z4158,(R Z7725 u89 89),Z263⟩,⟨Z1322,(R Z5179 u107 107),Z1322,Z1322⟩,⟨(R u112 Z2058 112),(R (R Z6800 u82 82) u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3103 u116 116) u128 128),(R Z7262 u10 10),(R (R Z3103 u116 116) u128 128),(R (R Z3103 u116 116) u128 128)⟩⟩,⟨⟨Z486,(R Z4450 u45 45),Z486,Z486⟩,⟨(R (R Z1515 u77 77) u89 89),(R Z5404 u107 107),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u48 Z2248 48),Z6927,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3385,(R Z7364 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R Z693 u10 10),Z4743,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1712,(R (R Z5982 u21 21) u85 85),Z1712,Z1712⟩,⟨(R u48 Z2466 48),(R Z7046 u10 10),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3635,(R (R (R Z7516 u82 82) u89 89) u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3978,(R (R Z7651 u21 21) u85 85),(R u1 Z103 1)⟩,⟨Z1141,Z5013,Z1141,Z1141⟩,⟨Z1960,(R Z6606 u116 116),Z1960,Z1960⟩,⟨Z2866,(R (R (R (R Z7190 u10 10) u21 21) u77 77) u85 85),Z2866,Z2866⟩⟩,⟨⟨Z293,(R Z4230 u107 107),Z7766,Z293⟩,⟨Z1375,Z5213,Z1375,Z1375⟩,⟨(R Z2130 u107 107),(R (R Z6822 u21 21) u85 85),(R Z2130 u107 107),(R Z2130 u107 107)⟩,⟨Z3179,(R (R Z7296 u77 77) u89 89),Z3179,Z3179⟩⟩,⟨⟨Z517,Z4522,Z517,Z517⟩,⟨(R u96 Z1547 96),Z5548,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2327,(R Z6965 u116 116),Z2327,Z2327⟩,⟨Z3447,(R (R Z7406 u77 77) u82 82),Z3447,Z3447⟩⟩,⟨⟨Z738,Z4797,Z738,Z738⟩,⟨(R u51 Z1771 51),(R Z6126 u89 89),(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u113 Z2510 113),(R Z7085 u82 82),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3674,(R (R Z7546 u82 82) u116 116),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z166,Z4050,(R (R Z7670 u21 21) u85 85),Z166⟩,⟨(R Z1195 u85 85),(R Z5043 u107 107),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1988,(R Z6742 u116 116),Z1988,Z1988⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7217 u10 10),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z328,Z4302,(R Z7807 u116 116),Z328⟩,⟨(R Z1410 u89 89),Z5273,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2167,Z6867,Z2167,Z2167⟩,⟨(R u127 (R u119 Z3251 119) 127),Z7323,(R u127 (R u119 Z3251 119) 127),(R u127 (R u119 Z3251 119) 127)⟩⟩,⟨⟨(R (R Z560 u67 67) u107 107),Z4582,(R (R Z560 u67 67) u107 107),(R (R Z560 u67 67) u107 107)⟩,⟨(R u96 Z1599 96),(R (R Z5738 u45 45) u107 107),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2362 48),(R Z6985 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3495,(R (R (R Z7429 u21 21) u77 77) u85 85),Z3495,Z3495⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4923,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1845,(R (R Z6246 u21 21) u85 85),Z1845,Z1845⟩,⟨(R u51 Z2633 51),(R (R Z7110 u21 21) u85 85),(R u51 Z2633 51),(R u51 Z2633 51)⟩,⟨Z3719,(R (R Z7576 u21 21) u85 85),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3832,Z7604,(R u65 Z23 65)⟩,⟨Z989,Z4944,Z989,Z989⟩,⟨Z1900,(R (R (R Z6449 u21 21) u85 85) u89 89),Z1900,Z1900⟩,⟨Z2754,Z7140,Z2754,Z2754⟩⟩,⟨⟨(R u1 Z212 1),Z4106,(R Z7698 u89 89),(R u1 Z212 1)⟩,⟨(R u96 Z1245 96),Z5149,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2025,Z6778,Z2025,Z2025⟩,⟨(R (R Z3049 u107 107) u115 115),(R (R Z7239 u10 10) u89 89),(R (R Z3049 u107 107) u115 115),(R (R Z3049 u107 107) u115 115)⟩⟩,⟨⟨Z380,Z4386,Z380,Z380⟩,⟨(R u96 Z1457 96),Z5374,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2202,(R (R (R Z6905 u10 10) u21 21) u85 85),Z2202,Z2202⟩,⟨Z3335,(R Z7345 u89 89),Z3335,Z3335⟩⟩,⟨⟨Z617,(R Z4682 u107 107),Z617,Z617⟩,⟨(R u96 Z1646 96),Z5883,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2431 112),(R Z7025 u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3578,(R (R (R Z7502 u21 21) u82 82) u85 85),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3871,(R (R (R (R Z7637 u21 21) u85 85) u89 89) u116 116),(R u65 Z65 65)⟩,⟨(R (R Z1039 u82 82) u116 116),(R Z4974 u45 45),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z1936,(R (R Z6473 u21 21) u85 85),Z1936,Z1936⟩,⟨Z2784,(R (R Z7174 u10 10) u82 82),Z2784,Z2784⟩⟩,⟨⟨Z269,(R Z4172 u45 45),Z7741,Z269⟩,⟨Z1349,Z5188,Z1349,Z1349⟩,⟨(R u112 Z2067 112),Z6808,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u63 63),(R Z7267 u10 10),(R (R (R Z3127 u53 53) u57 57) u63 63),(R (R (R Z3127 u53 53) u57 57) u63 63)⟩⟩,⟨⟨Z497,Z4470,Z497,Z497⟩,⟨Z1519,Z5450,Z1519,Z1519⟩,⟨(R u48 Z2255 48),(R Z6936 u77 77),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3399,(R Z7377 u116 116),Z3399,Z3399⟩⟩,⟨⟨Z714,Z4749,Z714,Z714⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6035 u10 10),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2474 112),Z7055,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3644,(R (R Z7525 u82 82) u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z151,Z4002,(R (R Z7655 u21 21) u85 85),Z151⟩,⟨(R (R Z1146 u82 82) u85 85),Z5018,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z1968,(R (R Z6719 u21 21) u85 85),Z1968,Z1968⟩,⟨(R u113 Z2921 113),(R (R (R Z7204 u10 10) u82 82) u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z297,Z4258,Z7774,Z297⟩,⟨Z1383,Z5237,Z1383,Z1383⟩,⟨(R Z2135 u107 107),(R (R Z6827 u21 21) u85 85),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨Z3184,(R (R (R Z7308 u21 21) u82 82) u85 85),Z3184,Z3184⟩⟩,⟨⟨Z522,(R Z4536 u45 45),Z522,Z522⟩,⟨(R u96 Z1557 96),Z5610,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2335,(R (R Z6972 u21 21) u85 85),Z2335,Z2335⟩,⟨Z3454,(R Z7413 u77 77),Z3454,Z3454⟩⟩,⟨⟨Z742,Z4861,Z742,Z742⟩,⟨Z1783,Z6150,Z1783,Z1783⟩,⟨(R u113 Z2519 113),(R (R Z7089 u82 82) u116 116),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3684,(R (R Z7556 u82 82) u116 116),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z183,Z4060,(R (R (R Z7675 u21 21) u85 85) u116 116),Z183⟩,⟨(R u32 Z1209 32),Z5058,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2001 u55 55),(R (R (R Z6752 u10 10) u21 21) u85 85),(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2985,(R (R Z7221 u10 10) u116 116),Z2985,Z2985⟩⟩,⟨⟨Z336,Z4322,Z7817,Z336⟩,⟨(R u32 Z1418 32),(R Z5287 u45 45),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2171,Z6883,Z2171,Z2171⟩,⟨(R (R u127 Z3260 127) u128 128),Z7327,(R (R u127 Z3260 127) u128 128),(R (R u127 Z3260 127) u128 128)⟩⟩,⟨⟨Z565,(R Z4602 u45 45),Z565,Z565⟩,⟨(R u96 Z1603 96),Z5761,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2376 112),(R Z6990 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3528,(R (R Z7435 u77 77) u89 89),Z3528,Z3528⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4927,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1853,(R (R Z6294 u77 77) u82 82),Z1853,Z1853⟩,⟨(R u51 Z2637 51),(R (R Z7115 u21 21) u85 85),(R u51 Z2637 51),(R u51 Z2637 51)⟩,⟨Z3759,(R Z7581 u89 89),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3854,(R Z7612 u116 116),(R u65 Z31 65)⟩,⟨Z993,Z4949,Z993,Z993⟩,⟨Z1912,(R (R Z6457 u21 21) u85 85),Z1912,Z1912⟩,⟨Z2770,(R Z7146 u116 116),Z2770,Z2770⟩⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z4126,(R (R Z7706 u89 89) u116 116),(R (R Z244 u77 77) u85 85)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5153,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2038 48),(R (R Z6787 u77 77) u116 116),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3077,(R (R Z7243 u10 10) u89 89),Z3077,Z3077⟩⟩,⟨⟨Z392,Z4414,Z392,Z392⟩,⟨Z1476,Z5378,Z1476,Z1476⟩,⟨Z2208,(R Z6910 u10 10),Z2208,Z2208⟩,⟨Z3352,(R Z7350 u89 89),Z3352,Z3352⟩⟩,⟨⟨(R Z639 u9 9),(R Z4702 u45 45),(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1652 96),Z5958,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2456 48),Z7034,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3615,(R (R (R (R Z7506 u21 21) u82 82) u85 85) u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3875,(R (R (R Z7642 u21 21) u85 85) u89 89),(R u1 Z89 1)⟩,⟨Z1107,(R Z4985 u107 107),Z1107,Z1107⟩,⟨Z1951,(R (R Z6485 u21 21) u85 85),Z1951,Z1951⟩,⟨(R u127 (R u119 Z2822 119) 127),(R Z7178 u10 10),(R u127 (R u119 Z2822 119) 127),(R u127 (R u119 Z2822 119) 127)⟩⟩,⟨⟨Z281,Z4194,Z7747,Z281⟩,⟨(R (R Z1357 u82 82) u89 89),Z5196,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨(R u112 Z2074 112),(R Z6812 u116 116),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u127 Z3133 127),(R (R Z7278 u10 10) u116 116),(R u127 Z3133 127),(R u127 Z3133 127)⟩⟩,⟨⟨Z504,Z4486,Z504,Z504⟩,⟨(R u32 Z1523 32),Z5511,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2279 112),(R Z6949 u82 82),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3433,(R Z7386 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R Z719 u77 77),(R Z4763 u45 45),(R Z719 u77 77),(R Z719 u77 77)⟩,⟨Z1749,(R (R Z6055 u21 21) u85 85),Z1749,Z1749⟩,⟨(R u112 Z2480 112),(R Z7069 u77 77),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3658,(R Z7532 u82 82),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z158,Z4014,(R (R Z7660 u21 21) u85 85),Z158⟩,⟨(R (R Z1172 u21 21) u55 55),(R Z5031 u45 45),(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨Z1972,Z6726,Z1972,Z1972⟩,⟨(R u113 Z2933 113),(R (R Z7208 u10 10) u82 82),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z308,Z4274,(R Z7782 u116 116),Z308⟩,⟨Z1396,Z5258,Z1396,Z1396⟩,⟨Z2141,(R (R Z6833 u89 89) u116 116),Z2141,Z2141⟩,⟨Z3193,(R Z7313 u82 82),Z3193,Z3193⟩⟩,⟨⟨Z532,Z4558,Z532,Z532⟩,⟨(R u96 Z1561 96),Z5665,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R Z2344 u77 77),(R (R (R Z6976 u21 21) u85 85) u116 116),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3460,(R Z7421 u77 77),Z3460,Z3460⟩⟩,⟨⟨(R Z771 u77 77),Z4899,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R (R (R Z1817 u67 67) u107 107) u115 115),(R Z6183 u10 10),(R (R (R Z1817 u67 67) u107 107) u115 115),(R (R (R Z1817 u67 67) u107 107) u115 115)⟩,⟨(R u113 Z2556 113),Z7097,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3703,(R (R (R Z7567 u21 21) u85 85) u89 89),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z187,Z4070,(R (R Z7680 u21 21) u85 85),Z187⟩,⟨(R u32 Z1216 32),Z5074,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2007,(R (R Z6758 u10 10) u116 116),Z2007,Z2007⟩,⟨Z2991,(R Z7226 u10 10),Z2991,Z2991⟩⟩,⟨⟨(R Z347 u67 67),Z4338,Z7825,(R Z347 u67 67)⟩,⟨(R u32 Z1426 32),(R Z5304 u45 45),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2178,(R Z6887 u82 82),Z2178,Z2178⟩,⟨Z3317,(R (R (R Z7332 u21 21) u85 85) u89 89),Z3317,Z3317⟩⟩,⟨⟨(R Z591 u10 10),Z4622,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u127 (R u96 Z1607 96) 127),Z5771,(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨(R u112 Z2386 112),Z6998,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3536,(R Z7458 u77 77),Z3536,Z3536⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R Z4931 u107 107),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1866,(R Z6314 u77 77),Z1866,Z1866⟩,⟨Z2647,(R Z7120 u89 89),Z2647,Z2647⟩,⟨Z3763,(R Z7586 u89 89),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3861,(R Z7621 u116 116),(R u1 Z36 1)⟩,⟨Z1010,Z4962,Z1010,Z1010⟩,⟨Z1922,(R (R Z6462 u21 21) u85 85),Z1922,Z1922⟩,⟨Z2775,Z7151,Z2775,Z2775⟩⟩,⟨⟨Z256,Z4142,(R Z7716 u89 89),Z256⟩,⟨Z1309,Z5168,Z1309,Z1309⟩,⟨(R u48 Z2045 48),(R Z6796 u82 82),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3088,(R (R Z7251 u10 10) u116 116),Z3088,Z3088⟩⟩,⟨⟨(R u65 Z434 65),Z4434,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1485,Z5394,Z1485,Z1485⟩,⟨Z2214,(R (R Z6920 u21 21) u85 85),Z2214,Z2214⟩,⟨Z3375,Z7355,Z3375,Z3375⟩⟩,⟨⟨Z671,Z4733,Z671,Z671⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5974 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2460 48),(R (R (R Z7041 u10 10) u21 21) u85 85),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3619,(R (R (R Z7511 u21 21) u82 82) u85 85),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3879,(R (R (R Z7646 u21 21) u85 85) u116 116),(R u1 Z99 1)⟩,⟨(R Z1116 u21 21),(R Z4997 u45 45),(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1956,(R (R Z6491 u21 21) u85 85),Z1956,Z1956⟩,⟨(R u119 (R Z2836 u115 115) 119),(R (R Z7182 u10 10) u116 116),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z287,Z4212,(R Z7756 u116 116),Z287⟩,⟨Z1363,Z5201,Z1363,Z1363⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z6818 u21 21) u85 85) u89 89),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u127 Z3147 127),(R Z7291 u10 10),(R u127 Z3147 127),(R u127 Z3147 127)⟩⟩,⟨⟨Z509,Z4502,Z509,Z509⟩,⟨(R u32 Z1533 32),Z5544,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2286 112),(R Z6960 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3439,(R (R (R (R Z7399 u21 21) u77 77) u82 82) u85 85),Z3439,Z3439⟩⟩,⟨⟨Z724,(R Z4779 u45 45),Z724,Z724⟩,⟨Z1762,(R Z6114 u82 82),Z1762,Z1762⟩,⟨(R (R u112 Z2487 112) u128 128),(R Z7074 u77 77),(R (R u112 Z2487 112) u128 128),(R (R u112 Z2487 112) u128 128)⟩,⟨Z3665,(R Z7539 u82 82),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z162,(R Z4030 u45 45),(R (R Z7665 u21 21) u85 85),Z162⟩,⟨(R u119 Z1184 119),(R Z5036 u107 107),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1976,(R (R Z6736 u21 21) u85 85),Z1976,Z1976⟩,⟨Z2959,(R (R Z7213 u10 10) u82 82),Z2959,Z2959⟩⟩,⟨⟨Z320,Z4286,(R Z7797 u116 116),Z320⟩,⟨Z1406,Z5269,Z1406,Z1406⟩,⟨(R Z2162 u10 10),(R Z6842 u116 116),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z3208 u128 128),(R Z7319 u82 82),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z541,(R Z4570 u45 45),Z541,Z541⟩,⟨(R u32 Z1575 32),(R Z5712 u45 45),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2348,(R (R Z6981 u21 21) u85 85),Z2348,Z2348⟩,⟨Z3488,(R (R (R Z7425 u21 21) u77 77) u85 85),Z3488,Z3488⟩⟩,⟨⟨Z777,Z4914,Z777,Z777⟩,⟨Z1828,(R Z6202 u10 10),Z1828,Z1828⟩,⟨(R u51 (R u49 Z2579 49) 51),Z7106,(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩,⟨Z3710,(R (R Z7571 u21 21) u85 85),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4082,(R (R Z7687 u21 21) u85 85),(R Z191 u67 67)⟩,⟨(R u96 Z1229 96),(R Z5082 u107 107),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2014,Z6766,Z2014,Z2014⟩,⟨Z2996,(R (R (R Z7230 u10 10) u21 21) u85 85),Z2996,Z2996⟩⟩,⟨⟨(R Z352 u67 67),Z4354,(R Z7835 u116 116),(R Z352 u67 67)⟩,⟨(R u96 Z1440 96),Z5342,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2182,Z6892,Z2182,Z2182⟩,⟨Z3323,(R (R Z7336 u21 21) u85 85),Z3323,Z3323⟩⟩,⟨⟨Z600,Z4638,Z600,Z600⟩,⟨(R u32 Z1633 32),Z5784,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2390 112),Z7002,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3555,(R (R Z7476 u77 77) u116 116),Z3555,Z3555⟩⟩,⟨⟨Z941,Z4935,Z941,Z941⟩,⟨(R Z1870 u116 116),(R Z6351 u82 82),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u113 Z2713 113),(R Z7126 u89 89),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3816,(R Z7591 u116 116),Z3816,Z3816⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33246 ok33246)
