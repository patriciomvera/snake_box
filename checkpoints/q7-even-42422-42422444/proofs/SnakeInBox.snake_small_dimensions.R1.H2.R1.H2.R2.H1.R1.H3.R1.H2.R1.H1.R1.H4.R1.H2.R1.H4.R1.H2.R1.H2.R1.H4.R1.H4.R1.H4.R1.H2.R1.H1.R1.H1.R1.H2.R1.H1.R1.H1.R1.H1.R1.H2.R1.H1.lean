import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s18691 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 129757942218856) (lf 548869) (lf 548869)) (lf 135802102669463) (lf 8523604055) (lf 3309929)) (node (lf 14295474329) (lf 12819292335) (lf 1957999) (lf 9150269686876188377104)) (node (lf 319523) (lf 59929625468941) (lf 140204713140411) (lf 91268860657676)) (node (lf 11142328850567594819598) (lf 52232641372183) (lf 3490079) (lf 135250265948186))) (node (node (node (lf 110512261177481) (lf 108863597101106) (lf 110512261177481) (lf 110512261177481)) (lf 3825639449) (lf 1827025) (lf 3309943)) (node (lf 100615985504407) (lf 680003) (lf 62129722695761) (lf 8043618181331607306286)) (node (lf 1324087980348203042) (lf 1071978771065200838) (lf 69827243729007) (lf 127552744914956)) (node (lf 11879702673) (lf 135804653068439) (lf 3195187) (lf 129753378816036))) (node (node (node (lf 10537279629) (lf 115462009143366) (lf 10537279629) (lf 10537279629)) (lf 103916399648923) (lf 2007205) (lf 900799095143686160)) (node (lf 12416393353) (lf 118211393167559) (lf 16712114357) (lf 7231862342004387381256)) (node (lf 101716168335525) (lf 50033618231379) (lf 3227907) (lf 137448483930126)) (node (lf 12483739827) (lf 16711885013) (lf 3162439) (lf 134151559610406))) (node (node (node (lf 13892968591) (lf 135255500439656) (lf 13892968591) (lf 13892968591)) (lf 16980091067) (lf 7449976939) (lf 1135006070465912884)) (node (lf 10537361549) (lf 128106595147973) (lf 66528440393833) (lf 8560172030501967134728)) (node (lf 130304007577765) (lf 119311307530437) (lf 3211535) (lf 97866601611286)) (node (lf 16443187381) (lf 1126021967399051418) (lf 3318163) (lf 134153572876356)))) (node (node (node (node (lf 4630585349) (lf 135255768875116) (lf 4630585349) (lf 4630585349)) (lf 135801968418983) (lf 14967070927) (lf 3244397)) (node (lf 14228357272) (lf 17114325167) (lf 13503584177088541573166) (lf 7895963155152276619294)) (node (lf 29139809902597) (lf 1062970472298815628) (lf 139654890217658) (lf 1146892)) (node (lf 105015105872015) (lf 119311441748119) (lf 3260709) (lf 97867541135396))) (node (node (node (lf 109962438246537) (lf 134152364916786) (lf 109962438246537) (lf 109962438246537)) (lf 12416639145) (lf 122060556402896) (lf 3506553)) (node (lf 117658348617879) (lf 11953832472922519257092) (lf 132507191877809) (lf 8855419042361449857082)) (node (lf 12215189671) (lf 1071978770998018190) (lf 140204578824415) (lf 90169483231246)) (node (lf 16174686381) (lf 9076798002144061571222) (lf 3391803) (lf 127554489745446))) (node (node (node (lf 112710479126669) (lf 134153707094086) (lf 112710479126669) (lf 112710479126669)) (lf 138001528610995) (lf 66528037642313) (lf 1080943082922860560)) (node (lf 50031738740763) (lf 14362984647) (lf 66528440148023) (lf 107761266884616)) (node (lf 128104984289447) (lf 120410953392339) (lf 3318163) (lf 91269531746326)) (node (lf 33538661834789) (lf 16711884953) (lf 3293511) (lf 108863597101106))) (node (node (node (lf 10035389090457605734408) (lf 135255768875116) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 12684992669) (lf 1941613) (lf 1135017065582231619)) (node (lf 14832607389) (lf 128107668906183) (lf 1121531563521933528) (lf 8560181037701221892104)) (node (lf 130304812884109) (lf 14832804051) (lf 3211543) (lf 129752439291926)) (node (lf 1499191) (lf 6241820701) (lf 3490145) (lf 127556637229126)))) (node (node (node (node (lf 9592613182895642705925) (lf 137455329034356) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 135801968320663) (lf 17114587351) (lf 3482023)) (node (lf 1237015) (lf 1564857) (lf 140203773255855) (lf 7896017198347805163550)) (node (lf 10773132750418740527108) (lf 52232104501263) (lf 2072701) (lf 97865930522636)) (node (lf 1071953480082833550) (lf 122609976631495) (lf 3227943) (lf 129753378816036))) (node (node (node (lf 1269901) (lf 108864805060676) (lf 1269901) (lf 1269901)) (lf 12416622745) (lf 1941737) (lf 3277179)) (node (lf 1253401) (lf 13758963909) (lf 1085497268139327664) (lf 7231754255613330292744)) (node (lf 31338833174565) (lf 14027448525) (lf 1148555360443678942) (lf 1163278)) (node (lf 1466419) (lf 5973401685) (lf 3440961) (lf 135251071254566))) (node (node (node (lf 43433863553039) (lf 129756465823826) (lf 43433863553039) (lf 43433863553039)) (lf 1126004373065261210) (lf 1621361844068098088) (lf 1134990677303123992)) (node (lf 1270064576834289691) (lf 57729259987013) (lf 1684415537855774774) (lf 134149546344456)) (node (lf 97318121808009) (lf 14631485651) (lf 3449251) (lf 108861718052886)) (node (lf 12416622771) (lf 67626072694811) (lf 3195219) (lf 130853829984306))) (node (node (node (lf 97316510998665) (lf 137454926381166) (lf 97316510998665) (lf 97316510998665)) (lf 4228341791) (lf 59930564993069) (lf 1135020364117164099)) (node (lf 10551960982613777367054) (lf 119310502109321) (lf 1121530463204868280) (lf 130851011411976)) (node (lf 1062952877965025420) (lf 14564368581) (lf 3408153) (lf 137449020801046)) (node (lf 65424633258023) (lf 14832853149) (lf 3195235) (lf 137452242026566)))) (node (node (node (node (lf 40133852274697) (lf 8560172053591711318066) (lf 40133852274697) (lf 40133852274697)) (lf 9076653869361651826838) (lf 17114587295) (lf 3162487)) (node (lf 1252047977422454807) (lf 1515697) (lf 1144046262788145326) (lf 9297996769550045495326)) (node (lf 1368103) (lf 114912858267791) (lf 1139548161054703804) (lf 9002893890470824935436)) (node (lf 3288719401) (lf 118211661586583) (lf 3457321) (lf 107763145932836))) (node (node (node (lf 42333143965709) (lf 130855037943876) (lf 42333143965709) (lf 42333143965709)) (lf 16711622809) (lf 2007277) (lf 3506559)) (node (lf 10268893321) (lf 1630279) (lf 1675407239156768820) (lf 82472499068936)) (node (lf 57727112241161) (lf 14027432137) (lf 3162371) (lf 137448483930126)) (node (lf 102816619602099) (lf 14564384969) (lf 3195205) (lf 108862791794726))) (node (node (node (lf 10671497359) (lf 137453047332946) (lf 10671497359) (lf 10671497359)) (lf 4094124077) (lf 16712016073) (lf 1116987273641484332)) (node (lf 14698143899) (lf 57729259986953) (lf 139654621749430) (lf 7305712368694143107080)) (node (lf 8560118009301034107016) (lf 64327672045651) (lf 3211529) (lf 134150485868566)) (node (lf 134702859460787) (lf 138003676356819) (lf 3342675) (lf 115461874925636))) (node (node (lf 936845489248256140) (lf 12819325111) (lf 13429734148749316948012) (lf 1117024657037197379)) (node (lf 999903581552459926) (lf 8560262142083443753096) (lf 13946306041455445885018) (lf 82472767504396)) (node (lf 26941189316623) (lf 48934106488855) (lf 3195163) (lf 108861986488346)) (node (lf 101717107957911) (lf 16980353229) (lf 3342691) (lf 1949806))))) (node (node (node (node (node (lf 141841429446660) (lf 134155988795496) (lf 141841429446660) (lf 141841429446660)) (lf 105015642841255) (lf 6376054815) (lf 3342697)) (node (lf 14295670937) (lf 12819292319) (lf 69826572574827) (lf 7895918111459421437968)) (node (lf 417827) (lf 114912724033677) (lf 139105067032763) (lf 97865930522636)) (node (lf 97318524477583) (lf 65426780905495) (lf 3178789) (lf 7231925402294775332890))) (node (node (node (lf 110512261243017) (lf 8560181060790966075442) (lf 110512261243017) (lf 110512261243017)) (lf 8120639541) (lf 1810649) (lf 3342711)) (node (lf 118209782161559) (lf 1613893) (lf 132507192107241) (lf 9150404814656219037748)) (node (lf 100617059377319) (lf 999913480378695822) (lf 69827243728991) (lf 134149814779916)) (node (lf 16174686383) (lf 135804116066455) (lf 3277107) (lf 130852890460196))) (node (node (node (lf 11611021453) (lf 127556637229126) (lf 11611021453) (lf 11611021453)) (lf 138001394393267) (lf 1613989) (lf 918813493921603600)) (node (lf 14563877001) (lf 117661570236615) (lf 16980549813) (lf 90169080578056)) (node (lf 92919941079177) (lf 1522263958689046594) (lf 3252619) (lf 84672461881366)) (node (lf 1482805) (lf 14564368537) (lf 3211591) (lf 135251071254566))) (node (node (node (lf 113811198828687) (lf 137454523727976) (lf 113811198828687) (lf 113811198828687)) (lf 12685058221) (lf 8255283307) (lf 927841584031490102)) (node (lf 14832345243) (lf 110514274869385) (lf 66528306077785) (lf 9002893888271801679880)) (node (lf 130304007577741) (lf 14564368595) (lf 3244303) (lf 107762206408726)) (node (lf 12685058213) (lf 1126020867820241050) (lf 3408225) (lf 135253084520516)))) (node (node (node (node (lf 2483134469) (lf 137454792163436) (lf 2483134469) (lf 2483134469)) (lf 135801968418967) (lf 17114587355) (lf 3211631)) (node (lf 116560313417880) (lf 17114325151) (lf 13503521126143666798638) (lf 7895981169550786134046)) (node (lf 10773132750418941878306) (lf 1062970472097415308) (lf 1144052860663316666) (lf 127552744914956)) (node (lf 131404458746023) (lf 135804250415303) (lf 3309861) (lf 107763145932836))) (node (node (node (lf 109962438312073) (lf 135251876560946) (lf 109962438312073) (lf 109962438312073)) (lf 12416639129) (lf 876611) (lf 3187075)) (node (lf 117659959230615) (lf 11953868501719538221060) (lf 1085498367919587536) (lf 6051162634893771505672)) (node (lf 12215238823) (lf 1712209) (lf 140204578824383) (lf 91268994875406)) (node (lf 11879653521) (lf 9076770979996205891734) (lf 3350935) (lf 129753513033766))) (node (node (node (lf 918828892453732493) (lf 135253218738246) (lf 918828892453732493) (lf 918828892453732493)) (lf 138001528610971) (lf 62129453998121) (lf 1116971880478695440)) (node (lf 1270046982769180699) (lf 1646665) (lf 1684415537923154006) (lf 1114120)) (node (lf 101716168335497) (lf 119861130461395) (lf 3326211) (lf 91269531746326)) (node (lf 64325524299827) (lf 1794139) (lf 3342663) (lf 1458226))) (node (node (node (lf 79724190736521) (lf 137454792163436) (lf 79724190736521) (lf 79724190736521)) (lf 16980091053) (lf 62129722712141) (lf 1144024264971190339)) (node (lf 990895282651873420) (lf 119310502125705) (lf 1121531563521933496) (lf 8781541966586139164680)) (node (lf 846773498580074636) (lf 134704470319301) (lf 3277079) (lf 130851950936086)) (node (lf 31339772796951) (lf 14832853205) (lf 3514795) (lf 129755660517446)))) (node (node (node (node (lf 1122313) (lf 137455463252086) (lf 1122313) (lf 1122313)) (lf 9076653869361651925158) (lf 14967038111) (lf 3178869)) (node (lf 47830836387863) (lf 1564849) (lf 139654084813006) (lf 9150404802561591132190)) (node (lf 99517413531813) (lf 61028197523471) (lf 68727732084845) (lf 7305793435686459179020)) (node (lf 1071961176731410574) (lf 135804653068499) (lf 3260711) (lf 134151425392676))) (node (node (node (lf 1269903) (lf 115461874925636) (lf 1269903) (lf 1269903)) (lf 16711622837) (lf 2007273) (lf 3416479)) (node (lf 48929945346057) (lf 14295834821) (lf 2007157) (lf 76974940848136)) (node (lf 22542605918217) (lf 14027448521) (lf 1148555360443547838) (lf 115458251046926)) (node (lf 1378131176279400482) (lf 5973286937) (lf 3473729) (lf 137450094542886))) (node (node (node (lf 43433863667727) (lf 130855977467986) (lf 43433863667727) (lf 43433863667727)) (lf 1126003273486450842) (lf 1621357445551554600) (lf 1143997876692082712)) (node (lf 10671595675) (lf 40136939708425) (lf 136905775308983) (lf 135249057988616)) (node (lf 101716168319113) (lf 1744981) (lf 3514795) (lf 1228822)) (node (lf 134702591025331) (lf 12765696389844770185242) (lf 3227987) (lf 135251876560946))) (node (node (node (lf 114908697043081) (lf 135256305746036) (lf 114908697043081) (lf 114908697043081)) (lf 8523341883) (lf 62129722466349) (lf 1080980466318344259)) (node (lf 87421577519247) (lf 128107132035209) (lf 2056315) (lf 134149546344456)) (node (lf 1062952877763625100) (lf 14832804037) (lf 3424537) (lf 90170288537626)) (node (lf 65424633258007) (lf 14832804045) (lf 3228003) (lf 1720402)))) (node (node (node (node (lf 9740205152083120300036) (lf 8707746006181656166450) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 9076653868811560468630) (lf 1585318752055656528) (lf 3211639)) (node (lf 10256777044239291973655) (lf 104466222612656) (lf 139654017433774) (lf 7896134291938117009438)) (node (lf 30239724216359) (lf 131406606491847) (lf 1139548160517701820) (lf 9076680866765797359628)) (node (lf 3288719377) (lf 135804116164759) (lf 3457327) (lf 108862657576996))) (node (node (node (lf 24740957888517) (lf 134153572876356) (lf 24740957888517) (lf 24740957888517)) (lf 1531963) (lf 1941701) (lf 684626312694005776)) (node (lf 12416393367) (lf 1468216364308684866) (lf 1675405039931916340) (lf 7305586267904576503816)) (node (lf 57727112224777) (lf 16174948553) (lf 3187075) (lf 107761669537806)) (node (lf 102266796671155) (lf 16711885015) (lf 3260741) (lf 127554489745446))) (node (node (node (lf 11745239183) (lf 129757942218856) (lf 11745239183) (lf 11745239183)) (lf 12685107381) (lf 16712016041) (lf 1135001672419401772)) (node (lf 120409073901723) (lf 57729259970569) (lf 136356019486902) (lf 97865662087176)) (node (lf 1417261) (lf 64327135158341) (lf 3293449) (lf 135249997512726)) (node (lf 12148170917) (lf 122610245066907) (lf 3391829) (lf 127556503011396))) (node (node (lf 936845489248256136) (lf 12819325103) (lf 13429788191944845393964) (lf 1135039055815114819)) (node (lf 999903581552459918) (lf 1679437) (lf 13946297033705294348346) (lf 84671790792716)) (node (lf 34637770711055) (lf 65426781003847) (lf 3244315) (lf 1261594)) (node (lf 135802102669491) (lf 14832738461) (lf 3178857) (lf 1998964))))) (node (node (node (node (node (lf 872488965) (lf 135255500439656) (lf 872488965) (lf 872488965)) (lf 105015642841239) (lf 6375989279) (lf 3457387)) (node (lf 14295670941) (lf 17114325175) (lf 69826438324303) (lf 6862963493724590800912)) (node (lf 1351717) (lf 121509793800333) (lf 140204578660539) (lf 107761535320076)) (node (lf 131403519221927) (lf 119311441748167) (lf 3195173) (lf 91270471270436))) (node (node (node (lf 92369178460297) (lf 127555295051826) (lf 92369178460297) (lf 92369178460297)) (lf 8120639513) (lf 1810641) (lf 3424633)) (node (lf 118209782210711) (lf 46734143692805) (lf 132507192107217) (lf 9371783759039157452854)) (node (lf 100067236446375) (lf 1071971074416623758) (lf 14093884496544365527102) (lf 137448349712396)) (node (lf 11879686313) (lf 9076798002144061571270) (lf 3309875) (lf 107763280150566))) (node (node (node (lf 13758505101) (lf 129755660517446) (lf 13758505101) (lf 13758505101)) (lf 138001394393243) (lf 1099008067021340836) (lf 927820693310562320)) (node (lf 972878684850667656) (lf 13826064583) (lf 1135043461982617780) (lf 91268592222216)) (node (lf 128104447402149) (lf 1522266157712302146) (lf 3260675) (lf 90170020102166)) (node (lf 31339638579237) (lf 16711885001) (lf 3227975) (lf 137450094542886))) (node (node (node (lf 927837191354318991) (lf 130857722298476) (lf 927837191354318991) (lf 927837191354318991)) (lf 12685058205) (lf 8255299691) (lf 1144014369366499382)) (node (lf 12684861581) (lf 128107132035271) (lf 13872496543863466033208) (lf 9076680864566774104072)) (node (lf 103915460010125) (lf 121510330785989) (lf 3440913) (lf 108861718052886)) (node (lf 16443220149) (lf 1126021967331868826) (lf 3440993) (lf 137452107808836)))) (node (node (node (node (lf 4630618117) (lf 135255903092846) (lf 4630618117) (lf 4630618117)) (lf 105015642742935) (lf 14967070879) (lf 3244399)) (node (lf 14228553880) (lf 1441185969646010416) (lf 13503584176538449985582) (lf 6715398556030482104350)) (node (lf 10773096719422698307588) (lf 1695823) (lf 138555311210682) (lf 134149814779916)) (node (lf 131403384938639) (lf 119311441649815) (lf 3326245) (lf 108862657576996))) (node (node (node (lf 900812294652559497) (lf 137450899849266) (lf 900812294652559497) (lf 900812294652559497)) (lf 16711622839) (lf 876579) (lf 3219847)) (node (lf 963870386419859607) (lf 11953868503918561476612) (lf 1085498367919390896) (lf 76974940848136)) (node (lf 1384489) (lf 5436448841) (lf 140204310388959) (lf 91268994875406)) (node (lf 16174686377) (lf 9076798002144061472918) (lf 3375425) (lf 130853024677926))) (node (node (node (lf 1171471) (lf 137452242026566) (lf 1171471) (lf 1171471)) (lf 138001260109979) (lf 66527500509225) (lf 1134986279256612880)) (node (lf 1270064574955225115) (lf 44535120453701) (lf 1684415537923153974) (lf 127552476479496)) (node (lf 128105521160359) (lf 14363033811) (lf 3350935) (lf 97866601611286)) (node (lf 64324987412517) (lf 51133398278171) (lf 3457359) (lf 127555295051826))) (node (node (node (lf 114908697059465) (lf 134156391448686) (lf 114908697059465) (lf 114908697059465)) (lf 16980091037) (lf 68726792478797) (lf 1117004865827602499)) (node (lf 1302559) (lf 128106595147913) (lf 1121531563521802424) (lf 9076689871766028861448)) (node (lf 1062952877965025444) (lf 14295916741) (lf 3293463) (lf 134150485868566)) (node (lf 34638307680295) (lf 14832853197) (lf 3539297) (lf 134153707094086)))) (node (node (node (node (lf 40133852209157) (lf 7305793456577180106802) (lf 40133852209157) (lf 40133852209157)) (lf 9076653869361651925142) (lf 17114587343) (lf 3277173)) (node (lf 47832447049751) (lf 1548473) (lf 139654084812974) (lf 8043618172535514284062)) (node (lf 12148088997) (lf 12322920488879407095878) (lf 139105067180221) (lf 107761535320076)) (node (lf 1071961176664227982) (lf 122609976631447) (lf 3309863) (lf 137449960325156))) (node (node (node (lf 10335928460) (lf 127556503011396) (lf 10335928460) (lf 10335928460)) (lf 12416524441) (lf 1908933) (lf 3359103)) (node (lf 1261056277933662230) (lf 14295867589) (lf 66528305913909) (lf 9076428662987640897544)) (node (lf 57727112241189) (lf 16174948559) (lf 1148555359906676926) (lf 127552879132686)) (node (lf 1378133375302656034) (lf 8120901657) (lf 3522881) (lf 97867675353126))) (node (node (node (lf 1216014782356914191) (lf 134154512400466) (lf 1216014782356914191) (lf 1216014782356914191)) (lf 1126004372998078618) (lf 1621361843598065704) (lf 819741998096760862)) (node (lf 14698127515) (lf 57729796874311) (lf 140204310192311) (lf 137448081276936)) (node (lf 128104984289417) (lf 48933972369477) (lf 3547567) (lf 127553416003606)) (node (lf 103915996995749) (lf 138003542139091) (lf 3277139) (lf 108864805060676))) (node (node (node (lf 792713258540826760) (lf 137455329034356) (lf 792713258540826760) (lf 792713258540826760)) (lf 8523341879) (lf 68726792233005) (lf 1135023662652096579)) (node (lf 855771350710796430) (lf 8560262142083443769540) (lf 69827377979451) (lf 135249057988616)) (node (lf 8707709976289488437388) (lf 16443482325) (lf 3490073) (lf 91269800181786)) (node (lf 65424633159703) (lf 16980353237) (lf 3260771) (lf 1900648)))) (node (node (node (node (lf 9740205152083657170948) (lf 9002893911361545863218) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 3825655833) (lf 1827037) (lf 3252619)) (node (lf 1252047979033067543) (lf 565315) (lf 1974385) (lf 7527109346167288709164)) (node (lf 1324083581899038754) (lf 122609439662223) (lf 1139544861982818492) (lf 108861046964236)) (node (lf 11879702701) (lf 135804653068487) (lf 3506479) (lf 115459727441956))) (node (node (node (lf 9887797121270329483268) (lf 135253084520516) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 67623924949019) (lf 1941669) (lf 711647910458277904)) (node (lf 14563877015) (lf 1468220762355195970) (lf 1675407238955171892) (lf 82472499068936)) (node (lf 89464347826477860678565896) (lf 14027399313) (lf 3195139) (lf 130851414065166)) (node (lf 12215287987) (lf 14564384921) (lf 3293509) (lf 129753513033766))) (node (node (node (lf 13892722831) (lf 130857453863016) (lf 13892722831) (lf 13892722831)) (lf 12685107373) (lf 132506789159081) (lf 819750794189783086)) (node (lf 981886983952629915) (lf 114912455614661) (lf 139654554370230) (lf 8560090965708674318344)) (node (lf 59926403915789) (lf 12544200349672429731908) (lf 3178765) (lf 137449020801046)) (node (lf 16443154611) (lf 138003407855771) (lf 3490133) (lf 129755526299716))) (node (node (lf 936845489248239752) (lf 12819325087) (lf 16980484269) (lf 1144046255204073539)) (node (lf 999903581552427150) (lf 59929625468997) (lf 13946306040904549089338) (lf 90169349013516)) (node (lf 61026049777679) (lf 47834326425623) (lf 3277083) (lf 127553684439066)) (node (lf 101717107859607) (lf 16980353181) (lf 3211625) (lf 2015350))))) (node (node (node (node (node (lf 2483101701) (lf 134156257230956) (lf 2483101701) (lf 2483101701)) (lf 100617327796375) (lf 14967070935) (lf 3178861)) (node (lf 12080873624) (lf 12819226783) (lf 61030076637231) (lf 6862963500321660567580)) (node (lf 24741763391493) (lf 1062963875027648652) (lf 139654890217690) (lf 108861046964236)) (node (lf 131403519221903) (lf 135804250415315) (lf 3227941) (lf 91270471270436))) (node (node (node (lf 109961364504713) (lf 130853829984306) (lf 109961364504713) (lf 109961364504713)) (lf 12416639157) (lf 1777873) (lf 3449251)) (node (lf 100066162573463) (lf 11953868503918762827842) (lf 132507192107185) (lf 9150503894947532996662)) (node (lf 11678318759) (lf 1071978771065200782) (lf 140204578889967) (lf 82472901722126)) (node (lf 11879686289) (lf 8191327264458147414166) (lf 3326259) (lf 1359910))) (node (node (node (lf 11611119757) (lf 130855172161606) (lf 11611119757) (lf 11611119757)) (lf 105015911276699) (lf 1908841) (lf 954842291477438480)) (node (lf 1269787) (lf 14362935495) (lf 2023543) (lf 91268592222216)) (node (lf 97318121824393) (lf 1522266157846519874) (lf 3293443) (lf 90170020102166)) (node (lf 64325255864371) (lf 14564270233) (lf 3260743) (lf 107764085456946))) (node (node (node (lf 9346855575561) (lf 134156257230956) (lf 9346855575561) (lf 9346855575561)) (lf 16980091061) (lf 1630370142700273771) (lf 954873077803057219)) (node (lf 14832345229) (lf 114912455614601) (lf 136905775554793) (lf 108860778528776)) (node (lf 130304812884133) (lf 134705007206611) (lf 3162391) (lf 127553416003606)) (node (lf 9002857885867424759972) (lf 1810525) (lf 3473761) (lf 1622086)))) (node (node (node (node (lf 4630814725) (lf 135256305746036) (lf 4630814725) (lf 4630814725)) (lf 135802505322663) (lf 14967038159) (lf 3285391)) (node (lf 14228553884) (lf 1564861) (lf 132507191861423) (lf 7895990176750040891422)) (node (lf 10773132748219717271556) (lf 44535523106831) (lf 139654822838458) (lf 7231925394598193938444)) (node (lf 855780697969049742) (lf 135804250415255) (lf 3211559) (lf 1343524))) (node (node (node (lf 1171597) (lf 8781695112063214223410) (lf 1171597) (lf 1171597)) (lf 12416622761) (lf 194620672196642) (lf 3244411)) (node (lf 117659959279767) (lf 117111747322053) (lf 1085498367650955440) (lf 6567671468958578475016)) (node (lf 26940786663461) (lf 7583965201) (lf 140204310388927) (lf 107761669537806)) (node (lf 16174686353) (lf 9076798001593970114710) (lf 3408193) (lf 134151559610406))) (node (node (node (lf 43432789811215) (lf 127557442535506) (lf 43432789811215) (lf 43432789811215)) (lf 855787295844221082) (lf 1621361844068098120) (lf 1143993478645571600)) (node (lf 1270064576834273307) (lf 48933166964805) (lf 1684412239320891446) (lf 130851011411976)) (node (lf 128104447402121) (lf 14631469267) (lf 3391749) (lf 107762206408726)) (node (lf 101716973740197) (lf 52232909905947) (lf 3162451) (lf 129754318340146))) (node (node (node (lf 114910844559503) (lf 135255903092846) (lf 114910844559503) (lf 114910844559503)) (lf 4228341807) (lf 68726792478765) (lf 1135019264605519939)) (node (lf 17044242358287) (lf 114912455598217) (lf 1121531562716496056) (lf 127552476479496)) (node (lf 1062946280693858444) (lf 16443416787) (lf 3326231) (lf 135249997512726)) (node (lf 30239992635415) (lf 16980353243) (lf 3162467) (lf 135253218738246)))) (node (node (node (node (lf 22541666230281) (lf 107764085456946) (lf 22541666230281) (lf 22541666230281)) (lf 9076626847213796245654) (lf 14966972575) (lf 3309941)) (node (lf 1252030385236410391) (lf 1548465) (lf 131957436039342) (lf 9150422816960100646942)) (node (lf 98967590600869) (lf 131405666967751) (lf 1139548161054703836) (lf 8560172032700990390284)) (node (lf 3288719405) (lf 135804116164807) (lf 3326247) (lf 97867541135396))) (node (node (node (lf 1155085) (lf 129755526299716) (lf 1155085) (lf 1155085)) (lf 16711622825) (lf 1908901) (lf 3383707)) (node (lf 1261056277933662216) (lf 116561924391109) (lf 1675407239156768852) (lf 78074452492296)) (node (lf 57727649128487) (lf 14027448465) (lf 1148553160883421374) (lf 134149948997646)) (node (lf 1378133375436873762) (lf 14564384981) (lf 3178821) (lf 107763280150566))) (node (node (node (lf 1216014783430770703) (lf 135254024044626) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 4094124085) (lf 16175145129) (lf 1134999473396146216)) (node (lf 12550660251) (lf 57730333745223) (lf 139654621749462) (lf 7231925392399170682888)) (node (lf 8560118009301034123428) (lf 51132995625029) (lf 3178761) (lf 129752439291926)) (node (lf 12685058227) (lf 121510733439131) (lf 3293523) (lf 1605700))) (node (node (node (lf 936828446616682632) (lf 137455463252086) (lf 936828446616682632) (lf 936828446616682632)) (lf 4228243487) (lf 13429788193594314407980) (lf 1135026961187029059)) (node (lf 999886538786652302) (lf 8560262142083443769480) (lf 69827243630683) (lf 82472767504396)) (node (lf 1433647) (lf 1761367) (lf 3522841) (lf 107762474844186)) (node (lf 101717107957927) (lf 14832803997) (lf 3309923) (lf 1933420)))) (node (node (node (node (lf 110511187435657) (lf 9224254840246463135794) (lf 110511187435657) (lf 110511187435657)) (lf 3825639465) (lf 1827033) (lf 3277175)) (node (lf 1252047979033116695) (lf 581699) (lf 62129856946281) (lf 9150404811357684154414)) (node (lf 1324087979945549858) (lf 131405532684431) (lf 2089087) (lf 115458116829196)) (node (lf 11879702697) (lf 122609976533143) (lf 3162419) (lf 127554355527716))) (node (node (node (lf 9887797121271134789636) (lf 137452107808836) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11585104751533025091610) (lf 2007237) (lf 819734301515366416)) (node (lf 119307280507017) (lf 1468220762757849154) (lf 16712114389) (lf 90169080578056)) (node (lf 97318121824421) (lf 1728595) (lf 3219847) (lf 135249460641806)) (node (lf 12483723443) (lf 14564368585) (lf 3342661) (lf 130853024677926))) (node (node (node (lf 13892837519) (lf 134155988795496) (lf 13892837519) (lf 13892837519)) (lf 12685107357) (lf 1117024664621220008) (lf 1080962874132160564)) (node (lf 1286173) (lf 119310502125765) (lf 2039929) (lf 107761266884616)) (node (lf 97318390243469) (lf 12544308438262711230532) (lf 3244301) (lf 7231925400095752077334)) (node (lf 12416622757) (lf 999920078253867162) (lf 3391835) (lf 130855037943876))) (node (node (lf 12147990681) (lf 17114325179) (lf 1135039063399170220) (lf 1135043453861691459)) (node (lf 303139) (lf 59928551661581) (lf 140204713140443) (lf 7231862344203410636812)) (node (lf 11142328850567662002190) (lf 65426781003799) (lf 3293467) (lf 129752707727386)) (node (lf 135802102669479) (lf 6376087631) (lf 3260777) (lf 2048122))))))
set_option maxRecDepth 524288 in
private def p18691 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x259e1b6834d069e0adc1c282dd12c525961e5837706a1258e1ea83d908512586286851d051e14da4afc6070ac925761fa850c86d70dac1a6495b8a760aa24acc5c9057d255e0a681fd025125562e482bc8b5f16bc2854953893e114a4a8c185129f0524093494d83e625224a5c2dd0589248e09989228bd7001c2a445cd8bd618822d9c5cd0b6517be2f782bc8b5f0f2c1a345a98b5216ba4a4c1cd0365251e14a816c928b133c226811e8bd30b4415e427584ea17a42924943817200aa4a0c2d9057924fe0f4812d025124f60a18116927717ac2174939857a24de4548342926b02742b58544926700242a449318b4a06ca125c243037d0916122824b053514a62948492925f061409f8126925b070c08b492b85a60af2493c335124d24a628f849a924f06b425849258276248e003810c913707a4095489186ee0c341644639831a049a319c177113518b6135851c8c570d0c44f81b28abf0c34162403d80ce00142a0855f007918760d9889102211856103812a8c27002c08646118be2183e30d84ce8c130d6c1a14605817202222f4c5e90c7117f62cd828c8bf709340df45eb8bae0d0a2f0c53d11020af22d5c4d1068e147c1e5850e854f0a7415342ad853a0ab2155c29d05550aa614e82a8821b03fc08642bd853e0af2088c0ff0221043e07f810e8b0317ac2c040038b56000a2d3c5ab0b4d15be2d5856e8aff17842bf456d8bc215b22adc5e10ab5119e30884668b9b18442e6459b8c22166a008c6330021177e31985de8b5318cc2d445f78c1e18522bec60f0af917b630e86088abf18742af45e78c5a17f22acc62d0ab1179631586128bc718ac2fd44678c0a119a217c5f7085d106e2f6841a8b67179c20d454f8bca106a2a5c5e308350a362d9828c8023153c00840038a96000a29ec53d00050d0e1508342868f0a841a341b5820606d208fc101023d0476080811c857f0a7c15f48e384ba05c244dc49d061a125a2dac28d0836238c2da45ad8b5a0a3243ec31f05911836080889a8653118c3fb4325885e21f4306419586521084192419183220a4c0ca448d88ca12322cbc29f0b2d248644085848b2f04042cb41b7820607a40db48a18206228227ec4650a4213f2085c103039a042a48fc4e1099d2476267891b8b8e187e307861e8c63183c318468380a2014c3414919820606da15dc29f0575245e48a85c4915f0a7c457887891670a7c4598878922b1874306462f90f616e227ec4fd0a87150c317488d82062232456c29f020222b2090c1210a8f000c2a385949207040c481469d885e000c2a385f68d0f0a7c15f85c38006170c316853c8beb17d41a346858b1e047a246c5210919182e316860a8bf317e421740398d3a1a1c01c8684916b040445a488b83b6023a2b1c0ef00ae000c44585629227069c03c4911881614da060c0c10119081610281c104fa029a487c33907da10a2486c33d00f122c620e84210611032e00188b10195242e1b7834e8b2f165c08f462785c600a22eec2e3004d166630885988ae7189c2b945b18b620a322a9c5530bb9242611284e5016e18a42bac5eb0ae9241e26889058b42186e316861a920708f444645458a8a000a443c0b90155220e07f88868bdf220c21745658bde10ba2a8c44302b101a603485650aa215cc05b4901911217022dec58b0aef17842de45558aaa15da2dbc42f0b6e18ac2f748ff849a070247ec3470bab000c2ea860f0a89155e3158556915b163c09045978b2e22b415e462587320b2206bc27d01ae03ea2d8c6250b61238620d88e106bd23ee140819f0246063a47cc25f11ef09e414d4171833a05c247ac40f05820c8a46ac19d11a923ce204842891e3101c21448ef867612c2476c391059123ae24f848a91d3059414d48e7856e10ec18446378c6e0a32472c11302b1238e2aa85ec8c4b154431248e18bc6176e31985da8bd3154c2f4841a91bf107c19146378b5a18d631b86348af315e42b4c62d0ad1237613c827b025515ee30e857a91b708f43e348d9887a05c246bc2490406070246ac2630535234e1fc851c91a309e412748c5810e231404748cf83b606fa466c3c70189232e13e80f49193015c463c8c10b8923161e180c49187015c2c888c18c3a158a45fc52709b922f61b6834e9177187431748b98012001c3c788b788861f5a303c62b0c0d22d62c7811c8be317c421745af8b5e0a322b5c60f0ad522ce45582ba8b9317842e445418a82000a458c88b0af5152600185478a92151a2a6c54d0b2d22be2cb82bf115b15342e545618c5a158229fc1010a7e0482455c5c90bc21652454c5c30c5a1742453c2ad0a7716dc29d85398a72000a44ac101112916362a6858c868b0a841a245cf9112173a442c003110a044244ec1011139175e2f085d68beb17d421748a5885e0d142fac5f51147183c2ea458f885e163c31685f091430a841a381b7113f175c2f085a4913b05f4090489b826a047a44cc10103e22236217888d036d14fe2c7853f0b4206da44bc87b0b4122560f881b6912717d421748918b3e160e3158582911f223c446842e911f07340da455d8c561572446c5f50b47183c2d1488b8c3a1502444c62b0b6d221e0878003110b160c3158538910717c4440c62d0b85150e2a185f38be610ba43fc39906a121f630e85f290f718b42c74879820204820d9c1030365) (ReplayFast.packedGroup 6 0x4d416885bc95530ddc0f484df09b5228611e83d11141227e11e83d1113d2a9e06288cd077a0b0a533c00914cd27c608189f094e3118453846118206184249dc2a11275272623289c892b70a744ad48fd820623f2531c27914c5223e07f888e8c6b118431a4aa58206000a4f3c14313cd16de00785b68bd703fc2f54a7f853e29fa46cc22911b10d2620383488a6b09fc29a4a73851629ca530c29f14c1280e11c8a0289db0eec27644c989921152551c35b154326241bd8936953f002416d82aa915f0b4424643e5862605f445743e387ca10741f14a9d830a04aa06bc0b9110e035c053491587060af22c8c9150b212a6e108812a9533082c0de45358a0a102c29a4a9787460b1a54ac897023d2a4e2f284bc92bf14dc285493f89c224fa305c52109a1122630584888aeb118c4af40b58aea02d2548c209037a082429384d9046604a426082090a4e136445f83bb08b613c2547c22704312a3653f85cb05752a2e4768428951309040df4a8785f20cec19c847e949f29ec5274a85880e0e9a541c57b019917be14f82d10bdd2a061f880ea94ff04040014a7d8422208a53dc2c706660b22237c46f0979025e077809683ab07540df4a798bce161253bc2e3058d28be0048a2e94eb0d4c0474a73883214ca2dbc29d0b6d29c62f9891511d5229615088a48c2705743094a6f8a4e124a4dac461136929b60e1808692bf144c4af497792ee2462535c2430a1129a60a58a530059296e1178a5a94cf0b6c27082ab130e11524fcc3eb080e27e2532c3d1068d298e14d82410429244e17682c482e70094015833d122505be0b7829702e5236614c8295044e236408b43af805600941dc833d08510eae1d7841f0755298614e88309197298c0e088cb04fa03ec1ca8a6094c70a0c05280fb14c310341a84a5f87a20d1251dc12b025206f40e0827b033e08bc0ecc1d9053523b61df83b7058d059e1f183e1081223b20b0c16702c20a6a474c15f11d1173e1a185cf05551356142841109aa14da4c3c5770c0112be51d8987095d297647789870961287e0d18a1f14760b1252dc227025129661dd84e894af0df41a14a55841a04aa255c3350955279e4f38a53845604a24f3c025121a279a528c5190a3a10741f785370a1d293e17c82c6949b0a2c20c80fa94970d4c046451b87de146a524c93d044e254a523c1df022d0aa616882a889230a242484a458936290e0d184b0921f0b141648407121d290620989b6947f0edc1d64a3d80ce006a51dc33b095d28e61e284f090470634095481990460b4c40c4a3782061f2a51ac1e3140d28ce1d180aa86170cc41934307861610941834a3189b213741dd84f0945f0b4c1544491882a1242516c4e1143a1152515c39306a128a616882aa944f053c093490f8772243a512c22d087213c2511c1ff0535029614180a5082603f2510c5cf0689287e19a848f034612ba50ec5c90c0110b6216842b000a14f250dc33b0955286620980f6942f027c15f856f0b95285629384d6924f125424d8927024d132643d8881057a132408f49c3820207bc4e144ed89a613b2509c3bb09dd0d261db834907512846131825d052a0a3c0df8214941f0e6c1a64a0b8822282a506c06508260294141803301f1282e14284d50a65277609c845513ba047a504c3b9078e02aa503c0e5010d28161d182c881af104c06b4a03879213c2500c4a3092d27fe1f683f3069d27f621180e713f70da4047808904620312448c5610ad2015c448809e84ab07fc094425384a60a3c12a45bd801e0aac2de810e92a7050c09445b78b6e0ab231ac5f10bce254a292c6350a4927e61a483de80d701ac01349f7825a115249fc5e70c36115449f84ce8b6f03fc2db468582021a124fac139023927ce0f781b2891b003c1544325864a12324f2c35b055527264e489e493e3224c4f7c5a3036527b6080858f8b1e22722fac37f0be927ae0b6804a93d30dbc1a6461183e618424f3c1430055279629084ca92bf257c23d49e3801e0ab24f0c1350239277e2e78342913f227c0da49dd8a9a180a4edc37f123d27660f481c30379275e49b82be93ab138426549d38b920aea4e8c2150251273e2d28918939b05f408e49cb8b0604324c0c98108a9272630f8892938f07bc446410d801e043244fc89f068927162c2887b023d270e2a3811e9383050c09349bf92020aea248c4910a6d26f60758265011926ee1f583e0937306440c9819f025126de14380fa936b127c4af847893670f741a7445189c2114244dc177113526c61bd82be935f089c10a49ad850208524d5c35307960d3a4d4c1e90251269e0f8811e934b07d408f49a386ee26861a9834c933f0f741a8499d882e03ea4cdc1f31231144628884b89333143c28483ef12d9265e2708454932b0d6c25e499383e206ca25cc4e1097126460ea824a931f187c2c9498d817202324c5c0b9004d26261bd82bc930f0cd416246378c6e14922afc2e30abd261618f82c511de125a4c1c34313030b2c1bb82c692ff0ddc15f497d86da0d324bdc1e9037925e61cc8625058e0ccc163835105d2258a4bbc5a30a8925d61a7834d070a258a4b9c317129525c61408192922314342848285122125be287850704c214724b6c2670a3913b611684ec84370c5c17282c4842f086c1488216925305dc494496b8272047a4b4c369069d)) (q (ReplayFast.packedGroup 6 0x3c2e740c986fa0a740f98b91054a295c5108af50b4a171c4cd856b0192027a482c905099d2e7e2ca896a973b0b4409a85969737083c0c4812a895b06b42564a578b92175c57a82a514ad2e6614e800d00052e5e0c68a0089f7118c27d4b95835601ea5c9c4110a61129618f887d031a2d5416283b9094a0be25bec29d16f92e461bf81f30206151447e856b0b46027c064899a89ef13dc2684b7988ca2de25c7cb0709462dca596c00f06b62cb45a345478a8e22725c6c5b910f62272346c0ef02fa1a325c5c1f1113924ce14e893290d71ffc23287f890cb21ac2328864971308f44054b8786b62d1a5a1c35b168522961ad88a488f30f4423c4b858ee211943b545b18b621392438c46110e12dd60f48b74970708f44cd4b7b81de2dec2a24b8187a208f45a9c0ef16a615125bfc58d13512df6006854896f715ac04f4b799126187c30545cd86b61732273c4e709b1229e00688a696ef0c7c4894b7586ee182a29bca5b11a909fe13f853696e70c7c0c6849696e3040434e4795847a1e52090c1ef02412dbe1d1887c96cb03fc09a8b6496db0e8c26d4b6b83fa2b62225c29d05fe05742254b6985960d4c1554985886e10f4497818d1309122e230848a965b16342d38ad090072cb421c843110052d9e1cb88be96cb151c4e6431d863a0c642144b63873a0c741644b6187de0f7a58bcb1712312d7e1ce8b5d86360b221a0c1c301be0d0404580b101310c96232832496b7130c28448a7853a229a5acc26b0a112d5e0018b46829f053c5594b0790fa0c7c0c688230c722d545838a0c96ab21f418f818d104618e4506802105892d4e2be80d08b9b0dfc0f985cd123d2d462eb8620969f0e2c5a6c2eb058d2d2e140818e9693254c49e81e9038627c25a3c5d90b7e2d0a5a2c5770bae2d0e4c182aa96830dfc49d45b383de227218ac5b306292cfe11e87f089bf137c28f84d6967b07cc305403d82ba00f20d7c1af035a00a259dc22d09e109f613e80f88917127c2454b39853e1a72468c5270a1e141c130851d049e2344211829109e22b3a477ca6f148a12a44774b3788c21fe259ac09f01922462470c2d705aa2382599c35b12752cc61688af4965f2cbc21e84390f252cbe3c88441100d2cb64008433100d2cae21c87fa96531fdc593c4310fe9170e14f85c315e92c9622087fa9647003c3c74b2188661fea58fc91d122925fe186897e963b149c2874b1b86b6295a453c2ff114d1756081829f0ba922a657a88a914ad1bf637e800d0f152c66168893786fa0d6c49b8af48a87040c1e8823d08c6150c27d41a9835212c2154c2ff055128a61ad8a28912f27cc44b855480ab158402a4b1781a215fc2d248c991920aea58ac29f062605f42b14a17861a285a589c5e308a92c46230869c961f07bc586c133138b2714087490388c6240a463caf901de231a585c29f0a91155609a8554961304ac1148126960f06ac2f64b0588861f6a581c29f0005291e0a1863893bf054c52348c7918e01522aac1ef023d106e4ef89e2843b106c04c809f0aaa087257fc099013e087610e80b6955b07c42cb4a2186fa2bfc57a45f385a60b44366446f86b6073423745ed824e04ac1148158891b04ec556447986b62882225c42f0be615942bb85ed0b06123423c844b0219241e0f98906960308440944aff91520d1a57ec23d08c6223a57bc2d306b62bda2c8c2d30575122e245859113c12bee0d0829a948b149c5228a6e95f30df415f453b8a762a7a2eac5d514ad2946528891095ef0aac4808af4915f0b442c188890bc60434457847308a52bd61be82bc95e7107421183a695e3237414d47358e6a022222fc4091375053e489814f024e04a4276845e95df03840444aed841602aa575c26302d92ba60f38265011101061de83b9011201040134aaf81c20f82119c23309e11cd611883bd018913ee28984fa88f7044423d85ed0b0d16de09a873488db003c236446f801e16dc557846e95cf0b4c2de4ae5841e062c09549d185260a640a489d095c7109c1d64ae1829e04a256fc2e7004d2b761478297052a08540ac81288c23138430848ed870a23b41a640bb817202ec05181290256067c0ac4adb8a4e141a56cc14b02512b5e20680f6894f129c0c284968a5b10c420f852d09ba289426b4ad5850e03f2569c36901ce023a252c317094a125a479c2e511e5117e1608ad308bd23ce4fe8428891f0d341648a7b06a20da447688f288bf0b0422f8335091e12b2174c38505d20b1a4f7c10f13de1622569c1a308bd05a61f7851682c705a40b1829a95a307344d44a2194420aaa567c52709b12b362c585a51353043c09689a903650e3e1088527117e04a426c838f08b62b2e11b84f09593081c0de4ac788b2136a562c20903792b0e17382c495830e141634abf86f624ea545c2e9071a0b1a39bc135157d1cce39b835b0e650fae1a683eb15152afe0fa811f131e247a55ec1cd13250d8e1c4836306992aee058801c937f26fc1554ab98556240415e4ab7861a244a551c2d115452ad600780ff053a1a72559c2ed058d27ce0e689f2955b043c25a84548b7718bc155446d8b6e11b4237c2ad0b7e16ec2c685f708de0442236c47108da044455684bc8b6f003c07f829d112617e42db85f70b1a12f423a8110956329fc2fc4aaf801e11c42368111132a2ab62fb85889557) (ReplayFast.packedGroup 6 0xd42278c295045e0fda26fc3290ffd12fe043808903860d4c31542a785a20a9a15fc11d11560afa22dc333067629ba1f5c39706a20e5c164840914f60faa1e0c4630a26224c2fb8631096e137c27c4237842204a426d845b046e12fc1e084f08907002457b44518c42180427089f709061144227812d059604a416381e906ee247a4fbc4e10c4218044ea84cd06ee07a41638129059627da5a9c20b03812d2615688890ac92cde59b87f6924b05744924af995ce2be25a0c2d106e52ce6230842e966b0df43434b3386fa18a2541c37f0c5115060778a830a812cc62c685f891d7118447545578aae14e2591c3d10c512c8614f811d10f614f258ac5c70c3e247a314c2a10c512b9e44085f09263003c087462996220d1a2f0c29f0bc113962a48930876b001c0998882844b0d6c57340b5876a089427280b50c512c4600185d8961704b4165859693bb13844ee4b07923e1a5630f889281ff03fc34a4abf81fe2afa581c0ff16652bfe07f8b9895f703fc5bc4af181fe2df2558c0ff1561229e07f88a6957303fc5a048a581fe22922fac0ff0be92ab607f8b7a889703fc2254a8f81fe2ce2442c0ff110929c607f8b028b8703fc2e14a6d81fe2c2a29dc0ff0a75178607f85e08bdf03fc2f7457581fe15d234ec0ff0d3928de07f8a708c6b03fc31a493b81fe24ea192c0ff0649272607f89c889fb03fc27e493581fe24d229ec0ff0a7914e607f85388a8303fc2a0454581fe15122fcc0ff0bf1224e07f88928acb03fc2b2442f81fe10ba2f8c0ff0be1152607f8548800703fc001456381fe158a343c0ff0d0d24ce07f893292b703fc5a9437381fe256a1b8c37106e610a20d3c1410251058621282f68203103c1d440ff81fe04043d340ff81fe28dc0ed8a6d037a06fc10181a702c2045a0d3c143027e28dc0ed8a6d040e069c4624a1d85b2115450e82bc951b067c0958287053529b60fb81bc834f069c51b4a2185a22ae24f3c40b06a1278e1a8834f076e103c1d649b58a3214741ea89af87ea0d3a4c2c4ef142625de1e0834c928b08240cfc129033e04aa484c1470306049a47bc185024e06b424b40ff81fe1e3a468c23103790f0e1de83c30699231e0e081d715e108ce1dd823282c323a40b0812680fb06ac03e48c1876e0fd421448a9850602ac07b45df837226ba1e9c54b0bbe0f4a069c0d301f515e61408afa834f23e40df40cd834e06ac08b409b813615e4066408583720d441a7808501ba00cc052436786ce0d3a448c4e105b627723e8c00f05a20382134c26907ed1cce11388f68d2b0a842a4458f8c3621ec440837b03e225144c441fb83f6163a2e9c18b14a902562ad8577003a02541554173817205ca1fbc087011a0fdc07545cd86f62ab20b0c16111c517160eb81ba8b5b080c10380f8839f1ef43db82ff0e0102b60e781fb0379020e507839b04162a6404180ac8b1f07440de457b83822a3c0df4573835a049a2a7c257043e16b22a3c0b90151150e1e284e88a530c6c294452d942a22fc116843509e111d614182128223057408843458202151a197c17d0fa10aa616981330b2d00f607f803c83d70a842a1419b82022c52081c00d055101061db804081c30a7c54640c98532279a04bc0e1010d02560588a4a80d3040c04a837d03361a541688b31115224dc51085c10b8a171c2e5835706aa03241e785e3118215ac2d18b99012e2cd400481eb00d20cfc197802f08821cca197c4410e45066e04a869505a22c8c04bc1030b8501a61be80ef00d22bfc18785730a9d01a61be80ef118e015c04c819b121201a4197844e812b11d404a80090fce025c1a2800d0e121fd401786cb0e62050c4e080ef025211040bb81e905021fec44885cd0b421ff40d981ff038623a449e40978f4e14b401787310d2a07bc1a2843d0af611d406381b1053a1fdc48187ff08821fec1ad85cd012e1ff41e588d08af7040c14e87f70ff22cdc2c7452d812a003438443459646025204bc0ef068a17442e985d90ad215ec2d38097019a06cc05880df14d9025604a87e6894b149c5af850f16c214220adcb730c721294065c1ad14b9025614e8b8112ee056c04a847502060a743988aa5162217645a387f9019608ec2964977964225dc3fb415b8d2a2c8423a8977130a1fdc59b8103053a1fe4217815b12661b2a0adc103053a00bc38482ff089626d43c7815b169126164c28b0692ef10f421c878f11fb2cb43fd469588ea1fd204ac29d012a278c3ff40958e622c84063809116c62e6c07c81b1018e094c19f83e3053a1ffc08183d1047a23f434a809512ed2e065c887fc8a5b031c19f85270a1e14241e583ef068e0f7c1bb8421063614b45224b2196421e9a5abc25d049d2c8623a87f516421e3c5928103053a0d6c5ab4b21853a04d44e141218206048251ec2db027628f2065c1030a8a168c2b5835301de032a554c0b10bab0d4c0e1808c88eb11d4007899488eb10cc23a8ba50ba923f61e888fc868310cc218814e81972d4c06583410369278e0818b8088eb1f9c23a8995886e1e3a23ac475165a2c8223ac00f088e10cc3fd835b039a2aa42d2859f0aee160c2f289e30222265423a8b28955327cc3d344bb86b6073425d8343155206ca5d3c1c3011d2e961ad87fa922f07343fd48eb91d6245c15d4ba386f6173a5d0c2d1154124e61ad89388b9f))) (q (q (ReplayFast.packedGroup 6 0xac0d5805902ae0a4411780d3010d28ce5198a0316d909861bb89e8845b0d3c21c8433037e0984116490d826a07d44e241a183a62b0202dc02b004a016c0d0890c95130a3c14b8243044d26d658e8adb048626d2318c37b144a175c53245b3828e18c20ebc1d7151103ce0be80f30b652fee077837d013d2fe61b18bc281db03b457b4bf78a9a163446944d393b2047a116c34d037a131411684d313092a6654c820b0465144618182b684f7070c2888bca849f09ec029824e97eb0ef447848d193ee049a115c22b11a12fce1b6836f08891a5621f8435148a109c29644cd89c21a5426642338a4e22fc11984d89583092c0de81f70535089e0e0850d037e099c113829a94a72f7c14d81d103f206f23cac2df15811dce3ca87728aaf110c3c7401d8aae0072035c423077a01ac47340f7943203dc20b82c88bdb08d4529448988c21222149c12b161217b41498214920b13841bf81f3120a25325f8c305056d286e1de85dc8957286c25582c4929307c44a4414f8866053a54acbc90251252654a8948961b07c45864bef800e1b220ecc1d9011d2e1e0e684c0930313844c0891e96fb0e8c50285470172105c45444c985b204e42f384c8961b001c586499d80be2672204c3ed11620f821efc40916fa0d341ef41e183c20302153c2d1054e268c15e44c18276001c0874233898208ca027c04d009d14ee14f8b86827f08a409f4055800a015220cc29d0a750826104841896730a7c59c48e5845e2392355c00f0d552f3e00782aa8bbf09e42ef4503863e0b12130c2610a052e561f68bce96fb0efc5be448d800e1232558c29f156114ee004853a80430cf40108b94943f287c0934bed86fa17ba588c2a11621248e0ae892280ef01dc0134335866a126a5d2c52714610c86207842907160c821d7c3b7174901e61c5842880ef10a41de807900ee06ac1d74beb839a08925f4c35312752f9e4b18350882309ec0c7824e84ff104413f48e5834a2392478c3ed11e117d615085f487bf0fb420483de92ab25545124b4197ba0f6e1ed842894eb00345a04a23880e0eb421183e092db0f5c1b4834a8e6b083c51141d98e6a0d320e9c1d303b124562bb85d71685054614d88e902a2045a469c11f0abb276449842ad870607d41f2403f8aba222401f82ad01be29d2136c43f056e10ec1fc896d04da234a2a7c12b02ad13be0d68156879324542e48a2484730f2411c84ee8a4b04cc09a86cc8a3709cc292854e8a07140c28d4be5840e25da1d3c421084e0e9a5f1c135138913b650a843909da22fa51bc17d146d2be61508af897c30db41a54a25853e10ba4bbc1bd11ba0702276c43109da25dc51248dd84b623740cf8bd897bf075c1254bdd86a20d3c5edc39106ca10a234cc5130d312f6652d829a970f2ce4189895889b7136c26081bc96970b445da85e882030b1c08082c495ef02e4053431b86362bda0ddc25103752b260048ac58542000c5c34a6f83ba06f20d1ca6f0936068c5a548f9923e027c462c56f0c4514be297820f1461097e00486ca82bf2b140d381db159206fc0de88c504f2097c47c843d027e045c093815f02e12b160ed8ac49593076c564469981de1a625ebc18b124e0a1409542bb85a20aea58fc4e1070607cc58f48eb862623aa5eac2d1131104fe10c813f0535069e0fb81a691bf109c46f405580ce015429e494581da0ddc05748c783f62b141048945118d2f4e232842e97a30a240c9473384b61cca5e7c409066210a25e6c2a10a792c4658883428c63060c092418f851e0a5c0c744fb88c6224c31884fa945f0bfc5174bcb83722442028c05102392f260ff820f11d101d60d58074978f07c44b54bc5835601e252ac0b917890a1e1638547015202f417c420d94aa083414380a6978b22a42a34bc381722ef25e0c58b12612efe4958901145d2ef60158025067a0bd2132c0b9069e0d340468089072a09941f881e7045e0eba574cae901192ee616d8bb8977729e422a4bb983e227725dbc0310e112ed61bb89a105552d3614b829903cd0e361c68b4c976704d44984bb19346247a11bc39b046e283a5d7c399091d2eb61b689b297572eac3b7839910952eae1cb839b0ec92ea61b789b2937b26f40444ba5877a0222028c05100352d8605c8b6115912d6e0dc8b5a973706b4114829a84db09b404745ad8a4e125220cc41914e617ec2d64907806203ea32ec3b90582241a31fc2490a1e0a140e04053851e0a5c0c9404f80a6013c32e863f034201e25ccc409064d2e46144853297030ee42144b7d87e60ce4214478d8f1a1fac0ae870696f705f439c4b79863e283443e4537850214da5b0ca5b040e075c54680a68947128c2494ae784360ba4214839116b9241e19982f690330a7c57389888d57002400686aa902b241c4cd46dd8eda1d1c0e687608db3205436b86d905a21b7240ac81905b20b6c40a43a588260e9215dcae705752bde18b8428915322a407d48078f9e0734403408587ba23fc04285fa951708441cd80af01b20d42461c409059109a60218024808f02e4043804704d103ce07788c281b703cc054408381060e6c5a980db06a125e6312887f073225e4545840908be29ec1eb842893db1034209835090cf11944f64489893e12242f847a190ce07343d049f7828e052c14d42b38566230416348ab805e1ab222fc34d08be) (ReplayFast.packedGroup 6 0xa7403c8a61072e20f41cc8763002e1c5439d8b39106e04b400083770bce13443db86210c32156c2c186130f32050c0a281410dbe20d42b98a1300ce192432584490035013e03a82e1053a01e45308397107a005c38a873b180e20fc59c8837009e2e4c41c84ad09c6148433e8067093e1b7c4898834809f0b8403a84a106ee2ce460382e100f229841c88397053a0e643b181230a3e20f439d80170196300c24c8ad511f6195402786628247298414e883d025a179c3db82c50196300c24b8b910246199203ac2e1053a01e45308397107a0e643b180170e2a2ce4183873b180e20fc41b832b096a1b7c03a80670c76190c059830109c6120418b8645062a148c202864f14e618f218ac29f0629138e14e883d180e20fc5c98aa6896b298417384a1066e2b7a250c2c514c10b8603c836d05c1006632880190cd10b8625084b505c201e41c8838505ba10a400b84bd0cba0e641a784d987e2117225ac4a100f2005c25a44bd85c612d619882b713fe239a250c4a107f912ae1b68078894301e41b6829f002e01e41cb871d16722114603884d070e10d421f88491596144c221834f0f3605a40ae867f0cea196c25a81a502ea098c3304021853e211442688490a2619340b4834e802f008400b408b885211cc21a82f680430a7c59c8079072e301c1c3829d10620db414f8845109a0a74418843f1092144c0968001085610d45658443069e1e6c1e581690cea19fc25a810f0b0e22ec27c851f09b207a44e289ef0f72231c410401780f2005c01089d301160ff20a6c43f02990ffe1b2834e87fb10fc03c814d886a0fe2045c38507220b8c239842906da1442010c079053a0a7c37386df07fe10d401083fc802f01e4009808b029a005c1ff89d288e70d945f843ff870a0e641c8836d13fa1444214401780f2022c0a6839107320e140098c07053a0ddc160802107fa20f43b182f91806109400b836f12162abc22e43fd87220e1459c82dd08522f6c1828443069e0fc402581a5128e05620a6c013180e2ce414e829f109a20c4422884b108609ac1dc82f7084a10fc52c88490a2e0532135c26b00f10fe614f884310962ce44228c07109a2964424851309c219fc1c5c169135e145a135c29f1086212c59c8845053a20c4603884d06da10fc1368a591092053628984e10cfd022e14e829f011610d4418408b802601e41c28399072223cc03c84350732022c00989fd15cd022e14e8c07107e01e41cc8763107a0e441c28013025a0ddc5c988390a4219ac2f387b7058a053419380c5066e194c00c864e80f30a74419843501160a7c1508841053a20cc13582e300f2215c4278b3910a2301c42c885514b2144c270867f0a320a5c14a855084d70a8403c8857109e0a744198b3910a2301c42c808b10aa296428984e10cfe145c1fa866680f301e4045c29d087e20ca03ccb39180e0a7c1508841073a0e2c5658a4310a2216442a8513109e01e442984ab093e19e433d85170a321094133808b0cbd01e659c8c07053e0a84420839d07162b2c521829d106625cc03c8573088613ba03cc29f0542210414e883312e601e41c58acb16722144603885910aa144c1fe86790cfe0fe428c866d04d611cc32c43fd853e0a84420829d106625cc03c8b39180e0e741c58acb1486214442c88550a26213c271808b097a0b04171837107ce0ffc28c844307f90ffe14e82a10cf619d433886610942239432d835d08e6176c337854b121e0ffc33b44bd85420a744198b3910a2301c42c88550a26213c096800108861e7408785890bee12f41a986670cf61124334466787f20ada1fec29702b1022e14f82a1108201e459c8851180e216428981c3096a022c1fe84490cf60fd433943fd8cd20fd4333408b853e0a84420807907460e7414e883305c623341b8808b07fa19d2521c2a110a2216442a8513109e0a74419829f10820a6414a822f0a32198433f84b50cea297433d849f10a625cc1b845738962290c2b94c0785421fcc26789d316260e141c88c0708510cc616e8331056d301e4b383318662252a4b0c96f04fe258203cc39d00f13016177842896270a7c3f344cf87aa25a200bc29d10760b2c41e82e5067a20d42a184e1123e133c3258619002e2c4a601c29d03d207d40f987b712ee205a59cc43b13a52a9e32785211071274e14e87d6931f0a843f944cf813a231426748db8852258c1ca83508eef2ce418989d288bb023c55380888197117406546ff8fca236c3bb45e783ea26944c784d0893b186c2f384e113aa113c28f849d09251b0637f800b000a1b0237fc6ff000e1ac2553c231154d3006099893096b7037c0254a3994720702142c249038206fc1428a3996b62662438c45914712196432846310e120ce150883284fb27b413e4bff955a25944ad422d86de08b25fec13f022d2ec6290848891c727040ed893d11c606fa58ac1f507062c542f4455d8b1a15342ae4ba3801e2b122aec1350aba18324c1c5770bae260c5e7448d8bc6160c16d813b091a299a2ffc4e10bfe1152469c29d0aca17e42c1854d11a529ae1058a3292430d6c1bf8b108a2b145453544c1898224844a04b6d86b62e8a043c5c90aee021c15e4b5183d225da50ec13b143917fe30085ff0aee187c5d88bce95db02e45764609825a2fe2069c60916a2247a043c37713422f3a02cc0b91316)) (q (ReplayFast.packedGroup 6 0x115e22b85ac8caf152c2a885a316fd19560f48602855f01cc56f422d863623da0eec1dd045901be1c8838508520abc0c1806f1419194e16983c88ca314c4310460f8c1e14d2327c1f309c9193621482e506b9047643d88810a4e047c08e81e902ee22fc4bf849a87770db445e8a0f069a07641c983ba8c972e1c2c685508c9305f4158464783d21032205c40b02e9136e1d18b6f09b629ec5af80bd11520a1a322c23b0381190e10583a3158e2a5a320c8890a9118f629885948c77000c2df44db87462dbc5be8a4e85770e8c10584da84030e8c54b8a33142a0804438400180020aea00ec001003918d60008bb08c5f00045ff46258002220a266c001099918460008a368c170004308460380022c1a2ffc00115f917e60008bd289f7000427d4055800201522f8c00110cd1226000848889cb000427243c180020f022a0c0010a8117ae000895a8243000409045e78002271a2edc00115f516ee0008b648b67000455645b180022dc201ec0010079164e00089028b130004442458780022a922bac0010ae915ce00089c28ad7000431a432580020c922b3c001139113f600084fc8acb000449a4563800217aa29ec0010a7914e600085388a8b00042a24551800217e22a5c001112515260008564885f00042174535800217c2298c0010a91000e00080028a4700042b145198002223228bc001113113e61a98bce89df000434e445987462a5c22c8a14882707a41d2c39b117d055e57b888700b20ee41d2405982ae01621ffc12306da29dc19888ed072223c41ff842880430084091405995ee221c209805889c713641b688bd069a288c1c4839507c210944ff83f1056e181417b44d982460db445e89ff069a0e441f043b580020ed2055c0010bf2163409980070156276408744d78c4a0e6418b82c7110e282417c44b58002223a1b9c2db06e512b616885fe8957180c311898086bb0d7416344a1826a103223dc377091d11b61ad846c815704cc20640a7814e2904055445d815604b455d43a18172221c017820d014e0e8448341a191ae0682226c35b001e07345a28bc088930dec495442b945a262215fc2e3073d0556189817d057d01c60008b311245009603881550049107605c8a4a82af262c0ab8942873f262c4a1839f02af06ac1148156873f221c57b839f00b110564f28987132d10360008684880b000417f8b4885070b4c5b64213823e27646004047910e151c141821303be011c4ef43fd86a20d340e084dd081614d429389ba87f310342a343f385a62f3a1f3c00113e10f7e1b6826487b7265c53c893087770fc41f043b783d229ba1b3c99105350d16000834486cb2a7c31789f486bb0abc1624339872e27a207dc007161d018e03180fa80bf0e8c5028b7d00be151a196c8870a8e0a0c4ce82c886570844570431d80020dec583431588761a52180c3d506cd0bee214831b15850bc61788c04846300bc2d989f705360494118805a85eb047c16885ba82930a6c0a4821885c301c40a3802485bf0b6416d871285bb07c40f7876e8583102c26e42b5880e2e02158c00111690abe1c2831c85431054298429f839a07242d8429d95ae28641a840a9915202a2135c1c3007d098e3e78b890efd0696173842880030a743eb829f00021f9a0bac4d716761372000c98f0002048a0b4c159052226e2057c3a3015d0536140849882470db44be82b705c623b41b6839107320adc16e82c117ba136421440b38e6205f43d3408b877e0ee41a6407987e2076203ac36517b62f9c5a0845f058500064c7800100e9006e00d8339055e0b7c1ed834a80032c4c4e98079066200044e9407986da274a03ac97d13a5013e3b7876709c21db2010c39905920e6416382af07be0d2a00dc3ed07e60d2a00bc0170f91006619c82f4802f2cfc3bc400185620ad421a8001058a0a8414f8841087e0d3c1fc838711e1000621f801905422ce44288c0710b2110c3ce840f002e215428980010852145c1dd84350cae19a433f844d109d000617d82a1000210ac1fd83050e3e05745d3847a803327fc2078429070a0e1c0a6401793a601e400b8385070e0ee421a826a802f006403c801706ca1094059807517ba0fc400d82c108b9006e00b807913fe0d9415b401980f2005c1b28425083a01d400d8c0716720a7c42688450dce022c03e843f086a0d3c424802105ee05a42898018802f013c03c80170956048c59c801b180e10fc14f871d108a110c3cd815d109a145c42485130cb606940ba82630119048e1c8831d129610a2059c079053e048a03ac01b002e01d403580b282470e643f3406b87720edc03540b3802e006c03a807901660d945ed842907260ff2059c04f00f212f4589407585de01b4013404f805e005a00dc017005e006c03c829f0fce08d41de8399018a0db425e401b846a0ef4058801700f2301c14e837714c220fc1cc83970ec6031441e80230a0620e4601860b118a027200bc079025a2ce414e8377002e0b8453088370e2a0e141cc83970ec620f400d80b1046a0314601809d0ace15ac2c185930c2626943cc81430f6d006e00b8075178a01e41708a6107220e1403a8429053a0e5c41e83990ec6005c38a8b39060e1cec603883f009e0b04601801b0a4602cc01386de81670f9c14e82a100ce18ec321864101660cb42a583690bb60d74323401b85c2) (q (ReplayFast.packedGroup 6 0x25e41da81c3037a06fc0f4823b0c5e1d4a135c7d3134a1d3202bc53d00ae082c179882504d61324415422f8cea16ec377420b8dde136c36d419b8dbe19d441c40ed8a4e0cd42d640d78eca1554421404990962114421402d81ae06c401284cf01da003c005819b05721f5c1b688bd086a10fc1a683d907be0d14178828b056e14441d68bf5075e2ba40468049045e00b20cdc0ed001e035c01280c703361f9c18a87f50ea61f5c44b88568337082c076c0d7004a031c29e819b01da20cc3fc83330c2e105a199c4cf02320d8c1a3805911b62934199833b084226dc24c40ed8a8a168c06380ed07cb10cc1f244178ea61a543fe419b8a7a21ec26781b1018e066c3f38315091e0ddc1c28391072e1f3c17d88410ed5066e06380ed03360ddc3e7875287cb1d4c4f987fa83372acc3f340d78f96035c0cd800b001e009426780c7119621541a387d70e121fd43a9843f06da0a2c07787fb069a1ff41bb81f511f10d1e08c8547068e01641ca82f0833700940cd82f2868f0ae408c854715ee2fe41bb805903d22c2a179c4db0fe9066e5ef80c701da10cc3a9819b0d2a10c43fe8509136a08ec1e585ea83371d4c0cd87f881af035c3f380250a36068e1b6841681af035c17981a2865f0cbc4f0882e85e7009417980c7062a14f443d87cd0e9a04d44d283eb0fa50bce06388cb09b60bcc1f58755100a11ec338431590fe0e6405c82f307b222a2179c3990a8d06be476848f07220bea0d1c0d702ab1f2426d87e881e728e40df40d781ae0092076c4cf06c600d446d82f300e6262a06bc7e712f22acc1bb83970ea619c43fe40258e6200943f9403f862603ca012c03f035e146c01280d7057200fc00381190d9603b43fe8157087e10d421d87fb0fea225c3a9805908b623ba076c00f06f614741a38343079e0f3421a87f5026a17344a488e081af001c08c87f90d960c4c079875301da0b2c21a8058804b00fc0d7851b000e0464012815501ad055e21f852d11be0c5206bc7cb0ffa1b2c0fd852701ae10fc21a815714621d4c0f4877f0345055601f81af0a360dec00381190d9610d43fa843f026a1fec2158737059601643a94025807e06bc28d802502a9035e06b8b5282ab001c3e587f90ffa1b2c0ab8155026a0ab621a87f482af0ddc1be8aed0ea5009600386cb00160dec38484c7057204643e587f9055a0f943a981e9004a055a28ec5d90b4e174443d89a70212264a284c527163a14241f7851c894b003c3e343458e221c8415fc723112e1be20d7c55f068a00fc003800f018e046410587e70fae0afc21d86cb05c6129420885ad035e297215fc03f0416003c003800b057d157e01f820b001e1f5c3f3843b0abd134e21d87d6868b00fc2698345007e001c005800f0fae1f9c3658709169e0b8c5af897306e22fc417d455f800e1fd43fc86cb0fee05f42af848a8a37003c3eb44d3807e003c005800709a60afe08c87e70d961f5c38482e3057e11be2378a7689a710d441887150dbe009455982ed08df0104080434584160d1459b87f50ff204d43244345841610ec269420b801e215201fc7f30e62082c01f846f10a2146a135c82504d6209a02bc53d0ac20c4c0be819b0b760d14343805709761d9a428c53d10661fe430bc84f0239146e27987fd0a361f2a237c20b007e11ba25dc1e9128911be25d87cb0fee10cc21a87fb08de1f5a28dca6d0c4216942ca837b0c520f3c28d44bb94e2176453686170b4a12ea22dc45b11e912ee3e584390ff6214421a84bb0fad00fe26d87f5007e14f42ac8a710bb2172c536859508661fec21a87d700a22c6c36580250ea500fe21885390fee1c240ae8589038610d43eb82ff007d215621a87d689b714c4102420b89b61fca102c5950415009605c8205004a294a26dc73110aa1f9c07f85950fea04d426d820b0c4a1f2c42cc1cd10af10fc3fd44db81fe16543fa85bb0ff204d406384d30fae1f2c0348753134e136c3fe48558fce10d42a288a30a7222243eb843316861fea429c1cd1655134e3fa84d30fad21463e587fd157a1fea427c1350fe9213631e8bc6908b04d44d348418b7620945c58860906716ec3fa40bf817e14e228dc1f11716269c44a899309a204bc28d4821818e00d23e7c1ef0b651ee600684ee8f3b0f9c084840c8f3704d417a89d9155503b6189817d116623240f480ec8eff03bc50b4779801e2fba38fc15d0b11084e2c585950425119e233828c8c230c4c308471d826a184a105c1350c1a276431240d78416035a389c1bd03860ed234ec92b12020fca028c00f0266164416980508d2b0e0c338468586ee0d4c510426b826a047205fc26b0b1102a605f80a88cff002c00386ac89a704d400784d28cfb07341da467b87962a0a33cc461089519de09a84d381fe18942ca84d28ceb001c099863d139919ce007800b0e0919c60fa85b2898304d416c84c113b2165a337c00b14d913765c3813b05b22eea00cc0190095105e1988974874717b40ac438f83e60f9a145c36d069a22f41c9838707aa258c1788510815f10fc1c740639536084450283a3015e1374145841700c519b60f985188c530dec314466b800e13ba334c4e102761152333c1cd07cd199600584ee8cc714c456646618386263232fc183129d19760e680070ac62b32065c50316e6032c31c465b839a195a32cc5310b49) (ReplayFast.packedGroup 6 0x1f8430587e28b6f00143704573801215ca28cc23d0a3115562aa857286071b24003878a819315840644167824627f4181816708520e445f045a98012003435745a38dae001438745898b121b9400686b48b130014004871a8ae71ab400686c88ac3050c4e081290502085452485ed04d103260a180c91382157e4d681288aab0014382452f847a145a296c1f10f39129625287888a3b0b8c3ca82c508e60c6a27cc031075d13c60ed8bfd037913b621e8b36894f076c4678baf094d136e0ed88cf094f06f413c8219052a08ac128809711b1121e32082aa88eb0e6426b828711b211d21a2c257043e0d1223fc1f50b6e1032132c8ed04c90b0e22f82c288db10ec233c4df09dd116e36785db0da911660fb820306c60a6c1338bca882f057c0ed88cf127a0974128440586e6057a117c405045d08b60d083010459104e222897703ee080c247838517be133c14d831b094d0d9e4978366862f0a6c0c288d083ab07dc101892f14c6075414d41cb92ee07dc101848f07220e145d781d7053623dc0c2831711a2072a13dc1bf04f60702161c34d16d20b0a202c123117a2e544a542eb92da0b2416382eb06351006499842e86c325cc247836112e909ae21d826a87eb07cc2d943f38a4213321f7c41f064d06be26781ae87cb10d43d243b9891e25dc1bb81e90b650a1e53d82868403116410043a184220e82114c00d080905261148148844f18fc1134235846a13c21dac00d14790ebe33986fc86e710f4471436186c22f6a035c42700d50d8e46b8ac0865f101c46143198d561b02012c10500490256004809485e70a442974021870a0cba00dc399058e006c010427383e6164a132c973045d058e0b189ff04ca11fa0b1ca1102c605ac0ce88d084cb0fbc460834e845f2d041eb8bdc80370e6400d8122839710a407189fa838f27445708971144d04de0f883e70a32180c266840d0396071c1398401026e18da0e2c0250f1d038618c894a804b0d8c07081c50016003c17981b1004a08bc1b983a506da10fc13281c886e7002c00388aa845f002c0078897074a10fc017870c838b0d8c0128033004a03841d78753099e0bcc0e28373005e046436580b900b208bc29c89bd05961f5c44484f886e7004c1798025005e1c241b9867d10ad0ebe09a857305e700940da82f2874b00bc38240d7801e035a070c0e10fe50e7e3f987e7047f2ebc3a940e1847e03820dac00b036903861d280e1045e0d8a12cc43b0fed08be09a88590c49038612c80e081b702e45e1894308460ee41df80db1379038611783a506c604d42b9839f06c604d41d287d705a217343fe84ef164214f4070811d090e1fe21cfc363074a0e7c1b9c6cb0fae0dcc33e82ff16561fda1cfc363026a0e94012839f0ea61f5c3f3850310fa2dbc16583770ffa173c0f883530cc227ba1cfc3630ea61f5c3fc86790fee1f9c09a81c5004a04641cf82cb0066017c3fe841516550e963e58363004a06d4005867685e707141794363838a1fd215dc2bb14d50d1e019877a868b17f40bf432f87221932176cb7712260bb4197433388722cda0e2c435004a071421a83330fad0ce60cd86ca82ab17242bb815512550cd60998212866700940178333017e1c22197c31906ba0e5c4ba83d507ea09fe283827f0a1909660e28024847f002c117c1b50049072601786f6838b00bc33941b5805e1c2205fc15d05fe02fa012c12f004a0cbc3bd413180161c22097c131045e0094097417b8ff61fd444b8752825f2164097413182621cc20bcc0310ef504c6012877b006205e2097c5310b4a13cc2c48625036606d4098812f03da09642d4823e82f31c2411785310b2a162c27987d7066a1fd409a85bb13c22ecc309842f02f605e40e481c508cd0cd619a80bf05fe0cca19ac15d066710c43fb422f804a1dec117832f80162eda117c22f0f9600943bd88ff03d217ec0e18be30fe90c562938b590a1109ae59b84ee845f00943bd822f010a1f2a117c7cb0fe600943bd85fb0386111c21a843316521f5c23687fa84172cdc2a8420589c2287206bc2050b92035a0cdc2d3000e000c2f085bf02ab0ddc4d083f281af1e6c4d185e8804b0094398402d8c7a2692012c02d004a015e00386ca80a31b9c36f86b300930db44b3830312e90096016802500ae01240aa853d10f6066c099811f03d215cc4d385590006172c028867501ae0db43fc834d06ee04744a08860833714f443d822f0dde1bc409a85550c1a269c35e81e9074a1bd20aac53d10f6156400185cb086a1b2c0998051134e047c2b981e901af1d8c0cd83a51079012602b802d004a0554105853d10f604cc4d38675036201245d783b5039a035c2aa8bab13d21b7206bc8610672217a024c0d70092211c1cd8a0f09da2fca105c53d10f6082c29289a707d61b4a105c53d10f61ba409a85bb0aaa269c08f86eb0d76104c376415580ae00b401281550a62162c2a285a3041625e41f2420b886a20c42198c01039a21220aac5450b461b9c4bc86bd0f9e27cc1bb89e90de5015e016815500ae14f443d85590006172c21a86cb0266014408f81e90e26205a0aac53d10f600940168315041619d40aa87c902662ebc19787cd12d609ac0f48b6682ab0c5426d8155175e0ed40e181bd037e07a411d862f0ea9082e012802d062a082a179c2f30f950c563e586cb0fce))))) (q (q (q (ReplayFast.packedGroup 6 0x13e263801b019202ac1bb80a50ed61dc402785668157091416440a5814a209c4128829105a13842b340a590d607cc097825f09dd01ce07784c703e60fd404f825f0ad216840394075898e2ebc03a87a7003626440d3848f12ee235c21e829b09aa04fc093819d022e177c0794075804e01d4052874a80eb131c00d848f019201d421e83770ed61d8c3b3876d0d7a1da416d8461127e14d2052c027098e1edc3df87bb042e1ed43e081f309c202944cf81910166296434f40a58f761f0427084c700361dec07788f906ee029436389a10831029607b86930472150c2758153005501d6263801b091e10f41bb80c900ea02063bd89b300620d4c052407581de01d412f83f509de14c4413882508a220a203ac817106a20ec0f988f880a3097c3eb40278882006e398878f00a2009c1f58081003620ac21a802510ee218409a824f10de10ec434846301561bd428e8074803710d41f58861003610fc3b7889710e50206013843500a2009c00d843b0ea600940fa84df109e1032028c78f02d21e9c040802700a2009c3ca822f09b101464bb81e9091e0ddc5f28435010a10ec1b08051087e1dec1dc8b370ece180c3b6408181021e3a0e5c465099902060b480810396099401341cb8ff2020401381cb0ffe119421f801b0aa2169c3e587fb129a1d4a0e5cbad004d0206013877b010210d421f801b09e6094c26387cb0fea1fec3a9823d09c203bc3ca80f709d21a5a0bec7fb047a12d2040c0810ffe009c5d78435091e10ec21f836106ee2cdc436882710ba182c3b540818ffe009c0288027090209aa028c2a30572001c00583ff00a1009e3c7873102d2009c040817d039610c43eb800f08cd072e0e58027010205f43eb87f5175e1e9c09a88d309be1d4c21c855d03ea12ac3fd41cb804e02044bb848f03d20ddc19f82b90fae003c1cf85b303961dea0e3c8630c0621d20bec2b112ee235c0fb817d15ce25441ea8a89053505f620988ed045902065d7878f010205a61f587fc810305a40138081010a05f439e87270e5a1d040fa84650bb611fc055837715661ada0bec17d0ff2071c3a582dd0ee1071e3ff81c70f4d05f641c8763051e1eda0b4c169004e05b646387fc82d3009c04087f9091e25dc0f483770bb602143ff412f9072176c41f40818f1e1dec013828902d2020439e84f10e761cfc09783970e820b0c2328640810305b4007877b057205f43b5876f175602043a583fd058607a45c6417d801e000c2df82b105860e5c43787c30cea05f42dd86f50a462adc430416d87d620f20b4c28902da1cf439d812f02d21d020b6c289055e003c158816c85bb2e140be88d301560c9409a86bd061a244c3b342b1804a1e9a157c8390ec61edc012828f838e20fa144c731004e123c4bb81e906ee1f5c00785b30ea5009e3e58731004e08fa13fcbaf035e1af206ac0250ffd009e3c7802704fe07bc27c80d509c909fe013851b0f4e14c42c585a5135203560e181cd0ff60dbc48580d5011d009e3c7877b004e0fac11e851b0a62173c4e74027804e09fc1f585cf08f616ca13fc00f000e20fc0d786de849f05f423282b0828f08f40a34169801e05a20e3c1f50be105b643584ee82d3119427741478cb2266a06ecbaf0ec5026611e866c80e720f45c1883e804f01cc1d7802701ba026416382c914f60b2c5cc834b06a61f5c15585770ff217e43ff40dd875e1f2c1f5847b0a6218843fc87ff167a1ff2039c0310ef601cc04c82c914f62e641a583530f1e026416382cb0fae003c5e785bf0b0e1f2a04cc3990ea501ce1f5878f08f61cc428d85b30b9e1f2a013c073075e0264398848f07d601cc01a89b306a601cc013814701ba1e6436184190f3d051e5d484cf07ba0e44218896081bb0ebc29e85590e121f5c3fa83b50d9502963eb8709114e1fda013c391070a133c2148baf05ce0b1419b8a69004e00a4052814701b904be39680250e5102063a380250e9501ce040807301331e3c09787a6810301cc01880990e621dec2478391070a0ddc5d783eb02d21d4c2d9816d03d20c3409589b9058a093c14482e5010105b62d9889b0a4505a61bb82930ea616cc0f4809b833e05a4094409980621dec5d780730ea61cc42478391070a0ddc01880ef0b6614f40f48569033e04ac04c824f17a202c4157808192ea258c460850a80e70fac5d784f100e6085c04080250f461e5c3a382dd00620a743bd81910d1902063c3800f0f6d01ce24785a301360d241b78391070a133c21482e700e60abc162802901020c2c0a3804b02da11f413f416d82da18b4147825d12bd026e27880310ef6168c0e3848f07220ddc4ba834f07960b9c03982af0b5229a405882390872129425e812b00a6079c04780df0bd6026c36e804f0d4512f61bb81e9042a0a3c0f3808f01be12f22d4c4f105ce01cc15782c514d200a4058830b028e12942d4812b00a605b45ad84bd0bd71d4c2e7c1f30ff916a60f48215097a0a3c06f89ea89e31cec0078728897b1d4c04dc0ef013505360e0857b1416053203ac2e3097a25cc3ca8074880b101425341719322076c21e8285037a13c446c813f02e2049c10c45a384be0c0a1f7c5a90b45091653d83ef149d07662678bad06da22f41a681d9137a0e145408295018903f623d860a81bb26cc1ee824501020372052c0fd014a0a3c54645cd8fb6) (ReplayFast.packedGroup 6 0xd4474802d83c624f2013c20d05c20a6a010c23d0ff213f43fe401b975e0fac00d8021005e0ffc09188bd087600cc024840880431ff400d8027004200bc202801b004e0084017817080430084013806700de077400d802f00f221f41bb811901021f5c281808b05f20cec18f814d07220c643c78525013200b41238533092500b604582f9084a0e4419e801b07c209f41a7806506a600b40bb83650ea9026635c86cd0e6e1b42040c0270036140c04582f906760c7c01781dd17be111424984970a56061c2bd816b0a022a1a03cc06700f2006c037808106a20cbc01981c507c102061bb806f0f1e0094040406f80de0086033801b091e008403cc36900f225a203ac7ff0bb61fe2037c78f004e019c3eb806f00ea006c0ee87a70fea1fec0ad848d10d6152203ac47b00361b144bb815b03d2116a037c027003601bc0ad87a680df006c3d3848f12ee133c037845880cf019c03a8ab300360bb41bb8b7701031ffc3a987f903ea176a03ac0670fae1e3c19f82b90fea0e7c013801b004a003c08c890d038606f40df827904320a54019825080cf019c218801b15660bb4017814f08661ef438087c5039e1f0403a857480cf019c3d380270036123c4bb8b8f121212bc097839103ee080c212816280eb05743c24067804e0774222404f86de261426240278f961ff43a98027003601d443e8391009e0c7c033809900ce137c00d887d06ee1204026808080cf006c43e802106ee086c18f82e912c6019c4ba823b12b902665008b910945009e01387a680eb1ff403a804f004e085c06e81f10142026412987f90ffe1dec290809e814300944ca4075804e1ec4013874903e6013c01382170f5a01d43d98521013203743d9877504a6027e11e86a481332e4c15082c880eb006c079848e809f1f2c06e804e80cf07bc40a89290a7d013e3a98027009e006c43e821700ce01d43d387fd0fea0ddc240804d0102137c3fd8897012710f43c74075803621f41bb8481009a10e426f807501261d0c3ad852f0eb9024e0f780810f02204c2c98808810307bc28b840d085e0f9c29a856d10f6027c43c827103320d1203ac7b30e921dd43d882730f55019e00d887d06ee140c165831f06c2019c3d380750e9e1d643ad87551772127435c81c90b72003404040758fea1ff40f7801b0a06150c1b084f310fa0ddc165848100ea10f4017830701261fec48f84e10c321a9c2f1844f08d61fda049c1370b9a10bc578870c80eb00941b0878b0f2622440d786be80cf006c1b0887d07220e14281831f08820c04214833b005e125c1d781770f4e00940908744809f1f2c00d80330ff2019c027807501421d4c07b87f5014207c4336840d026a110c3b9407580ea019a027c0270f5a009c3a48067004e013a03ac3ff009301240ec404f8f6207cc21f81a3009d019e3e587530ff20374033802700ea02643d8878110261194049409980ce009c03a80a10ffe02643bd404f809e1eca03ac7fd0f4e00943fd87f501fa1e3a033c0dd0666019c00d8441005e0c642774067804e019c03a87b101ef1e04409809383de146203ac09300cf133c07b89e8804f01d421a807500361e541ff8027088600bc019806680eb006c0a38075063e2e5c06541478036056c03ac0750ff104fe0a18561138204a446c8189042903f621e8b3701f904be24780f787220e1400d81a506b903ce267802081bb00cc00d407580ea0d1c00d40758ea601d421a844300ea037406383ff00360a4c56e818303120a6c52d8795004e059c1fb40dd834601d63fe80750f96028404c87fe814b070c1f340a1890221aa049c1f3091e0ddc2ed87fe812327040a1805a81030b2c17382ab06a625d203ac0c70902006c267802f091e0d741bb83850722008421482e7004e26f41b78067087a2cdc277825f0b9a0fba033c29315ba060c0c48bd907ed013e23287a90f620fcc3d740278bda031200dc7310036110c01384370035009e0b480270232006c2638067094e08fc0278067010a1dec01381f50232131c5d7801b087a0a142bd823b0c5e1f5c00481af0d95019e0138067009e131c08c80750ea501ee1a9863b055501d61cc8b5d003611d414384d7006202844544067804e01d43eb804f0036110400d806700e710f426f406783ea12042a8853500ce169c30d87cb0fea1fec4cd891f00e608f41bb82eb0ef501d60278027003611045d7807501ba1d843b68767177209fa03ac01b009e110401387d700ea123c476837707220bec21283d512ea2304283850d0a3e08ec40a87ca80eb1fd4039c7cb0ff62ee436540678f961fd409b87fa809f009c00d8baf0ea607d43fc889d10f613b429a402782d2006c263804f004e2ebc03384db00362ebc263897703aa080c20b4067809e006c013843d050a1e9c02ac1a706cd009e02780750f4e08fc263801b004e024406487cb003624bc03983770592293c1638a7b061a0f141e3807b0fae097c3fa87fb0d961ffc27081470ef600c4384806700aa024c340407380e61dec01880810fea07cc3fd86cb0e12247c30d842c810307cc3fd86030fe901d63d3801b175e10f426380c9091e0ddc3e587530fae097c1fa8080809f131c00d8075009e129c00d848f12ee0ddc0f4886b0882071c2ed860f10ba1384436404f975e01d4013804f0f7e1d2c3dd87b50f821f1429081f30395)) (q (ReplayFast.packedGroup 6 0x33c21d87d7021600cc3bd80690ea62c0409684390ff6073411285bd0d960b4419587f482170d6c59540cf80c61e3c3fe837b08761f5c06786cb08721fec0e6835b0c562e840f480f195c21fd2067c2831655018e3c7802101e2063431c80630a4e115c49340638c7204b441181e9031a018c51389270a3e033c3fb87fd0fae1fd41bd88af0c321342067c82303d200bc21f87f70ff61c240e6800b02ba1872031c639025a018c3fb87fd0fae1b2c1bd8449019e2efc2e084711395018e31c812d104607a4017843f0d96001c03189ef0b1607343d086130e1903c63c78b37085e00bc3378708819f19ac3654063800e03fa01dc37b0b5500863f980330076033c039877b004221ac3ff83d1118e042c1e8820714de22943fd4021807600cc067877b0ffe008403187cb00d21d4a010c3d100e600843e540cf807600cc07880cf10461dec103878f0fce003c3ff83d116661d4a078c7e700761e3c01980cf0ef6208c0f487ff01e229f41e8800f16661d3411e891901fe1692078c7cb02461ff2067c03b0f1e21ac55a403b806600ec06787d7118e10fc02484350242081c078877b07a201cc435810b8ea617d43fe40f183d210d4039886b10ee1dc41bf81c6819f00ec019878f0ef6033c4118207118e00bc3ff83d101e21fbc3a8870700162a0a078c3d10e121d4c0058b32819f21ac463802f019e0f4407887ef0bea03f65f2875081e318c43fe40cf90d61994392403b806600ec1f187ff04a61f2c3bd83d100e608f43eb843501fa1aa43fc87f5093e096201dc7ff00661e3c1f1804d0232094c01781370902063441186390ef607a409687cb07a208f448c88a1162e1a842d2859f080609dc0c0857f0bae160c2ce80cf14be16042a983e9076203c41af837d02161c1c01d80fe826f00cc3c787ff0ef61f2c11e886b0fae12d442b412f8d96194c3fe40c185b204ec215402b8bda296c0a5802b01820efc5de412386f62282090c1290256067c0ac8189052a296c0dd41018c860aea04dc2070136185207eca1f035a12ba07bc3830a7503ce1ad822881d3084454d8b01033e0e8c05340e380120b4c29a8881057a268c24340e1869e28fc1a840dd94ae10ba06ac1d3037903261898686818f0ddc108845d1601030e1cd8350814b10fc1ef40a3862626c2050c34f0d0a0d4204fc42f0b9215dc153408b85a2022a04cc31315f1024e16c85e0811714e42f08889176901e616c877680e72e3c065402d8f96008c221802d0ef6008c01887d70e120034037c01b0fe6016629c88890a8a228c5a18b2480471e3c0378023086a0b8c08c843f00b205ea037c78f005a1dec0118031087e1e9c38487fb001601e2011c78f004601bc3eb800f000617642df8b4300e61fea040c4330fe901ce01280478ffe13bc21c8328804701bc016877b004600c43eb87a70f1e1ff40408b2d06822d3c3fc80470ff5008e04984c7005a1dec018806f0fae1e9c3fc878f0e122cb43fd84390fee008c17f808b00e61d4a049c02d0ef600c403780818fae1e9c3c7870906822cb43fa87fb0cf210e43fb40778a5a13ba022c2e3003629dc162840f0202109c0224023801e006c32b842f03862d141a9808d018202e406181010046157c0934073801e0dfc0f9864f08362aa42b2404796be0bec0718080808b0ef42118076805b1f2c022802d00de011c171850300e610ec59b4073888629dc21783770bae299406a878e808f0114016804700ba018622181c480bb10ec26f4045805a155c01682e3008a140c0378435018e04140398b6314ee0b14070843f06ee0c84017806100ba189c11a837104da0adc1f683fb011e2d340f3825b0a9e14340f488a10ffd01ce3d3804985c6006c16382c5081e01ac1d4806100ba04ac05185dc808b01bc01682e3018e012453b82c508760ddc1ce8035008a0d4c4fc83430bae10bc59b84df12e60acc56d4049805a031c03780470f4e0b8c16382c508760ddc2078b3709be00d44b9804505660d4c4fc850d0a0e0d0c11d84910bb204ac2d381b6808f00b403782e3018e0b1c1628377006a2fa4022c40f05c60cc415b8327060a011450d831a805b1f2c024806f005a1f5c049805f013e10f40398b37096601bc0348119018e1d4c04c82010ffa011c0f8837701a5027e01680490fae01bc3c78093804a137c21884390ff60d6c22681cd026a227c431404980921f5c049805e81331e3c21b87f4812701bc0348753018e01bc19683771605017e592878e809300b43eb800f0b6100b602f87a70126026403787d700d200b45b585d3062e2d54063804901321e3a016cb55018e1d1c01680c8812702640498b36813301bc3eb8b2d00d202643a987fb01172dac2e98317052e0e341a0843909be2974294808b05f5026603787d7165a02465958b3680f30734331405f80f202443db878700de11043e080690e96031c581837700be011a048c341018e02445aa878f087a050c01a802d17ae04a42b081e916d623a4052893c81231f5c0378069018e1e3c04880630ea502460a181291382031c04c8035012204fc03080a3059102664e0814302520a040178561032602e4170408b81d2020621c837517ae023c0f081e5062d01e603787a70fae01a400787530cae10bc0e1841d130501be00d87f280cf1e44012880a805b050c49781290e6a00d45e4802c8093) (q (ReplayFast.packedGroup 6 0x1d5a04dc3cb0ef618a429e856917f61d6a04cc01d118e0264020406392a2018c14d40998d9610fc21a87fd0fea03043fd408d81921fe2020c0410fcd010e344869b020e042434586910086074446a86830d1d011646b897703ee052a020c7d7003a231c0228057008101165f2804505c611ba031c2410b890106020846d0fad017600e809b0c2a081c56c8053151a2bda020c041003a235c4bb81f700ba2544090405d803a01745f287d90e9e25dc0f48a910006188c03184390fb61f8c4ed87e080c725dc0f48a91088a06840c289270a3e02ec3f1405d803a2f943a987f312ee10fc0f48a910ff61ff43fa837f0ca2247a020c26b0fad00f62df85cb169500763c78731003a1f2a013c37b10322afc18e89b113aa0b5c16a8359062209d200ec0630a36007404680310ef610fc21d84df02fa1ffa00ec027003a00f415c8111087e0db445e828b07be0d341ec80410759009e031851b0fe6007404c8063001600f4384802700ba1ffc21785d700620e843bd875306fa2992013c01d007a018c0058709086a10fc013409980c6146c21d803d0572026421f808d015e007421a803d004f1fcc01887f50ffa1fec482837b0ea6009c05c80e5097e07a4053812a8133023400e803d0876028c59b83a10ff21fcc04c875281472cdc047c42f0b921fe43fe80a30fe50236098806380c61cc201dc61f047600ea031c7cb00c610e406d406986fa0dec3b740638f9601a401e8063003a1f5c0468a6d0b1616945688803088e0b4422282610bc102363eb8a6d0b16169456889a9038602fc38487fb00620dbc485877b011e0f2c06f8541011901a63e5803d00c600743f98a6d0b16169456887d700d21dec3fb80bf176d01a603487fb0fee023605f8753011a1c22031c7cb007a29b42c585a515a2215a00ec01d00c600c433f401d8f96036c00e8063007a04ec21f84390fae1b2c19480e2828f0b6441a413b97521ffa074c76b01461dba00ec03d01b610cc25987f30d961fd429e888114da180400e406380c61f2a05ec2d90cd102d631d89e480c7015c398803d01b602d419c8062816b036c01e877b0a8a15f453685a50b0e176403180b50fe61ffc03480bd0ea502d603185870b961dec36587f3016a112403487f90ffa1d4c293821109ce03a206dc03d14da16942c580da816b0c4c2c8401d85b204ec4c482d908aa00742e180b4826f0b6409d856a81a30f1c17b40bd847a0f4453289190976034205dc37f09a102be21f8527086a02bc0ab8af3074e25bc52288df1509023601380b9026d00f63e5878f007a1f9c01688570cba1b2a01ec123007a1f9c3f9802d0e121f5c018877b001e2cb403487fb0ea61b2c2c38563168e162c2d283531352070c04680bd086602ec527413783ca281a013c0b916d6009a01ec1230fce04dc3eb87f3165a1fec21c86cb0e6200f43fb4137805a1f9a01ec2ff0079048e00d87e682232eb401a406d8f961e3c0178709001629b42c585a500da1f5c05f87f70872036e56887fa817f002c05f406d805e1c24005843f122e00bc21d87090e3e1fda027c4cf11b601b44c5402380461f2a024c4ad0fad008e010802308621e3c00d87fd0fce1fd421c87fb039a138426e86cb005e10ec3eb82d107b62c7c09680db0ea5008e3e580490c7204b441181e900461e3c0e681b513dd0126011878f0f96082c2c687f7039a00bc384800b0221008e3fd878f0f96008c031800f004201240c688230c7210cc58481e9025a249c4f781c3121613fc0274049966e018c010801b0fce10bc2bb87f7005e1c2408180808047018c011818d0042137c0918a270091048e26f801b0fce033e07186ca80c710fc3eb4023804610cc01088650093006c2a488890fee1f9c3fa802f02061c22011c865004210cc21f8837107220fc41e88350c6a14d40bb861b13d22dd409540218fe6018c01080cf00e6008c4bb88c708b2060c093812d121210e423480490ffa1b2c3fd810b14ce2ca2067c02300c610e43c7804911fa1f2a024c4d300471fcc3fb878f00c601240398023118e1fe43e58b2d0ff610cc01787f50cf21c22011c0230fad01263f987f70f1e008c0318073166e1ff43eb8049068200bc3fa844b0e110126010806300e62cdc011854b114614d430d87d700921f2c5f2875306fe048c01780ce8093003c32d87fb005e1c2422580808047008c02488c70f9501260318073086a1e3c0178049026d008e017878f086a018c0d8802300e604de59b80cf8aa216343fb87090fea249436540638fe61f9c3c7802100c6235c46380cf031a208c31c8be5029a10ec21c8431028e04dc40788050eb62c643f1414d819e018c3c78021029a063449388c70ffa04de28f8639025a208c0f4837b09a218642c18137038606d408741378a3e208c0f4818d0c720d8c10481ab00ca0c3409b414d8042018c09f80ce82972f7c18b4147892a14545cd413f8c72208c5f288c711ae2f7c0a4413786f613444ac8620819f018c46387fd0042018c09b878f036a0dec21c80cf027e1fe43fa87fb09c21a1c29884850c42132a09fc37b019e231c46b842f0a9617242fb87f50ff6180c4a0827b03d21b2c1218231037904de3c78b37036a13ba091c8d70cbe25dc1b181e903ee06e4268829b0a3e099c2d7412197be0a6a067c8c70cbe11644bb40638fe61f2c3f380630f1e) (ReplayFast.packedGroup 6 0x76c0de85fb119e092421e8437009e110459b87f505a21fec1ad893715421d4c54c87fc809f076c0f4840d025a045c217801700d202540278730812b1df437d8bed11d207e43a1404f885e15dc29a85690aa207a40ed8a7117f6018c1bd804f11d207e40fd875a809f0fdc2b980b9009d00ee3e5803b0fe5016609c82db012900ee02c803a81471fd436580091099016600b87d7036200b4365800900b1012e47d8ba4807710f422087e7086e012c04b87f30fea00ec3fe4097802e1f5a025c7e7009610dc01780170fae01c63fa870914ea0bfc3fb404f8dee1d54081875680971f9c21b81b10232013c0258b3700d701840c7850900621042030c52701da126c46f8323081e05d2025c04f086e06c429a855110f6169c0308527023a04b4025887903d208cc5678a31022e280c1488315012e2d5a030c437007f00fc398404f886e005c08287d70fe61c240068a7f0b7e017c514835b114e216a025c12d02ee046c2d680ed036606a4496401f917a0f6421d84cf06da0d3400d802f05e201ac027801e802f018400b403f81461fda01cc7f9007e1d4a00bc44301560db41a7834d0072005c203836d056e14442398bf515de0f8200bc78f0156005c21d84df06da0d341bb8435069e0f2c21f801b059614d444082bd0fd21fac05387f0807310d421d878f09be15242c187f50e121c743fb4017809600bc21d80ab0096005c21a803312fa0db400d83bb015e0e541c488bd08120f840b082b6803f0adc47388b115c5005e21d804b015600cc05280ab06da012c26f802f0066006c1a688bd06ee0e4c20483e1056e0fc41658089003e25540b78253002e1e3401c8706809710ec3c780ab086a012c05d8425084201c401883e1117902ee02580ab086a1e3c1b680bb011201c401880e7017e0d3445e839507c102fe1dd80af803622f4511897c80e3137c038404b815610fc21a878f06da012c177851107be137c2a485830fea04d405786130fed012e055897d087e006c05f804b006222f41ef8a22809710fc1b68387072622f44788429056e0fc45698089169a2bac00f804a817f0db400d80bf12fa029406088bd056e0f5c15a40c191620c2421183fb0c0a0eb2052c97d0036029451188bc817f0db41a688bd070e0e4c21483d7006902ee1b6801b01a225f415b8bf5117902be15f8710815710ec3fb84350156155c21f84df0a92160c3fa81350c261ffc3e587fb0e1217fc0bc40ab8fee1fcc21a84df087e15442a685490b06155c3fa81350c261ffc3fd87090c1a07a405583d102f102ae32284fa814f1fb427d823b094207a40e040718a4a15240388583087e029c0058613100e043a053c6ad0e06192c38640718d9a2004038870a81471fd43f386110ff1026e00d80e08133006c4f1406d80da009a011c023004d01ce0398026803b041400e40218042009a048c223053d023657f803c80d3003407f403b83e2163c5ea85a10ba2171c01d889480c710bc2e482bd054a24ea02ec5bf1451015e2a6803c808722e436540278f1e0076398801d118e00745f28753008601a4013801d011a009c00e806300ae010c3eb805d025d02363fe82ad087e25dc32a87fa804f00740318057004e021402187fd09be0e0c21c84310ff61fd410286cb00bb25dc10181f703ae0c5a02bc0570086009c046805d011f2ad43eb408d89be10ec21887f50fae01d6007808a80af0074013806317ca010c3bd875300ae01a61c187fc80af03bc3fe806900ae1f5c53885b3033600f40f480f10d9501a621f84350ff61fd45a888f880c7007404c801d118e1ff40218063001e0e0c046406380c609643eb4063808603dc3fc405d886a138a023c01b0fa9010e09180278fe61cc4013816d0039009e02e804706f6009c007801d00d21ffc591877b00c61d4c10385d3153a03543fd8b6d05a2010c3fa40638ffe248403187fb03d228ea034c047004e003c00e84f317ca1d4c1bd8b33166a2f342e18069079e0f341878569059e0b4c077821c80bb011c1bd84c7004e1fe40478313166e042c4eb4047803a009c03a804701fa0074013805d00ea011c3a982070ba62a7406a8ba30ff5011e0078921008e1fea03ac09b003a0174013837f001e25dc0f485b30ef609342fd81c3001e2a0c31283cb025a089c0c2812680bb01d402e83410fcd0176013801d00ba003c4bb81e906fe1fd427780d3012101d603a809b803a02665f2875280bb01743a94075804e007404c837f10d601d455c81e906b629bc3fd4099804e007404d843106fe131c04c409b803a25dc00e8027001e0dfc0f485b30ef6093415187e70156135433d850e8133003c4bb88d703d211642d982970ef609342fd891109862942034c37d16222a0c2f0868706ae0d54166831107a5018e5e6861b15060dfc27b84ee80af01143bc4027804e1f5a021c2070ba6255c031404185be1c5a013c04101321fcc398843b003a231c00e80570086120421a800b0e12026c26f8b6100621dec21f842f0a6a01a42e485d70c36299443b8863004e21d204dc0450039010e00e88c700862194047404380ae0ae40ca800b003a1c2459b8b6117be00c446b83ab0ef603d44fb842f00d2172402180ef01d102663f98041013209ac21d801d118e1cc4233801d12ee2f9446b81e903ee0c5c14b82430496089c0e183cb013600c43848b330e3e)))) (q (q (ReplayFast.packedGroup 6 0x1243e5406180c2000a039c02f004d018621e8be5004208dc011404f8056012c02781b100c2000c02e878f0f4e1f5c099806f0fe601cc3f3844d165501ce01581330fae000c5f58b2a80df00ac099801b0fce0b4c0398353141e1ff40f88b0d00de165a039c02b00361f9c16981330b7a1a74037c1cd06ee27a43fd406980aa1e9a030c0211516008a02ec43b0005013e025878f0056001c02587cb009a000c3d38133009e006c08084390fe61ff43fd805d0fea025c16d841480bb10c4001404f80961f2c02687a700061f9c02787f3086200ac3f387f50266001c001843b0fae10e43fd8bf700b9013e015804b009a1e9c0998007000610c404187f50ffa035c26082d909921f5c1bb858506d6043c3fd81c312f62772026c033004d012e21e80028093055419a401d886e009a001c02b09be2cdc00e80030e62032c3f3804900da1e3c5488be5000e1ff43a983830096024c3fa404b89be007459b80030e62032c3f38049027e01b2024c01d166e000c3988639028a1fd426f8b37003a000c398818d0c72051449385270ffa147c01580cb0fce208c0f482d900921fcc1bd898912361342024cb37003a000c39880cb0fce00bc2218709009e1f5a00ec0690f4d000e026802708821fec026802700061f9c00d87f30056110c56487d6800b00740134003857201340138003166e137c3848005003b10dc2208061030a007401381410095007621b8ae5088209542938ba511d2045c3998998800b00ac026802700060014384801d028a1fd416c812d0ffa11043fd89970c02110c3eb800914d900763fe87cb166e00ac21b812917ae1fd40f4801d03fa23a422181170fae070c00484e4803b1d4c59282d9163d00160248b368007013401388b7009a00ac0028027000601bc3f3400380560014001802b05a601cc3bd8005009a007426f85cb0b7e0af45178377133e1fcc05a8b2e80e700dc02688208093012426f406980aa137a01ec389015100ae015803d00ab0094020403d8056000402a8069003621ac3c787e700e61fd409a800f05a200f4043854d0c02278422986330fa101a63f980550056000436584df0f1e003c03487e7010b10e456287fa80d301a4000878f09be11a4042837706fa1d4c05c888703d22ca4007813517c6175417a408580021e3c00780730fea04d41688a21173a17a449c835503d217042e587fb14de160c2f1854d0f962ecc086845513c207b40cb809080e710c426f406989be2cac26f8aa3164d015604b802a8093235c02a402b8f4e012459b84df0d9601a43f3802b008a01b2015cb3709be01a42218437005601ae4e0818b00aa11040a18129148e0c5c0f1893d11d209740b98315042901a60a7802d00e62f5c02a40498f4e01a436580490fce006c21e802080931ff4035843d0042008c013878f087225dc31c84310ff610ec0f4812d00921fd2035c86b087a01aa038c43d00d901ae011802712ee242422c4069887a008400d88c700da1f9a031c0210f09017e1bd806280af010400b808e808300043c7403f80ae28aa01dc51308c62a4c2a44039828e1b7a01ac0410d61000600088cf03b606f413c843d006a01ac018825102ca045c09684df0c8e06f2000c09700021f2a009c0c3073601c406c8546800300e400d87e7007600e4035802f0036004c01a8105087a10dc26f85510a9a169c01f848100d21d4c0f785e7023e06cc43c826f04ae087c0cc803104c60a342cc859b027a05fc2f78001013e0e041bc830f00bd01a600d80170c1201a2035c03900361f9c01a8017087a10dc26f842f0aee01aa038c0c3141e0e6c1fc89ba80d310340f481f1110e0e6c3fe405f85fa16d201dc43d007200d400b84df003600ec3f34057883e101c20540398882017c03487f3087a10dc0ed81bd037e09e411d81e9006a137c00b87d70ff61ffc3fb87f506b6144c02b854b09f617dc1e884b70ef613840eb803880d3017c3f9843d006a1fec3ff87cb0fee07ac0bc405f806a005c3eb87f3087a137c0384059800a1b8a02bc96b00b2165201cc1db0ffa01a43654035806a005c01c81db119e2f7c12480850fae006c3f381bd03d210dc082805f0fea015c3658151015a07e404640578012015c4b5408d8ea62c543fe4085807200d4467824903b606f421b843d010a2f7c267801b002e0fdc07588d90786222c14d8353011a1f9c59b87d70e1200343fa82d1014226fc4b18505061a12a4249408d806a006c3f3842f0aee10dc21e801700d71fdc3fa870902061f5a01cc03502461f2c04b80a5007200bc3984039812e00d421e8441086e00e4052801b020a046402680310fea017c035808d0ffa0ddc0518b1506a21d4c1ec8a54814b10dc01a87f5009e1c2204ac0170e5d02363fa87fb0ffa17a427081f11239013e006808c8073006c01c8033007d00e600b8b370fae00e40178709001a2ac201ccb370a6a21ec3fc804f03d21fdc3fc8731002e00ec29d87cb0ef60ddc4438038809f046405988788077033c3eb40358fe6013c04b803b087a233c12481db037a11045ef8035005e236414d80cd00e22cdc0c38b7880e31fdc3fd80f30e1100d60ed81bd03d210dc46782490bf62f7c3fa807103b61b2c01a815113be08ac0a9826880e32e7c00480fe809f013c3f3406983f60542027c437087a025c027802f00e1013e04b803b17be) (ReplayFast.packedGroup 6 0x640048237004e00140ff820f005228d4497829a800b004411b800d0012006406a80150016009c4a9844313fa006c068801f053a10dc00286d904a60e2c1f0801d069e097c03d401f8062006609180190016048c221806c8033004411b800d0016007c00c401d801a00543af87830dfe1cc440f881b0d322072008c00b004610dc008801d005600cc05780348067002c0118443002200ac061401d803a00ae008800b0046110c0a180cb00b1007600580230886030402340118016008c008844300a2001a008c00b004600bc221801b028600c42b0803d1785002e00488c717ca25dc00581d5009a002e4bb820300122f94463801501a600fc0138639031a002c0158065035600740198a270962126450589e70a65002e004803f004e18e44bb820317ca07dc4638015008a00bc2678bdf005205240758bf3011100260058009038206f446e80690016002453780150ffe1fdc3fd800b001206f40e181c1047600ec4d584fa8013002409180110f9500d605586ac801700d4091800b03d200dc3eb87f901560234384802f016500de00587a6803f02ac381400b803e002a00ec42508420f8404d400b8012048c3c7800b003900d621a8008803b0074384403380ca00bc03e401f886e002609180090f1e110c01c87d68033231c11b800d0f8d002601c87d700721fd401a81050082009c03688c70232012c2f18009003202f43678033003e138a004c10500da01cc4638027001200dc09b801f0d95002602585e5002a013c404880b09c200242b3896509f9013e02586070e12127c0ae80a10ffd0106082806d03ba1fea01ac04f00821e9c09a8035049e025201ac0550e72033c01a83130915013e3ef80170f59010600a80410fba1e9409a804b0b06184c1d24041802e1e9a01cc0390fe900fe0ed806f02bd00e601c80910e1100e601c80750f1d00e60308037007e00bc16880410e621ddc15180390de1010601b803f005e0b44365800d02861cc4093812902ee0a04029819311d60a640478826807f00bc00082d10e561ddc3d640398286032a01bc0150fed00d6000801500cd00ae04c845e80530f0c062401588621fd42698025087a048c00a843b075e022a012c0570f4d00663d688c71019004e04387d68023004421b80870f1d004621b80130022029400b8302802710d401a87a5086e005c3c78077001a009400987e2802300d41f2400d83620104091806d086e010400881b1024601b4006801b000e110c014825f028602144e0812914b603240f18018805300a402081b102462c140364029801a004401480d500e206c4020812300da0bcc003802f0036001401581c3022a077c0f1829b030a028a015c06d088600c401f808515a6097c1f0835100920ddc2e48039057900a602080110362048c036800d005e006c221802b028602144e0812914b6032402980198e6a15e41708029078601fc00c402b83620104091806d0886001c038800d005e097c39887df0d9201e43ee4015805e013a008c1b10082048c036800d0ac2001c020825f0362048c036800d006e04143a9802b070607cc040805d110215a415e809d002a08841d980110ae202da01ac1b1013d00ae020825f0362048c03684430fc5003601580a7008206c4091806d001a110402c801b0ea6097c221803480b3050c4e0812911b226b201ac0590b1202ec02f85b7006900360158709001a01040d8812300da110c05387db00561c240068041015a06c4091806d028604a40ff89c100b60f0c05881e902ee110422180a700e21d4c049856f0fba1f8404e837706a20d340ba83cb06a6147c1e084890fca01ac3ef40ad83620104091806d088602b401540a783620104091809f886e01b2038c1b1008201c40914081817e1d4a015c02b024501063d3875300820004040404183de010404f80551022029c00b80490ef61f8457880310e1903562208081887e1f5c3c7800f00361f9c04580808133006c511809881a727b407c40a18a260282068ca2b07260b02051c0a30249002e005802a81572bc4055403d883e00f2067c05516f5033600087a6803b00bc00e40cb80362fe2053c23d014d032608981290a6e049a061c555000d030612f8006815b097c2aa40a383d2028a02cc0590e31017e1c180ac8007000c02f40bf80060e3a05dc003079102e600180dc815f000c07140ad8006182a055c003144902a60018818814f000c2f340a580062ac2051c00307cd02860018476813f000c333409380061542048c0030f71023e0ed815080ef000c03b408d800622b2043c0031569015e0018056810b050c54a893c8107076c037c143034e04a449e8373040623a2030c003080101760018534809f10f4013404b80061522024c003085d00ae0018a8e8013000c11d81bf0382070c0f484b909ea1332003c4ef0007001c001843d0f4e1e3c001802b020a008400d843b0fce066c3eb4007802e01040158009000e012c3eb80490fe60df424182a9076e1fea025c0090f9600ac020804b0005001e004802b0082000c3f380070f96012e42980fa800f010404b802b0266000c21c87fb0426010404b801b0fe600ac003891480131d4c015804f0012012a027c05d0fad012e02580030f1e013c3f3801b010a1fca027c0610f4e00943ff802b009e1dec00182d300de1fcc23c8b2a80df01843d3802b00de)) (q (ReplayFast.packedGroup 2 0xc05c80cd02861d4c58087fc8013001c012800d04be0024016400b80161e3a002c0050fe500363eb80050016110c00b80628017001408280210f4e005c0094009800a020c0104005800e00240078097000900263c78001000b1e9c00c802f002200140ff820f004e0064004800b010a078c18b400b8022) (q (ReplayFast.packedGroup 1 0x10dc2f9400180121f9c00186d1001a0b4c00580010f5e001c0028049015217242ad880f15ea0af40638758800f010c001c0070016001400680090fce) (ReplayFast.packedGroup 0 0x58441000e002c00180090fce00140068001016a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18691 : (runProg 6 (evenMask 217) (s18691,get4 s18691 0) p18691).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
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
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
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
  intro h3 h9 h21 h37 h50 h51 h57 h66 h67 h73 h74 h85 h101 h114 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u16 := (R (R (R (R Z6461 u21 21) u37 37) u85 85) u101 101)
  have u80 := (R (R (R (R Z6462 u21 21) u37 37) u85 85) u101 101)
  have u64 := (R (R (R (R Z6463 u21 21) u37 37) u85 85) u101 101)
  have u128 := (R (R (R (R Z6464 u21 21) u37 37) u85 85) u101 101)
  have u69 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81) u97 97)
  have u5 := (R u69 Z194 69)
  have good : Claims4 f s18691 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z7673 u21 21) u85 85),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1396,(R u48 Z2407 48),Z3799⟩,⟨(R u74 Z498 74),(R u96 Z1603 96),Z2787,Z4748⟩,⟨(R u49 (R u1 Z846 1) 49),Z1944,Z3135,(R (R Z6963 u37 37) u101 101)⟩,⟨(R Z1174 u21 21),Z2207,Z3465,(R (R Z7432 u21 21) u85 85)⟩⟩,⟨⟨⟨Z186,(R (R Z7697 u37 37) u101 101),Z186,Z186⟩,(R u32 Z1425 32),(R u112 Z2474 112),Z3856⟩,⟨Z544,(R u49 (R u1 Z1679 1) 49),Z2852,Z5537⟩,⟨(R (R Z962 u3 3) u51 51),(R Z2024 u101 101),Z3222,(R (R Z7010 u37 37) u101 101)⟩,⟨(R u96 Z1235 96),Z2234,Z3555,(R (R Z7541 u37 37) u101 101)⟩⟩,⟨⟨⟨(R u69 Z275 69),(R (R Z7769 u37 37) u101 101),(R u69 Z275 69),(R u69 Z275 69)⟩,Z1498,(R u114 (R u113 Z2557 113) 114),Z4011⟩,⟨(R u74 Z605 74),Z1796,(R u114 Z2987 114),Z6796⟩,⟨Z1017,Z2084,Z3321,(R (R Z7151 u37 37) u101 101)⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),(R u112 Z2280 112),Z3642,(R (R Z7609 u37 37) u101 101)⟩⟩,⟨⟨⟨(R u69 Z342 69),(R (R Z7806 u37 37) u101 101),(R u69 Z342 69),(R u69 Z342 69)⟩,(R u96 Z1549 96),(R u49 Z2682 49),Z4463⟩,⟨(R u74 Z702 74),Z1847,Z3054,Z6842⟩,⟨Z1134,Z2164,Z3384,(R (R Z7345 u37 37) u101 101)⟩,⟨(R u74 Z1349 74),(R Z2345 u101 101),Z3756,(R (R Z7649 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z7680 u21 21) u85 85),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1401,(R u112 Z2429 112),Z3813⟩,⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R u96 Z1607 96),(R Z2809 u51 51),Z5202⟩,⟨Z897,(R Z1974 u101 101),(R (R Z3153 u117 117) u121 121),(R (R (R (R Z6974 u21 21) u37 37) u85 85) u101 101)⟩,⟨Z1191,Z2219,Z3493,(R (R Z7501 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z7709 u37 37) u101 101),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u96 Z1444 96),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3863⟩,⟨(R (R Z560 u67 67) u73 73),(R Z1735 u50 50),Z2876,Z5743⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z2029 u101 101),Z3251,(R (R Z7087 u37 37) u101 101)⟩,⟨(R u96 Z1242 96),Z2238,Z3591,(R (R Z7572 u21 21) u85 85)⟩⟩,⟨⟨⟨Z288,(R (R Z7773 u37 37) u101 101),Z288,Z288⟩,Z1505,Z2645,Z4035⟩,⟨Z634,(R (R (R Z1817 u67 67) u97 97) u115 115),Z3009,(R (R Z6819 u21 21) u85 85)⟩,⟨Z1022,Z2110,Z3326,(R (R Z7320 u21 21) u85 85)⟩,⟨Z1312,(R u112 Z2287 112),Z3649,(R (R Z7634 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z379 u16 16),(R (R Z7810 u37 37) u101 101),(R Z379 u16 16),(R Z379 u16 16)⟩,(R u96 Z1559 96),Z2734,Z4583⟩,⟨(R u74 Z716 74),Z1852,(R Z3099 u128 128),Z6850⟩,⟨Z1141,(R u74 Z2169 74),Z3424,(R (R Z7372 u37 37) u101 101)⟩,⟨Z1360,(R u48 Z2361 48),Z3762,(R (R Z7654 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R Z61 u10 10),(R (R Z7686 u21 21) u85 85),(R Z61 u10 10),(R Z61 u10 10)⟩,Z1406,(R u112 Z2433 112),Z3830⟩,⟨Z512,(R u96 Z1644 96),Z2833,Z5241⟩,⟨(R Z908 u50 50),Z1995,Z3158,(R (R Z6984 u37 37) u101 101)⟩,⟨(R Z1197 u85 85),Z2226,Z3501,(R (R Z7507 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R (R Z7733 u37 37) u101 101),(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,(R u96 Z1451 96),(R u114 (R u113 Z2549 113) 114),Z3870⟩,⟨Z565,(R u114 Z1750 114),(R Z2892 u128 128),Z6721⟩,⟨Z991,(R u112 Z2058 112),(R Z3258 u128 128),(R (R (R (R Z7110 u21 21) u37 37) u85 85) u101 101)⟩,⟨Z1254,(R u48 Z2243 48),Z3616,(R (R Z7576 u21 21) u85 85)⟩⟩,⟨⟨⟨Z310,(R (R Z7798 u37 37) u101 101),Z310,Z310⟩,(R Z1516 u85 85),(R (R Z2650 u50 50) u51 51),Z4115⟩,⟨(R (R Z644 u5 5) u9 9),Z1821,(R (R Z3025 u51 51) u57 57),(R (R Z6826 u21 21) u85 85)⟩,⟨Z1027,(R (R (R Z2135 u73 73) u97 97) u121 121),Z3333,(R (R Z7334 u21 21) u85 85)⟩,⟨(R u74 Z1336 74),Z2314,Z3699,(R (R Z7639 u21 21) u85 85)⟩⟩,⟨⟨⟨Z391,(R (R Z7814 u37 37) u101 101),Z391,Z391⟩,(R u32 Z1575 32),Z2744,Z4643⟩,⟨(R Z749 u16 16),Z1859,(R Z3104 u128 128),(R (R Z6859 u37 37) u101 101)⟩,⟨(R Z1145 u85 85),(R u74 Z2177 74),Z3433,(R (R Z7376 u37 37) u101 101)⟩,⟨Z1375,(R u112 Z2378 112),Z3767,(R (R Z7659 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨Z159,Z7691,Z159,Z159⟩,Z1411,(R u112 Z2437 112),Z3850⟩,⟨(R (R Z534 u3 3) u9 9),(R u96 Z1652 96),(R Z2838 u115 115),Z5266⟩,⟨Z936,Z2010,(R Z3206 u128 128),Z6998⟩,⟨(R u32 Z1206 32),Z2230,Z3512,(R (R Z7523 u37 37) u101 101)⟩⟩,⟨⟨⟨Z262,(R (R Z7744 u37 37) u101 101),Z262,Z262⟩,(R u96 Z1458 96),(R u114 (R u113 Z2553 113) 114),Z3885⟩,⟨(R u74 Z593 74),Z1765,(R (R Z2968 u50 50) u57 57),(R (R Z6767 u21 21) u85 85)⟩,⟨Z999,(R u112 Z2067 112),Z3317,(R (R Z7117 u21 21) u85 85)⟩,⟨Z1281,(R u112 Z2273 112),Z3633,(R (R Z7597 u37 37) u101 101)⟩⟩,⟨⟨⟨(R u69 Z328 69),(R (R Z7802 u37 37) u101 101),(R u69 Z328 69),(R u69 Z328 69)⟩,(R u32 Z1521 32),(R u114 Z2668 114),Z4359⟩,⟨(R u69 Z659 69),Z1828,(R (R Z3047 u115 115) u121 121),Z6830⟩,⟨Z1041,Z2142,Z3352,(R (R Z7340 u21 21) u85 85)⟩,⟨Z1340,Z2333,Z3706,(R (R Z7645 u21 21) u85 85)⟩⟩,⟨⟨(R Z403 u80 80),(R u96 Z1599 96),(R Z2757 u50 50),Z4711⟩,⟨(R Z773 u80 80),Z1870,(R Z3126 u57 57),(R (R Z6924 u37 37) u101 101)⟩,⟨Z1154,Z2198,Z3443,(R (R Z7425 u21 21) u85 85)⟩,⟨Z1389,(R u112 Z2388 112),Z3774,(R (R (R (R Z7663 u21 21) u37 37) u85 85) u101 101)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R Z7675 u21 21) u85 85),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,Z1397,(R u48 Z2408 48),Z3800⟩,⟨(R u74 Z501 74),(R u96 Z1604 96),Z2789,Z4778⟩,⟨(R u49 (R u1 Z850 1) 49),Z1963,Z3141,(R (R Z6971 u21 21) u85 85)⟩,⟨Z1180,Z2209,Z3488,Z7434⟩⟩,⟨⟨⟨Z187,Z7699,Z187,Z187⟩,(R u32 Z1426 32),(R u112 Z2477 112),Z3857⟩,⟨Z548,Z1712,Z2867,Z5595⟩,⟨Z967,(R Z2025 u101 101),Z3223,(R (R Z7013 u37 37) u101 101)⟩,⟨(R u96 Z1236 96),Z2235,Z3559,(R (R Z7542 u37 37) u101 101)⟩⟩,⟨⟨⟨(R u69 Z276 69),(R (R Z7770 u37 37) u101 101),(R u69 Z276 69),(R u69 Z276 69)⟩,Z1499,(R u114 (R u113 Z2558 113) 114),Z4015⟩,⟨(R u74 Z606 74),(R (R Z1812 u97 97) u115 115),(R u114 Z2990 114),(R (R Z6798 u37 37) u101 101)⟩,⟨Z1018,(R (R Z2107 u9 9) u57 57),Z3322,(R (R Z7295 u21 21) u85 85)⟩,⟨Z1307,(R u112 Z2281 112),Z3644,(R (R Z7610 u37 37) u101 101)⟩⟩,⟨⟨⟨Z346,(R (R Z7807 u37 37) u101 101),Z346,Z346⟩,(R u96 Z1556 96),(R u49 Z2686 49),Z4483⟩,⟨(R u74 Z704 74),Z1848,Z3066,Z6845⟩,⟨Z1137,(R u74 Z2166 74),Z3385,(R (R Z7354 u37 37) u101 101)⟩,⟨(R u74 Z1350 74),(R Z2346 u101 101),Z3759,(R (R Z7650 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z7681 u21 21) u85 85),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1402,(R u112 Z2430 112),Z3820⟩,⟨(R u74 (R Z508 u73 73) 74),(R u96 Z1608 96),(R Z2810 u51 51),Z5216⟩,⟨(R Z905 u50 50),(R Z1975 u101 101),(R Z3155 u117 117),(R (R Z6976 u21 21) u85 85)⟩,⟨Z1192,Z2223,Z3495,(R (R Z7502 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z7710 u37 37) u101 101),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u96 Z1445 96),(R u49 Z2500 49),Z3866⟩,⟨(R (R Z562 u67 67) u73 73),(R Z1736 u50 50),(R Z2887 u128 128),Z6717⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z2030,Z3252,(R (R Z7095 u21 21) u85 85)⟩,⟨(R u96 Z1244 96),Z2239,Z3613,(R (R Z7573 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z299 u66 66),(R (R Z7774 u37 37) u101 101),(R Z299 u66 66),(R Z299 u66 66)⟩,Z1508,Z2647,Z4039⟩,⟨(R (R Z639 u5 5) u9 9),Z1818,(R (R Z3020 u51 51) u57 57),(R (R (R (R Z6821 u21 21) u37 37) u85 85) u101 101)⟩,⟨Z1023,(R (R Z2131 u73 73) u97 97),Z3327,(R (R Z7324 u37 37) u101 101)⟩,⟨Z1314,Z2295,Z3651,(R (R (R (R Z7635 u21 21) u37 37) u85 85) u101 101)⟩⟩,⟨⟨⟨Z380,(R (R Z7811 u37 37) u101 101),Z380,Z380⟩,(R u96 Z1560 96),Z2737,Z4587⟩,⟨(R Z721 u80 80),Z1853,(R Z3100 u128 128),Z6852⟩,⟨(R Z1142 u85 85),Z2170,Z3427,(R (R Z7373 u37 37) u101 101)⟩,⟨Z1363,(R u112 Z2375 112),Z3763,(R (R Z7655 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z7687 u21 21) u85 85),Z141,Z141⟩,Z1408,(R u112 Z2434 112),Z3842⟩,⟨Z519,(R u96 Z1645 96),(R (R Z2834 u115 115) u117 117),Z5255⟩,⟨Z920,Z1996,Z3163,Z6992⟩,⟨(R Z1198 u85 85),Z2227,Z3503,(R (R Z7509 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R (R Z7741 u37 37) u101 101),(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,(R u96 Z1452 96),(R u114 (R u113 Z2550 113) 114),Z3875⟩,⟨Z574,(R u114 Z1752 114),Z2946,(R (R Z6723 u37 37) u101 101)⟩,⟨Z992,(R u112 Z2061 112),(R Z3260 u128 128),(R (R Z7111 u21 21) u85 85)⟩,⟨(R (R Z1278 u9 9) u57 57),(R u48 Z2260 48),Z3617,(R (R Z7577 u21 21) u85 85)⟩⟩,⟨⟨⟨Z320,(R (R Z7799 u37 37) u101 101),Z320,Z320⟩,(R Z1517 u85 85),(R (R Z2651 u50 50) u51 51),Z4119⟩,⟨(R u69 Z646 69),Z1822,Z3035,(R (R Z6827 u21 21) u85 85)⟩,⟨Z1029,Z2136,Z3337,(R (R (R (R Z7335 u21 21) u37 37) u85 85) u101 101)⟩,⟨Z1337,(R Z2319 u37 37),Z3701,(R (R Z7641 u21 21) u85 85)⟩⟩,⟨⟨⟨Z392,(R (R Z7815 u37 37) u101 101),Z392,Z392⟩,(R u32 Z1576 32),Z2750,Z4659⟩,⟨Z761,Z1863,Z3105,(R (R Z6860 u37 37) u101 101)⟩,⟨(R Z1146 u85 85),(R u74 Z2180 74),Z3434,(R (R Z7399 u21 21) u85 85)⟩,⟨Z1376,(R u112 Z2385 112),Z3769,(R (R (R (R Z7660 u21 21) u37 37) u85 85) u101 101)⟩⟩⟩,⟨⟨⟨⟨(R Z164 u3 3),Z7692,(R Z164 u3 3),(R Z164 u3 3)⟩,Z1412,(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3852⟩,⟨(R Z535 u9 9),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z2839 u115 115) u117 117),Z5286⟩,⟨Z941,Z2020,(R Z3208 u128 128),Z6999⟩,⟨(R u32 Z1209 32),Z2231,Z3540,(R (R Z7531 u37 37) u101 101)⟩⟩,⟨⟨⟨Z264,(R (R Z7745 u37 37) u101 101),Z264,Z264⟩,Z1466,(R u114 (R u113 Z2554 113) 114),Z3975⟩,⟨(R u74 Z594 74),(R (R Z1788 u3 3) u51 51),(R (R Z2970 u50 50) u57 57),Z6770⟩,⟨Z1005,(R u112 Z2073 112),Z3318,(R (R Z7129 u37 37) u101 101)⟩,⟨(R (R Z1301 u73 73) u81 81),(R u112 Z2274 112),Z3637,(R (R Z7606 u37 37) u101 101)⟩⟩,⟨⟨⟨(R u69 Z329 69),(R (R Z7803 u37 37) u101 101),(R u69 Z329 69),(R u69 Z329 69)⟩,(R u96 Z1546 96),(R u114 Z2669 114),Z4363⟩,⟨Z660,Z1834,(R (R Z3049 u115 115) u121 121),(R (R Z6831 u37 37) u101 101)⟩,⟨Z1095,Z2144,Z3357,(R (R Z7341 u21 21) u85 85)⟩,⟨(R u74 Z1341 74),Z2334,Z3708,(R (R Z7646 u21 21) u85 85)⟩⟩,⟨⟨(R Z404 u80 80),(R u96 Z1600 96),(R Z2759 u50 50),Z4715⟩,⟨(R Z774 u80 80),Z1924,(R Z3130 u57 57),(R (R Z6934 u21 21) u85 85)⟩,⟨Z1165,Z2203,Z3445,(R (R (R (R Z7426 u21 21) u37 37) u85 85) u101 101)⟩,⟨Z1390,(R u112 Z2389 112),Z3793,(R (R (R (R Z7664 u21 21) u37 37) u85 85) u101 101)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),(R (R Z7676 u21 21) u85 85),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1398,(R u48 Z2410 48),Z3806⟩,⟨(R u74 Z504 74),(R u96 Z1605 96),Z2801,Z4802⟩,⟨Z883,Z1968,Z3147,(R (R Z6972 u21 21) u85 85)⟩,⟨Z1181,Z2217,Z3489,(R (R Z7489 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R (R Z7706 u37 37) u101 101),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u32 Z1432 32),(R u112 Z2478 112),Z3860⟩,⟨Z557,Z1727,Z2869,Z5662⟩,⟨(R (R Z984 u81 81) u115 115),(R Z2026 u101 101),(R Z3235 u64 64),(R (R Z7015 u37 37) u101 101)⟩,⟨(R u96 Z1238 96),Z2236,Z3560,(R (R Z7568 u21 21) u85 85)⟩⟩,⟨⟨⟨(R u69 Z277 69),(R (R Z7771 u37 37) u101 101),(R u69 Z277 69),(R u69 Z277 69)⟩,Z1502,(R u114 Z2574 114),Z4019⟩,⟨(R Z616 u80 80),(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z2995 u121 121),(R (R Z6806 u21 21) u85 85)⟩,⟨Z1019,(R (R Z2108 u9 9) u57 57),Z3323,(R (R Z7308 u21 21) u85 85)⟩,⟨Z1309,(R u112 Z2285 112),Z3645,(R (R Z7611 u37 37) u101 101)⟩⟩,⟨⟨⟨(R Z351 u67 67),(R (R Z7808 u37 37) u101 101),(R Z351 u67 67),(R Z351 u67 67)⟩,(R u96 Z1557 96),(R u49 Z2692 49),Z4511⟩,⟨(R u74 Z714 74),Z1850,(R Z3075 u64 64),Z6846⟩,⟨Z1138,Z2167,Z3394,(R (R Z7362 u37 37) u101 101)⟩,⟨(R u74 Z1352 74),(R Z2347 u101 101),Z3760,(R (R Z7651 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z7683 u21 21) u85 85),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1403,(R u112 Z2431 112),Z3821⟩,⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R (R u32 (R Z1642 u16 16) 32) u64 64),(R Z2813 u51 51),Z5223⟩,⟨(R Z906 u50 50),Z1977,(R (R Z3156 u117 117) u121 121),(R (R Z6979 u21 21) u85 85)⟩,⟨Z1193,Z2224,Z3496,(R (R Z7503 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z192 u67 67),(R (R Z7711 u37 37) u101 101),(R Z192 u67 67),(R Z192 u67 67)⟩,(R u96 Z1446 96),(R u49 Z2501 49),Z3868⟩,⟨(R Z563 u67 67),(R Z1737 u50 50),(R Z2890 u128 128),(R (R Z6719 u21 21) u85 85)⟩,⟨Z989,(R u48 Z2041 48),Z3254,(R (R Z7099 u37 37) u101 101)⟩,⟨(R u96 Z1245 96),Z2240,Z3614,(R (R Z7574 u21 21) u85 85)⟩⟩,⟨⟨⟨Z300,(R (R Z7775 u37 37) u101 101),Z300,Z300⟩,Z1511,Z2648,Z4043⟩,⟨(R (R Z640 u5 5) u9 9),Z1819,(R (R Z3021 u51 51) u57 57),(R (R Z6823 u21 21) u85 85)⟩,⟨Z1024,(R (R (R Z2133 u73 73) u97 97) u121 121),Z3328,(R (R Z7332 u21 21) u85 85)⟩,⟨Z1316,Z2302,Z3684,(R (R Z7637 u21 21) u85 85)⟩⟩,⟨⟨⟨Z386,(R (R Z7812 u37 37) u101 101),Z386,Z386⟩,(R u96 Z1561 96),Z2742,Z4611⟩,⟨Z724,Z1854,(R Z3101 u128 128),Z6854⟩,⟨(R Z1143 u85 85),(R u74 Z2171 74),Z3428,(R (R Z7374 u37 37) u101 101)⟩,⟨Z1371,(R u112 Z2376 112),Z3764,(R (R Z7657 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨Z156,Z7688,Z156,Z156⟩,Z1409,(R u112 Z2435 112),Z3847⟩,⟨Z531,(R u96 Z1648 96),(R (R Z2835 u115 115) u117 117),Z5263⟩,⟨(R u114 Z924 114),(R Z1998 u37 37),Z3193,(R (R Z6993 u37 37) u101 101)⟩,⟨(R Z1200 u85 85),Z2228,Z3505,(R (R Z7511 u21 21) u85 85)⟩⟩,⟨⟨⟨(R (R (R u69 Z244 69) u85 85) u101 101),(R (R Z7742 u37 37) u101 101),(R (R (R u69 Z244 69) u85 85) u101 101),(R (R (R u69 Z244 69) u85 85) u101 101)⟩,(R u96 Z1456 96),(R u114 (R u113 Z2551 113) 114),Z3880⟩,⟨(R (R Z588 u10 10) u16 16),(R u114 Z1755 114),Z2962,Z6729⟩,⟨Z993,(R u112 Z2064 112),(R Z3261 u128 128),(R (R Z7112 u21 21) u85 85)⟩,⟨(R (R Z1279 u9 9) u57 57),(R u48 Z2261 48),Z3619,(R (R Z7580 u37 37) u101 101)⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),(R (R Z7800 u37 37) u101 101),(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,(R Z1518 u85 85),(R (R Z2652 u50 50) u51 51),Z4207⟩,⟨(R u69 Z653 69),Z1824,Z3044,(R (R Z6828 u21 21) u85 85)⟩,⟨Z1034,Z2138,Z3339,(R (R Z7337 u21 21) u85 85)⟩,⟨Z1338,Z2327,Z3703,(R (R Z7643 u21 21) u85 85)⟩⟩,⟨⟨⟨(R Z400 u80 80),(R (R Z7816 u37 37) u101 101),(R Z400 u80 80),(R Z400 u80 80)⟩,(R u32 Z1579 32),Z2754,Z4667⟩,⟨(R Z771 u80 80),Z1865,Z3109,(R (R Z6861 u37 37) u101 101)⟩,⟨Z1147,(R u74 Z2181 74),Z3437,(R (R Z7411 u21 21) u85 85)⟩,⟨Z1380,(R u112 Z2386 112),Z3771,(R (R (R (R Z7661 u21 21) u37 37) u85 85) u101 101)⟩⟩⟩,⟨⟨⟨⟨(R Z165 u3 3),Z7694,(R Z165 u3 3),(R Z165 u3 3)⟩,(R u32 Z1419 32),(R u112 Z2472 112),Z3854⟩,⟨(R (R Z536 u3 3) u9 9),(R u49 (R u1 Z1669 1) 49),Z2840,Z5455⟩,⟨(R (R Z959 u3 3) u51 51),Z2021,(R Z3210 u128 128),(R (R Z7001 u37 37) u101 101)⟩,⟨(R u96 Z1229 96),Z2232,Z3542,(R (R Z7539 u37 37) u101 101)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z7746 u37 37) u101 101),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1485,(R u114 (R u113 Z2555 113) 114),Z3983⟩,⟨(R u74 Z595 74),(R (R Z1789 u3 3) u51 51),(R (R Z2971 u50 50) u57 57),(R (R Z6771 u37 37) u101 101)⟩,⟨Z1015,(R u112 Z2074 112),Z3319,(R (R Z7148 u37 37) u101 101)⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),(R u112 Z2275 112),Z3639,(R (R Z7607 u37 37) u101 101)⟩⟩,⟨⟨⟨(R u69 Z330 69),(R (R Z7804 u37 37) u101 101),(R u69 Z330 69),(R u69 Z330 69)⟩,(R u96 Z1547 96),Z2673,Z4375⟩,⟨(R Z667 u73 73),Z1845,(R (R Z3051 u115 115) u121 121),Z6833⟩,⟨Z1114,(R Z2158 u10 10),Z3372,(R (R Z7342 u21 21) u85 85)⟩,⟨(R u74 Z1343 74),Z2340,Z3713,(R (R Z7647 u21 21) u85 85)⟩⟩,⟨⟨(R Z405 u80 80),(R u96 Z1601 96),(R u114 Z2778 114),Z4719⟩,⟨(R Z775 u80 80),Z1941,(R Z3131 u57 57),(R (R Z6947 u21 21) u85 85)⟩,⟨Z1167,Z2204,Z3446,(R (R Z7428 u21 21) u85 85)⟩,⟨Z1394,(R u112 Z2390 112),Z3794,(R (R (R (R Z7665 u21 21) u37 37) u85 85) u101 101)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),(R (R Z7679 u21 21) u85 85),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1400,(R u112 Z2428 112),Z3810⟩,⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R u96 Z1606 96),Z2803,Z5091⟩,⟨Z895,(R Z1973 u101 101),(R (R Z3152 u117 117) u121 121),(R (R Z6973 u21 21) u85 85)⟩,⟨Z1184,Z2218,Z3491,(R (R Z7493 u37 37) u101 101)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R Z7708 u37 37) u101 101),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u96 Z1440 96),(R u112 Z2481 112),Z3861⟩,⟨(R (R Z559 u67 67) u73 73),(R Z1733 u50 50),Z2870,Z5677⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z2027 u101 101),Z3248,(R (R Z7060 u37 37) u101 101)⟩,⟨(R u96 Z1241 96),Z2237,Z3561,(R (R (R (R Z7570 u21 21) u37 37) u85 85) u101 101)⟩⟩,⟨⟨⟨(R u69 Z281 69),(R (R Z7772 u37 37) u101 101),(R u69 Z281 69),(R u69 Z281 69)⟩,Z1504,Z2628,Z4023⟩,⟨Z618,(R (R (R Z1815 u67 67) u97 97) u115 115),Z2999,(R (R Z6810 u37 37) u101 101)⟩,⟨Z1021,(R (R Z2109 u9 9) u57 57),Z3325,(R (R Z7312 u37 37) u101 101)⟩,⟨Z1311,(R u112 Z2286 112),Z3647,(R (R Z7633 u21 21) u85 85)⟩⟩,⟨⟨⟨Z354,(R (R Z7809 u37 37) u101 101),Z354,Z354⟩,(R u96 Z1558 96),(R (R Z2705 u21 21) u37 37),Z4563⟩,⟨(R u74 Z715 74),Z1851,Z3080,(R (R Z6848 u37 37) u101 101)⟩,⟨Z1139,Z2168,Z3422,(R (R Z7371 u37 37) u101 101)⟩,⟨Z1355,Z2348,Z3761,(R (R (R (R Z7652 u21 21) u37 37) u85 85) u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z7685 u21 21) u85 85),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1404,(R u112 Z2432 112),Z3823⟩,⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R u96 Z1643 96),Z2823,Z5229⟩,⟨(R Z907 u50 50),Z1984,(R (R Z3157 u117 117) u121 121),Z6982⟩,⟨(R Z1195 u85 85),Z2225,Z3500,(R (R (R (R Z7504 u21 21) u37 37) u85 85) u101 101)⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z7719,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,(R u96 Z1450 96),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z3869⟩,⟨(R (R Z564 u67 67) u73 73),Z1749,(R Z2891 u128 128),Z6720⟩,⟨Z990,(R u48 Z2050 48),Z3255,(R (R Z7108 u21 21) u85 85)⟩,⟨(R u96 Z1247 96),Z2241,Z3615,(R (R Z7575 u21 21) u85 85)⟩⟩,⟨⟨⟨Z309,(R (R Z7797 u37 37) u101 101),Z309,Z309⟩,(R Z1513 u85 85),(R (R Z2649 u50 50) u51 51),Z4047⟩,⟨(R (R Z643 u5 5) u9 9),Z1820,(R (R Z3023 u51 51) u57 57),(R (R Z6825 u21 21) u85 85)⟩,⟨Z1025,(R (R (R Z2134 u73 73) u97 97) u121 121),Z3330,(R (R Z7333 u21 21) u85 85)⟩,⟨Z1335,Z2308,Z3697,(R (R Z7638 u21 21) u85 85)⟩⟩,⟨⟨⟨Z389,(R (R Z7813 u37 37) u101 101),Z389,Z389⟩,(R u32 Z1574 32),Z2743,Z4615⟩,⟨Z735,Z1857,(R Z3103 u128 128),(R (R Z6857 u37 37) u101 101)⟩,⟨(R Z1144 u85 85),(R u74 Z2172 74),Z3430,(R (R Z7375 u37 37) u101 101)⟩,⟨Z1374,(R u112 Z2377 112),Z3765,(R (R Z7658 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨Z158,(R (R Z7689 u37 37) u101 101),Z158,Z158⟩,Z1410,(R u112 Z2436 112),Z3848⟩,⟨(R (R Z533 u3 3) u9 9),(R u96 Z1649 96),(R (R Z2836 u115 115) u117 117),Z5265⟩,⟨(R (R Z930 u66 66) u81 81),Z2009,(R Z3205 u128 128),Z6995⟩,⟨(R u32 Z1203 32),Z2229,Z3506,(R (R Z7514 u37 37) u101 101)⟩⟩,⟨⟨⟨Z247,(R (R Z7743 u37 37) u101 101),Z247,Z247⟩,(R u96 Z1457 96),(R u114 (R u113 Z2552 113) 114),Z3881⟩,⟨(R (R Z591 u10 10) u16 16),(R (R Z1760 u66 66) u97 97),(R (R Z2967 u50 50) u57 57),(R (R Z6740 u37 37) u101 101)⟩,⟨Z996,(R u112 Z2065 112),(R Z3262 u128 128),(R (R Z7115 u21 21) u85 85)⟩,⟨(R (R Z1280 u9 9) u57 57),(R u112 Z2269 112),Z3632,(R (R Z7589 u37 37) u101 101)⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R (R Z7801 u37 37) u101 101),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,(R u32 Z1520 32),(R u114 Z2667 114),Z4307⟩,⟨(R u69 Z658 69),Z1826,(R (R Z3046 u115 115) u121 121),Z6829⟩,⟨Z1037,Z2141,Z3351,(R (R Z7338 u21 21) u85 85)⟩,⟨(R u74 Z1339 74),Z2328,Z3704,(R (R (R (R Z7644 u21 21) u37 37) u85 85) u101 101)⟩⟩,⟨⟨⟨(R Z401 u80 80),(R (R Z7817 u37 37) u101 101),(R Z401 u80 80),(R Z401 u80 80)⟩,(R u32 Z1580 32),(R Z2756 u50 50),Z4703⟩,⟨(R Z772 u80 80),Z1869,Z3119,(R (R Z6920 u21 21) u85 85)⟩,⟨Z1148,Z2189,Z3439,(R (R Z7424 u21 21) u85 85)⟩,⟨Z1388,(R u112 Z2387 112),Z3773,(R (R (R (R Z7662 u21 21) u37 37) u85 85) u101 101)⟩⟩⟩,⟨⟨⟨⟨Z185,Z7696,Z185,Z185⟩,(R u32 Z1424 32),(R u112 Z2473 112),Z3855⟩,⟨(R (R Z538 u3 3) u9 9),(R u49 (R u1 Z1675 1) 49),Z2841,Z5529⟩,⟨(R (R Z960 u3 3) u51 51),Z2022,Z3211,(R (R Z7009 u37 37) u101 101)⟩,⟨(R u96 Z1232 96),Z2233,Z3553,(R (R Z7540 u37 37) u101 101)⟩⟩,⟨⟨⟨(R Z272 u5 5),(R (R Z7747 u37 37) u101 101),(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z1490 u21 21),(R u114 (R u113 Z2556 113) 114),Z4003⟩,⟨Z600,(R (R Z1791 u3 3) u51 51),(R u114 Z2986 114),(R (R Z6794 u21 21) u85 85)⟩,⟨Z1016,Z2083,Z3320,(R (R Z7150 u37 37) u101 101)⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),(R u112 Z2279 112),Z3641,(R (R Z7608 u37 37) u101 101)⟩⟩,⟨⟨⟨(R u69 Z341 69),(R (R Z7805 u37 37) u101 101),(R u69 Z341 69),(R u69 Z341 69)⟩,(R u96 Z1548 96),(R Z2679 u115 115),Z4455⟩,⟨Z671,Z1846,Z3052,(R (R Z6840 u37 37) u101 101)⟩,⟨Z1133,(R Z2162 u10 10),Z3375,Z7343⟩,⟨(R u74 Z1347 74),(R Z2343 u101 101),Z3735,(R (R Z7648 u21 21) u85 85)⟩⟩,⟨⟨(R u74 Z497 74),(R u96 Z1602 96),(R Z2784 u117 117),Z4723⟩,⟨(R u49 (R u1 Z840 1) 49),Z1943,Z3134,Z6949⟩,⟨(R Z1172 u21 21),Z2205,Z3447,(R (R Z7429 u21 21) u85 85)⟩,⟨Z1395,(R u48 Z2403 48),Z3797,(R (R (R (R Z7666 u21 21) u37 37) u85 85) u101 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18691 ok18691)
