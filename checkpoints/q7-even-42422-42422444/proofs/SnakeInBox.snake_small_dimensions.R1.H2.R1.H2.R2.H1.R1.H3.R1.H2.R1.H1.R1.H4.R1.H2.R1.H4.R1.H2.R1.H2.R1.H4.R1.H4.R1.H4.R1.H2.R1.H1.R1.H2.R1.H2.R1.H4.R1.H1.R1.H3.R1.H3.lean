import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s25935 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 8855148807692109463576) (lf 1155209) (lf 1155209)) (node (lf 168229171806259) (lf 1157562556476244038) (lf 168229171806259) (lf 168229171806259)) (node (lf 134704470204565) (lf 909808493555695636) (lf 134704470204565) (lf 134704470204565)) (lf 2056315)) (node (node (lf 113260302041231) (lf 9371909854331165917228) (lf 113260302041231) (lf 113260302041231)) (node (lf 12685058205) (lf 9224263824355973709832) (lf 12685058205) (lf 12685058205)) (node (lf 12765696389844770185290) (lf 9076545771971115532324) (lf 12765696389844770185290) (lf 12765696389844770185290)) (lf 3408145)) (node (node (lf 84122774184073) (lf 666607520298729480) (lf 84122774184073) (lf 84122774184073)) (node (lf 1646665) (lf 1107962482066341900) (lf 1646665) (lf 1646665)) (node (lf 729169) (lf 9002956955159259398182) (lf 729169) (lf 729169)) (lf 3342661)) (node (node (lf 31338833174565) (lf 1157532867380150308) (lf 31338833174565) (lf 31338833174565)) (node (lf 14027448463) (lf 1062927584633110542) (lf 14027448463) (lf 14027448463)) (node (lf 1657395039200706640) (lf 9002902928456405270596) (lf 1657395039200706640) (lf 1657395039200706640)) (lf 3506557))) (node (node (node (lf 1188972293469110281) (lf 6862999526919656341528) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 1499191) (lf 7231754255613330292744) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 9224254823753788719124) (lf 65426780905495) (lf 65426780905495)) (lf 2072701)) (node (node (lf 114908697059465) (lf 9372080995515052818484) (lf 114908697059465) (lf 114908697059465)) (node (lf 12819226783) (lf 8707502790911056789516) (lf 12819226783) (lf 12819226783)) (node (lf 6241869909) (lf 7748515306650433257508) (lf 6241869909) (lf 6241869909)) (lf 3490073)) (node (node (lf 10478164998020239958036) (lf 1157515273583230988) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 14027399305) (lf 9224281840953506480140) (lf 14027399305) (lf 14027399305)) (node (lf 1990891) (lf 909834881834975274) (lf 1990891) (lf 1990891)) (lf 3195219)) (node (node (lf 6789194545579406164104) (lf 1157532867514368038) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5436465169) (lf 9002893891570336563214) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867061) (lf 9224317901636362715206) (lf 68727597867061) (lf 68727597867061)) (lf 7895891089861657165840))) (node (node (node (lf 352271) (lf 9372026939125384740892) (lf 352271) (lf 352271)) (node (lf 3825655849) (lf 6124985639985762959368) (lf 3825655849) (lf 3825655849)) (node (lf 122609976533143) (lf 7453223278585886048278) (lf 122609976533143) (lf 122609976533143)) (lf 9445872510601273245884)) (node (node (lf 117108525703317) (lf 9372026963314640552008) (lf 117108525703317) (lf 117108525703317)) (node (lf 1548465) (lf 7305586270103599759372) (lf 1548465) (lf 1548465)) (node (lf 16980353229) (lf 891803990382428198) (lf 16980353229) (lf 16980353229)) (lf 3260709)) (node (node (lf 12819095695) (lf 88520215838734) (lf 12819095695) (lf 12819095695)) (node (lf 42336231399437) (lf 9224038647673139658766) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056427) (lf 1126010965704917034) (lf 2056427) (lf 2056427)) (lf 3473761)) (node (node (lf 1062952877965025420) (lf 141300532297770) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 16174948497) (lf 9076743918260092289038) (lf 16174948497) (lf 16174948497)) (lf 1135043461982617780) (lf 7895918111459421437968))) (node (node (node (lf 11611119757) (lf 7600869300864496861228) (lf 11611119757) (lf 11611119757)) (node (lf 11585104751533025091626) (lf 9224119709167897591816) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 14564384981) (lf 1098960780235522070) (lf 14564384981) (lf 14564384981)) (lf 2105585)) (node (node (lf 1252047979033116695) (lf 9372026969911710318676) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 117111747322053) (lf 9076545758776975998988) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587355) (lf 7748515307749944885286) (lf 17114587355) (lf 17114587355)) (lf 3522871)) (node (node (lf 160532187643941) (lf 1157532866306408468) (lf 160532187643941) (lf 160532187643941)) (node (lf 8707854109071898132676) (lf 7748371179367729233934) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135037413930401964) (lf 1098987168514752562) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3342709)) (node (node (lf 3288702993) (lf 141303619682354) (lf 3288702993) (lf 3288702993)) (node (lf 46734814781461) (lf 7748371182666264117268) (lf 46734814781461) (lf 46734814781461)) (lf 136905775308983) (lf 9372026932528314974224)))) (node (node (node (node (lf 1220749) (lf 7527046284777389129752) (lf 1220749) (lf 1220749)) (node (lf 64324987412501) (lf 1157554860700041298) (lf 64324987412501) (lf 64324987412501)) (node (lf 9002984002601856041108) (lf 1107966880112787476) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 69827243499579)) (node (node (lf 9346855575561) (lf 9372080991117006307372) (lf 9346855575561) (lf 9346855575561)) (node (lf 16980091037) (lf 9224281838754483224584) (lf 16980091037) (lf 16980091037)) (node (lf 138003542139083) (lf 891802890870800420) (lf 138003542139083) (lf 138003542139083)) (lf 3178773)) (node (node (lf 7969822190145161576596) (lf 74775448076296) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12101460473106039095304) (lf 9076680866765797359628) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1827037) (lf 9076897053841562697766) (lf 1827037) (lf 1827037)) (lf 3408201)) (node (node (lf 89462576903014139050622984) (lf 945846087204503585) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 14966972619) (lf 882783596854001678) (lf 14966972619) (lf 14966972619)) (node (lf 13577380161132188794928) (lf 9002920942854914785348) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3441023))) (node (node (node (lf 10268844169) (lf 7527109335172172431384) (lf 10268844169) (lf 10268844169)) (node (lf 65424633258007) (lf 6051171642093026263048) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311441748167) (lf 9002902902068126203924) (lf 119311441748167) (lf 119311441748167)) (lf 114852675792889672121417788)) (node (node (lf 7674638256168252833928) (lf 9371846809433940754486) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 499745) (lf 6051198665889813790732) (lf 499745) (lf 499745)) (node (lf 8389369941) (lf 7748524313849688014884) (lf 8389369941) (lf 8389369941)) (lf 3473693)) (node (node (lf 12684861589) (lf 141296639819788) (lf 12684861589) (lf 12684861589)) (node (lf 6107537483) (lf 9224479999337111142412) (lf 6107537483) (lf 6107537483)) (node (lf 581671) (lf 1107993268392067114) (lf 581671) (lf 581671)) (lf 3342675)) (node (node (lf 1342104577880981547) (lf 1062940778772611105) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 7583965257) (lf 7748524301755060109326) (lf 7583965257) (lf 7583965257)) (node (lf 1675407239156768820) (lf 9076897071433748742214) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 5829873768000938803216))) (node (node (node (lf 1946296333) (lf 9372026940224896368670) (lf 1946296333) (lf 1946296333)) (node (lf 8120639529) (lf 9224038644374604775432) (lf 8120639529) (lf 8120639529)) (node (lf 9076798002144061571222) (lf 7305658333195195957270) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 14093889002893577273406)) (node (node (lf 12147990677) (lf 9298113888429124780108) (lf 12147990677) (lf 12147990677)) (node (lf 1515681) (lf 7231862344203410636812) (lf 1515681) (lf 1515681)) (node (lf 6376087639) (lf 1098969576328478758) (lf 6376087639) (lf 6376087639)) (lf 3424553)) (node (node (lf 270367) (lf 909815644944941070) (lf 270367) (lf 270367)) (node (lf 100344827939107644646129676) (lf 7231799294908138962958) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68727060930637) (lf 1126015363751493674) (lf 68727060930637) (lf 68727060930637)) (lf 3244397)) (node (node (lf 25841409253391) (lf 141300800765994) (lf 25841409253391) (lf 25841409253391)) (node (lf 185823505580115) (lf 9076897040647423164430) (lf 185823505580115) (lf 185823505580115)) (lf 69827109511223) (lf 6346436645261274316816))) (node (node (node (lf 918828892453732493) (lf 8855247897879028072492) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1548349) (lf 909801896485928968) (lf 1548349) (lf 1548349)) (node (lf 14564368585) (lf 8707754997987748134934) (lf 14564368585) (lf 14564368585)) (lf 3416479)) (node (node (lf 118209782210711) (lf 9372062999808240975958) (lf 118209782210711) (lf 118209782210711)) (node (lf 116561924391109) (lf 891789696731267084) (lf 116561924391109) (lf 116561924391109)) (node (lf 14967038111) (lf 9224254833649393369126) (lf 14967038111) (lf 14967038111)) (lf 3375425)) (node (node (lf 12148088997) (lf 1098959680723755028) (lf 12148088997) (lf 12148088997)) (node (lf 8707854107422429315212) (lf 747675606824828942) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175161519) (lf 1062960569982206002) (lf 16175161519) (lf 16175161519)) (lf 3424633)) (node (node (lf 11879702701) (lf 1157540566109143108) (lf 11879702701) (lf 11879702701)) (node (lf 102762974726248130400518164) (lf 747678905359712276) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1144050661371822294) (lf 6420169582758764707864)))) (node (node (node (node (lf 1613973) (lf 8043555118842196099096) (lf 1613973) (lf 1613973)) (node (lf 134702859460773) (lf 1126015363751493665) (lf 134702859460773) (lf 134702859460773)) (node (lf 48934106587207) (lf 909808493555761172) (lf 48934106587207) (lf 48934106587207)) (lf 140204713140459)) (node (node (lf 44531361898505) (lf 9297996781644673400884) (lf 44531361898505) (lf 44531361898505)) (node (lf 8523341883) (lf 6051171644292049518604) (lf 8523341883) (lf 8523341883)) (node (lf 138003676356811) (lf 1098968476816850980) (lf 138003676356811) (lf 138003676356811)) (lf 3326229)) (node (node (lf 14698143901) (lf 1157554855733985288) (lf 14698143901) (lf 14698143901)) (node (lf 13490512069) (lf 8707754992490189996044) (lf 13490512069) (lf 13490512069)) (node (lf 1810649) (lf 108856349179946) (lf 1810649) (lf 1810649)) (lf 3162443)) (node (node (lf 11342766245) (lf 1098968476816801825) (lf 11342766245) (lf 11342766245)) (node (lf 122609439662223) (lf 1062927584633176078) (lf 122609439662223) (lf 122609439662223)) (node (lf 16846332147) (lf 7748542346939895201862) (lf 16846332147) (lf 16846332147)) (lf 5756068777307456864272))) (node (node (node (lf 13490135177) (lf 9372062965723380514840) (lf 13490135177) (lf 13490135177)) (node (lf 135802102669479) (lf 7231763262812585050120) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441649815) (lf 8707773011286746021908) (lf 119311441649815) (lf 119311441649815)) (lf 139105067180221)) (node (node (lf 46732801155093) (lf 9371909859828724056118) (lf 46732801155093) (lf 46732801155093)) (node (lf 1056817) (lf 7231790286609372577804) (lf 1056817) (lf 1056817)) (node (lf 8389369885) (lf 9224263839749136498724) (lf 8389369885) (lf 8389369885)) (lf 3408159)) (node (node (lf 14832607389) (lf 1157540562351046668) (lf 14832607389) (lf 14832607389)) (node (lf 129207314784459) (lf 666610812995141646) (lf 129207314784459) (lf 129207314784459)) (node (lf 16644964552) (lf 1062958370958917674) (lf 16644964552) (lf 16644964552)) (lf 3359063)) (node (node (lf 59926403964941) (lf 3355787297) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027448521) (lf 9224263827654508593166) (lf 14027448521) (lf 14027448521)) (node (lf 139104664576213) (lf 9002956974950468698186) (lf 139104664576213) (lf 139104664576213)) (lf 6198817656675055681552))) (node (node (node (lf 24740957921293) (lf 9371765736944066543656) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416639129) (lf 7453223270889304653832) (lf 12416639129) (lf 12416639129)) (node (lf 8120901719) (lf 882787994900447254) (lf 8120901719) (lf 8120901719)) (lf 2105473)) (node (node (lf 954862087519273109) (lf 9298239989218691383372) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 2105505) (lf 747674506776330252) (lf 2105505) (lf 2105505)) (node (lf 6376054863) (lf 891803990382493734) (lf 6376054863) (lf 6376054863)) (lf 3506477)) (node (node (lf 1319071) (lf 1157559254183215118) (lf 1319071) (lf 1319071)) (node (lf 114912724082829) (lf 9002686725987477143566) (lf 114912724082829) (lf 114912724082829)) (node (lf 1639378441600868428) (lf 1126035154961088554) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3441009)) (node (node (lf 12819226791) (lf 134148203560993) (lf 12819226791) (lf 12819226791)) (node (lf 133605361377491) (lf 7453160227091591118868) (lf 133605361377491) (lf 133605361377491)) (lf 8523800663) (lf 9150359758868735950864))) (node (node (node (lf 43432789811215) (lf 9371765739143089799212) (lf 43432789811215) (lf 43432789811215)) (node (lf 4094009373) (lf 1125974681820938248) (lf 4094009373) (lf 4094009373)) (node (lf 14564270233) (lf 9002920917566147346454) (lf 14564270233) (lf 14564270233)) (lf 3547567)) (node (node (lf 117659959279767) (lf 9298276025712291807322) (lf 117659959279767) (lf 117659959279767)) (node (lf 5839069255) (lf 1098955282677317644) (lf 5839069255) (lf 5839069255)) (node (lf 778333) (lf 9002902911963730853926) (lf 778333) (lf 778333)) (lf 3506497)) (node (node (lf 3691323431) (lf 1157554856673509398) (lf 3691323431) (lf 3691323431)) (node (lf 43435743043599) (lf 7748380186566983991310) (lf 43435743043599) (lf 43435743043599)) (node (lf 17114685647) (lf 1098993765584617522) (lf 17114685647) (lf 17114685647)) (lf 3539321)) (node (node (lf 11879686313) (lf 1157560357318737988) (lf 11879686313) (lf 11879686313)) (node (lf 121510330785989) (lf 7748380189865518874644) (lf 121510330785989) (lf 121510330785989)) (lf 2039929) (lf 6420178589958019465240)))) (node (node (node (node (lf 22541666230281) (lf 9371720692151699734552) (lf 22541666230281) (lf 22541666230281)) (node (lf 1098981675520925844) (lf 1157562559563251828) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 65426781003847) (lf 1125981278890770452) (lf 65426781003847) (lf 65426781003847)) (lf 9372081034555501134042)) (node (node (lf 82209907429036952849072136) (lf 9150539922645040398388) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12819325087) (lf 7231763265011608305676) (lf 12819325087) (lf 12819325087)) (node (lf 16846119123) (lf 909817289648783396) (lf 16846119123) (lf 16846119123)) (lf 3326231)) (node (node (lf 14631256220) (lf 1157506477490077708) (lf 14631256220) (lf 14631256220)) (node (lf 13490512009) (lf 7748542315054057996300) (lf 13490512009) (lf 13490512009)) (node (lf 2105561) (lf 134148203626538) (lf 2105561) (lf 2105561)) (lf 3539277)) (node (node (lf 12416524455) (lf 91262283989025) (lf 12416524455) (lf 12416524455)) (node (lf 1712209) (lf 7305793436785970806798) (lf 1712209) (lf 1712209)) (node (lf 16846315731) (lf 9224281872839343685702) (lf 16846315731) (lf 16846315731)) (lf 6420151563962208682000))) (node (node (node (lf 110512261243017) (lf 9371720694350722990108) (lf 110512261243017) (lf 110512261243017)) (node (lf 855785096552431766) (lf 8707502788712033533960) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 135804116164807) (lf 9224317874148572020756) (lf 135804116164807) (lf 135804116164807)) (lf 9445872513900345131228)) (node (node (lf 1243039680132481045) (lf 9372080996614564446262) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 1564849) (lf 6051207673089068548108) (lf 1564849) (lf 1564849)) (node (lf 14832853149) (lf 9002956954059747770404) (lf 14832853149) (lf 14832853149)) (lf 3522847)) (node (node (lf 10551960982613844549654) (lf 1157560353560641548) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 128657491853515) (lf 7453151216593801478158) (lf 128657491853515) (lf 128657491853515)) (node (lf 136355549610152) (lf 945866977925742634) (lf 136355549610152) (lf 136355549610152)) (lf 3318163)) (node (node (lf 130304812884133) (lf 107760797122602) (lf 130304812884133) (lf 130304812884133)) (node (lf 16174948557) (lf 9076707889463073259534) (lf 16174948557) (lf 16174948557)) (node (lf 1135043461982863572) (lf 9224480033421971603530) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 6862900443329807499280))) (node (node (node (lf 10537279629) (lf 6715425585324827770924) (lf 10537279629) (lf 10537279629)) (node (lf 16711622809) (lf 7453232278088559411208) (lf 16711622809) (lf 16711622809)) (node (lf 5973385241) (lf 1098960780235456534) (lf 5973385241) (lf 5973385241)) (lf 1056881)) (node (node (lf 47832447049751) (lf 9372081008709192351820) (lf 47832447049751) (lf 47832447049751)) (node (lf 1459212463857270853) (lf 7453232280287582666764) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6375989279) (lf 1107976775717503014) (lf 6375989279) (lf 6375989279)) (lf 3277107)) (node (node (lf 1351717) (lf 81366679298068) (lf 1351717) (lf 1351717)) (node (lf 130306960629963) (lf 738668407570071566) (lf 130306960629963) (lf 130306960629963)) (node (lf 139104396091597) (lf 1107993268392067122) (lf 139104396091597) (lf 139104396091597)) (lf 3539313)) (node (node (lf 3288719401) (lf 141304022384682) (lf 3288719401) (lf 3288719401)) (node (lf 133055538430163) (lf 738671705568083988) (lf 133055538430163) (lf 133055538430163)) (lf 140204444672243) (lf 9371765723749927010320))) (node (node (node (lf 113810124972175) (lf 9150503889449974857772) (lf 113810124972175) (lf 113810124972175)) (node (lf 12685107373) (lf 7453376393276635529224) (lf 12685107373) (lf 12685107373)) (node (lf 67626206978131) (lf 747687700915863588) (lf 67626206978131) (lf 67626206978131)) (lf 3260681)) (node (node (lf 48932092846101) (lf 141303082745889) (lf 48932092846101) (lf 48932092846101)) (node (lf 117661570236615) (lf 891789696731332620) (lf 117661570236615) (lf 117661570236615)) (node (lf 778273) (lf 9002920926362240368678) (lf 778273) (lf 778273)) (lf 3195205)) (node (node (lf 12215189671) (lf 90170758348836) (lf 12215189671) (lf 12215189671)) (node (lf 14027448523) (lf 882783596853936142) (lf 14027448523) (lf 14027448523)) (node (lf 139654084772014) (lf 1126035154961088562) (lf 139654084772014) (lf 139654084772014)) (lf 3342715)) (node (node (lf 16174686353) (lf 1157536168196784198) (lf 16174686353) (lf 16174686353)) (node (lf 117112149942421) (lf 9224119715764967358484) (lf 117112149942421) (lf 117112149942421)) (lf 16712130805) (lf 7526983234382605828120))))) (node (node (node (node (node (lf 1220745) (lf 6420241640352802766872) (lf 1220745) (lf 1220745)) (node (lf 1482805) (lf 1157554860163170378) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406084) (lf 945837291111530516) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 69827377979483)) (node (node (lf 113261375783055) (lf 9298140892434703007788) (lf 113261375783055) (lf 113261375783055)) (node (lf 16980091061) (lf 7748542312855034740744) (lf 16980091061) (lf 16980091061)) (node (lf 12765696388745191374922) (lf 9224119724561060380708) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3440913)) (node (node (lf 119307280507029) (lf 1157506477221642248) (lf 119307280507029) (lf 119307280507029)) (node (lf 40136939708425) (lf 7305793435686459179020) (lf 40136939708425) (lf 40136939708425)) (node (lf 1056857) (lf 9076743931454231822374) (lf 1056857) (lf 1056857)) (lf 3162439)) (node (node (lf 22542605918217) (lf 891802890870751265) (lf 22542605918217) (lf 22542605918217)) (node (lf 122609439695047) (lf 1098956382188945422) (lf 122609439695047) (lf 122609439695047)) (node (lf 1657395039200706608) (lf 9076689904751377694788) (lf 1657395039200706608) (lf 1657395039200706608)) (lf 3359103))) (node (node (node (lf 1188989885655154697) (lf 7822230218754297856024) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 34638307680295) (lf 7453115184498247565320) (lf 34638307680295) (lf 34638307680295)) (node (lf 103367511432038939215151174) (lf 7453376399873705295892) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 68727732084845)) (node (node (lf 6493974569610265067656) (lf 8043618185729653817398) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 17114325167) (lf 9002650696090946486284) (lf 17114325167) (lf 17114325167)) (node (lf 6241869901) (lf 9002893903664964468772) (lf 6241869901) (lf 6241869901)) (lf 3375389)) (node (node (lf 10478164998020239958028) (lf 1157516373094875148) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 7969930299079227113608) (lf 9224317869750525509644) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1982698) (lf 945863679390810154) (lf 1982698) (lf 1982698)) (lf 3227987)) (node (node (lf 32438747504683) (lf 909818394999078950) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436448841) (lf 9076680867865308987406) (lf 5436448841) (lf 5436448841)) (node (lf 66528305913909) (lf 9003074066341757288518) (lf 66528305913909) (lf 66528305913909)) (lf 8043465042451602014224))) (node (node (node (lf 614415) (lf 9372062967922403770396) (lf 614415) (lf 614415)) (node (lf 8120639543) (lf 666607514460258312) (lf 8120639543) (lf 8120639543)) (node (lf 135804116066455) (lf 7748371183765775745046) (lf 135804116066455) (lf 135804116066455)) (lf 2089087)) (node (node (lf 12147957909) (lf 9372081006510169096264) (lf 12147957909) (lf 12147957909)) (node (lf 1548449) (lf 7453160222693544607756) (lf 1548449) (lf 1548449)) (node (lf 14832738461) (lf 909818389160345638) (lf 14832738461) (lf 14832738461)) (lf 3309861)) (node (node (lf 14966579343) (lf 141296774037518) (lf 14966579343) (lf 14966579343)) (node (lf 59928551710733) (lf 6051207674188580175886) (lf 59928551710733) (lf 59928551710733)) (node (lf 1925323) (lf 1062964968028782634) (lf 1925323) (lf 1925323)) (lf 3490145)) (node (node (lf 1062952877763625100) (lf 111055640805409) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1728595) (lf 9224317870850037137422) (lf 1728595) (lf 1728595)) (lf 2023543) (lf 8043492064049366286352))) (node (node (node (lf 13758603405) (lf 7822230229749414133804) (lf 13758603405) (lf 13758603405)) (node (lf 16845873339) (lf 74770146476040) (lf 16845873339) (lf 16845873339)) (node (lf 14564384969) (lf 7453367393773962166294) (lf 14564384969) (lf 14564384969)) (lf 3187075)) (node (node (lf 100615985504407) (lf 9372062998708729348180) (lf 100615985504407) (lf 100615985504407)) (node (lf 13758963909) (lf 9224119711366920847372) (lf 13758963909) (lf 13758963909)) (node (lf 14967070879) (lf 8707745999584586399782) (lf 14967070879) (lf 14967070879)) (lf 3359035)) (node (node (lf 160532187676709) (lf 945837291111456788) (lf 160532187676709) (lf 160532187676709)) (node (lf 8117504253868195217548) (lf 8707601871202370748430) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135039063399170220) (lf 1107994367903711282) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3252619)) (node (node (lf 3288670225) (lf 1157533969039278148) (lf 3288670225) (lf 3288670225)) (node (lf 64327135158293) (lf 9002749779680795328532) (lf 64327135158293) (lf 64327135158293)) (lf 140204310421719) (lf 9372080975723843518480)))) (node (node (node (node (lf 1351821) (lf 7600833261072361553944) (lf 1351821) (lf 1351821)) (node (lf 64324987297813) (lf 1098993765584617505) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002017000365523092) (lf 1125981278890704916) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1702428837122097210)) (node (node (lf 26939175854093) (lf 9372026949020989390894) (lf 26939175854093) (lf 26939175854093)) (node (lf 4228341815) (lf 9224317867551502254088) (lf 4228341815) (lf 4228341815)) (node (lf 14832853195) (lf 909817289648717860) (lf 14832853195) (lf 14832853195)) (lf 3195157)) (node (node (lf 7969822190145161576584) (lf 141296371318792) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12101460473106039078920) (lf 9224254819355742208012) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1827033) (lf 9224471006431507546150) (lf 1827033) (lf 1827033)) (lf 3424585)) (node (node (lf 10920724719606218145800) (lf 1157540563961659428) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 122609439694991) (lf 891790796242960398) (lf 122609439694991) (lf 122609439694991)) (node (lf 1974509) (lf 9076707919149887209540) (lf 1974509) (lf 1974509)) (lf 3473791))) (node (node (node (lf 11342585993) (lf 7822257240352062128152) (lf 11342585993) (lf 11342585993)) (node (lf 65424633159703) (lf 6124958618387998687240) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415315) (lf 9076689878363098628116) (lf 135804250415315) (lf 135804250415315)) (lf 114852675792886373586534460)) (node (node (lf 1220629) (lf 9298077847537477845046) (lf 1220629) (lf 1220629)) (node (lf 466993) (lf 6124985642184786214924) (lf 466993) (lf 466993)) (node (lf 6241820701) (lf 8707755005684329529380) (lf 6241820701) (lf 6241820701)) (lf 3490077)) (node (node (lf 14832345237) (lf 882782497342234636) (lf 14832345237) (lf 14832345237)) (node (lf 1486237360290627659) (lf 5534689832924518449166) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16712081577) (lf 1126007667169984554) (lf 16712081577) (lf 16712081577)) (lf 3391829)) (node (node (lf 1417261) (lf 1157554857747251238) (lf 1417261) (lf 1417261)) (node (lf 5436416017) (lf 8707754993589701623822) (lf 5436416017) (lf 5436416017)) (node (lf 1675405039931916340) (lf 9224471024023693590598) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 6198808649475800924176))) (node (node (node (lf 5167521805) (lf 9372080983420424912926) (lf 5167521805) (lf 5167521805)) (node (lf 8120639513) (lf 675614714251886600) (lf 8120639513) (lf 8120639513)) (node (lf 9076798002144061472918) (lf 7453232285785140805654) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 14093889002893308837950)) (node (node (lf 14295474325) (lf 9371900864724097204300) (lf 14295474325) (lf 14295474325)) (node (lf 2105529) (lf 7305649320498383061004) (lf 2105529) (lf 2105529)) (node (lf 6376087631) (lf 1107976775717437478) (lf 6376087631) (lf 6376087631)) (lf 3522857)) (node (node (lf 270365) (lf 1157536164438687758) (lf 270365) (lf 270365)) (node (lf 100344827939109294114897932) (lf 7305586271203111387150) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930605) (lf 1108015258624950314) (lf 68727060930605) (lf 68727060930605)) (lf 3285391)) (node (node (lf 97318524477583) (lf 115454224187425) (lf 97318524477583) (lf 97318524477583)) (node (lf 185823505596499) (lf 9224470993237368012814) (lf 185823505596499) (lf 185823505596499)) (lf 8121147479) (lf 7822176171160722800656))) (node (node (node (lf 1171471) (lf 9150395803058917769260) (lf 1171471) (lf 1171471)) (node (lf 4094124077) (lf 945830694041763848) (lf 4094124077) (lf 4094124077)) (node (lf 16711885013) (lf 9002902903167637831702) (lf 16711885013) (lf 16711885013)) (lf 3449251)) (node (node (lf 100066162573463) (lf 9372081014206750490710) (lf 100066162573463) (lf 100066162573463)) (node (lf 1630279) (lf 909804095509184524) (lf 1630279) (lf 1630279)) (node (lf 17114587343) (lf 7453376409769309945894) (lf 17114587343) (lf 17114587343)) (lf 3408193)) (node (node (lf 12148121765) (lf 1157559254585868308) (lf 12148121765) (lf 12148121765)) (node (lf 8707854109071898083468) (lf 7231871352502177021966) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114734799) (lf 1098989367538040882) (lf 17114734799) (lf 17114734799)) (lf 3449251)) (node (node (lf 11879702697) (lf 1157554859760517188) (lf 11879702697) (lf 11879702697)) (node (lf 119311307530437) (lf 7231871355800711905300) (lf 119311307530437) (lf 119311307530437)) (lf 1144050661371822262) (lf 9371648634557661675544)))) (node (node (node (node (lf 1613989) (lf 8855211858086892765208) (lf 1613989) (lf 1613989)) (node (lf 134702322458773) (lf 1157559260491448428) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254355) (lf 945837291111596052) (lf 65426915254355) (lf 65426915254355)) (lf 140204713140443)) (node (node (lf 26939175837705) (lf 7822338320538517733428) (lf 26939175837705) (lf 26939175837705)) (node (lf 4228309023) (lf 6124958620587021942796) (lf 4228309023) (lf 4228309023)) (node (lf 16846151899) (lf 1107975676205809700) (lf 16846151899) (lf 16846151899)) (lf 3162391)) (node (node (lf 12483543196) (lf 1157559253780561928) (lf 12483543196) (lf 12483543196)) (node (lf 110514274869385) (lf 9002902897670079692812) (lf 110514274869385) (lf 110514274869385)) (node (lf 1810641) (lf 111055640870954) (lf 1810641) (lf 1810641)) (lf 3342667)) (node (node (lf 97318121824393) (lf 1157559255659610148) (lf 97318121824393) (lf 97318121824393)) (node (lf 13893165199) (lf 1098956382189010958) (lf 13893165199) (lf 13893165199)) (node (lf 16443662547) (lf 8707773038774536716358) (lf 16443662547) (lf 16443662547)) (lf 5829855753602429288464))) (node (node (node (lf 92919001391241) (lf 9372080980121890029592) (lf 92919001391241) (lf 92919001391241)) (node (lf 105015642742935) (lf 7305550239107557474312) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976631495) (lf 9002920916466635718676) (lf 122609976631495) (lf 122609976631495)) (lf 139105067049149)) (node (node (lf 46732801187861) (lf 9298140897932261146678) (lf 46732801187861) (lf 46732801187861)) (node (lf 96718788214909369626001440) (lf 7453151215494289850380) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853205) (lf 7748542328248197529636) (lf 14832853205) (lf 14832853205)) (lf 3440927)) (node (node (lf 121508719730837) (lf 1062926485121409036) (lf 121508719730837) (lf 121508719730837)) (node (lf 129207314800843) (lf 666610813532012558) (lf 129207314800843) (lf 129207314800843)) (node (lf 16644964520) (lf 1098987168514752554) (lf 16644964520) (lf 16644964520)) (lf 3424599)) (node (node (lf 59926403915789) (lf 10804936746) (lf 59926403915789) (lf 59926403915789)) (node (lf 16174948559) (lf 7748542316153569624078) (lf 16174948559) (lf 16174948559)) (node (lf 139104664576181) (lf 9076743951245441122378) (lf 139104664576181) (lf 139104664576181)) (lf 6346391609265000529936))) (node (node (node (lf 42333143965709) (lf 9372026945722454507560) (lf 42333143965709) (lf 42333143965709)) (node (lf 16711622839) (lf 747672307753074696) (lf 16711622839) (lf 16711622839)) (node (lf 5973401625) (lf 891795194289405974) (lf 5973401625) (lf 5973401625)) (lf 1056895)) (node (node (lf 1237015) (lf 9372026965513663807564) (lf 1237015) (lf 1237015)) (node (lf 9445588753034933305504) (lf 747674507313201164) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604055) (lf 909818389160411174) (lf 8523604055) (lf 8523604055)) (lf 3162419)) (node (node (lf 1319069) (lf 1157560353694859278) (lf 1319069) (lf 1319069)) (node (lf 121509793849541) (lf 9224047654872394416142) (lf 121509793849541) (lf 121509793849541)) (node (lf 1639378441399271468) (lf 891820483057057842) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3457393)) (node (node (lf 11745419407) (lf 141303619682346) (lf 11745419407) (lf 11745419407)) (node (lf 1089990970954121427) (lf 9076473705580984451092) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 8523800631) (lf 9297933711458680799248))) (node (node (node (lf 43433863553039) (lf 8043618180232095678508) (lf 43433863553039) (lf 43433863553039)) (node (lf 8389107757) (lf 909801896485994504) (lf 8389107757) (lf 8389107757)) (node (lf 16711884953) (lf 9076707893861119770646) (lf 16711884953) (lf 16711884953)) (lf 3383707)) (node (node (lf 1253401) (lf 9372063014101892137072) (lf 1253401) (lf 1253401)) (node (lf 5839118407) (lf 1107962482066276364) (lf 5839118407) (lf 5839118407)) (node (lf 778329) (lf 9224263840848648126502) (lf 778329) (lf 778329)) (lf 3522881)) (node (node (lf 100617059377319) (lf 1157560354231730198) (lf 100617059377319) (lf 100617059377319)) (node (lf 12322848423588720623686) (lf 9002758783581515202574) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 17114685615) (lf 1126015363751493682) (lf 17114685615) (lf 17114685615)) (lf 3187075)) (node (node (lf 11879686289) (lf 909835981346619425) (lf 11879686289) (lf 11879686289)) (node (lf 134705007206611) (lf 8707610881700160389140) (lf 134705007206611) (lf 134705007206611)) (lf 113643749955258445950812216) (lf 6641539518842936737816)))) (node (node (node (node (lf 40133852274697) (lf 7379481339386699038744) (lf 40133852274697) (lf 40133852274697)) (node (lf 1098979476296204436) (lf 5239505895649074839560) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 47834326425623) (lf 7305793440084505690132) (lf 47834326425623) (lf 47834326425623)) (lf 9372081034555501134010)) (node (node (lf 82209907429036952849055752) (lf 9298113875234985246772) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12819292335) (lf 7305550241306580729868) (lf 12819292335) (lf 12819292335)) (node (lf 16846119115) (lf 1107975676205875236) (lf 16846119115) (lf 16846119115)) (lf 3408153)) (node (node (lf 14631256222) (lf 1157507577001721868) (lf 14631256222) (lf 14631256222)) (node (lf 14027399365) (lf 8707773006888699510796) (lf 14027399365) (lf 14027399365)) (node (lf 1777825) (lf 135247849472042) (lf 1777825) (lf 1777825)) (lf 3359055)) (node (node (lf 11342766217) (lf 91270269976614) (lf 11342766217) (lf 11342766217)) (node (lf 5436465229) (lf 7453367389375915655182) (lf 5436465229) (lf 5436465229)) (node (lf 1126035163149394130) (lf 8707809067571555745862) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 6641512492847125954576))) (node (node (node (lf 122893) (lf 9371765730346996776988) (lf 122893) (lf 122893)) (node (lf 1107989974287311014) (lf 9002650693891923230728) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 118211661586583) (lf 9224470996535902896148) (lf 118211661586583) (lf 118211661586583)) (lf 9445872513900345131196)) (node (node (lf 1243039680132513813) (lf 8043699252721969889338) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 1564833) (lf 675616912738271244) (lf 1564833) (lf 1564833)) (node (lf 14832804045) (lf 9224480012531250675748) (lf 14832804045) (lf 14832804045)) (lf 3178789)) (node (node (lf 10551960982613844549646) (lf 1157506477624295438) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 128657491869899) (lf 7748299121773691174926) (lf 128657491869899) (lf 128657491869899)) (node (lf 1941739) (lf 1062960569982205994) (lf 1941739) (lf 1941739)) (lf 3375457)) (node (node (lf 846773498580074636) (lf 141300398063658) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027432081) (lf 9224281842053018107918) (lf 14027432081) (lf 14027432081)) (node (lf 1135043461982863540) (lf 9224471030620763357266) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 7379409277394614468624))) (node (node (node (lf 13758505101) (lf 6862999537914772619308) (lf 13758505101) (lf 13758505101)) (node (lf 1531963) (lf 7748380183268449107976) (lf 1531963) (lf 1531963)) (node (lf 8120901705) (lf 1107967979624415254) (lf 8120901705) (lf 8120901705)) (lf 2105599)) (node (node (lf 1252030385236410391) (lf 9372026966613175435342) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 178125984563269) (lf 7748380185467472363532) (lf 178125984563269) (lf 178125984563269)) (node (lf 8523603999) (lf 1125991174495420454) (lf 8523603999) (lf 8523603999)) (lf 3309875)) (node (node (lf 29140078370853) (lf 88520618491924) (lf 29140078370853) (lf 29140078370853)) (node (lf 121509793849485) (lf 7231862345302922264590) (lf 121509793849485) (lf 121509793849485)) (node (lf 1135039063399416012) (lf 909835981346619442) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3178869)) (node (node (lf 3288719377) (lf 141300398063666) (lf 3288719377) (lf 3288719377)) (node (lf 133055538446547) (lf 7231862348601457147924) (lf 133055538446547) (lf 133055538446547)) (lf 136905775538391) (lf 7822320286348798918672))) (node (node (node (lf 113811198713999) (lf 9298077842039919706156) (lf 113811198713999) (lf 113811198713999)) (node (lf 12685107357) (lf 8707754990291166740488) (lf 12685107357) (lf 12685107357)) (node (lf 67626072694859) (lf 7305658340891777351716) (lf 67626072694859) (lf 67626072694859)) (lf 3326217)) (node (node (lf 84628054252200188107210772) (lf 630578723279699976) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 13826064583) (lf 909804095509250060) (lf 13826064583) (lf 13826064583)) (node (lf 761945) (lf 9076707902657212792870) (lf 761945) (lf 761945)) (lf 3227973)) (node (node (lf 12215238823) (lf 141298250367012) (lf 12215238823) (lf 12215238823)) (node (lf 114912858300559) (lf 891790796242894862) (lf 114912858300559) (lf 114912858300559)) (node (lf 131957100495022) (lf 7453376426261984362564) (lf 131957100495022) (lf 131957100495022)) (lf 3375485)) (node (node (lf 1378133375436881971) (lf 1157540566243360838) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 134704470319253) (lf 81367216242708) (lf 134704470319253) (lf 134704470319253)) (lf 16712130777) (lf 7600770210677578252312))))) (node (node (node (node (node (lf 1351817) (lf 6641602569237720039448) (lf 1351817) (lf 1351817)) (node (lf 29140480991253) (lf 1157560357721391178) (lf 29140480991253) (lf 29140480991253)) (node (lf 8117540287063797563540) (lf 1062930883167993876) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 69827377979451)) (node (node (lf 113261375897743) (lf 9372026947921477763116) (lf 113261375897743) (lf 113261375897743)) (node (lf 12684992669) (lf 9002920909869565952008) (lf 12684992669) (lf 12684992669)) (node (lf 121510733439179) (lf 90163309264932) (lf 121510733439179) (lf 121510733439179)) (lf 3457297)) (node (node (lf 119307280507017) (lf 1157507576733286408) (lf 119307280507017) (lf 119307280507017)) (node (lf 12101460473106039095364) (lf 7453367388276404027404) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 729121) (lf 9224317884044176670758) (lf 729121) (lf 729121)) (lf 3211591)) (node (node (lf 26940786647049) (lf 1157533966891794468) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893198023) (lf 1107963581577904142) (lf 13893198023) (lf 13893198023)) (node (lf 13577380161132188794928) (lf 9224263857341322543172) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3383707))) (node (node (node (lf 1188989886728896521) (lf 9371765728147973521432) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 30239992635415) (lf 9224002615577585745928) (lf 30239992635415) (lf 30239992635415)) (node (lf 103366625961301253300994070) (lf 7748524305053594992660) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 68727732084829)) (node (node (lf 7674638256168252850316) (lf 9297996782744185028662) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 516153) (lf 9076437672385918910476) (lf 516153) (lf 516153)) (node (lf 6241869853) (lf 9076680879959936892964) (lf 6241869853) (lf 6241869853)) (lf 3391773)) (node (node (lf 85837127663781805736230924) (lf 76968632786956) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1663051) (lf 9076861010750892507148) (lf 1663051) (lf 1663051)) (node (lf 974919) (lf 1062957271447273514) (lf 974919) (lf 974919)) (lf 3277139)) (node (node (lf 3154485291) (lf 1157536166049300518) (lf 3154485291) (lf 3154485291)) (node (lf 7583965261) (lf 9224254820455253835790) (lf 7583965261) (lf 7583965261)) (node (lf 68727329169461) (lf 9076861042636729712710) (lf 68727329169461) (lf 68727329169461)) (lf 9297843639466133225488))) (node (node (node (lf 614443) (lf 9372080982320913285148) (lf 614443) (lf 614443)) (node (lf 8120639541) (lf 7305577260705321746440) (lf 8120639541) (lf 8120639541)) (node (lf 9076798002144061571270) (lf 747680004334469142) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 14093889002893577470014)) (node (node (lf 14295441557) (lf 8855392030659290234956) (lf 14295441557) (lf 14295441557)) (node (lf 2105533) (lf 738667307521572876) (lf 2105533) (lf 2105533)) (node (lf 16980353181) (lf 945847186716180518) (lf 16980353181) (lf 16980353181)) (lf 3326245)) (node (node (lf 8191210140627843072142) (lf 1157532865903755278) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 59928551661581) (lf 675618012249899022) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846250187) (lf 1098993765584617514) (lf 16846250187) (lf 16846250187)) (lf 3514795)) (node (node (lf 8707709976289488437388) (lf 111061479538730) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 50033618231379) (lf 9003074035555431710734) (lf 50033618231379) (lf 50033618231379)) (lf 8523817079) (lf 8855148803294062952464))) (node (node (node (lf 13758734477) (lf 7896017206044386557996) (lf 13758734477) (lf 13758734477)) (node (lf 16845889723) (lf 882780298319052808) (lf 16845889723) (lf 16845889723)) (node (lf 16711885015) (lf 9224254824853300346902) (lf 16711885015) (lf 16711885015)) (lf 3318163)) (node (node (lf 118208171548823) (lf 9372081013107238862932) (lf 118208171548823) (lf 118208171548823)) (node (lf 14295834821) (lf 76969169731596) (lf 14295834821) (lf 14295834821)) (node (lf 14967038159) (lf 9002893904764476096550) (lf 14967038159) (lf 14967038159)) (lf 3522875)) (node (node (lf 99517413531813) (lf 1157540562887917588) (lf 99517413531813) (lf 99517413531813)) (node (lf 8707800064226900869260) (lf 9076536752677232869390) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114734827) (lf 1126008766681628722) (lf 17114734827) (lf 17114734827)) (lf 3375481)) (node (node (lf 7583703081) (lf 1157536168062566468) (lf 7583703081) (lf 7583703081)) (node (lf 64327135043605) (lf 9076536755975767752724) (lf 64327135043605) (lf 64327135043605)) (lf 140204310421687) (lf 5829873772398985314328)))) (node (node (node (node (lf 1613965) (lf 7822194189957278826520) (lf 1613965) (lf 1613965)) (node (lf 93091568025198314593222676) (lf 1157559258746617938) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9003002018649834291348) (lf 882786895388885012) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1702429936633724986)) (node (node (lf 44531361898509) (lf 9372080992216517935150) (lf 44531361898509) (lf 44531361898509)) (node (lf 4228341807) (lf 5460875833932270125068) (lf 4228341807) (lf 4228341807)) (node (lf 122610245066955) (lf 945846087204552740) (lf 122610245066955) (lf 122610245066955)) (lf 3277077)) (node (node (lf 7969822190145161560200) (lf 1157532865501102088) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 114912455614661) (lf 7453376395475658784780) (lf 114912455614661) (lf 114912455614661)) (node (lf 1827025) (lf 9224480013630762303526) (lf 1827025) (lf 1827025)) (lf 3457353)) (node (node (lf 10920724719606218129416) (lf 1062939679260966945) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 13893197967) (lf 909805195020877838) (lf 13893197967) (lf 13893197967)) (node (lf 1974481) (lf 9224281871739832057924) (lf 1974481) (lf 1974481)) (lf 3506559))) (node (node (node (lf 13490069641) (lf 9371909843336049639448) (lf 13490069641) (lf 13490069641)) (node (lf 93696104730989123407757334) (lf 639585916695986184) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748119) (lf 9224263830953043476500) (lf 119311441748119) (lf 119311441748119)) (lf 139105067245805)) (node (node (lf 29139004497941) (lf 9371864823832450269238) (lf 29139004497941) (lf 29139004497941)) (node (lf 466977) (lf 666609713483513868) (lf 466977) (lf 466977)) (node (lf 8389369933) (lf 9002902910864219226148) (lf 8389369933) (lf 8389369933)) (lf 3522845)) (node (node (lf 12684861581) (lf 882782501436162060) (lf 12684861581) (lf 12684861581)) (node (lf 120410416455883) (lf 6051198666989325418510) (lf 120410416455883) (lf 120410416455883)) (node (lf 16174882985) (lf 909835981346619434) (lf 16174882985) (lf 16174882985)) (lf 3424597)) (node (node (lf 24741897609229) (lf 1157559255793827878) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583965201) (lf 9002902898769591320590) (lf 7583965201) (lf 7583965201)) (node (lf 1675407238955171892) (lf 9224480031222948347974) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 9150287701274697891856))) (node (node (node (lf 3020136461) (lf 6641602578033813061672) (lf 3020136461) (lf 3020136461)) (node (lf 12416639157) (lf 6125057697579801018376) (lf 12416639157) (lf 12416639157)) (node (lf 1777753) (lf 9076545764274534137878) (lf 1777753) (lf 1777753)) (lf 17114816759)) (node (node (lf 117110136348821) (lf 8855419052257054507084) (lf 117110136348821) (lf 117110136348821)) (node (lf 1450145) (lf 7453223273088327909388) (lf 1450145) (lf 1450145)) (node (lf 8523604059) (lf 1125991174495354918) (lf 8523604059) (lf 8523604059)) (lf 3162411)) (node (node (lf 270361) (lf 1062927584633036814) (lf 270361) (lf 270361)) (node (lf 114912724082885) (lf 7453160223793056235534) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129722466349) (lf 1108019656671526954) (lf 62129722466349) (lf 62129722466349)) (lf 3375473)) (node (node (lf 11879702695) (lf 141301337702442) (lf 11879702695) (lf 11879702695)) (node (lf 120410953392339) (lf 9224480000436622770190) (lf 120410953392339) (lf 120410953392339)) (lf 8121147447) (lf 6641602564839673528336))) (node (node (node (lf 5301739535) (lf 9297969755648862617644) (lf 5301739535) (lf 5301739535)) (node (lf 4094124061) (lf 1098953083654062088) (lf 4094124061) (lf 4094124061)) (node (lf 14564368537) (lf 9224263832052555104278) (lf 14564368537) (lf 14564368537)) (lf 3482023)) (node (node (lf 117658348617879) (lf 9298239996915272777818) (lf 117658348617879) (lf 117658348617879)) (node (lf 47834058006599) (lf 945832893065019404) (lf 47834058006599) (lf 47834058006599)) (node (lf 14966972575) (lf 7748524314949199642662) (lf 14966972575) (lf 14966972575)) (lf 3440961)) (node (node (lf 98967590600869) (lf 82466190925846) (lf 98967590600869) (lf 98967590600869)) (node (lf 1695823) (lf 7305658328797149446158) (lf 1695823) (lf 1695823)) (node (lf 17114734767) (lf 1107996566926999602) (lf 17114734767) (lf 17114734767)) (lf 3473785)) (node (node (lf 11879702673) (lf 1098986069003108385) (lf 11879702673) (lf 11879702673)) (node (lf 134704738771155) (lf 7305658332095684329492) (lf 134704738771155) (lf 134704738771155)) (lf 1117028513516011702) (lf 6198817661073102192664)))) (node (node (node (node (lf 882795696851353736) (lf 9150359763266782461976) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 846777897163456660) (lf 1157560360003092588) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 48934106587159) (lf 1098959680723894292) (lf 48934106587159) (lf 48934106587159)) (lf 139105067163867)) (node (node (lf 44531361882121) (lf 9371864822732938641460) (lf 44531361882121) (lf 44531361882121)) (node (lf 12819325111) (lf 639588115719241740) (lf 12819325111) (lf 12819325111)) (node (lf 138003407855819) (lf 1125990074983727140) (lf 138003407855819) (lf 138003407855819)) (lf 3211543)) (node (node (lf 14631026844) (lf 1157560353292206088) (lf 14631026844) (lf 14631026844)) (node (lf 14027399367) (lf 9076689873965052117004) (lf 14027399367) (lf 14027399367)) (node (lf 2105565) (lf 115454224252970) (lf 2105565) (lf 2105565)) (lf 3457357)) (node (node (lf 11879653543) (lf 1157560355171254308) (lf 11879653543) (lf 11879653543)) (node (lf 14966972559) (lf 1107963581577969678) (lf 14966972559) (lf 14966972559)) (node (lf 16846348531) (lf 9002920943954426413126) (lf 16846348531) (lf 16846348531)) (lf 6198790635077291409424))) (node (node (node (lf 110511187435657) (lf 6198817663272125448220) (lf 110511187435657) (lf 110511187435657)) (node (lf 135802505322663) (lf 7453124191697502322696) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068499) (lf 9076707892761608142868) (lf 135804653068499) (lf 135804653068499)) (lf 139104664527037)) (node (node (lf 1243022086335823893) (lf 9372026953419035902006) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 1564861) (lf 9002677717688710758412) (lf 1564861) (lf 1564861)) (node (lf 14832853197) (lf 9076707901557701165092) (lf 14832853197) (lf 14832853197)) (lf 3473695)) (node (node (lf 8117414157133615890572) (lf 1157554856002420748) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 119860593524939) (lf 7231790287708884205582) (lf 119860593524939) (lf 119860593524939)) (node (lf 16107765928) (lf 1107994367903711274) (lf 16107765928) (lf 16107765928)) (lf 3359067)) (node (node (lf 90673421238059478307602444) (lf 17247387690) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027448465) (lf 8707773007988211138574) (lf 14027448465) (lf 14027448465)) (node (lf 139104933028053) (lf 9224317903835385970762) (lf 139104933028053) (lf 139104933028053)) (lf 6420178585559972954128))) (node (node (node (lf 42334217707533) (lf 9372080988917983051816) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416622761) (lf 7231871349203642138632) (lf 12416622761) (lf 12416622761)) (node (lf 5973385289) (lf 909809593067323414) (lf 5973385289) (lf 5973385289)) (lf 1056893)) (node (node (lf 47830836387863) (lf 9298276018015710412876) (lf 47830836387863) (lf 47830836387863)) (node (lf 1613893) (lf 7231871351402665394188) (lf 1613893) (lf 1613893)) (node (lf 6376054815) (lf 945847186716246054) (lf 6376054815) (lf 6376054815)) (lf 3195187)) (node (node (lf 1319065) (lf 1157562552718147598) (lf 1319065) (lf 1319065)) (node (lf 130305886871749) (lf 6125057700878335901710) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091627) (lf 909834881834975282) (lf 139104396091627) (lf 139104396091627)) (lf 3482023)) (node (node (lf 12819226767) (lf 135247849406497) (lf 12819226767) (lf 12819226767)) (node (lf 119861130461395) (lf 9224047658170929299476) (lf 119861130461395) (lf 119861130461395)) (lf 69826975031351) (lf 9371720687753653223440))) (node (node (node (lf 9961593105864873607183) (lf 7822338316140471222316) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 8389107741) (lf 7453367386077380771848) (lf 8389107741) (lf 8389107741)) (node (lf 9150562459341049888920) (lf 9224281846451064619030) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3178761)) (node (node (lf 13745439023113) (lf 9372081028500401651824) (lf 13745439023113) (lf 13745439023113)) (node (lf 1468220762757857351) (lf 1125976880844193804) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 778321) (lf 7748542329347709157414) (lf 778321) (lf 778321)) (lf 3547567)) (node (node (lf 100067236446375) (lf 1157516374705487908) (lf 100067236446375) (lf 100067236446375)) (node (lf 12322848423588720590862) (lf 9076545759876487626766) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 17114456239) (lf 1108015258624950322) (lf 17114456239) (lf 17114456239)) (lf 3219847)) (node (node (lf 11879653521) (lf 909835987185123398) (lf 11879653521) (lf 11879653521)) (node (lf 121510330785941) (lf 9002758786880050085908) (lf 121510330785941) (lf 121510330785941)) (lf 13872528070710259286072) (lf 6862900447727854010392)))) (node (node (node (node (lf 40134926016521) (lf 7527055291976643887128) (lf 40134926016521) (lf 40134926016521)) (node (lf 1098981675319459988) (lf 6124949611188743929864) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 65426781003799) (lf 7453367392674450538516) (lf 65426781003799) (lf 65426781003799)) (lf 9298289549712696230074)) (node (node (lf 79724190736521) (lf 9298140896832749518900) (lf 79724190736521) (lf 79724190736521)) (node (lf 12819292319) (lf 7453124193896525578252) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956933029675210) (lf 7305793448880598712356) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3424537)) (node (node (lf 1286173) (lf 738667307118895116) (lf 1286173) (lf 1286173)) (node (lf 14564270277) (lf 9002920912068589207564) (lf 14564270277) (lf 14564270277)) (node (lf 2105553) (lf 137447141163050) (lf 2105553) (lf 2105553)) (lf 3457359)) (node (node (lf 12416524453) (lf 141298384584742) (lf 12416524453) (lf 12416524453)) (node (lf 5436465225) (lf 7748515294555805351950) (lf 5436465225) (lf 5436465225)) (node (lf 2007157) (lf 9002956972751445442630) (lf 2007157) (lf 2007157)) (lf 6862873421732043227152))) (node (node (node (lf 352269) (lf 9371900838335818137628) (lf 352269) (lf 352269)) (node (lf 1107989974287310998) (lf 9076437670186895654920) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 135804116164759) (lf 738672805079711766) (lf 135804116164759) (lf 135804116164759)) (lf 9445872513900345000124)) (node (node (lf 10537345173) (lf 9298077849736501100602) (lf 10537345173) (lf 10537345173)) (node (lf 2105535) (lf 675616913275142156) (lf 2105535) (lf 2105535)) (node (lf 16980353237) (lf 91262820892710) (lf 16980353237) (lf 16980353237)) (lf 3195173)) (node (node (lf 86441664369572614550765582) (lf 1157515273717448718) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1679437) (lf 9002677718788222386190) (lf 1679437) (lf 1679437)) (node (lf 16846266603) (lf 1098989367538040874) (lf 16846266603) (lf 16846266603)) (lf 3408225)) (node (node (lf 1062952877965025444) (lf 108856349114401) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 16174948553) (lf 8707809036785230168078) (lf 16174948553) (lf 16174948553)) (lf 1117027414004367540) (lf 7526983229984559317008))) (node (node (node (lf 112710479126669) (lf 7379508371979579588652) (lf 112710479126669) (lf 112710479126669)) (node (lf 67624193450035) (lf 8707610875103090622472) (lf 67624193450035) (lf 67624193450035)) (node (lf 5973286937) (lf 1125982378402332694) (lf 5973286937) (lf 5973286937)) (lf 2105597)) (node (node (lf 1252047977422454807) (lf 9372081009808703979598) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 178126521434181) (lf 8707610877302113878028) (lf 178126521434181) (lf 178126521434181)) (node (lf 14967070935) (lf 7305793449980110340134) (lf 14967070935) (lf 14967070935)) (lf 3326259)) (node (node (lf 1315079681447624741) (lf 141297176625172) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 130305886871693) (lf 7305649321597894688782) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135039063399415980) (lf 945864778902454322) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3277173)) (node (node (lf 7583703087) (lf 141301337702450) (lf 7583703087) (lf 7583703087)) (node (lf 1744981) (lf 7305649324896429572116) (lf 1744981) (lf 1744981)) (lf 136905775538359) (lf 7822347307946563190800))) (node (node (node (lf 113811198828687) (lf 9371864818334892130348) (lf 113811198828687) (lf 113811198828687)) (node (lf 16980091067) (lf 9002902895471056437256) (lf 16980091067) (lf 16980091067)) (node (lf 12765570287955625001034) (lf 7453232293481722200100) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3162383)) (node (node (lf 84628054252200188107210760) (lf 1157502079175065608) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 14362935495) (lf 945832893065084940) (lf 14362935495) (lf 14362935495)) (node (lf 761937) (lf 9224281855247157641254) (lf 761937) (lf 761937)) (lf 3260741)) (node (node (lf 1384489) (lf 90163309215777) (lf 1384489) (lf 1384489)) (node (lf 14027448519) (lf 909805195020812302) (lf 14027448519) (lf 14027448519)) (node (lf 139654084542638) (lf 7748524331441874059332) (lf 139654084542638) (lf 139654084542638)) (lf 3391869)) (node (node (lf 168228903354419) (lf 1157554859894734918) (lf 168228903354419) (lf 168228903354419)) (node (lf 134704738771141) (lf 882786895388819476) (lf 134704738771141) (lf 134704738771141)) (lf 16712114393) (lf 7822131139562495524888))))) (node (node (node (node (node (lf 1613961) (lf 7379472332187444281368) (lf 1613961) (lf 1613961)) (node (lf 64324987412517) (lf 1062964968028782625) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002018649834406036) (lf 1098959680723828756) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 68727731871803)) (node (node (lf 1187857) (lf 9372062976718496792620) (lf 1187857) (lf 1187857)) (node (lf 16980091053) (lf 9076707886164538376200) (lf 16980091053) (lf 16980091053)) (node (lf 14832853203) (lf 882795691481841700) (lf 14832853203) (lf 14832853203)) (lf 3522833)) (node (node (lf 6789122479188201341064) (lf 74769609531400) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 99135164195684672269221896) (lf 7748515293456293724172) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 106390194915959185433296928) (lf 9003074048749571244070) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3293511)) (node (node (lf 31338833158153) (lf 1157536165915082788) (lf 31338833158153) (lf 31338833158153)) (node (lf 113813078204559) (lf 1125977980355821582) (lf 113813078204559) (lf 113813078204559)) (node (lf 1657395039200477232) (lf 7748542345840383574084) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 3408255))) (node (node (node (lf 1188989886728962057) (lf 7379535382582227583000) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 65424633258023) (lf 5460875831733246869512) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038939215052822) (lf 8707754996888236507156) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 114852675792889672658288700)) (node (node (lf 7674638256168252850312) (lf 9371783759039157452854) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 516145) (lf 9224011624975863758860) (lf 516145) (lf 516145)) (node (lf 6241820749) (lf 7453376408669798318116) (lf 6241820749) (lf 6241820749)) (lf 3440925)) (node (node (lf 10537312397) (lf 141296639754252) (lf 10537312397) (lf 10537312397)) (node (lf 50033081294923) (lf 9076897039547911536652) (lf 50033081294923) (lf 50033081294923)) (node (lf 974887) (lf 1098986069003108394) (lf 974887) (lf 974887)) (lf 3293523)) (node (node (lf 3959791659) (lf 1157540564095877158) (lf 3959791659) (lf 3959791659)) (node (lf 5436448785) (lf 7453376396575170412558) (lf 5436448785) (lf 5436448785)) (node (lf 1675407239156768852) (lf 9224434995226674561094) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 9371630615761105649680))) (node (node (node (lf 1155085) (lf 6641602572536254922782) (lf 1155085) (lf 1155085)) (node (lf 3825541145) (lf 7453151213295266594824) (lf 3825541145) (lf 3825541145)) (node (lf 8191327264458147414166) (lf 7231871356900223533078) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 115457138711704186634616894)) (node (node (lf 117110136316053) (lf 9150539935839179931724) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515697) (lf 738667308058443788) (lf 1515697) (lf 1515697)) (node (lf 1826911) (lf 1062940778772643878) (lf 1826911) (lf 1826911)) (lf 3408169)) (node (node (lf 1318945) (lf 1157533965415399438) (lf 1318945) (lf 1318945)) (node (lf 100344237589254090412032012) (lf 675618012786769934) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941613) (lf 1108000964973576234) (lf 1941613) (lf 1941613)) (lf 3539297)) (node (node (lf 1433647) (lf 111059332055082) (lf 1433647) (lf 1433647)) (node (lf 185823237144659) (lf 9076861011850404134926) (lf 185823237144659) (lf 185823237144659)) (lf 69827109511255) (lf 9297870661063897497616))) (node (node (node (lf 112711552966797) (lf 8043591158634331406380) (lf 112711552966797) (lf 112711552966797)) (node (lf 137451705696443) (lf 891787497708011528) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564384921) (lf 7453376400973216923670) (lf 14564384921) (lf 14564384921)) (lf 3350935)) (node (node (lf 118209782161559) (lf 9372026971011221946454) (lf 118209782161559) (lf 118209782161559)) (node (lf 14295867589) (lf 882782497342308364) (lf 14295867589) (lf 14295867589)) (node (lf 17114587351) (lf 9076680881059448520742) (lf 17114587351) (lf 17114587351)) (lf 3350935)) (node (node (lf 11611218085) (lf 1157554856539291668) (lf 11611218085) (lf 11611218085)) (node (lf 8707854109071898132620) (lf 747675606287958030) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175161551) (lf 945866977925742642) (lf 16175161551) (lf 16175161551)) (lf 3408249)) (node (node (lf 7583703057) (lf 945863679390810145) (lf 7583703057) (lf 7583703057)) (node (lf 102762089264516544363790356) (lf 747678904822841364) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 140204310192311) (lf 6346382606463792283672)))) (node (node (node (node (lf 1351829) (lf 7895981166252251250712) (lf 1351829) (lf 1351829)) (node (lf 134702591025301) (lf 1157560358258262098) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 891794094777843732) (lf 1761367) (lf 1761367)) (lf 140204713140467)) (node (node (lf 26939175854089) (lf 9371765743541136310324) (lf 26939175854089) (lf 26939175854089)) (node (lf 4228341791) (lf 5534662810227242549260) (lf 4228341791) (lf 4228341791)) (node (lf 14967070931) (lf 1062939679261016100) (lf 14967070931) (lf 14967070931)) (lf 3293461)) (node (node (lf 12550660253) (lf 1157540562082611208) (lf 12550660253) (lf 12550660253)) (node (lf 119310502125765) (lf 7748524300655548481548) (lf 119310502125765) (lf 119310502125765)) (node (lf 2105567) (lf 107756703334442) (lf 2105567) (lf 2105567)) (lf 3539273)) (node (node (lf 101716168335525) (lf 1157554857613033508) (lf 101716168335525) (lf 101716168335525)) (node (lf 14966972615) (lf 945833992576712718) (lf 14966972615) (lf 14966972615)) (node (lf 16577896691) (lf 9224317900536851087428) (lf 16577896691) (lf 16577896691)) (lf 3539327))) (node (node (node (lf 11342651529) (lf 9372026936926361485336) (lf 11342651529) (lf 11342651529)) (node (lf 101717107859607) (lf 639585917232857096) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415303) (lf 7748542319452104507412) (lf 135804250415303) (lf 135804250415303)) (lf 139105067245757)) (node (node (lf 46731190542357) (lf 9371900852629469298742) (lf 46731190542357) (lf 46731190542357)) (node (lf 401441) (lf 666609714020384780) (lf 401441) (lf 401441)) (node (lf 6241755165) (lf 9076689887159191650340) (lf 6241755165) (lf 6241755165)) (lf 3359007)) (node (node (lf 14832345229) (lf 1157536164304470028) (lf 14832345229) (lf 14832345229)) (node (lf 129206509478091) (lf 6124985643284297842702) (lf 129206509478091) (lf 129206509478091)) (node (lf 16711753897) (lf 945864778902454314) (lf 16711753897) (lf 16711753897)) (lf 3473749)) (node (node (lf 59926403964965) (lf 1157562554328760358) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027448525) (lf 9076689875064563744782) (lf 14027448525) (lf 14027448525)) (node (lf 139104933028083) (lf 8707809069770579001418) (lf 139104933028083) (lf 139104933028083)) (lf 9371648630159615164432))) (node (node (node (lf 5167751181) (lf 7822230227550390878248) (lf 5167751181) (lf 5167751181)) (node (lf 12416639145) (lf 738665108498317320) (lf 12416639145) (lf 12416639145)) (node (lf 5973401673) (lf 82466727870486) (lf 5973401673) (lf 5973401673)) (lf 9445881521099733975230)) (node (node (lf 14295670933) (lf 9298140910026889052236) (lf 14295670933) (lf 14295670933)) (node (lf 2105521) (lf 9002749775282748817420) (lf 2105521) (lf 2105521)) (node (lf 6376087583) (lf 882796790993535014) (lf 6376087583) (lf 6376087583)) (lf 3244331)) (node (node (lf 270353) (lf 1157554856136638478) (lf 270353) (lf 270353)) (node (lf 130306155323595) (lf 8707538820807587446798) (lf 130306155323595) (lf 130306155323595)) (node (lf 68726792233005) (lf 1126034055449444394) (lf 68726792233005) (lf 68726792233005)) (lf 3408241)) (node (node (lf 105015105872015) (lf 141303082745898) (lf 105015105872015) (lf 105015105872015)) (node (lf 133605361361107) (lf 675621310784782356) (lf 133605361361107) (lf 133605361361107)) (lf 66528440148023) (lf 7822194185559232315408))) (node (node (node (lf 25840603766799) (lf 9371756731943835041836) (lf 25840603766799) (lf 25840603766799)) (node (lf 8389107765) (lf 1107960283043020808) (lf 8389107765) (lf 8389107765)) (node (lf 16711885001) (lf 7748542320551616135190) (lf 16711885001) (lf 16711885001)) (lf 3514795)) (node (node (lf 117659959230615) (lf 9372026973210245202010) (lf 117659959230615) (lf 117659959230615)) (node (lf 5302198343) (lf 1062926485121482764) (lf 5302198343) (lf 5302198343)) (node (lf 17114587295) (lf 8707755006783841157158) (lf 17114587295) (lf 17114587295)) (lf 3473729)) (node (node (lf 1368103) (lf 141297310842902) (lf 1368103) (lf 1368103)) (node (lf 52232104534087) (lf 7453232281387094294542) (lf 52232104534087) (lf 52232104534087)) (node (lf 16174932143) (lf 1062964968028782642) (lf 16174932143) (lf 16174932143)) (lf 3506553)) (node (node (lf 16174686383) (lf 1157559257807093828) (lf 16174686383) (lf 16174686383)) (node (lf 119311307530389) (lf 7453232284685629177876) (lf 119311307530389) (lf 119311307530389)) (lf 1144050661371592886) (lf 6346391613663047041048)))) (node (node (node (node (lf 1122313) (lf 9297933715856727310360) (lf 1122313) (lf 1122313)) (node (lf 1098981675520925860) (lf 1157562559026380908) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 52232641470487) (lf 1107966880112853012) (lf 52232641470487) (lf 52232641470487)) (lf 139105067032763)) (node (node (lf 82209907429036952849072140) (lf 8855392017465150701620) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12819325103) (lf 639588116256112652) (lf 12819325103) (lf 12819325103)) (node (lf 14698569931) (lf 891802890870865956) (lf 14698569931) (lf 14698569931)) (lf 3277079)) (node (node (lf 119859250970780) (lf 1157503178955145228) (lf 119859250970780) (lf 119859250970780)) (node (lf 14564270279) (lf 9224263826554996965388) (lf 14564270279) (lf 14564270279)) (node (lf 1777873) (lf 129749620244522) (lf 1777873) (lf 1777873)) (lf 3490125)) (node (node (lf 101716168335497) (lf 1125990074983677985) (lf 101716168335497) (lf 101716168335497)) (node (lf 8191291231262545068174) (lf 1125977980355887118) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577880275) (lf 9076707920249398837318) (lf 16577880275) (lf 16577880275)) (lf 6346364587667236257808))) (node (node (node (lf 110512261177481) (lf 6641602571436743295004) (lf 110512261177481) (lf 110512261177481)) (node (lf 135801968320663) (lf 7748272096877392019464) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976631447) (lf 9224281845351552991252) (lf 122609976631447) (lf 122609976631447)) (lf 139104664395965)) (node (node (lf 1243039678521868309) (lf 9372062982216054931510) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 1564857) (lf 9076464693983683182604) (lf 1564857) (lf 1564857)) (node (lf 16980353243) (lf 9224281854147646013476) (lf 16980353243) (lf 16980353243)) (lf 3490079)) (node (node (lf 1302559) (lf 1157559254048997388) (lf 1302559) (lf 1302559)) (node (lf 128656686547147) (lf 7305577264003856629774) (lf 128656686547147) (lf 128656686547147)) (node (lf 16644636840) (lf 1126008766681628714) (lf 16644636840) (lf 16644636840)) (lf 3391835)) (node (node (lf 130304007577765) (lf 107756703268897) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027432137) (lf 9002920913168100835342) (lf 14027432137) (lf 14027432137)) (node (lf 136905641074869) (lf 9224471026222716846154) (lf 136905641074869) (lf 136905641074869)) (lf 6641539514444890226704))) (node (node (node (lf 42334217805837) (lf 6641611587432091074604) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416524441) (lf 7305658325498614562824) (lf 12416524441) (lf 12416524441)) (node (lf 8120901717) (lf 945838390623158294) (lf 8120901717) (lf 8120901717)) (lf 1056889)) (node (node (lf 47832447000599) (lf 9372062994310682837068) (lf 47832447000599) (lf 47832447000599)) (node (lf 46734412161093) (lf 7305658327697637818380) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604047) (lf 1098969576328544294) (lf 8523604047) (lf 8523604047)) (lf 3227955)) (node (node (lf 1319057) (lf 738671705165406228) (lf 1319057) (lf 1319057)) (node (lf 112713566560397) (lf 738668407033200654) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127639757) (lf 945863679390810162) (lf 139104127639757) (lf 139104127639757)) (lf 3506545)) (node (node (lf 855780697969049742) (lf 141303753916458) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 133055269994707) (lf 6125057704176870785044) (lf 133055269994707) (lf 133055269994707)) (lf 7986667575) (lf 7822230214356251344912))) (node (node (node (lf 96217938927759) (lf 8043699245025388494892) (lf 96217938927759) (lf 96217938927759)) (node (lf 12685107381) (lf 9224254817156718952456) (lf 12685107381) (lf 12685107381)) (node (lf 1794139) (lf 9224317875248083648534) (lf 1794139) (lf 1794139)) (lf 3211529)) (node (node (lf 48929945329673) (lf 9372081032898448162936) (lf 48929945329673) (lf 48929945329673)) (node (lf 118211393167559) (lf 882782497342373900) (lf 118211393167559) (lf 118211393167559)) (node (lf 1056863) (lf 8707773021182350671910) (lf 1056863) (lf 1056863)) (lf 3178821)) (node (node (lf 11678318759) (lf 90162772344865) (lf 11678318759) (lf 11678318759)) (node (lf 114912858300615) (lf 78068681359374) (lf 114912858300615) (lf 114912858300615)) (node (lf 139654084772046) (lf 1108019656671526962) (lf 139654084772046) (lf 139654084772046)) (lf 3244411)) (node (node (lf 16174686377) (lf 909835985037639750) (lf 16174686377) (lf 16174686377)) (node (lf 134704470319301) (lf 9076545763175022510100) (lf 134704470319301) (lf 134704470319301)) (lf 13872528070710125068344) (lf 7379409281792660979736)))) (node (node (node (node (lf 40134926082057) (lf 7822203197156533583896) (lf 40134926082057) (lf 40134926082057)) (node (lf 9002857885867424645268) (lf 630578717441228808) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65427317907479) (lf 9076680871163843870740) (lf 65427317907479) (lf 65427317907479)) (lf 9372076526007534436538)) (node (node (lf 114908697059469) (lf 9372026952319524274228) (lf 114908697059469) (lf 114908697059469)) (node (lf 17114325175) (lf 7748272099076415275020) (lf 17114325175) (lf 17114325175)) (node (lf 1810525) (lf 7453367401470543560740) (lf 1810525) (lf 1810525)) (lf 3473689)) (node (node (lf 10478020867438799912972) (lf 738678858970333196) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 13490495625) (lf 9076707888363561631756) (lf 13490495625) (lf 13490495625)) (node (lf 9445732885817342951584) (lf 891820483057057834) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3162451)) (node (node (lf 11342749833) (lf 141298384650278) (lf 11342749833) (lf 11342749833)) (node (lf 7583965263) (lf 8707745986390446866446) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867093) (lf 9076743949046417866822) (lf 68727597867093) (lf 68727597867093)) (lf 7822104113566684741648))) (node (node (node (lf 614413) (lf 9371909845535072895004) (lf 614413) (lf 614413)) (node (lf 9076653869361651826838) (lf 9224011622776840503304) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068487) (lf 7305649325995941199894) (lf 135804653068487) (lf 135804653068487)) (lf 9445872513899808129212)) (node (node (lf 99516339658901) (lf 9372026955618059157562) (lf 99516339658901) (lf 99516339658901)) (node (lf 1548473) (lf 7231799293808627335180) (lf 1548473) (lf 1548473)) (node (lf 14832803997) (lf 882796790993469478) (lf 14832803997) (lf 14832803997)) (lf 3227941)) (node (node (lf 10671546511) (lf 78068144414734) (lf 10671546511) (lf 10671546511)) (node (lf 59928551710789) (lf 9076464695083194810382) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726091) (lf 1107996566926999594) (lf 15906726091) (lf 15906726091)) (lf 3440993)) (node (node (lf 1062946280693858444) (lf 108862456250410) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027399313) (lf 9002956941965119864846) (lf 14027399313) (lf 14027399313)) (lf 1135041812513849524) (lf 7822131135164449013776))) (node (node (node (lf 112711552868493) (lf 7527082324569524437036) (lf 112711552868493) (lf 112711552868493)) (node (lf 67623924949035) (lf 9002758780282980319240) (lf 67623924949035) (lf 67623924949035)) (node (lf 8120901657) (lf 909809593067388950) (lf 8120901657) (lf 8120901657)) (lf 2105593)) (node (node (lf 1252047979033067543) (lf 9298140914424935563348) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 178126521466949) (lf 9002758782482003574796) (lf 178126521466949) (lf 178126521466949)) (node (lf 14967070927) (lf 7453367402570055188518) (lf 14967070927) (lf 14967070927)) (lf 3424565)) (node (node (lf 160531650773029) (lf 882786895388745748) (lf 160531650773029) (lf 160531650773029)) (node (lf 130305886822541) (lf 7453223274187839537166) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080994218401956012) (lf 1062958370958917682) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3309941)) (node (node (lf 3288703017) (lf 141303082745906) (lf 3288703017) (lf 3288703017)) (node (lf 64327135158341) (lf 7453223277486374420500) (lf 64327135158341) (lf 64327135158341)) (lf 140204444672215) (lf 7896161305839299887120))) (node (node (node (lf 95668115996815) (lf 9371900847131911159852) (lf 95668115996815) (lf 95668115996815)) (node (lf 12685058221) (lf 9076689871766028861448) (lf 12685058221) (lf 12685058221)) (node (lf 12765696389844770185298) (lf 9002758795676143108132) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 3375377)) (node (node (lf 84628054252200188107194376) (lf 1157503178686709768) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 14362984647) (lf 1098955282677383180) (lf 14362984647) (lf 14362984647)) (node (lf 761889) (lf 8707809049979369701414) (lf 761889) (lf 761889)) (lf 3293509)) (node (node (lf 26940786663461) (lf 882795691481792545) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912858267791) (lf 945833992576647182) (lf 114912858267791) (lf 114912858267791)) (node (lf 1974385) (lf 8707755023276515573828) (lf 1974385) (lf 1974385)) (lf 3416479)) (node (node (lf 168229171789875) (lf 1157559257941311558) (lf 168229171789875) (lf 168229171789875)) (node (lf 134705007206597) (lf 891794094777778196) (lf 134705007206597) (lf 134705007206597)) (lf 9445854497302812229816) (lf 7895918115857467949080))))))
set_option maxRecDepth 524288 in
private def p25935 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27f4222841911610c1606080650556284c03380170cb6147428c851505a20b2c1708e0f06c200244b3810d080a20942c980f50a4625c41978e228557030432d865f116e197445c851d0a3214542ce859f115e0b84206800906d50196060865b0cc222d432e88b90a3a14542a58871055601941b542ab8cb6198445a865d1172152c438888f00ce005c32f88b70ca2146428a82d105960b1416a82e1115e167c22b84a90bee1d9c334872b07d202ac0868825015e3902033c0c10cb6198445a865d1172147428a85830a96152443888ad111e1d3c182836b008e017c03387d91076053c0f384b104ea0aac34086690d4a048a447c65b0cbe22dc28c82d10596092c12288a9104a223c061810c8e9f196c32f88b7115e115c32e88b90b3e198445a85830a9222b42a588710182194416782c50bee1da433586830e9e38d448987d903ce170415581c502ca14ca3a7c65b0cbe22dc45784570cba22e42cf86510bee1da433586830cc222d42c18549115a152c43880c10a3a145445382ab063e0daa155c04700be1f640a782aa8b07030432d865f116e198445a865d1172194448888a70b061d44335876911521d3c457859f10a3115c2fb474f8cb6197c45b80c1122222a418c8661116a229c2c187510cd61b244fe874f08be209401c88510a52062a454c2490496214401c88248e9f0304488831f0cb6198445a88a70b061d4433587690d3a23e432f88b70cba22e432885190a2a17dc2fa859d0b421d3c206888f01fa031c41245838cb6198445a86510b05229e0f281e710a200dc3ec474f81a6170c060865b0a32143c18c89fd0896108445843058182196c33088b50cba22e417088ad0a920c7c48842ab875a026a060c53b0a8e196c32f88b70cc222d432e88b90ca2146428a850f0aba156c45382ab09f61404228845708b6117c45888af115220941708403080a167406080c7107616ec13a858f0c5611243be81010cd238d43a787d903ce1622155c8a70cc2197429d855b0cb6197c45b88b90a32145471e80ab055616742cf85a1115e223c20180c7019a0b541708825107622a40a684b104ea0c1433486a502410c1632d8661116a0ea432f88b70496053432885190a1e1a6c384876701f60c142fa80d30842170c22488b0855738f405585470cb6197c45b8661116a197445c86510a3a0b441678e3f1076052c25882751c7618ac155824904961df43c08851104a19a4337874f0d56162409283a9075a011c45487d9007202a271fce3d0156198432e853b0ab615742a3865b0cbe22dc45a86511c7e17dc3b387690ede19a4335866f0efa1d443508e43104a053407f80171c6a1f64722c1e7075a1622721c65d0cb622e432880c1017e22bc44784a904df09bc3154e3f8496091441280bf111d38f645386610cba14ec2ad855d0cb6145416882c51c7a38fc720c83b00ce04d271fc5470cb6197c45b8661116a197445c86510a320b4416584b104ea18ac71d877d05560924125866910a220943a7810d0b1200e41d488a89c7b196c32f88b70cba22e428c85150b3a167c20388ae9c7709d425885f70c5638e63b38e378efe1df271ac51d05a20b3c02f80a8914f229c7194e319c620b7a719c65f0cc214ca718c7011c5f199c0b14ded8d86286639c86fe914f198432e853b0aba196c32f88b711720b2c16282bd1c5a148c2cc8ded111e168450c88a69c5b164c29148a784ce229a50cca1913a6097c4f04e2b939e24d40d6898e9c53097c6e74e278cc2197429d855a9bc7198432d8de29c4b04fc08a4e098cc2197c32d8e090aed19d63b986749c4710ec17f4e218416058a70fc47b0791387632d84eb0a3d07c60f881650341386e15985f50e861bb2707c3b71c1d385e38b81249c07143c32d8e028943194c25086090a0e385c3234e198a0e378470bcdf90e751e0e33987831bc138560a9827b052a0b4a709c5910a4538460f481c09c1f0b841914e0d85c212ec1b14e0b8b2a3792704c5210bd138161d88e050a3d0cb619683669c0f163c2f54e05861e0e5a701c3970a8615e2700c5950bd137fe12f82009bfb114438b4dcb8ce21d1a34acdcb0d291d0e33587688e2f141c352877f0e791b464da811e895b19bc3a18506836b12b42a781b506961b443a287169bf70acc6f086e91bf31e143c14df78eea1a526fac17b0341247e200821684ff07c413f81651242247c1694df383e209fc0b281ba9be305546f3851905a537be2ca85229bdb059413f8216820f05540834deb8a7a148a4dac6ab056619bc378499d936a26cc169499b933626741694ddb879625766ed869492b7256c4ae82d29bd30554238810a9bcf055408546e38f0a1b8a6f2c5410a45378e2a085768c97194c26b864a9bc3194c32547778efe1a92391c7230ec61dda398c7850e611c6e3c2871a9bbf0f24393c7270b5a19943af46978e961a5a6eec51d0a2a001c000836a8e0f1ce43834ddb8eea1c82362c6f70ee61b4a333c6670d893746330865d1ba137666e0871e8d131dcc3444dd783fe37341e44dd58e721c9a6e9c05512691c963a587249ba30d542ad4dcf879608046e6c7270e721b6a6e5c7750da937263698dc78ee61aea6e2c20703fd370e32f865d07f616e236cc74b0db11c4616d87111b831dcc37b4dbf8cbe196c21c85e88e0b1dd438246cf8ec61b3a6dec43b07b5) (q (ReplayFast.packedGroup 6 0x78416a82e110e20e9c0da40918ca20b2c1628e56811b196c330808f113e1d9c32f88f30a320b4416782cb058a0af404681091be2031c470845701220924429803900cd024616882cb0a320a9c084408d942e196c32f86610a3a0b44167808d0fc202a401980350a71023632d865f0cc223cc14988e708a21cf4358865d11ea12c40a58a170ca2030c15282490486214c03286eb01c6040442484d50a0e04f4048808d11f9030e32d8661011e227c14988e70186196c33086510ece197c47984510a320b4416582c5021a001472bc21f10a316742fb46eb85a20b2c28c802f02190a9e32d865f0cc223cc32886e10bed0a4e32d8661011e227c3b386eb0cba23d413a814b0cbe23cc32880e501ce2124032824305260acc15386e1018e214447042a78cb6198432f851905a20b2c08682a71cae1f8401985389caf198432d81e3005e214a153c6610cb600d401c87e103c6214a047c6eb0d621a6c32e865b0cc223d413a814b142e197c47986510a3a0b4416782451cae20bc72d84f308a2115c22d88e711c2230472e80e501ce21240328293056604f403580a50fc20a9c0474e5d8a320b4416580c502110a9e330865b0a320b2c15381e30116214c09e8039109203946f3408f8cb6198432f88f31cb6116c460845111ce13cc34d8e57105e091437586b10cba23d413a814b142e194448d80e501ce21240328293056604f40f1808f10a600e447e4e5b8cb6198432f88f3048a197447a85a10ece396632885f69caf09140a5845f015a03ea46bc14d11ad381e32f865b1c0d395632f865d07ee164c2dc469d8ed61a7250bc6610cb6197447a865f11e60b2c162800b0012003410a889f0b4222a44f0c99312d608144f049ff942e27fa729c6ed0565394633487670bed393e16582c50429393616582c5042d392e0d085329c930e4c2be4e038cc2196c28e8e030af9033647080cd113d1b8632e865b0cc223d432f88f30b3e168447080c7113d08b63b8822d0ce21b8238bc717024537363b787450d41285e489830313dd27f629d855c93bf198432d81d30af1263e29d8576925309d4092426f8b4209ba342c6af0e7519b633686848d5f1e14357491f8a7615e246bc0ff0e9e049244ac3c7107737340fe46ff92e2277c16582bd047a285411480648ccb197c32d82cb057a08e411d858f088617a2200c10101dd084e200800310e2198432f865d05960af429985310602389c4948665042616ec2c789f10dfe223c11d883b13411bfe4f588d70d75084e43886610cbe14cc29883011c4e24a433289eb04261bfa35dc6610cba196c44a89fd11e9199632f865d0cca16ec06785b88ccb05f443885910cca080c10986bb0dff002416782c5038a225448f46bb942e263c0b086bb0cc61b4c0ff825f139d19962c985910a4205f432f865d0b820f743328a09142e0b7437b86630e3e0f2423b847b0672280a332c8710cc2197432d83451c960b7437f86650d8639240af4e4b8012003c490492990e224a44ed4e498a9a153c47a492993be0d1400489289c8f11ec7144e439bda0b72720c9f1067e281271fc8310b9e20b271ec4470bd138d632f865d0cb623dc2e788ea93fb1534444491f8cba196c33088f50a3a0b4416782c5015207143f1888900aa153449a48f98cc2197416782c50376158a44ac6610cb62252469c6610cbe14e244ac5490a9e221243ec6610cbe147428c83230a611006200830490e321c4713865b0cc2234c32e88d9112a152c43e88d7858a0b3c0de48cb846e17ba44ac895116f05f471948959c4e21c44c7865b0cbe235c32e88d9112a232c2cf8a130b820c14033820313d60c0445882da912b389c4ef8871131e196c32f88d70cba23641ee889513d60b7c45a86f70406168410286631426259c369871f0b760fec2c785911412285450b83c70792173c3038200912b389c4ef8871131e197c32d88d70cba236445b88950b420814509840112cd22de16582c5123e085245ac2df116337b40b048af8cc2197c0cd8532915b0b3c438865b1c4e197446c866111a60b140e2887d0a9638aa454c65f0cba146428a85bb0b82164c2024871801621c2453c51d05a20b3c01b80a890e3197c33085330cb621c40b48894911f198432f81910a6521c6713865f0cb6235c32e88d90cc20b2c15e82030b42223c50985bb13be163c2998a15032221c44d5488f858a389c167865b0cc2234c32e88d90a96070443e4871847620ee1138064904b0b6c3eccded02bd1d3e352877f0d351c3633687528d97117c71d4583859e0b140b58001038912a63aa870c818319c4365406580ca019e330865f0a610196060865b0cbe22dc33088b50cba22e403288ad0a92019c457859f14260c144f585330b8216e40be82030b2628244ef83e103fa259c36982130cc6263c35d8160860b197c32e82cb058a170400880130429019e17280668557059410f40678cb6198445a865d11720194456854900ce005c060851d05a20b3c1558305015224d43ec8053019620ea182c0090557019c00b85190a3a0c8c32d8661116a197445c8065115a1524060851505a20b2c4b3810d080a209407a8971087603ba032c06501820aac509833d0a3a145425482e1060a0daa254c3010182196c32f865d0a32143c2e085b90406163c2c98a151412277c0fe86d30cc61bdc16d89eb0622) (ReplayFast.packedGroup 6 0x197c33088f3059e0af416282cb011a034c0638df1105e092c22f865d11ea194471d40cf8a3a285c048851506c60d9c2a3865b0cbe198447982cf057a0b14165808d01a6031c6f8882f0496117c16880a90fc2197447a82750962052c32885190a1e167472a862b0efa19a439e87670be6170c22488e7083a107c498890f012a141a063c091011a034c32e865b0cc223d413a84b1142e197c47986510a3a146428a850f002e033c47080c7105e117c125820d0b3a06d44568e0d06ce0d8c2a383f70c561df433487670be6170c22488e7083a108417e89fa836b052c32e865b0cc223d42588275036a048c50b82cf058a015c44281c1142e196c330814b0cba23d42588275002e033c47081b50246015c442833d018e20bc32f88f308be092c08080ad113e08342ce808d01a6194416582bd0a8e23e431581650efa19a43b385f30b8608f40328179045208ac4cf420d8cba196c33088f5096209d400b80cf11c2031c417865f11e6117c1258101015608320dac65d0cb6198447a84b104ea005c06788e1018e20bc32f88f308be092c08080ab036a1674106c2cb015a227c1628218836b1a9433487670cb6198400b80cf11c2031c417865f11e6117c1258e588203052c0da40c781220234069865d0cb6198447a82750962052c50b865f11e6194428e85190a2a0b4416782cb058a042437080c70156227c09086a70d5619ac33786df0f02083431581590a8e071412240cf8cb6197c33088f308ae197447a859f0122023406982750962052c50b86510a3a146428a82d1059609bc41781090156048435386ab0cd619bc396878107d218ac16a836310e2084c1a2893681230234069865d0cb6198447a82750962197c479851905a20b2c0488017019e2384137882f02020422137c4570296092c05781b581fe1d3c090410180060242067c0910cc2196c0da88ef092e197447a82750962052c50b86510a3a146428a8007080a100c055859d042604841b586ab0a8e19bc3c0862a8123198432f85310cc2196c06788e10a3a0b3c1688a1701521f840da88ef092e0c0404888fd121e014c1e4871f05ca198c48686f705b10246330865b019e2384048865f11e60b3c15e82c5059602340698df1105e092c22f81b511de125c24d865d11ea09d4258814b0ca203d409086a50cd21d9c2fb85f50b3a170c2cd40cf8cb6197c33088f3059e0af416282cb011a034c6f8882f0496117c32e88f50ca2167c728810081230f7432d8661059e0af416282cb011a034c6f8882f0a3a0b4450b80a90fc206d44778497019e230400d88fd121e014c1e488ad0e3e0244331890d0dee0b7a0edc5190a1e0bec22340cf8cbe197428c851505ca101420180cf0b7506d6330865b036a1324473808d01a6146428784cb11b60af416884cf109205141c384470786197447a84b1064a13d403580790fc201f444581db04de19cc39a84830c0211dc08e8119058a099a137c08d01a6197432d866111ea09d4258814b059e0b2c16282bd0cfe1a8c04c8121002e03d46f8882e836b197432d866111ea06d445f860704dd06d60da8293858a0af4133426f864a197432d866111ea09d4258814b0cbe23cc32882cb058a120439a86730d461dec0908627015616742d08219113d06d623b8325011a034c32e865b0cc223d413a84b10296146428782d105960af430085450902186439a85950b3219cc11e84490d460194473812101ae02ac084882e818738e42f940918cc2196c008800705c60b9c46088e1012206d2047c2c5059e06ec330865d10e2158c35d8e2a811b197432d866111ea12c40468669011e194432f88f30efa030c2a3826f113e09d4152862a81870a4c04686690d4a285c330865b0a3a14541b582a71bba040406188e105c22302153c2a70cb6198450b82c5059e023c0e28885036206cc4bd42a78cb61984047808d0cd21df432e88f504ea12c432f88f30ca209bc315889f054b16747264293811e285c330865b059e0b144388293038a221435d805712690a4e0478a1711f1023e002808e848b0d9c35d8870841b1684122820c811f198432d808d0cd2040447086a50526023c32d866105a20b2c28c80ab021a20bc056889f0a3a0b3c50b80a90fc2230446980c302ca014444242938cb6198432e88f504ea12c40f0c14b024106d632d86610a3a0b3c1688a1701521f8428c82cb021a240c00d882e8203196c330851d059e0b4450b80a90fc21df439586a50cba23d413a84b10296197c47986510a2a167c22b862b0a8e024449483e900a60b541b588ac8123198432d851905a20b2c05580af0121030e32d86610a3a0b3c1688a1701521f8432e88f504ea12c40a585190596049447e80ab00360246086882e811f196c330851d059e0b4450b80a90fc2023433486a50cba23d413a84b10296023c170887100a6048a047c88f0cb6198428e82cf05a2285c05487e1011a19a43be86a50cba23d413a84b10cbe23cc32885190a2a0c8c299808f00a2014c44288ad02ca0dac44f854704dd023e0a585190a2a0b44165891b024a02ac0868405081a10ec33280ee811b197432d866111ea09d40a58a170cbe23cc328851d0a32145416882cf0d361d9c047889f011a20bc22f824b01fa03ec00b80ab015e02a447087e10032006c42988c1012205640b2888500a2030c428840c8187))) (q (ReplayFast.packedGroup 6 0xa9c48288b9003208fc0b9885483b7196c32e88a1011e01740338319062202c428e82cf05a2029c3f180910cbe23dc47285a31226022400489368163024432e865b05a2146428a82cb058a087c086822b081a2284419896b01622392063c0c70d41023e007808e82d70c4403341658b2e076a047c05d0cba196c32f866105a21474167808f0fc6029c18c8530811f0014005808e8187165c6df408f8cb6197416882cb0a3204344198159012214541628135048a211405780ad11ca2284206808f00a222240b28e32811f0b5432e865b0cbe23dc04682cb057a23f40b5801911862154170827f019d0176048865d0cb60b4428e85190a2a0b3c16582c500ba029c3f180c3011e043409a8833108a091405682191141023e330865f0a62198432d865d0a3a0b3c168805d014e1f8c00782730cbe09d429980ab05aa030c04683ad03ce053c47b86510a32143c1628e030b0e05cc0dd8753117222243aa8243011e1db434f872f1c1e239422b85f50bee170c71a85a30896111445080d3078603ec1f38833095602fc4224275859e0174330865f0596392a139c05d10f9091648c8903011224ea061c00900ba030a0b5c45f075a079c0a7801b01360c2c34386f50e1d030e048865d0cb6147428c800d00160c8c11589ff1185017632e865b0cbe23dc033816b00ce091418f805d0cb6197413987e3029e005c061874504ea1d4c3aa876d0d42197c47b8651116e215401c819f1066117c07f85f7015608aa13ac08d0ca2161a061c067063e0174122808d0ca2030a139c02d00cd033605784ab11ad017600b80910cba196c32f88f7011a0b4428e85190a2a0b3c28084fd075a0e943f188d9014a00dc01a805f00ba011c42a883311122114124827111ae02bc0664245811a197432d81e503ce215401b87e28457024432e865b0cbe23dc28c851505960b1410f840d1142168c47240cd81561034472409783ce0eb404b40918122005c066859d0cba196c32f88f7011a198432882d10a2a0b140038001115204d4422814b0456230c29c83a908b600bc01588330fc6092c0f385f70ed21dac34187510136391402885470b062222115c65d0cb60b14066851505a2000409a88450296001400b859d0cbe23dc0468651059e00c401688330fc6092c22f81e7075a17dc3b4876b0d061d4404d8e4500a2151c0e288888123033428e851905960b14033822b11520c8c048800b042908ae033821385ca0c120edc65f0cb617a20b5c2490496215401c8832819b00240488011000621f2063c74501871d5c2c3409182d602441098011019902460b586610cba196c28e851505a20b3c16281350122030c4388563019e031c05280a9027e196c06380070052091421d80ec8187030c06640cf8cc2197406788708187197c32e82cb058a0b9c00982150b81024628a851d02d60b14168813504560244061806505960af4066823d0b1e148c32f865b0bd219742dc82e103b60cbc29d836681230b44165851902120b1428a81350cc2197432d851d059e21c42b186bb12ce25c449a8091048a001c054891101ea1e9a122c6bb1412259c32d85190a2a10144f583e1107a015c43f422b82d6198432e850f05a20af472a80cd10e2158c35d893513d60d045018497022a08ac0a240c382d6088470380c31caa033443886bb0cba198412280cd8a3a14541b1836b0a7e0332122c5630dfd030e1108e0705a20b2c28c8109058a145409a816b0b3a023432f865b0a1e112406182a704ea152c1398843048a20fa13ac65f0cb6221c44082458b9e0912139c2211c0e146428784490b3a05ac162851505a204d4165810901860a9c0a686610cbe197432d865104e609d447480af01ae238c4b88405054a158a153c65d0cb638d412288ea84e7194416c40c3811a197c32e865b0ca220643f58831106620b415382730962090c2a58451018618aa0b5c2cf058a06ec007816a84eb12c413a862b02421e04171c7450d550b6612586ca8557163c29142a78cbe196c71f42a585c20bf20b5c16b002622a2122c0d712e508ae32f865d0a3a14541c383350676148429f82fb0b720b841b5420d8b2636f20dac6710d710336330865d0ab90326330865b0aed031e04887af00ae1f52048c05300aa20e2046c2c5142e1454168865b0cc2023442081350006031c50b80c9012224da064c65b0cc2023442082c5142e145416881350cbe197406480cb0b810246048865b0cc2147416782d1142e02a43f080c70a2a0b140468841026a1464489808912a20334417801b118200441b1836b064614fc1c3833b02220202066ca170cb619840468841058a145416880bd0269031e1628a170a2a0b4432d8661011a210409a865d11ea197c479859f0b420332048c65b0cc2147416782d1142e02a43f08091058a14540468841026a003c0dd409190e2285c330865d0cb622142b186bb1ba5023650b865d0cb6198447a865f11e6147416882cf05960b1415e808d01a6031c0548df10fc220bc048887100a623f407a80191232214c10989370b42227c6f980cf8ac61aec49a40918cb6197c33088f3059e0af416282cb011a034c0638df1105e092c22f851d05a2285c05487e10122197447a82750962033c0da859f0b42238444f8e0d1182234c00d88fd0202014405582ab110906d628e8a17012214541b385470cb6) (q (ReplayFast.packedGroup 6 0x15da2d0c5a10a7e21121a5c5990695212610388b4908b198432d83850aed210e17b8530908300b405440598226016403f483f88f60f2a41ec839141a0f844b5483987be0f944b248338a52266a418c53f06ba0cda2d0c5a10a7e198432f865d0a3a146416782c50a6215742ad853306460d740cf81ba905f198432d891e807300e412b810c905b166424c83d89033021404087eb83da02a236ec1c70db91f8e14d823c8fc30c0417e47d9844205e23eac19102f11ebe1ee875a8f4f0f741eb478589321d1a3c0c3df0b591dfe1ef8bf48efb11b4084477597120c0c517477387660bea3b5c3c70ed30c0420782fc8ec706440bb475d9bea05d23adc33f05bd1d5636282de861b0df418646198c3e186413e859e8ea70a0c2cf475184a616223a7c37d0e970c5417d47498a4a149c67647478b320f6a3a2c19902ed1d060cc822f02f11cfe15c82c7039a065411e81748e7b073439dc19502ed1ce608a8153025e147a39bc3e3078d1cd611486fe8e67092c26a430d861a0bea397c31105f51cb60c1815e8e571c941e5471d8e861e22337c66f0c4d1c5618882fc8e2711942c4470b88ee0f2a37fc20703f91bde09580148deb06bc0b146f38d321922378c13f00fd1bbe0bd817702821bb6127823c8dd71c34115426584c60992374c62709520c22373c20903f9099613282d28dcb1314144813c8dc318ac36946df867e0b6a36ec22102f51b466ea86c28d97074c0bb46c987260bea35dc2050d551ae61f1820911291ade1f086908d5b064c0bb46ab83fa1a966e481628d431bec31d85528d3715047094699895a1e322a8c6210afe1542348c3c70d1f376416f468d824e046232ac2010cfe1c4a253c14b1c2d12860a586d088b30a4425040cd88b20332137c4ab04dd02c60a680b08217129c08545f78cae17da2fac6570be9048e0a58122823f052c08f412582960492323c6530c8d192632986488c8b194c322409b829e026a2c0c6590b0103fe0a680fe81f7053407d40fd829a03f2314c6550c51161632c85848d0f1bd437246858dea1ab2341c7450d6d19fe37386dc8cf71b9c34c46778dce1a42339c6e70cf519c639c868e8cdf1d5438e466b8eaa1c52334c76b0e65198e3b5872c8ca31dac385464f8efe1cda320c7850e6918fe3a5875c8c7b1d2c346463b8ec61d2231cc7750ced18ae3b9875a8a0f1d1c28346278e82141a2ffc73f0a0d17ce39e8506874f1cec28342b38de20aca139c6ef056504e60a481388277052409d4099829e0262122c545074d07961d481e4843f13a410f406180c209ca0edc65d048905560ab81da80ab055402a4097829e025a063c4a5018d07c612a81f08153055c05440a382ae028a053c157014d02960ab80a4828b05440a2410d82aa0432084c1550211173e2c98dc28b4314fc6e8459f8cba19022c4c65f0bfd161e32d864e8b07197431f45398cba18f228dc65d0c75140632e863884db055c13640e782aa039a27ac18b05661bb43b586c889ab0acc2838dcb0de512c637482b2890704fc040444787260bfa210c13f0235107e457887c87cf17ac11b8e3c874f197432d849b0b2a18620aec20702b90e9624b833a8697197432d84950c310b662d089e080cb0b64168865d00ca0b6430288b2865f183439183ca860b04fc07842e7827e0212172c9a7044e277216cc65d00ca228c30188a485a318243038050854f197443888bd0c0622ea152c923036226aa13fc8cf119a152c43b42758b62148a139c0cb050a04f20f2c65903ca162209ac51b0a220a0409a426d878207e40534245851218fa11fc3b7096a147a115c6590b0d087e0aa80e50289076e1df80a4827b054c09a40e781ce094402a412188c613941d8851e82170b5c1d1834a819f141c342813c818f052c13681208163114c06a80fa8123053c02984af0249023e103820b181d01762c983fb07b10156233810880a3014402e800100160024058405180ba024432e865b059e0b140288005000606ec1158889132624dc0d689d280a3197432d82d10a3a0b3c16280a90fc6014402a808f0381015632d865d11b2222402a80ce811f389c028c51d00ba014428a836306d614fc04783870191023e43e805d8122197432d865f11ee0b4428e85190a2a0b3c16582c5000e00340098011026a02a410f810d108a1f8c4508833015a25ac48185a30036239417288c280a301740b5805d0cba196c168851d059e01443f180a70632019a028c10b07ba023c063893d128a02444a8822b0cba196c0018009018a032c47f89171066211400d801900a205963ec82dc821702440638951011e197432d865f11ee0b2c16288e50b46085c45040c7811e017432e865b0cbe0b4428e8519059e0b2c03383190622029c3f180b1018e042c0b280e501c622e42f78e35122a0224004893882cb023c02e806706320b2c1678165034238ca0b2c65d0cb6212c033805d0a3a0b3c1688319014e1f8c03888dd05ee0b2c28c80c7021603c4037888d02e638ca063c05d00ce0c4404780910a32145416582c5018e100c10b81da818f197432d865f11ee20cc22f824b011e01740338319062202c4055808d0a3a0b3c16880a70fc60eb40f3814f0ca2059406980c701f5059632d865d0a3a0b3c168805d00ce0c6405387e30a1e0b2c15e8145109601bc038888d11ba0bdc475816501aa) (ReplayFast.packedGroup 6 0x103c20d885512dd0a96028827f0a420a4c422852513810a4e028827f0a42019c032825f01920e34020894280cf09fc290805101920e340338293139e01044a7429380a209fc29086610cb615e4425884500ca197416782cb058a0af415289c1111e149414989d70b1e274c10b8267133a188c1038890854b09fc29086610cb615e40e3865f0a6605f415281af03521b346e3815e854b1984028827f0a42196c2bc884b111e03241c6804112790a4e028827f0a42198432d85791096223c4bd427f80a2084e2a1852283e30b7c0e2ca190ebd06f636883c882d719fc0ff416791620b72032c0651402030e0288543108901964ec80510a5226bc2a189df00822552028c0650186168402840c380ce147428a8367001a0d82028c051001a146428a8009080a002c2e786050cc2197472788a91072030c19f896113de276c10488970a92226a061c65f0cba232446382d91125014603386610cbe0b3c1628051038a059c299405182d6173c06180510362019c1af8013001e152a028c5cf0cbe21e40288e0b114a06f2061c0c30c0906f62e289d682d7173c30283430187011449340658c0a0194450408d8246025c33686a880a3014443840658c0a173c149833f04fe019428e851500ce084c0b583610c02197428782cf058a06f40f8887b054a06bc04680c3093a0a9c4c542a5852607c430285cf067e09fc28e851500ce084c0b583610c02197428789d70186127415389cc852709fc167821300ca173c0b586010c0a019c28a850f058a0af44f88981018612744f489db04ce06f44dd847b04be06bc439427f842605ac302883d0cbe084c2e7851d0a2a019c0b583610c0a197419f8871054a07c6032865f0cc214cc16782130c0a173c19f862303e2147428a806702d60d84438860302fa180432e850f058a06f413f849d0b26107c2dc820307ba22d4022897a83e3198432f8531060214cc0be8993111a2092032c5cf111e01940f8829305ca188c29389ac85cb147428a8067042605ac1b08605067e21c432f865d05490a4e109816b0a4e26820f8c065111e173c28e851500ce084c0b583610cc2197c29883190a661804302865d0a32143c14989f113de030c311849d080627a423d88cf11da23c446f854d0b46220c0f8889c85271814109816b0cc2197c298853302fa0c0428e851500ce0d842e78065067e0a4c28e851500ce084c0b583610cc2197c29883190c02181432e850f122a244c0618623093a243c153c47b119d0a4e19f86df0df218e40138025008a0a4c31189d28527198432f865d11a20a4c46a41698496117c0b442938496117c1d681e702d317d4115870d0ed901962e7821302d6198432f853300ca05a420f40658426223c3328e070a3a1454033816b06c21804302865d0a1e1274032847b063e283c43882e50c0622aa032c213111e1994703851d0a2a019c0b583610c0a0a4c1538065067e39044d0822713b50a4e30082928b9f181403388a2883f173c454431f80ce282419f89e8854b171446a421384261814294887e8427181428e850f059e0b2c16282bd110a0e5c109854113be21da109c21311421812109c2a50cc2197c29885330a3a143c44283970c0a019c32e8519059e0b2c16282bd113e22bc447841f03a621d40de807f0022084c09f810d008a256c4e9896f139e242c31180f5102d0a963028067059e0b2c16282bd114e266c152800b063d229e033888f083e00341af4885910a227e15e82cb058a0b3c452899a863f019c4d586610cbe14c4180853302fa0b3c1658975034206bc18f889f13412216330865f0a66196c2be80c902e614842f588a5110a2702452c0450c09215632f865b1195210e11281fc811b019c04646058c0a210c4e4841f001a00f4497460593922154452860490ab210c4e481d30c09210e32f865b05960af44d2884310aa149c50283931c12110c0648521047217aa452c6610cb6392243ac51d0a3200dc453800d0645210e16782bd03ae198432d8579134a0b3c15e81d70cc2196c2908e030afa198432f865b0a4e281442185e88c0b01044a5454b93760b2c16282cf057a256c03389cf0cc2197428c8515139a10141f088751192152c46242a78cba21c44678605054d09fe330865d04fd228e02289ce914301144ec489f867e2092446c067142606bc4e9488b8e8617fa444c3df05b9221e36c81fc910b14944eb48818082254a1f3c65f0cb6146428783e6811b28540d7899480a302342a4805090fb125c19c45a18b3237921afce2b06be25ec0d8892086bf06bc0d9892680af052c13880570e2d067e09c81b50a0d019e0cf830100cd067e330865d059e0b140cf816b0a7615742ad835f0376223c2d0887d10ff01144e0487d859e0b2c16282bd0a5221de022899a8b430b3c0cf816b058a198432e853b0aba156c1af81bb111e168442a482f841605820cfc6610cbe197428e85190a6614c40be882f083e0c8c0cf853b1c4e157419e81ab10ee20944ba8529130921de20f89e30a522682417ce27067a168441789e5107b01144dd482f8cbe1984299882f111e05f432e883d035627f241ec5a1107a20940228986907b20944bd4839907a27bc41c89e907c6258242ac9f90a522692417c82f0cc2196c16782bd03ae14ec1c9857690a714ec29148519b820b72425c6610cb60b3c15e81d7071a)))) (q (q (ReplayFast.packedGroup 6 0x11842064973976601145bf42c388f60b0a42ac739060621524b8c1630aa618ec35f491192222e9a4b7c529175925ae2948bae92cf14a45d449658a522d724b0c23503a205ea1adc2a30bd50d461a8835a8ddb05ec376817692b7066c0bc48f791e623da453c29512b50d2e19d88a70695256e14b817a81af07f406b80b892ab144c28b840c832f065c0bc495384a20422150c2a1028925460f680a6927324e459e82051725253e214831705f909e613c8068929714945c249498cee02e24a3c525177125162928b9492870584443c8870d81250625b8500927b1034289805092771c04494c6670cfe24a249cc20704162cca49bc20712511b8637085ac926b1b0c36d892992520582498cb8d125f01145bb47278dfa1c9439c454f840e0f1c393871f1b8e37040b1854f05bd24a60be87d903f9249e3948701078e0bc416e492386060b72490c31708620bf248fc4b309760ce248dc33f0655172e2e585aa923301145c2491786f20d4419b491581e6009a489c42d07ad1c2e1b6870b067512562928b7486bf1254149835f067524460228b7a921f2edc486c0451705242e5af804516ad241618c82fc8fc31f8416e43299432375416f83290791210e0b881fc8817081c421440988161444204490396ce01145b748ff8c7e1b0247ec25f115d23e624d88ca8687103c1a1435b86b6030a47bcb3b07ca2efa47ac33706760cf423b85188d431a8416f46fb8c761bea479c3df07c22cf2477c47711dd23c61c28337043b087419d48ef867a0ce2399c14d0e6523160a688c49107053c4414753852a08f2152c2a50ea50af623682bc80af12bc02b4459899a1162445c14d111522ce1ce88b291bb117c46e48b18a7e22c213fc53b04fd0b6612882d88527151414943438b2a0d0a18fc465063d0b3e1e082ce85970964165403988e200e2030c4bf00c1076e26281da91db0ed405248eb8b1614ca108c21102d923a60e6817a91cf08dc0bd48e588b617d229cc4b70a71238e0ee822a91c307ac14d817303ad237e16382c10429237612585f491b7110c17e48d58c12235246cc53b0555235614886468e4f081c39383c691a7162c29848d18c9a187a467c587119b14ec2c5857890670e34419473388be1cca465c53f06ba0ce2441c247110523262fc8530918f17e429948c58496117c70d48c381560782460ce370c511bae32486eb0f1522de45b8588917f1c3443b48838032078c44180fe9117195c125845f111617d245ec2fb05fe0c042078870917722ec5f183e1194522ee1ef83e317b522e60d6815e916f1a6c2c348b3889e134428343ff83e602a21fec3fd07fe030a458c355067122be0d7841e915b08dc30148ab85fa0ec417f48a9850e07a40dd485190a20bd2453c339075e0cea316c53d0b2218b430e48a5843e119c07282b70211228e1f082dd0dfa1c9444f48a1874a125c3a3c52107b518662a2861886bf0ebc2cc82650b321d1c1af83d8913f0f841e4489d87de10b41ea48338a860cea391c63d0d810aee1e487230c15055e15d815710650b26188853482af055c0a8808100fe0e4c0e982c8912f064429a4833857620ca287c20507c2375a15dc15302a2126c15d42c38c46377a15dc2c30576143a448c15702a20e1c040488f8c460f9410585ac911b060c4124833906601140218940906727140208948883f1a940ff42c9883e0b22166c5f90b750b2616482c3059a0aec41989be883f011420f488583c204e435786a291071a7472948818bf214da43fc28d05652146428870290f717ac2b285308ccb0ed4332425584aa09340bc4879897204f20e1c31905f506fe0df82c1038521de0f383ad045521d6234846105f921ce0dc81b700cd21c61e388559bb20b722bec387066d15ee17f857b0afa1504169484b9c6e1b1a422c5451bdd20f62a18839871a0cda3afc23302f51ce620d83c68e4309440bc46cd896e160a33ec19104a605e2332c1ed00f60292330c3df0a31197e275829f853e161a10ec2fb05fe137410e465d8c4616b232dc4c30279180e0e9817a804b180c0124369888603ba1b2c3690a260d92302c0330219180e33987008bcf19d433e45cf86060b6a2e2c0f5004d16ce0cd8176843b118c10e454d853a03a427481448a970f9416e451f832214da28ec6770e51146616f85159bb20f22287c2670225107e4fa852913450f9e2ae855f05060d86260853886bf11841a5c4e501850d0e32685e8863f17843a842e5887a165c1eb42d981c60422169c4e7053e179c2c342d188e6096408642cf83f202a2165c47302110b16001800102790af6084810d000e1024206843d0b2e12cc1ed42a788860bfa152c5b30506148c2a085828527125419c427f8b1615ea132c4b509760f62122c58b0abd06660cc823102f101460288738847f0144132421d80a208fa090c0510241086e0288e148193014470240c380a2147a033c05105a5019610e82bf04350146033805100ca15144228de3071a030c2928041128d030e02880651bc60e3403382451101019e03380c31381019e02880650a8a0d2c16782cb058a0af417585290a4a266c4eb859507cd019602886610cbe019413f8521108a03241b6806705a20a4c4e082a513ae165c4e682a707961c84298870506020bd2153c29304fe0a944eb8597139a148402888451382198432d85791096) (q (ReplayFast.packedGroup 6 0xd1456c491f923e36fa5f5cddb01c11dfe3bf8ce119ca0f8c5f5477f9d6e1dfc5f84eb787ca0f846804eb583f20292759c59307b107be14d81ef00cd3aae2c983f707ad36fe230834a985712cc23084dd01852c5636f8cc6922f17e42f648ff8cfe02ec0ff811d04b604623b9ce17198119be1ef88708b5323fc2d4460b862a1dcc29844178086330a205c3df1b7d0e1612f8dd681af14a42a1840b044a105c1c2860b0a4e035c1ef804111ea0e340078b368c17105c02083850816149c755838d0d1e003c61582ab1851105e20582250a4e0e1420b80d7001e2ffa28cc38d11e9102e2948543081614641c2860a8a33102c1c28c888817245c2a180410816149c1c28eab071a0cec23b8337067a1464112866f007a2c5248bc5430816149c1c284168cdf08141f0866f03f923c618b88f086bf15141af48e3873e238a41cc543122d182e753822510720e3419e833b13c211dc658825f0a4e080465786db0cc22864656860b05bd1de63bc8c88962b3acc1558c2b00122c52759c99f1d6300245894417882e34d2757c527195d3ab609381129d572eb41558bae9d53149c58a4ea796ba3a960208c889d4700f474ac03b16f538be1ef82071d2a39fc0d38e2e9d430e344f0439186020e4274fc525196929be2928a6e9c2f14946654c818a4a32025f1c3bd08c60c8a224c465089125e62a28e1288170f7c337840a91e31d3c5f1477992f223c2305c3dd0b1e385c73b82030c4207fc3bc860a859b163c1664e9d883221c274dc5251a7d3a662928c929d2f14a463c4935926a227a749c6211d253a563378dc48afb1ca438083df0af93a4e0d585609d230cf457bc54515ed27862a289e09937149464d4e8f8a4e365a371c6e304c13a360228d98816f052c0a680b6989b149462641cf846a073c0bd4e8b9a5a3a2601f8ae89d0f05240a680da8a2b11ec28a4e858a4a346a445c52519b11b9e3068bae8c57149c69a4417855634ca06bc3e104121ae406b86e7082e1b6c3698671143218ac05d80b905ba16ac25783a3111519be33786da8a2b14543ad4e83871a2ec2740c5251aa124de1ef89371cff1c04394857c9cfb0f7c3374e7b8a5232f273cc543055518361c6868e8ba3175c2e8860d040139de2c785f90b7139d62938d629c97149c2948c2a9367344c4d988f0917b22f41c98e4a9ce7162c29a460d8ef21832738c2050dba199c33f88439086277a737c2050dba28063338a009cdb010c6454e6b808a30f24c9c3df126e264a347c3e1066e0cec19e84770d1d39a601d8aba8d1f1a3c44f40df81ea037a733c0451ccb00fc5684e63808a332a730c5271985397e10289289c93163c72446958d2a07f272ec2251cb708140fe867f0db915de29d85769cb301146474e57807a2a7228ec51d078d39564fa81fc8aef0e4c223858b0bc615da729c043166139461f28db082d705ac36e4c5d808a3172727c17d13bd39362938d1a9c97010c5bb4e498bf2385c2dd84bd0809221e44389de9c8b0e1c17f4e419a82164469e4e3f840e23f22bdc3930d9615ec29682fa9c7b011471dc04316cd035e1f080d69c73010c01f8a929c6f01046614e358a8233f2719c04517b138ae2c78e16917b0f8445e4e27969a386e0208c549c2f17e42de4e1587262ee2707c041167138360208b8c9c13149c6b64e078b1e17e42f440d78412035a5afcb5f008a010c5ab4b5f956a2d7a702c56f0a69380e2a183849beb359c0228d149be732cc6f8c0451919378e2938c349bbb0e4c0e1465d841219726ecc04500862dfa2bdc39303a615ec30144898a8a1222478c54311e1374e1048cac9ba3110c2234dcb8cce1b761f0899283f71b740fd4dc38872111a49bc6670cfe24da6dfc3e5180536f61f28ca381ea02e21c8c33d05b50e16478838502ae0cea1bfc39106fe030a623c39105fd303e18086c893b323bc4ec4be3818610fc5edc38f05fd2bde24d8338956b01046454987807a2bea4c0c3e1142d12460218d12891326042488489130d285e1c988bc942b103c22349b5808a2ffa06bc6b705be1c0433b867f01ad260619d89810671224614d81d6843b224410e49938e521c044c948ef87c22652337ca191baa15f616f88ef079110be4da809086e719bc1b94317862e10bc17e421d8afa0e1c10e4a1387c60f22507c0451a1d28360228c86941314a46224a059baa2762501c14b029a02d2500c67f02c6069c0ff49ff8e86237249acdd5126927f60cd86ca8c330d4c30c49fb807a2bda4fcc777024527d634486d293d30f844f449f19b9207fa4f7c20515691ce61f187388eb303043ac49eb840e081460349e987be301a4f2c3e1124d278e0208c8c93c3126c19d49df840a05824eec20511f9276e2948c4693b3081449a46f5840a1bd24ebc27102451e06311878093a7066c4e649cf846205ea385c70b05e9153e1ef854e939b08dc0bc49c987be05923ecc19b0fb127161f0820511691c8e10583e30e45270610480b8937f14945d147798cfe1de24ddc6d1105d1c8e05c8723105d26be181854a935b269464f49ab8606269e1ef8726934b0c0c1f087278e4e0b724d1c1ed00cd26860be86ca933f0f7c1f08c28933b0e34418499b808a2d7a4caca191baa264e3b582dc929303d44a4498b88760bf24c3c35101860ddc19b4985881e24124c0c38306a125ee0e2888e92eb) (ReplayFast.packedGroup 6 0x544061406782a2019a140cc7904a314a4644405f80be0ffa0a1c143103108e609f8305045b03b40abc2510219054e189898a82a305440a9815702290856207871483f310e43c241f386aa14fc2ad41ef8b1615720f4c30111a5079629f85608393007c16e41a7840a221a0d2c31111b5068e2ca8dea832716646f5418d879e148a0c5c22d0be906263448ca2828f051c084417388de1d420adc51b0d9a0fcc2c1414788ce11b41eb413583ea02a2087c461097a030a073c4d70ca6079c6fd40c18bda161a04ec5f30c9e1202030c09d04a2039c14e80e30472027407380e304a2053c0a582ad055e1414030816f053a08f42e18017000600bc01482cb0f561eb406085f481cf018475d40bf85da0dd204ec061013a052c0a6814f0f220004015802d12d214d204ec14b029a01840a487e5027e052c0a68061013a1f9c0a7879102921f9403b87e9034a3af204ec14b029a053c0308791013a02fc15f80e6817f052c0a6806102921f9414e814f0f2201dc01589e680c30184140824d000a000c10a4061817e00040c68ebd09fe0abc15682a9029a053c00b8061034605bc002810f04f60a2409a81470f361e5c3ce87950f4a24740ad811103121e8c36386071181051e09a8147021e0afc0c6829d00ee04fc4f34135821e09ec0d18061017e3af40a6814f02e604d20a3c10f051209ec1608061034600140b780bf1d7a05340a7814711c204d60158134828f06342a680bf00023af427f82af055a0aa40a6814f002e04440f2879b0f2e1e743d187950f4a24740ad86070f79043e03081a3000a02fc000818d053a3af40a38111021e07242a6818b00ce064c0038003058a12fc26283d5034e07e4016853483170a74117818a839306340d1829d028e04fc0e4824f0d95072603381930396279a0d1c1c90346063414e813f0471072603080bf0002063475e814d029e15340e482c104f60a244488135022200140f2c969014a055447683bb066a0be42b1879303dd07260c6854d0346018405f8001053a3af40a681470222043c0338007000a000c162865b097e13141ea81a70b4a07e42b187931006202440b81c91025069e0a6814f0f461e5c3ce87a10f3e1e943c983c512be181c3168a108347018405f8001031a3af40a6814f058e0afc1298111034615340038003058a144c25f84c5014a27b20d1c10f0222069c03b8079029a001c0028003058a00b432d84bf098a0cd42e081e51256068c413882905ae20aa0f2c811100a202c40a88071012203419385a305ae36220d1c14d1256068c40e881b05ae207a0d3c14d029e1e5c0d3879c8317051428482c4826b1e643cb81a30f3901860a3818d053a000405f828501ce04d4088814d029e019c0f987a309fe0aa40028061058a06fc3cf84c50a8e043c3d282390f3a181c31480e90ef61e8432084f8826b0a1403381e90d59039e1638005037502fe0c6829d028e09440718239017e0a14033819303d2279a05fc18d053a09440718001017e08e40b781470eb2141415782ad029e005c07387cd000600bc16c82cb0f9211b43e887cf0b4617dc060c18b01821dc2073c18d053a09440718239028e039c1448067032607344f340e78002063405f80050222051c3ac80e6817f02fc09a82d881cf0a7412880e3029e001c001802f0062039c16c82cb13ce0bf4285846d0b8205141ea895f00fa1f7c3ed87cb0fae07943ee4793923a26340d689328eb300cc0718251053a1d642d289e68eb3038c128829d058204a44f382d900ee145c0524549864e12020f7c14d1022202c4078809100e0c9c17689f283cb056c3d8418d800200140a4814d03ca3af43ac81ef031a1fba0f7c285037506360a4814d029e1e4c01587ed005a1fdc0018007028e005c48e892b03de04c413d82810fea046c3f981a302b61fc44ab818d0cca20043fd83c10a921ff461587ff05f21ec617689828a93053c0a4814d0f260b5c1f087f91312125c2a441ef829a05240a78793005a1fdc00182c50cb607ba3acc14f029205340f287931d7a0b040f987ef000e000c01682c51256196c3fb81ef897e1fe416b87fc83cb000c0f7418d855e0ab40f287590319169614d89a28a930eec1b141ef805207ba0e4c549039107be00080e704a23af40a781490f761ed40f78131050a09ec14482810f661ee43db85a508da001c002802f080a1ec43c2815b132e097c4be47bd8312212c31445a58292053c3db87c70f7e16940038005005e24ac3d8815b12ae26441f089890b2616fa27cc4ff09f2181c1e2847e83df0a6c0a4814f0f82051c09e865b10f207bc03384bf098a1ef43e187c503d21efc1ea87c70a9225323ddc00101ce3af40a7814912fe258c01887ba92c7001c4b1497f850a09ec3d981a30f71258e0a4814f0f8204f443c84bf0f7e0f544b1492b925606b44bf491d835e06c448e494d8ac60f1450341c9935207244a649ed8b820f544af879e93cf05dc11c496987823ad24b1c14f0292130c25c87bd0f860b5c1e289e692bf257c4f3896307ca282a4afc96912be0f8c4f6496987be0f844b44ec185fa26f275ecebd1362000c4ac8205000a25da75ec2211d7a26c275fc00312b13af600189591caa280a1f9c3f31d653aee0a6814b029e05243f280290f511d7e0e8875e9d7306444e64eb78a4e36e26edc4b309c2030a6dfccf719be))) (q (q (ReplayFast.packedGroup 6 0x2194357839e87370a1c14182c1005a02a401b884d02aa047c01a8805084e0e6c003840c87370a0c123811f0186131c1448287106e052c2ce86350b6a0fdc435836b0cae117c42f85f70ede12b41cd839510c1109e08f8007080900b6016811f05060a1c144827d057e09a416080a7001201ac0618837001a016c191842710be10cc1cf84050d621ddc0574427988e0c8a1cfc4c710b613a44238367851e04ea01ac2bf058211c401a411f851209f425b8118806b00d40548009021902be09181e100a602ac05687cd006a0432014c0fd050e0a0c04580af10c209f442d828f051220dc0a582690d621a0c3bb878d024607842ba811f10ba0b2c06184c1097a217c431805300521f32165c46908e202b208fc26901fa0a1c1418289106e1ac43bb8123008e06d404580af10c2195c0a582c108b6141c1d583a307521f3442f8869014a13042ac838d06cd03f61438283011602bc430827d10b60a3c14488370582127c27d84ab095e1294431885f10ce137c1ba80c310ca11b4234880510ba035412581390d661a7407e801700361f3402d80a881170a1c13e828310b60a3c1448837011612bc42f83bb07720ebc3e6886910c201c409d88bf0d69022e1cc828704fa0a0c14488370cae052c15f8269019e047c35886af0eee0e9c0f0845b08a2117c055885d10ca20141db80550116217a08fc3990a26216c1478657029604ec08f87770be6116c228885d10ca04841df886100e21f3208fc85b051e04ec134803b0245033e32b814b04d2218c22b85f30a0e1ddc0da81e1015601bc05640af850e09f4141885b051e0a2441b8657029609a4160811f10ca033c05786a30eee37e4357813b00d601c43e680a7002e0b2c431845704de17cc402839d006a2172165c28704fa0a0c42d828f06ea043c43384e710de03663048648819f0a0c143811f10ca0a2441b84ab01b2118443140af85060a1c08f886504fa216c1478289106e195c0a582bf04d2078405580af10c602b422b805500de034c01480cf0f9902be1418287023e219413e885b051e0a2441b8657057e09a425e837508c2043c43384e710de02bc22f880500aa034c21b84d4815f0a1c13e828310b618241478289106e09a416080af0c91047e143827d0506216c1478289106e195c0a582bf04d20b04228811f0d621abc3bb842702460e9c02383a1073e0e6c3e6886910be0b2c0544427858209a415f8283050e0a2441b827d10b60a3c08f86b30cd2114415a84ab094a218c43380d90a1611b4234880510ba035417684270b86171c43786130b0d03661438283051220dc2528867093e0364061411f88a2195c0a5813b027201ac03880d301aa1f3440280a5014e011c00b803510ba0e7417683090e1212a43bb8627023e12ac055877d10c502be0a587870f1a1ddc34184ad024604ec1d0804700d602ba06cc28704fa0a0c42d828f051220dc13482c109ba1384432886f0b8e192c3c3878d0eee1a0c09d813900d601c406980d901aa1f3442c8805014a254c02380ab023d15d626384eb09be1394437886710ca18242e3864689ab04e435887770d5e195c0a58885024602ac20284d5074e116c22f885d100a0b84086885f006a014c3e644d5873a0e6c42e82e110bd02ce2da85888117034c143827d0506216c14781390d621ddc0da86af0a2e0e642898289106e052c13484af110a048c05580530f9a0f041df83b510d22174430865911660e9c432845b08ba21ac40285b504b210f4203402984d21ac43bb8123008e06d43578287050602cc1ee80ad01560afc160808b00520432239c28705060e641d183a910be21a4165c4c10ab2001c1b5408b8a2e11cc2388467015221ac42e88650066195c42688b304922184258866503b2215a037c85b051e052415f8269058204e409d80d300d6042408382cb00aa145c226847110d6219442e865701b2216403787cd0066029442680470492048c35382e30d0a1d0c15988b30bea076443085c710ae15d4437406f8cae01ac42d828f029209a403783ab10ae17cc3bb81230116135412488e1109902be05287cc815b02b440280af10c502b605980ad1019033e0a483a100e21364067429985320512018c0311bd1017e1dd805e84f309ec13c425988e609642c445d58baa191a05fc4d1017d1d660a6845f0959177e1ba84b3079a0ee419b849c875b177c23284e7116d055e1d681568ea31d643a88d3103662ba23acccab159606c46444751835e06b4588432d875e0cb207ec0d501f910d62cb843507b51b1e2c5898e8d5b1d3c4a780c308662f6a09ac3b5026918b66388c41040e317a075c13f01d516fe1e685be86fb0df406146299c86058a2f7c03f1915170645d8ca119720f945f045a584162aba2d1c0451acd102e2058d2307c62ff22c1c9e91a4d158e61982051ad514be60c82071875141618c88da89ff011466942738cd609ca27cc529159513160ee887e82af079c04c40ed81da03c42368156891304fc0764481822a09ec13343ff808a0ff601e8ad8879f0bfc17e817b02f214bc2ba85ee82a316542a088d0821f054408743c582a2247a1a5c15106950dfe0a88dda86eb0544615435f82a223c21a8c15106fd0c4e0a88488858b05441af42af82a20d42156c15107f90aa60a88872847f054411f412182a20482142c1511c3903260a880c88187) (ReplayFast.packedGroup 6 0x12dc061844d10ba21a41d48289106e052c13e885b056a00cc43782910a6217f4232850110ca180426986f280e70a4426985c71c3100d6144827d023100ce25b86130b0e23242804029805a00dc1438283003221741448837029609f442d82bf056a00d4435845b005221bc2b2856d0ad6215c430839d006601dc039886500f2219c26580cf0a0e211c34280c7015602b402ac0e500a901e625b86130b0e0aac2804073873a0bb426885ff074e194438d8309017e005c0358073012d01de143828310c6218442e827d10b60ad431885590b0e217c174852305ae178c43282f905da354c038cd8504be347a019c287050600a443784bd0aca15b42b5827f04ea1404307852280530a1c141803510d600b413e885b052201dc0618029021e11b4432880509a6171c6f0871d11b900a6143828300f2217c0168077018601c413e885b0522006442e803510d6116c01b8289106e052c014886508ea134c2e38e191bc20e741d5878910c21f343a185f504922134019805b026900a6143828310c6156413e885b05220a2441b82bf04d20ad42338805015a024c2e48859012a211c26d802904de04ec00b801b00d6025e13687cc812b03a411e4093852223743b287671bf21ddc32580c7024a21844338047065901e60168077018601c41438283006a21ac00c885d051220dc134833d0126136c26b84d3108e2184432810f08ce218c40280ad01a20b5c03c88590b920ba460f40798a9a01e43e6801b04dd024e1438283003221741d1802d00ee030c13e885b052200d4435845b006e0a2441b814b04d2141c1d386851bf237842e38865021e119c05681e080ef0a1c13e828310b60a4400c885d006a21ac22d802d006e0a2441b814b098212dc42f88670746182426686f280e30a1c141801910ba00d4435845b005a0a2441b814b04fa216c2e180710186130425e84b700ed01c63218035005a006414180711c56163c08785e880e314442e1828704fa0a0c42d82910c8621ac46985010c02380432284670f1227fc4024035805a00dc143828300322174295884d006a21bc04985230aaa159c2a08861012a01c431b85fd0185025626b828704fa0a0c42d8291005a170c2fd85f90c96030c4a087870982219c327885f0c121522049c287050600b401a886f0a56213401b801910ba0a2441b814b04fa216c2d780710b8617ec2ed80c310ca130425e84b7089e01de42f886310ce0e8c22c4071850e09f4141885b05220a2441b814b057e09a4389858904b22194226846b100a02b42698863003e091c44180cd01fe1f34023869d059e11cc2ff4035856a00d201bc283050e0ad432c86530cae21a4437886b006b00d42fd85870c1e18442914035856a030c31985870aca1764291402d85060a1c13e885b051220dc28584c70a12006442e814b04d200b43e68035108e0a3c01b878f00e201dc283839d10c20a1426f886f01b2219a03bc283050e09f4144865310de138408b40718a16131c143827d0506216c15f845508b6113c431886b10ca02cc26e84e70b86219c43786090c8d00de13482c10d0a06d40918367008e01ac05240358296138c27784ed09d2219c437886110ca1824329829111661a1c3428261007a048a016c283050e09f442d8289106e131c00c885d02960afc13483ab005a00d4402845d006e211c27784ed09d221bc43088650ca60bb437440378a16131c284828f006e01c4430828509ca21bc432865301aa067a01bc13b0d6a1abc33683a70562026201ac26905120a1c141883704fa216c00c885d006a078405582bf005a0eac263814b00ee211c03780370d6a00a4336886b02ae026443481e30a56213203bc50b098e138c27784e905b2219c437886510b218243298291089e1a642ea40378756142c2638509029601c403788610d5e0a14272886f10ca194c22783a6806b0eac42d88370a16131c284814b0d461a1401a8df9006e211c0388861050a139443788650ca6113c283402d90b620dc28584c7002e006c4028de7021a034c05581e10d4637e43578037108e0a3c09c401984d20a0c143827d051220dc08f802d0f9a006403b8049024501de42d80c3098e1a8c6fc86af0c8200d401b8847051e01c409c886102420a1426f886510de219c3048647083a11fa01bc4c709c613bc433886f0522036201ac6a30c821abc6fc868510b620dc263814b073e21941b3884709c613bc276886710de218432982910c12191c1d0847f0826141a00cc283050e00b43e6811f051220dc13482b50a161134237846308e20b2c4358865100a092c01a806b0032235c07f804700a61a7c42f866d02ae21a42ac831d06d500d60f086a70d3a03ec05880d3028a211a00cc283050e11c4402846f10d6092c32b846310ca0a2441b82cb089a052c13e885b04d201ac00c8093012a078435382e30eee1a7415985f301620a34268884710ae01f4430401988e2201400c884d05960494354866d012e14b4434402d85120a1c1418837029609f442d8269058200d4402802d089a11bc23182cb10d6219432b824b006e005c05480a7008e049435382e30d3a02c4423807710ae0a3426282b310d20764296884c806f092c080402d85060a1c01a8805023e0a2441b827d04d20b04061802d02aa02a40358017006e2134123840d01560e6c056440d906e04040f084530d46)) (q (ReplayFast.packedGroup 6 0x218c255851708aa21741db83bf077a217c3e68869015e22fc354401d8032145c1448287050620dc0a5827d10b60afc134802910d20ef41e083b910ba1f3442f801d0a06116c227845d10d6219440285b501660c7c29582bd10b22134055828b03c60904217401d85120a1c1418837003200a443483b910be12bc1d9886107821f341de885d0a1a0e640a58269005a02ac04886a90d0a19b400e85071166135c265886510de219c30985650bbd00761448287050620dc00c802910d20ee442f83c10f9a014c1de885d0732195c158886b013614ac00e884c805b0a241438283106e006401488690772217c25783c10f9a014c1d9886100d20ef442e85170732052c15f8269006600b438c80310e1e0b54183834706de141c00388fa806309a41418287051220dc00c8399005221a41e087cd0772217c02984af0a2e0ef442e802d07662184289814b12aa10142da886b0cae141c45984cb10ca0f34433402d8d0a048a014c0190a2e0e641448287050620dc0a5827d10b60afc32c802910ce129401683bb076e0ebc3e6885d10c2132c01888651166113c17686850bfe031c32880ab061200ce00b801b021a2012018c287050600a44338019005a0ebc43084cb076e21741dd87cd051220dc25286590732052c018886b08b612b43ab887680630a1c13e828310b60a2441b802910ce00c406380ab003200b41d7886109960eec3e684a50cb2145c1cc851302960afc13482b50b6a02cc1d684070b86176c437843d0522051c0738e1901f22012018c287050600a44338019005a0ebc43084cb076e21741448837094a196428b8399029609f442d82bf056a1a8c3bb8df90be6116c43580b3075a170c46a886e805b0a1c1418289106e00a443384a500320e6413482b510be00b426484cb099e21944308847076a0ec43e6885d00a6079c091808d0d5201ac336821f0136006c402402d850e0a0c42f827d10b60a2441b802910ce129432c80190732052c134803110d6022c4238033005a1f340298037024637f4432402d85060a1c13e885b051220dc00c83990a2e19640148867006600b443784a50a26052c1df83b510ba218422d8327095a0e9c3ab864111c611f442b83c30ae609d420340378cb2052c0298123011a1ddc03585f3114a117c4024033894a052c05580c70eee17cc22f80c5100900c6143828310be00b4437827d10b60a2441b802910ce129432c80190a2e0e64289814b057e0ad42da80b3075a176443280310156031c3bb85f3089e217418d83db080500c628b851307b6101a016c28704fa0a0c42d8289106e00a443384a50032145c28982bf05221824266802d10d616d405985c30c8e1e1c3bb864f018e11fc05583c3080d00b6266828704fa0a0c42d860905220a2441b84a50cb200641cc814b057e09a415a808b108e00b405586490f1a12b43ac8451100a0154432402d899a182414884a50732052c06380330eee191c2f985c30b92117c42c880501c608f2014c0190a2e144c1448287050620dc13e885b005a21ac01486010c5e184c43782910062217c257807310ca0f342018011080d00ce257839902961e1c3c68777095a024422d87cd077e2172018c39907760ebc3e6886103ce135c3754029850e0a0c016886b003214341cc8513056a00c41dd83b7075e1f3442e886103ce116c01485010a8e0d3c2c2849d0e9a0f0c1e6873110ca0bb426884230b86171c2c3886e80530a1c141801900620ebc43083b710ba00b443585170a1a144c13e82bf0c6a16c401b849d07f60fdc1e6836510ca01dc00084d1021a2014014803310dd00de018833104e900c61438283005a21ac00c850d0a260a2441b82bf056a217c25780370b6201dc1e6849d00f221bc04984f308b6117c045885d100a211c072803081270c941e68289050e0a0c41b885f095e196400c85170a1a0e640a58093088a0bac1bb886109ae0dca049c28704fa0a0c42d8291051220dc42f84af0cb200641cc814b0b8609d4199886109ae386203cce790b0d01de143828310d6196400c85170a1a0e641448837029609f442d8269056a2194228807310de03042c382ab0ae215cc430885709a20a340ee808b0a0e1ccc4238685100a230c16c407388a2196400c839905120a1c1418837029609f4039885a806f0a1c2bf80190a2601dc280402d8afe006428982870b6a00b4280803700ef14ec2af40378a1a144c1a78557031a1272016c2bf0032145c04980b280330a0c1438289106e09f442d82bf003213c427e84ab095e1294431885f10ce00b44378291006e21ac23585b50166170c03c88691bc21e2c38685810a8e01da049c6151bdd01e62ac80779c16250201bc28704fa0a0c016886f051220dc00c84a510ce12ac431837509e2127c07e884709c6030c234846d100a00ce125885d10ca171c42d829111ca1e0c3b2402d850e0a0c14488370032129443384af10be12ac43182b509c20dfc234846b08da21744358805005221a42ac856500f100a612582b5050e0a0c1448837094a219c27086130b0e170c255886309fa23940b4876d03ba1c3442b85810ae6151c13a894080330a1c1418019005221a40168037006a12dc0618033089a0a1c141885d07520a2441b814b056a151c31888d30b0217ec23287570b0e219425684d310dd00ce1418287003200b401b8029006a) (ReplayFast.packedGroup 6 0xfc406140d987c6082c6ef406f87620efc040406180ea272c06c80751396018448380dd029a053c07189b70606008c31c86f900dd018603080e881f310b408280ee81bb103c07189b700ea272c0a6814f02920c0c292802313aa19e421e869701ba25b2074c95b01f103662cb80d881cf3894210827b0279038e03a89cb001a249401d803f127e270c06dc497106501f6247843480eb01f44de807501f1036629289d480eb01d44db80d90022256206cc075136e0364009897681b303640bc814d029608844d882051caa02d206cc17d029a01d44db814f000e241c01086790c7a280c10289b0817b0e3c1be407d80ea01f44db40b78976030a03ec00d124a00fc70189c280eb05340a780e7120e01d44ac83e1016e1a2c34486390e3e01f406c89bc80fb241c0a6814f0ed6008a03ac0e701b625b40a5814f029203f4071899901d226f417e82ff060201d403e893f027e122400480bd0f5204d441a407d80760024492407586da241c0a6814f029205f40bc8177045e08cc0e3807b124201f449f80230bce01d203ec14b029e052403e81cb06a21ea4099806681d3036c4b680e3133203f40738907029a053c18180e90832008c4ea8639046e1be407f888913a103fe2c7891681c7039c48380e313a2003c4bb814d029e060c01086390d7a058410180fd01fe0f742938e2b13a9038e073890701fa0f7c07180ff829a053c0c180210c721be416e830106063b0207ec0db12da103c07489bd0886275429380db12da039c20780e9137a03f44cc407b876a01ea07ec44108621d043a7873d0ebe030c03381330af605340a5814f0292029c3c8821f0f5103a6073890701b625b40a6814f0606008c33c86390cea1c9437c8703078e149429482f507be27544cc89d10bf20b6c1e582370b1e239c2f5833d064e11dc2b980e881cf000c07340f98a522662073c95901ce26f405b867713c903a619c89c281cf018406d896d01ce10044ac83e1016e18f437e87e081cf103c001895907c2147405b40db81b625dc00280e912b202dc3458df70c7205340a78149120e039c01180dd0ed226f2074c0db01c7003c4bb40db829a052406d890701c626f420d80e901b9038e06d890701c603a63498689016e3afa071c14d0292037406d8985120d02de1f080b681b705340a7814901ce26f407189990306008433c869701b608944d840e7829a053c0a4841b0606037401180e58cea1a4a071c0d3078605340a7814901c6037434986750042008c0be830102f20bec17e84e50a6e178422440e3829a053c207841d05fa275418083cf0046088433c86971d0d0366181802281ab11ec1c240cf86ba0792066c0451735031e2928d46818310e41ed80bf87ae0bfc45584df096621d406140b389be0ebc06140b188de1622057c5f90b1e38ac25e85ba815b14a469840a586ae20f204dc1fd13ea328a04cc3450362154a04bc59707b20f5c242842b0185025624b8357069a0d4c1fc83eb0186024c27484ed1141024e08d811504f6196a048c3450b9d01ee03d8950811b07ac0d082b703ad022e1aa883c80f31b0c0b04077868a06cc4b84073822a0a6408c406f8f4e0b72035c2c1058e085a02ac49b15ee193430c405380a631cc21d8d9680a710e421e8c66806f0fec416403380120b42018c2a30b0d00a61f882e907aa144c288850905ee00341ec80070a4216642cb833908960e5c01481d51c4a10840988266805b156c454855e8053144c17b85090a22112c1cb86f1059e02a42bc82b90b0d007623180c28037164c1fd83d680330a1c1418289057e09a441b814b00320e6428b801d10c612ac014801b0f9a0f041df83b5077621a442e886110be196416b802d015602b4084810d0062005c31384a9061500b614382830032006c3e6801d10c60f04434865904d20afc1448837005212ac1cc814b006e0a1c141801900361f341da8861077e21741448837003a218c255850d057e09a415a84d709a2132c437886510ce184c1d682d30b0e21ac42c85c3048623943b3877703c1006e00e801905060a1c144883704fa216c15f8269056a00b400d84f7006621741db83b1077a217c430886900a6135c26884cb03ce21bc43288670c260eb4169886b10b2090c14584a0806709a41448283050e09f400c801d005a20dc43184ab07320784354870d006621a40f3822a806709a41448287050620dc00e8863095609f400c802d03c21aa433586a70cc60afc00d802907660ee4430885f09ae132c02982d710de219c08583e90c26151c2ce8940803720dc014886309560e640a5801b00aa021c41b886309560e641de83b910ba217c03482d700a6129c008892c803720dc01488630956145c019810d100a01ac32c890110d2006c1de885c80d70e640a58036806720dc43184ab0732052c019805590d2196401bc5070d0a0782019c08710c620dc1de83b910ba001c42f806905ae014c558402d810e09a415f88370052218c25585170732052c05580ad021204340168869077a0ecc1dc885d000e218442f806905ae00c4029892d0e2d00b605682bf0a2e02ac08680170212034c134802910c612ac1cc814b0cb200b4029885f076e0ebc42e886100620e9c31386af0e6212a4037884701ca2194176830707c21092018c4d109b221940728846805b079c43184ab0732026c4fc86808053))))) (q (q (q (ReplayFast.packedGroup 6 0x24bc0218424885f0114688442791c205ca212c26d171a09b40de4423808234b220ec40f0f4e248a209c2050715103607683d68807149c53f4401960a000453a43f98a4a35b21fac52717710f4e1f083df186509b675082c504da0f4c701896687a709b402083bd9c0614a4697438380762bb2189ce031a5d09b6294838307ea2bdc1ab849b13c209b41c38063193a325c06b8c3e84db0e0c1fa8af706ae09b41c18313077a0f4c06b804116850f4e1c18313077a01045ac43bd990a035c61e431387060f4c1fa8383062632221c1c5291d420e0a031c0631c490e0e1fa8af706ae0ef41c184031c060ee406b836487070fd457b835707f20ef457b849b13c20fd4206838300c601ca1dec3f500022bdc1ab833d0626104c20083130a8a384c20e818307720ef41ef8848883b010451944138002347c5338d11030627140048bfe8627248418943d380820f4a1facea107e9103662980d71a210fd6294840d1c060fd4574440d9c063a8a205ce03080f00f457c440580762dda201ce03080301045cc43f99c06347a1fac04115350fc64c286b687d300ec57443d39c062d721e7ca63030604ca1e6c5251ab10f162938b848783149c69443bf800629f21decd3300822eb21dccd11076b01045c543158cce39fa0f0c26b03c1072e0e5873a8387066c2d983191c0a070a17ec0c3062a0bf20e2c75b038a16b2053c0070622029a1d9c20707be375a153c58f0a460a9c22185711c0d0ebe1f08514875b08140fe42ed887a0bb21d5cdef07f6017430a8e76875309fc32f88cc872305f40d583519ce60e4412240bf887602fa17ec35105f90d6e18085f111a50a7e466829f04fd0b26077817d12290ab60c883a88313062438f41958bf2163c38a82c90c16066421f819506b60ab412442c98e5e05dc2b782c886b7052c033835b02f50ea60bb858f118e15a429143a7840638aa1d0c58b118d0e7e0d5824480f30f7c103899500f105ce739817311d50e76103838a814f163c2fc82ab014e14dc127887a873708141f08894862f0c5c724436389820d8a17bc30305ed0e660c8853317c6147a106c2210fa902fe2c980bf04190d461a882fa872f15bc299438b830608944a1438587da025a05bc3af016d0dfe600837d807e2ab200ec4dd00390dee0208d3e86eb011467d43738902046a1b8c2b90582099a1a8c42906a10dbe01e8ad686cf11bc061436580822d2a1accb4518a60dc462a434f8a52354a1a6c59707b20f140a2429f89d60a7a19dc43b01e10c3e19d887c812f165c04b848d07b10a1e3a3887c83e714fc0f988b1050e157a16bc37b05ad0b862af855b050f0a1c29c422d841209820a7c48500520cd2078c22d01e102a602d83b705c20c3c0a783d480b712d425d83d4805707d41dd805b005602a21a3cc27185a188c614409b844a026a19dc52107b1099613480c304ca0cd219cc4c300e5039606f80e50b89006600c859e8667037c1028694833f14fc1ac834f033e0d2a198c59310a507b6173808103da2102197c3e30412377a196c48b06750c9e1e5895d01bd0a7e2f2829e864306cc0d78aec863f35243118d4484d3123413441f7830605820a4c149152a07dc5ab431d86221b22185c47b04be174412f847b1c8e174c1974309867e1c4448d430787c218a217fc2ff0a523aa217fcae10a4a2b5a17cc73d00cd0bde1ef8e9c85db165c1eb83db0556381c2fc83ed0aca0dfc190853085c7106c07042438b56062e145824303150b661f08e7e84af095c30242458a76091216bc38b01850b4e1f6842b07a50b3e187842905f9041e14c81068597006428d42bd8d7a0ace31c85c48563011470642a3905e1b4439b429984ae1c82113c227034d0a4612d8156851f0d5c57b428d829605e2142c20513e2277a141c9bb142509d623b883284df380c690426d9c063272134c4850185063619f875b05b60f74180818c84c3097c311816884b317e4463824b8a6e0ef419140558b2a01520a3c59d028d00961818024828714340a1413d87c604f2080c27d020103062cb80c0816712d4059407580ea272a030c061137909262fc858f0b720a0c71542478a4616bc2ad4231951a00f4598422f808a32fa115c52519cd087e2948d1e842f14a43154149829206b40d78aa083ef06b40d98b8083d7195c46241e7994e07760228c8882bb081c2d4815c836302041ca81b0828f04341f183e51aad023e0ee8d61011e325a090c62f0241042e0a3810b0b4a2b1a07dc24b01f507962948b1083c701145d341e18dc612c20eec1dd040a081c61441dd9ba62f720ecc0451ab506f60208d12836b01146b641b18702030a0cfc4b509ba030a07dc8dd08be373407d418d9cee154446441698dc207fa0abc207036605563528dc4829f123c061414d890e0fd41ea414b846a08c40334149952206c45b14147821608241038aa8828b165c1ed40d981b23a4c09ec1bd1c4104ee6258139808a3112012c0250b9d04ce4d78ded105d049623783228247165c429412184c6186a08fcb5b030628c208bcc8d19220f7c643410f8816160c6a2410d982630541ef8c0c82172b3c4f78afe82132bac58d81af1599040630b86cc81ff118c23288d281fb19dc3b040c5846e17b407780c505a1029e2fc88c90a6e07dc0d0407b814e01ec0fa817681d30fdc75940e3868a06cc35040dd8866) (q (ReplayFast.packedGroup 6 0x1b546fb80df07fe00245f7413180520c740648cc302620a1e0058e6484cb0a1c102829a81971e1424c882d0232032c25f8974843b15ec01440c9929e00a41c3821d1c8a0324290843304c9050611e81410235034e02289868183011405fc03d163d02a614c8de680b700ec0208ad08053380c01480c101a60304014805b017e02a206ecc01041234f2060c0dd005203041a8436386c615721a8c52706f50376014805b017e38da02dce0300b502a62938b6e80b7016c054894f01b903261bb874a80b7016c0648e0300522dbc29380d381822ee202dc0c10052380c1bd802900b6380c0208e6080b700a4069805b1c06386a069c0410052034c701803b08de2baa19dc03b15d501de103862300ed0ce6568800917cd0c362cb852285fb02c429942d3840a2fba167c03d16410a6e1048c7e850f2f5c1038bf48153388c054898a805303040148043123100a6293802884f300fc02180451529094e021804516f109360938974805300a413c80bf832203041268177129e1d0471180bf0b120e5a126c00b0faa06440bb829b047a0afc126825302da23ac7084279805200fc021800b152507ce0028398821b0b54086419586aa07ca053c195014d071624b8286829f0d4c0a741538b2e0b4a03ac15900e903661f180d8826304c4014414d88520bf2098c0c1088e1b24214830105fa01ec6228ccb197e332463c82290e6a081c4a186ab0db605f40d58a1906a22c5205ec623038900a60228e3b129e032438a872f017a0e3c21d8028821700ec08540c980b6070c3568509090e115409840a98876054c16780a900220cec27680c880b710ec02d4029890e0ce401441318dee01ca03dc48707e5016e482843b1156388c03d805a81930324243802880b71d0421d8715129e1cf405e875f090e053402d80670262005413c811881bb0c3418887150e5e10cc06e80bd05d2121c19c446f8d5a1156284812f090e01ca010c0f500410f0624c882d02ff11440bf41ed80de07b20a3c04507810436086814707c235c2228c0cb1c490bf621982fc887f00340bf439d8a52060601e8b0c809f089410286bb03fa013c3aa417f9c4a12fc07340758b4201d40bf8529030209b40228527063a0e720bfc52900ea060418e817e87eb00fc55d417f8a4e0fd203ac18104da05fc03a843f08aa1144237804508e70024238c03d160911be690800908d700fc573445184da11442358045001211b601f8aec88d70114236852908d511b60c1800900f200fc34d8af088d700fc233c00915d111462288d390012118e01e8b1888a31144294803d0306118c22fc03d08bd118e00480790d362c7222fc0091619114611181830c0201e4228445588aa29d4004803f1441115622a8045001200fc50f4455950614a453c84470d921a6c20783010cde2a1221fc075087e0114004844d807e2b9221fc26d1a260c16004898683db04fc0f6418d8c9a233203ac17f04da01d421f818d1b0e0114691418d84da0c140c1844d08aa277c29386c30d7e011450c863b1a8e16546f58d430eb60634087445584da11340228c02889b149c7058db2887f01d41368df4860b29ac0228a8280eb05fc03a843f0a520c140c0845f089a011468f82050306089c0d3838b1a52088404e8c50889b149c7058c1e887f05fc03a8a0f060b06041368a75183a355421f82050306089c0d3838b1b160884631809d88860c1203ac52900ea011403a817f013a11341948a43030601e434d8c06889b0ca45ff409d80ea05fc5318bfb03060f8404e8d17067e22d4105869b1a31027629e8def1c9901d60bf826d0c0201d4226809d1cde382c6f1409d94f2308c4fb89f303060f8404e89de889b06041368d5b14e630440c183e1089a35a40d78c0f02c9113629e845480eb180403a417f800614a40bf8181089a119c01e8ddd1a5d11360bf803f0899115e5818abf0a0a2c22226c04508c21004194846288030004572417f830209b4294817f0802000458c4401802e100422b844d00022c3457d8e5d158511360008017161a0c6446d8527089905fe300803d00eb01d46908d131a72271c0bf8c0088d301145744467808a0004576446380022b9a230c0011559117e0228a6480a7111c0298c6f1ba236ca0aac20702a9117618e8d5a88b706bc61844579bba308a22acdef1c1110960218d38878b14a473a439d9c16365a0c0c529030211541e284250a4e115c022800704da05bc5dc8a35034a029c5a6839d176d115e7058bae88ab0f142938e0b1709113658f8001150d0f1602183c487eb382c69a43c5830200ec13685271c1607e60068b1e83030f141368425030201142268455176607e41fa4455807a2a740048b9b1cde2ce21e2c45503022de422b852916f62dfc0fc83c488af109422b832908b30024598432987c2081419486c30db6210a22bc03f152911560c0826d16f911362948ba6813b02743614181808209b40c081e1808634820c0c04304da109422686011386271c0bf8d390a52149c69681f91a7d05fe10283e1013a1b0c36d89df02c606040bf81e0889b09b422684538012300204eca191baa0b7c16e83c7013a0f22228ce411bc9088e2948d2c83c307f40ff822303c1113e1c58a68813b1324251844f07460272226c04104da112601d844180862baa21fc5291af510e62948b8a886314a46884425884a) (ReplayFast.packedGroup 6 0x329a095cc01034e344a070c9fd01c1046e2928c0881c3038418c802b03a6180c365822102fa039c456811b1806069c68a411b8256106c0a0814d17f6302c23d83351b9e04dc12d80850236044c1ca82e6829b106c0a6847b107e0c9c3948a630cfe0eb20a6c1a71a3905066008a690666344a095cc4f034e2f3a070c1d30b661b2c0be860304420c6401580e7115a03840228c2f034e359a08ac04508c50386365817d0c06074c3a28115001a01141cb81cb01c104563018221008a0e3c16740e783a61d14301802b01ce0502078c13f04721082073c13f005603c4095842101ce0454096814c81c308840708c5f182229cc6aa841b06060392070c2211bfe1b546fb839908360384714813708ee086a1cccc63070e2f421cbca8918ea36344d28c36871f261c6ff86d51bee00f45118ab3071e2b0a1a5c52518690c660158df300560c6464a8c8b08f62f64301822103a616cc5278327187a22b474c432788360c9a18cc02b063105061a5823d0ea60e5414e81408633074c2d98319115a01141148bdf1882294400689ac8633180c1108c9b0452003418c8dff0a4a19fc5f289e519490e3e20d80de85fb0bf429a4387840a24a44f2402b871a074c015883c86d7347c6c288fd1afd0cde6ae8da11a5e30944ee8d9a865b0cb41b58336870b0814651434b8dde021219ac41b17d500ae041802b02ed08e608a827b0299086e08d821b022904ae095849d0a1608e2078c5090a2211140784229808a08a20b5c3e3138105060b5814085cf12e424e422f845e0b9a16bc497119508de000843d05ca04fc00480ec838b125c1a6412b89ba1274288844480c7018c09581c4805f10f411b89cd005e0312157c593052f0fb448942678a4a2d92119c4211c4a09ec13382b7057208cc14b875c81df05fc1ec402f805e03ba0e2c497027e024c0bf830e80c7125c0318e24818b165c21e80c505c904ae24b817f1c4a22741ea83d9025614841a5412f886a0aba031c063025e071419a842d05ad0df6020803d15210b2611b82c913990dee1dd80b309050dde21e814485270d5414943758ade05da1b1c49701d10d461f1865c8633149465d42698a8620e41a6838504d1025e13483ef012d08be3f58482812b02540dac2d7066900ce11781b5006508be29381478066051c0dac00d0369051e019800d028e0c7471c4147813a00cc38a840f028e08bc41f8a05063108be0198043001a00fc18e8aa6829b229c1334147806608bc1a882050066027449487290ec2051c006869b008a05321a8c03306330044006803f06170114556422f86221b240068e38828f0f8c2e58736806700cc04e8527028e0ca402283410369051e0a3803280a32cd40048a98806708bc18c8033013a01446658d0d04be11ec01f8ae10012143c5fb405180a2002473340519c7a0144185898117cd01466668e6f17f100ce18c8e67063208bc1a88e63005200241928051013a1a6c204877f04ca01944ca86c30db605840fe85cd0bae22644388033003e208a1a8c32500a20114529422f845e0c6618c857b04f201142bd809d13b2010c22c43418012302218cc57b04a505062108140853700fc0228a1e844f162c1b1824482d7127425c8112813b00a46f88045005205ac662802908da00a4192805114d6060c6ec80091806081411381a70716351c110809d18ad05ae022816a83870024601416b82de00a466280430af62dfa027c04f00a6344c02780531bba3832029c045009e00fc200404f800a001c028804f05360144029804f06820c6400080410006149c1a8890508860dd412f81c3040a05aa1bac075186e397463a43519bba2ee21a0c0290002118a027c05119160144029804f0632000c293835106822414112844318a90d467388c348683396c600431980a2014c02783411b16000c60e89050632103c2218c63044a069c35c817d110236221a0c52700a5013e0148d87196600040018b19185e149c6d989050632110c6378225009e069c1f2817d110236c214dc001045300f456641c3807a2aca029c05300a2070c00083fc80a7014c0288d211986322c02889d900063002029c0510052070c67a4051800e0114002822900a60144000800306fa0ca414cc03f158908a6014800108d9014e002822900a20a6400180010536170c1758053007e2c2c5588457120a11ec1028225081e20ec1e5429b805200fc0008b06853301442938ddd00862e8a114c04500a2001403a8c8680a3011411481c3000201440018ad117ce0d041f84051805200040284229838608ba10ec9290ec1014601f8ada8053014421d8447005101460148dc300a106d6022803f15e5053601f8af08263399c56c80c9807a330a060c04508d5014e564803f193d0146064805100a606d468d40538a4e087402880c909fe32f2028c0c900520f0c175822900a2316c022805280a308a40988029088e0534219840f0d920c046ee831d0e9e0e4c064894f044a16840188051053236e45438dff0daa03046fb800901be378a14cc029129e03243a7831d0d920c04223840f086605341148131044a0e4c2d08031008a014669f8d291a961b7c37c803f1bee2bcc0708487026e0142114c5270263032410e813106ea332a098c0c9043a04c409d403184fe00c436341318052111c2078ddd0192087411481310b42011467e8a591bfe))) (q (ReplayFast.packedGroup 6 0x5600a805700b2165c0178025006a180c365802b189e08840be8d1300d22b940008009001a298c5fd8d0f060604cc07285c51a32103c31c88d907ae1be43d78d1680d300540158164806b00546424025808a015c02c8015005600946aa8305005e00ac62f86cb02fa180c1108597182200f457d800114e60c0c07285c5081e18e41eb86f90539009600a802b0319005602c8e0b03a616cc07886cb02fa180c11081d300ae016403f8101023604ac00a8009004a0cc44f58942804b015c00489cf034e250c5218bfd180a080c4f58303067e009441282cd1c56021c0d581db07da00d404180b300d1005630182210d9605f400a80571286081c01f812915e104ae02b805900fe03c408086cb02fa180c110802b128604ac1038d3d02530fec070411b80b201fc07881010d9605f4301822100560034008812b007e069c55641018d9605f430182210056015c01e8dff0da6371c02281010012048c0d3845b02bd04060b0815f040e04241988b1c81e3074c2d9805700b201fc017811b0d9605f401580f11a8229c40968d2b02520c0c0048101181504b60158d41001a04a2078c05700b201fc017811b0d9605f401580f1025a00240228a891b1a30dc1818100825b011416740f180560114078411b8056317408d4129807e2bd208dc0c518e9040615e89de81e30034167407f83a616cc02c807f0056015c2cb8101023603c409488531cb104a603f86cb02fa0cfc02280e7149e002418185cf1c660acc37c411b80b222b4735410180b201fc00680e7808a0a6203fc603044200ac65b8c8b04be080436a8639005622b46208c8b0d9605f403f8c9f01ce2944000822881cf0c0c2e2822900122f7a03fc02b0632322a02cc0570b4201fc02c8057005210bc30181d3075216cc07386cb02fa01fc02c81f5026a040400480451a32343c531813317f5039e64d805981ce015c014811b0d9605f4301822103a601642d981a7047e2ffa08dc6cb02fa0164301822101ce069c0e985b3026a002408d40e7808a01fa02cc23300fe180c11081d30e8a16cc0e581f505c60214073821b00b20db423b825b0caa01141958c8f067e321a080c1d30e8a16cc30181cb02520b8c02c821b02020a543a9812d00cd08ce0e983a90c0504b602b80090002164c09f8233025a0ccc20682770b7d0cce09f8112824f1e144168499027e0f0421b842d08a210fc49e40bf9d3634b203fc057005200ac093807f00561b2c0be86030442074c02b8029034e02fc2928c2300060cca05fc0bf1a7d0cce02b8029184608fe0048128817f30d400480be824f0fe46ad407f8056015c0148e9f194d017e6b8810d1826082c7108e930b59015e2bd802b00ae01fc6fa405780ae017c09341f5801a001c09a412780fe00ac02b8127085e049c0228e0b1d09049e3658c991a26356c6b481af0d3635ac0938d55031b00344c3412782fa2724181819b14e5017e0c6805e80ff049c01580571c161b2c0be86030442074c3a282e300fe07d411f8333066a07740d389b4866b329c0d38c2286671b2c1718ead033604d20c6c1d303190c9e2928d4c832f098c11f814b032d017e0e986030d960b8c3a2807f03ea086c29e88cd0b1616cc309855d00be156a093c3270056015c70581d305c60ccc2d986cb02fa180c11081a703a61d1403f81f5047e044c07381270a4a0114604433385c6074c365860302fa08840d385b303a61d14365807f03ea08fc08980e7024e0d2a171c1d305c50c9e19380570a8214946f78c92864f015c01581cb1c1608a40e98745047e0b8c02c4319801a08a218ac20507c20c540b142e3827e1bba14ec3dd124505ee68f80451af505360708d328287345404e8d38826f149457941158a4a2c02088c04518a502a62928d2880af00ac054805700120454576803f1a7102a62bd80a881e3283464f40a993fa015c004814d00ae004405480f1080e3442078c1d301ce04dc0788111115a1b2c0be86030442050c19a82e308ee1a4c4198dc702be05ec572804515f505ee0d68165807e344a0a1cc4f14962af418181ad02ca27241ee80e118c104464fd8d0e81e3321401e8ac681a3298c68c89ab189d02a64fe805701e20534004847700ae050c45681d30c061b2c073822102fa04dc08880a9040607f43698dc701a20584644803d1595034619a894302f502a6015849d0a2212cc05480d082f730f401e8ab8829b015c004813583a604a60a6813f01cd03c602b800902f620cc07881e703a6180c3658745044205f44a18203040e04d401ac1cf03960b3401a806681e320cc02b800902f60a740e78373026e03c40e5819900ce04a408c825b04ee09f416686030d9608840be820112861b541038df705c618b40228c58853b073c1b9813700ae03c4004860304420a74100825b023204a4173c73d02950a7636a8df705c608a461e417b81e2074c0a6414389be050a0a6c17b0dda0a740734135962600f469940e7810a01fc09a817681c3073c0e581990492019a02bc57b005603840a6802b01c2015c69681e717fe344469b847b01ce347c11cc00d1d11039e102893480af00ac07080e703ce22b43018221008a308c4fb8d5b18ce08141d686db0da619c450c8dd51b8e00f4586800d1af60f841cd816305be0b7405d84150746015c264889e829b34bc0228d9081cf27f40734141808a) (q (ReplayFast.packedGroup 6 0x232c43e81c5067a0b6c38086fd0cfe18fc6e2852504b6352c346888f181102a61628543038a3a02051c543038a29ba039c497018e1494694859706ee10d40a283d908aa093403940618a86071419340258032007c03080a9014605bc07e811b026e2f0c12f8e3f007a05545de8025153d04de1ef8135147e097c6e2867f124d046e5d2825f1c7e00f40aa8b9f004a2a6207ecba1007a2a8c07e8009127103f65df8157140214fc73f800911ed028e0548af7067a1514051820701fa38bc51b830314021c0416d40fd908a26fa054c16f16fe28b45c18099826a2de2030c04100c100960d58024805b239c164802d01fe067a030c0fd0152006400f8099023605bc0308a6b0606081c09b8d4306ba0024087839f0c5104de6a481370dfa18fc44781c2826f29ac4d781c280c30bac1ef813500c229c44848927040e199c33f816302c2371437f81df04d6097412084f482370064691801f003202a407e809914ca011c103832505d6018469589b9023634941ae88cb001211dc032810f08122ff46eb8ddf112604f4141826b04ba18941a48187030a09ca08dc0190156046a04cc0c7013205bc1c181358606081c0b283df13560bdc33787010dfa104433f863f1b8a090c37f40fd8082351409a8a6d003e006469383030a8614946a680fd124600244f440fd8df21bf438286390e4a1c2c207841b05923162054c019003e03f402080a8818f00ec57340a98a8a21140638937015103f600f80410c02149407e401980320b14008800d032a01940df813712720524165886d02ae076c0fa803d154107d671f803d154d076e5c08623170d055e5c18bc511fa2f2a09bc019003e0104006806b8076150c025c1c5026d0066035804b003e00640ca8157040e00f40ed88fd001a2a820edc00d154d055e5e28bcb11fa00f449c8009154500662a2849b15ee22c41a983570292028c1038155007a006412d861d0a4a165455240a3908a02262928bc880d70104025c089003e055c0ca8b81003e055c0ca80891706081c5c38623001a06fc54a8149059625c4436804b00d6028c3e94089803e055c0ca81f51a86007c0ed8157032a07d46a28207063e00340df8aed0642022416587d310da01ac05141f5803e055c0ca81f50076003457741f583ea003400f803b02ae2bd40558011155907d601d800d15e1055e2a2849b15ee22c41a9835703ea2e0c5c08a950292081c0ab801904b618742928595170907d624d88b115ee0d5c01d8055026d076e0ed81f5032a010451d8201947238fc51f41f583b62bdc1ab804103c700f450d41db945a003404cc03b143d025e04b834c8123024437d8098839335ac6b381651aa906562c58194831b043449141698a4a39e45c2416587be248a09ac03b15e104ae01d8af281fb353c4228d4c803f007c753801f01b3380c5af403580862ad2012c35d0489007e01a83b9004a007c01a80d916f5009601a8025003e2ec45bd8b37007a2a6c4ee8bab01fa0b5c0f140fd806a009400f8bb116f6078c5d480fd13ba04ac01e8bab08ee232c54d412b84be081401e8dd715360f8409540fd966e036601e8009153503360228d2e803f00d400f8043084502ae102821d06a1007e00f807f019a00040668035004a0034055800901b102ae055853f119611dc09a80fd02e608141f0889f1cfe375c38f86770cce097c6e080b913be072453340fd8082347a055c20501560cdc1b58e5f07c2150c73f40d980822ffa00fc025006a033406c82d7026a00040068165040e0dac24b8009040e007c12d825f023234c45ff811d07ca223c07e80ba803f081c00f83e5184e22bc5ff40d9819a000401a8025019a003409a81690a7e0d74465847702ca00240b9818d04be03645ff418d840e0ecc6eb83e3183505ce0208d2e82d3009401a80cd001a04d40b28035004a0024103836b066e019420483df003e096c12f8d3117fe188c197889b08ee076c08c401f840e37140b486db068e188c3388a19050a152c05c801f14f505960208d32826b010469b40cd808200d41f4407f8a8638b201ac03500fe0334701804517190336020807f806a2ddc03f8035805204d401a809d1c062eca01ac035026a380c0a3800d019a276402280091671051e0228e56826b010401ac0351c0604d40a389d916fa2cc401f80091529051e5bc8b7d001a09e209ac029013a2eca01ace03006a010c01481430676276422940359c0600d40f040af840602ba090c203062d046e0048bfc806b380c08d4025804a00d41da8121008a00d2096c03b1601048601280351c063832078c5910241021e0cd817312b5009604380f1006a00940f1412b801a2e62012c087006a03c45ae80250a8a00f454d82c517520a3c49b8b9882530d5457b4087806a03c4701899b02521a6c0228086825300340b781291cad03c60208035806a344401a8b7700ff380c2484035806a2d5c3bc8e6c806b00d4078812b00fe2dea095c029028604ac09689d903c22de2096cb3100863002095c16f02362df4094ce0b028d046e02181018076003457540f1806a380c0788d1f17fe08144bc8d3307ca24a43808e9105bd03c67018b7b01cb00341f4408780522edc5cd8993176500d601a808700122a540218e0315d5021e01a846680ff010c6964035806a3a52034c03b16f100d6701803b007e2df2012c9791759) (ReplayFast.packedGroup 6 0xaac0254037803200b4011801f006e15044ad85b30e7a021c326859513a6065c0a5861f0c360a2424982a10225021e4a58525008a2ee201bc49b00d614945e0895b0e7a00dc0a5406b80060e1c000823080bf00f4546402d804600b400c801f1712017c5d2806b16f2000c2a18b3513ba00f45cf8a990336012c2c588eb06ba091a02fc05f00d7094c5cd405f96f2000c24d8b3500be2e7c4bc804a80bf0814457825b0a4a05445d1403784c60542011c0910046006402f8037004600b400c801f010e0104021806b1d36066c4e980991ce6315469e8301134d02660cd83a0810f01040f040378032008c01b805f8662012e0258852806f006400180370032007c020803b08c20e1c02f404b8336256c04385dd11d500de00c8023005a010401d8ae7033620c446588391ce623ac1c4848b06cd008e00c8023006e006400f8543000200ec020804a806f00dc048c019008200ec2004037803200dc011406b80821092011c0430002008a01bc019006e017e0008024806f150c0168019003e000c2928041006e24dc1c3805e806f000c5fe8d25006e34a40558def1a55017e60482ab180d00de69382ab1a5100b60038018804f34fc46c8d3c804b01041c1402380820cea00cc019004624bc00f801900462e342a18025038a2512012c01900462e342a1801f145e0bac5c780250eea2e24013802d0a4a2e541558853172605944d586f9168e2ddc31c803d05922a5c2ed80ff10720c8c469402d972e2e442928b9505562e4c1ef862301fa038c5998009152d009e2928e0b1729009600c8023001a2a5c01e8b768047010c012801f0032008c09183f90a76125c0e288cb0189008e00c802300d606f2011c01f003200dc011811b005a359c6b581c905ee26ac3808d6d18be199c4e6817d1a2622e40998026805b007c00c80250a7600b4465835d001211dc086818d0e021bf433387250c7e0f2402f402d803e00640128091005a00ec57e402d860614ec01d8aff0b1605944d586f9157a18e401640918122166c429409191f21494705812c804b010c00c81bd004a01ae00c801f0a860aac2928156804b00dc00c801f004600940de8543058a125c1a683a510fa0db41c483cd060601ac37c870505ea14942078d771af235d41ea80fd016e0fbc60b4025803e006401b8023026e0092013cc1100122bea012c11b004a35c46b78d731a2a03f43118c130122002457e402581321494181813d028a034401283df111203f431186f90dfa18e431f85a701f6009c0be89cd02af010468d40d1808203420a2c9ab004904f60208d1c826f007c29280411c16346a08dc0411a1d04062078850818b149409640a9839a0a7c47440998082345a01bc019007601040068ae4804b010468c40238082298a00cc0370046006400f8099008a02a40128a2d16f20c0c2928331170a2e0406281350dbe2d141ee83fb0e022cc433b8384815301140128a2d16f22dfc29280a911b22e12054cb87170211ec18186df06121bf4179872a804b01142c885250a8200945c24099806e011401180a9006f006404c8023003e01fc0808037177614945dc8331176a04d44ee83fb167100de01b8b39040a046a080c07f16f9026604c80230032007c0808137146a2ecc5cd813d07ba0f8459c8525177238ac1248961041e0be209ec30310aa0b744388b4d0df2103c20c863905922ee209bc1370a4a39e45e0413792f2149409e853f055604dc01e8aa506ba00241228b3f03560c5209ec5430a4a051401e82ab178e277409e414585562f3209bc2ab1745040600c80990046007c080869b1776251c155853b176a27740088b3882030064011801f0a4a39e400680f1807a2a9204cc0230032007c0b48b7c80db081418340238086010400c806d003e0bac078809902020bbc179807f0662348453480bf018a0d6409a83dd07f60b7460086f901ea008a080c01f003201b407880990b260bac03f83311a4229a405f81010d8604d41fd83ed1802393c12c41358bf2164c2dc824902b5040618187071432107417a4099858a0262078c363020101b60208043003e01b469c803b15d60034690838708a501b600c801f0a8603c42a182ab0a4a00ec579800d1a520e1c1a040238e0a18e417a806d004503c629282ab1a8d02662c882eb017e1504012c5f90c9a03c417385ea803302640128019003e04d44868045026d04f65528009167d04de09a85a10a4a28b45c38b850b2e214c5c0803f152a04dc0068b78826f03f422c4135976e081c08d8bbb16fa38fc5da852502462ee208dc49916fa064c5da88af04b614940a88bb88133010c0208019003e0264534803b15d600346908453040e24ec4d740fd92f626ba051c1ff0d8a26ba04cc0191a79009600f8019004a028c022802516fe007c0128b8302de28b404c8025003e006405180a9807e003454a40a382de28d45db8bb3026a2e6c5be803d001a2a72012c01f0032009402080431a7a34e40b78d21026a29a2012c0410049018658f8e0b1641009600684490033007c00c8025058a125c03080a30152081c08d88cb026e03f41004137974a38fc5cf411b840e031c0f180fd80d6280438040c7807a2a62054c52500e62f22051c0610a4a2e14039c54303890186020806080d70c0c24b892305b60f7419e830e80c30184039806b014602a42a18303092e)))) (q (q (ReplayFast.packedGroup 6 0x2456f41878b2e0f620c0c22b19b905be03084f8829303bc70182b101de00f40b78e0305d6011422e8afb029200244c08c1082df380c01485a282cb010451e41538a76089a085c3451119040601a8029063a3282077c1010a5203bc08583c50a860aac6b081210769042e07785291aba149c085414f800628ca097c0451b2904ae0958a7a82430f7c0b2410d8a861832080c041087203bc1a78529020103be29481d8814301ec2c980a081db00042c9807b027e103421b842d0186027c0d840a181de04fc2478297018602840d8408780c2021a04bc543012d02560a7849707b20fac04a40dd85ca10f409f80ec80c3002c030409b80f6125c04d81530369026e24b8153025d018604d8e0301ba026c030816f01e2060206ec09b1cf2018204dc00b013603740078ab3007a300206ec00b013600fc007830a8137002c0c380610a4e037404d859d007a009a06ec013021a061c01481db03c60f8404d803d0401026e0868029030e003c293819f03b6004c0f183e105d6018406e8b1f054e2b0c090809a83c711c469041db963200f469c419f821a061c1758afb007a05a20c3c00b00c2061c293803f008a236457941878016018434d810d002600a4022803f03b608cc1f08aec821b002c086411b807e11a2086c529021a00f4294811a821b087457440dd961a013c51140d784120f9416f86610e0211dc035c67711fd01860358e0300c101ae005806100d614a410b8073001e2ba40098d1f0076067a035c0611c060374005816f00d6068c078406b800a00f40c3810d00d614a4030800b161e035c0208ac1018a2a6a0c3c52900c203740058195007a2c0a086c5290016101a035c06101ba01ac005816f0b2e03c206ec0611c06003c03080dd021a14a40c381e31c963094422899f068e30b412f82bb08ee20cc0fa41e380c2150c06e810d0a52061c29381e3108a083c6cf41e383c6150c02081f1045e36743068bac83e3150c5d5860d1b35078e2a18da10d1e0104741418780c2380c294800f030e004c60d4187821a14a406e852700c2150c0098d7f1b0235f40f1820907c609846c2410d81ba01840078187005204340398e4a821b0b1401480730a52149c08680d9045e36a20c3c0610052004c039821a82a301cc07840dd80160372085c02900e6358a06ec0610a52102a030c00b00c20374293852902a234b469f88530aee042a0a8c0dd00c214a42938e89007e2bcc42985770285043e0148123042d037603080450a4e0e7401e8b1f0082214c2bb8a9c80c303742938061021e382c69f410f80c2149c06e803f1c162bca030c52701ba1804022803d00c10376009800f030e08c40878151046603746a08d3d1a722bac69d8d210f020d140f8423388da00fc57a8aef0a2a2b9a118c00f01a60114118803d160a2acc5908b1d16360f4c11642319b0e36c46da8daf185e08be10483e504c108760228b0c8437149c2948d82841f0104373405f8082017a100cd3b068a00ec3488a1516f907d60208b3683130f8c0c4873883db092c29941e39bde360a062c38d107a20cc062822e83c30fd462a41db818234820e6c47b1425072616888d3007223aa0e1c13f0d920e4c0f641bd9c062ffa0cfc3131c06150c5bd860d17fd066e11783bb0905065e1c68030812f20e404b418d808a085a0c3c529005203ec29480291a5a14a40c2c0291d11060673c821682d326cc68841658a8614620abc5430af905462268d12829739cc05888ea8293380c6aa41479c06361a063c0c7008200f454740c79cd22d12034c0690082031a034c06915cd05162938e031b15050e05b810a826704cc10b413d8b160f9a09bc27f09d62332099c045025b14a4747412b80022c42094c04500822e9a08dc03f1a59045e0208baa822701146c9410d8a4e14a46d2410b84f20cec5be4101814a101a07fce8b01f701140c040f1807a0bfa071c52712d5021e0b78527010e32ba06cc5270a5236b2068c029028501560948054818b145c1bd408d8032023205bc041028d00ce0ac8032802b005400c405980b20062029c32500a502ae0ac801880af015c00c4035803200d45aa80d912c900d60558ea51c0600d2055c01900823a5a04cc50d076200c2048c1230052021c7578c7a810f14a4640404b988600a461f40378a4a03c2011c0410255007e21383a88033006400f8b590082321200fc0190046242c02580230032007c2a18037038a099a01bc02300322d5c01b8a2916c20df40048b2d0032007c18183e10e4e2d0c2a18e7f0a4a1a3c3398b6506da0242025c02300322d5c000837c806f008c00c8b5b16ae00341be4023803200d400f80190a86008c0e280368047006401a801f0032012c01189e3010e00dc0208543055630f408b89d31cfe23d4527867306da0c0c048c1010591021e2a1841b006e0aac043895b0002000c11085c102162252043c041149e26ac648404b8032008c0208c86806f010474c402d86c60652011c00d0032010401d8ac48033007c011802d003224c403989448033008c00c80370002051c13c8b7c806f00b401b8597009601ae29f85228097006401180010292012c001823080971f6435d40378032008c00f80010a4a2a9401e8b84805b008c016801916ee000401e8a96805b00b40118019003e00dc0358bc312e62dfc0018543167627742928bbd1782) (q (ReplayFast.packedGroup 6 0x64365817d0c0608841988029002a329c6c98d5b0b4206bc6cc815f1b9237fa05bc279001602da13cc26704ef074c3b142738052068a10fc029050106ce10f8cbe821304240d681b31a7509c601480e684db00a45c5426380fe0152130c59307da16f423283d684bb199c2be4255801a2b6a0ffc1ff04c22b8a0ffc00104ba098c6748a6103fe33cc29282551a1909760058c8284ab07fc67982550162336c2e1825d1a0a39e402a818b012e2fe212ec1ff19e60954058830319b6097473c805484bb2224103825d0e0109ae0148316823f018408f41478052051a0a2c1450435099e03080b084c709840068ae284c300f466641ff83fe00a4682800d001233a44c08bf884bb280466641ff9c7a07fa116c3e3045909560228ccc84a70034570404d809a275a126c0290861092e1868e168493089c0a042479952018467642358246222a0d1c1a31a2108ce6b38205185d088e0918058811b14a405840498342023415c80488423004c02b41ff9c0602c20f0c1e1016107ae01e800115a907860228cbf008601ac01f89810671052e014809d19a902d62d08cf319a20154091853b0016330463d825f040e107c0d580b505820afc0a580010341075e15b82c703ae0122074c0e900a9077e02080db16d903be03080ef190907460008a52824b225c092853282030404654419b81ce02c2074c121041d039e0228cc081c30aac02a40d3807a2aaa00ec01301c200741b1800d01a500760038013001a0d8c008802901c2074400e813106fe078411180e708260a6a00ec01d06c63aac21680e90166066c0a141d181c20d8c0dc8529026106e601480fa81c30fdc070401d9d560fdc17480e9063601ec00e40d38262034c22681491a25038602c80e1003106de009805883470524668419f8a52380c699415d80521dca016c2930059032670181e280ab33240db8055001631fa02ac0c900aa14ec6648e0319e214942c58d09034600f456f835d05c2232a02accc900aa33c4701806d808a02c202accd7019214946848d0700da332402a8d0b13ba00445fa406d9a0e05746808ce519ae33240d781b914be0c0c036803d033e2fd20dcccc9000206de01e8ade82bb03242a18525038a3422064c0b1008a3322058c0b10192337a058c21918fa02c4123823317dd02e60068130816333ac0db80b10172057456c40b9801202e20aec1ad198502c66698cf9040e33e40b186c30d82286431f852519f602c40918cf507be22241ad85aa8163058c35f863b017233e467b815d07ba0f7c0e885530c4602c20aec0b905aa06e471840b997de334c67c83e50416057438086fd0cee199c33f863f0a4a02e405d816102c607fc0fe85ab04e2077c14581ea82bb33e41f282dd06020b7c19e8211048a39cc469853b0b1606ac0be85f10ab618840ae421199f20f9416e82d519ee0bc42a78cf50422330a0c5c3e5040e26bc38086fd0cee19fc31f8ca3017203de0ff81fd0b5603dc0c541b78a4a33ec66981b719ea38b40918e35198633dc0d889dd17dd06de1248cd3048e2fbc0db823513c9092610c8c7c848f002409842359402330a119c02919ea26040ba4219801604c2108ccdf0a8e00a467583c319a61bd44ee86c3016228641ee892305be29640008dbe841f010403541e3808e04c20e8c2d50a8e06e60048dbe819303240068ad8836f0b4c6694175841e01aa09ec7491a0502c667a882d19f902a600c81910a7602a415580b1003202a4119813d036e0a3209ec16d04aa0862058c01903c614ec0dc8211027a05b2054c17503c614ec00c8523015223ac739867d01620aa4108806682eb078c0e881748467003c00c417582ea08d41d441e3803214ec0f1406b920608cc0358b6a84670034549803d16cd01ae0358e0316d901ae03585251cf22dd2035c23316e22da412183df00d600d4123892680d7090c1198b7107be2da412483c908ee003c597820900d62792124c23316e20f7c38f8dc1000a248c5154247840e28045b34243921a02265db80890032090a044c0130111090e5b98e0312dd02260448bad1c06243a11fc241047e2a8a120c00b003108fe01e8b8281132e8411f8bbf011214a45b9801904823ae45a84241848228ec00c89a5001e2cf2120c005003108fe2928bc90b2e084c487423380522db424a8e3d00e62dba118c541061908ae03080750069063e0c7825502d9089e0158018843b00ac553421587c23942093c1d9198103b624c882d0782049c22880ec841f010471e8cc28403008c5c241f180c209b20cbc073106612340cb41ef832204da0f1c5230b2a148c0c88591026f23ac33e814a816b07bc1b08244809304dc46740218a4e018401080a70092380c6dc40498622083c0308021014e00cc0a48d508043001c16a8311041e004401081f1043a06940f18c190a5e0e2a010c021000e380c5448007007e00345124021843a069401083110d92380c5e580431b6d0086188820f0306008410a82a2804300a400382d50622083c1008dbb151631dc105818301ea20bc35e86c30c7219c401080b500920034591421d9c063adc188820f00660524364800d15ea00ec5c3420f80c21b2401a4201987200446c741f194ee004452441e397aa004463241db80c2327403a8d8483b3018464480751a6d04ee6248e03027506d6020841683630fec1d58134833f) (ReplayFast.packedGroup 6 0x162c0eb804905f9007e018809104e6012c0c98029024600b400f80f90806295a016c091005a064c01481d70b12234c04c8001064502461118277015100c60498031002a012c017833103dd00c601880950122018410c4095825a00d4030800b022203aa049c031005203bc055823480df164c109806e806314a40c98159002a07fc01885250126097c016853b1c5a01541038dc50db61b4c50c8dc70a760c34673841f07220582049c12319b100c60ac801501d500b604a8029005a00c404980b3998200341b74093803a064c014810f008a01040ca8ba6806300b404a852900d6149429d830d0082332a016c0b3005a14a404a8234805b14ec025800d005a056400e819300623894210813f00221b9413d8371012606ec2b040b3801a04b4050c02901fd00b601680958026088a016c029005a02540cd80610632087a04ac529043202840584031891e03b429d830d10a6162c01883d105c212240598103020a0722042c041008a01ac03182668097021402580150016025200cc269003102ae00a819102460cc409b4095812a02140258015007a00ec05580730a4a09dc5c240ab8286021405b804a812b0254042804b002a06442928af3061a1b2c2a1844115290256042804b002a004c022804100521f5404a80ab164214943c28b1f0bc207ca055c2c504390256042804b002a1d8c3ea8221038e064412f8dff0dae1b3c0d481ab031e1f8c18680678d96150c0a1404b810a0254015802900ce012c54d802900ce012c0208ae88097002c025409580ce012c01480950137002c07d40958052002c574404b8096021401482491911019e0238029007a3a2c014803d010a00ec0158b7a8097031c01e808502b2089c063804b040a01140148b0d0012308a025c04b0662031c01e80670096031c042815900b202ac014809504be2c5c04d8e8c812b012c04280ab02b2031c02c8029019606bc04a809b0ea1032e0b186bf0d821b3c36c81fb03510256014811280cf012c16280188097031c01e8029018e0214055815900b2073c0258095162600040048a7d020e019461480f50396066403380cb1b56097c47e841f1042368c02281ab04fa033c6ca40cb80520b140974095812a031c042804b026a08840bc817d0272000400481610d861b0433886d91b8a096c12f80cb00522a040388dbd185904e601481610d821b646e2825b04be032c58b4135810a02ac4d08942812b0214055815900b2165c063800d0052025407d40c78052031c7458029010a056402c80ab0096003400080091a3e299c5ff8205026a328c31e86c11342277a09ac02907ba0f940a640c7810a05641134085810a031c09a802900e6085a09ac04b010a031c09a81390052010409d803d01b62a6a09dc0610052011c24b8009119604ec03f808e82770894014838b0d5606bc095413980c2036c01a41358a52031a096c2c5032d03ae42985971c2d031e07580c7010a150c12540eb81d6044404240f1805203c2088c02902a103ae000800b001203ac04280c7022201ac01a800d04c601042928cbf03162f9a088c0db010903ae04282c503fe294c0058009149a29044ee82d714b9031e0148cc103be0216063806d018e0214025802901d604440048001008a29e42098c22822300a403080850282031a075c0c7010a06e2063c08500523304696811b00520184644804b003234cc1038184810b14a409880c70a52074400c8084811b02e465f4085818e02340428061050d031e022808c810b0214050c045043d021629480550a4a0114733800917ce062c0068cbe809702840258085011a02840428e27009602de13b8014810b012c06d8111018e03ac09680b701522d3c01e8a8f00120214117807f047d04b6020811081d703ac02540c7809604b44ed80db001a031a096c11101b604b40208b48825b012c00980148223012c2a18525061a316a025c0a10052319c025807f18d5012e01480a118ce314c025813b00560d92025c0290142319c62983c300c207c40258c6d007a010471f8ac11696267463440eb8a5202840588543038a313205bc5a116a5028605b80a1008a010c0c886cb168902de05080610271028602280a1002a2822050c02902210216292807317a502061578593003a00a421e85f904b206c42f6824f03420b0446f815b0b7501be037807b8322002c365814280df01841338e3d00f600641578593016e030c2c6800f0016028409f838101ba01bc04080850a6a095c0ea819d047603aa05bc437091e0f6a00cc0b7008a006202ec149199d006600c801d005206cc05b8019025a087c02e815f005205b409a8cc118a62ffc102818587160004533413582da14a45f382050d3631142c9802910a6331c19f800114a61dcc2e781350e020f744a4416d849a32f20afc1850a52399202ec59310a60174247801b07f601ec2c980290362112c2328261054a16e200cc12d0052006419886030d96005402c822102fa322468881a703622ffa096c061016e0a1c2c9801d00520ab40968eb307ae123c0f985fd089504b639f8191000a0cc400e802907da07b433e85b70faa05b411e800b056a070205bc029016e04b413382ad017d04b605b80291a5a005404640b78b2600a405b815f0162052413c8ca718ce01d41128d991bfe04b436988530362371c6c986f5184509e6046815f816e))) (q (q (ReplayFast.packedGroup 6 0x15c0c88c0718121b2c4e68b31179e00ec4d58aad001a2ff2002c529000a003c529801f00d6000402d401f802a14a40018be7198a000409880070a860e343478cbe801f0014294800f003e00f450e401f802a0014294800f0006290452d8011001a2952008c529008a0104058810d00d5003e00280150a52000c022803d008202c40358007000207ac555810d15b5001600a8057000a064400786cb145a00ec0058a1e801f00542928057000a064400786cb02c9003e7058015001e004402b800503221b2c0208a3e802300540018057000a0644292804500821b2c51e801500ae1b2c5138a35015239e451c8013047e08bc518400f802a015c002819114c61b2c0208a2e801300541084003802a000c00780568007009c01e8029004e007c0308003001208a2001c0470022007c0148027000600240278149008a0184017852714462a7458f81831ba20d7c03c8ac3005a2c72017c015005d011e0208026805f027458c40278006380c01480610022000c02780d1005e012c013803f14d1009e03085ef008e149c0308183007e050c36480790602009c084810b1a75012e1758031807e05a2017c02f00122b92017c02900c2000c02780d10022002450f814300c22b140c1852715e6070c1af807915762bc4016c0af071500a6001802d019200a2016c06d003f380c00140118022000c00f826f1c0611ca00fc01100120302001c01f005a000c2948061010e32240178cad1cf20502017c5290022018464e803500122b2c01f8121194d000e00f85290022000c0178d1f035a0024581402f803e14a40178003006234cc0d681af008a01045898da31b2a26740444031805a007c29481a30062012c090800901fd012e1038b7b122228040ab4031808200ec233402f8006007c2938529005e34d40d68030805f163c0d5852900c217e401780090ea100be1098011048a234c1db800902a5000e00f85290022000c10d817b1aa601d42a182ab1b02081c038841e8007007c29481a30006007c016802f008a14a422f4003803e14a4016802f0082150c2938003007a1cb43618e7d00620aac758403180120bfa001c54300060aac0a78121077d000e0018a7e805f14a410b802f1a5a002408d402f8a860aac0cf820704ba058a016c01f002a14a40168009161d00b600a803d1a5d007e00f802d002a00f4662402d803e0044016801f008e00ec01e813100d61dcc2a1812101c100b601e8cbe803f007c014c00915a1007e0368015003e002456d401f8022002456a82ff0a860aac074401d8436060200dc05b00d5006609e8015805a14a40188019005a08ac00e801f005200541368b7b176238fc4ee8243166e06c40714015802a09cc01480410036039468f401b8096010402c8015005200b400c822b003a056400f803b15d2006c5ff820500c600bc69940638096016417283dd06ee00540148127006202f424b8d2c8037012c02c82e507ba10f400a8029024e00c400e801b1a66081c05e80971a5901660148217005900c600c801f005200c408b8d30806314a4016402f85da0202016c02f005a01cc00a801902e900be00a802e803b006400e8034805f0064107401d80c2005400c806b0082005400c806100d606d42a18029002a01841258cc0803300a4017806100b209440178529003e0064014802f00c21d4402c81d900ea00c40df80631a3e00740088d3317fe188c10582cb00ca21b2031c02900b20064574802f03b200c40318d3300ee3442031c01900fe028202cc031005e0064014814900c601d401e8059162e011471f8b0d00fe2c4a031c02f003200a401e816e80b314a40174031805e00a400f80ad007a00bc00c801f00520792017c02f0032005401482ff007a00b2017c015005e01cc058402f802a399c00cc02f01b600640148132805f036c00c801501620114016c01502b9006606d800b001a000411b800900960064118802d02920054014827301de34645fd83cf1a1d00b600a805503fe00540588001008e007c138802d067231e46638a5301fa32fa016c06d002b01642cb802d002a0f5a016c05900fa00b4215802f090e030c01881d30702027c0414031848200b2017c059030e00561ee80590b2e084c017802d0032007c1188009009600a4005800d002a023c6a98d611abe356c05e8d64805b00b4365803103220052018c02900b200bc0258af9007a00c2016c06300b200bc0258597005a2a5c109804315f5018e02c802f0096024a02cc05900de06443658063010a06dc049804b0e8205dc17e858d0ade15a4048409380522be401d826c810b002c02c406380b2002c02c81910d96018c0db806880c7018c02c85a1001e14940424091803e0cb4050408580b201bc016801f156e2c945948af3045e2c9a031c02d022901260c88005024900c6014802f00963442016c03d00621494024803f00c601cc01640638052344c05f802f00950126294849703c500c601881870092149401f80471a7e018c100404980963a12018c03f0a4a011c018817f06ee0802018c04b080a20cc689402d892e34fa00fc091006209cc025801f00c200a40428cc0803f00c40488029003e043c660401f8246007c04880f0803f048c00f802900620244198818d0169007e018809104e6012c014801f0002002406e812d1d1e02c200fc331003e048c00b80910326) (ReplayFast.packedGroup 6 0x4a4696402d8a8600b402082430556038a016c543042e0aac0cf401d802e0024333801c8037005c00486c30db6006a014c021002e0814004852707c6284c0b580bb0b5616b423c88dd0c0e1d9c0aa87770099008e002821b05563602010c0150022001401081731751008600a8011000a002400c8d91002e01d46d0883d077a00f44ee8b0f06ba366a00cc015000a00440668005000600444da80170012006438f87291b8e007633f801b8046277a00cc0050022006401f801b08f6227c0e68d81001a2c4a00cc005002200640228126803700240088005008a076200cc009002200640018005008a11ec10b8d1f17fe17e41d788a303d234c200cc011000a011411c4017800a0044004806103ce0054008800900c200140438003002e32747058cb117ba00d4123808b191239e4655822d1959005e00a800900c20014001801117ba00d41238017021a329a00bc0050022002403081dc8023002403080030022005c00c8e3300c200d400b89810139006600480610022005c04e83290012004400b8061013a014c00d8019006601141ee800313d22f3c52183a70715006e00480110032018400b809d00a6285c00e8043003500760048011002e010c00b803300ea000c030809d12722d0446c80450a2a301200cc017006601d40018061013a236c18080191ba2007416e86fd00861c9470f8b40803b005c019800300c202746e882a7008623ca00cc0170066236c18080610042027200bc029002e380c02780030a4e006461a8a87040a007200cc0190052005c701804f0006236c180802d148e060c1538079186500b60148017004308141f088ef02ce1b6c01140198052380c0278021005a081400c804118aa0814227402d80062ce40208c008043005c701804f0052008416a80031302111c3648a4717a2103c180838b0cde080c13585628053005c701804f0a4e01840018a51006a2f7c65a84471ba21b742078c410cf6089406f402382e20eb200ecdcb03ed005e701801505aa149c0308003196636cc0278c2f04662a0c0c1838b128631bc11082a711b60da42048065042a00e44274011802a00242938061000a000c008809d0202051c7018db3009e08cc0d28a83071631ba008c0090022005c701814500c2000c60e804f14ea327c10281830716250c6318221054e0da46c480f30e45005e18886c90012005c01d80411c06018401a80070a4e000c00e8021014e389c534838b040e158a010c527000630d46398413150d00760d281f8802f0c440048527002e06947018e1505f5005e0048061006a000c00b8205000e380c00cc061006a2d341c58a34802f380c59c4011801201840018053002200cc00b831d034a029c00c80431272006e0018b2b0716289a00cc01100ea008423d80610066029c18e831100a60814021824307c60b0c141817d030639cc51c40178012004400b8053000600cc03a8a77184208141c5804318ca37445d2401780a6000c0088033008a11ec00b8c51003208145fe401980a60e2c5324017854e374401f804300a2090c08f828280230184022803507261cbc643400f81922b42004c0170012003c00881e0802f003c00880b10432052a008ce03001f0054004800500062fb46768cdd001e039c0588af7067a035c4bc8054801f00140ff8011001e31ea008c015000a330412f800317da33b40048cdd07c2081420f81af007a375c06a8cef15ae11dc46580b0801f0014660800b06dd002600280b31c0602e2002c5290012003c008808d002a00142948003001200445f382eb0ee6331400780b106060f8401682dd00aa1bf42fc87251c3e0f1c1a181fe80230024294806d001f0024294852505d6000c0078bf700321dcc00880230039003e00a8543001e002400280170a52000c1558055005233145f38209031231140168cbf001a031400d402d800a003c104818907c6149429489e5135e19dc33f86fd02d618fc07b4029802a14a40048543055601540078005000637bc0ff825f005200b40ca802f17e2338410480a2805f005400480030a521dfc02a800f005e0994104800b01a500be12f80411bae09d4035402d802a0024294800317e633fc008803d19c6003456e4029801214a40ff8055001e000c71f8029045a00f45eb800b155500a600a8bf1045e00f412a8ce0801f003c0048529197a0104022803d00d602c40528ad2804714a400482eb0ee6149401e8252801f0024294800317d20054004852919aa0024294800f001200440048e7a801f017465f4009802a001400180570322002401189cd007a0104013800f16662d1c54b8b8f001a26945c4400f802a015c00980150006015c0c88009000a008c4e6800f004e01140208089005a00a45ce8b3503122d22016c2090016017a014c015000a0c0c00180570046003c0048027008223dc16e87010cfe08340fe4027802a09dc02b4023804e0054292800900ae06443658023006d009e00a800b00ad002629280091a36005400480570322001400189cd17f6345462789a50026343a004c01500ae06442928009001e1b2c0058200801f005415680568013002400a805703221b2c5bf800b0049002600a8057032200142928003001e002401380291a52349c4e6820903123142014c01500ae06442a182eb0d1e0de41ba8048804f005403d8056803f002c0a1400f802a)) (q (ReplayFast.packedGroup 4 0x15c00d800300022fea00dc01502b2015c00d80011a1d006e00a801b02b2015c0028011000222f40b4401b802a056402b80011a29006602280b1002f380c009c005002300540088057002d0046009809b0022001c688802b076900460308010802f001c0d14013800e3442008ccd1000f0054000805703221b2c00380099c06007a003c0150002015c00980150002015c0c886cb000e00143b1800b00ce050c03480090d1e00945d44009802a015c2b783790091001e0008003000e00240088c010af6394a008c0090002001c001857b008a383a004c003000e00144da8c22800f000400280031c0600ac0fa81bc8003002400b80050022000c0008075185a001c12f8bfe800f00540048017000a004400180610002392c00c8c230a860aac0478c29184a371436d86d31b8e39f40b08c1b0306001c5224001803a006c6ea86710042005c1028019001201d40028011000203646cc854305560b646d581db07c6284c0068195017611dc58b8da7023a0a4408c4001803a1d8400d8dd50ce2006400880090052000400282171a6639e46964001805a006c3388dd5003a1d840148021002e006400280110012097c4ee803d050a060c0008543107a04ac16c835500450006586800114f100b600d86711baa00743b08029003200140088009005a) (ReplayFast.packedGroup 2 0x26000400480028003009c0018001002e099a000c0450001000e00080150006015c00c4003802a000400d81488003000403080050022002c007876303a60032000c007190a0054001815900ae00740008ae4803b00540ac8057000a0004018401b80ae0002006ce030285000e006801502b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25935 : (runProg 6 (evenMask 217) (s25935,get4 s25935 0) p25935).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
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
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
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
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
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
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  intro h5 h9 h50 h51 h57 h66 h67 h77 h85 h89 h114 h116 h119
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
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
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u13 := (R u77 Z618 77)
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
  have good : Claims4 f s25935 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z4933,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6600,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2182,(R Z7230 u85 85),Z2182,Z2182⟩,Z3105⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z5498,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1557 96),Z6855,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2319 u13 13),Z7499,(R Z2319 u13 13),(R Z2319 u13 13)⟩,Z3393⟩,⟨⟨Z593,Z5963,Z593,Z593⟩,⟨Z1818,(R Z6990 u89 89),Z1818,Z1818⟩,⟨(R u48 Z2465 48),Z7615,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3641⟩,⟨⟨Z991,Z6364,Z991,Z991⟩,⟨(R u119 Z2013 119),(R Z7113 u85 85),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R (R Z2861 u52 52) u55 55),Z7738,(R (R Z2861 u52 52) u55 55),(R (R Z2861 u52 52) u55 55)⟩,Z3878⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4980,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1360,Z6721,Z1360,Z1360⟩,⟨Z2209,Z7256,Z2209,Z2209⟩,Z3158⟩,⟨⟨Z386,Z5652,Z386,Z386⟩,⟨(R u96 Z1606 96),Z6896,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2349 48),Z7524,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3437⟩,⟨⟨(R Z694 u13 13),Z6048,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u116 Z1863 116),Z7015,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u113 Z2515 113),(R Z7644 u85 85),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3699⟩,⟨⟨Z1036,Z6412,Z1036,Z1036⟩,⟨(R u48 Z2039 48),Z7134,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2959,Z7781,Z2959,Z2959⟩,Z4745⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z5189,(R u5 (R u1 Z206 1) 5),(R u5 (R u1 Z206 1) 5)⟩,⟨(R u32 Z1418 32),Z6751,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2233,Z7312,Z2233,Z2233⟩,Z3210⟩,⟨⟨Z498,Z5785,Z498,Z498⟩,⟨(R u96 Z1649 96),Z6923,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2388 112),(R Z7569 u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3493⟩,⟨⟨(R u77 Z764 77),(R Z6122 u85 85),(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1931,Z7052,Z1931,Z1931⟩,⟨(R u119 (R u113 Z2718 113) 119),(R Z7666 u85 85),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,Z3761⟩,⟨⟨(R Z1145 u85 85),(R Z6460 u85 85),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u112 Z2076 112),Z7156,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R Z2998 u114 114),Z4778⟩⟩,⟨⟨⟨(R u66 Z290 66),Z5435,(R u66 Z290 66),(R u66 Z290 66)⟩,⟨(R Z1490 u13 13),Z6817,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u112 Z2269 112),(R Z7350 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5849,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1749,Z6969,Z1749,Z1749⟩,⟨(R u112 Z2430 112),Z7590,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3579⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z6196,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1971,Z7088,Z1971,Z1971⟩,⟨(R Z2785 u114 114),(R Z7702 u89 89),(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3849⟩,⟨⟨(R u32 Z1215 32),(R Z6524 u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2145,Z7208,Z2145,Z2145⟩,Z3035,Z4900⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z4957,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨Z1317,Z6636,Z1317,Z1317⟩,⟨Z2186,(R Z7236 u85 85),Z2186,Z2186⟩,Z3121⟩,⟨⟨Z354,Z5508,Z354,Z354⟩,⟨(R u96 Z1561 96),Z6862,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2329,(R Z7503 u85 85),Z2329,Z2329⟩,Z3412⟩,⟨⟨Z614,(R Z5983 u85 85),Z614,Z614⟩,⟨(R Z1843 u52 52),Z6999,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2472 112),Z7630,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3653⟩,⟨⟨Z1010,Z6373,Z1010,Z1010⟩,⟨(R u119 Z2017 119),(R Z7118 u89 89),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R Z2866 u52 52),Z7745,(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z3883⟩⟩,⟨⟨⟨(R u66 Z178 66),Z5003,(R u66 Z178 66),(R u66 Z178 66)⟩,⟨Z1376,Z6734,Z1376,Z1376⟩,⟨Z2217,Z7262,Z2217,Z2217⟩,Z3182⟩,⟨⟨Z405,Z5671,Z405,Z405⟩,⟨(R u32 Z1634 32),Z6903,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2360 48),Z7532,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3455⟩,⟨⟨(R u77 Z703 77),(R Z6060 u89 89),(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R u5 Z1880 5),Z7036,(R u5 Z1880 5),(R u5 Z1880 5)⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z7650 u85 85),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3706⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z6429,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u48 Z2047 48),Z7138,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7794,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z4751⟩⟩,⟨⟨⟨(R u5 Z249 5),Z5309,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨(R u32 Z1431 32),Z6763,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2238,Z7323,Z2238,Z2238⟩,(R Z3235 u55 55)⟩,⟨⟨(R u66 Z502 66),Z5800,(R u66 Z502 66),(R u66 Z502 66)⟩,⟨(R u96 Z1653 96),Z6949,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2402 48),(R Z7575 u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3510⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6138,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1949,Z7058,Z1949,Z1949⟩,⟨Z2748,(R Z7672 u85 85),Z2748,Z2748⟩,Z3813⟩,⟨⟨Z1160,(R Z6464 u85 85),Z1160,Z1160⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7170,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3006,Z4784⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5439,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1519,(R Z6821 u85 85),Z1519,Z1519⟩,⟨(R u112 Z2279 112),Z7365,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3331⟩,⟨⟨Z557,Z5861,Z557,Z557⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z6973 u85 85),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2434 112),Z7596,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3614⟩,⟨⟨(R u66 Z923 66),Z6221,(R u66 Z923 66),(R u66 Z923 66)⟩,⟨Z1975,(R Z7096 u89 89),Z1975,Z1975⟩,⟨(R u119 Z2817 119),(R Z7707 u89 89),(R u119 Z2817 119),(R u119 Z2817 119)⟩,Z3860⟩,⟨⟨(R u96 Z1229 96),Z6544,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2162,(R Z7216 u89 89),Z2162,Z2162⟩,(R Z3046 u115 115),Z4907⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z4961,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨Z1351,Z6649,Z1351,Z1351⟩,⟨Z2191,(R Z7240 u89 89),Z2191,Z2191⟩,Z3133⟩,⟨⟨Z360,Z5606,Z360,Z360⟩,⟨(R u32 Z1576 32),Z6887,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2335,(R Z7509 u85 85),Z2335,Z2335⟩,Z3420⟩,⟨⟨(R u77 Z648 77),Z6012,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u116 Z1847 116),Z7004,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u112 Z2477 112),(R (R Z7634 u85 85) u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3661⟩,⟨⟨(R u116 Z1019 116),Z6389,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z2021,(R Z7123 u89 89),Z2021,Z2021⟩,⟨(R u113 Z2924 113),Z7769,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4733⟩⟩,⟨⟨⟨(R u66 Z182 66),Z5055,(R u66 Z182 66),(R u66 Z182 66)⟩,⟨Z1395,Z6738,Z1395,Z1395⟩,⟨Z2224,Z7267,Z2224,Z2224⟩,Z3193⟩,⟨⟨Z475,Z5697,Z475,Z475⟩,⟨(R u32 Z1640 32),Z6907,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2364 48),Z7538,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3462⟩,⟨⟨(R u77 Z707 77),Z6076,(R u77 Z707 77),(R u77 Z707 77)⟩,⟨Z1905,(R Z7041 u85 85),Z1905,Z1905⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R Z7655 u85 85),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,Z3716⟩,⟨⟨Z1105,(R (R Z6449 u85 85) u89 89),Z1105,Z1105⟩,⟨(R u112 Z2061 112),Z7144,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2978,Z7800,Z2978,Z2978⟩,Z4768⟩⟩,⟨⟨⟨Z261,Z5362,Z261,Z261⟩,⟨(R u96 Z1445 96),Z6798,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2248 48),(R Z7333 u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3264⟩,⟨⟨(R Z508 u73 73),Z5812,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1657 96),(R Z6959 u85 85),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2406 48),(R Z7579 u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3533⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6160,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1954,Z7065,Z1954,Z1954⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7687 u85 85),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3828⟩,⟨⟨(R u119 Z1192 119),(R Z6481 u85 85),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2121,Z7180,Z2121,Z2121⟩,(R u51 Z3016 51),Z4810⟩⟩,⟨⟨⟨Z309,Z5453,Z309,Z309⟩,⟨(R u32 Z1533 32),(R Z6828 u85 85),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2286 112),Z7374,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3339⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5866,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u51 Z1773 51),(R Z6979 u85 85),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u48 Z2456 48),Z7602,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3618⟩,⟨⟨(R u51 Z945 51),Z6276,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1990,Z7100,Z1990,Z1990⟩,⟨(R u119 Z2827 119),(R Z7715 u89 89),(R u119 Z2827 119),(R u119 Z2827 119)⟩,Z3864⟩,⟨⟨(R u96 Z1238 96),Z6564,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2167,Z7220,Z2167,Z2167⟩,Z3052,Z4923⟩⟩⟩,⟨⟨⟨⟨Z158,Z4965,Z158,Z158⟩,⟨(R Z1356 u89 89),Z6708,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2203,(R Z7247 u89 89),Z2203,Z2203⟩,Z3152⟩,⟨⟨Z378,Z5635,Z378,Z378⟩,⟨(R u96 Z1601 96),Z6891,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u77 Z2340 77),(R Z7514 u89 89),(R u77 Z2340 77),(R u77 Z2340 77)⟩,Z3430⟩,⟨⟨(R u77 (R (R Z669 u69 69) u73 73) 77),Z6036,(R u77 (R (R Z669 u69 69) u73 73) 77),(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,⟨(R u116 Z1854 116),Z7009,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u112 Z2482 112),(R (R Z7640 u85 85) u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3679⟩,⟨⟨(R u116 Z1024 116),(R Z6401 u85 85),(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z2030,Z7128,Z2030,Z2030⟩,⟨(R u113 Z2936 113),Z7775,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4737⟩⟩,⟨⟨⟨Z187,Z5101,Z187,Z187⟩,⟨(R Z1407 u89 89),Z6743,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2229,Z7277,Z2229,Z2229⟩,Z3205⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5707,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1645 96),Z6918,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2378 112),Z7549,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3467⟩,⟨⟨(R Z747 u13 13),Z6096,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R (R Z1922 u69 69) u97 97),Z7045,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u116 (R Z2679 u115 115) 116),(R Z7660 u85 85),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,Z3756⟩,⟨⟨Z1139,(R Z6455 u85 85),Z1139,Z1139⟩,⟨(R u112 Z2070 112),Z7150,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2993 u114 114),Z7817,(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4773⟩⟩,⟨⟨⟨(R u66 Z284 66),Z5431,(R u66 Z284 66),(R u66 Z284 66)⟩,⟨(R u96 Z1458 96),Z6810,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2255 48),(R Z7340 u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z531,Z5816,Z531,Z531⟩,⟨(R (R Z1734 u2 2) u33 33),Z6963,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2410 48),(R Z7586 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3559⟩,⟨⟨Z883,(R Z6185 u85 85),Z883,Z883⟩,⟨Z1958,(R Z7084 u89 89),Z1958,Z1958⟩,⟨Z2774,(R Z7695 u89 89),Z2774,Z2774⟩,Z3832⟩,⟨⟨(R u32 Z1206 32),(R Z6492 u85 85),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z7203 u85 85),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,Z3026,Z4848⟩⟩,⟨⟨⟨Z335,Z5478,Z335,Z335⟩,⟨(R u96 Z1547 96),Z6848,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2301,(R Z7489 u85 85),Z2301,Z2301⟩,Z3355⟩,⟨⟨Z581,Z5934,Z581,Z581⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6983 u89 89),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u48 Z2460 48),Z7609,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3633⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z6354 u85 85),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u119 Z2006 119),(R Z7108 u85 85),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 (R Z2835 u115 115) 119),(R Z7732 u89 89),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩,Z3872⟩,⟨⟨(R u96 Z1247 96),Z6572,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2171,Z7226,Z2171,Z2171⟩,(R u116 Z3080 116),Z4928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z4952,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨Z1307,Z6612,Z1307,Z1307⟩,⟨Z2183,(R Z7231 u85 85),Z2183,Z2183⟩,Z3108⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z5501,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1558 96),Z6856,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2320 u13 13),Z7500,(R Z2320 u13 13),(R Z2320 u13 13)⟩,Z3394⟩,⟨⟨Z595,Z5964,Z595,Z595⟩,⟨Z1822,Z6992,Z1822,Z1822⟩,⟨(R u48 Z2466 48),Z7616,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3642⟩,⟨⟨Z992,Z6365,Z992,Z992⟩,⟨Z2014,(R Z7115 u85 85),Z2014,Z2014⟩,⟨(R (R Z2862 u52 52) u55 55),Z7739,(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩,Z3880⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4984,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1371,Z6723,Z1371,Z1371⟩,⟨Z2210,Z7257,Z2210,Z2210⟩,Z3163⟩,⟨⟨Z400,Z5658,Z400,Z400⟩,⟨(R u96 Z1607 96),Z6898,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2350 48),Z7528,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3451⟩,⟨⟨(R Z695 u13 13),Z6052,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨Z1866,Z7021,Z1866,Z1866⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R Z7645 u85 85),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115)⟩,Z3701⟩,⟨⟨Z1044,Z6418,Z1044,Z1044⟩,⟨(R u48 Z2041 48),Z7135,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2962,Z7788,Z2962,Z2962⟩,Z4746⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z5191,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨(R u32 Z1420 32),(R Z6752 u85 85),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2235,Z7313,Z2235,Z2235⟩,Z3211⟩,⟨⟨(R u66 Z499 66),Z5788,(R u66 Z499 66),(R u66 Z499 66)⟩,⟨(R u96 Z1650 96),Z6924,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2389 112),(R Z7570 u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3495⟩,⟨⟨(R u77 Z765 77),(R Z6128 u89 89),(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1934,Z7054,Z1934,Z1934⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z7668 u85 85),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z3762⟩,⟨⟨(R Z1146 u85 85),(R Z6461 u85 85),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2083,Z7157,Z2083,Z2083⟩,Z2999,Z4779⟩⟩,⟨⟨⟨(R u66 Z291 66),Z5436,(R u66 Z291 66),(R u66 Z291 66)⟩,⟨(R u77 Z1502 77),(R (R Z6818 u85 85) u89 89),(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u112 Z2273 112),Z7354,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3318⟩,⟨⟨Z544,Z5851,Z544,Z544⟩,⟨(R u66 Z1751 66),Z6970,(R u66 Z1751 66),(R u66 Z1751 66)⟩,⟨(R u112 Z2431 112),Z7592,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3589⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z6205,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1972,Z7090,Z1972,Z1972⟩,⟨(R Z2786 u114 114),(R Z7703 u89 89),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3854⟩,⟨⟨(R u32 Z1218 32),Z6536,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2146,Z7212,Z2146,Z2146⟩,Z3037,Z4903⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z4958,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨Z1327,Z6641,Z1327,Z1327⟩,⟨Z2187,(R Z7237 u85 85),Z2187,Z2187⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨Z356,Z5583,Z356,Z356⟩,⟨(R u32 Z1573 32),Z6868,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u77 Z2330 77),(R Z7504 u85 85),(R u77 Z2330 77),(R u77 Z2330 77)⟩,Z3413⟩,⟨⟨Z616,(R Z5984 u85 85),Z616,Z616⟩,⟨(R Z1844 u52 52),Z7000,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2473 112),Z7631,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3654⟩,⟨⟨(R Z1014 u52 52),Z6376,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z2018,(R Z7119 u89 89),Z2018,Z2018⟩,⟨(R u119 (R u116 Z2867 116) 119),Z7746,(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩,Z3884⟩⟩,⟨⟨⟨(R u66 Z179 66),Z5005,(R u66 Z179 66),(R u66 Z179 66)⟩,⟨Z1380,Z6735,Z1380,Z1380⟩,⟨Z2218,Z7263,Z2218,Z2218⟩,Z3184⟩,⟨⟨Z459,Z5678,Z459,Z459⟩,⟨(R u32 Z1636 32),Z6904,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2361 48),Z7534,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3456⟩,⟨⟨(R u77 Z704 77),Z6061,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R (R Z1892 u33 33) u53 53),Z7037,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u116 Z2672 116),(R Z7651 u85 85),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3708⟩,⟨⟨Z1095,Z6432,Z1095,Z1095⟩,⟨(R u48 Z2048 48),Z7140,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7795,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4752⟩⟩,⟨⟨⟨(R u5 Z251 5),Z5312,(R u5 Z251 5),(R u5 Z251 5)⟩,⟨(R u32 Z1432 32),(R Z6768 u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2240,Z7324,Z2240,Z2240⟩,(R Z3236 u55 55)⟩,⟨⟨(R u66 Z503 66),Z5801,(R u66 Z503 66),(R u66 Z503 66)⟩,⟨(R u96 Z1654 96),Z6950,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2403 48),(R Z7576 u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3515⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6140,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1950,Z7059,Z1950,Z1950⟩,⟨Z2749,(R Z7680 u85 85),Z2749,Z2749⟩,Z3823⟩,⟨⟨Z1180,(R Z6465 u85 85),Z1180,Z1180⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7171,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R u51 Z3007 51),Z4792⟩⟩,⟨⟨⟨Z300,Z5440,Z300,Z300⟩,⟨(R u32 Z1521 32),(R Z6822 u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2280 112),Z7367,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3333⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5862,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1765,(R Z6974 u85 85),Z1765,Z1765⟩,⟨(R u112 Z2435 112),Z7597,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3615⟩,⟨⟨(R u66 Z926 66),Z6224,(R u66 Z926 66),(R u66 Z926 66)⟩,⟨Z1976,Z7097,Z1976,Z1976⟩,⟨(R u119 Z2821 119),(R Z7709 u89 89),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3861⟩,⟨⟨(R u96 Z1232 96),Z6552,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2164,Z7217,Z2164,Z2164⟩,(R Z3047 u115 115),Z4920⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z4962,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨Z1353,Z6680,Z1353,Z1353⟩,⟨Z2192,(R Z7241 u89 89),Z2192,Z2192⟩,Z3134⟩,⟨⟨Z365,Z5618,Z365,Z365⟩,⟨(R u32 Z1578 32),Z6888,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u77 Z2337 77),(R Z7510 u85 85),(R u77 Z2337 77),(R u77 Z2337 77)⟩,Z3422⟩,⟨⟨(R u77 (R (R Z665 u69 69) u73 73) 77),Z6020,(R u77 (R (R Z665 u69 69) u73 73) 77),(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,⟨Z1848,Z7006,Z1848,Z1848⟩,⟨(R u112 Z2478 112),(R (R Z7635 u85 85) u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3670⟩,⟨⟨Z1021,Z6392,Z1021,Z1021⟩,⟨(R u119 Z2022 119),(R Z7125 u89 89),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u113 Z2927 113),Z7771,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4734⟩⟩,⟨⟨⟨Z184,Z5056,Z184,Z184⟩,⟨Z1403,Z6739,Z1403,Z1403⟩,⟨Z2226,Z7269,Z2226,Z2226⟩,Z3194⟩,⟨⟨Z478,Z5700,Z478,Z478⟩,⟨(R u32 Z1642 32),Z6909,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2375 112),Z7539,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3463⟩,⟨⟨Z716,Z6081,Z716,Z716⟩,⟨Z1911,(R Z7042 u89 89),Z1911,Z1911⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R Z7657 u85 85),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,Z3719⟩,⟨⟨Z1114,(R (R Z6450 u85 85) u89 89),Z1114,Z1114⟩,⟨(R u112 Z2064 112),Z7145,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2979,Z7801,Z2979,Z2979⟩,Z4769⟩⟩,⟨⟨⟨Z262,Z5414,Z262,Z262⟩,⟨(R u96 Z1446 96),(R Z6806 u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2249 48),(R Z7334 u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z512,Z5813,Z512,Z512⟩,⟨(R u96 Z1658 96),(R Z6960 u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2407 48),(R Z7580 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3553⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6164,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1955,Z7067,Z1955,Z1955⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7688 u89 89),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3829⟩,⟨⟨(R u119 Z1193 119),(R Z6484 u85 85),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R Z2130 u97 97),Z7186,(R Z2130 u97 97),(R Z2130 u97 97)⟩,(R u51 Z3017 51),Z4811⟩⟩,⟨⟨⟨Z310,Z5459,Z310,Z310⟩,⟨(R u32 Z1534 32),(R Z6831 u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2287 112),Z7375,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3341⟩,⟨⟨Z565,Z5870,Z565,Z565⟩,⟨(R u51 Z1782 51),(R Z6980 u85 85),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u48 Z2457 48),Z7604,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3619⟩,⟨⟨Z967,Z6288,Z967,Z967⟩,⟨(R Z1998 u55 55),Z7104,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u119 Z2828 119),(R Z7717 u89 89),(R u119 Z2828 119),(R u119 Z2828 119)⟩,Z3866⟩,⟨⟨(R u96 Z1241 96),Z6569,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2168,Z7222,Z2168,Z2168⟩,Z3075,Z4924⟩⟩⟩,⟨⟨⟨⟨Z159,Z4969,Z159,Z159⟩,⟨(R Z1357 u89 89),Z6713,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2204,Z7248,Z2204,Z2204⟩,Z3153⟩,⟨⟨Z379,Z5636,Z379,Z379⟩,⟨(R u96 Z1603 96),Z6892,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u77 Z2341 77),(R Z7520 u89 89),(R u77 Z2341 77),(R u77 Z2341 77)⟩,Z3433⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),Z6040,(R u77 (R (R Z670 u69 69) u73 73) 77),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,⟨(R u116 Z1856 116),Z7011,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u112 Z2483 112),(R (R Z7641 u85 85) u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3680⟩,⟨⟨(R u116 Z1025 116),(R Z6402 u85 85),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u48 Z2032 48),Z7129,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2942 u89 89),Z7777,(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z4738⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z5137,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨(R Z1408 u89 89),Z6745,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2230,Z7291,Z2230,Z2230⟩,Z3206⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5720,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1646 96),(R Z6920 u85 85),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2385 112),Z7566,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3488⟩,⟨⟨(R Z748 u13 13),Z6104,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R (R Z1923 u69 69) u97 97),Z7046,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u119 (R u113 Z2708 113) 119),(R Z7662 u85 85),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,Z3758⟩,⟨⟨(R Z1142 u85 85),(R Z6456 u85 85),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u112 Z2071 112),Z7151,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2994 u114 114),Z7831,(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4774⟩⟩,⟨⟨⟨(R u66 Z286 66),Z5432,(R u66 Z286 66),(R u66 Z286 66)⟩,⟨Z1466,Z6811,Z1466,Z1466⟩,⟨(R u48 Z2259 48),(R Z7341 u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5834,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6964,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2411 48),(R Z7587 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3560⟩,⟨⟨Z894,(R Z6186 u85 85),Z894,Z894⟩,⟨Z1959,Z7085,Z1959,Z1959⟩,⟨(R Z2781 u114 114),(R Z7697 u89 89),(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3842⟩,⟨⟨(R u32 Z1209 32),(R Z6496 u89 89),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2135 u73 73) u97 97),Z7205,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,Z3028,Z4861⟩⟩,⟨⟨⟨Z336,Z5479,Z336,Z336⟩,⟨(R u96 Z1548 96),Z6851,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2312,Z7492,Z2312,Z2312⟩,Z3359⟩,⟨⟨Z588,Z5955,Z588,Z588⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z6984 u89 89),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2461 48),Z7610,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3635⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z6356 u85 85),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z2007,(R Z7109 u85 85),Z2007,Z2007⟩,⟨(R u119 (R Z2836 u115 115) 119),Z7733,(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩,Z3873⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z6576,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2172,(R (R Z7227 u85 85) u89 89),Z2172,Z2172⟩,(R u116 Z3086 116),Z4929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z4953,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨Z1315,Z6624,Z1315,Z1315⟩,⟨Z2184,(R Z7233 u85 85),Z2184,Z2184⟩,Z3109⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z5505,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1559 96),Z6860,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2326,(R (R Z7501 u85 85) u89 89),Z2326,Z2326⟩,Z3395⟩,⟨⟨Z600,Z5968,Z600,Z600⟩,⟨(R Z1839 u52 52),Z6993,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u48 Z2467 48),Z7617,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3644⟩,⟨⟨Z1001,Z6368,Z1001,Z1001⟩,⟨(R u119 Z2015 119),(R Z7116 u85 85),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R Z2864 u55 55),Z7740,(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5001,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1374,Z6730,Z1374,Z1374⟩,⟨Z2211,Z7258,Z2211,Z2211⟩,Z3164⟩,⟨⟨Z403,Z5661,Z403,Z403⟩,⟨(R u32 Z1628 32),Z6899,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2352 48),Z7529,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3452⟩,⟨⟨Z697,(R Z6053 u85 85),Z697,Z697⟩,⟨Z1871,Z7029,Z1871,Z1871⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z7647 u85 85),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3703⟩,⟨⟨(R u5 Z1045 5),Z6420,(R u5 Z1045 5),(R u5 Z1045 5)⟩,⟨(R u48 Z2044 48),Z7136,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2965,Z7789,Z2965,Z2965⟩,Z4749⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z5192,(R u5 (R u1 Z213 1) 5),(R u5 (R u1 Z213 1) 5)⟩,⟨(R u32 Z1426 32),Z6755,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2236,(R Z7320 u85 85),Z2236,Z2236⟩,(R Z3233 u55 55)⟩,⟨⟨(R u66 Z500 66),Z5798,(R u66 Z500 66),(R u66 Z500 66)⟩,⟨(R u96 Z1651 96),(R Z6947 u85 85),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2390 112),(R Z7571 u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3496⟩,⟨⟨Z775,Z6132,Z775,Z775⟩,⟨Z1943,(R Z7056 u85 85),Z1943,Z1943⟩,⟨(R u113 Z2724 113),(R Z7670 u85 85),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3763⟩,⟨⟨Z1147,(R Z6462 u85 85),Z1147,Z1147⟩,⟨Z2084,Z7164,Z2084,Z2084⟩,(R u51 Z3004 51),Z4780⟩⟩,⟨⟨⟨(R u66 Z292 66),Z5437,(R u66 Z292 66),(R u66 Z292 66)⟩,⟨(R u77 Z1508 77),(R Z6819 u85 85),(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u112 Z2274 112),Z7361,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3326⟩,⟨⟨Z545,Z5852,Z545,Z545⟩,⟨(R u66 Z1753 66),(R (R Z6971 u85 85) u89 89),(R u66 Z1753 66),(R u66 Z1753 66)⟩,⟨(R u112 Z2432 112),Z7594,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3596⟩,⟨⟨Z920,Z6208,Z920,Z920⟩,⟨Z1973,Z7093,Z1973,Z1973⟩,⟨(R u119 Z2815 119),(R Z7704 u89 89),(R u119 Z2815 119),(R u119 Z2815 119)⟩,Z3858⟩,⟨⟨(R u32 Z1219 32),Z6540,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2156,Z7213,Z2156,Z2156⟩,Z3038,Z4904⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z4959,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨Z1333,Z6644,Z1333,Z1333⟩,⟨Z2188,(R Z7238 u89 89),Z2188,Z2188⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨Z357,Z5586,Z357,Z357⟩,⟨(R u32 Z1574 32),Z6884,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2332,(R Z7505 u85 85),Z2332,Z2332⟩,Z3417⟩,⟨⟨Z617,Z5992,Z617,Z617⟩,⟨Z1845,Z7001,Z1845,Z1845⟩,⟨(R u112 Z2474 112),Z7632,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3656⟩,⟨⟨(R Z1015 u52 52),Z6381,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u119 Z2019 119),(R Z7120 u89 89),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 (R u116 Z2872 116) 119),Z7747,(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩,Z3885⟩⟩,⟨⟨⟨(R u66 Z180 66),Z5046,(R u66 Z180 66),(R u66 Z180 66)⟩,⟨Z1385,(R Z6736 u85 85),Z1385,Z1385⟩,⟨Z2219,Z7264,Z2219,Z2219⟩,Z3189⟩,⟨⟨Z471,Z5679,Z471,Z471⟩,⟨(R u32 Z1637 32),(R Z6905 u85 85),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2362 48),Z7536,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3458⟩,⟨⟨(R u77 Z705 77),Z6063,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨Z1899,Z7039,Z1899,Z1899⟩,⟨(R u116 Z2673 116),(R Z7652 u85 85),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3710⟩,⟨⟨Z1101,Z6440,Z1101,Z1101⟩,⟨(R u48 Z2050 48),Z7142,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7796,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4765⟩⟩,⟨⟨⟨(R u5 Z255 5),Z5314,(R u5 Z255 5),(R u5 Z255 5)⟩,⟨(R u96 Z1440 96),Z6793,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2242,Z7330,Z2242,Z2242⟩,(R u119 Z3248 119)⟩,⟨⟨Z504,Z5807,Z504,Z504⟩,⟨(R u96 Z1655 96),Z6951,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2404 48),(R Z7577 u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3517⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6149,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1951,Z7060,Z1951,Z1951⟩,⟨Z2750,(R Z7685 u85 85),Z2750,Z2750⟩,Z3826⟩,⟨⟨(R u119 Z1181 119),(R Z6468 u85 85),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2110,Z7172,Z2110,Z2110⟩,(R u51 Z3008 51),Z4800⟩⟩,⟨⟨⟨(R u5 Z304 5),Z5441,(R u5 Z304 5),(R u5 Z304 5)⟩,⟨(R u32 Z1522 32),(R Z6826 u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2281 112),Z7369,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3335⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5864,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1770,(R Z6975 u85 85),Z1770,Z1770⟩,⟨(R u112 Z2436 112),Z7598,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3616⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R Z6245 u85 85),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1977,Z7098,Z1977,Z1977⟩,⟨(R u119 Z2822 119),(R Z7710 u89 89),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3862⟩,⟨⟨(R u96 Z1235 96),Z6557,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2165,Z7218,Z2165,Z2165⟩,(R Z3049 u115 115),Z4921⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z4963,(R u66 Z87 66),(R u66 Z87 66)⟩,⟨(R Z1354 u89 89),Z6684,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2193,(R Z7245 u89 89),Z2193,Z2193⟩,Z3139⟩,⟨⟨Z366,Z5624,Z366,Z366⟩,⟨(R u96 Z1599 96),(R Z6889 u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2338,(R Z7511 u85 85),Z2338,Z2338⟩,Z3424⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),Z6024,(R u77 (R (R Z666 u69 69) u73 73) 77),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,⟨(R u116 Z1850 116),Z7007,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u112 Z2479 112),(R (R Z7636 u85 85) u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3675⟩,⟨⟨(R u116 Z1022 116),Z6396,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u119 Z2023 119),(R Z7126 u89 89),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u113 Z2930 113),Z7773,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4735⟩⟩,⟨⟨⟨Z185,Z5057,Z185,Z185⟩,⟨Z1404,Z6740,Z1404,Z1404⟩,⟨Z2227,Z7270,Z2227,Z2227⟩,Z3202⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z5704,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1643 96),Z6914,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2376 112),Z7544,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3464⟩,⟨⟨Z723,Z6084,Z723,Z723⟩,⟨(R (R Z1919 u69 69) u97 97),Z7043,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z7658 u85 85),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,Z3733⟩,⟨⟨Z1121,(R (R Z6452 u85 85) u89 89),Z1121,Z1121⟩,⟨(R u112 Z2065 112),Z7147,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2984,Z7802,Z2984,Z2984⟩,Z4770⟩⟩,⟨⟨⟨Z263,Z5417,Z263,Z263⟩,⟨(R u96 Z1450 96),Z6808,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2253 48),(R Z7335 u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z519,Z5814,Z519,Z519⟩,⟨Z1712,Z6961,Z1712,Z1712⟩,⟨(R u48 Z2408 48),(R Z7581 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3555⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6168,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1956,Z7082,Z1956,Z1956⟩,⟨Z2762,(R Z7689 u89 89),Z2762,Z2762⟩,Z3830⟩,⟨⟨(R u119 Z1194 119),(R Z6485 u85 85),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R (R Z2131 u73 73) u97 97),Z7187,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3018,Z4812⟩⟩,⟨⟨⟨(R Z325 u3 3),Z5474,(R Z325 u3 3),(R Z325 u3 3)⟩,⟨(R u32 Z1535 32),Z6840,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2292,Z7376,Z2292,Z2292⟩,Z3351⟩,⟨⟨Z567,Z5871,Z567,Z567⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6981 u85 85),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2458 48),Z7605,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3620⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z6352,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R Z2002 u55 55),Z7105,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 Z2833 119),(R Z7725 u89 89),(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3868⟩,⟨⟨(R u96 Z1244 96),Z6570,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2169,Z7224,Z2169,Z2169⟩,(R Z3077 u52 52),Z4926⟩⟩⟩,⟨⟨⟨⟨Z160,Z4970,Z160,Z160⟩,⟨(R Z1358 u89 89),Z6718,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2205,Z7249,Z2205,Z2205⟩,Z3156⟩,⟨⟨Z380,Z5645,Z380,Z380⟩,⟨(R u96 Z1604 96),Z6893,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2342,Z7522,Z2342,Z2342⟩,Z3434⟩,⟨⟨Z671,Z6045,Z671,Z671⟩,⟨(R u116 Z1858 116),Z7013,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u112 Z2484 112),(R (R Z7642 u85 85) u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3684⟩,⟨⟨(R u116 Z1030 116),(R Z6404 u85 85),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u48 Z2035 48),Z7130,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2946,Z7779,Z2946,Z2946⟩,Z4740⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z5177,(R u5 (R u1 Z200 1) 5),(R u5 (R u1 Z200 1) 5)⟩,⟨(R Z1409 u89 89),Z6746,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2231,(R Z7308 u85 85),Z2231,Z2231⟩,Z3207⟩,⟨⟨(R u66 Z496 66),Z5723,(R u66 Z496 66),(R u66 Z496 66)⟩,⟨(R u96 Z1647 96),(R Z6921 u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2386 112),(R (R Z7567 u85 85) u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3489⟩,⟨⟨Z749,Z6116,Z749,Z749⟩,⟨Z1924,Z7050,Z1924,Z1924⟩,⟨(R u113 Z2712 113),(R Z7664 u85 85),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3759⟩,⟨⟨(R Z1143 u85 85),(R Z6457 u85 85),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u112 Z2073 112),Z7153,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R Z2996 u114 114),Z4775⟩⟩,⟨⟨⟨Z288,Z5433,Z288,Z288⟩,⟨Z1479,Z6813,Z1479,Z1479⟩,⟨(R u48 Z2260 48),(R Z7342 u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5837,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6966,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2428 112),Z7588,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3561⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z6188 u85 85),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1960,Z7086,Z1960,Z1960⟩,⟨(R Z2782 u114 114),(R Z7698 u89 89),(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3847⟩,⟨⟨(R u32 Z1210 32),(R Z6508 u89 89),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2136,Z7206,Z2136,Z2136⟩,Z3029,Z4876⟩⟩,⟨⟨⟨Z346,Z5480,Z346,Z346⟩,⟨(R u96 Z1549 96),Z6853,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2317 u13 13),Z7493,(R Z2317 u13 13),(R Z2317 u13 13)⟩,Z3382⟩,⟨⟨Z590,Z5956,Z590,Z590⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z6985 u89 89),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2462 48),Z7611,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3637⟩,⟨⟨Z989,(R Z6357 u89 89),Z989,Z989⟩,⟨(R u119 Z2009 119),(R Z7110 u85 85),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 (R Z2838 u115 115) 119),Z7734,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩,Z3874⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6584,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2176,(R Z7228 u85 85),Z2176,Z2176⟩,(R u116 Z3092 116),Z4930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z4956,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨Z1316,Z6633,Z1316,Z1316⟩,⟨Z2185,(R Z7235 u85 85),Z2185,Z2185⟩,Z3115⟩,⟨⟨Z353,Z5507,Z353,Z353⟩,⟨(R u96 Z1560 96),Z6861,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u77 Z2328 77),(R Z7502 u85 85),(R u77 Z2328 77),(R u77 Z2328 77)⟩,Z3399⟩,⟨⟨Z612,(R Z5981 u85 85),Z612,Z612⟩,⟨Z1840,Z6994,Z1840,Z1840⟩,⟨(R u48 Z2471 48),Z7624,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3649⟩,⟨⟨Z1003,Z6372,Z1003,Z1003⟩,⟨Z2016,(R Z7117 u85 85),Z2016,Z2016⟩,⟨(R (R Z2865 u52 52) u55 55),Z7741,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩,Z3882⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5002,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1375,Z6731,Z1375,Z1375⟩,⟨Z2214,Z7260,Z2214,Z2214⟩,Z3181⟩,⟨⟨Z404,Z5662,Z404,Z404⟩,⟨(R u32 Z1629 32),Z6900,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2359 48),Z7531,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3454⟩,⟨⟨(R u77 Z702 77),(R Z6056 u85 85),(R u77 Z702 77),(R u77 Z702 77)⟩,⟨Z1873,Z7034,Z1873,Z1873⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z7649 u85 85),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3704⟩,⟨⟨(R u5 Z1050 5),Z6424,(R u5 Z1050 5),(R u5 Z1050 5)⟩,⟨(R u48 Z2045 48),Z7137,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7790,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z4750⟩⟩,⟨⟨⟨Z247,Z5209,Z247,Z247⟩,⟨(R u32 Z1430 32),Z6756,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2237,Z7322,Z2237,Z2237⟩,Z3234⟩,⟨⟨Z501,Z5799,Z501,Z501⟩,⟨(R u96 Z1652 96),(R Z6948 u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2401,(R Z7573 u85 85),Z2401,Z2401⟩,Z3509⟩,⟨⟨Z777,Z6136,Z777,Z777⟩,⟨Z1946,(R Z7057 u89 89),Z1946,Z1946⟩,⟨Z2734,(R Z7671 u85 85),Z2734,Z2734⟩,Z3764⟩,⟨⟨Z1148,(R Z6463 u85 85),Z1148,Z1148⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7165,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3005,Z4782⟩⟩,⟨⟨⟨Z293,Z5438,Z293,Z293⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6820 u85 85),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2275 112),Z7362,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3328⟩,⟨⟨Z548,Z5859,Z548,Z548⟩,⟨(R u66 Z1756 66),(R Z6972 u85 85),(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨(R u112 Z2433 112),Z7595,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3613⟩,⟨⟨(R u66 Z921 66),Z6216,(R u66 Z921 66),(R u66 Z921 66)⟩,⟨Z1974,(R Z7095 u85 85),Z1974,Z1974⟩,⟨(R u119 Z2816 119),(R Z7705 u89 89),(R u119 Z2816 119),(R u119 Z2816 119)⟩,Z3859⟩,⟨⟨(R u32 Z1221 32),Z6541,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2158,(R Z7215 u85 85),Z2158,Z2158⟩,Z3044,Z4906⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z4960,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨Z1349,Z6648,Z1349,Z1349⟩,⟨Z2189,(R Z7239 u89 89),Z2189,Z2189⟩,Z3132⟩,⟨⟨Z359,Z5597,Z359,Z359⟩,⟨(R u32 Z1575 32),Z6885,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u77 Z2334 77),(R Z7507 u85 85),(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3418⟩,⟨⟨(R u77 Z647 77),Z6004,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨Z1846,Z7002,Z1846,Z1846⟩,⟨(R u112 Z2475 112),(R (R Z7633 u85 85) u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3660⟩,⟨⟨Z1017,Z6384,Z1017,Z1017⟩,⟨(R u119 Z2020 119),(R Z7121 u89 89),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u113 Z2921 113),Z7753,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3886⟩⟩,⟨⟨⟨(R u66 Z181 66),Z5053,(R u66 Z181 66),(R u66 Z181 66)⟩,⟨Z1394,(R Z6737 u89 89),Z1394,Z1394⟩,⟨Z2223,Z7265,Z2223,Z2223⟩,Z3191⟩,⟨⟨Z472,Z5692,Z472,Z472⟩,⟨(R u32 Z1639 32),(R Z6906 u89 89),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2363 48),Z7537,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3460⟩,⟨⟨(R u77 Z706 77),Z6072,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨Z1900,Z7040,Z1900,Z1900⟩,⟨(R u116 Z2674 116),(R Z7653 u85 85),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3712⟩,⟨⟨Z1102,Z6448,Z1102,Z1102⟩,⟨(R u112 Z2058 112),Z7143,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2973,Z7798,Z2973,Z2973⟩,Z4767⟩⟩,⟨⟨⟨(R u5 Z257 5),Z5345,(R u5 Z257 5),(R u5 Z257 5)⟩,⟨(R u96 Z1444 96),(R Z6794 u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2247 48),(R (R Z7332 u85 85) u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3260⟩,⟨⟨(R u66 Z505 66),Z5809,(R u66 Z505 66),(R u66 Z505 66)⟩,⟨(R u96 Z1656 96),Z6956,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2405 48),(R Z7578 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3521⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6152,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1953,Z7063,Z1953,Z1953⟩,⟨Z2754,(R Z7686 u85 85),Z2754,Z2754⟩,Z3827⟩,⟨⟨Z1191,(R Z6476 u85 85),Z1191,Z1191⟩,⟨Z2115,(R Z7176 u85 85),Z2115,Z2115⟩,Z3009,Z4806⟩⟩,⟨⟨⟨Z308,Z5442,Z308,Z308⟩,⟨(R u32 Z1532 32),(R Z6827 u85 85),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2285 112),Z7370,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3337⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5865,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u51 Z1771 51),(R Z6977 u85 85),(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u112 Z2437 112),Z7600,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3617⟩,⟨⟨Z936,(R Z6248 u85 85),Z936,Z936⟩,⟨Z1988,Z7099,Z1988,Z1988⟩,⟨(R u119 Z2823 119),(R Z7713 u89 89),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3863⟩,⟨⟨(R u96 Z1236 96),Z6560,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2166,Z7219,Z2166,Z2166⟩,(R Z3050 u115 115),Z4922⟩⟩⟩,⟨⟨⟨⟨Z141,Z4964,Z141,Z141⟩,⟨(R Z1355 u89 89),Z6688,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2202,(R Z7246 u89 89),Z2202,Z2202⟩,Z3141⟩,⟨⟨Z377,Z5634,Z377,Z377⟩,⟨(R u96 Z1600 96),(R Z6890 u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u77 Z2339 77),(R Z7513 u89 89),(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3427⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z6032,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨(R u116 Z1852 116),Z7008,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u112 Z2481 112),(R (R Z7638 u85 85) u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3677⟩,⟨⟨Z1023,Z6397,Z1023,Z1023⟩,⟨Z2025,(R Z7127 u89 89),Z2025,Z2025⟩,⟨(R u113 Z2933 113),Z7774,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4736⟩⟩,⟨⟨⟨Z186,Z5089,Z186,Z186⟩,⟨Z1406,Z6741,Z1406,Z1406⟩,⟨Z2228,Z7271,Z2228,Z2228⟩,Z3203⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5706,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1644 96),Z6915,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2377 112),Z7545,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3465⟩,⟨⟨Z724,Z6092,Z724,Z724⟩,⟨(R (R Z1920 u69 69) u97 97),Z7044,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z7659 u85 85),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,Z3735⟩,⟨⟨Z1134,(R Z6453 u85 85),Z1134,Z1134⟩,⟨(R u112 Z2067 112),Z7149,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2988,Z7816,Z2988,Z2988⟩,Z4771⟩⟩,⟨⟨⟨Z267,Z5418,Z267,Z267⟩,⟨(R u96 Z1456 96),Z6809,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2254 48),(R Z7336 u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z522,Z5815,Z522,Z522⟩,⟨Z1723,Z6962,Z1723,Z1723⟩,⟨(R u48 Z2409 48),(R Z7585 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3557⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6177,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1957,(R Z7083 u85 85),Z1957,Z1957⟩,⟨Z2768,(R Z7690 u89 89),Z2768,Z2768⟩,Z3831⟩,⟨⟨(R Z1195 u85 85),(R Z6488 u85 85),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2133 u73 73) u97 97),Z7202,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,(R u51 Z3019 51),Z4831⟩⟩,⟨⟨⟨Z334,Z5476,Z334,Z334⟩,⟨(R u96 Z1546 96),Z6847,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2295,Z7382,Z2295,Z2295⟩,Z3352⟩,⟨⟨Z580,Z5872,Z580,Z580⟩,⟨Z1796,(R Z6982 u89 89),Z1796,Z1796⟩,⟨(R u48 Z2459 48),Z7607,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3632⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z6353 u85 85),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z2004,(R (R Z7107 u85 85) u89 89),Z2004,Z2004⟩,⟨(R u119 (R Z2834 u115 115) 119),(R Z7730 u89 89),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩,Z3869⟩,⟨⟨(R u96 Z1245 96),Z6571,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2170,Z7225,Z2170,Z2170⟩,(R Z3078 u52 52),Z4927⟩⟩⟩,⟨⟨⟨⟨Z161,Z4972,Z161,Z161⟩,⟨Z1359,(R Z6719 u85 85),Z1359,Z1359⟩,⟨Z2208,Z7255,Z2208,Z2208⟩,Z3157⟩,⟨⟨Z383,Z5649,Z383,Z383⟩,⟨(R u96 Z1605 96),Z6894,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2348,Z7523,Z2348,Z2348⟩,Z3436⟩,⟨⟨(R Z692 u13 13),Z6046,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R u116 Z1860 116),Z7014,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u112 Z2487 112),(R Z7643 u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3697⟩,⟨⟨(R u116 Z1031 116),(R Z6408 u89 89),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u48 Z2038 48),Z7132,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2958,Z7780,Z2958,Z2958⟩,Z4744⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z5182,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨Z1411,Z6747,Z1411,Z1411⟩,⟨Z2232,Z7311,Z2232,Z2232⟩,Z3208⟩,⟨⟨Z497,Z5749,Z497,Z497⟩,⟨(R u96 Z1648 96),Z6922,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2387 112),(R Z7568 u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3491⟩,⟨⟨(R u77 Z761 77),(R Z6121 u85 85),(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1930,Z7051,Z1930,Z1930⟩,⟨(R u113 Z2713 113),(R Z7665 u85 85),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3760⟩,⟨⟨(R Z1144 u85 85),(R Z6458 u85 85),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u112 Z2074 112),Z7155,(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R Z2997 u114 114),Z4777⟩⟩,⟨⟨⟨Z289,Z5434,Z289,Z289⟩,⟨Z1484,Z6815,Z1484,Z1484⟩,⟨(R u48 Z2261 48),(R Z7345 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5845,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6968,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2429 112),Z7589,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3566⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z6193,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1969,Z7087,Z1969,Z1969⟩,⟨(R Z2783 u114 114),(R Z7700 u89 89),(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3848⟩,⟨⟨(R u32 Z1212 32),(R Z6516 u89 89),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2144,Z7207,Z2144,Z2144⟩,Z3031,Z4883⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5493,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1556 96),Z6854,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2318 u13 13),Z7498,(R Z2318 u13 13),(R Z2318 u13 13)⟩,Z3392⟩,⟨⟨Z591,Z5960,Z591,Z591⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6989 u89 89),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2464 48),Z7613,(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3639⟩,⟨⟨Z990,Z6361,Z990,Z990⟩,⟨Z2010,(R Z7111 u85 85),Z2010,Z2010⟩,⟨Z2840,Z7736,Z2840,Z2840⟩,Z3875⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6592,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2179,(R Z7229 u85 85),Z2179,Z2179⟩,Z3101,Z4931⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25935 ok25935)
