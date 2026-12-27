import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s38188 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 3522881) (lf 7305793448880598712356) (lf 2113542)) (node (lf 1062952877965025444) (lf 7600977387255553949740) (lf 129756465823826) (lf 1062952877965025444)) (node (lf 1486237360290627659) (lf 1157559255659610148) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 909351) (lf 82472901722126) (lf 909351) (lf 909351))) (node (node (lf 113260302041231) (lf 3219847) (lf 108862791794726) (lf 113260302041231)) (node (lf 101716973740197) (lf 7822347327737772490804) (lf 101716973740197) (lf 101716973740197)) (node (lf 16174948559) (lf 1062957275004371012) (lf 16174948559) (lf 16174948559)) (node (lf 66528305913909) (lf 1098956382189502478) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 84122774184073) (lf 9372062961325334003728) (lf 129753781469226) (lf 84122774184073)) (node (lf 1531963) (lf 9372062995410194464846) (lf 1531963) (lf 1531963)) (node (lf 135804653068499) (lf 6124958618387998687240) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204578660539) (lf 111060607123476) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 3154452519) (lf 7527055294175667142684) (lf 9224281871739832057924) (lf 3154452519)) (node (lf 1564857) (lf 88520216395790) (lf 1564857) (lf 1564857)) (node (lf 14832853205) (lf 765686710825992200) (lf 14832853205) (lf 14832853205)) (node (lf 3326221) (lf 7748515298953851863062) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4764917767) (lf 3244363) (lf 9224263839749136498724) (lf 4764917767)) (node (lf 105015105872015) (lf 9372026947921477763116) (lf 16509747310) (lf 105015105872015)) (node (lf 59928551710789) (lf 1157559255793827878) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792233005) (lf 9224110705267177717774) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 936845490254913672) (lf 6641512492847125954576) (lf 9224317884044176670758) (lf 936845490254913672)) (node (lf 9002857884217955877012) (lf 9298140897932261146678) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 133605092925651) (lf 17248600134) (lf 133605092925651) (lf 133605092925651)) (node (lf 9298276040562678857908) (lf 90169885884436) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14631256220) (lf 7526983234382605828120) (lf 107764085456946) (lf 14631256220)) (node (lf 12550824107) (lf 9298276037806919712880) (lf 12550824107) (lf 12550824107)) (node (lf 8120901717) (lf 7453151213295266594824) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792886373586534460) (lf 1062930883302752276) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10920724719606218129416) (lf 9371900838335818137628) (lf 1098986069003452484) (lf 10920724719606218129416)) (node (lf 46734412161093) (lf 882794047583322132) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376054815) (lf 9002893888271801679880) (lf 6376054815) (lf 6376054815)) (node (lf 3424537) (lf 909809595483504662) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13490069641) (lf 3391835) (lf 134151425392676) (lf 13490069641)) (node (lf 11879702697) (lf 9297996778346138517550) (lf 11879702697) (lf 11879702697)) (node (lf 1062963875027697860) (lf 1157554858015686698) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 9298226494919463764140) (lf 93468018163726) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14295474325) (lf 7895909104260166680592) (lf 8707664936990316838954) (lf 14295474325)) (node (lf 105015642841255) (lf 9150666026733141884986) (lf 105015642841255) (lf 105015642841255)) (node (lf 121510330785989) (lf 1157562556744679498) (lf 121510330785989) (lf 121510330785989)) (node (lf 140204310192311) (lf 7453250299084138692628) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12819095703) (lf 9371729699350954491928) (lf 909824988646293554) (lf 12819095703)) (node (lf 12685107357) (lf 882794046778015752) (lf 12685107357) (lf 12685107357)) (node (lf 52232909905995) (lf 9224047651573859532808) (lf 52232909905995) (lf 52232909905995)) (node (lf 1153061709118423230) (lf 90170020102166) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 163831125213227) (lf 7600977379558972555294) (lf 129755660517446) (lf 163831125213227)) (node (lf 43435608825863) (lf 765700457405693974) (lf 43435608825863) (lf 43435608825863)) (node (lf 761937) (lf 9076707886164538376200) (lf 761937) (lf 761937)) (node (lf 3326245) (lf 1125982378402889750) (lf 3326245) (lf 3326245)))) (node (node (node (lf 147339658756124) (lf 3441009) (lf 765703203500408870) (lf 147339658756124)) (node (lf 133602945179827) (lf 9298140893534214635566) (lf 133602945179827) (lf 133602945179827)) (node (lf 122609439662223) (lf 11946696754) (lf 122609439662223) (lf 122609439662223)) (node (lf 140753663295664) (lf 9224254820455253835790) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 10256777044239291965446) (lf 7527055287578597376016) (lf 8707755008982864412714) (lf 10256777044239291965446)) (node (lf 3825639465) (lf 9150539935839179931724) (lf 3825639465) (lf 3825639465)) (node (lf 48934106587159) (lf 17248993398) (lf 48934106587159) (lf 48934106587159)) (node (lf 9445854497302812229816) (lf 7305793440084505690132) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1315079681447624741) (lf 9372062965723380514840) (lf 1107983372787761202) (lf 1315079681447624741)) (node (lf 12819325111) (lf 725162012908371982) (lf 12819325111) (lf 12819325111)) (node (lf 14967070923) (lf 7305658325498614562824) (lf 14967070923) (lf 14967070923)) (node (lf 3260675) (lf 93468555034646) (lf 3260675) (lf 3260675))) (node (node (lf 7315234859) (lf 9372080988917983051816) (lf 9002956974950468698186) (lf 7315234859)) (node (lf 12101460473106039095304) (lf 1157562553255018518) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 2105553) (lf 1107960283043577864) (lf 2105553) (lf 2105553)) (node (lf 3227955) (lf 7305676355290286866468) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1351829) (lf 3260741) (lf 8707745998485074772004) (lf 1351829)) (node (lf 25841409253391) (lf 9150503889449974857772) (lf 137453047332946) (lf 25841409253391)) (node (lf 120410416455883) (lf 801732003941990438) (lf 120410416455883) (lf 120410416455883)) (node (lf 1612353545167224870) (lf 6125057700878335901710) (lf 1612353545167224870) (lf 1612353545167224870))) (node (node (lf 1187857) (lf 3342715) (lf 9224263840848648126502) (lf 1187857)) (node (lf 103915996995733) (lf 9372026952319524274228) (lf 103915996995733) (lf 103915996995733)) (node (lf 14027432081) (lf 1098986072023400516) (lf 14027432081) (lf 14027432081)) (node (lf 1675407238955171892) (lf 6272568606372032331796) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 6789122479188201341064) (lf 6346382606463792283672) (lf 137450362978346) (lf 6789122479188201341064)) (node (lf 103916399648939) (lf 9372026969911710318676) (lf 103916399648939) (lf 103916399648939)) (node (lf 135804653068487) (lf 7305550239107557474312) (lf 135804653068487) (lf 135804653068487)) (node (lf 9372081034555501134010) (lf 9076707892761608142868) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 3154436103) (lf 7822230220953321111580) (lf 9002956971651933814852) (lf 3154436103)) (node (lf 1548473) (lf 1107974028549603342) (lf 1548473) (lf 1548473)) (node (lf 14832804045) (lf 7231925392399170682888) (lf 14832804045) (lf 14832804045)) (node (lf 3408145) (lf 9002893895968383074326) (lf 3408145) (lf 3408145)))) (node (node (node (lf 22541129293831) (lf 3359055) (lf 909817292064899108) (lf 22541129293831)) (node (lf 855780697969082510) (lf 7822230230848925761582) (lf 137455463252086) (lf 855780697969082510)) (node (lf 6241755205) (lf 1157562554328760358) (lf 6241755205) (lf 6241755205)) (node (lf 132507057873069) (lf 7453232281387094294542) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 46732801155093) (lf 7822104113566684741648) (lf 135251071254566) (lf 46732801155093)) (node (lf 31339772796951) (lf 8043681238323460374586) (lf 31339772796951) (lf 31339772796951)) (node (lf 133055538430163) (lf 1157560357452955718) (lf 133055538430163) (lf 133055538430163)) (node (lf 69827109511223) (lf 9224110708565712601108) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10478164998020239958036) (lf 6715371531134182948888) (lf 9224254840246463135794) (lf 10478164998020239958036)) (node (lf 9224227824150620029098) (lf 88520216551438) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14564384981) (lf 9076464691784659927048) (lf 14564384981) (lf 14564384981)) (node (lf 139105067180253) (lf 1107966880113344532) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 97318121824393) (lf 9372062967922403770396) (lf 7748542346939895201862) (lf 97318121824393)) (node (lf 178126521434181) (lf 945844442366623764) (lf 178126521434181) (lf 178126521434181)) (node (lf 14967070927) (lf 7748524298456525225992) (lf 14967070927) (lf 14967070927)) (node (lf 3391773) (lf 115458787917846) (lf 3391773) (lf 3391773)))) (node (node (node (lf 92919001391241) (lf 3408225) (lf 9076861023945032040484) (lf 92919001391241)) (node (lf 11879686289) (lf 8043708253324154880046) (lf 11879686289) (lf 11879686289)) (node (lf 1695823) (lf 1157559256062263338) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 7231925395697705566222) (lf 7584210991) (lf 7584210991))) (node (node (lf 1237015) (lf 7526983229984559317008) (lf 7305793452179133595690) (lf 1237015)) (node (lf 135801968418967) (lf 8855365006862502707272) (lf 135801968418967) (lf 135801968418967)) (node (lf 117112149942421) (lf 1157554860700041298) (lf 117112149942421) (lf 117112149942421)) (node (lf 1144050661371592886) (lf 9002776801278559600660) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 8191210140627843072142) (lf 9371765728147973521432) (lf 8707809056576439468082) (lf 8191210140627843072142)) (node (lf 16980091061) (lf 945844441561317384) (lf 16980091061) (lf 16980091061)) (node (lf 12765696389844770185290) (lf 7231862342004387381256) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 1056893) (lf 9224110709665224228886) (lf 1056893) (lf 1056893))) (node (node (lf 129205167038635) (lf 9371900839435329765406) (lf 137452242026566) (lf 129205167038635)) (node (lf 12027664488512367419398) (lf 1157532866440626198) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1827037) (lf 945830695921139720) (lf 1827037) (lf 1827037)) (node (lf 3408169) (lf 6567788577942053109796) (lf 3408169) (lf 3408169)))) (node (node (node (lf 43432789811215) (lf 3539313) (lf 7748434242956652068902) (lf 43432789811215)) (node (lf 133053122248883) (lf 9372026949020989390894) (lf 133053122248883) (lf 133053122248883)) (node (lf 999913480378728590) (lf 141299190448178) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 16443662547) (lf 8707754993589701623822) (lf 16443662547) (lf 16443662547))) (node (node (lf 118209782210711) (lf 9371729694952907980816) (lf 7748542331546732412970) (lf 118209782210711)) (node (lf 8120639513) (lf 9298140910026889052236) (lf 8120639513) (lf 8120639513)) (node (lf 47834326425623) (lf 1157559260491448428) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827377979483) (lf 8707745989688981749780) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 99517413531813) (lf 7526983236581629083676) (lf 108864805060676) (lf 99517413531813)) (node (lf 12819292335) (lf 747686058359308302) (lf 12819292335) (lf 12819292335)) (node (lf 16846119123) (lf 8707610875103090622472) (lf 16846119123) (lf 16846119123)) (node (lf 3350935) (lf 9076563778673043652630) (lf 3350935) (lf 3350935))) (node (node (lf 97318390292645) (lf 8855220876281263800364) (lf 13556891722) (lf 97318390292645)) (node (lf 110514274869385) (lf 1157516374705487908) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990885) (lf 7305577264003856629774) (lf 1990885) (lf 1990885)) (node (lf 3391797) (lf 765702103988781092) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1006706695) (lf 3375433) (lf 9224254832549881741348) (lf 1006706695)) (node (lf 61026049777679) (lf 9371873825534146887724) (lf 1108000964973805650) (lf 61026049777679)) (node (lf 1053962173398221003) (lf 891803996489564198) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16846250187) (lf 7305649321597894688782) (lf 16846250187) (lf 16846250187))) (node (node (lf 5435957257) (lf 3506557) (lf 9002920926362240368678) (lf 5435957257)) (node (lf 134702322573461) (lf 9297996782744185028662) (lf 134702322573461) (lf 134702322573461)) (node (lf 8855378520966094717072) (lf 909835981346619425) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 139104664461525) (lf 675621315348185108) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7969822190145161560200) (lf 7822122132363240767512) (lf 1098971775352291370) (lf 7969822190145161560200)) (node (lf 138001394393259) (lf 9371927891819419615318) (lf 138001394393259) (lf 138001394393259)) (node (lf 8191327264458147414166) (lf 9002650693891923230728) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9372076526007534436538) (lf 945837292990906388) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 100067236446375) (lf 9371846795140289593372) (lf 13154238532) (lf 100067236446375)) (node (lf 1515697) (lf 738678859507204116) (lf 1515697) (lf 1515697)) (node (lf 14832738461) (lf 97865662087176) (lf 14832738461) (lf 14832738461)) (node (lf 3227925) (lf 108861718052886) (lf 3227925) (lf 3227925)))) (node (node (node (lf 40133852274697) (lf 3277139) (lf 115459727441956) (lf 40133852274697)) (node (lf 3288719377) (lf 7600878309163263246382) (lf 1108019656671527022) (lf 3288719377)) (node (lf 130306155323595) (lf 1157532867782803498) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127590605) (lf 9002758783581515202574) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1243039680132513813) (lf 9297843639466133225488) (lf 1107976775717994534) (lf 1243039680132513813)) (node (lf 65424633258007) (lf 8855364999165921312826) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327135158341) (lf 17248632906) (lf 64327135158341) (lf 64327135158341)) (node (lf 8523800663) (lf 7748380189865518874644) (lf 8523800663) (lf 8523800663))) (node (node (lf 990895282853224596) (lf 7379472332187444281368) (lf 8707755013380910923826) (lf 990895282853224596)) (node (lf 8389107771) (lf 725157614459142152) (lf 8389107771) (lf 8389107771)) (node (lf 14564368585) (lf 6272568599774962565128) (lf 14564368585) (lf 14564368585)) (node (lf 9445872513900345000124) (lf 9224480003735157653524) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 792726454291169416) (lf 7895963155152276619294) (lf 9002920943954426413126) (lf 792726454291169416)) (node (lf 13758963909) (lf 1157554856539291668) (lf 13758963909) (lf 13758963909)) (node (lf 17114587351) (lf 9002902895471056437256) (lf 17114587351) (lf 17114587351)) (node (lf 3359007) (lf 9224317875248083648534) (lf 3359007) (lf 3359007)))) (node (node (node (lf 900812294652559497) (lf 3359079) (lf 1125990074984284196) (lf 900812294652559497)) (node (lf 16174686353) (lf 8043735274921919152174) (lf 16174686353) (lf 16174686353)) (node (lf 61028197523471) (lf 1157562554597195818) (lf 61028197523471) (lf 61028197523471)) (node (lf 8523735119) (lf 9224173755661961019406) (lf 8523735119) (lf 8523735119))) (node (node (lf 30238247673863) (lf 9371702673355143708688) (lf 8707746001783609655338) (lf 30238247673863)) (node (lf 7010591510958326464662) (lf 9298140907827865796680) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470204565) (lf 1157559258746617938) (lf 134704470204565) (lf 134704470204565)) (node (lf 13872528070710259515480) (lf 7305712375291212873748) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 270361) (lf 9298077831044803428376) (lf 9224317890641246437426) (lf 270361)) (node (lf 4228341815) (lf 1157554855733985288) (lf 4228341815) (lf 4228341815)) (node (lf 14832853203) (lf 8707601867903835865096) (lf 14832853203) (lf 14832853203)) (node (lf 2105597) (lf 91269531746326) (lf 2105597) (lf 2105597))) (node (node (lf 128654538801323) (lf 7527046293573482151976) (lf 1107994367904038982) (lf 128654538801323)) (node (lf 14362935495) (lf 10805755926) (lf 14362935495) (lf 14362935495)) (node (lf 1826977) (lf 9127706632) (lf 1826977) (lf 1826977)) (node (lf 3162411) (lf 91270471270436) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9961593097067841052678) (lf 3342709) (lf 7453367402570055188518) (lf 9961593097067841052678)) (node (lf 31339638579237) (lf 9371783757939645825076) (lf 31339638579237) (lf 31339638579237)) (node (lf 7583965263) (lf 1157560356110778418) (lf 7583965263) (lf 7583965263)) (node (lf 16577880243) (lf 8707809036785230168078) (lf 16577880243) (lf 16577880243))) (node (node (lf 117659959279767) (lf 9371765723749927010320) (lf 9002920928561263624234) (lf 117659959279767)) (node (lf 16711622839) (lf 9298276018015710412876) (lf 16711622839) (lf 16711622839)) (node (lf 103367511432038939215052822) (lf 135250735710318) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1702429936701104186) (lf 9224254823753788719124) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 15369314469) (lf 6420241642551826022428) (lf 9076689904751377694788) (lf 15369314469)) (node (lf 17114325167) (lf 801729253887852558) (lf 17114325167) (lf 17114325167)) (node (lf 6241869909) (lf 9224119709167897591816) (lf 6241869909) (lf 6241869909)) (node (lf 3514795) (lf 7453286328980669349910) (lf 3514795) (lf 3514795))) (node (node (lf 130304812884139) (lf 7896017206044386557996) (lf 1062960570116702282) (lf 130304812884139)) (node (lf 7969930299079227113608) (lf 891802896977936420) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676933) (lf 6051207674188580175886) (lf 15906676933) (lf 15906676933)) (node (lf 3359035) (lf 7305712384087305895972) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1543626759) (lf 3490121) (lf 8707755005684329529380) (lf 1543626759)) (node (lf 97318524477583) (lf 8855419034664868462636) (lf 134156257230956) (lf 97318524477583)) (node (lf 128657491869899) (lf 11141390374) (lf 128657491869899) (lf 128657491869899)) (node (lf 1941613) (lf 8707601871202370748430) (lf 1941613) (lf 1941613))) (node (node (lf 792721505079378056) (lf 5829855753602429288464) (lf 8707809049979369701414) (lf 792721505079378056)) (node (lf 6936804533563976614036) (lf 9150503894947532996662) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 185823237144659) (lf 1157540566243360838) (lf 185823237144659) (lf 185823237144659)) (node (lf 9298276040563618513076) (lf 6567779561946705330196) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14698373279) (lf 9371648634557661675544) (lf 9224480015829785559082) (lf 14698373279)) (node (lf 138001528610995) (lf 9372081014206750490710) (lf 138001528610995) (lf 138001528610995)) (node (lf 9076798001593970114710) (lf 6272559592575707807752) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732019261) (lf 9933013012) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1384489) (lf 8855355975473992138780) (lf 1062957271581818948) (lf 1384489)) (node (lf 2105521) (lf 765700457271476244) (lf 2105521) (lf 2105521)) (node (lf 8523604059) (lf 7305793433487435923464) (lf 8523604059) (lf 8523604059)) (node (lf 3211543) (lf 9224263832052555104278) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9740205152083120300038) (lf 3424597) (lf 9076743930354720194596) (lf 9740205152083120300038)) (node (lf 3288670225) (lf 9297978763947629002798) (lf 3288670225) (lf 3288670225)) (node (lf 130306155323589) (lf 945849391041364010) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298240007368016167116) (lf 7231889366900686536718) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12147957909) (lf 6420169578360718196752) (lf 7305712387385840779306) (lf 12147957909)) (node (lf 101717107957911) (lf 8043744288718243676218) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726248130400632900) (lf 1098989370558283850) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905775538359) (lf 9002758786880050085908) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10551960982613844549654) (lf 8043555118842196099096) (lf 9224263847445717893170) (lf 10551960982613844549654)) (node (lf 8389107757) (lf 747686057956655112) (lf 8389107757) (lf 8389107757)) (node (lf 16711884953) (lf 7453160220494521352200) (lf 16711884953) (lf 16711884953)) (node (lf 69827243729007) (lf 7231862349700968775702) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1400875) (lf 8855220868584682405918) (lf 8707809067571555745862) (lf 1400875)) (node (lf 15369609413) (lf 1107974028952256532) (lf 15369609413) (lf 15369609413)) (node (lf 17114587295) (lf 111059801817096) (lf 17114587295) (lf 17114587295)) (node (lf 3178789) (lf 135249997512726) (lf 3178789) (lf 3178789)))) (node (node (node (lf 5167751197) (lf 3342701) (lf 7453250308979743342630) (lf 5167751197)) (node (lf 168228903354419) (lf 9371900848231422787630) (lf 168228903354419) (lf 168228903354419)) (node (lf 114912858267791) (lf 909824992068845618) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577380161132323012656) (lf 107761669537806) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 47832447049751) (lf 7822194185559232315408) (lf 9224254835848416624682) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 9372081006510169096264) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9002984002601856041108) (lf 17248911468) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13872528070710125068344) (lf 801722104914788372) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 1319065) (lf 9150548914451132366872) (lf 135251876560946) (lf 1319065)) (node (lf 4228309039) (lf 1107974028146950152) (lf 4228309039) (lf 4228309039)) (node (lf 122610245066955) (lf 9224110701968642834440) (lf 122610245066955) (lf 122610245066955)) (node (lf 3187075) (lf 7231889371298733047830) (lf 3187075) (lf 3187075))) (node (node (lf 3288703019) (lf 9371765736944066543656) (lf 9224480031222948347974) (lf 3288703019)) (node (lf 40136939708425) (lf 1157559254720086038) (lf 40136939708425) (lf 40136939708425)) (node (lf 1810593) (lf 1062924286232985608) (lf 1810593) (lf 1810593)) (node (lf 3326251) (lf 9076545771971115532324) (lf 3326251) (lf 3326251)))) (node (node (node (lf 113810124972175) (lf 3449251) (lf 9002893904764476096550) (lf 113810124972175)) (node (lf 64324987412517) (lf 7822338320538517733428) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436416017) (lf 945863684692525124) (lf 5436416017) (lf 5436416017)) (node (lf 9224480056519836713138) (lf 9530359822) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 48929945346069) (lf 9298077826646756917264) (lf 8707809052178392956970) (lf 48929945346069)) (node (lf 12416524441) (lf 9371927887421373104206) (lf 12416524441) (lf 12416524441)) (node (lf 135804250415303) (lf 1157562559563251828) (lf 135804250415303) (lf 135804250415303)) (node (lf 139105067229403) (lf 8707754996888236507156) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 1026919682631073957) (lf 7822194192156302082076) (lf 8707773037675025088580) (lf 1026919682631073957)) (node (lf 499769) (lf 909815644944941070) (lf 499769) (lf 499769)) (node (lf 8389369941) (lf 7453250292487068925960) (lf 8389369941) (lf 8389369941)) (node (lf 3211529) (lf 801723204426416150) (lf 3211529) (lf 3211529))) (node (node (lf 8707709976289488486564) (lf 9371765739143089799212) (lf 1126010965705211978) (lf 8707709976289488486564)) (node (lf 972891882211803272) (lf 11007172644) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 15369543845) (lf 7231799294908138962958) (lf 15369543845) (lf 15369543845)) (node (lf 3408193) (lf 8707664933691781955620) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 1220745) (lf 3547567) (lf 7453367401470543560740) (lf 1220745)) (node (lf 1433647) (lf 7822338316140471222316) (lf 14093762642) (lf 1433647)) (node (lf 181424653697099) (lf 1157562554194542628) (lf 181424653697099) (lf 181424653697099)) (node (lf 974919) (lf 8707538820807587446798) (lf 974919) (lf 974919))) (node (node (lf 113261375783055) (lf 3244411) (lf 8707755006783841157158) (lf 113261375783055)) (node (lf 101716973740181) (lf 8855364995867386429492) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027448465) (lf 1157554859760517188) (lf 14027448465) (lf 14027448465)) (node (lf 68727329169461) (lf 1107963581578461198) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 101715094462613) (lf 9372080975723843518480) (lf 11409408042) (lf 101715094462613)) (node (lf 67623924949035) (lf 9372081009808703979598) (lf 67623924949035) (lf 67623924949035)) (node (lf 135804116164807) (lf 6272532570977943535624) (lf 135804116164807) (lf 135804116164807)) (node (lf 138005018534075) (lf 8707773011286746021908) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 3691323431) (lf 7600842270470639566876) (lf 115461874925636) (lf 3691323431)) (node (lf 1564849) (lf 141296774529038) (lf 1564849) (lf 1564849)) (node (lf 14832853197) (lf 9002776794681489833992) (lf 14832853197) (lf 14832853197)) (node (lf 3211535) (lf 107762206408726) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4765048839) (lf 3260747) (lf 7748542328248197529636) (lf 4765048839)) (node (lf 7010555477762724118670) (lf 9298276000423524368428) (lf 16778215534) (lf 7010555477762724118670)) (node (lf 5167996997) (lf 1107976778603741222) (lf 5167996997) (lf 5167996997)) (node (lf 1639378441600868396) (lf 6567788565847425204238) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 1220629) (lf 6715299469142098378768) (lf 129753513033766) (lf 1220629)) (node (lf 9002857885867424645268) (lf 9372026953419035902006) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 133605361377491) (lf 108862456578118) (lf 133605361377491) (lf 133605361377491)) (node (lf 2023543) (lf 738671710131486740) (lf 2023543) (lf 2023543))) (node (node (lf 14631256222) (lf 7822131139562495524888) (lf 8707746006181656166450) (lf 14631256222)) (node (lf 138001260109995) (lf 9372063014101892137072) (lf 138001260109995) (lf 138001260109995)) (node (lf 8120901705) (lf 81372987424776) (lf 8120901705) (lf 8120901705)) (node (lf 139105067245805) (lf 9003074038853966594068) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 97318121824421) (lf 9371909845535072895004) (lf 1107993268392411204) (lf 97318121824421)) (node (lf 1459212463857270853) (lf 1157532866306408468) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6375989279) (lf 9076680864566774104072) (lf 6375989279) (lf 6375989279)) (node (lf 3473689) (lf 9002920917566147346454) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11342651529) (lf 3490139) (lf 135250937036836) (lf 11342651529)) (node (lf 11879702673) (lf 9371783754641110941742) (lf 11879702673) (lf 11879702673)) (node (lf 1062970472298815690) (lf 93469293789226) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 9298240007367613317292) (lf 8707628892800135020558) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 117110136348821) (lf 9371648630159615164432) (lf 801734199542693930) (lf 117110136348821)) (node (lf 135802505322675) (lf 9298239979323086733370) (lf 135802505322675) (lf 135802505322675)) (node (lf 134705007206611) (lf 14094180434) (lf 134705007206611) (lf 134705007206611)) (node (lf 1144050661371822294) (lf 7748398204264028389396) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 14966579351) (lf 7527082313574408159256) (lf 9076707909254282559538) (lf 14966579351)) (node (lf 16980091067) (lf 1157532865501102088) (lf 16980091067) (lf 16980091067)) (node (lf 67626072694859) (lf 6125057697579801018376) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153061708849987774) (lf 738672809643114518) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 163831125229611) (lf 7822338308443889827870) (lf 13288456262) (lf 163831125229611)) (node (lf 5839069255) (lf 1157518572789252118) (lf 5839069255) (lf 5839069255)) (node (lf 729169) (lf 9224281838754483224584) (lf 729169) (lf 729169)) (node (lf 3162407) (lf 9076897045045469675542) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1171471) (lf 3457393) (lf 7231925408891845099558) (lf 1171471)) (node (lf 133603213615283) (lf 9371927869829187059758) (lf 133603213615283) (lf 133603213615283)) (node (lf 999913480378728646) (lf 17248436274) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1153054011597390000) (lf 7453376396575170412558) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 100615985504407) (lf 7822203192758487072784) (lf 891806192090267690) (lf 100615985504407)) (node (lf 3825639449) (lf 9298113888429124780108) (lf 3825639449) (lf 3825639449)) (node (lf 65427317907539) (lf 17249026170) (lf 65427317907539) (lf 65427317907539)) (node (lf 1153058410315055288) (lf 7453367392674450538516) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 160531650773029) (lf 9372080980121890029592) (lf 1125997771565678642) (lf 160531650773029)) (node (lf 12819325103) (lf 1157507577135939598) (lf 12819325103) (lf 12819325103)) (node (lf 16846151899) (lf 7453232278088559411208) (lf 16846151899) (lf 16846151899)) (node (lf 3293443) (lf 8707628897198181531670) (lf 3293443) (lf 3293443))) (node (node (lf 59926672416805) (lf 7527055302971760164908) (lf 9076743951245441122378) (lf 59926672416805)) (node (lf 12101460473106039078920) (lf 747687700647411745) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1712289) (lf 5534689832924518449166) (lf 1712289) (lf 1712289)) (node (lf 3277107) (lf 7453250307880231714852) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1613973) (lf 3293509) (lf 882795694300626980) (lf 1613973)) (node (lf 61026049810471) (lf 9298077842039919706156) (lf 1062964968163213394) (lf 61026049810471)) (node (lf 129206509478091) (lf 1157522971909570598) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846266603) (lf 6272631653468280750094) (lf 16846266603) (lf 16846266603))) (node (node (lf 1140973577) (lf 3375485) (lf 7748542329347709157414) (lf 1140973577)) (node (lf 134702859460787) (lf 9372062981116543303732) (lf 134702859460787) (lf 134702859460787)) (node (lf 16174948553) (lf 1157559257807093828) (lf 16174948553) (lf 16174948553)) (node (lf 139104664576213) (lf 6567716511551922028564) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7969714099905612644488) (lf 6420169582758764707864) (lf 1062942977930657834) (lf 7969714099905612644488)) (node (lf 12685107379) (lf 9372062998708729348180) (lf 12685107379) (lf 12685107379)) (node (lf 122609976533143) (lf 7453124191697502322696) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372081034555501002938) (lf 9224281845351552991252) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 3691307015) (lf 8855247889082935050268) (lf 9076743947946906239044) (lf 3691307015)) (node (lf 1548465) (lf 1157560353694859278) (lf 1548465) (lf 1548465)) (node (lf 16980353237) (lf 7305712368694143107080) (lf 16980353237) (lf 16980353237)) (node (lf 3440913) (lf 9076680872263355498518) (lf 3440913) (lf 3440913)))) (node (node (node (lf 40133852209159) (lf 3162451) (lf 9002920925262728740900) (lf 40133852209159)) (node (lf 855780697969049742) (lf 8855247898978539700270) (lf 1099008059236008044) (lf 855780697969049742)) (node (lf 7315497029) (lf 801734202965245994) (lf 7315497029) (lf 7315497029)) (node (lf 139104127639757) (lf 7748380186566983991310) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 46732801187861) (lf 7895891089861657165840) (lf 137450094542886) (lf 46732801187861)) (node (lf 34638307680295) (lf 9298059835337991585850) (lf 34638307680295) (lf 34638307680295)) (node (lf 133055538446547) (lf 945866983227408458) (lf 133055538446547) (lf 133055538446547)) (node (lf 8121147479) (lf 6567788569145960087572) (lf 8121147479) (lf 8121147479))) (node (node (lf 12684861589) (lf 7895963151853741735960) (lf 7453376416366379712562) (lf 12684861589)) (node (lf 1548349) (lf 111061479989322) (lf 1548349) (lf 1548349)) (node (lf 14564384969) (lf 9224038644374604775432) (lf 14564384969) (lf 14564384969)) (node (lf 139105067180221) (lf 1125981278891261972) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 101716168335497) (lf 9372080982320913285148) (lf 111063962566726) (lf 101716168335497)) (node (lf 178126521466949) (lf 1157540562887917588) (lf 178126521466949) (lf 178126521466949)) (node (lf 17114587355) (lf 108860778528776) (lf 17114587355) (lf 17114587355)) (node (lf 3440925) (lf 945838392502534166) (lf 3440925) (lf 3440925)))) (node (node (node (lf 110511187435657) (lf 3440993) (lf 9224434976534976888868) (lf 110511187435657)) (node (lf 16174686381) (lf 9150512897748741242926) (lf 16174686381) (lf 16174686381)) (node (lf 61028197556295) (lf 1107978977626996778) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826572574799) (lf 7748434229762512535566) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 17044108140551) (lf 8043492064049366286352) (lf 7453367404769078444074) (lf 17044108140551)) (node (lf 105015642742935) (lf 9371873840927309676616) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704470319253) (lf 115459526344786) (lf 134704470319253) (lf 134704470319253)) (node (lf 1144050111280234678) (lf 9076563777573532024852) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1318945) (lf 7600977376260437671960) (lf 945853785665323058) (lf 1318945)) (node (lf 12684992669) (lf 1157540562082611208) (lf 12684992669) (lf 12684992669)) (node (lf 12765696388745191374922) (lf 7305649318299359805448) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 1056889) (lf 7231871356900223533078) (lf 1056889) (lf 1056889))) (node (node (lf 129205167055019) (lf 9372026940224896368670) (lf 1062958371093446726) (lf 129205167055019)) (node (lf 118211393167559) (lf 1157533965952270358) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827033) (lf 9002956938666584981512) (lf 1827033) (lf 1827033)) (node (lf 3424553) (lf 7231871364596804927524) (lf 3424553) (lf 3424553)))) (node (node (node (lf 43433863553039) (lf 3178869) (lf 97867675353126) (lf 43433863553039)) (node (lf 133053390684339) (lf 9372062977818008420398) (lf 133053390684339) (lf 133053390684339)) (node (lf 999913480378695822) (lf 1098976176418750514) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16443662515) (lf 9224263827654508593166) (lf 16443662515) (lf 16443662515))) (node (node (lf 100066162573463) (lf 7527082309176361648144) (lf 111062083518506) (lf 100066162573463)) (node (lf 12416639157) (lf 9150666036628746534988) (lf 12416639157) (lf 12416639157)) (node (lf 65426781003799) (lf 1157560360003092588) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827377979451) (lf 882786898207604756) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 11611218085) (lf 7600770212876601507868) (lf 8707755023276515573828) (lf 11611218085)) (node (lf 12819292319) (lf 1157516373229092878) (lf 12819292319) (lf 12819292319)) (node (lf 16846119115) (lf 747672312316477448) (lf 16846119115) (lf 16846119115)) (node (lf 3416479) (lf 9224137731262988501014) (lf 3416479) (lf 3416479))) (node (node (lf 130304007577771) (lf 9371729710346070769708) (lf 134153975529546) (lf 130304007577771)) (node (lf 114912455614601) (lf 1157518573728776228) (lf 114912455614601) (lf 114912455614601)) (node (lf 1990891) (lf 81373390077966) (lf 1990891) (lf 1990891)) (node (lf 3424565) (lf 9076563786369625047076) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1543577607) (lf 3408201) (lf 7453376408669798318116) (lf 1543577607)) (node (lf 91277957943850287122137102) (lf 9298113870836938735660) (lf 1126015363751723090) (lf 91277957943850287122137102)) (node (lf 119860593524939) (lf 909818394999078950) (lf 119860593524939) (lf 119860593524939)) (node (lf 16846250155) (lf 7453223274187839537166) (lf 16846250155) (lf 16846250155))) (node (node (lf 82209907429036952849072136) (lf 3539325) (lf 9076707902657212792870) (lf 82209907429036952849072136)) (node (lf 134702591025317) (lf 9371846809433940754486) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728595) (lf 909835987185123398) (lf 1728595) (lf 1728595)) (node (lf 139104664330421) (lf 9076473705580984451092) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12550660253) (lf 7895909108658213191704) (lf 1107978974741250090) (lf 12550660253)) (node (lf 16845873339) (lf 9298239994716249522262) (lf 16845873339) (lf 16845873339)) (node (lf 9076798002144061571222) (lf 5534689829625983565832) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072701) (lf 9076743921558627172372) (lf 2072701) (lf 2072701))) (node (node (lf 11678318759) (lf 7600977378459460927516) (lf 134153572876356) (lf 11678318759)) (node (lf 1515681) (lf 1157515274120101908) (lf 1515681) (lf 1515681)) (node (lf 16980353181) (lf 8707664918298619166728) (lf 16980353181) (lf 16980353181)) (node (lf 3277077) (lf 891795196973989910) (lf 3277077) (lf 3277077)))) (node (node (node (lf 40134926082057) (lf 3293523) (lf 8707809048879858073636) (lf 40134926082057)) (node (lf 7583703087) (lf 7896026214343152943150) (lf 1126034055449444462) (lf 7583703087)) (node (lf 121509793849541) (lf 891806195512819754) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104127590573) (lf 9076545759876487626766) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10537345173) (lf 9371630615761105649680) (lf 1125991174495911974) (lf 10537345173)) (node (lf 65424633159703) (lf 9298086856935755857978) (lf 65424633159703) (lf 65424633159703)) (node (lf 46734814781461) (lf 1062960573539254346) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523800631) (lf 91269397528596) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302559) (lf 7527046284777389129752) (lf 891810590136778802) (lf 1302559)) (node (lf 4094074925) (lf 725160912994074632) (lf 4094074925) (lf 4094074925)) (node (lf 16711885013) (lf 6567716504954852261896) (lf 16711885013) (lf 16711885013)) (node (lf 9445872513899808129212) (lf 6125057705276382412822) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 828755251310133384) (lf 7527046288075924013086) (lf 9076707920249398837318) (lf 828755251310133384)) (node (lf 14295834821) (lf 88520619048980) (lf 14295834821) (lf 14295834821)) (node (lf 14967038111) (lf 9076689871766028861448) (lf 14967038111) (lf 14967038111)) (node (lf 3408159) (lf 129752439291926) (lf 3408159) (lf 3408159)))) (node (node (node (lf 3020136465) (lf 3178861) (lf 6567806593440074252326) (lf 3020136465)) (node (lf 1466419) (lf 8855392014166615818286) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929432590) (lf 882803394304573490) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8523735087) (lf 7305793436785970806798) (lf 8523735087) (lf 8523735087))) (node (node (lf 47830433718279) (lf 6420241635954756255760) (lf 882798992835510314) (lf 47830433718279)) (node (lf 9076653869361651925158) (lf 9371927884122838220872) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834406084) (lf 1108000967859552338) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13872528070710259515448) (lf 7453286327881157722132) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 270353) (lf 9371864807339775852568) (lf 129754318340146) (lf 270353)) (node (lf 4228341807) (lf 88519813742600) (lf 4228341807) (lf 4228341807)) (node (lf 138003542139083) (lf 738665113061720072) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105593) (lf 8707610882799672016918) (lf 2105593) (lf 2105593))) (node (node (lf 128655344107691) (lf 9371729708147047514152) (lf 1126008766681956422) (lf 128655344107691)) (node (lf 14362984647) (lf 17248206870) (lf 14362984647) (lf 14362984647)) (node (lf 1810649) (lf 134149546344456) (lf 1810649) (lf 1810649)) (node (lf 3244331) (lf 8707610890496253411364) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9961593105863934074886) (lf 3252619) (lf 7748515307749944885286) (lf 9961593105863934074886)) (node (lf 33538661834789) (lf 7822320306140008218676) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436448841) (lf 1157562555134066738) (lf 5436448841) (lf 5436448841)) (node (lf 16846315731) (lf 945833994456023054) (lf 16846315731) (lf 16846315731))) (node (node (lf 1253401) (lf 7600977371862391160848) (lf 9076707904856236048426) (lf 1253401)) (node (lf 12416622761) (lf 9372062994310682837068) (lf 12416622761) (lf 12416622761)) (node (lf 119311441748167) (lf 141303753916526) (lf 119311441748167) (lf 119311441748167)) (node (lf 1702428837122097210) (lf 7453376399873705295892) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 12148121765) (lf 6641602571436743295004) (lf 9224263857341322543172) (lf 12148121765)) (node (lf 17114325151) (lf 882794047180668942) (lf 17114325151) (lf 17114325151)) (node (lf 6241869901) (lf 6567806576947399835656) (lf 6241869901) (lf 6241869901)) (node (lf 3547567) (lf 7748434234160559046678) (lf 3547567) (lf 3547567))) (node (node (lf 130304007577765) (lf 8855247897879028072492) (lf 9076861044835752968266) (lf 130304007577765)) (node (lf 936859236700815496) (lf 909817295487451172) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906676901) (lf 6124994650483552600078) (lf 15906676901) (lf 15906676901)) (node (lf 3522875) (lf 7453286336677250744356) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 2617368583) (lf 3539273) (lf 891802893555384356) (lf 2617368583)) (node (lf 105015105904807) (lf 9298140892434703007788) (lf 135255768875116) (lf 105015105904807)) (node (lf 1679437) (lf 17248337958) (lf 1679437) (lf 1679437)) (node (lf 68727060930637) (lf 738668411596603406) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 936836693155233928) (lf 6198790635077291409424) (lf 945847188595556390) (lf 936836693155233928)) (node (lf 9002857885867424759972) (lf 9371864823832450269238) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 185823505580115) (lf 13288128545) (lf 185823505580115) (lf 185823505580115)) (node (lf 9298276040563618382004) (lf 7231862348601457147924) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 12483543196) (lf 6198817661073102192664) (lf 7305793456577180106802) (lf 12483543196)) (node (lf 12819325099) (lf 9298239996915272777818) (lf 12819325099) (lf 12819325099)) (node (lf 5973401673) (lf 6567707497755597504520) (lf 5973401673) (lf 5973401673)) (node (lf 68727329235005) (lf 134150351650836) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 22542605918217) (lf 9298077833243826683932) (lf 9003074065242245660740) (lf 22542605918217)) (node (lf 2105505) (lf 1157518572655034388) (lf 2105505) (lf 2105505)) (node (lf 6376087583) (lf 7453367386077380771848) (lf 6376087583) (lf 6376087583)) (node (lf 3277079) (lf 7748542320551616135190) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9740205152083657170950) (lf 3539285) (lf 9224317882944665042980) (lf 9740205152083657170950)) (node (lf 7583703081) (lf 9371765740242601426990) (lf 7583703081) (lf 7583703081)) (node (lf 130306960629957) (lf 1157540564364312618) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007368016167084) (lf 7305676343195658960910) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14295441557) (lf 6641530507245635469328) (lf 7453286339975785627690) (lf 14295441557)) (node (lf 135802102669491) (lf 9298122885732774887482) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726248130400632852) (lf 1157559258209747018) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204444672215) (lf 9076545763175022510100) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10551960982613844549646) (lf 8855211858086892765208) (lf 7748542335944778924082) (lf 10551960982613844549646)) (node (lf 8389107741) (lf 1157516372826439688) (lf 8389107741) (lf 8389107741)) (node (lf 9150562459341049888920) (lf 82472499068936) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 69827243663455) (lf 7305649325995941199894) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 32438747504683) (lf 9371729702649489375262) (lf 945864780781600838) (lf 32438747504683)) (node (lf 1026937276964864197) (lf 1157562553120800788) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 778329) (lf 8707773004689676255240) (lf 778329) (lf 778329)) (node (lf 3227941) (lf 137449020801046) (lf 3227941) (lf 3227941)))) (node (node (node (lf 147337511141392) (lf 3285391) (lf 7748398214159633039398) (lf 147337511141392)) (node (lf 168229171789875) (lf 9150548926545760272430) (lf 168229171789875) (lf 168229171789875)) (node (lf 122609439695047) (lf 1157536166854606898) (lf 122609439695047) (lf 122609439695047)) (node (lf 13577380161132188794928) (lf 8707745986390446866446) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 10256632915856673923078) (lf 7895981161854204739600) (lf 7453376411968333201450) (lf 10256632915856673923078)) (node (lf 9076653868811560468630) (lf 8855365009061525962828) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002017000365523092) (lf 1319022) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905775554777) (lf 9002812830075578630164) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1319057) (lf 9298122867041077215256) (lf 137450899849266) (lf 1319057)) (node (lf 4228309023) (lf 1157560353292206088) (lf 4228309023) (lf 4228309023)) (node (lf 138003676356819) (lf 6272640657369000624136) (lf 138003676356819) (lf 138003676356819)) (node (lf 3195139) (lf 7305676347593705472022) (lf 3195139) (lf 3195139))) (node (node (lf 3020251173) (lf 9371846801737359360040) (lf 115462277578826) (lf 3020251173)) (node (lf 44535120437257) (lf 1107974029086474262) (lf 44535120437257) (lf 44535120437257)) (node (lf 1777873) (lf 9003074032256896827400) (lf 1777873) (lf 1777873)) (node (lf 3359023) (lf 9224119724561060380708) (lf 3359023) (lf 3359023)))) (node (node (node (lf 113811198713999) (lf 3473785) (lf 9076680881059448520742) (lf 113811198713999)) (node (lf 64324987412501) (lf 8855355988668131672116) (lf 64324987412501) (lf 64324987412501)) (node (lf 7583965201) (lf 1157540566109143108) (lf 7583965201) (lf 7583965201)) (node (lf 2007157) (lf 134149948997646) (lf 2007157) (lf 2007157))) (node (node (lf 84628054252200188107210772) (lf 8043708236831480463376) (lf 945849387618811946) (lf 84628054252200188107210772)) (node (lf 16711622825) (lf 9150666037728258162766) (lf 16711622825) (lf 16711622825)) (node (lf 119311441649815) (lf 1157562559697469558) (lf 119311441649815) (lf 119311441649815)) (node (lf 139105067163835) (lf 891794097462362132) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 1368103) (lf 8855211860285916020764) (lf 909834884250943556) (lf 1368103)) (node (lf 466993) (lf 945844441963970574) (lf 466993) (lf 466993)) (node (lf 6241820701) (lf 7748398197666958622728) (lf 6241820701) (lf 6241820701)) (node (lf 3178765) (lf 9224173760060007530518) (lf 3178765) (lf 3178765))) (node (node (lf 1062946280693907620) (lf 7527109346167288709164) (lf 9076897073632771997770) (lf 1062946280693907620)) (node (lf 1663051) (lf 17248321572) (lf 1663051) (lf 1663051)) (node (lf 1099008066820014244) (lf 7305586271203111387150) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3440961) (lf 801730901007810596) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 1351817) (lf 3178821) (lf 7748515306650433257508) (lf 1351817)) (node (lf 26941189349391) (lf 8043699245025388494892) (lf 134154512400466) (lf 26941189349391)) (node (lf 181425459003467) (lf 765703206922960934) (lf 181425459003467) (lf 181425459003467)) (node (lf 974887) (lf 675618016813301774) (lf 974887) (lf 974887))) (node (node (lf 927837191354318991) (lf 3277179) (lf 891803993067012134) (lf 927837191354318991)) (node (lf 134702591025331) (lf 8855392017465150701620) (lf 134702591025331) (lf 134702591025331)) (node (lf 14027432137) (lf 107762944950340) (lf 14027432137) (lf 14027432137)) (node (lf 1675407239156768852) (lf 9076897040647423164430) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 119307280507017) (lf 5829873772398985314328) (lf 134151828045866) (lf 119307280507017)) (node (lf 11585104751533025091634) (lf 9371909876321398472788) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 118211661586583) (lf 6567680476157833232392) (lf 118211661586583) (lf 118211661586583)) (node (lf 138004481663163) (lf 909808495971876884) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 2751782919) (lf 7822203199355556839452) (lf 8707809066472044118084) (lf 2751782919)) (node (lf 1564833) (lf 1098966829294845966) (lf 1564833) (lf 1564833)) (node (lf 16980353243) (lf 9076563770976462258184) (lf 16980353243) (lf 16980353243)) (node (lf 3244303) (lf 8707745990788493377558) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1122313) (lf 3293515) (lf 111061680865316) (lf 1122313)) (node (lf 855780697969082534) (lf 9372062976718496792620) (lf 135256305746036) (lf 855780697969082534)) (node (lf 7315497035) (lf 1157560355305472038) (lf 7315497035) (lf 7315497035)) (node (lf 1639371844329504812) (lf 7231871352502177021966) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 29139004497941) (lf 7379382255796850196496) (lf 11140972582) (lf 29139004497941)) (node (lf 1499191) (lf 9372062982216054931510) (lf 1499191) (lf 1499191)) (node (lf 119861130461395) (lf 1157559257941311558) (lf 119861130461395) (lf 119861130461395)) (node (lf 8523817079) (lf 9002749779680795328532) (lf 8523817079) (lf 8523817079))) (node (node (lf 1286173) (lf 7895918115857467949080) (lf 882803390882021426) (lf 1286173)) (node (lf 16845856947) (lf 9372081028500401651824) (lf 16845856947) (lf 16845856947)) (node (lf 5973286937) (lf 666607519023661064) (lf 5973286937) (lf 5973286937)) (node (lf 139105067245789) (lf 9224434967738883866644) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 101716168335525) (lf 9298239962830412316700) (lf 1126007667170328644) (lf 101716168335525)) (node (lf 1459212463857270853) (lf 891801246838079508) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8523603999) (lf 9224254817156718952456) (lf 8523603999) (lf 8523603999)) (node (lf 3490073) (lf 9076707893861119770646) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13490135177) (lf 3318163) (lf 137449960325156) (lf 13490135177)) (node (lf 16174686383) (lf 8855355985369596788782) (lf 16174686383) (lf 16174686383)) (node (lf 1062970472097464516) (lf 141298653577258) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8523751535) (lf 765690009360875534) (lf 8523751535) (lf 8523751535))) (node (node (lf 14295670933) (lf 6198817656675055681552) (lf 9076599818465178959914) (lf 14295670933)) (node (lf 100617327796375) (lf 9298276008120105762874) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510330785941) (lf 17248698450) (lf 121510330785941) (lf 121510330785941)) (node (lf 1144050661371822262) (lf 93468420816916) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 12819095695) (lf 7896017195049270280216) (lf 9224281861844227407922) (lf 12819095695)) (node (lf 12685058221) (lf 891801246032773128) (lf 12685058221) (lf 12685058221)) (node (lf 12765570287955625001034) (lf 6272631650169745866760) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 2105473) (lf 9002749780780306956310) (lf 2105473) (lf 2105473))) (node (node (lf 102816082665643) (lf 8043708244528061857822) (lf 134153707094086) (lf 102816082665643)) (node (lf 4899528711) (lf 801729254424723478) (lf 4899528711) (lf 4899528711)) (node (lf 663585) (lf 115457848393736) (lf 663585) (lf 663585)) (node (lf 3211559) (lf 9224480004834669281302) (lf 3211559) (lf 3211559)))) (node (node (node (lf 43431850270727) (lf 3482023) (lf 7305712385186817523750) (lf 43431850270727)) (node (lf 133603213631667) (lf 9150666020136072118318) (lf 133603213631667) (lf 133603213631667)) (node (lf 8191291231262545068174) (lf 1062947379399721010) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577896691) (lf 7748524301755060109326) (lf 16577896691) (lf 16577896691))) (node (node (lf 118208171548823) (lf 8043564121643404345360) (lf 9002902914162754109482) (lf 118208171548823)) (node (lf 8120639541) (lf 9371900864724097204300) (lf 8120639541) (lf 8120639541)) (node (lf 52232641470487) (lf 129753177505900) (lf 52232641470487) (lf 52232641470487)) (node (lf 1153058410180837560) (lf 7748515297854340235284) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 160532187643941) (lf 6198817663272125448220) (lf 9224480020227832070194) (lf 160532187643941)) (node (lf 12819325087) (lf 738678859104550926) (lf 12819325087) (lf 12819325087)) (node (lf 138003407855819) (lf 7748380183268449107976) (lf 138003407855819) (lf 138003407855819)) (node (lf 3318163) (lf 765694407407386646) (lf 3318163) (lf 3318163))) (node (node (lf 59927477723173) (lf 7600842279266732589100) (lf 9224317903835385970762) (lf 59927477723173)) (node (lf 114912455614661) (lf 747687708901818404) (lf 114912455614661) (lf 114912455614661)) (node (lf 9445732885817342951584) (lf 6051198666989325418510) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3309875) (lf 7748398213060121411620) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1613989) (lf 3342661) (lf 9002893903664964468772) (lf 1613989)) (node (lf 34637770743823) (lf 9371864818334892130348) (lf 9003074072938827055186) (lf 34637770743823)) (node (lf 129207314784459) (lf 882796797234806822) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906726091) (lf 6567779558648170446862) (lf 15906726091) (lf 15906726091))) (node (node (lf 3288473615) (lf 3391869) (lf 111061815083046) (lf 3288473615)) (node (lf 99517816152213) (lf 9372080995515052818484) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027399313) (lf 1157560357318737988) (lf 14027399313) (lf 14027399313)) (node (lf 134706483601589) (lf 7305586274501646270484) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 7969822190145161576596) (lf 7379400274593406222360) (lf 9076861027243566923818) (lf 7969822190145161576596)) (node (lf 138001394393267) (lf 9372081013107238862932) (lf 138001394393267) (lf 138001394393267)) (node (lf 135804116066455) (lf 78074452492296) (lf 135804116066455) (lf 135804116066455)) (node (lf 9372081034554964132026) (lf 115458653700116) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10846928735012546469894) (lf 7527091322972686172188) (lf 9224317900536851087428) (lf 10846928735012546469894)) (node (lf 1548449) (lf 1125988427059118094) (lf 1548449) (lf 1548449)) (node (lf 14832803997) (lf 7453286321284087955464) (lf 14832803997) (lf 14832803997)) (node (lf 3490065) (lf 9224254824853300346902) (lf 3490065) (lf 3490065)))) (node (node (node (lf 40134925950983) (lf 3195219) (lf 9076707901557701165092) (lf 40134925950983)) (node (lf 855780147877691534) (lf 9150395804158429397038) (lf 1108015258624966764) (lf 855780147877691534)) (node (lf 7315628109) (lf 1157522972178006058) (lf 7315628109) (lf 7315628109)) (node (lf 130307900154029) (lf 91268994875406) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1243039678521868309) (lf 8043465042451602014224) (lf 1062940778907402278) (lf 1243039678521868309)) (node (lf 30239992635415) (lf 9371846811632964010042) (lf 30239992635415) (lf 30239992635415)) (node (lf 1744981) (lf 1157540566511796298) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 7231871355800711905300) (lf 8121147447) (lf 8121147447))) (node (node (lf 14832345237) (lf 6420241640352802766872) (lf 7748524321546269409330) (lf 14832345237)) (node (lf 4094124085) (lf 2105377) (lf 4094124085) (lf 4094124085)) (node (lf 16711885015) (lf 6051207670890045292552) (lf 16711885015) (lf 16711885015)) (node (lf 139104664527037) (lf 9076897043945958047764) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 6789194545579406164104) (lf 6346436652957855711262) (lf 8707773038774536716358) (lf 6789194545579406164104)) (node (lf 117111747322053) (lf 10805739540) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070879) (lf 8707754990291166740488) (lf 14967070879) (lf 14967070879)) (node (lf 3490077) (lf 9002956946363166375958) (lf 3490077) (lf 3490077)))) (node (node (node (lf 110512261177481) (lf 3514795) (lf 1098968476817408036) (lf 110512261177481)) (node (lf 11879653521) (lf 9298086850338686091310) (lf 11879653521) (lf 11879653521)) (node (lf 43435743043599) (lf 1157560355573907498) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826572574767) (lf 97866064740366) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 30238650343447) (lf 9371657637358869921808) (lf 7748515309948968140842) (lf 30238650343447)) (node (lf 135802505322663) (lf 9371900862525073948744) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704738771141) (lf 141301337931858) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528440393817) (lf 9224137730163476873236) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 270367) (lf 7822338305145354944536) (lf 9002956961756329164850) (lf 270367)) (node (lf 16980091053) (lf 10805641224) (lf 16980091053) (lf 16980091053)) (node (lf 121510733439179) (lf 7453223270889304653832) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056881) (lf 7305658333195195957270) (lf 1056881) (lf 1056881))) (node (node (lf 102266259734699) (lf 9372062969021915398174) (lf 9224434995226674561094) (lf 102266259734699)) (node (lf 117661570236615) (lf 909815645481811990) (lf 117661570236615) (lf 117661570236615)) (node (lf 1827025) (lf 9076743914961557405704) (lf 1827025) (lf 1827025)) (node (lf 3457321) (lf 7305658340891777351716) (lf 3457321) (lf 3457321)))) (node (node (node (lf 43433863667727) (lf 3277173) (lf 8707664934791293583398) (lf 43433863667727)) (node (lf 133053390700723) (lf 9372080992216517935150) (lf 133053390700723) (lf 133053390700723)) (node (lf 999912930287337614) (lf 1157559256599134258) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846348531) (lf 111060204470286) (lf 16846348531) (lf 16846348531))) (node (node (lf 117658348617879) (lf 7822230214356251344912) (lf 8707773023381373927466) (lf 117658348617879)) (node (lf 12416639145) (lf 9298239989218691383372) (lf 12416639145) (lf 12416639145)) (node (lf 52232641372183) (lf 1157562559026380908) (lf 52232641372183) (lf 52232641372183)) (node (lf 68727731871803) (lf 9002893894868871446548) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 12148088997) (lf 9371657643955939688476) (lf 891820485741428804) (lf 12148088997)) (node (lf 17114325175) (lf 765700456868823054) (lf 17114325175) (lf 17114325175)) (node (lf 9224371956933029675210) (lf 9002758780282980319240) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3449251) (lf 7231925400095752077334) (lf 3449251) (lf 3449251))) (node (node (lf 103915460059301) (lf 7527082324569524437036) (lf 135253487173706) (lf 103915460059301)) (node (lf 119310502125705) (lf 801730904430362660) (lf 119310502125705) (lf 119310502125705)) (node (lf 16242262244) (lf 666610817558544398) (lf 16242262244) (lf 16242262244)) (node (lf 3359031) (lf 9224137738959569895460) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 2617319431) (lf 3424585) (lf 7748524313849688014884) (lf 2617319431)) (node (lf 97318524510375) (lf 9371900847131911159852) (lf 9076897078030818508882) (lf 97318524510375)) (node (lf 128656686547147) (lf 945847192018108454) (lf 128656686547147) (lf 128656686547147)) (node (lf 15772246187) (lf 7748371179367729233934) (lf 15772246187) (lf 15772246187))) (node (node (lf 97316511015049) (lf 3383707) (lf 9224281855247157641254) (lf 97316511015049)) (node (lf 134702859460773) (lf 7822338321638029361206) (lf 134702859460773) (lf 134702859460773)) (node (lf 50033618231379) (lf 909835985037639750) (lf 50033618231379) (lf 50033618231379)) (node (lf 134705544077493) (lf 6125057704176870785044) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14698143901) (lf 8043483061248158040088) (lf 1125993373519167530) (lf 14698143901)) (node (lf 105015911276715) (lf 9372026971011221946454) (lf 105015911276715) (lf 105015911276715)) (node (lf 9076770979996205891734) (lf 6051198663690790535176) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727732084845) (lf 9224317874148572020756) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12215189671) (lf 7822338307344378200092) (lf 135253084520516) (lf 12215189671)) (node (lf 2105529) (lf 747686058761961492) (lf 2105529) (lf 2105529)) (node (lf 6376087639) (lf 801715507845021704) (lf 6376087639) (lf 6376087639)) (node (lf 3293461) (lf 9002902903167637831702) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9740061028098951421958) (lf 3342675) (lf 945846089083928612) (lf 9740061028098951421958)) (node (lf 3288702993) (lf 8855256906177794457646) (lf 1126035154961088622) (lf 3288702993)) (node (lf 130305886871749) (lf 909820594022334506) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307497500845) (lf 9224119712466432475150) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 99516339658901) (lf 5829873768000938803216) (lf 9224471006431507546150) (lf 99516339658901)) (node (lf 93696104730989123407757334) (lf 9371873833230728282170) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327135158293) (lf 1157554860163170378) (lf 64327135158293) (lf 64327135158293)) (node (lf 69826975031351) (lf 8707610881700160389140) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10551816850933027094542) (lf 7822194189957278826520) (lf 9002902918560800620594) (lf 10551816850933027094542)) (node (lf 4094074909) (lf 1157506477221642248) (lf 4094074909) (lf 4094074909)) (node (lf 16711885001) (lf 7231799291609604079624) (lf 16711885001) (lf 16711885001)) (node (lf 9445872510601273245884) (lf 6272631657866327261206) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 828759099802173576) (lf 7600842271570151194654) (lf 9224281872839343685702) (lf 828759099802173576)) (node (lf 15369576645) (lf 1098966829697499156) (lf 15369576645) (lf 15369576645)) (node (lf 17114587343) (lf 9224263824355973709832) (lf 17114587343) (lf 17114587343)) (node (lf 3490079) (lf 10067230742) (lf 3490079) (lf 3490079)))) (node (node (node (lf 5167620113) (lf 3244397) (lf 7231889380094826070054) (lf 5167620113)) (node (lf 32439284441139) (lf 9150539919346505515054) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912858300615) (lf 1157532868319674418) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449731119) (lf 7453367389375915655182) (lf 7449731119) (lf 7449731119))) (node (node (lf 47832447000599) (lf 7527046280379342618640) (lf 9002893906963499352106) (lf 47832447000599)) (node (lf 9076653869361651925142) (lf 9372026963314640552008) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8117540287063797563540) (lf 1157560358258262098) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 113643749955258445950812216) (lf 7748434233061047418900) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1319071) (lf 7896134288639582126104) (lf 11946278962) (lf 1319071)) (node (lf 4228341791) (lf 141296371875848) (lf 4228341791) (lf 4228341791)) (node (lf 14832853195) (lf 9002749773083725561864) (lf 14832853195) (lf 14832853195)) (node (lf 2105585) (lf 9002758787979561713686) (lf 2105585) (lf 2105585))) (node (node (lf 128655344124075) (lf 7822230227550390878248) (lf 9076897071433748742214) (lf 128655344124075)) (node (lf 1646665) (lf 1157554856673509398) (lf 1646665) (lf 1646665)) (node (lf 1810641) (lf 135249057988616) (lf 1810641) (lf 1810641)) (node (lf 3260715) (lf 747687705479266340) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9961593105864873598982) (lf 3408249) (lf 107763280150566) (lf 9961593105864873598982)) (node (lf 33538661834773) (lf 9371846808334429126708) (lf 33538661834773) (lf 33538661834773)) (node (lf 7583965261) (lf 891820489163980868) (lf 7583965261) (lf 7583965261)) (node (lf 16846315699) (lf 9076743918260092289038) (lf 16846315699) (lf 16846315699))) (node (node (lf 13745439023113) (lf 7822338300747308433424) (lf 9224281857446180896810) (lf 13745439023113)) (node (lf 12416622745) (lf 9372081008709192351820) (lf 12416622745) (lf 12416622745)) (node (lf 135804250415315) (lf 141304022384750) (lf 135804250415315) (lf 135804250415315)) (node (lf 1702429936633724986) (lf 7748524305053594992660) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 125906229502117) (lf 7527046286976412385308) (lf 7748542345840383574084) (lf 125906229502117)) (node (lf 516153) (lf 1157532865903755278) (lf 516153) (lf 516153)) (node (lf 8389369947) (lf 7231889363602151653384) (lf 8389369947) (lf 8389369947)) (node (lf 3383707) (lf 97866601611286) (lf 3383707) (lf 3383707))) (node (node (lf 130304812884133) (lf 9297969755648862617644) (lf 1098989367538335818) (lf 130304812884133)) (node (lf 972888033719779464) (lf 1157536165915082788) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16443547845) (lf 6272568603073497448462) (lf 16443547845) (lf 16443547845)) (node (lf 3350935) (lf 7748434241857140441124) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 4764852231) (lf 3162443) (lf 9002902910864219226148) (lf 4764852231)) (node (lf 96218744414351) (lf 9371927868729675431980) (lf 137454792163436) (lf 96218744414351)) (node (lf 44535388921925) (lf 1157554857747251238) (lf 44535388921925) (lf 44535388921925)) (node (lf 68727060930605) (lf 9002749776382260445198) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 936845490254913678) (lf 6346364587667236257808) (lf 9002956955159259398182) (lf 936845490254913678)) (node (lf 9002857885867424759956) (lf 9371900852629469298742) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 185823505596499) (lf 13288874054) (lf 185823505596499) (lf 185823505596499)) (node (lf 9150688575524852891828) (lf 7305649324896429572116) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 14631026844) (lf 6346391613663047041048) (lf 7453367409167124955186) (lf 14631026844)) (node (lf 138001528610987) (lf 9372026973210245202010) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120901719) (lf 7231790284410349322248) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792889672658288700) (lf 135249863294996) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 26940786647049) (lf 9371864809538799108124) (lf 9076861041537218084932) (lf 26940786647049)) (node (lf 9445588753034933305504) (lf 801729254290505748) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376054863) (lf 107761266884616) (lf 6376054863) (lf 6376054863)) (node (lf 3375385) (lf 111060741341206) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10268844169) (lf 3359063) (lf 129753378816036) (lf 10268844169)) (node (lf 7583703057) (lf 7600896323561772761134) (lf 7583703057) (lf 7583703057)) (node (lf 8707854109071898132676) (lf 17248370730) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8855504637150434525356) (lf 7453250295785603809294) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117110136316053) (lf 7600761199080276983824) (lf 7748434245155675324458) (lf 117110136316053)) (node (lf 101717107859607) (lf 9371909862027747311674) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400518164) (lf 1107996569813041226) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905775308983) (lf 9224119715764967358484) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 86441664369572614550765582) (lf 9371720692151699734552) (lf 111062620389426) (lf 86441664369572614550765582)) (node (lf 12685107381) (lf 765700456466169864) (lf 12685107381) (lf 12685107381)) (node (lf 1794139) (lf 675614718278418440) (lf 1794139) (lf 1794139)) (node (lf 69827243663423) (lf 7453223278585886048278) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 1342104577880981547) (lf 7527091324072197799966) (lf 9002956972751445442630) (lf 1342104577880981547)) (node (lf 1630279) (lf 747686058896179222) (lf 1630279) (lf 1630279)) (node (lf 778321) (lf 909801898902110216) (lf 778321) (lf 778321)) (node (lf 3260709) (lf 1098960780236013590) (lf 3260709) (lf 3260709)))) (node (node (node (lf 147339658625040) (lf 3375473) (lf 93469628776486) (lf 147339658625040)) (node (lf 168229171806259) (lf 9371909855430677545006) (lf 168229171806259) (lf 168229171806259)) (node (lf 113813078204559) (lf 945853789087875122) (lf 113813078204559) (lf 113813078204559)) (node (lf 140753663525072) (lf 882783599672721422) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 10256777031044749778950) (lf 8043555114444149587984) (lf 7748524317148222898218) (lf 10256777031044749778950)) (node (lf 3825655833) (lf 7896161338824648720460) (lf 3825655833) (lf 3825655833)) (node (lf 9003002018649834291348) (lf 2105454) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1153058410315284696) (lf 9076599806370551054356) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1351717) (lf 9371909843336049639448) (lf 1062947375977168946) (lf 1351717)) (node (lf 4228243487) (lf 1157562552315494408) (lf 4228243487) (lf 4228243487)) (node (lf 14967070931) (lf 6567788562548890320904) (lf 14967070931) (lf 14967070931)) (node (lf 3227907) (lf 7453250300183650320406) (lf 3227907) (lf 3227907))) (node (node (lf 59926403964965) (lf 9298239969427482083368) (lf 8707809069770579001418) (lf 59926403964965)) (node (lf 48933166948361) (lf 1157560354231730198) (lf 48933166948361) (lf 48933166948361)) (node (lf 2105561) (lf 9076861008551869251592) (lf 2105561) (lf 2105561)) (node (lf 3162419) (lf 6567806592340562624548) (lf 3162419) (lf 3162419)))) (node (node (node (lf 113811198828687) (lf 3506553) (lf 9224254833649393369126) (lf 113811198828687)) (node (lf 64324987297813) (lf 9298077846437966217268) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027448525) (lf 13154656324) (lf 14027448525) (lf 14027448525)) (node (lf 68727597867093) (lf 135249460641806) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 84628054252200188107210760) (lf 9371873810140984098832) (lf 9002956957358282653738) (lf 84628054252200188107210760)) (node (lf 16711622809) (lf 9298239990318203011150) (lf 16711622809) (lf 16711622809)) (node (lf 135804250415255) (lf 5534662808028219293704) (lf 135804250415255) (lf 135804250415255)) (node (lf 139105067032763) (lf 9002902902068126203924) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 30239724216359) (lf 9297933718055750565916) (lf 9002920942854914785348) (lf 30239724216359)) (node (lf 96718788214909369626001440) (lf 17248141326) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241755165) (lf 93467615510536) (lf 6241755165) (lf 6241755165)) (node (lf 3244301) (lf 7305793441184017317910) (lf 3244301) (lf 3244301))) (node (node (lf 1062952877965025450) (lf 7527172396562072010796) (lf 9224471026222716846154) (lf 1062952877965025450)) (node (lf 50033081294923) (lf 1157554857613033508) (lf 50033081294923) (lf 50033081294923)) (node (lf 974959) (lf 7453160223793056235534) (lf 974959) (lf 974959)) (node (lf 3473729) (lf 9076599815166644076580) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 1613961) (lf 3227973) (lf 107763145932836) (lf 1613961)) (node (lf 34637770743847) (lf 8855355984270085161004) (lf 135254024044626) (lf 34637770743847)) (node (lf 181425459019851) (lf 1157518573862993958) (lf 181425459019851) (lf 181425459019851)) (node (lf 581671) (lf 9002686725987477143566) (lf 581671) (lf 581671))) (node (node (lf 113261375897743) (lf 3309947) (lf 9076689888258703278118) (lf 113261375897743)) (node (lf 103915996995749) (lf 9298239976024551850036) (lf 103915996995749) (lf 103915996995749)) (node (lf 16174948557) (lf 141300398407748) (lf 16174948557) (lf 16174948557)) (node (lf 1675405039931916340) (lf 6124994653782087483412) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 119309428007049) (lf 6198808653873847435288) (lf 135251339690026) (lf 119309428007049)) (node (lf 11585104751533025091626) (lf 9298239993616737894484) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 135804116164759) (lf 7231763262812585050120) (lf 135804116164759) (lf 135804116164759)) (node (lf 9372081034555501134042) (lf 9002920916466635718676) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 3691372583) (lf 7527082315773431414812) (lf 945863681269973060) (lf 3691372583)) (node (lf 2105535) (lf 1157559254183215118) (lf 2105535) (lf 2105535)) (node (lf 14832853149) (lf 9224137723566407106568) (lf 14832853149) (lf 14832853149)) (node (lf 3375377) (lf 882787997719232534) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13745036271623) (lf 3342667) (lf 8707773020082839044132) (lf 13745036271623)) (node (lf 792729753094504590) (lf 9372080991117006307372) (lf 137455329034356) (lf 792729753094504590)) (node (lf 5436448837) (lf 1125991177113255974) (lf 5436448837) (lf 5436448837)) (node (lf 1639378441399271468) (lf 7305658328797149446158) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 46731190542357) (lf 7526956208386795044880) (lf 134151559610406) (lf 46731190542357)) (node (lf 31339772796967) (lf 9372080996614564446262) (lf 31339772796967) (lf 31339772796967)) (node (lf 133055269994707) (lf 1107994370789785670) (lf 133055269994707) (lf 133055269994707)) (node (lf 69827109511255) (lf 9076536755975767752724) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 6241361941) (lf 6346436649659320827928) (lf 9076680887656518287410) (lf 6241361941)) (node (lf 16845856939) (lf 9372081032898448162936) (lf 16845856939) (lf 16845856939)) (node (lf 8120901657) (lf 9002677715489687502856) (lf 8120901657) (lf 8120901657)) (node (lf 139105067245757) (lf 1098959680724385812) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 92919941079177) (lf 9372026939125384740892) (lf 9224480030123436720196) (lf 92919941079177)) (node (lf 178125984563269) (lf 909815645347594260) (lf 178125984563269) (lf 178125984563269)) (node (lf 14967070935) (lf 7453376393276635529224) (lf 14967070935) (lf 14967070935)) (node (lf 3375389) (lf 9224281846451064619030) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13490266249) (lf 3375457) (lf 1062939679395774500) (lf 13490266249)) (node (lf 11879686313) (lf 9371864819434403758126) (lf 11879686313) (lf 11879686313)) (node (lf 1062970472298815684) (lf 1098971778372239402) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 7584211023) (lf 9002776797980024717326) (lf 7584211023) (lf 7584211023))) (node (node (lf 954862087519273109) (lf 6346391609265000529936) (lf 9224173771055123808298) (lf 954862087519273109)) (node (lf 135801968418983) (lf 9372062984415078187066) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704470319301) (lf 1062964971585765458) (lf 134704470319301) (lf 134704470319301)) (node (lf 1117028513516011702) (lf 765693307895758868) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 14966579343) (lf 7527091320773662916632) (lf 115460666966066) (lf 14966579343)) (node (lf 12685058205) (lf 909815644542287880) (lf 12685058205) (lf 12685058205)) (node (lf 12765696389844770185298) (lf 6567779555349635563528) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 1056895) (lf 9076536757075279380502) (lf 1056895) (lf 1056895))) (node (node (lf 129204361732267) (lf 9371873817837565493278) (lf 135253218738246) (lf 129204361732267)) (node (lf 5839052807) (lf 1157522970835828758) (lf 5839052807) (lf 5839052807)) (node (lf 106390194915959185433296928) (lf 8707809033486695284744) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3309863) (lf 6272640672762163413028) (lf 3309863) (lf 3309863)))) (node (node (node (lf 25840603766799) (lf 3506545) (lf 7453286337776762372134) (lf 25840603766799)) (node (lf 102266796671155) (lf 9298239972726016966702) (lf 102266796671155) (lf 102266796671155)) (node (lf 936862535504150670) (lf 1157554858552557618) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16846332147) (lf 108861181181966) (lf 16846332147) (lf 16846332147))) (node (node (lf 118209782161559) (lf 8855220860888101011472) (lf 9076689890457726533674) (lf 118209782161559)) (node (lf 8120639529) (lf 8855419052257054507084) (lf 8120639529) (lf 8120639529)) (node (lf 65426781003847) (lf 141303082762348) (lf 65426781003847) (lf 65426781003847)) (node (lf 2056315) (lf 107762072190996) (lf 2056315) (lf 2056315))) (node (node (lf 160532187676709) (lf 6346391615862070296604) (lf 7453376426261984362564) (lf 160532187676709)) (node (lf 17114325179) (lf 1157515273717448718) (lf 17114325179) (lf 17114325179)) (node (lf 14698569931) (lf 91268592222216) (lf 14698569931) (lf 14698569931)) (node (lf 3326211) (lf 9002776802378071228438) (lf 3326211) (lf 3326211))) (node (node (lf 7315234853) (lf 7822203208151649861676) (lf 129755928952906) (lf 7315234853)) (node (lf 119310502125765) (lf 747687706754334756) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925349) (lf 7231790287708884205582) (lf 1925349) (lf 1925349)) (node (lf 3326259) (lf 93469494558756) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 107763146588296) (lf 3342663) (lf 9076680879959936892964) (lf 107763146588296)) (node (lf 61026049810447) (lf 8855364991469339918380) (lf 9076861049233799479378) (lf 61026049810447)) (node (lf 129207314800843) (lf 1157532867514368038) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726059) (lf 7231862345302922264590) (lf 15906726059) (lf 15906726059))) (node (node (lf 5435957263) (lf 3416479) (lf 909818391576526886) (lf 5435957263)) (node (lf 134702322573477) (lf 8043618185729653817398) (lf 134702322573477) (lf 134702322573477)) (node (lf 16174948497) (lf 1157562556342026308) (lf 16174948497) (lf 16174948497)) (node (lf 136905641205941) (lf 82473304375316) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7969822190145161576584) (lf 7526974227183351070744) (lf 9224434979833511772202) (lf 7969822190145161576584)) (node (lf 12685107371) (lf 9298140915524447191126) (lf 12685107371) (lf 12685107371)) (node (lf 9076798002144061571270) (lf 639585921259388936) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9298289549712696230074) (lf 8707809040083765051412) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 100617059377319) (lf 9371765730346996776988) (lf 129755526299716) (lf 100617059377319)) (node (lf 2105533) (lf 1157507577538592788) (lf 2105533) (lf 2105533)) (node (lf 16980353229) (lf 7748434226463977652232) (lf 16980353229) (lf 16980353229)) (node (lf 3178773) (lf 7453376400973216923670) (lf 3178773) (lf 3178773)))) (node (node (node (lf 22541666230281) (lf 3227987) (lf 9224281854147646013476) (lf 22541666230281)) (node (lf 3288719401) (lf 9371756733043346669614) (lf 1126029657402884204) (lf 3288719401)) (node (lf 114912724082885) (lf 882798996258062378) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057823949) (lf 747675610851360782) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1243039680132481045) (lf 8855121781696298680336) (lf 9076861025044543668262) (lf 1243039680132481045)) (node (lf 65424633258023) (lf 8043708259921224646714) (lf 65424633258023) (lf 65424633258023)) (node (lf 51132995625029) (lf 13557309514) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528440148023) (lf 7305658332095684329492) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14832607389) (lf 6641602569237720039448) (lf 108863597101106) (lf 14832607389)) (node (lf 4094124061) (lf 141303619682337) (lf 4094124061) (lf 4094124061)) (node (lf 14564384921) (lf 6124994647185017716744) (lf 14564384921) (lf 14564384921)) (node (lf 9445872513900345131196) (lf 9224470996535902896148) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 828759099802173604) (lf 6715371534432717832222) (lf 909835983762571334) (lf 828759099802173604)) (node (lf 125907840344261) (lf 17248190484) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967038159) (lf 891787500392595464) (lf 14967038159) (lf 14967038159)) (node (lf 3522845) (lf 9076743922658138800150) (lf 3522845) (lf 3522845)))) (node (node (node (lf 110512261243017) (lf 3539297) (lf 1107975676206366756) (lf 110512261243017)) (node (lf 16174686377) (lf 9371873826633658515502) (lf 16174686377) (lf 16174686377)) (node (lf 61028197556239) (lf 1125993376136511530) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129856700463) (lf 801718806379905038) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 47830836387863) (lf 6346436645261274316816) (lf 107763548586026) (lf 47830836387863)) (node (lf 135801968320663) (lf 9371909869724328706120) (lf 135801968320663) (lf 135801968320663)) (node (lf 134705007206597) (lf 1098993768604794962) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528440393785) (lf 7231925398996240449556) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 270365) (lf 8855355973274968883224) (lf 9076743938051301589042) (lf 270365)) (node (lf 16980091037) (lf 17248092168) (lf 16980091037) (lf 16980091037)) (node (lf 138003542139091) (lf 90169080578056) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105599) (lf 7748380190965030502422) (lf 2105599) (lf 2105599))) (node (node (lf 1053944579064430763) (lf 9372080983420424912926) (lf 1098987168515080262) (lf 1053944579064430763)) (node (lf 13826064583) (lf 1157540563022135318) (lf 13826064583) (lf 13826064583)) (node (lf 2105567) (lf 129751499767816) (lf 2105567) (lf 2105567)) (node (lf 3522857) (lf 7748380198661611896868) (lf 3522857) (lf 3522857)))) (node (node (node (lf 9961448981879765196806) (lf 3309941) (lf 801732000519438374) (lf 9961448981879765196806)) (node (lf 1482805) (lf 9371765743541136310324) (lf 1482805) (lf 1482805)) (node (lf 5436465225) (lf 1107983375673507890) (lf 5436465225) (lf 5436465225)) (node (lf 16577880275) (lf 115458251046926) (lf 16577880275) (lf 16577880275))) (node (node (lf 117659959230615) (lf 9371756716550672252944) (lf 909820590599782442) (lf 117659959230615)) (node (lf 12416639129) (lf 9372026965513663807564) (lf 12416639129) (lf 12416639129)) (node (lf 65426780905495) (lf 141303619682414) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827243499579) (lf 9076680871163843870740) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 125906229469349) (lf 6346436651858344083484) (lf 9002902928456405270596) (lf 125906229469349)) (node (lf 12819226783) (lf 1157518572252381198) (lf 12819226783) (lf 12819226783)) (node (lf 1810525) (lf 9076545756577952743432) (lf 1810525) (lf 1810525)) (node (lf 3482023) (lf 7305712376390724501526) (lf 3482023) (lf 3482023))) (node (node (lf 130303739125925) (lf 7822230229749414133804) (lf 137452510462026) (lf 130303739125925)) (node (lf 972891882211819716) (lf 882795697723179044) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16443613413) (lf 9076464695083194810382) (lf 16443613413) (lf 16443613413)) (node (lf 3506487) (lf 7231925407792333471780) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 4764803079) (lf 3457353) (lf 108862657576996) (lf 4764803079)) (node (lf 97318524510351) (lf 9371909854331165917228) (lf 15838593132) (lf 97318524510351)) (node (lf 128657491853515) (lf 1157540564095877158) (lf 128657491853515) (lf 128657491853515)) (node (lf 1126029664986939562) (lf 90169483231246) (lf 1126029664986939562) (lf 1126029664986939562))) (node (node (lf 114910844559503) (lf 5756068777307456864272) (lf 115459861659686) (lf 114910844559503)) (node (lf 134702322458773) (lf 7896125297933001785398) (lf 134702322458773) (lf 134702322458773)) (node (lf 1522266157846528083) (lf 945864784204152902) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 9298276040563618513108) (lf 6272631656766815633428) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14698373277) (lf 9297861658262689251352) (lf 9076897056040585953322) (lf 14698373277)) (node (lf 12819325107) (lf 9372062999808240975958) (lf 12819325107) (lf 12819325107)) (node (lf 9076798002144061472918) (lf 6124985639985762959368) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727732084797) (lf 129752305074196) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12215238823) (lf 7896125283639350624284) (lf 137452107808836) (lf 12215238823)) (node (lf 1450145) (lf 1157516373631746068) (lf 1450145) (lf 1450145)) (node (lf 6376087631) (lf 9076599799773481287688) (lf 6376087631) (lf 6376087631)) (node (lf 3326229) (lf 9076689879462610255894) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9740205143287027277830) (lf 3391829) (lf 9002956954059747770404) (lf 9740205143287027277830)) (node (lf 7583703085) (lf 9150404811357684154414) (lf 7583703085) (lf 7583703085)) (node (lf 130306960629963) (lf 1157536166317735978) (lf 130306960629963) (lf 130306960629963)) (node (lf 139104127393965) (lf 6567806580245934718990) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117108525703317) (lf 6346382602065745772560) (lf 7231925411090868355114) (lf 117108525703317)) (node (lf 101717107957927) (lf 9371900854828492554298) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327135043605) (lf 111061479833674) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986667575) (lf 747678909386244116) (lf 7986667575) (lf 7986667575))) (node (node (lf 10551960966121102950414) (lf 7895981166252251250712) (lf 9076689894855773044786) (lf 10551960966121102950414)) (node (lf 8389107765) (lf 1157515273314795528) (lf 8389107765) (lf 8389107765)) (node (lf 14564270233) (lf 7305586267904576503816) (lf 14564270233) (lf 14564270233)) (node (lf 2089087) (lf 6567779563046216957974) (lf 2089087) (lf 2089087))) (node (node (lf 828759099802157192) (lf 8043564129339985739806) (lf 115462009143366) (lf 828759099802157192)) (node (lf 14295867589) (lf 1157559254585868308) (lf 14295867589) (lf 14295867589)) (node (lf 14966972575) (lf 7748542312855034740744) (lf 14966972575) (lf 14966972575)) (node (lf 3522847) (lf 134150485868566) (lf 3522847) (lf 3522847)))) (node (node (node (lf 5167751185) (lf 3309933) (lf 7305676356389798494246) (lf 5167751185)) (node (lf 1378133375436881971) (lf 9298113871936450363438) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 114912858300559) (lf 891810593559330866) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826438094895) (lf 7748515294555805351950) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 30238650327047) (lf 7600833256674315042832) (lf 9076680883258471776298) (lf 30238650327047)) (node (lf 9076626847213796245654) (lf 9372062992111659581512) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002018649834406036) (lf 1157562557281550418) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13872528070710259286072) (lf 97866467393556) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1319069) (lf 8855401009271242670104) (lf 134152364916786) (lf 1319069)) (node (lf 8523341883) (lf 1157559253780561928) (lf 8523341883) (lf 8523341883)) (node (lf 16846135515) (lf 9076536749378697986056) (lf 16846135515) (lf 16846135515)) (node (lf 3162371) (lf 6567806584643981230102) (lf 3162371) (lf 3162371))) (node (node (lf 1417261) (lf 7896026211044618059816) (lf 9224471024023693590598) (lf 1417261)) (node (lf 44535120453701) (lf 141297311399958) (lf 44535120453701) (lf 44535120453701)) (node (lf 2105565) (lf 137448081276936) (lf 2105565) (lf 2105565)) (node (lf 3309867) (lf 9002758795676143108132) (lf 3309867) (lf 3309867)))) (node (node (node (lf 96217938927759) (lf 3424633) (lf 8707745999584586399782) (lf 96217938927759)) (node (lf 29140480991253) (lf 7600977391653600460852) (lf 29140480991253) (lf 29140480991253)) (node (lf 7583965257) (lf 909834887673495620) (lf 7583965257) (lf 7583965257)) (node (lf 16309182643) (lf 129751902421006) (lf 16309182643) (lf 16309182643))) (node (node (lf 31337759301653) (lf 7896125277042280857616) (lf 115460130095146) (lf 31337759301653)) (node (lf 16711622837) (lf 9298140911126400680014) (lf 16711622837) (lf 16711622837)) (node (lf 119311441748119) (lf 1157560360539963508) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204713140411) (lf 108861583835156) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 15369347237) (lf 7600833263271384809500) (lf 111063828348996) (lf 15369347237)) (node (lf 516145) (lf 891801246435426318) (lf 516145) (lf 516145)) (node (lf 6241869853) (lf 7305676339897124077576) (lf 6241869853) (lf 6241869853)) (node (lf 3178761) (lf 8707664925995200561174) (lf 3178761) (lf 3178761))) (node (node (lf 846773498580123812) (lf 9371756731943835041836) (lf 1107996566927294538) (lf 846773498580123812)) (node (lf 972891882211819656) (lf 945846092506480676) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16443547813) (lf 6567716508253387145230) (lf 16443547813) (lf 16443547813)) (node (lf 3375425) (lf 97867541135396) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 2617434119) (lf 3195211) (lf 9076689887159191650340) (lf 2617434119)) (node (lf 105015105904783) (lf 9298239971626505338924) (lf 16375513198) (lf 105015105904783)) (node (lf 51132458688581) (lf 91270270533670) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129722466349) (lf 9076536752677232869390) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7674638256168252850312) (lf 6420151563962208682000) (lf 9076743931454231822374) (lf 7674638256168252850312)) (node (lf 9002839869819446395028) (lf 9371909859828724056118) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 120410953392339) (lf 13288611910) (lf 120410953392339) (lf 120410953392339)) (node (lf 9298262528114529304756) (lf 7748371182666264117268) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 119859250970780) (lf 6641539518842936737816) (lf 7748515314347014651954) (lf 119859250970780)) (node (lf 16845889723) (lf 9372063002007264231514) (lf 16845889723) (lf 16845889723)) (node (lf 5973385289) (lf 7305577260705321746440) (lf 5973385289) (lf 5973385289)) (node (lf 114852675792889672121417788) (lf 137448886583316) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10920724719606218145800) (lf 9298113862040845713436) (lf 9224434994127162933316) (lf 10920724719606218145800)) (node (lf 1613893) (lf 1157522970701611028) (lf 1613893) (lf 1613893)) (node (lf 8523604055) (lf 882780301137838088) (lf 8523604055) (lf 8523604055)) (node (lf 3408153) (lf 8707773012386257649686) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11342585993) (lf 3359067) (lf 11006754852) (lf 11342585993)) (node (lf 11879702701) (lf 8855274920576303972398) (lf 11879702701) (lf 11879702701)) (node (lf 990906280989769924) (lf 1062942981353209898) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 9298240007368015970476) (lf 7748398200965493506062) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 12147990677) (lf 7822122127965194256400) (lf 97867943788586) (lf 12147990677)) (node (lf 135802102669479) (lf 8855419042361449857082) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704738771155) (lf 1157560357721391178) (lf 134704738771155) (lf 134704738771155)) (node (lf 135805995245751) (lf 7231889370199221420052) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10671546511) (lf 7600842268271616311320) (lf 8707773027779420438578) (lf 10671546511)) (node (lf 12685107373) (lf 801729253485199368) (lf 12685107373) (lf 12685107373)) (node (lf 67626206978131) (lf 9076473698983914684424) (lf 67626206978131) (lf 67626206978131)) (node (lf 140204578889919) (lf 7748371183765775745046) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 163830319906859) (lf 9297996769550045495326) (lf 9224317901636362715206) (lf 163830319906859)) (node (lf 47834058006599) (lf 1157516373765963798) (lf 47834058006599) (lf 47834058006599)) (node (lf 761945) (lf 9002920909869565952008) (lf 761945) (lf 761945)) (node (lf 3309861) (lf 1107967979624972310) (lf 3309861) (lf 3309861)))) (node (node (node (lf 147339658756112) (lf 3408241) (lf 8707628905994274553894) (lf 147339658756112)) (node (lf 102816619602099) (lf 8855419035764380090414) (lf 102816619602099) (lf 102816619602099)) (node (lf 122609439694991) (lf 1157540564901183538) (lf 122609439694991) (lf 122609439694991)) (node (lf 140753663525040) (lf 9002893891570336563214) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 10256777044238889312262) (lf 9371720687753653223440) (lf 108863060230186) (lf 10256777044238889312262)) (node (lf 8120639543) (lf 8855392030659290234956) (lf 8120639543) (lf 8120639543)) (node (lf 1761367) (lf 17248977012) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284664) (lf 9224173758960495902740) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 29140078370853) (lf 9372026936926361485336) (lf 1098976173398802482) (lf 29140078370853)) (node (lf 8523341855) (lf 725160913396727822) (lf 8523341855) (lf 8523341855)) (node (lf 138003676356811) (lf 7231871349203642138632) (lf 138003676356811) (lf 138003676356811)) (node (lf 3252619) (lf 7748398205363540017174) (lf 3252619) (lf 3252619))) (node (node (lf 4094009387) (lf 9372026945722454507560) (lf 945866979804856394) (lf 4094009387)) (node (lf 12101460473106039095364) (lf 1125988427595989014) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1777825) (lf 1098953083654619144) (lf 1777825) (lf 1777825)) (node (lf 3195187) (lf 7231889378995314442276) (lf 3195187) (lf 3195187)))) (node (node (node (lf 95668115996815) (lf 3187075) (lf 7748524314949199642662) (lf 95668115996815)) (node (lf 93091568025198314593222676) (lf 9371864822732938641460) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027448521) (lf 17248583748) (lf 14027448521) (lf 14027448521)) (node (lf 68727597867061) (lf 137448483930126) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 84628054252200188107194376) (lf 9372026932528314974224) (lf 9076743933653255077930) (lf 84628054252200188107194376)) (node (lf 9150418326558640242840) (lf 9372026966613175435342) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 122609976631495) (lf 6051171642093026263048) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204578791611) (lf 9224263830953043476500) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 25841275035655) (lf 9371720694350722990108) (lf 9076707919149887209540) (lf 25841275035655)) (node (lf 1564861) (lf 1062938032275816462) (lf 1564861) (lf 1564861)) (node (lf 8389369885) (lf 8707628889501600137224) (lf 8389369885) (lf 8389369885)) (node (lf 3293453) (lf 7453367393773962166294) (lf 3293453) (lf 3293453))) (node (node (lf 1062952877763674276) (lf 9371846803936382615596) (lf 9224480033421971603530) (lf 1062952877763674276)) (node (lf 1486237360290627659) (lf 141298250924068) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 909383) (lf 7748308128972945932302) (lf 909383) (lf 909383)) (node (lf 3506497) (lf 9224173767756588924964) (lf 3506497) (lf 3506497)))))))
set_option maxRecDepth 524288 in
private def p38188 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x252405a8a6ea59f12843a785d707360e3c96793290c321d3c3a98aa50eaa2a8c3a88aa70e8a17741cd83950afe0cec3909291111a0dec17382e90ed627644a4885f0222196c027847715254b3e3a78753154a1d4455385dd0bae19ec33e84d715394a4619d857f0db21c842e2c8750b83223c44644a18eaa1d4430c874f0ea62a945518aa70e8a175c1cd838f259e2764173823b0942028c2e292910db221d443b876b0eda2234430865b0b821c8419d9328a523128405187550ea24c8c31c874f0ea62a942f085dd07360e5428e85210a46149c54f8a9d152625241d6810d0a0a0fba2e2c4a101464c8c3a8874f0ea62a945538395071e19ec33f8a6f25220a72250c74f0ea62a9496789d905ce124c3a88aa70e8a17741cd8395266a2a74999933709421b6433f8a6f0b8a2d3c3d188f1005e252405e81108f4717841cd8399014117163a78755154608ec3a98aa505ce18643a2802503421f2c3e6876d0ede21843d1865b0b8a11dc23d80ff152623c4025894889431d143a8874f154e1d4c5528493259e27641739335153a4c8c28e8a9f094217b299bc74f0eaa2a8c11d8753154a0b9c30c87450bc20e6c1cc887710f61db43b788610f9a196c0d0847b004a028447853358cfa14842bc86d909764b8c43a53338eaa1d449918639083618ec0eb874f0ea62a945538a9d175e132c2648cdf18fe19fc998d32d07554cbe1d1932d901a4cae9478166a5bf1efc405c84510154a4633b85ec8f831f0494883aaa59f1d543a893230c761d3c3a98aa5154e0e5499585ed0cee4b3c96f8a6ea65719a42f653298262263a993cce3264b32c42a18cc4a6471d3c3a985eb0d8a4c86670931f8bfa337296fc67f25bd4c766318c3d0606338a98dc3f9036e2a4c01989d8a63333e4624830318d94c5e2fe8ceea62731040ed8bfca6231d543a885e10bae17cc006863b0c86183421f52df8e9e175c1cd8395071e4b7c5db8131131e4c4c60082a3262229bc13b8c6d262b0c8413353138e9e17741cd839524e2001454e8111014e2522988cc490e9e0e641c7931118014b7e3a7875515461d445538b2f0e8a0e641c780a325be263c2bf833b02521eb43b888910e42186430e89f9261f002410052df8e9e02cc4a4874f0bc20e6c1cc8395071e000c0048b5701424c3c60088f1005e27640d692df043a3124988c1f703b627e2987cb870e9e17841cd839916ae027c04588f0a61b19d4192826ca4bb17dc335925ca6170c0c93b5309893a20c6000883110b61d82983c32502354c1609f811ca60703d4000803b0eae1dde43f8776a60314141e952ff84fa059a97ec54309354bee3aa87510c1e18e297cc74f0b6a179297bd2e50ff54bd63f4827ea5e7055c1a0836107394bc62e785d107392e4e1d68589087d198e3aa866297232e4c5c8839ca5db11fc97685e4a5df199436252ed87ce1192975c66d0d854ba6181825ca5cf1dcc42752e58eda21da971c88f106d4b8612392d28f3322043cc52df832e06b296ec5d307f14b6e305864086330c6416092d98cea09b296bc60b0c794b560ac810f0bba0e72969c169036d4b4633685eca59f05a41a2829aa59b0d14123839ca59717cc2fc843c821305640844b978a6212141d683f8972b2e545cb839ca593163c39a491b82aa056448d4c2d985a30ac1ce4c07980a301c1ce4821893a20843cc52c790b61f52962d02d0bfa40a25cdcb9917360e72961c403258349640e052bf8be217b295ec2c107394aee33a85ec821f056408752b98fa620ba95bc845110d4ad630985eca56718542f652b190e61e12957c61508314ab627284e10b8d4aae30992aa8fe322543f852ab86460752431c88f0f511ff63a6865906fa218c43287fca5531d243a68622a54f223c42f52a5905e220e4398882a54717dc2f6483d8ce217b2419c895107920a642e889510511d9624d88330d121d94437485390fe214a950d25908091e6e42d879a96071d543a8874f1606193457e4b6f841608445b74a478eaa1d443a78a6d14d2186c523529f8bc2175c0038446a53b0e641c7800d04014a6e2f0839b0732027294cd261080d1d763ae8000a52f101c94ad25903854a4e10481c28ed31da43ec52918ed22032416c7d70ec700043b287628f0722043c14821910220b23e9c87310411d7e3e981630ebe1eea947c7690f814a363008cdca4f31d543a89278a5171ee43e85289a4a620aa93dc7550ea249ea923c001248e059a3c7c87f0f1d4a1e33f867d250b096c941d27509354a064228832a4ff216c418527d8eaa1d4c3a8874f164619fc592527b83de18ea93cc4350c7149de24e825d24eb20cc42287e4a4e733dc2588c8ca4e317742eb8009001a1372937c2ad17b949b6157825ca4d71f743dcc87f0f71499e3a98751072a0e3c34c9267053149a613c825a8ef721fc3bd52678ea61d442658696a4cb216c3f15263880a4986000882124bf21cc3ae46b58d6a29aa92ec7530ea20a3c34c525ba4aa0e9a92cc7d724af21144125255903a494e43f8804a4a31d4c3a785030d85493e2ee839b072a141425383d101de011405d8110a49b1d543a78a5f14c6192c203524b82ca492600092478f7221fc3ab524590e61f4a921c5eb24831414255523f8c3e188458d47c591021f1291ec2c70d8948ee1808256a47311dc11d8658a46f0e641ca818f035d) (ReplayFast.packedGroup 6 0x1a8434c86650cd6318c1588ce08d431d4c3a785e90bde1b1467582b104d2319a1acc67b0342035406480a305ba1d4c3a886cf06b21a6e35085e90d351b3e3a987510e9e1d140538b0d25222c2a1acc7530ea20e541c78359053219ac34b85ef19b10d663a987510e9e17742eb85cf07360e3c2fb86970cca19a42898131134508de06481a1019a0f7c06a80a30b9e0e6c1c383590d9e08dc0a446cf8ea61d443a789cf139a272433e8cde846f028c1ca838f046e151c15145c38ce21b122a3c173000a4c445a842378342028c06480cd01aa0f7c1ac854705ba1d4c3a78237161602a454542378192028c3a787450bba173c66f82370cb621843b6881510ee0f8c1f086d7096e0ef435185171609151e05187550e9e175c1cd838f1612029c09889a687bf1d543a785cf07360e1c23b847908de272c47f8aff00f205221acc5dd0bae137426b82dd0eaa1d3c2f085cf07360e641c3835907be05244e5823d013a23321efc5dd0bae13743aa874f0bc20e6c1cc83df139608f4466800701410f7e2ee85d709ba0e7c3aa87530e9e0f8c40b876f10f60f7c5918233047a29ac03b890087bf1d543a78745072a0e3c36c823724fa2a2493882a2846f1d443a78233046e08ec11e83df0cfe240c03b8a6c87bf1d3c1ca838f07be01dc47788df0d9e23421efc74f072a0e3c51789eb0d9e274a1acc39f0b9e0e6c1c383df06b205221efc7550e9e1d144e583e30cb6205443c886086b3018c249839f05ba05443aa87530ea21d3c3a283e31022205440b87750eda1dbc41f878b10c221ec049865b11fe2c945918b1506b201e436c849f0e2e1c6c57f8b1d0b2e151a1d7c00d000e06da1bdc399072a06bc00281b486b3018c16e81510eaa1d3c3a2878b0ff6024c1be88ff06b201dc53441a18eaa1d4c3a8874f0e8a17742eb8aa715462a941d78a9308ee148c2e187cd131e25240a882e9034227e411b861d0cb621843b687a1102a1e8c07f88f107c506863a7875515460dec3a88aa703420f7a478c39f014613720d0c7a30e9e1d4c5528751154e23c433f8a6f131e2524174875515460ebc549852308ee0dec2f085d707320e3c2238201073e05740b483e313b2206c11d81a10f9f1dcc3e748f18e9e1d4c552898f12920ba43e6875515460ebc549852308ee0dec3a88aa70e8a17842eb8ce90db2186c43d8a9b0ede205c3d183e3073e111a3d1c74f131e25241d78a93004a00c43d188f0931f170c3a78753154a0ebc549852306f61d44553874507320e3c4c792cf153a028c05e8a6f066e0b9436c887504021dac0ae92f4953b1f341bd898f0b8617742eb8a9ca59f263c3e685c306f61d3c3a98aa50ea22a9c2ee85d70cfe29bc05e8a9da53a13724c7c74f0eaa2a8c1bd8751153a2a9a3e6c74f0eaa2a8c1bd8751154e17842eb8cd90c362a6c223867b0b8613443a7875515462ebc3a88aa706f6336430d8a9b0c3a27e42ee85d707360e641ca838f040204c44c787cd12924a7c08847cd82ba1d3c3aa8aa30ea62a941d78a930a461d1417480a50db229bc43d81690ede27643e6823b006606822e1c74f0eaa2a8c1bd8751154e170c94e8a9d93f21b3630e8cd88b871d3c54e85d70bc20dec3a78751154e1d5455183af1526170c2238a9a8b87186c1d08c82875f0dec3a78753154a1d545518751154e17842ee83af004a170c54d861b0d9a2a7433e8ce907f22a7e3a98751072a0e3c2fa86a10d2e19ac0058813801a0a62367c16905451b361d983af004a17742f083f88b870ebc01285e10bba0ec41fc43af86f61d3c3aa8aa30ea22a9c2f085d71026186c54d86cd075e170c22346cd8e9e1d4c55285dd07360e5417482e50d9e252453780b902210ebe5a7874f0ea62a9454e85210ea22a9c33e87450db221ec3b787cd0eaa2a8c409861b153618744fc837b0bc2175c1cc838f0d9a111c10083af02ba337c0d086a102d22762409c37b19b11b3e17382e913b2013c4a446cd847608f44ec804d11e1170e1bd874f0eaa2a8c3a88aa7075a0f7e54d861b19b10dee3a78753154a1d4455385dd0bae0dec2f485f10bde1b145968ce119be1b3c33e867f0d9a2a7453784dd0186028c05e898f129215fc19d83df094303fc409879e87bf1d3c3a88aa70ea62a941bd85ef19be19f454e867f14de17c42ee85d709ba02f44a485f30bc20e641ca802526350dee99186190e9e1d4c552875515461d4455387450bba175c2e7863909420dec2df85c30a3a14842918527153e2a745498949075a134c26a867b016e02f44c78699067619943908513111a04043b587a310be23c411e865a86f712843aa8751264618e43a78753154a2a9c2ee85d7259e028c1bd867b0cfa19fc54e8a6f09a602f4061839f075a25244c78a9302a215fc19d83df10271dac3d4812887bf1d3c3aa8aa308ee1d4c55282e902a21d142ee85cf0f3e204c43a80fb07be1b5c06484ef0d46144c54f437b8c321d3c3a98aa50eaa2a8c3a88aa70e8a17841cd83992652263c2bf833b25221c841bd82e705d222344ec89490ed6217c32d847708f62a4c478804f01414ca696780a30eaa18643a78753154a2a8c3a293290db221d443b887d0ed61db43b8888d10c21e9499a894902a203fc01287a311e24cde11e847b0cb54cd63a8874f154e1d1405b80b5153a29bc2bc9333866e1c82994c2e905ca)) (q (ReplayFast.packedGroup 6 0x3961cc8395036d023e2ee839b07320e541c78387011e49f4086408f90ea1d3c3a9875516461d142f0839b0732039458a851d011e23fc050804913be0b9c09b86d6811f1d3c3a987551646039458a851d10921ecc3a88b250afe053c3a2813506ea0b7c0d080e3139616842e3808f027904d643a874f0eaa0ddc54487531646039458a851d0e8a04d453681370da904d63a787550e8a21d43a98b230a3a17741cd8395071e044400282a30cf61b62072c74f0eaa0ddc54487f90ea22c9419d814f0ea62c8c3a285e107360e6407280e71396068416f835b06fa04d408080a111fe08e411a89df1202288209ac74f0eaa1ecc0a785e10bba0e6c1cc8395022249bc47f809d00c604d2937c7550e9e08e402189de86ef1fe43d9879f0ea21d3c3aa8b250676053c3a98b230e8a17841cd839905ca49bc4af92910b7614742908523162a2c2456a92cf01ca039c4e581a106b60df409e8063013a0ddc47f52cf8bba0e6c1ca80bb02190dde3aa874f0bba0e541bb8239011a277c09e804f1396039408752918e9e1d543a98b2305ca1d44592867f10ea1d1436c413790921ecc3a8874f0eaa2c942bf814f0ea62c8c3a285e107360e6435781a101c6272c2d085c7026e018c047809d11fd49f600192d4a4eb177400583f8a4df0b940a78527014a03ea2e1c7530e9e0b1c2e14b3b86762642597c7530e9e4bba56bc7530ea2131c3348696959f30045db827718d92b3697b837c95172c240618a8894eb17842ee8399072a06d41fb895294db1d443a78755164a1d4c591867d0cfe2c2405e8a888fdb22543f649918e8a17842eb888d0e42186422340b58bba178400583f1132202d43a9874f12da2b5c5668cdf0cfe031453a49db994232c42258cdc93a7039c08749c98cfe4cca4c8c00b0ea61d3c2f085dd07e225b44c88ad692db25b463f49918bde02d41cc839514da1d3c2ee85e107e22b342658297083619ec3a289db194231fc66282e7074a20143ac882b09321474273929119c2264433289c8816b1d4c3a8874f0bc217742e784ad001602d433e800307e2337c2f786970cca19a42878ca118fe2d3c6708cc507b2139c567490187320e5496940b5801602d4001874f0ea625842f085dd07360e641f88ad70142274c48040b58ea61d3c05a868301722a2a05ac7530e9e02cc4d4833b016a15e40518745016f1c8444887710f5a04a205ac7530e9e053c0a889a912c202dc05a8b2f0d062a2a582c8950f612bce24c8aefa4ea0962468c7530e9e2342572cbd518ce0e541c382d519d62a9615881a0954717dc34c499d8ea61d3c1ca838705a20b4c33288d18a1a1b0a14bc8d100060a5a4b6c96d169d23be3aa87510e9e23bc4ce8b24953b1d4c3a8866b05221a6254dc54326152a4e96f83a894ff17ac34b4949814223fa14bc175052e2524537c0b90ea61d4405d869a92930e641ca894914db00240db49498bc217741fc87510e9e254c66c861b15b2258c4a489e0852f1d543a88399071e18fc2f7864325f60a5c0fb4a47991a108465f40b78ea61d4405b80b50d3527e64b086af12b927663a8874f0bc217741fc8ad913a700c45a749cd8ea61d443a78b270d5e2c624e4c7530ea21a640618696933b187c513498f8eaa1d441cc838f0c7e17bc97d81f691df1d543a788ee92db0f6465049538eaa1d3c4af89df15aa25260198b4e91e331c49378c2491df186c3108a2091a3134454f48cd9976150c67c46cd87564b7c0b245478cfe02945db417582ea151c1cc838f04021b3243dc02f169d21961c782008d9b151c3a7875115ea1d5457786cd1419205e02381b68fd31d4c3a885dd0bae1a6434d866909a91c662f0839b07320134050471785a6071e15781a082eb151c3a9874f15e61d4457a875515de336430e8a0d038e17dc0ba8716838f0e3c2a383990e9e1d54577875115ea336430e8a0d03fa071c66f871519c64ad43369320838f0e3c2a383990e9e1d54577875115ea336430e8a0d03fa071c2f6867b0e9e1d54577875115ea151c66c861d141a05743a98af30cce19a467188170e3229fc34d929d095a0b9466287450bba175c26a8c7f01460eac13f88050fd21d643b5882b10ea126428e86d8902f19a4662874f052e2ebc3468a9f15ca12cc63f41c78e9e1d54577875115ea151c66c861d141a071c523864919b920561d387cda5be058a321c7550ea61d442f786990bd618e22a3c7510eaa151c31fc6430bce18fa2a3c6190ea61d3c579875115ea1d142ee85d707360e541c78547000a05cc0048a7f022204c433f82e512a626743b7c5272521151e30c87530e9e2bcc3a88af507320e3c0fb92fb0bde151c38bca7f0cfe337a350c04707f1151e3a9874f15e61d4457a8745072a0e3c15180b9018a02fc4a98ae5133a149c174867d25210f7e1cc838f06b305cc10042378342033405182dd0ea61d443a787450bae0e6c1c782370cf60d644e789cd252204c44b64359846e19ec06481a1019a0f7c1ea80d501460b7407985dd0b9e0e641ca83590d421a342a3925d04da046438d87170956145c3b78b5b05662cec3d1c1b703291dbe2e780c9070e0e6c0a48399072a0f3c03e8079032e06bc028471b8ea61d3c3624547872a0e3c2a382988e2f1d4c3a787450bba175c2e784d50a260e7c58b86cf8db20f8c43d8865102d1a860d087530ea2) (q (ReplayFast.packedGroup 6 0x2c8c33e867f151502d63a787550bc20e641cd80a111fe175c1c78079134e04c45ab80310166257a047c74f0eaa17841cd838f0bae01e44d39275026101e63a787550bc20e6c1cc808f014223fc1bb85e100f2175c072843e811f01e404780c90ea21d3c3aa8b25067615fc3a98b230e8a17842ee85d70b9e009405a8b09017a257c29382e9025219ec09b81751726110c21f8619098e1c84446876b10ea1b543518513162a13ac27783d1193104de3a7875507320e3c02c8a21026e001410041378e9e1d543a88b250afe0cec01280b516120164510841b017a257c3a98b230a4e0ba407f80a5151204a433d808f01921d141ca83870c32263c390925d02d222343b588750daa1a8c16a81a1032a0ac41598c0a82531d443a78755164a15fc19d8025016a2c2405e895f0ea62c8c29382e901fe028c2ee85d7000e137207fc14f094102f603c808f01921d443a78755164a0cec2bf814f0ea62c8c3a285e10bba175c1cd8399072a0e3c0868a6d017a028c54481290f561eb43b687710fd6224413f872102ba1864100835a816b1d3c3a98755164614843a88b250cfa01e404780c9067615fc0a787450bc217742eb839b072a04dc4af810d014604a43d587ad0eda1dc441c8891097a1c841cf843f085605d203cc08f01921d443a78755164a0cec2bf8753164617741cd8395016a009403c8b09026e257c07f810c826f14840a782e9014e128207fc003016901e605a87550e9e01e458e85670ea22c9419d857f029e1d142f085dd0bae001c26a84d3014619ec14b8129088e1eb430c877111221c8205ac7550e9e03fc05a8b0881ff1d3c3a9875516460e641c3838f072a023c06492d512be0ba429385e10736028447f8751164a0cec2bf814f0bba19f4053813702521dac3d5879f0eda03fc41c8031097a2b541cf83f8816b12b43a7875507320e1c1c78395011e032496a895f0bc20e6c05088ff00f22c742b380b515aa00c45a58055093605d441580e50eb22d0c40283aa816b17842ee83b307f101e604780c90e9e1d542ee85cf07360e641ca838f070e14f42a285bb0b7a165c2cd859515fe272c58a814900c601e403e845d11fe29a42888517046219bc35184a9016a170c2a592d514e9152e04780c9029e1d3c3a9875516461d142ee85d707360e540128003000e024c08684dd0f16257c33d876d05d221dc36a40b58eaa1d3c2a28595162a023c06485dd0b9e165c57f83870736166c4e5814908ba14442498751164a15fc1fd85bd00c601e447f807d14d208c42e28775107e152c37385170cde14f425481250242175c1c783290c2a074420b88370c6a07bc21a926709ba000c05a45c5811e03243a8874f0eaa2c9419d857f029e0e641ca838f070e1e1c3d380930252009407a92d512bd151629e8125024214f404780c9024a1d543a787510bba175c2e7839b07320e541c783870f521a34190811d0292151408685c512be02940538a891612097c13181a101aa2c544808417106e10d426e869524ba07dc31d49018ea61d3c2f085dd0bae173c30686c50a2e117420983cf0ff30ecc22345458a7a1ea4346832107f61d443a78755164a0cec2bf814f0bc2175c1cc838f014604a43d387ad0eea1dc441f88910a8a124c3fc81fd144200240058447026920de2f085d7082e039422347f98ea21d3c3aa8b25067615fc3a98b230e8a17742eb86190c1a1c8420b867b0cfa10d42698b088d1b023c06481250eaa1d3c3a88b250b9e0e6c1cc838f070e0ca430a92af0d1a171408e814900fa11740e880090006080405ac6190169171604780c90eaa1d3c2ee839b072a04342e2895e8d1b023c06487550e9e17741cd8395071e028c086895f014a029c5448b0905320a742fb868d0bd91ea629e83fb011e03243a8874f0eaa2c9419d857f029e17742e7839b072a0e1c37383250c221524383883f0cda19cc3ba82d50a261e9c0d08b1502520354051810d12bd17163a787530eaa2c8c17485270ea22c9419d857f029e1d142f0839b073204a43d4876b0f3e212407f85c7004a02444a442358b8a1b52072c7550e9e002c00383b1076e2b5458480e5046904d61c7839903ee1d543a881750c7e23bc989408f8ea21d3c3aa8b25067615fc0a7875316461d141ca838f011e1dac3d4888d026a20dc30c89c90e422a2433d87f9054520de3a78755071e0e6409a82011442178441b839b00a623fc94f80a0906f04d43aa874f07320e3c0ba8837040201645104837826a023c3b5888d0ea21d3c3aa8b25067615fc3a98b230e8a0e541c78619131e27243908a890cfa0a8c0628b08826b001409a47f9814604a21adc44311de05d213fc67f05ca09fa09ac7550e9e023c3b58137161217841cc839b014223fc3d485dd06b604d41fc83ad06ef01540ba41358e9e1d541cd83950bba028c088895f014a2a242f08399014223fc09a895286b71d3c3aa8751164a0cec2bf8239829e04a211ac74f0eaa17841cc839b014223fc2ee839502222cd4018895e826f1d3c3aa85e107320e6c05088ff111a20dc3a88b25067615fc3a98b230e8a175c33e85210e42186407284bd00aa0e7c223817481cb1d543a785dd07360e5405180a70222257a047c74f0eaa053c3a98b230bc20e6c1cc879f06ee2a24047895f0a4e0ba407e8025014223fc01789df01ca04d60b480531441) (ReplayFast.packedGroup 6 0x4e6006813886f708740ea4139801604e21bac1f7087e18fa14bc399072a205a09cc03119be2fec3a8874f072a0e3c09c427f8c1e17cc93d42378cde494211ac00707dd04e65d782a304fa2a32071c0310ea21d3c3a98b270bba175c1ca838f054613745468681161902f6433884d0f19012e1d98a9e806302f41cd85d7071e04c4018403399422f4c2748cc480631d3c3a88237151a02f41cd85e10bba0e641ca8031009604441fc896315b22d3c01989e102da06da025c1390ea21d3c3a98b2701c6149c17480251356053c33d87450db221f442687a501fa032443b8879109602f4018804b0cd231fc5d78237151a17842ee85cf072a0e3c05b83ef1942049c56c83d70b8e13b41bd8b19034e145c91e829882731d443a78753164e19ec07182e90a4e1d1436c887710f221840188c7f00f217842ee85d713c208ec05b83ef19422b641eb865b0c3210ac2238af481c700c42f085dd01c602dc1f740e38e9e1d4411b8a8d0cf61d4c59380790e8a2b6423b852301c6278411d82e70db221dc43c88610cb618641ef88ef253e2bd2071c74f0ea2010c4b1404b8ea21d3c2ee85d709aa03ec58640318e9e1d444d5814f017a19ec3a98b2700f21d141cd85dd072a0e7c09a804b15b211dc2918cc50062009414b83e306ea0b7c174881110322a9c4b18895109a04343d8887d0192039c07186d11632273c271813880631d443a7839b0bc217741cc839502222d3c4b180310142240a025c74f0ea226ac2f085dd009602dc1fb404b8ea21d3c3a98b2700960b9c17489e1009e258a025c7510e9e1d4c593804b12c6149c1f48025026a053c05e867b00f21d142ee85cf175e331436c80a710ee21f45868879109a0eb442587a515ea03f423a857d01924ab42888b1880970fa409a82350ea21d3c3a9804b12063314650827f19c2199434b83ad00aa2bd213fc7510e9e17742e786a309ce143c58c42378ea21d3c4d5826f046e09fc4b1429788ee148c367427f846a02f43f4839b072a17740038110846f02f40528bae846b17d405e87510e9e0e6c2eb838f0a4208d40988a2715ea01644d540fb975e31fc2598cc481f319a493340bd800602dc3a8874f0bc217741fb8ad9001625b205bc0bd016e0a5c0058234816f02f43aa87510e9e17842eb839b07320e3c09880b701f205d431f8169013a028409f874f02d2001c01e80fb026f141407640f9846a1d4c3a88395071e09fc1db800d05321a6a05bc5d7017a0e3c1cd813101f204dc05b81a1072a0e1c11a827f05aa19943a985f50ea208da13fc5f50ea61d443358237876e1a5a09bc39b072a1774086838f0bae04c43aa87510e9e17841cc81750c7e23bc5d88bd5026e03ec00380a116a203d445940fb91de33245d8874f0bba175c26a8c830966268402c8a1481f302f43aa87510b9e0e6c1c38135046a05d431f88ef1906108c65a8567023a12f40a440b787360e542ee810d017a1d3c1528b2f016e19a409a823502ea23bc07d893d0ea21d5411a863f02ea0e3c2eb839b02621d3c07d8bb115ca2f5492e80f501f204dc007823711be01044ff42358bc2175c21f84470c1a0dda09ac5f515ad03ee3aa87510c7e2b9492e826d064204d205bc2a5165e0e6c1ca85dd021a0e3c2eb8131017a19ec03c87530e9e173c28980fb04fe147430e80b7135208d44d1451d8ea61d3c5128a17046b1abc2cd40b7854a2cbc2ee85cf0a2619ec05e838f0bae0e6c0988395021a03ec13f81510eaa1d4c3a8874f0e8a08d405b8b17014e03545858bd509aa16f431f427f8ea21d3c4e6859b163108d63a286d481f701e43a987510e9e1d1449e891912c2258c4ae85c5067215fc16f861d0a3a08d439040bd87320e3c29080bd03ee00242dd40bd8a4219ec2f085d707360e641c7827f01460a5c00480bd0006002c10080a1087e1864316868d019229bc3ac80790ea61d443a7874502a21db405b8b2701f6240a3b6c0790ea61d3c3a289a9118603ee17480fb266d02de2bf833b016d1dae44885bf909a1eb207dc1510ea61d443a7885f10c21dac3b687a101f616fc2938b27167626a23acc0790ea21d3c3a288b31232258c23d823d0afe0cec32d92a713211b56174876e8d1b17742e7868d255e159c1e985130d2b19942f6468d8b9e0e6c1c3845d0812052408e427f8a4216ec13f45c58ea61d3c4fc45bd875a0f422ddc173001a1fa22cdc0d517b909fe1c785210ea61d441cc839504fe080431685ed0cd60a6434d83b70fd1152e2fa85ec8a8b14840e485ec8a430e641c785f70bde080225ec7530ea217842eb845d082610642f385eb0c1a0f3c3fc869682531d443a7812889431dcc3db43778eaa1d442f7863a86b71d543a885ef0c1e18ea13fc399071e263c1004169826e230c02c88de826f015402b897e811f306c67082af18c501e63aa874f0bae0e6c1c78079134e04c4001808e8253182c386408f811e1d3c3aa8079134e03961c785d7073604c405ec7530ea202fc060869a811f023c3a787550bc20e641cd80a111fe02f42eb838f00f2269c09885dd16ae022c5c380e512be00c456a800b087e111c1f8860d08ba106408a808081cb1d3c3aa8079134e02d61c785d7073602cc098408f871e175c1cd874f0eaa01e44d38131052e02f404780b515a902f61c785d707361d3c3aa8079134e04c43a88b250ea6)))) (q (q (ReplayFast.packedGroup 6 0xc341354a27832e064c0a28a2585da0b5218fc313063d288613d8258863f0c7c1ce4a178b260d3c0984a15860207024ffc5c10e3927e60d1819293d3211c3ee49e586d605224f0c08b00bd277e148885a93b3108425983aa93930a940cb49b9a07e07744e489b922a9273e20389cd89be11241e949b98cea336c66e8325261a216c18c82c5056e09bc4dc8fb502ce13ac3dd849d138e491429e8013037e37441018193024206a41a3839c9393077430191c3139223fe8c8842111fe11241e783d5074e201c4069245251e22024e4c1dd0c06470c44a89c91f6a0ac44d389cb80163c624e4c425080611241e783e507d237444b08e79027e1db404082190141271e3ae8001248a1ee4422c1c102ce0c0442249b9905e20ac92287b9110126de1e7882f08921f4c20349ab80261d8a4d4d2810f7d269e13b8952934712d413d8af293430a944bfc197032a080c0cc897e9323254c0b382a50f76065c9228203037d263e1ea8449079d25fe3af81be92c712cc42a49618022022c3ae877d00bd257e13c895384b22526935816692070b140cb4901858a4c3247fc1dd0842100c44ac81d104e1ee4447c7691103058c0df887f8332080c0c9454b8cce152a439c4b1093121b6147885a90d70784212862690b719d4192826a90ab1264428d2890755213e33392a2909b1094201484584de09aa421d257080d1ad632b86b48b7717dc2dd48038e9627223a6c2f325991b5e3a586d68da71d2c369465b8e9a196a07ec15101f91c763a4871c8e3f1d2438f47f390061fca3d7c8030f5d206642688428feb213440c47b5909a1ed23adc7f50eb51f9e3fa87e68f2f1fd43cb47818fea1e023cac8450f291dfe422877e9083223c4204609912a1822425c85b10d91e4e42d8792909321cc42a477d90e61df23bcc8810ef1211e43f886a8c13214430445c7909e171a3ffc84b0b8d1d9e42485c68eaf211c2e3437d8ffe0df2000c75700011d6e3b38000829b1d6c000413b829a04ea049c153012504f60a6813c90ef184443b45238e9e148a290c7510a41038e0ac80e291fb12145c948f18ea24b22477c68d160502860ad80a08137056c04d409982b6026204fc15b013d02760ad809c829305540a446618eaa198232fc7550cbd19763aa865c90f31d3491c411182b20442085c159021504360ac810c8ff7183493c47358ea21cd2372c7530dc91d0e3a787428dc71d4c37146e18ea61b8236fc7530dbd1b763a986dc8e831d3c3a047338ea21cca398c7510e611cbe3a8872e8f97067c1be87fb10f21f2a474c25d08da0702473c7130e1d20061be85c725ce20023fbc7f706f91f8e12e81c308db4b1c3f14467827e0202116c46d0b9a119a113c227070608b23edc8950fb52396152825c91c332842ff8cdc87ef0fbc00383f68fb3184c3ec48258dea4adc41248df843a1db23b0c7610001230e10e81968f6f1edc67046d5864e0f8e3a8874f07c51b4636886d90da9221603c87550ea22212446c71519bd1b563a8874f0da9221655886eb15f902d605a811c90fb022c03948778ea21d3c2b5866d0e0d21d629e830124ed1f663a8874f0cea1f6205ac0b501d51e9e3d38c2890c3271c03388fc90bf159c20c483f8cfa296241cc7510e9e1594383483790b6221240bc67f159d20464748069137520162b587068ff3328467084e719891fae38a80308fb30c8c384439b81da0e6c03f476f870e0e54169876f19c51ede39c81a118360acc5e946ef8dde1b643a881a10dde1bac55047b18eaa1d4403c8b1b0dd62afa3d6c7550ea201e43748afc8e431d443a787210db22af43748aba8f531ce437a47758c3605d2390c7510e9e1c8455c439b873617841cc87748f4f31cc1568be08f431e843d48ca88f431e9c3d047ab9602292c3268afa8f5332642758bca8f4f139c2778bce8f4b135434b47738ee62efc47882b118151e8666a84e917b91e7e37a92a509391dbe3b78ce08f1b04fc078478b827e048a3c3c68d0eaa1d3c558864d15691e163ec86f50fea22223bac03d01411dce47882af05662f1a38bcc4d07320e1c1ca838f180e1c5c6164771947e1bac53343f58ea61d3c1fa476f99ba2f4c631873915490fd61fa876f0d521a9c519476f8e9e1d4c1fa81a10d5e29723b6c13f010d1d660eb863a811f0e541c382d3011e0682390cb0f0dd62c42377c75103422a3c3748a908db31bbc37680308dab1b4457c86eb15ed1b463a8874f155e2ad43748ab28d9f1d3c0188a630dda290a35ac64b11ce01a44dc469193d2192c4f2468d8cae193c03c468b91c223cc03688c88cb31964465806d11c91966034806b136d18b65748ae70c3a28122e2c0750002497c3c245bd8d161a442f6459b81820d2c09845238b561d0a1faca370d6a296a1f9c3f30bb60fd2290c34f0e65147624285830bc913b63a686588263055c09844e38ce212aa25ec52b0b5e11fc2f24477871a17641cd86fd0e6511d613c827d1da104e633484cb0951038e297810c80630e3c1ca85d70bba0e6c3a78751006204e423a847709ba038c5868131135602ac5468005054511de001847481c711d409c8031176e001407144758e9e1d441cd80310ea62c9c2ee839508ea258c08880b9151a02ec586868119bd11d63a787510bc20e641cd80a1120604e44ec43e38cda1c221efccdd0416306a1ebc00b175d) (ReplayFast.packedGroup 6 0x2cdc2f487510eaa17ac31d816b01f51bbe3aa874f26b6290a07dc0fb071e0e1c59b827f065217a43a887550bd618e49ae9353073e23842f085dd03261bbc33c93570edd1bbe0c9936107a20f3c35f850d0812306c6718c6317a60ab437753618bc217749ab4b3799ba2cdc0cb8c0b8c02306a3b7c3d10a0a1dba59bc38f0bd21d443aa85eb0c760e640fb936d054a4d742f487510eaa17ac31c863b01f64d4c66e81d7083623849b883d308ba2cdc0c9860118152d9e07d85e90ea21d542f5863926ba4d4c1cf8cdd0c76075c20d88e126d21c649b7937503de4d8459bd37107a206641ea8047074e201c406877d251e058c5b389e1166d4dd62f085dd07320e3c0fb8b6f034e065c1fc937387a24dc635f934b0a0a19e29b7c5e90ea21d542f593690c760e641c7936d02d607da9b6c5eb26d70c9c0ea471988ba020c38c83cea6d3064c9b3d28d1835302e6058be912be308207dc5eb26be03ea9b0c19707320e540d74a5794aa295c514c67f14514d1e66a873919ad03ee470935d26c211742f487510eaa17ac2eb839f0bba4d4c33b84d30cea19c466e863b0e9e0e641c781f7001205ac0c98b6f19c6338407d873914b12dbe1cc8395071e0e1c5b79347180d4d96628873918994d8e2fe8cfaa6c30e7c2ee88e1079e17a43a887550bd618ec2f08399071e4d7c9ab81f6a6bf0c840ea535d873e1d543a885e90bd618e42f085d7087d4d6e3258a3ea6b30e541c782990fd14d469a88cdca6a719943338cdd26a623829abc00507f14d560b58192a6a702dc9a8cce3269f1ce46704a358c8a28d2941c3ab101a20243f3927f04ba1b6424d4b1f8ea61d3c0188b1f0cfe19f49418258a69b1bac943534b8bba173c1ca838705aa19dc289534983b61ee40b15347841e082c5b546918eaa1d3c3485345883618fa508c68d0eaa1d4c3a78a650c9629aa507c5f30c710dd63aa87510bc2175c1cc838f06e927ae0fb863e8d23283c34889ea941f1a343aa874f141e19345085343860623a23fdc5f10ff54d0630684148cb708f423d88670cb54cfe17886e2851b19d4146533d848a198a99dc227045209040ca5339809e0be40884b7596e62dd42f24d35802a007c69a53378ce615a42545335810e0204999c24301414ca600a801f1a6d4c8e10189c8a6370fe42e68512a5ef112c20152f586d20b52977c3d507a12f465e98bd107394b9e2758a8a8f0301843c08826a5bf199c92f52d381d614bc08852cf8bfa28ca95ed245177d2c5e2108b0b875610142568a8f8a7a12a2537c2a5032929a641681c094b701843be875c851b0a341354a338ab610940f0800d2322336c66e8a5b0ce618643518b0b151e2c940df81c104062c5c51981930bda06940d1856914de490c5344a338326065c0d28a32962f0c042f385f70ce615a4388870f09522c342d8858b162d28ce0d18a3325794b362b48b0ca593069415b8194a58f00644fb52b7868a08fc1ce52ad802227da953c53d08094a8e41681bea53f12c4344529189623ae2584c4b107470e8c40387d30806112458483d2946719d41438a32a4fb00049298bb0a4f7092c331527981d614bc287527582660382937c481079d49ae00a875aa4cf1f4c202525f851e09a2928c4df07a548f655389d8a47304940304bd589d62f5265ac4b717610e8e1d183d507a22c2626f8b089953078402f46fb8df61a7a650c49919330f5426f83d094b72c2c52d920297c311f42344ae595ca209a472c8e5032d2f561588a8a8ab717f42ad903e979712b42544bc790160eaa5dfc0130eb92ec621083aa9727080c0e14b1d802627de3ae8b010fa62c724f8c25d137349943b048ff86d208a22adca8f161607744dc88ff19b63374351855b095a13242638f19243e09f497f897f0f761ef4922884b037e1a1c10186ab0d4a064c1768007036e0e0c1c58247054627dc4f885b10e852256387870906da148a2adc673094e12a4279853d0ab60f941e78449112a101a5c3c7110e0e0d0c39a4b51831e25fa5a5c2b104b926e64dc920296771eec92281c088db070416dc46d04b50b5e16d838105ad2cd629e84a9165f12b4593caa70755131626284a8964b1f5c591c80b24ae0e9c58ec98f08052af63028abc8ab7153c2ad85e496331c3c58bc73506fe1d0a58ac60520e92c463dc8ad8961f131c2534b0d8ce612aa585c60521492c2624c882f10561f4c9298403131e0e8a581c3d5079d2c0655383a695ff004c3b04afd8efe0182574c4072572126a4dcc5fd13722ba257dc4b509312be695c840695ef20c424c4af5874e017c3c0880c95d3181455c4ae58ed206fa386c3e5079d1c2e38685eb0e152b660cd816295af083c0df4ad58bfa3f5255fc0171a5d2af630185fd21092ae62fe90a4956b1ed41be4ab18a7a1272557d25508052a9e9298000954b07740b34aa1841206fa54fc1990329296e52d8a8f8c06470a546c7d7037d296e52d89b8951703d400980df81be1e6c3b04a5b94b600348c8842112c62a260048f1894df06e473c8a6f040608a41b481bf032a1f5c0d38dd114eb00443b14a6f8842064c0d389611ba129b63b187e504b129a67da819703260b540d3836b1ba2021c009844914bb1d6c413840294b7137c27583d107a63ed4224847f03c2109420188270ed206fc10181930346069c6e880a112c239e409f807e9467)) (q (ReplayFast.packedGroup 6 0x8dc269812914b2191452943df8b3201344708c3d041e0f7c5be87190325023e026860d011e17b22ccc27f17f60134306808f03a207542a28cdf009a1fec63f804d0c1a023c2f681d10c6a105c2b38cdd009a1834470808f0bda074431a841703aa15143fd85dd0bae134c29e81d103ae331425885990f7e059c13780fb0ea61d4452b4599a502202c2cc465b8962125a2ccc4b10752326424b404d99ba1d543a8808f009a183c2f685f10bc2175c21f863f03ae17bc13f8c0b032e0a949af8cdf17f6257c631439b8846258a026c83f06ea013404785f30bda182c67141198eaa1d4492287d3080e10143468118838f17cc2f641a18ebe0702026c04d19b9046604f81be81cf1d543a88770809b071c047804d0f4e1c6a04fc1d7268901369a7883f0bc20e640268375000a0282026c39b11c2023c41f81c701ce013411b807f027e0464254809f034249c41ba41a18ea61d44516409f84be065c3db404d846e0e1c2f085cf08d24c040a4804d04be065c0d0929b0cb62dac5c582b316c501362e78387029217841cc839504d20b640c983cf0b32196c026809e8cb71d3c32d8811149d196e3a7868d10c116662fe8b8a81cf1b9c1cd81c70b32097c2eb85cf0ada20fc47080e70cb60f44350c5e10bba4d5c1ba465b8bae173c2b685e107320e3c32d80e900fe047409880030141196e2ee85cf0f4e144a1fec0410141039e018883f11c218643a785e10bba175c2e784690f560f4c0738513058e2dbc5318a2f149e10fc05b867f02ea0ff465d40e78f5600c403c874f0e8a0b1407380e916de25044dd8a63145e293c0a885270b4615d440184710b821d9a2ccc08f038e09a441f87550ea217842eb843f06ea05cc31f439b838e023c13681c70736023c1358193107e05b41ba439b8d42196c37388e10bc2175c2e78395070e0b642cc820b0d9e15b4980850508d204fc1cd46a18dce23842eb85cf0d41196e0e3808f07320e541c783870cb61c6c16387178c02301a32dc5fd1899071e373883f11c20e541c78387119a196c9b2871711c6065c62482d514520a6c0e3465b870e0e3c1ca8399119a30b461b86e70652023c47087530ea21d3c2eb85cf046e1c6c361856d18760a9426f85430f6249dc24e88350fce0964137865b163e4c64516c5ef0d31196e326865a919b1b9c1c783870652023c47087550ea61d443a785d70b9e17f45168a35046e1c6c361856d054a137c4668c5b195a4c2c37480fb146f19145334a35945a31c418180fb0eaa191451f484390861f5a516c74f145a31c418180fb148528b637388e10bae173c11b856d119a32c2350c2370ada03ec36741c78bc217741ca838705a60b540c981c70a0a1a841e841c780621b9c1c7838706521d4c2f085dd0bae173c269856d038e1a34368878b08d128a6373838f070e0ca42f085dd0bae173c0c981a707f20f440748505142315b409148e3816e2382466c08f11c21c6c3a787530d86137c15282370eaa1d444668ccd18be0c0c3f188e904ba1a340eb87e50c7e495c20d8402919b150c9858c69093a20bc3e984070d1a493241fc8e1011e17c42f6860b107e1d4c3a78cb118c630f4671931f19c208dc38d86c3198a0a9426f8a9a907f238404785f10bda182c3a9874f0bae173c1cc8395071e0e1c41f81970d8a33746588c3d19c2338c60d83df0e7206841598bd1249e15b4662854314c51eae50887550ea61d3c3d5483fa6421e9e16393668d07150c24e46538c96299a1fac6bf2695023e66e808f01f7194c3248078811f03ec0478193075f0e641ca83ae838f071c5148a5484c717f467041c78cfa071a07dc0fb18fd071e3418a2c811f03ec2f487510eaa17ac31c88e10ea61d3c2ee85d707ea00c453587a7011e08dc332883f0e9e175c2e784350ada4c9c531408f99c21e9c1fa80fb0bd21d443aa85eb0c72071c21a808f0e9e175c2e7866b0cee15b45318263119a3342131c7530e9e29ac018867f145e338c13186ce838f1d4c3a78a6b006217742eb81c70cd619dc41fcc8b09a620fa0e3cc0f072a0e1c16981c718a90fd61fa87a78cda1e9c66e48198bfa33da3d3c6010b3317f461243f599ba166466e83f50ce21ce43008c2487eb03ec66e88e107ea26749b883d10f4e180460747a78bd21d443aa85eb076218e232dc6eb14c116663008c2887eb23843a8859907ea143428287a71472196c67143f591c203ec2f487510eaa17ac31c87530e9e0fd436483d1076232323d3c0fb19ba17a43a887550bd618e447085d70b9e143428293470f4e1ce432d8c8d086a32fc2b6854314c11e9e6148cfb055e31ca32dccdd01f617a43a887550bd618e42eb85cf0e721ba464684350ada191452f459981f633742f487510eaa17ac31c88e10ea6175c2e78599046e199432d88e30f4e19145338a650dd2206452f8c55086a15b24c2c4090ad9238e6368bd9055a308240cc6e9269a2f3c1568c168cb71d4c3a88a371472338c6628cdf18c61ba49a645998eaa1dcc51a4129998a12c466f40fba6a60e7c3aa87510bd217ac31c88e10c321d3c2ee85d7071e4d741fd8b67166e03ec373867309a604a4204845d253600240988a3d14b2294c4c28a5111c615dc32d85991032152251ec76f19a212cc5db476f896212dc5d5412981f64d742f581290e061062094c56b02511bbe3778a3c81f7) (q (ReplayFast.packedGroup 6 0x1b643748645143e2b0c0e280fb14cd1bae2f4874f0ea61b0c26f849d105e212437586268c4720142f4874f0ea64c8436184df10c21e1c2f3841b082e14f424e882f10921bac32286228dd71d4c3a785e90d8a0a9436184df0dd61e12508c0790c3600c24f5c26f095a1a6a446c88d0061201667185e90bce1d443a7880490c3013466c47fb8e721e7a3f5cc1d0b861e9e2fe8cea8f0f1284470471b8ace105a377cc510f621fac62446a18f0e1bba321ccf3046e33322e3c6750ea21d3c43044a1846e4c821ebd31303ce07845f543778bc2173c10e846886eb33ec95a8c4c86b733042108c8e84ff12842e340b789be1272026c0b7009a32c208cd28d181d023e3a8874f04fd01361ad8c3d023217c402688e106b60dd42f6860b0ff6106c04785e1016e173c234807d0892080c2eb8403104e1da40e18301264208dc508437582320d6c2f887550ea20e641c785eb0ff218ea1adc35b11c10466470811906b7178404780b70b9e11a438d804c823302dc08c837484ff1c1c384853d06024a5a08cc8e1011e11249888c3d145a31fa047cb03011d027e13e8164811f023c2f880b70ea61d44658809f026a331413f8c3d06b617ac305869719ba338c2568543023220bc24d435b816e32c413f8c3d011e027c09a8cc50be2013410187550ea20ddc31c854b03ae106c67181bf0a864a8213fc08f013e04d466280b7196217c4470860f04fe4bec1ad854b17f6106c0eb8ce30f4e150c1f48643080a2d3c137881d104e1dec3dc875b00be00a40b0409f99be238404785f1009a1d543a8809f0c1e4bec31d841b03ae0f5c1e783e9169e258438d8b7c87af027c13f8bfb011e17c497d87550ea2183c31d81d708361124350881d0f724bfc1eb46a1816e100c658409f816e32c40478c3d0d42112404f87bb13d528d6361932093d700340058bfb175e200e0ed92fe8d43023c3aa875107320e3c1e7800d076227aa047c08f146a200c22486a1079d200e40180b71962023c61e809f100e28d463f9321046e04a41d44803816e32c40478c3d013e201c63f87530ea217bc40185eb0d2e12b41d4409f809a080c3aa8751248a1f4c0df809f080528d605b85e10b9e118c51a85dd0bc20fbc3aa874f15962b2451cc64519b928d605b89da945b02dc658804d0406075c0df87d71453108c92b8402941f0e9c92987d0811f283c0478cde941f183c05b87550ea217842eb85ef087e18e2047d3210cf631fc05b8cb111c208dc6628129011e0ea467188090a8649fc24d49bb947a322c3b7c76f18f612d45d146d591c208dc2eb85cf0daa15b24a0c18f0449238e2eb85cf093e15b2466c6650a8921861928708811f182c05b85e10bae10fc047483f95ca100a321c7530ea2190c1d6869a8d4302dc350483987320e1c0ca822490232abc1d34803816e1d543a885e10bae10fc50783748ff71d543a88399071e18fc3fcc00d03ed1ede0eb81628f634d9462247a78bde1b9c05b804d0ea21d3c2eb85cf0c1e0d6c2f681c50cd215b43d586d90f4d1eae3a8874f15522b4c3758ad08f4f2ab43748aaa816f02dc470472186061c6641681c2816f1fec05b8c7e87bf4cb41d340b7809a183405b87550ea20e641c383df07aa0f3c1e8845d045208ac13f87190c7217b420d93210d7e170c11b8195033219ec0948c6317f609e43664719809a0e641c383df07aa0f3c22e822904fe08ac1e884df016e19ec3a9874f0bd24c842e182370d8a0a94662812918c62fec24c827915dd0f7e05b860d0cf61fec3aa87530ea21d3c2ee85d70e3218fc31d841b0bd217cc9b393210b8608dc36186c509a6137c15283df03a60c043c2853d0e424aba3c2d3672642170c3b8ccc524ee318a1efd32126ce1a8c1ef8bfb03b630f23afc1db12bd1c663a9874f0e3217a430693210bae1fec2ee80b70cf608dc26986c326ce170c31a85f3082a1c861e583950cf60e3c14d812918c62fec13c8a728e3318340eb804d0ff617842ee85cf07320e3c1c38719045208940fb845d0bda0f3c1e9841907f2128c0d38721032a1afc28947198c1a1d443aa8639009a02dc13f87190e3708749b3471999ba106c1cc83870bfa08ac1efc67b19c22fec2e1823718c604a413c932e816f0f7c05b8cde8b33180461043e38f0a070a05bc8e107c6166433286690bba173c05b83cf07a6144c390871b0e721c62390c5e1073204fc1fe80808e3318342cc866b0ff61d443aa85ef0c72106c1bb81d7009a0e641c38229170609fc4b0871926b11c6e2cc86650cd618343a887550bde18e420d837703ae1fec0268399070e08a45c5827f12c21c849ac43e38c1a1d443aa85ef0c72106c2cc86650cd60ddc0eb87fb07c6238413f845d26b202dc38d873917162584390c00316b51c6e5c189610e33000c5aa43e3809a0e641c383e30d9f117411443e38c1a1d443aa85ef0c721024373838f070e166433583290cca19a42ee85cf0a1e1fe439043df8c1a0f7c1bb83e30b321a36332936319e9166630685458bde17b21f1c7510e9e0e641c78667109e1c242a281f687bf18343a987510e9e33e498b8cf70cda1b141f1870710721b0c1528301251a14f466884df24ee30841638c6c811f01343aa87510e9e18fc31c81c50bd21c22026c08f009a17bc66f404d99ba2384026931f0ff631fc33d87550e9e17742eb8ce107be) (ReplayFast.packedGroup 6 0x1d541ca838f0eea0a8c4c5861b130d1dd6006927102de26521abc4a1142223841ab82370a8f1a9467d4357894233e433f867d0b9e01342eb8399071e15b41ab87d70fca151c09087f11116002410087749117175c1c781308fe317742eb80c109ad151e43084a10602096c639832118a20d660f081c086af21842508cb10f2a202c0588bb11776002c647430581920e1c2ee8399072a0e3c18292d500060432182c57f10c21284658804d0eaa17842eb8399071e110c182867d0e3a22442df8239014e02ac212894f128618741ac8932860b23ac02685e10bae110c658808f0bba0c141ab800d0fd205bc26e8a790a8e2532310c67f14f10d5e18288eb175e32c4430842504de23842f085dd001a00141fc83cf0892100c40e878f24a602bc07a83ab16850c16475804d0bc2175c221857f142221842508cb107320e541c782010c421c7444588910fe216fc11c84250d1a09bc14c825313e60c943ec83d713f60d5c18249f39962218421284a11806079c0b389330f7e03d44058b5d0756001c647468d8942023c3a9875113e61a64333868c93e732c44308425094233e4600885b03ce2b3c4f646218eaa0e541c7867b0cfe0a8c50c89f30c4229ea50cc61b0c3a27b2475c04d0bc2175c221857f094232c41cc838f0146002411c82010b7e224438e867d0cfe1dd40628003001602840b788eb00a627b23bac04d0bc2175c221886119621d54005816f0eea280a3a2c745150928462f085d7009a21842218174940b1d443a78569064a1c2a472c20311c905d650881748c5b1d543a8862d140a286c30d8a188c5b075c3aa8751247e18b2250c8e10942175c37385cf0ada01349928cd9009a17842eb844319621d54212817514722b9a522c013260502de2038449016e0f4a4ebc04d19b226be2128cb0925326bc4eb80cf1251290e02681e119d528be40583a8945b184c9b54a2b8bc20e641fe4a1f8eaa1d4403c8a670dd2297a4fac50d05a527ae18187e293b707744e3435b809a0d6c67648658ee22baa3e6cc31072a0e3c1cc83871736013462087550ea217742eb8c3b09aa12cc5018ae30eeb187456f47458c3a27ba316c7550ea218b214bc9f50c3e2a1a0b7c4250e89023e2f085dd011e05bc14b85f907f2069c9b34745809a108c641429782de0a5c04741e3858a03aa0b7c1e302de32c2375d2570f7d1b560ba875501f61914522462382ea1d543228a0682df078c047804d0eaa17842eb8399072a05bc2fa85f7087a06bc31186d50dd631046738bfd19060f5c4bf8423246e05d44f1864d140d1bae0b785f70bea2fec63f816f0bee17840f185d7009a17d421e84210ea61d44375869b04de33740ba808f033205943dd88490c8a1d140eb86248dd7023c1cc839502de17dc0d78199095a188c36a86eb17fe31140ee87cd17611bae0b785f50bee188c25684210bc2078c2eb804d087a1bac3a2c08f07320e540d7804d0eaa1b541eb8a068dd717840f185d7009a05bc2fa843d084205d43258aaf176105be04781e3009a17842eb86eb0bf24b2c0b78cdd19b2337c63f842102ea19143a247718ea61d44578861d14111d163aa87530ea22bb4575867f14f51bae0478399072a06bc2f487530e9e0e3c99086c50b8648dc14d8bfb19ba1d543a780fb19be318c13c8a2f0c8a28aa36ac1e30bce23841e7837703a1023e66e808f0062191404788610dd6078c02687550ea20e641c786d515da10941008bf503ce287a36ac1e30b8f01342f085d70885023e2f081e30bae0134047843d10c233742e3861b0c8a05d22e3c8e10bd2179c3a987510e9e1b5438387090a7a0c0499086c30d8a08dc26f82a50b8e1dc236ac745011e2384430932100f217840f185d7009a10f43aa85cf046e15b463f8ce308421ba4573408f83c632c436a85f50eea21843758cdd03c61d541ca838f17f6337c38a8ce3011e30f43ec8c6305364a3413c8c1b15060ddc0c9408f8bce17a407d808e8dab17d43ba886103c617a42f387510e9e187430d8cb119be1c5467187070e120c049618c3d0daa4c823bac775089223841da83ce8eeb17840f185d7009a10f44308cdd13b61dd443249dda5ca1ffa4edc65100611dd6325877490cb194403c480589620ea23c2d26504b11bae0268cd90dd61d160f18cb08dd717e466e8c7f08421d1437593208e8b17840f185d7259605d43aa85cf08c6276c3228ada8dd717840f185d7259605d42fc8c7f0bee1d542ee823709a604a43228ade8da74b0420246538d4621cc3214623809a0e6443241e383c63372173c7b902cd078e0f186ea83cb00c43aa87510ca629320f1c7530e9e17a4402886103c619ec446873919c21b1415286c309be188c9b385c318c6268c5d7800903ce2fea0f1cb2d0c46075c40288610f0e17a42f387550ea61d443a7874519be17dc5fd81dd03ca078c61e81d303a20c043c280310e721cf467086c5246e191459089dd05ce2b3436947858bd21d4c3a7861d00f21ce43748ce10d861b1426f82a50f09188e40288610f0e17a43a987510e9e4c8436282a50c462844662888d26ce17d42fb85c318fe2fec631928313d6254a311c7870c463312375c7871989188e990880510c21e1c3aa875107320e1c3118a2d0dd61ba407d86450ca21eb453386cf11c128fe4248624945b4c84311880510c21e1c3aa87510dd6))))) (q (q (q (ReplayFast.packedGroup 6 0x287207cd32109be338c3a9874f0d8a0a9407c8c4918da4c2c66882370bfe329207cc7530e9e1b1407c899d11c1039e073807881f31d4c04787510d2e1a643a786c5071e0e1c1948ce30bba175c1ca82cf01f208dc0628299001a135207cc08f0bc217742e78511026a03e424f83ef0f5600144b640e58096102c207862c80971fc402588e10b8e046433987a5046e21840ba8cb1009a0e641c781fd02de0ce41bb404b91c2171c08c87a50ce621840ba804b196201343aa929d01ca002c006813507ae0ecc2828bc3084a0dd2094c7530ea22b8c570881714f10466470804d0ea21d3c2f085dd0bae0e641c789d7023207f4100929d0c260024002813102520fe41e883cf09be1124182870b03aa14f4101811b026604fc65883ff104649fc40f878316fa01d4008849d1b890c16026838f07320c9c0fe411993ae218408c81e106ae0c121bbc7550ea62192182c04d07ae003400487cc82330d5c4308755140e1d4c50481750232222c430817519621d541ba83048233012c4708cb10cda23445eb811917850dd608c8a0686b707840df4305a59e33ca094c04b171e2f3c43081750ea617742eb84d51792258c25984df15c204a43538bdc809721844d7804a82531d4c3a792ea81cb124c3d28304809701342f085d70886218402587550ea62bac3b88399071e01343f880e503f90466325864d107d036e57f879b01b5039602580c911c2023c3a985dd0b9e0e541c387d90f4a4ad433682d50a262a641e983770ee5012e064804d0bc217742eb8399072a012c072800b253a001c00683af021a110c05089d702320f5c3ec88610942079c60141199266235443d89d081cb012c4308cb106ea170c07284210231039602583750b86284407288e1046e19c43a787530d86137c1ad87d907320e1c11285e10bae013421e81290daa321a094c8e1046e218465885bb02522ec22ddc74f0ea61b0c26f88e1101249fc36a865319dd0d6e2508cf9191e0d6c66b8547896221521baca11009612842a38cb10fb219d40b785e10bae013421e83398d4a1284047804d07320e3c1ba8cf303fa290c31140e591c2023c54e925d0cd61fa419c82370b762242025ca110192128402685e10bba175c2e78395070e1e1c072804b087a0ce433286670a260b5467d835b116d0ce604787530ea217742eb86970d32031426a404b91c2023c3a987510bba173c1ca838f00160034025829907a21a64332851281cb1e1c07280c911c2023c2f085dd0b9e0e541c387f10672144c16a88e30cf20f4c1e883af256a11a4515883900fd0ce63f880e5011e19b42f6862106720474382811a8c4332c40b787870fe219b43a787530d86137c4708cb10c4233446458963176e27dc001801316ad18862eb85dd09a61784026843d0fe2023c33692b50ea20e541c78775053a1dbc3108ae28eeb01343a88395071e00243ba829b07ae282c33f89ec8cf31e1c072867911c60ce408d87030239238e1c3839501920b543c380e51422218402685e10bae10f447186a5148d238e2eb85dd09a603242e78513116e335493989c315ba036454a48b78d4e1aa454b48918942151a1d9c8e10bba175c1e884a707661372445c6a518991e96047868d8ce64ad2321c66d25690dde1bb81968c3715a408e430599622184470864314663112072c7510e9e03941828113022a1c2c25085d7071e171c19c835b0d1a04c219cc5d7071e002c098430581ca013418287f1253a003430d85c70ea2275c5054305860a17842eb804d087a0394064886109421d442ee839506720d6c647868d021a2eec4a880a701ea0eac5ae8807000a212460181e70c4d1a3643084a10ea200243ba8c0303ce282a19cc5e10bae013421e80e519621d4419c80090eea05bc505861b87ae0d5e309832703a50ce62ee8395019204342f085d7009a10f4072875107320ce44a88357000a028447c861b14fa05cc0298a0a8c37023c3a885dd0bae09bc05287e9176e13743408ae286af023c3a88399072a0e3c1c38357172216ec42d87e914fa2e7c13c8bb68b77023c3a987510bba175c1ca838f05460a643338a050f490d5e3a885dd0bae0e541c780a5014e29f45718299140a135219cc16f19610c160728cb1009a1d442f085d7060a10f40b7899a860b03943aa8751134a218402685c7253a266c30f897c81cb2844430804d0eaa0c1419b833906760d5c07285c70b764a744ba861b12f516ee2508cb1011e01341cc838f0b761a341ad812112ea261c3ba817326b20c840fc45bb811e1d4c3a885dd0bae0e541c786670d321a5c06284d5140a0a642dd816f12e90c16064838711c232c404787530ea217742eb8395071e0c142e3835701ca1fc433392b50d321a5c062810d1116135411b8a0505aa0a640b6816f032a1dcc4c6488b809a17841cc929d000e0ebc00680a107ae25bc45b887b12111fc62508ce28eeb01341cc838f261d1a3625088e1011e1d4c3a885d70b9e15b411b81350cd233ec1ad86970d4e238c4cb43578ea21d3c1ab868d02260454385468d86ae171c0268395071e1dd4256867d266e1fc451e8c8b253a0034151868c8fe32184658804d07320e3c004800b02de080460081e712e91dd64308cb1009a1d541cc838f0eea1fc4005816f0402266430e89748fe332c43ba8395071e1fc4151867f10b62b3a3f8c8611962) (ReplayFast.packedGroup 6 0x1a9e2da87428d4b0be407546a181ea00ea348c5430ca5173e2e7837a8d031594586467f83aa0cfc0e8467d849e064a0b7c52b02dd19e622784068ca7101c328d2b90939192e30785ec8c8f0c9c091464583e20c440e9462d8b0610fa311c43307ce03e2310c6150c3f07542e7c19303a20d8417685ce8bcb07542e781d081d30dac07485e18b6605222eec61503a5175e22480890105173e123833f01cd078e0aa815903c5171e0aa81570642046a2e1c15b02aa16622ddc4d70755166610e807e8a3b002426a44d7a512126a25ec3290235128658887c2890f056c0aa815912aa22ac0348924887b19dc253440f8c7618f41a4840d8b1e1cc21ffc481048a19821fac63b07df121c33043d7891619721d9c529075f16bc07c439d8aca105a1ccc67504d50e5633a8268871f028412181d0870f0bc437243778a5a1b8a1bac529093e144a19cc5130996043218fc345067e0e241bf826b05a90c16283866f094d0b7e21a9340854314e417e8110853f14ac29b80ee852f14341e9426382920b3c11542378a721b920fcc5830b1212a20f2c2bf032900c601892b682eb00c418f416f8062147209ec031097904d6018874c825300c497940fb80624bb207cc0310bc9039e018839c811f0a841c4829e80f307ac0e8404b806207440c9819703d60bb41ce4031809600c443b9320809b2a9c1d4403383ba25fa018c07926a600cc0188ce3009a03e403c838f070e039c04783290ce203ec38a87a6823314f4224841881f70e1c07c838f011e01e4194867119c600cc018881901cd023e67180330062039c07c8079011e03ec98c8671103103ee67180330062039c047804d01f201e438a8c410606319c33887a681cf013408c8ce6811f00cc671804d011e2234674408f8ea61d3c0198ac70062023c2498ce3009a01e42ee85d70e2a19f433f8ab714e2135c06181210a7a4a146338671264100ce671804d01f201e43aa8751071e0e1c9908671065233740198c4118ce0c0c09a80f9009a00cc6208ce300f24c843388c670606023c3328ce919ba0e3c1c383290eaa1d4c37492870c8a2b02019c0f900f24c843388cdd071e0e1c194866519c6012c1cc8a3900661c542ff80fb0ca2329407386cf110900ce03c93210ce200cc07c931c8067338c66e873d0e760e3c1c380f900f24c843388329011e124c02587550ea20e64561864d0c9629045598225045205ec031845d00fa26fc09486bf059e00cc55d41298ea21d4c56286a30e9e17742e786c91522144416f80c9056a04f43da87ee811f04a403c808f0cde4d42047c12919c6013407c8079071e0e1c61d8cc9199a023c332867119a20ca462f830302dd04a603c8ce3009a336466286691119046638a8cee81f34d9c47080790bd601342f085dd07320e3c07c811903a64a74100800502d60fe40ca83d1058a0fd208cc32101f301e4990866f0cca23844308ce30ea61d442ee85d7072a0e3c07c81750536046400583af09ae06549b883d10762337c38a81f903ca2bc4340812883cb1d543a9875103ca1a04590861f144507e63aa8751052e29f208cc39500f24c84332838f11c2218402580f902ea0a6c2f581d30cde338c02687550bc217742eb84d3088e105c08b811907a20fe400189bb0252079438a8acf0e8907963aa87511426187c58341198bc2175c026844700f219942ee866f09a60e541c780f902ea0a6c67187510732137c35f8195036e000c4dd811902521c545098059133d05d603c866f0cca338c02687550ea217842ee85d7001a0024002927107f2111c4dd83d109be046438a8a13160e187c571411999a22edc645842b12c503e603c804d0bc217741cc838f253a0804002816b07f24dcc0ca408fa68e333203cc04b011e4acc026807919ce03e463380fb00f201346208ce306061d4c3a787e3054a1b143d340f980f20134673804d0c021faa072c3ab101621ba05ac9a9093501e666e808f0bda338c072853d00960e3c1c380b50dd201e40ba840b01f20ca432386d081f3338c07286d9016a1c5437480790c3a012c0ba840b01f2170c99040f9809a0e641c78387044a1a4435081f9065249742cc40b580621d543a88399070e03ec05a8225146d02d607d8ce30062039429e804b0eaa1d442ee85cf07320e1c07c80b503ca046450f8b130452145c22e86510f5907960188ce301ca1b643aa8751071e0e1c2e18329026902d607d8ce301ca1b6429e811919c61d543a88399071e0e1c50f8ac304520ca409f82c5016903e607d8ce301ca1b6429e87550ea20e641c7838709be046450f8ac304520ca407c82c50f1903e626f84ab0e9e1d4c36180f907a61e8208cc645006103e63a7875309be1b0c671804b07320e1c50f822908ba12ac3d040e599c6012c04787550ea20e641c380f90bda08dc13185c3044a039492e811903ca103c530864d1635079647781e48233338c38a859881cb0e641c380f904c6170c112808f0bda0464026838f03f2039434881dd0c022fa211bc04b009a1d3c1cc838f00f200c40ba861d081a28740fc925d11190466047804b01f217b4026874f07320e3c11b86ef0f62497403c803102ea07e430e8118846f03e41cc8395071e0e1c2e1871681f330f467180f9071e0e1c194816f0606318a0b7c71500621d543a881358c8a2b0a07cc7530e9e03e451a4119881a)) (q (ReplayFast.packedGroup 6 0x1246116849097af0f645804bd3832e28940c9453b821214ea5dbc361176d1e8e1bf838b07120b543d14bc98bd22f225e7c3ed07a12f362ea88550fd12f0e37e8bc2979313cc43084a697870d0c3984bbb832e09040db43af883229641d746a5857a1a940ca4bb786c6065a5dac25901aa02ba5d1cba301cd2ebe2e485cb09b92eae2ea85db09b92e8e15f8b9f835606525c7c2ef0219247e06c80d5123d2e2e1b78148970739f42fe8e7896fb20341d54b7582ca2dbe3c287bc930f261c5c04b6b86e21d025b3c22903252d8e2ff86031d051cde39b86c496bb075c18085dc96b720345abd28f0fce29ba5aac3ff0c7d2d3e13c8a6e93d327a43444b439636399a59bc30124d12cb63df8b218fca29be5378164963f202493f87b4963717fc73c4a6f833229bc12c4b1395ba0eaa588c2c704d10f0e41a880d09320f0c1d44b079c5e17fc7134b038b6a11aa57ac3010b352bc627d83d095df2bac7164aed8c0239ca575c6011cf11cee2c08589082d1aae3558686892f214424b43b383ae1cea1cec565073a0ecc20c4ae78b0203e2572c80d25de0ea226dc32104d5136626d85d309b1212e344884b0f79262e181898a95c7106c1d54add8a7a2b72570c41515bf05bc20c4add8836105a468c8310935012e307804a8c470d8446843398a5e0ce2131c36904c50ba60a882e88c3f0f9431144ed8c3e065a119c23309d92ade19f8ab6943310d450c4adb8436064a1c7c249071d1886310819695a708544fc471d8afe1c72532c60d14c929062fb8a40836719dc25541b183660e440d84865803a219252bc60d14ad0dd62d383748c8b184c322439d8c220e72568c32102452b3e30a84168e030d9c380423785fa08da566c61503a92b2e29b9338959319dc136459b8cee09aa2c9c58d0b3514862c98520958f19ac92f4775832a065c0d281a30ee92b161a68ac38b161cca560c8e304d12aee16781968fdb19ac34e479d8b0a1cc2276c64f09d90ad67338e79089639b207ec0fd056a1fb43ce47018e0216ac3a04ab78e0a07241944a498a1a0f424e2c6730bd9224e0aa815901d91a9e387870b0cda1a9a3f9c7f3112523ee0ad8155138a23ec0338a489567006494c4aaf8cde140c2554aad8ba2178c23446518ca21012555c1d703a5047e0aa8157023d2aa6101807e93bb13a424e44e38ce209b436084e285d31d2c174852713ba1b5a553c2eb05b12a7643080f8953302ac1d54a978bfe40fa54ac23f04012a461e783d3150f0f5426f881e950b2a1475284b320192a1625884b51d352a0e185826a94fb0fe424584850c7d29ee184826a94e7076c0b14a718c02181c8e147a794c61e9a0a9c14f02a6016a535c21d0325299e30a84148493092405044cf899a133c07c4a65886a105a4c5c1dd1315298e1e8847f07a52986945816694bf0d3411f81f694b3105c23e841894af10c438d4a558c16199c391870e94a7078421286d294a312043304a4d8022113c94c4a47a4fe287a521c3210bb92906147866b0d3d28f642f85670bd612aa10bc21f042e039a51cc69705ee1a7a51bc26b05d609b251ac2771457059c12d81d714470c040e943b388fa19cc0fc8673161a0ecc2544a1f8966126a50ec50307a5286e2a1849b254a1bca50cc2df0b52105a3a9c61506fe0c743b7875294270c9c08d4a11844a01fa505c1e702c528260ab8159125e029c4b94a0589d61fea4fac39302aa0e140ac80eb13ea03b24fdc30104b527ce275896293af13ac93b49c389be03b24dfc9bf194e181460849bf8c0e180c61149bb896616ea4d7c7150ec926962588bb4933f056c0aa8080846b177c0ad85e302b208d4028499d82b605544cdc45d010126364c689998c0e17fc60f499798ea17fc642498d99461804608498b9292096a4c3c5ff16ed1b466258677058e1b424bec27704b504de0aa8159026d25ee2ff8cca92df177c2e885e30bb22dd42598b7a92db16941af813a8e3b0cec38e495582aa055c08d49518cd609a24a7c15502ae250e180811a91f312b413780c691df05540ab811c8dff1bfc3a048eb8cea0c34384407b890601ea083c1ab020e0142471c2f305d60652470c79510161d8c057802b07512346073830b05a922de09f878b1123046c446c587026107fe60982b3179907ee0fd838b03fd222e00e844d14b922162118af48a3308f423d84ec8a2b14642e5851490f714ac28747ff883a107c3ff487785da09040c781b490cb006c0088d6090c314c429483d090ab17242ea8468907307d40f980e6903f126440cd2890751205e1b685b10d821d0a3f8c3e707a11fbe22e84148fd71ba493786608fd30f3c1e9852b07f11f6612283ff0dd20f3a3e6c61125a11f0e16581968f6b13a424c47b18b5211aa32ec4810cb91eb617781948f571cbc39a85c90b0a1d0c38847a787f20f423d2c5850e6505b60b681928f43121496e84468f0f074c0ea81ed03d21dd610d80e68ee717dc34a407b848601ec04e4771896216ea3b7c61506e20d9c0ea47558c2a0da41b081d48ea71c2c38886670e691d4630a8415255e05be1e783d30b4e05ba3a7c1ef0e9b17cc32047458e2a1a2239ec54315d11cee10181d08e2f164409846ef811600e2374c48b0cc1111628680ee888311142ea84408db31b14365852d0dc91b562da87408da3140c36546cf87b20e9a17dc2fb036d) (q (ReplayFast.packedGroup 6 0x453c8a550c5a18617f486253f18c0a43129f7d1410bfa450a9f6c5b10e81423e84790938c0218148fb508fa126423a9f5c6010c0a444a9f4d10327cf17f4883538b8966126c9c583aaa7cb4edc9f1c6050c0248429dbd3b721354f8630090ee9893312490153dfa51e1f9c0b38b5d96ba096a8a7c5fd229d4f7613b8a6b118606641528b6f96de33629edc6011b293b7676e85fd1db137be2fe8deea2cb17f48b24ecb9d9617f476353d98bfa43ea9ebc45d07a54f562fe8e90a7934f243b053d38bfa44529e8c60123e94f3e3009112a79b05ec96e53cb8e261bca94ed29d0d854f263cd80e0a78f17f470f538b8a7a4e2a9e2c45d27791cde1528736a7870a949c04bb589662ed29e0c0131b7949f6009927ca77f1d6c9bb53bd89662a429ddc53d159d4ee630981d4976b09ec5da53b78bfa427a562c69d158a1a629dac0e7042e0c6c0e653b38aaa104a9d8c5fd20714ebe8148fe90ab6413a9d6ca3322053ff62fe8ffc8e8b09ec3a253ab890a1fa29d4c5fd20854e9e2fe9158a74b238c01850938bfa424a9d1c613109d4a6e36386c325360f4a9d0c707273f0d9c3a1458f8b1e111a350c0130d411a5e227840285ef1a7c34b82f706ed4e7621583aaa7371c4c9cd49c58c2227129cdc26f0d3d4af695e81c0a7331c4c5205397803633ea589c25b250a2c4c3f2539584f640729c9c6011f254e460eb8356a71f12cc1d1538d8bfa36529b5d36b22b12a8600d8aa0a717106c56753898bd21434363538786e21b529c2c82d25254c7698e8f18a70717f47dc5381860209729bfc7410d954df67dc937b8bfa3ed29bcc7e7031628829bbc4b325814dd63008fe8a6e70ab45365371855a27c29b7c6011ff54db682185fd207d4dae2fe9154a6d34d5c668536783ba06fa9b2c6011e214d8e84e85ef213133360ed8423164633329b0d28f0fce2d3a761c4b71d85478e2fe91e2a6bb44042f79104a6b718048e153599cee17bc73d535788422c8a41dc20f03851ebe3d7883aa6a71d8c6605351a38217bc8e2534f8c02452a9a6c46108b203e29a5c509268f11841e953458c02480a9a0d2b9198130c661883aaa65f09ec99753398c02485a997c0af01a20962996c12501614cae3ad92c0a64f15ac20b4ba3842a2e8a14dc159071a055c1c9829b018d22060ee88809747086c5d15325802633fa550c76315414c7e98f9154a643007c593531f8c0241aa98ec5fd1e394c6621083a2a62f0774989c0192623083c951530f8c023b62981c6011f914bee3009140a5e7180489952f18c0240fa977c6011e312ed64b183ab101a1e5c3f38bb4a5db4234975c60123d14b76881860120b94b560098d0ca59718047594adf933a2b7a961c45d133a1d42960c835101a307295cc4b318414ade05780d509314a96952903e95bb0eac56e849aa54b18047e852a180321d6a94ec6c725370db436a528d88564a1a0b7c40902dd4a2627c83d0a50f079c4b0528389f22f3a56fc7ef08ba2b7a66bc4f919ad49de25a849aa4e712dc5934f8984f62f627c2cf850bde3e22938c44d080d48664d089a699d733ac8684ccb999617d42f892188fe71fcc2f985ef208149be18181c2a4bf40942fb91eaa4bb3ecc2f78fb6a49f428c2f790a68fe71fcc81e524da5022cb23f9c5f724310c1e3f98306a47f48042f79204a46f3c5c2f78f1aa41b479c2f791eaa3131dfc3df505f8bfe47a21e2c4b1078940367f285f721f93c8e8a985ef22ad3b260ed92469d4b3a942f785f123113a968c285f524193a6e0f3932a8f9710ac0f38060845f08bc3e54e838bfe4552717c1db12fd389e25983c51ac31d6c1e14d1589621ed267dc42b164d0f161e383c5103d33e61a581d291e317dc2f985e90bce15ac1ab8327082e07b44784ce78966339a67bc4b309623c8a638cc710be617e48c74cf59f6617cc7a04cf39c2e33be2fc8e5899db3ad42f78eb890f309e4596486990f2067c3e7886899d717bc86a4ce983ce417a673c4b11d91338e25983c280e31e0c0384ce184ee059a66fc5ff229533762b5841899b309dc0b24cd78bd21b6c3614cd58c0e17fc8524c7f802e31fa668c1dd199b1efc3eb888095431f5c55048e78a7a239c3444ccba32633262f7918e998b09dc4c54cc184ee2cb265fc27d248d2a9613b8aa49977065c176819299633c6c2fa8ee6995b17fc90f4ca58bee487a650c835143d323e15f8196991b179c2e7c21d0b9e230a645c21d1575321e0c9819705da06da641c5ff1ba131fe0108d3298f717fc8c84c7589663452639c6030c0e42a2638d0070be240f2636c2cf032931a680d8c678c023f32631c27b015d26a63f38888813f26a404f4b1f87b212c458f4c5f87b212cc58fcb1f0751316e25b920c98ab0c8c0e94c518b9217542314a3f947e201a626c5ff240531262fe920691e323c43874c45803e082c9514c41896212cc77e4c3d8bfe3c62589c80b162530ee54b9016986f106420a853d083616ea618d267100d30b62e485d30a2130a607392f10bbe1442612cb230f7d30864059281183b32841d44c1b8452065a60bcc0b1c59303e28283d09817181473e4c03884227da600c01524f92ffe2f485e7062a09b41b481d497fb14a426e4bfb80421d8a5fac2c7032126be2a189ae90331ed41ec881897d7189c42487ba97d30b249864bdd86d200c25ecc9b904b5) (ReplayFast.packedGroup 6 0x4400d8b38a9bb07045b654db8036008c5af899d174953665a683d91939535e2e8815b02aa178c231808097af005c5eb47038e0617b205bd28124ae02daa6ac1a50329534e2d78512a9a353340cb836f01cd533e14785f70fd9529e2118c308e6b19dc1b294a68e5f0b1ca6646e38e5e1cd42a7858b29650dde37183770a66129aa66c1950482065aa65c1a90432064a291c72f0f4a4aac39941b38e86148c2d881b2a99319c458854c7849a02821fbc47f07960fdaa62c5290b1603e2a61c36906c60e041bf82a3053219ac13654c186921cc2420c30d073115263b388410a9152fe330863ea97b122421f448f83260b4204ec48f01391e463be8790a977006c3b140c384be52cc0618120a96f0d1c09852ab8986526262ac49f022e031c17794b693a70bbc4e94bdd86ba04ea4fcc21913f10aee1758c5517ba4aaa141c2bb050609a2a5cc66b04d552de29789d2953b2a7423541d58c2a0c5410d81d4a96b18543c354b38cee12a2a47c73b291d1d3e307874ea96318540e854af851e17dc0bc54ad8a0e0b2407854ab8ce20b1c3654aa78ba615b2410cac9154e166a070c82101c133e667c811aa9534a448399079096a3ab2948d4a925223ac2a54c4b70966427228ac5150a2614ac1e754a786d609b2a52c1ed050e074c2f5826aa94719dc13454a18402183c0ea549f891e1982a4ec67104d9526e19081cc813b094404e54998cd212a2a4bc0f5015d525627d811101d5524e31e8639069a52462c58730a91f14a41d7548d8b0214a42d380f8a917108c202548983322dd235bc6b720ad3b0e2588ec2a8eb08fca3a5487a56221f2a42c1db1541520e1819284a90312c4a2f42e988ba33720ddc60705d206ec308860126e23296181922285d352040ddc1bb055a520c65286050c020ba40048efaa907007c65293bb89624caa652d3bb03760ab400f86012906082455093730ec6075c13787c7031a06646528178a83b29642c88446a77705ec96e86010376007c00493bb1e3106ee30381ba894301f409141bb8c0240fc15684a10c025214308860d0376472c8e981dd268506ee156941d0376180497780031ba15216a3994838c02470c56f8e78a8e70ab400f9472a90318549e6547f817e1c5a250c2ad003e05ec96e86010942374400193bb25dd0e76308839ca8fb30f477b54478c0e511a664c5f5199151ee3378b1098ab184c62a423388e208ca50cc60d14312c3e3348b0ea8f3080c03954778602048aa3ac1230fbf0dbc11544a1833618543ef825d06022b340e9820303ae12840c641bb83360ab400989ab26e21efc3e38ad903760632a39c14d26e61f14104818d02be2a82a38c133023551be03a853d0602173a512c53d0245173e099812286f7230c535837b28c20d84512403f807e321a2a2c6670c1615122e1c5c30b9d489e55c90a8a43b489ca0f921ca8db1c8c383546b807e020aa34d4691d3a001468f54698012519e0018d4aa8cb1e4c0565461843a170c6479460a3ef17fc8fb4c8d8b863232555c3011556491a9efc4b127bd37863008de0a8c7492456c47df83361f7c3ee87c50f7206341d9c3b315b14f7e30a93dea6e7007c9b9546194d6087426b85e4a7bf09e49ef945f906a203456e545d8c023f6aa2dc45d079d4b6e39192daa8b3180c88354578a7a287a926d24d143d51568d985fd235d514e38981d70c814c9e308932699bb184466e54518bfa471a5dac76319a1268e33291d682a3053c0a880ac8afb14a436344d7859a08840cb44738a86135a174c4b304f6268c5da8a2109ca1f943ee87951016211c05880af07521a1c2be847305d11bc63a387490de1513e0cb86c50d8e16c45b544d789ae2ec2a26c5ff222941862ff90b29353199495946b78bfe4182358c6b70d6226a412e544b8c0a44da9cdd265106e096c9cd86f293af0ac44eb54498baa198255ecabd210e511e300860523a13e5e7cb85fd1f25511687385fd21c547e62ff91f8a77712cc9dd54439e8e17f47a153bb8eb62c9c41a841b2776126a0f8c60f03e20c3c0e95441a5160582548c4b11521503e306940ea87f17f47b443e38e720f8a4d4c9a90de94f6600c87629b8f00546e34a09941227ba87fd3d921fd50f6302943c86e70dcc3a1543d8c02413aa1dcad51fb150e633392b4a86f41242fe9046979f13ec5e754358bfa442aa19c20f0e3150c600c9408a74326e45a54feb9fd617f47f4536189624d8496048518e464e8452a47ef896611743f78419083614f4428542b8c0a50aaa17c01b0eb550b63029428a8571804916485190a2287aa14c60124414166879860520b1509e90d85fd242d50966ea85fd1ba147ce8f985fd23e1508e13b8b56a84330143008c42a83f183c466541d84ee09643f39376a83718046de44d38c02488a14dc5df0bb2134c14d54199aca505e3008dc8a82b108c4fb5371803e4dc2a09c7250d3d2ba6181883a95232ba4548541189624b02a07c45508b603e421b940d8aaa105aa05c423074550262a189cf8eb64c2441389cea80f108c0ed86d2983b12c460e5405860627c2a01c6570de950062a18303252d4ffe25b91e09067482c300909889e320cc27853fd8c023caa9c2c01b06064e129fdc6011f694fe60088d70a7ef155456753f58a8629329dec4b3277a2ba62a1844915d14fce22e829682ff058c0bf81bea29f)))) (q (q (ReplayFast.packedGroup 6 0x30160ad81550b32055c5b8825d0fca495c46b8404928f056c47d815518fa108c4de895511ee055c4a38c07019a23244b48053180a26ca603c15b02ae056448788a700a624cc602c1c5032d2f9647b8bf916e24a8441349bd826e0e4c1c282d117ca23dc6048bf9003e49824a3c8f702aa05644de894701961d743e98bf997da10125f2c8f702aa05645f28bed080a209c3ad80d101ae24825f6c15502ae235a5f2c8f702aa056412e89bd128e1f945efc0cb0ec52f46a43875c967712b46184a53a6464ba2527c7d710ae0d6c518c6490c4928460ed81be93cf00743b149c38bde192a4e0c44928f126fe30592be930319ac325489382aa055c449811c92f3075c92349718ace23ba4b7c80303b62cea45dc15b02ae056445080a71175258e33686c691b70f3c46c85d10bc6236c23448f7826e0e4c1c68397070a2f4246dc3270ad6047a46cc15b02aa166460c860119b5233e1588c22918319d4191826c917b022c5af481f93ea00e2382c4b3103d04de38285c7026d21d6256843c8e0b21d4630462989662c9a25ec4690421078e0f18c18892f022c46741e383362fe209bc8ef02b605541cb8385097a078c50884bd03c6125c0aa94ad026e26fa24bc15502b2270c1cb8385097a078c11186290bbe055c1c685d902b21c140038005000613540fb88bd092e30e45bd8ba917ee08240ed89e7125a029c4b844978bb2177c26a849729b6293a24bc53d092e006c5274497872e0e340fb815b02ae2db45b28b7312de076c3a68496917b0e5c1c681f70bb2177c26a839302b6055c1c28c15180a30345ca8be50966076c4b1874d92f2015446c4705897a078c382874d00360054598474d897a078c38284bd117a293c3028cd28e0b14f460a8b6929be4c22345c8c111b6016447b421182b605540ab82110d161c144f1805313011c16033806b138118a625e85d102aa055c2ec8629260e15b2369c53d080a101c22482108c5312f40aa94ad026e078c4df44bd82aa056425e874d01d912f643a8893097a314c00688930c5221d425e8c5318b207fc615853d17da255418086fd0e0a076c52986d318ca106c49fc5f10c81224e2b588fa8e9b21d409b85071462315a32dc5d90bc60e7c21f8c5903fe30ac29e815502ae046c49f83010dfa1c14a038a5317da1d3463244bd90ea30ac29e8c5908461014411927f0bb2178c1cf843f03fe05540ab8893023612f449f84df06021bf43828c5d0cb6501c5298c6b17da31942fb864092e725cc48480a912f121d65ef8875026e32725efc87502aa0564076850717892dbe13b8b6e8e0b0e341c28705065126e64dc8a2097b72d7c13b8b64978b17fc3018cf09783066c9254b67a6121d8c29e87e52702047a527c53d261121d6661815502b203ac07684df054a21d24c6cba104ee2fba43ac15502ae046c43a811c91af14f408e4201871a0e5c5fb8c7902b6178c2ec8cc70402111c21581e711a90a6e004829a91a7108c93948bd82aa05644c648b9884a297235accb9174e49cc63b421182b6055410886b511720164463806d11a522e60ad815502ae22e403688b48d6b05540ab805700d201544b342118d52015410846a982b6055c46b8059117907fe35a81ff0d5217442f18463133e0e5c1c2822926a91c0e33686588d531aa438185030d6a00142ef87a7001a1ad2354c6b503fe00140ad815502ae293c354893f00fe020408d811d03c6080c22483010a7a2d9c94b840717822cf43e98bbe96cf05540ab8a4f0d52047429e811b0602056c03f8203186a32f48f783e3196d1aa638186b5071a0e5c33986a88e072d9c3814bbd82d606525cdcc59174e09ec65c4b678dc22d860aa8157260d293e0ff8397070a293c5b34ab787260e341cb8385174e4a5c5cd4a4f82d61ad2277c4e909de334a525cb4701ea2e9a51dcb6116622a2c5af4703927e1ad40aa8157070a046c08e8177156e1c0a518c60318dd27d63bc814c936b0ab41598c6e931b0b240754983864a15a408f496b92d6324ca728ca292d711342288cb683ff07fc4c6493f897a18a2108c15502ae260c033896a83ff07fc10881ff183e07fc0eb8aa1188518a62e8838d0bb20e14194856d023d08460ad8155072e0e14112807f170107fe0ff8210897b05540ab838d070a186c25e4211872e0e14112815b02aa01fc3008b6883ff18a40ff821110b507fe0ff85d10bc6018c2348a1d0dc317440aa81570bb215b408e46298c5223ea354c1fd0cb3182c0e3462983fe19b41c683970c52182c0fe46298d6a0e341cb81c703f907fe2e885e300c611a435a85df0cb207fc93d8629038e1b8447d86730d5123ee0aa8157071a0e1425e46e18bbe174433b86a98a260f4a32cc5d10bc6018c2348397070a089409b89f504221aa43708659064a18046098c150a86309a370c5d10bb20c942b646a98ba2176408f83990ad908460b986b483ff0e142e887430422178c0318469072e089435a85df072605540ac82d903fe24fc4da8a4f146203345ed8bbd0d521ce41578a4b17be2f1496f86e084230e4c1c68397070a084235ac38d072e07da0ffc393070a0b640ad8155089e1ad465e81ff147508461078211180d19660ad81550cb223eaa72c44b089e2dda421c843037d538e2e8815502ae176408e811b064e15b23e0d2ff096e1f02a31c01528c5538625886cca9bf) (q (ReplayFast.packedGroup 6 0xe4c1c685d9053612f45f7802f1682000c5d08299131a1684640816909ba28240ed8357185d168621281e713d900be0658c77053612f45f788f718a6004c4d580010f7e1f943bd85a1190210940f38163042200bc02f45a1819601a43058169191249a413c83011d92074c61744bd8196314c03488f70726056c1c68159000a00245a08ba101ea08442128c8102d2322414e827b125e015c450429b80d2168c0ff40cb80d24c9c065413b89d203de0109308819701a40aa8157097a23dc0ff835d05360844065806901ee2cbc99b40f781ee23dc0ff835d0536084406587630fca0334034815502ae056409d8b27095a031c137829112aa047491d865a853707fc07b806902aa055c211842b196605a430d813b82aa055c983829a81ef01a437388f70bbe052c2ec813b084610ac213842916562e9c65985a303fe03dc1ae81690eb6137465c8835266e12dc6558499143e168427085488b4705540ab84bd8c36538a09dc06911ee04ec46c81ff04220d7406580cf019a1d6c41388d902aa055c30d9307097a2d9c32d811c897b267c224840319550d7625e835c8423055c0ac86d1121d04ee034813b0d6a168c5d388f7003207fc5cc8923104e084235ac8f700d204ec00c92730eb6209c43a81ff116a05a462382110d6922d60ff88f700321d7492280010ef622d461a8cb303c206fc654806706b922d60ff88f700321d6c41388b5187e08462018405089214f4108811f04060c0438c48b591ee00643ad880d176248f445c8b01095a112422683d5266e0f3c64b487580d2168e0aa8157142504ee0aa815716be168c5098b7911ee07fc5b6813b00262cc400286d116ca032c0ed835c8da3056c0ac893300a6229a09dc75b24e6209c5c2840502d214f45bf811f03c20c0409d45a391ee05540ab815912d2243c065800124e61dec5c2806103ae0d5c0b48b6d03c22dfa25ec15b02aa055c25e896900a6232225ec15b02aa055c02c8057116905a62f792da81ef056c0ff88f70026056461a8b47000a2fcc0ed835d0196168a042c01300322cc2034c0f7010a01a42e885e3072e0e142e381ff0dc21d040b48b6d045212f20b4c5c7188617440ad81550bc60e5c1c2899f08c601fc11285fd0da103de042894f00d205540ab85c712e2047429e8c4f187223dc09b85d107260e341cb83850e82310c5028c4b28420b1ca558c29133a4cec0cb4085810a253c0ad815501ee31dc0b4894b16e5168e32b889c82d302144a7816886bb056c0aa81571366259c02a88c682d305a4506406d80da1c6207bc8f7010a253c07b8b7300321c640b4c20f190903de4ce8996810b253c034815b02aa05a4554808516f21b84040807f0406070c3eb87d110161ee41ae80f7168d0d7633b88f702b605640028bf303b629cc0cc89c700a200841ea8c9307520f2c43a40f7935623da042c1b903fe108c09d80850806264c4138aad0ed22e4a042c42302b6055422480f711de021429e8203252a522a07bc1db11ee03dc5b281c30fae26ac0028b30827723dc0aa8159038224cc4d98bdf0fad03de59488f702b605540a5815903b607640ef8b6500122d7c09d8053114e03dc464413b91ee05540a5815702b225a448780f786ba168c09d80f71569264e0ad815711e628040298992955b056c0aa807f15592aa60b481b903fe253c47b8019141a080c1088449195e278e2118a5c91f7076c0d0465782ae05644848055126505a64a788f702d2195c0348aa902d206e41c685d9072e0e141148b810bfa2e2433889e30c1a23340e3873103ee23ea4f1c1b9071a0e5c0fe8b7f03c210ac4f14a0d91ee195e00c871882d3080c55481b9129e17441c68397070a05a45f284150c1a1d045c081fd16fe07842158a010cae28325f2c8f70032251c108416984062aa403481370bbe17442f183850e8211ac66d820f04162e345b48197054a0b1c5c4873902d200240028a3b09be1e9a0b4c1b902b6055c1c6839703ee2d940b481db14192aa64a7806902b60554554899d11ee04dc2e88393071a0e5c1c281c30fae1f443dc8be50ec626ac06b8b45000a1d046518bf10bfa076c653816729560b1c13794a318512f9647b80210e31252e477808100fe14f42248203252d251e0eb8a6892474a8447b48fb8bc60e5ca5f40d791ee007c0108c1080d305540ab894318fa23ec4a388ef01ae25c462c806911ee17440ab838502b2000c5a389ab0fca2d2c12e825b197a0a94137866f018e127c9bf406991ee31640ad8155174e4dc4609859916f200643b187e51696096c65e8b9b04ee507c5f98cb3000a10ac525806881af23ec63e88ef0a7a23dc0ad81551296035c4918b9d143e20d43ad801f003230242cc8b70924723dc5f2801f12452f9647b85df2612137c2748c57137b000c3d340d7a9c623dc0dd80d711f323e4491c8f702b60554009801900062ce42cc8b3091f3055c0ac875b0ec620d43f2849b11f2096a06bc5df0bb213545d680d191ee05540ac8a1f096620d43f3875b04ba034406b8922929723eca71820191ee317430a815b02aa4dc460a859916f600643b187e51696096c669894b1752000c14d80091692507c0458200929709ec13b8ccf0ee62fda034c15902b6229c0aa89210b3217442f1806908d2252a4a3c8fb18fa251c152815b02aa108c4de859911ee301400c89f117c9) (ReplayFast.packedGroup 6 0x7f410040d5805e001c06a895506020e5c2e3802f000e0e4c00681b7032a0a944f88c6081ab171c26f802f026e0e4c1cb8385019b0b440da80cd001a231a068c15b02aa0204224899d0eb6209c2038cae810b00bc47b815b02aa004c0688007097a021459e899d010201fc5a384490406253c94b40d1805e001c204406d81a2035c03681e301a303440368971005e23dc003899d010a06b406a80f5044503564b8899d005e001c0428235011600bc4ce8007010a4c244b889550602055c0ac815b112e00bc4ce8007010a30e44a3889d03c201646638435114d03460368971005e23dc2e380d1000e06b4159827f01be03d406a40df81be23da159d30918b909fe152806d12e209fc4ce80d1046a00bc00381ad11ee4c241568c15011606540cc82b301ea27d401a42b380da25c401780d58016035213fc06d01a2078e4b8827e81a300bc00384bc80db00bc03688d901a2049e003808481a301b414d815501a2055c30d80d511ee00bc0a6827f0ef2001c46d81ad07aa2a2c35082a5033200340ca81e280db03440ad815502ae01b430d81270eb6209c04084492612101c655427fa612325a093c02f11ee056c0aa8013010211240038b490ca62d1a06ac02f11ee049c0038013166501b6068806d01aa00bc003808504470a6c093d3091751035601788f700164b342b48983174a2d7c281811f173a00645dc8301274101b647b80d1024e0354051802f11ee04dc003808500da28ec5b8930905622dec5c480dd8a064b32036c02f000e01b461a8b3d149a310a036c02f000e02140ff806d0602088a036c75b104e028c0ad815501ba15a413f806d080e1c6403588ca84ff23dc52582b281bb23dc0a68799035a03d406e806d261232aa036c75b104e01b4203422391ee00bc0038085029a1de43ad882703fe0e5c1c2811f0ad206b407a8a8b054a4c2465586d30116088c54f8034835b4c245a4412796c2034647b812701a203566498b7700321d6c413896b080d034647b802f0dc2002c068837512aa0c042e38007010a1d8c3f280d518b22d2c12d8cbd1736140c58740d5805e001c0d687d30b8e00bc003808511ee1d8c3f284070892035459f8b4b143a2d6206ac8f701ea2a2c152827f01aa2dc460484870a0626d206ac8f7055a03545b48503090d0dd6017800711910346017815b000e002c1c9838d072e0e140ff80d117322ccc1ba88bd11ba076c0068b9086eb0344017800b03fe2e9c0038397070a2554180837507ff003445a437596be2e641c9838d072e0e141118b950da6496494940d183fe03445bc8c3502b200bc0ad8007168e23dc0058a4b011622740ed835f801a2fca159c15b02ae056448a88ad0403014c49c40d191ee00bc00380850eb6209c10080f515160a9437081ff005e001c042875b104e080447b827f06be140c1598a4d01a22da21afc15b02ae056448988ab00a624da13fc02f000e0e4c1cb8195001a06da100c02f000e2cc41008406824f00bc00588f702b605544aa8301024e001c525808100fe11241018407252e1f4c45081ad897a1d72093d4d70dc225544778063005e002c2ef839302b605540a58157071a17640ac808100fe1c040938b0f12262494455895d0e621b941ff874706be25b44ad8959001a255c582833b054608f44a282e50fed049e0ad815500fe080c040844911de2554380830100c600bc00581370a060dd425183cb035a07fc55b8127005e00340058493073e0e4c0ad815502ae0e340ac88a91166229444c88970af6147c05588bb12da0a8c3d9867b25c612e2093c15502960564315812700a6247449e893512621d1c2d2896d0a3e11e413f462b805e05540a581570bc617640ac8919120a244448680cb0e8e16944b6851f08f2110c1dc8b050eae17b42bc862b122d06b60ad8155005e003403f8159000e25541c98157072e16640e281ad118e241c44d8053124d08d69848b7a81af056c47b81550032035c2048b770b32001411a8c3317e201fc0ed8b5081ab23dc4da88ce819b033406a48c996662ecc5af8a4d174d033606688f6918f078c5a640d591ee05540ac8928819b033406c80d51235033647b815502b224ac06689b0856723dc60f82b319e122d61148c86914323dc59e887580264a62368c4350c1a18e232dc5430809102647b802100262d1214dc00b005d08062278b5281a30acc5c4402f82aa055c08e802f00060802017c5d90bc600bc223829b005e05540ab80d1023a1024368897118fa106c47b81370bbe17441c9815b071a020410080050cb60f4c1e7851307aa23343388b010546007c00c8b1116d1196e47b865b004200645bb465b853625c463e802f08362c9c5d684b319850806017829b0812056c0aa808118fa106c2ef85e3010a0fe458083cf29b103461008c610536224c32d815502ae0a6c368811b060223bc29e88f713ae17642f1802f088e25c463e841b0bbe13540688bb9119a26942dd420182aa055c14d811b0602224c4b882008da30a6c01785e30bb21ad630684468cb731f414d88f7037605540ab811b0602047429e88f88b4717bc4c045a18a8626ea25ec8f702b6055400f8013010a166459c4085810a23da14dc02f0bc6176421f406983b62582017c069264e00ba0b4c0591139032e0ad815702b208444848057112d00be0348b610196314c63b80690bbe))) (q (ReplayFast.packedGroup 6 0x1a861bf838b04511a2e2d484688caf113c55946518982194425283cb095217ac32b46398c72297c31e42af855e29b232bc41718a119461dd85e90951193629580f6847b0d0c07340bd8a3202f411e462b952a28b40fd46238cd2132c253434f869e0d0c09043f1a2e60c0c86440aba68e0fc2053c0ab125e029c4f740ab8156029449a45398bce29fa17ec2fd0a72043a1b2c3650291089e36a8327044d18862c4848501ed08f623d823c8c3f187c0ed81e721c1187e80c81e11fc1187633785010955179619e836301cd178e30a8cdd0ad60c9c353431b95a6039c18d82b28bbf120ca6345d987160dfc11581cc8ba32964282845d08b6129439d82648b8f150c181873d093620bc92288832806070a2dfc50907a5158e2b1870e8b4b077441f459f83b64a8a2bdca9302cd15e65429005206e12dc74f45358ed608e2277c601224913b676190cd096a3afa267cce721a912f625e827704fa455a25ecf1b04f23b5a25ccee919ee3c3a125c24b0cc1128e0cd8d7c86fb0df42df8238890f0c0409040ff85c603fa11ec23d012511de1c583910539030e2b4930d0186216a204c2cf0a0e0c1405d80ee87ff16a41e943e9827e03b21d7c1db02cd0e76167850d07190e5e190826c87270c3c67c438d87a2065c0ca80470f4e172c29a896316d61b220d5c10101d906a60d481ab01cd0e1615292e886eb09b41348bb7067a039a1afc5e92482141406f402f805e4e921aec02f29890b46017948e857700bc1d742b3805e52d214dc02f057509fe017948c84cb00bc54e4235805e5342112c02f281d088e01793b482df00bc0b74217805e2b82108c02f17450806017934c83ff00bc1ce41e3805e133a0d6c02f0ee905d6017862282d300bc3c3415b805e20e20acc02f042d055e01785e482ab00bc30f414b805e1d4209ec02f0c4104de01784ec809700bc0254031805e00c209ac02f02e9049e017813c823f00bc97c40fb805e04d207cc02f01f503de01780f881cf00bc07340df805e0f4c2d48a63094e2f2457340d9805e10d42f883bb07ce0f9450c8a6501f2161431c864104961ba206bc45d05bd03562a1865081a30b24a4e40cf828e4cd2066c13f0f1a024607682ef022102161f48c0e80cf46244f0402f929e019c20d80d7010a17642f18443005e019c04288f701ae00843ad8827083623bc29e840511ee00841de8c350e3230d42e885e308c6267c65b820f16f100be01788f700421d6c41387630fca171c14d860f12aa0c045fc8c591696096c65e80cb173502160aa8157128600bc06b80910c2a02140658bc4810b171c4b888f700421d8c3f2815502ae033446b8084819b00bc62e8ccf24d200345fb40cb8bea1a52048c02f00ce10d44b888f701ae00843ad88350ec61f5c0aa8157023a14f44ee8cc706b230e2036c60b25a1019e03680d702b6055403385991331021647b84e92611019e0428067010a0feca71406781aa23dc0488327264e047c655853d261213a4033409182aa055c04888d700cd02461de85d10bc61b842358a66810b171c01788f702aa055c4b8800b11de046c29e830100ce00843b1875b01221f944138085019603345d3825b04ee0d7a066c8f711de14f403380210eb6209c93840cb80ce49c462c409191de14f403389710121021647b88ef0a7a019c010815502ae046c180861b005e002c4b885c716e22de45c68bfb0eb61f94443825b0de6209c5ed8713080a1d3c2128b7e80db021406c898701b2021401781370bbe17441c685e3072e03344b888ef0a2214f403681fd08d60b7a036c06711ee0d7406580d1019e01b2066c5d10bc607fc232896b0199032e47b835d0196033c0ad81570d15032e0ad8159042205a406540d9877a035e5f6806681ab049c017408582aa055c042811c81a3084402b8656819b055c4c986a900ae01544bb4085810a14f40338091877a535a042c15502ae046c99388ef0a7a0e142e88741071a0ca447b8067026e17444b885df02b605544cd8511072e0e1403f8225295613bc036c0f712f5019e036808500ce00bc0aa81570eba49140668c570b8e30cc08d83010382076c04840cd805e002c036808500ce23dc129802f072605541c68159174a03345368813123d0336036808500ce00bc13b8091801a2fc2033c4df11ee019c067809111ee033c066802f02b6001c1c9815502ae0e341cb800d036e231c0fb88c512ca014c4d640cd805e001c26f813707260e5c1c285c701990246017800702aa055c1cb83d10122034400683b10236321c0e2835c81a326740178007072e0e141ff409187a60f44017815b0ba205542f184690b3207fc1d8835c80cf17442f180d100ce11a4928406782aa055c08d830112e200bc0ab815b01aa03440ac800711ee05540a58397070a08a406b856b0e02036448c8905112e242c3a3859f00ce1d6c5988b7b171a2f7441a8889012213843798b05093615e43ab40d9912600bc47b815b02b2037c2f8860d086a06b406c81e3114609942f641e3805e0e341cb80530ff2195a0d6c15b02aa056444c80551241037e3808397070a08a41808155071a056423b81fd035a037c029891c835b178c1cb866302b60564457889d1166227c458864d0c3a339206fc38d072e07f41c2822902b2014c496875d00ce4914a6e40d7805e055c0ad838d072e056453288ad122a) (q (ReplayFast.packedGroup 6 0x18de1a68637152927a6020848d014119062f7869f0c8212b457140678856079c0338a0a85eb06a40c942ef8bd20bbc17a826893bb167c43f8a7293af405c2f991c09393113c1079296937b0b1c1bad4cd0bd22b041ba49bb90820e544dac2b701cd26ce22f80f6936310940f08960935b0f9c27983d0934b0be408449978a8602dc3eb87e514a649ba4c9c997003e264a4cbc9971be6005467e4997803600644cb499f87ce4a223d6d2d51c010be617c87ac933b065c65d8c8707060b524cdc6a1190d2666008897a932f004469749938032004c68048e78bd2179c473849a931b00449a9465d870206da1ebc3d70cba0f3a4c3c2a529111e1613b8aa500661ef41528784930b00649a94983816e1f924c0c4b525090b6e937830305b525ee00087630f722c824bbd1a50bfa469a4b9d1990bfa46724b8c601230d034e3008f86813f027c93b40af81a602ba4b6caf924ed25ae8c585fd230d25a625a895492cf272497449658436039a4aec6011dd5256e30090d292b300643ad876114da20d43c992b692af05740ed808f13dd255657f8793292d25463009190929f17f48ca494b851606b23b7c76f0e8125262fe900e928f17dc8c949458a9a03da465c545099d22ae2158b00913b1a6434f8533267d2226465826c90a3525407843078dda0c1c38f471584320a2c455459d859e03c216ec3030e2a2222055c5cd015503f616e80fc81ff19ec2ce40a5814a03fa397c2ed0e5d0a76175829c814f029c4b9422786c6089a067c5cd019d14d6305885086770cec29a40b5896a02d20dac38103690bce17992e0866b0cd431046a98ce61aa206cc60d01b11b462f886d086130c24a5246fd86861bf2310c583113914c629886208b7316145e143738b720dca428c66710a101e610a807892871f640c949418d961b14616890f0b6614b407b493d84ee386a49cc1e715b124de212854324c524d60db81b105da065a491c1db124524c60ed81e71c8524be3038efc8aff09ec2bf492d8a56123407b492b8416382238ec4f901ed167648a84b5096e447a23ac46f226a11d47f8457f84ee41321dfc59d077d14d638e857f0a691d5e104820f214911be237827704f23bf2237d3951d390efe28d83bf08de13c6278875692530dc41b187088b6316c49cf411f88fa227408f890a85a71e6444a836105a5249e691891d1d4110fe2e985db087d24962c185a701ed154e2d4855308aa03da482c1e113c122264f4825a8d272524934455d8982138e2ae80f688a751ec163890486cf0c849af845303a50c5e164867101a20d9c2f640b9858a04fc35280eb09c602e418b80e711120864126807e817302e413344e382560c2c08d44958eb6203c413849507850a2e16682bf01cd0a16142828b01cd0db62b4933710b60c9498686930e160db427181b2822f0a44a5c8623022e04e2491c1e11c31235e33784aa8b03235ca2980b5816a4bfa132d2c30c1a23bc5328a1905be03642c08264863b0c74073492184820da44a0491f8ace1c6c20985eb08b6115425484ab0ed614a42c680f68bc30dbc2f0491d83363aca19ac5cb0ba6261207fc33501fd0946128949e92370dac0734919a14a245e0cd8dd088ef05e4004847689db487c78c84b52405133e27684cf21f9245676a8edb09623b3a37ec6fd0f49244e1a3947e922319dc162890504d1243e2e685db0a2110be21780f6921b0b3c36380ef01760a82485c6670c1651b2484c66f1141241ea51890591962b2247cc5590b9a172442f86b5082523de263949891df115438648dd9432078c22b82de91b7116c22a826491b32b1c99f94ce91970cf45db94cd11950a261448840822f127c08b80c6898312ac25484ff098203da46bc4b504fa1d92467c433085e116c0aa928901ed232e47180e691930b1c98648c7816204944fd8120918b179c2f5869c88ff11fc246808088030e9c4c784008d1f17a4363868f04d122f61e894d3079d22ee2db807d17150f261ec80170792101c26f853d075212b42524101820203aa45ad3050f160d0409848b381de0a8436348b185222542457c543290522b66ab85fd1aa522ae26b94cd01cd229e11087c2914b320c6d54191834a0afc0c848a381d613f4088472f85b2068c07341b587060b040da429d85aa0dfc14e4281a7a64462018c281006101c6008808b00e2053224ac3c9092a101a141c28329920b1c397826d0bca065a450c503113f12ac430c4a70dff0f4c53185a90b02218407b43678bd60f4c36585b506ce1bfa03cc60f00f122762d4847d01ed1abe3578686913750d4886457d8a6615f244cc27714dd225e308854a9127108c4084889843206423aac26b0eaa09b241cc66f0952129c2a684f501ed20a62d985b71479204e091811d06821c5a367c42b0d9d1fe610581be8f67113c21184028eab0bac56685dd0eaa00c23ccc25f04c222523c3c00b13790a7e14f87a68bbf01fc2ef80868eeb1f0c165836f01d51dae08e836502411d4629e8c308e8f129c29e8b3a8b274cdc2b48357064e164c09047018a1a0b3c07782370d8d1b8621581e707bd1b262f485670d9212aa36ac5510989132626493368da7132c99b46c98bd2179c2b382d10951037e2f480df09551aa62b284a888e309b413385eb01f6074a229c26b146e00c214dc675261a0a6c26d423388e2193c119882908a5) (ReplayFast.packedGroup 6 0x29642c742b5856a11448f4844d23851146228844f235516ae2d586ca959b1b149f686c6959309dc5ec464d8b4e1932561d39b0ec124f649e8dec9583076c5344ab78c02374255ac4f304012ace0ed9342955b0a6434e49ef8b5e03da232c5af13de1192523ca470ec114c629883ce85a319bc25482d111ad1d1e33787468a6b242c2da853495530fac07b43878d860e1c3654a9f8a0a024249fc60d127d284e509871a907319bc41c855909512a761a18ac29537120416f41278bea131c587812707751e762f8860d0da229943ce863c952717c4542c60d292526ce22b89b28f3b0d343ce4a7f94a20b7c32f491f8ace1c6c2099243123d297e33b889e949709ec16e44e385ba474a048c09101e10eb62c18485075a0f9c27184a4947f4cb409045838b0616242524a3b895612943348bae943b082c1f14a158016204a509c5eb0951283e0f081db2065244e48980f7141307e4209491f88ba247a502c1d501cd28061d080c68cfb17d433482f70b0a23da331c663267a19f21f2c3e5077611f4386471d970e16c458c45538a121c7221bc1fb152a4ee2217c433085d10c65338553159d0aee15d860d044a105215dc60d086e10c449282ba93f7140c2d843fd81b223bc13f8a6484871db4040824307f927be27d80f68ea30c1428384ad0ea2235a4e0c82713dd1d1e2818747155d1d9625a827b0ec9265621583a6928b00640098d02908336744209074911f10ac4474931947e0e9a491c12500b9244e2ac894491eb10dc21880f6917f00442cf44b9897222fc8c284b5233522fe2598c5a911f283c1ad48418336401a1efc1db07bd20fe49189311c151ffe9a487d08fe709dc76440bd8fae1f443bf885300be02f4312438386d20d841c1837f294207323cfc1a3034a039a3b3c1db251e223a3a5c60f0b851ace21086268d63150c18186b10606150c54d86b30f3d1d261d59331100e09bc9228a150b351c7e14894b88dc7059c99887bf095a495c95394b2878b0f146b0405380a622fc02b899480a7014c02c88f48daf19dc1ba819704da072c2f64685808a14dc1fc438f80820e3a2e0c5af0101107600c841c87ff142c1ff42ef87d60f3c241805105de000c071449584d609b441082eb06fe0a8a11bc2c9046d107625884eb15ed0f0622483c08803080c38c43c184061db211bc445046e4e221d0c26f16e90c3633a826d102e1c2a0d9c37f061a06cc38543798dc60d24420435f864a216c993856b1226048219bca170241037e28180de85cb0d7c20e87ff0ece4b942e083370dae0de4172871f0d110cde3438685066e1c7a1afc7490e961a120e7c49507420f0a01cc039241a332c211835f26b2073c927801b078227dc9a843c1807248346658423107d073e01c920d1996108c0e7883f26a1073e3f98ccb007248341e083b326ba108c3f98ccb08021efc0b181d70fca0d7c9ac8039241a179c4e08197039e0a94180825d1e46284c963925c93831fcc66584010f7e00e4906835f26b227041ba8f2319b248dc00192ad1439270610a821b0fe610043df816504de17a415289c11e460adc53d80e693831fcc20087bf02c6075c20087e50bce288c12e43c180724834665842308021efc1e0483f807248341af888b26b10f0601c920d1996108c0cc819304060f049ae84010fca06541528039241a332c211835f26b21fcc2f389f51e4628d412c923702be000c4b08a1c880300e4906835f26b2332c2f4880b24ae0eac256883f26a2100429e84a9247e12cc53a92370006287241fc35f13ce4d621e0c039241a332c211835f26b21fcc0ed8a11107e1f5c2268b2326a10d7e1af924f191a4d7401c920d0fe6332c2118ccd26a221f440592570ec60e9c1e0840290fb1efc3eb8a7310fe28421afc039241a332c43e802326a2108c1af935d164627021afc039241a332c43e8015143a108c0119351003e49741af923f0fe6179c001923709660eac40689f5251e1f9c4fd49dd895214f4a4549c18fae1efc3f98a730302284243ec60726a200e4906941519950ece2118c2514e500e62f389dd26ba281451d8a1d1402332c4ee935d029a1e0c000877714121b2491f8a4b246e000c50e808b07664d441ec8bd70072106c303819914ce493c4e081928767332c3f98a0913ba4d74364923f149648dc0018a1d011605343c180010f72179c0a5887d0892493c1d9807290fb27749ae8c8d26b228042f38217026e1124101887c93bb277450e8a3b9412332c3648003247e292c91b49dd9402492451d935914021fcc2f4814d0eba1f1492289dd249e066c1048165031a09bc152929304d209547914a4b8bce12cca2f49dd940227743f94a3b94021fcc2f38adf26a2181c9278a0d80021ee44ee4a098bce28ec9ac8adf26a228242f38a3b26b22b7c9a88a0d1e46284c92e80210eb5283651d9359251e292c5068a1c949732349ae87f3000648dc0ed8ce094771f9c94787f30eb6004400c801b143a49749278a131e4629bc13b8003246d28766e985ef1b9d284e1628374941b28043ad4a098c0e493a502d359191a2b7c927860726a128062f38011002e4d6456f935093f728d479149f58bd2179c5ff836685e319dc25394a30d360bc435e837693e31d743ad87d313df203458b48fd89d6151a444c88904d108f61b1823c8d6b162447e83ad0d6a10624f6c04901d5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52ec5784bdb97b6216c137829b1c8239dc530820b1cf12f6e42d826f17b60824530933897b70a6c9e6441f8b6a2bac5eb841f2689239e50884231649107e42d826f064a19d43058619285a03443008fb5127a4a842f68951106a21c401c84b111cd0b9620f82e494ab100c92a83aa92530c9c516947506ad1c8e39186670c160c9c51685630e1224a43a1490b94aa16c448549298c16199c391892894c34d9c0ee8a6097af4b342b4836d10b64c3419280c3061a0bac151872b06f11b0e77380071a4514ce29986c2978709dc9b94bc180ba4baa5bec42316f906ae28281aa977318047bc44c58ce61312268c67509a2152a5d9c60522b12ea690b855b24412e5615286d8970317c41dd4af184121f5c5d44a5b80ba39b249ec66d137d1fe690685ec8fe312cc2588f068ea71d6c5b346378f6646ea2f1c2770305171630391b680bb07fc02e93448b6b05ec98f443383c21fe202ed2f10c0e01720ddc00b1169017699381bb00ba10d408f82e90c3e0ba400385b48377181c02e811f0376000c66e845d0866076c2dad4631b5510ce66e845d21bd06ee02e8cdd08ba047c2b59327037643248b681db188a3df409f881283774c9c20d805d19ba117408f856b102604fc1af81bb03b64e4c00f8b270eba12cc92287f91df506ee7ad81bb21710dc622385c908d50176303805c823f15ac9938327145a0d5c31b85e306e21c2a02ec11f264e10d421985c5083633742b5817b0ea6116c00385b50ed6264c092805d03b6296a02ece410eba1df4030805d03ce022c6bf45b5a64e16d466e47538c3e001c3a9948528c634223a9ce3b12c235da388c1db262517162b59327145a0d5c3a98bb28b6b116c0dec42f02aa2bc20a0c7f101ed047e0a081bd19ba15ac08f916908b62ee44ad8e59003651cc3b18f870fae2e0208fd32719ba11f42b581bd028206ec08f845b0ed6164422385b50c0238122dac611285e520430085451f79047e66e84490ad637ec00d85c5023d06f60a0861119ba15ac0de87110b6a3db40ed8c4522491c462b58cdd0c221c4422d85b5177242da388d11b053643220dec93d0c2233742b585b50892076c0de8df7188a393a2e2c1db037916d633a8325178216d438841bda97608242e287d7026651dc0de493da64e337423e856b127a116c3b581250b22111c5dc8bc1172a38da5e0d30d064a27940914bb9864e28b45c58122972b4c9c20d861100361d743ad877d2902017403085450116075c1ab8bc10006360a49ec93d003e047a49ecf6f05363d6a08fd3270836337423e856b0c221d743ad877d2902047c3b581250b22018422381d70a8a0d5c872411f88fa17242e585b7023e191c8724141927a05045ca493d97723374993856b08922f0c49e800303b618045e4d4631ba124f620d8813026617140ed86011bda24f42599330978b12cc13b93308b8b006c10485c4978705049e64bc180362c9c2598ec497732ee41af94851c992ee61af90bf028315ac9938327145a0d5c09186370282178a5d9c6370bc525264a4900a8abf4ee40e9823f04560dfc21b44318abe10c22bcc5450af110c621784309763000c6c84bad8006365a5d4d36722a52e9e2598ba58df6517a49cd21b127237525d1c203010528d651a8f1c95571d8c3f28279155649a25d0c603224d2e761378ec88fe313ec3f84b9b8c0218148d14b998c0a48925cad0cf290a3962320c7230c812e4e13c8b3e972300546844b8d9b562e260018ef6970f1efc3f28a34970b00546cc4b8183b61fe24fdc7230545157e22d855f255d1c76340871d09fe13cc47a411f823e111a38ec6a90d0219cc2b28611155e13fc38e858b0e1e27ec3834b7f83b607040b3830104de0e623a4c1db08461d221c1c1db138d0dee17d944e85db29ac46182ed07060b520abca6b06f6230c10e82bd0596055a5bdc19917e92de63df8aa496a30c0c5a84b7784fa25525b9c013139d185e30b85ec96e319cc4304b6d816e1f5a5b4c54325312d9e413948a8097183c10e88c30cfe0e0c0254b658022273a4ccc27913312d862a1865696bf150c5acc4eb00264c225a9c421250d2d460098b4a969b0c0c5a548d789be14f446b4b4ba80a2d2699187188f871f0c1bd403f8b320874535824d007d1f0e307821d0f8619fc0254b4784062672144c2b714be0c64339828901ce2d14262c54f09892d1627f84f301ee2ad410c809701052d0613c89e716591f8613c82b114d9095e1818b41054a095c3ee87e10f7249140b2887f24dd2d060ca81970332080c0b2928b24dd2bd621181db164a070457a86e2904b209420346fba51e1f9c51a44d18bea134414886fb0e3d2cfe00a8bc0967b076ca314b3b84161c8259cc4b308e520c641892fc966709dc12c468f83ce2fac0b143178a1a0b243478316878b12c41e24183a496060c5364ae395c62c3a598c4231645165e31282338b2e08ca57ac26f15e92cbe0f3816695c32b841e84b2b88462c9a1bac37525752ca600893be96434b240ad94ae9633183c0e949bd937a20f2588c671058e2222582ca7519a11cbe13c872e846f143411b831695e709dc2598af295f31efc5054ae787b20ea2571c50309fe13cc2fa84c70cfa0f9407b4ae1956a0f3a56cc67710c3141443092408e5f066c1568b74836b0a3c2fb866b158e22740da82c50e5e0d0c135458f882e) (ReplayFast.packedGroup 6 0x100652f84f30cee1c341d6c55d0aa21302179c2c103560fe42ea848509160bfc13594c114fa00bc17981928667297c27f84f312220fac07b8551296616343b542ff856e0c2c0ba87310c7e091c11f8192835717ec30b417f835605fa102c20324ca259a0d5c3fb0a0a0f441e9814301f3141404289ad075a002c54f85b701f1050e28283d307f61414531868b08d2172c0a18a3b03561e9a0bfc17f05fe08148228e171e820c0c00c8b4a85530064992420d9e86006470d4205877a38247ed8f3317ce2f8c18180190e321d8ca199405041a08143eb87e505520ac40e0825b066618243fb42ff82fe0bfc2008909098a2e0c00c9382898b2d3425dc5fd245111662fe8fc4880324247da8401003239f473f82b1156510065a6922284af09e412b42ff82fe3d4471690ab0eae006439042d783b61a4a156c551255503e607c85510ca105fe8aa8909274d057e0af8d05003234ca0afc011002637da069c50d14920fa453180450a6e1a14062c00b019902ee22c870c812f025c069815f0176008c00a801f02fe164c062417fa1ee3ea45f28613064e04fc1c988b6818b437c5b88f608177181c04b87af02be02ec0628569266e1b4c001859317e23d84882872f1af9031605d809701a643dc1ab857117c902ee04b87af02fe19cc2b4859321be3b14920879a812f181c04b805d2356034c8ed86731142424a04bc60701a6057c1568097002a007c5f28569266e000c5f88d3a812f057c15680d3012e12ec2b48bf1266d025e156815f01461ebc12980d302f612ec3398569259a4cdc26286d3000614a40d885a5114213fc55a80c50176030416b86dd01ee186c09082ff028a0c0418980e7012e100404145a5971a2e4c8e244bb967a2f92156c7af01a6057c15685a50ffe3c32156c979055a007c3028b3e855b1ebc4bc80d30ec600043ad87bf0ef6494c41382ad0f3612ec361479b8ec21e6c000878f266e12b496684df04ee0abc0588bed167d0ab696684df0c02181459f82ad16ff2a2c78c4b3f9f2203747dc49798f5e034c7d48bc31e19025604a807e806b03d401a47af8c0e034c3d79147225e24245d947af97ae05fa2d2c569266e16265f88bde82ff180490180d381a6002c2c440d392a2181c9ad817f0b12000c06986131782061437385a527f6007c5558beb0f5e2fba2d2c4230b4a24e600a8ab68b4b184c580876315560f543df8a490c0a24e42a28b988b13034c0c292ee8947090c28a417f92524f32069c17f094642fc06981db188a4552251c0d30946007c2c444a38946216c003826f167e35f2251c4a3125242fa251c0d31782007c42d826f094616265ce885a8947007c8678589167e3b140018d7c81a7181c069817f853616d2069c05d01a62dfc0bf84a3227a4bcc49e8bb9052e11248aa9153041610942d244a3976224f411b8fb51f66082c4ad8a6082ff42fc2518b7e81a705fc069817f17350c5e25a854522f905fe18b805d09662dfc4bc90bf02fe4bea5d8cbe9272505fe21181db02fd2dfe49493ea92b709bc42d40d389de45a411b80d2862f0c5c494895a862f2f0418b8b7f261e2fdc5d8819b07664bca5fbcf5721722eb6524829711270f54224889296ff0c5c4bcc9290947437c11b8f60862f2f0418b84a3167a4fc2251c97927d50c5e5e08317094618145d644a38846216c4bc826f0522000c25194e11b050c5e5e0930f02be2dfc4bc8e88846f0c5c11b4b35966a4492384c3730e112fd630392f297e7181c77b4915922a03fc259914c95d72bac8a54bf181824c125f6c125055a49d430d4bdfa60a163445a47c7802a50522f1c60721bd090e09f82428b1349243e344d58b1213520c2c1850bc51ffe3ff87f2966b17f4893417f964e0eac0bf880c92f3076c192842312f22cd429e877f247204825bfc32510b604fc45b8347260d2dbe00a9416966b1f5c3df8b7e8b631c1c2d8870e82ff4a3c3b4817e95db1d6c4138423166a522a2bdc3d50af51a4e13c869295d712cc76c4a5b802a007c69c4979a916207441387b90ed22dfa04fc19b013d157e30391aa883f181ca25415f95d652140af841f02f652ec3df87e50c0a4f3430983270f5e25e449e855e92f3184c6ea80031469057e0af89298ffe232e3b187bf119506160c5818516dd232e2cf818114e51ffe0c4818504131ffc508415f82be082472c88cb1c82164c57648cb883e39041ab81d71196000ca318d0c91970d5c0eb8deb04ab108c5e2420982be296a0c1c53d1251057e20f815f083e006c0c1825529761efc13b87c70412433a3e3c0a30846059c59381d703ce12b42598357266e232c87c4255883e060c02e948504ee52ec3df8167272243aa104c97906ad060ea428bde82bf082400d94bb15421c643e3818302be09540c64be5800637125efcbdf0036107c02e86e717ca2fac5f686130f5e2aac5f7c0031ba615146e74bed80ba2f944ad801b08462c9c25693370c0e43dc00d8423164e12c4a0a90e50a8a43825f5c0010ef61d6c42c842503ce189c923806104f20cea5f2d3e10f5e000c6dc47af86ae15c60eb94628977076c211948b02ce01841d583a70ae209e413982390a3e1ebc25d4bdf80ba3c0400d86071dce505477b4bdb9122048a578c6010c0e45b220fc41f17b6393420f8bdb00ba44f400d817b15e242fc8aa8929089e2f7629e929895e3)) (q (ReplayFast.packedGroup 6 0x37c7da80df04ae440c00380dd017626b41d68673001a26741019221056232943f142578816037c8aa80df2442037c7da80df0fee440c26e82b104ae001491187ff1ba1095e911921f04ae40fa3fbd10309ba19a444f82ad0fee21e69118b511ba1137688188a10ce6137432c889289bb4b3427993370ad219cc8f4921f207e28cc43c89ab242e374400184dc91431514449c571275a485a434c40d0c751fb616a81450245037e9c1936b01be21a400293e70bfa1fb49144869a7ce17f406f922910d2489412b904290d3037c9148669055a227c3fb87ec8817037456f85eb081521863fb889e9023183456f47ff8026501206fd3830ce6037406f8531935a02ec1d640df8bfa037c3399337095a14c432c800523da465490d927d1ba914c69f385fd259a13cc99b856901be19cc8f69195208614c426e8003168e239a3fbc4ff09e603745548ae0894b12946ab47ed969a004c6ea47e1802650523e1c42324b6522a2c1c9ab19a114c682191ed26d2486a252d3691bb90c7e300831e81bb037429880dd0ace247c3e18a3d0b06236c25247c381ba247c2b384f309fe1dac2c880f708aa12141e747af85f2043a3cec5fd21e51e6618189ab0e321f9452940dd8f32037448491ec8d271a4c1e9479b87a20f4c22d81548f3303742b8c5fd23d114c643085eb0ace15c2205c6c9123e159c44f85ed095213fc20585308eaf17f48f647478b3e42da397c66f0bd91c762b381388d53076c4bf82a526851a0618194328acb47ec2fe91f4882345ec2fe917e81bf159430886730bda037c34086a909fe16c42de835d0e3a115420844dd8a8a182c26e858b0b611976a6681950cba4cea071c2f901c5125633b84948e434f54749469394c61a4a386c6011a851b7613d8fd68d173a5413c8eb8898b18146f0437988920f5440843198c021a2a186c09725e10376484942d01b9045e15b82c10632039c1a4879881bb045c18680dc822f045c06e837914be19dc44482a509be2b64484800500121312361c32100122b4418488908d0b0e2c4cd445981ce0a1c135430d8cee2f5c9668659061903e633b8aec81bb03e406e80f908b21a145c14697909a10941ad806b19511a1600686730cb22dc4a13937d0ce6006434289f1129d1a16339801913e246545198593219d11661bc80f908b22e0c571854516e219cc2c98685200e3e0c8c8918f262e433a342d4270d2e12044f84459a6d60de407c8b8316e219cc34289bf0b261164a13855b20863ee435ad3d919a11a165b886852326401c7c18279093d1a5e9b489f100323d02342cb710ce62bb400c937c81f3242407c8b82828719a44e140f98d0a004400c814301f11a4e3d385cb08d103e61fd81170d26303c980800501f23672349cf83000e34ea0a1c68500324df41cf81428d0b50543428117001a4482342d41506f2045c342875b104e1a2c227884c8d0b05743ad882718e219f43428693001a465a349cb4d0d251a1656981ef0c1e1a2c3f586850c791a4e00690ce8d1700348c8467d801a463a1bcc909182e0de433e801900223d446b3808520ea303c44993008d0b106c34b467da82a003483a4379822e0374913430d90da15a41928379061915d62118960860f15d418346518bf2251a01ac0130069192e1cf89148c3710d45494617898e19f22e8c4350f39161624286b48b0308ec43440ab8b9602aa2b8c5d12601097e2e4825e8abb183c3e1438f891a0e3a281c56714290c6618c89ba87ef14ac1fb448b886a24fa04bc15d012d0df625a858085a70bac169414f829e0df217bc5fd1add045e17b811709160fec281850507a603e41e845038a062b8c484800b000e2e0c2ae8f41208641047508019056226e22aec4bd093e3edc4cc8d3a893f00644bd448b9212489a08bc14305ee045c24f848b0a073dd472691550cae14f42fe8aaf22b1122e2ae85030ae24db49be8669170600642c28aed09151616334867b00321d74000876125321f4c3dc925324ca14f409c85850c1346542d2c5fd2321161658b8a6f007209dc2f68ec50c1e3c5a2b8d36d0ae24df45c180190ec61d7459687d304f2100c21191928ae315c4700844f1f6915c65c18019089e1d8c43c921e8abb0fec1e98a6308d2172c3d3868b000628ea24fce2d1ea2429432b85fd0a7a2abc854445988b2120672080191ec111667f38f61220e1f84882440180222aaa1b3d16522c50cce22c8fc085ef045c17b905d0cee0c8426d8a37214a0ccc83a800b15c60a8c1a285d886730e5c1b3836926bd0cce2118747063f17f485442f7920e0adc52f80e912124fa405fc6770642136c4fa8ad10236192c24f8521068e02fc17b82a285ff3e1c2fe8f8a82ff50fc7b2411782fe297c0bf81170a06489a177c2ef03f2097c31f42ef863e07dc11f82f484bf16141ae94b2822f241c1528a5f09be24244888333022e001c00584c4822f06e41fd8a5f079613cc4838909267e0b0407484ff122219dc42a846917c2120c24082ff022e0ce4185825f03520bba19cc67704d61c7ca5b811a84bf0b0415b825f06161fb40d4833900a1045e15284df13a6045a17fc2c103560bfc13594c10c7e00bc07d81928667242448382a514be13cc26f89110cee06e41fd83cf0666274c20082f3022f045c262c4c10bfa3ee478e8a8b1ba913067da8b7f1ba1122e72c844f2321) (q (ReplayFast.packedGroup 6 0x49429e8486841b000c759406580ca083411c842107ae000c002832a87af108464693690006079c5e28ec484731204646861902ba17ec00190cf0cf607744bf82a5134e32c2106c23918e232340018cc9219e076c4bf82a50ebe269c776406580ca12bc11c8619088200142f3812f009e18640fd842107ae27dc59284f303c20d6c5038649041913ce70580191e6912be0328481800a401a052c01925424f6400088270fae1dec34b40658bce04bc03280a508424da49ab89f70f7e282c0cc8c6d090104be09b839d09e5019609790cf03ba109443e8a0d0efe495c02f884d00ca3962097c5e7025e076c506897f054a0b3c3af8f850032396c4668e5e825f17a42f38e3921a233ac46682790e022cb49ec8f58821b024c097810d000641d425784250746130e2598eb2895f108c1d184b1096633b2086c00500061824086823908420cae1d184b31d4104366468003021a10849b481e7178a3b2a173c6fb26ed04be04985e7025e095c21282e7074612c4195943b0bee429a195c5e705ce109411dc23b00060caa173c2e7092b00147e5432b8bce4d5c5c38eb2847700949ab83a3164a1efc42b84b1095e079c50581670d6618941398271047641740cf81c10f920c0c4ff42e7884a389483d81e705ce41540018ead04ee2e1c923877f24ae017c032884c85cf4b3c358907c84af41d421183a3096212cc0018cec825f0014049812f00064db42f3810d0c124d5c3df87e5170e28d42fe8f18825f024c0978257129210845928feb03c207041819043259e411212bc9490473108c1d184b1007104be08686190bf61824210936926ae27dc1d187bf10ae2cb45c184ad04de006450581e703321acc7b081950e262f3c99f869a821b1824052d3610071024e2f3804501ba12540018005012641cc7588fcf084609dc59187bf0fca059c0eb81db03ce416c9b18b3703a5024e00280032696018c9418045191a532c26b839d0fd6037c1c4810d014a0fac023804101ee04bc8188195054a15bc195802504ae186421281e7088207ec4ba8a0713a2235423d823b01261e2443189a7047102966468005008a0f3c100856f025e40c41e78449004a095c30c842503ce213422081fb13fa24cc4ba881d0a4a02941734257808a460c2118256892b001402284951c2a40147e7842313ee006479f804f809e292224ac045092a41cc715842313ee00645d68f4e892b179c261804f092a04dc279c21107262e2c45d85be809f31b4167804f0889130e2f383cf1492125409b821111760e4a24ac045092a108c66689f71c7e00647af44959cae43347c08459a7b221f2040c04508ce0f4c04081470a2910f60c581890fc5102e2b891ec861701148ed42f390fa495c42642ef978e1f5a144c95120e90a16022934484d301149a7425f808a453a05fc045017e3ea212bcb230f7e1f945a7803883f301148c141ab884616ea076d1110bfa445a06ec045240e0114062c5fd240502fe0228e6f2402006460140858f3a43ba022c909285a24240429227073e06ac05f850507a20f4c06e8047008a064c03e80ec810b02140d580dd017e14144d680c4835702fc28280dd07a21e9c07cc53707d1021605f80851212465405f80850b4902fe48480be81bf0a2c0d48194817f037c06e80bf0cee14c205fd42d017e037c07c825f04d21a2c85440bf81be03e452f829b000a02fa07cc25f035607e40048285232a095c06f91ed0aa234fc00a80f8850b06ac12f826981ba037c33b8459215107e600281ab8356003c0d580df01ba07e4261854f123e1e8457041f983f2424c0fc943d01be19dc12f82ef03f206ac9e781db08461d2437184ad04de10f4a59826918aa166a0fcc40b0356003c12f90a901be07e452f84f30cee037444481ab050a1b541798ae083f319dc06e8289111106ae06f86770356247c0fc88608357097c14280df0356000c24a8301061643cc81691fb12de3c22185c0df0356097c17790a90aa23ee2177c25f23290a1612f8285285242a205fc30b017d06ae06f82ef0355097e302825f1572037406f867708b1095e06e845d147a13fc27980df0cee037422e82571226159c5d594b288b34b2444489f902ea0b0422c46d793f2039a2a8c01f01f102fe33b8321104228dc39a80be84bf18142a880df04be2ae4345c0dd043a29ac64382472935154606f825f15720c2e33b80dd0dae29ac43082c1061606a212fc60504bd153e33b86d486171544185812f0241097e205854f1572037c33b80dd1112297c279825f050a0bcc57086d5001d0a1606f867701ba222416082b714be0ab45a28175050a09aa2a7cbd701bd0bc62fe910284bf181412f82f10987183436e42f184be0bbc846825f05de037c58a82f115ea2b52178c25f20ba0bbe06f867701ba297c48394cb0fd6218427f82c10baa0bba12fc0df157206ae33b80dd0356218422e854d141106ce0f081e71f8d06ae33b80dd14be241ca658861056e0b042ea825f01ce0bc40d5854f03650bc614284c305e1037ea16868b01ba037c26e90a88d1750b406e868b01bd1b7606e845d10bd1a2e55c84dd85da087453588c3000a32ec16a836b0bbd0eb634582770db903069668569266e0484060858d17f90c7e00a8b3a81bf037c18f942d21490c7e06f831e84af0ab433480dd0ace247c4308ae1172e526206fc0df22aa) (ReplayFast.packedGroup 6 0x44009873503f20fec03287ad01aa33347dd87c91ec11fb61fd80650e6a0a7c2cc87f70fda1d8c3df87e514de09dc77347ed87f6019439a829f0b321fb43fbc0131f051fb60fc89cf0a86465c0fc87630f7e1f945378279139e150c05191930a8a2fac8c7429f94921434167829e8f1303546b845998b320fec03281f90fda03546eb459987f601946b387350f120fec03287ed07f61fdc68687c90b311fde03180190d26143469d47ed87f601946ce47c98c2651823c4c3fb00ca50546ce4735a85a1aae91386ab0e6a1e243e491070016037c78e47c987f6094c03284dd17051e2635587890e6a26340058f1c8f7b508c41a479d94ea2e1a358cbb706511aae91386ab0f121cd40fc86b1131a1ef2358c5fd03f20fec12980650f3a1ac491147bd96ca150c0058f1e8d57489c3e482770e6a07e41fd8b57106a21c435585fd0f7a487a3e4c7350bfa272a3e1c01114191ef62fe85f50a8a50e444946af802229d45368af710de1aba3dbc59f264629b23ced10309ba39e2355c4b50d562bea3c4c3fb00ca50923a4c1210246285c1b9c3730e151cd62d281f90e6a03543028601012e48d239acb9b0b491c8e258940a8e13035488a46e381aa446236ec54316c91b561eb8e46805300a4505469b884a4a1a347c1db04ad1a2e3c5813f07fe14c22ddc3030b7504ae09a80e70256046a33bc78b0fd9195e10788be8c4f43542a290d08b77150c39c87fb139a20922d2d2270b4a0fec129806509ba18245c183d7284916969138609199a4fa22cccccd1af915761878131023907e602281f9206114c62b68587023507e60229345008a07e484b44958c26170a0fcc379008a14c40fc849527ba169224ac0451cdd07e629880451cde0de41fd825300ca157424a81f88a6314c42cc8045131a16960058f0c8a43148434f45998a6201141eb918289bb13742a7ca6b043a321c126813f0b3102fe05f8a488a4b177c0c94379808a40c41bc852507f601942d28b3d0a9d16960229096805300b401488848aa31514a5445258a620de429285508b37151490445258b3601140ed86a904ae28344bf80130a4a0b3c624459b808a283c4bf82a5243223a44af8303141a166c66884250efe017c030802906761a3a2cdc00b1e1d15be33c844f041e51bc41d455186f215442798551199a01140ed86a904ae25ac8c68ea500d9154602293692305153e02294188a630fec03283b28a4b01147d885451f59125624a804509e614947398a6b26ae066457c4525876613cc2fe8421008a27dc0098525073a3ea2292ce751f5e1416535821d09ff04fc2ef44f3808a4802257c30f039912561d983d7802250521d9c0451b890de602290f68617076c3b38cd10856203442c877f0c4e01841d584b3067509a6049830b2279024e0038005012502fe1bc829681270c2c049826909de02fc9b742698616024c13484ef0766150ca5384b300063b5a1d9c4230766000c27f8097064e3a642598b270b764c8400d853d1e6e1e2c70643b39fba025c8634093800e0014001809307660c2c257830b07ae0c2c89043d7999a3fda049c3b30616024c85f800307ae12bc6468a6b0c86011c1e883cf09be1124348915a87af000c257803f027e1372049c3b306160f5c24a80931c463924097861301aa3942049c003095e013c049812f0c2613cc00180d509ff502c2598ede89e73db48919129003224da257d06303823aaa24ac30b26d50f5e18590b720a638dc21183d7009e4b1c7ab43d7861643121d9c045228e0c2e0028285800e0a14032830b25d90c3619d806086174094001917726823c02142c0650615095e4d0875e80cb001c032420da4ae2cb20e0c4b328150606a179376817f108c5928a1103020eca032c005041a02fc0e0806500060f5c0c2860101aa3caa12ac543291508361428064838300141868064821b025c9ba40bf92a2019603280bf021a095491381c108460e8c259820c8383011412b90a1060601142118b250382076c0028fce84af0114211866d0bda182c84c80031d6200147e78b2316f1095608680bf00ca095412b905d0c86000c21180d5271e3af212bc04520b6108c0018eb1000a3f3c59182770f7e1f940b3825b03ae079c1808b192131095608680bf04ae000c82e82551d6642ac243c4b30357150c0d54255800a0d5c0eb8eb304aa3f4212bc045276d08ee1938a2d06ae184c3918a9507261c9c384410d817e0a2206ec1db038102fe0328005017e0374086823b199a095a11dc00504763f9c321800307ad04be2e1812e87af108c06a83a309663aa211dd3410476190c195c0031d890436086832b07ad12062598ea687af0014821842307ae120406a904489034b3c2a2903c87af2c24820432b999a0436002810d04af108c001832a821b4d849a0810d0477000c11cc0d51e3d04360018ec528723c6a06ac54308461f0c64c80d481bb02fc0328609090203740018ee701bf076c90c40dd800a401c001804f219e3b9c7c1864304ee46448cb85430cae39645358987118502fe0fc80dd008a00148188ccd008a02fca6584d701be108c59187bf21ee0874535830f03321edc0e640bf808a013c87b80bf012707c43078211026d0196049810d00ca095c21282390476000c002938f1d2908e621284950006079c756827702ce1efc3de877f24ae4994030840504b6)))) (q (q (ReplayFast.packedGroup 6 0xaf4077455d9a9214860088bd0863f30ec06b92a5063e40921bdc55d02450c7e477813d0296116c0a088bb063e155407b899f27510c7e4098ace8283052c22d88ef037a2b3c2aa814081af2a5c06b831f07f6024c74e8ff1204240547f085c70966001c800431f81ae0dec2c3831f0a4216ee7fa8fff1a8e4fd4706452183f251742a185211a8a293470545218a860c0c4e4892b1222005467f431f8b0e0dec06b85bb063e3fd474c8fff1a8e3f247f7854324d6328218fc1f928ba14842e38685063e31d46a446859d2a12cc7e545bb8b0e0dec06b930328ba148438681f90a8602ec4e780150a6e034c0aa8fd90892241a2c3c37b01ae161c2dd8ff51ffe351c36e8e0c8b7707e42dd8fed1a8a1b7470545bb83f21c6c18185bb0a862d344e482a90d0a387c6f882cf0a1a242a38dce211ab21bfe008844f041e2f422c3c37b01ae161c37f8ff51d323ffc6a38fef0a8612cc4e7873d0026112479b82971ff91bfe2c3837b01ae3f9c0fc9045060616ec2e38b4b090219de1ce853089031204807458786f6035c2c38ff51ffe351c2a189cf00263cdc0698ffc8b0f3f9c06b837b07f60f8c8228303169614c66a780131e810f8e05d813f0a4a0554352820308c2214415282cf0fc60c0429886768783161c2b6437b81ae2a5c74e8ff11fc2319c54b90152042171c25a901d1a960dec5a88f3a86f72a5c8108303202a150c4e48e1106f6407c48383c107c5035e54b80d70dfe404c7f18ff31c2640bc13486810022353237fca970dfe405c7fb8fe7208a401c8188e171d422ba43b493768dff001c38d8ff70eda3f9a1fec3fd14ca1bfc06c476d9c2e353c00886808a1723bc1e983cf09f6142c1d893b301ed1c6e7f68e211ab2083c00888a1110a2f4206bc0d72549162654b8c6881af035c8128a970b1230ec22e83d3079e137c1ea876d0e36011e007830308ba0f3c02080470106065410182a50fc51db67fa8e990e0a3fba38dce971fca1c147ef464d827e02cc23f85550c991626810903b20224f1475440d781ae4a9229bc01500263cca290c6011f8d0556431876c81af409454b80d70bd62b7c80b40d7952e001c06b852112f614dc22e83cf019e05549d989788a6f3a747f890151fc2407423a8303096a11b494288bf0c3d1486822885f0a7a15542b089791d3a3fc480a8fe1203a11d4181898081af001c54b871b0a42035c53282df086a23746a5855508ae26cc5c080130c9a14dc1f48f3a8a432a5c4bd80070a4215542b089791fe23f846a5861f0606004c4748f3b054a0dec48a452192f617d400388291fe23f846a5861f0606004c2368f3b04de4c142c4852092f7001c8108d5908ba23bc1e7801304863d2238dc5f5208a217c29e85550ac225e47f88fe10e360c0c46e8ac292f3117447783cf07ce03da42fc00714ca1c6c414c45d079e033c0aa84128e373fc47f0830311ea406207dc21d072e136ca4d82c101f629aa235c60f03e2217c2b3871b14ae1c5c08e882908d525d62fa92b291af235c94c45038ace217c38d8a5908d617244148503088d251e30a935f14860c840ea82c5005e099a485c59d01de0be411a45af8b9616bc2db809086e32b3c9578a5906e1040e081815900fd23e630a81569123001c6a98f431ff6002c4488ea328c22f5482748918c26183c8288937208d203e817884d20951cde9af8a9514851bd633583388cff17ac3f2888704ba1cdc37a4437859e533430992d10be231b40db8357064e0e2421b41bb8ada06ea2e8c2df1432174454d846a8b1718541bf838b045619fa294c13f0f16002c1c988908a0f169c2b685d30a1d0f264078827101a0f22021c507059e31b4021890c81d7182c3398b0d0952242c2d8858b17f902ce09f878b260a0d04194800f06c202cc07544ab8ace12a425585290a2e16bc47c45cf8b9e01d2021c04301dd24ae340892b0e3124363378507121a0c12082ccdd00fa24ca01ec13f007903c64478ff8807b03ac0788105007a17042874775859e2aec6368947299a010c3ba813f0451259e30688cc928f0b3c636893f808603aa499d3270ad6204a48fc3010e3d245609f92790f19244e244862108cd22ce33782cf0a0e22ca484c0b9121124467048fdb0a862722484c2c5027e1e3435292d2920f0c0c39c882486f7199455d82cf18da08641bd48f5905a0d62473c2cf0f1908163eb8303038608143b0473194ca17442aa8a9b14fe092c1c587310915236e2b388f6917f14f45324745896a1d12450c82d06b51b9637286d90b962daa44fc5b916a9221622482df2095218e999846685930b243c645998c1a26cc47a841480cb227c0fc87350b32218c1fd8065133e218443e88a1110a004c74793dd01be3d82442c0bb2696273c2a187630fca1efc4cf80f7073e29bc9a9826f04f23c6c78f8cb10cca2212450c3fb00ca22844e78543117d2356321921c917f1d8c3f287bf073e29bc9a982791bd63c646588e8f1e3e190c49e8ec5262e3c5a450c0110f59227e431873507f601942cc899f10c221f444f8d2327ba037c6be489f9a1a348c4c28d3a910b078ca09487d859e1112431c00b0b3121863d782f9059e2eec63648219a1a1fde00c8d3a8b331f242cc87350fee1ffea0a801300221fee57780d31ea11fde3e482888fdb396477393dd219d1f263f683fb00ca1cd414f8599282a) (q (ReplayFast.packedGroup 6 0x2040208515015f11741e793d70a16193201ec03d01f22c440579015237e437477a912d04ee0c0c16d825b04061f740c987b903320592057c03d015e437a287c277249902be01e80f9202e1064a3e8b11015e065c101850f225e0b6e13b82da8a1f06540cc8197040644e413b81db28822842057cb11054a02bc5888ab3225d02be89c8f9904ee2ccc53687e500261e546da800722e612cc0578af281f31dd401ec03d21ee03e42878419162200f454b8f6109d243aca2685ff0d063b1c3de90c28a1f00f4a2c45078c06444a01eca97007a141c2888b111f5200842878f150fe64542287cb4d19bd141e01e84190a21112e09f86b10f150f1e8f191de807b03e454b803d162210641e38007089615c42ff8f791f0e218c748444ba27a45dc4318f00878f417c2838fbb0a86143c1e38b4d08964a62287c543261222fc348403d81f200f42874571804204ec3ad8543106a17fc3da91a509663caa287c0910a06141e09d8543012b17fc91140918ae247da024c7f31e1500f60248909058a00f2024c13f01f20244024821901290126003813f0d4a01241018507122a1e340ca89ed0b81012609f86a5032601240cb4091827e03e4048850f1169140e2ff85028897112c7bc48bf8896005c69e48a3802e00846a046538bfe3f02283c2a5025214f428385ff0c06389c79445078a0e27ac5d04507a302469c8d2844b09ce194a024c13f025201fc283804907d122162ff910290871c343bad451238503e607c87751053470c588945082eb0adc0ba47d9a646167a3cdc01314191dd607c873196221c362ff853b8c064882288c5ff1051140e3018fbe899b008450640f98f3603e480d913323a6438c77d842f86060b7e13b814784b61f743dc83ae81f31e6c54b81470c1a03e44668731189a455416f88630a750b7e8d286a921a503e63cd91551892051c07c8a970f364644431947c81f318340038a19086a0b7c398842f099a03e422f4147952e1e6c3f5814722aa217c4318f1888331dd428141478f362a5c3ec80070a06210c3cd8a970fd61f640038503028e14f420c85110a773b1c3548f2a8a2309dc5ab8835093a49dc2748fbc88331f6426b879b152e051c2b08741000e140c06588bf06520e244428510828f001c28184d70e1a051c3a088a3085e106420b807d07720edc1d881970a7617b2451c5eb114522fe33288a392822216152947d134e21ee0f39216899b17d4266486384ee2d5c671485fa34a3bac8698cc52331210e63f8a0d218520a630192108fb31e6c54b87d90c0645823f5cf11229643ec9058cc524251f663018f29222648b466292348f474614772918d219a331488f40f990f603e23cdc0d70bfe472486f86a9225d133626683ba88bf26743d1822100fa0ca2217c79b08be26cc217940c8f37033c21784148edb135c647819728d6123a365c4d7191e065c2478c87049a020a35cc14500fa2f4a288c5eb0e821b1436c86cb0db6144229dc2bf0d721afc29d4759852a1a7a070c02109d2038219bc343066d1c6e2f9815b0c791c3609186b1823a0d043584129824604a408e432986522f6a287c5070ada172c06640918b92174c28780908df34b3c81c466388e204f430a81d51486052c10a802f11764c541c989b488e30c841628903032a086c238464f96224ec206bc0d7254918e609294708377174c2e581ba8af323bc1d893b30aa514561e980cf0a2914c648482c5027e24fc0ca4513802250ca133c2c512064cec5db94c304cd035e06b8b1127511206162865d12050c7e5888adf27ae11742f583cf010222242958041058a033c289410b869227ea07dc21d01f617ac9af40d7952e0c7c06b810b1876120408f8268890330ec08580d709024a9481882690c222b7c8038ea1096630849bb87d70bfa410c7f38e170f9a013c950820f06b633d2240c00702173fdc61d848103f2035c298810b1c2e353c008844f16ca053429e8783064e28b410185ce8a633f9c08584810a62353a127c943049e1faa298c6ff1c2d1206007810b1876035c9529025037b33742b5932708b61e6c4678813037a17844ce410b81ae042c30985c32549042e9528ff71876035c0858d4f1fce0ba408384810c3215142bc93a901a601b4750904119ea09ec4aa448185d2409424080d31d423d04009875b26ee401a240c4810bfa4122240c55b201e120498c410b9a9e3f9c75080d718760ba408385870176042c2f889bf0c7214c4305813f02aa193c29284490a7a1be410187d90eb2210a31cc5f10c1624f405d89cf0a7a193c4ce93330fb2020431c807d1025193e09f86a50f1614942ddc2190269042e06b8c3b05d2041c2c381fb0216004c2dd410b81761d8c33187d70b76032407a8bd5207a410c1ad81e11172267c327810b127516ee81e8f410ab6034c821458785d24092281c13f059e167435288a288d712d463143ed808a1854235850281af035c54b831f808a405a083c1f92045035e06b831f187609a49528615000e17f4097904280f707c430a813d042e01e410d807b044a039c1f68106863f0c7c06b85871ffe16ec9818d471fea1d2c2828ff91e6e1a1600989368b0f161c00745c78a862dca2c3c31f1876035c95290451a9e07e42a18a4d1c2e07e410e850514d602eca6380830892150c2989298863f0c7c00744fb99ae26a217cc2f909f6) (ReplayFast.packedGroup 6 0x45607080f1015e00f4001811505020ac435480d521d50ac61588f6b21ea1f846c342b1999a28346e180131f4d0a06001811505020ac46a28f351fc6108c5df854324cd0ac606a8f3d16a23532140c003022a40bc7a487e11ab10456005811505020ac47ac83339aea171c86542b1801605ec18180651efe03346cd4281856204568088f391a922d447ef40f1815e00f400580e10006204422e93d701f20f3c2df84df07aa0ca429e85550aa624b423f8083022a080c140833301e2127441a8767217d03c60788fdc86673fbc7b68d8900261d1a140d3d709f21ebc22e83cf07aa137c00582810666127441588350f72494c3f38a6f04de031c25683a90d52433a194c00b06510cce7f393d709be11741e78adf10220c0c194853d093a4c2c94082a50cfe0654a6682fa86531e8420942db860623d2140c45d079e0f544088281221211741e793d709be20443d084130a7a12743b3883485633e3486c879b1b490a067a490112096356400988aa815f00f400580e100060e7409f844b0a4a02bc29e83ff04061a2c2b683010baa0554224828127de4a5c862428182f60a042d291ef056217f435490ee85631aa4879428185024b14a008fea85033fb494b902e84873dec7b882430a862d9a121c7671ead03860708e83225d038601e80e102760874001824328c2323c30788c314d60a940cc81b7048e0734180825d0fba1ee48e18a9710f6058a121c13b007a000c26e413b807a000c070813b0082090c54b827f00422834881427f9eca1aa47e04041827e010209dc27f01c204ec14090e32036474c8e88ab305620a9448a8f928503038429d40e381c604fc292427f889603847da88792205090e871901b0d52474a0ddc4e900424f22070c03d0006038410e8505118629ac64382a5048e0734180825d0bfe1f946d589ab1f2104ee2d480ce81c7065c5e9836b0a49038661d85ff21be036e35491c881571c540c94041957631b43528219036d00f6055803d01f6010410e813d04d21d2c07080db2282458c6ca915d22961a147bc40db81c200f410e80fb008204f406d81f923bd036e070803d043a03ec0208193027a09a449a8247039a0c040558197054a05ec12e87e51016038c03280db1e09038e07d821d027a09a43a58ea320523d0c8238d5313b2004c448900a81c3038401e80fb1dae038401e80fb008200fc09980ab043a04f41348197054a3dd40538d9081c3035c01e80fb008205ec03280d701b600f410e813d1e01036e9ee803c815700f407d8041043a04f4134854e808300f461d804101563c449ee914a8167337c8964041807a010405580b31df63cac74880db1e0a150c09d40db8c2a180ca308f28816700f40558041187602cc47c803f118604cc15293dd22663de48a0854301c102ae055947c816700f4055905127ba458a020c03d11f20102055c0d7007a4f742ff912e8083087446f813f18a201fc24184630b520dea01ec03d0082011a053c01301ea036a023cb11189100f60208f0d008243dc01e8041008e07e48a3408583f2453a023c041007a011c8ef903510221faa023c04123b6035c01e8041102211749eb80f9079e0a5c27c857901c64d2c3d180470aaa154c1f5800e808f0f54209841b090a16141ef8a0f03f603dc1378591014d010601e8047162205940428ecb063e2c447808f1f0a8602ac4e78013048602cc27585fd0d061a4469289b708920102059cccd1ddd02ae2988b110e410216023803d0a622c440558085050205fc05981bb0bfa1c2486941bb9622441a059c5430a622c440038515089202cc2758690816721d46c2408596220c7c04240ab808e00f40b280b303762c440558543139e004c1218ccd0c11090e0039424837714c47da85fd0a622c447dc40b3815602cc0dd8243199a4692121cb11097506ee0038b111bae004c91487d925cd02ce2988b11066502ae18f91e916221d5a023c03d008e09a40558419016606ec7698edf1a36171c74541bb816600f4023816502f6019478040cd83b64af2059c0b3217e02cc01e804702ca05ec03290ea816700f40558419008e05940598269019a456c2a189cf1eea004c6c840cd84d236343cd8f70816700f402380ab083209a40b286a904ee05ec0328dc31f4e004c3db40ab81563b7401e80470156059439a8f00815700f402381650156431439a8084815700f4023826902ca0b6c0dd827f06ce0ca41e980ab0892090c05980cd0a861cf44e784b31b12004c7b640cda28613ac7b840b381662a9c066432987aa137c3828b3484ff0f441e784df08920d9c121c69127dd06ee01e82690176090c01e8269079e117c1e880bb04d204fc453868b03760ca4352833d06820cfc088838b10a204a413f81db014d0b6e01e804702ca4d0439a841102ca09dc01e8735008e09a405d82db198a0c0c12d87e525020f8c121c3e704860f2c066845e8487090c28a43e387a20f3c26f849d093214f425691f3170210ec40988b50d710b6e13491ff1b860f8c5ea8fa6808f00f422e83cf07aa4f5c26f816501f215e40238ec500c61c143f690b6808f0b6c76b850b27ae11741e78579008d142e78f82dba7ae11741e7857907aa137c16d850b0e0a4482285c811268233148c742dba7ae11741e7857907aa137c16d870522510b6e9a0919680830104040416581ae40fa07cc45d079e))) (q (ReplayFast.packedGroup 6 0x80458882690cee27da199cd5500263d12194c033200d0c7e02085870079080618f803d092a226c0208317040200cc18f8ccd12e50c7e020803d092a0ba418f91070bfa224a18fc041040200cc18b93690c110c5e01e804105ff0ba42054201a86e00f424a8feb007a010417492c50ab6410a019c03d00821254174820105fe0c5c0fc831f119209a405c91491b1e00cc66882cf13563dca18fc20118910c5e100803d00820ba48ed42ff840200f4020849505d2041c7f290232066232437c4201807a010424a820101760ba417f831711924d2c4cf826901ee218443e90bf007a0104174913d03b638bc8a9804119a21dfc15f803d05d209a421282f300c211242ab81250d9616ec0904317807a0104174849508160c5c5d49102862f00f424a8201000e0bfc9b593e7120250942fe8fb90b06486a17fc03d0082125410082e902f60a1417f899f00ca218443e8db921d61e6c7ce42ff807a0104174817b0d56102a100c201007a0c5c46482ff1ff50c5e020803d05d20bfc9d7904685ff002c06b42f581ae40a2100c201040600f402082e9050a002c06b904720523fa46a9855b1142413c00984191e850806020803d05d2094c14280e30082064c01e82e904a60a1449a838b032e02eca63808308c232ec4cf8abb04020bd400580d71d460bf68268d531e8615fc4b442f5933e19b42fa854b03c61c9429c869f0d7a1e1c14c4041807a125402088290e620102176c0d720350b969a9947c823b17fc30191a2808301048db80411899031e3b38b7c8083031c020912e818f0bb402080c7007a46ac17a90170c32151417e86a30dce326c8e2827909622d5c41a880d10e2047424d887307563e442a084e105c90bf633689bf22d10bd6020877485db010401e82ed21be1b9c80b82f522d247040ee825706150bd6005861f08ea2642176d0df0cf61b9c80b82ed22d20c2c8e042ed8016187c90c947c8083010401e870d0cda26fc2a285ff18f60f1490f4281862604d41458b9e848f15143f883171dc501060208884823b0b3c09f859d299a137c558813f05021e2a020ca97007a1c3402080070dce17fc63d9217078a0c2a020c0410bfe374490b85831f69041666887850ec62fec00b8d12818f031c8db80c71899037e25e8166818f30ec123803d023a44bc30880df05da031c30c8545239e17f48ea803925a1031e063810481bf432406f85450d1e45ba06fc0df018e3b82176c27916ae520216bc2d7234104767418c3b048e00f430881050bfe180c06386190a8a0bb4968803918f6047488142eda346444c918811d8ece5202063c0030c2215ac66e932714b2111c2e9873b025a0474982807d0f5e064c0cb80c703320a941d042b18c2215ac9938a59088e174c39d812d10c2031a140c6a50269041600794cb0c2215ac49981050502051465d82f50cda04d419b870e850324cc082813f144d091e01e8611048e4b441dc9326848f091c01e424b8916092c3684247800e002c08280e28377035c81a417f989a46da0bac0d7201504ee06b9050822b1cd49b5410fa7ba51f2070c88521bd021604283c6817342f40fc90e881670c0c06e40afa18617fc85c403d815e03ec58880b3017200f407090ff063e2c4466683c681c3193c81a403d817202bc01e8b11001625aa05cc0af162200f400180b90166145422480fb063e0384087811502761b8c879413ba1d617f43844115822a04ec6668a0d0026370209dcccd141a17f49e04115999a3e72087c0e1000602e408a8b110172000c09d8175205a043c6ab4175962202e409d84eb0d224b1209dcf3d1e863d1c21185430e721dc4412891f1e8904567a48d59205e043e00989e281c303ec005800301722c44070810f05fe0ccc0018b1100160454275879b1b45045650686910026366a087c00b12ed03868018f391a92403c5af9010816702bc05991b716221442059cc3b007a02bc00180b9162203ec05980e10432043c08a8503004228343018d85163e445a070c0b3000602e458880fb0326065c2928199054a04cc07081159f2e51145068113802636aa070c0e1037605fa070c8fb0ece0c0441a85ff0c061c7c9188d151f7d02ce05c800b0166080c0709168821f1c7c0ba88b081c32c4407d90cf03b606fc92282ff00421d72059c00b000602e458881970a4a0a9409980b31b3245c47be84eb00264f22059c00b18f502be05780b3043a038409e914701f307e48ed40b3815e00f400580b301f2041c08790bd2276333488f410f83f243a435491e4820f041c7fa40f9807a002c0598003015e204422e93d701f20f3c2df83d50652155449680830406043c8a390f70d524822087cfe5200a223c81940b3815e04ec05940f191462832057c03d0016038405792c301e2448489e80d522b503c6070803d000602bc28282ed043a32ec2e185eb021e14945358c87048e073408983010d9611243a5819911860a9496180f104ba1f9492b8c21022a12b4500410f821e0bf4297929a822b203c06a902481e300f407080af00061414961874b0016028c0bd80f1022a090e3e49176822b400c79c85c71a9103c68c08f8d202236948cf801317d502be01e800b01c2000c05780f1022a0a04158824301aa42ea121c2b10682090c666879b1b190d0679b8d470b8e3fca158cfff218e33348a24281a2523db46c485c72239) (q (ReplayFast.packedGroup 6 0x184c0958ee11ca61e746cc412b817200bc77b85930256398c4c68da6825709dc211835703ae2f1492381a11cc900be08f8593025606a4333824d1dc2394c8b38277145a0d5c10d822d22da08ec2278211005e07c4220916b084a29da126c6670c2628b41ab8327042a075c11d821107261c9c38785630a7a098c0ca819902c61efc92b948b2352143c77941a99dfa45bc8d891bd08464e445e241379d362702095c67b011e047c0958de91ca6398c21193910f8104ae2c9867b09b209e409591a922ce3bcc1168c4115023254648827916ae00f49a98835101a1a8c00c8873100a0eac21483be825709e45ab8827145a0d5c193821b03ae257c152819503520d2c090853d291645a208bc3411af102e600580b8820b108495640ed86ae28b430985450c561a4c2f083928173041408b812b0006433c05180b9026e09346c18e4701da022c0648bbf0efa15ac66e932708b6106c491876a849b1514100ce41220210ac9438d7c81db3d9c14f80ec826f4d8471f89991af502e637380b926c204dc4a282010a8a093471e8beb1c850936141824d1af10a0e5f59100840343c436a8d82826f04dc2a28201053e1cd46bc8e3d049b4a3487642019eba37d46988b531ec504de0bd90f11ece0a7c355412ba1be045e08281170256000c100811f1cda0324001861300321d6c41a81370d26137c2f091db093a14f432342018402047c8bb4201823e39b430982011b72004409b820317a2112412683cf0a8a0f5445591e6849b3e8c14f856484034d844cc8db6825704ac00180f10402047c73142018eba1df4958811f1b4e022c5168357064e080c0eb806f0c72016a095d1691cce1dd43098003023e04aa0d0c0111b5104ae3368f8f1b4e31b40088a751332066400087bf2362019c925816324a646b413781d70c81045e141916906ae399c0eb842312c2000c6d54105820a01142c981ff21b504160718673008a002c2c990c91c76108c022875115da00647ad40f18032004c68440ab8cde031c3b384ad104e277201fce83007e02ac0198593110902ae019803f01e21b4c26480c106020c4c0488a9703b625fc0d082bf033202aa078ca97099a00cc048803f152e19bc07889bf020903c60788105806615a499b92cd0cde003ca658281024203042c68a17296e1c3c38585e70d761a62078c0330086001c0828fb2807f00fc0788a970122045c010812b000e0804168824d006619bc57690ce85a30804875824da7ba000c61e420186062b02095c03f152e23e43548884822f00cc0488043022b17fc7da403f952e00cc0788091000e19bc08a804323de194c01084cd022e0874461876d054a00fc22481330499045e57690d8822b024454b80f10066135c47c812b0006010c7dd80210ec61efc3eb81151d9a443c13b8b2e822b220410040f1952e024408b80f1110a024446182a5006608742ff890d0a4a04cc7da8021022a093646b93c8822b00cc048890d08921b2a078c033121a03c45a68021022903c6019890d01e1045e08b905f012200cc26b88f902560934442412b8cde04aa126ca970d52093213fc5671795093654b8021176a17fc91742018fe63c9208bca97012200cc3378117191a4acc6458f9c82571834168854d0ab216643a085db09ea14cc41c41178066010c2ff827e822b005c69d40e3808a1dd2048c033010b01144214041827e046a01ec09128a900ce01e80330c16038c02089bd189101060718041007a00cc24a82e90172041c042893d063e33348ed4085807a0104174808501c700f4019860b0082151424a80e30cea26f41ba89bf022e08640c98199049a020c22481150c1204ac10082ff0962256c36642ff999a03b2100d04109622952095c03d0066038c30589bd0cea26fc08a84230c110456020803d01c600cc30589bd05fd038e01e80330c16010430c849505d2038c09581150cda080418590bf05d21864305866d199a0802185c39f050705ec3e44201a27a4d843fc4115808204ac071803d00660454174854527de4d842b2412b81c600f4020803302f604ac100893d0f924482100c04101c60454095c03d00820ba40198317127a45da071c03d00820ba4019854504024094071832905d209a4211940b13ee12c419940e3807a12547f5803d00820ba4134902502ca038c1018221043204ac28a807d28860a0c00988ac85071c644e783011449080601e80330c320804638806c840305940058948825704fc352812a806700f410088c9061600f402082e9006647740fc91488067010401e82e900660c2c18f82010cda0a0c134849501720ca49b48db70b063e6a18fd17503f2447a141c107050606ea185c30b063e080401e804105d212540bd8b11066e430403290ec866f0cdc020803d05d20804588830b063e0ca466682691b761e6c7cf43378066010401e82e904022c44185831f02f645e4032912286170c7c0208201065200f41748495162209a419b830b26d210841b38f57163a35ca185c49505d243ac1748b1104d20ca41858d8d0b063dc2185d3610dce0c2a19bc33707420804020803d092a0c7c0bd80331622019485b43a1866e00cc020803d05d208045888269063e0ca466883671b1226ac7b6436780820c7c1a0c17b00c90cde0198041007a0ba48bb431f863e40f2194c50d11cd0c7e18f8329084200cc020803d05d2) (ReplayFast.packedGroup 6 0x16e02d806f02f601944c6800b1e0101be14280de80b700bc02d800700de093c0389101028304f40a5820301731124290406f849e01c40378d7e80e318342f8843501b21b442de8a8480df09946e7405b800e079c0388011131a022c9438a750eba491c21687bf0fca215c3be92b104e209cc0b192a900b606640ce819503260a94101825d00de0d540a7407180e235f430a80cb284901c60f38dd304f2491c6be8141104100be01780711fed00be0178071225d00be0388e4d017201c4131802f0a8a4dac11d915d0506013c3888f768507457432b8d9284774dac0ee8283009e08ec158c6b51ef10a0e14f815f1769098e01781b9000e02e403c854500e2225c89e8263059e454c0ee8f7526264552131d1530ab6456205cc071017239320dec85508c902e605c8071037a00ba12fc3fb04d24e320dec3fb04d21f0c6c840b9808a01c401780b904be19b43808f73008a392c00c914b041e167a05cc0711c9a01c405c81bd04d245046c680110bfa450c49e80ed223906f6017807126d619b438081bd03b60934074d15f1ef2006465f80e8849b076c11dd3131ee906f603883fd26d619b4890870102be03b63ad8835101a30748ab40e980063b6205cc02f00e202e413491411b1a03a489f40b981da1f3405c85fa81db4dac038c0ed00e2405a076c07101da399a095c42322d503b60958071005e03b4506801903b615144bf81bd08a246ac17991c0837b46bc8e58f930ab60b3c8e8412b80e204ac80b41a180223b22095c0ed112e01c430886670a8a15ac66e93270b1e1c1c23e8b028247022c40f40ed805e01c40764107886a4c9a076c68f238903a653a820f03ba2a32038c07101d2084470b40e980e2011473780711c2e01c405c80e9047639649b08e7a81d301c401780b901d2151433381b900f20a9441f895304de18442b59327001e163c3d082b10b620f42074c0e9020e03b49b08a0d002617f4703829f1d09041e3478e5e81db341c9b08d1081d339749b08e8080e3011401781b901da01c414280e906f2041c6db8011024615145da91dc824701140dc8379050a36dc0d0810681d300bc0768071050a03a40918545025606f40088a7500021d6c3eb877b104e505434b9008837b04ac0089003204e00043bd81a988562412095cd491a9a35442ad8421094a27dc14f80191a59048e038812300221d6c09586ff00221d6c0959415201504ae80194112055048e1428d491a9a1c8c6aa40e9805e03b4038828501d21f0c6cf8ccd1b7903a610781b902f61a4c03c806509be03a415287e3060204ac2a281230a7a4c2424e8011250233446dd412b825626648f54071808a01c48188071035208ec3478045240906a602281bd0a8a06a46e48b05241506a6022820f03520c0438c80111b8906f60229205008a26646e2407180e206f481f800301ad06f60dc8079054a06f42a2903f041e1f8c18081a8837b06f4805904d1aa612c4008932a837b06e403c82a5041e1f8c180856b19ba4c9c0918449083603a41e883d50aba2c040088d4e80e301c40de823b8a8a199c308856b19ba4c9c0d480030b1e116c4098bb70e0e0d940278742837b01c40dc81bd04764d843af82d7054a0c040cb8b9f0d4215ac11a8122847746849a080031e4d06f610781bd0fc60a9471741bd860206a42b58cdd0242048c0018225142e4a0c1b941a98c2215ac993941d024101c60d481b900f20a9453a87e504ba0c042b58cdd024611240998070835318440dc8079054a1d7c6e985450cce15ac993858f0f421c1c40b83d0834326648f040ed805e001c05c80ed1a9e40fc1079025089e1482076c7c301bf0d046dc40b9800e037a03cc65d032d00be017912f005e02e485f811f04d201e40d0829f01d9068603c86670475045e0088d9080f3047c134936b0c860a7c2fd815f00f23fdc92486930a1213e4127866d0c261914145819503320bec0b186c503ae074c37b863f14fa2f841e740b9805e02e485f40df801606f205ccff7017209a4309854b26d610dc0af800b06ae075c3b187bf01bd02e6218899f26d500be0178fe7202e02e408b81a11bca000c08f8e130352199c076829f047506a670780451c2a1c8c70e41a18172011408f8107050a047c5168357064e080c0eb81a900220684126857520150936008875d25622934227853d0b9d06863ad8835101a06820d4c6e71a9a35246a984230f662074411877b24a6214c93f8061183a0cec6aa86b30a8a35420d0d003183a40ac92f9438822f028c06b8e1b0172011408f8107050a028c06b81752052354c008875b247a20d44069047183a151482640b98172002c75040b98146035c70d8045023e041c14280b90146035c309854b086e0bf205cc6130a9602e413d90408173045c1428045020e184c2a590410172353a08bc0a301ae413a05cc4b50d5d00be01780b90342437c08b83411d81045e142817b022e26340328e3c834300bc05c90df008a068476281a91c7e4d0471c41a9835209340278277093e3d82126c1a1001d06a60d08045219e4d0462441a1800e06f2017c11f005e02e414281a1035208461a08e6c8353184c2a58341035234844cc8f06835326346dc41a1805e02e40d0412b808a04ac6cd41a1850a003a095cdb726c236fa017c02f000e399c309854b0c26471455580111b5500be08f80b9005e))))) (q (q (q (ReplayFast.packedGroup 6 0x36c03c8141039f17f49be81658032488c0a7d40908150506238802e81b7036c3048137962200ba096c02f0203120448182c5173e1a8413382350201036e06d802f162206e4096845926f904b6096802e81b700bc58880db27d104b6003848081b7198c017407980f200bc464860880f301e4017890111924df433a8019070501e601780db0a961344309800721ee01e4152802f120223247b091071d8a4b9c6be40db805e19d44df88c927d219d419186131182225416087ab06920e62027c6d11536092a017c02f152e012602780490259016e226805a80eb091c785405b803a1d6c0e7888a809301240178003003a0ef41724049825a013c0a7802f00ea012402d801d0ec61f943df875b089a0fec2ff92990a7a04e444c813680b7113400e8bdd11ed01260a78075005e036c00e804902ca279c3f2805b13ce1efc00e804902ca1b4c2ff8141154a3c120b2c6690d92159c2f681390c1a07fc0dc801d0eb617fc406885f02ca3742024c66911b617d400584c711ee4cdc29e804906062b0a03ac02f00ea0074506419d8bde15ac66e806d0a69016e02d91f880eb00bc06d8885005e01d4626801d089a17fc94c8543244501d6226801d029a1e0c516820300ea04cc1938a252531036e017905f005e22140a7802f0c0617fc30a867b24421a5406580db0071053e027802f1682053a0b2c3d90ace2b9c1d384ad0836284a0afc75b2901053e656802e825b04b48aa41418a8a47c209bcd251e0a3bac22683c8825b17fc01740f9802e33f206dcdd1251a4642027cb1b005f013c80b804f005e3fda037c99f01ed00be06d8003005e036c02780f9001604b470d8d5300de3fa2096c12d1c1604dc6f8839d278d04de67f82a90f3104b609680110d023f9a096cd45041e27ac152807881f300bc06d804f01f207e42a1800b025a2d9406a8e0e825b03546a440f9809e40946a781411c2d00be06d804f005e38846ac905100221d8c3eb80f91fda083c290835b0892113c82583cf07a640bc29582ba81f300443ad8827028240bc3d9800b2021036e027816480b70c0c5a492e8809f013c897804f1cce013c02d80f9025a04dc06d86a921bd04de00191ab026e09e40af814f1df612dc2118b5b0755053e0af813704f2053a0afc00722d104de003916902be3bec8e782770cd204dc0a191ca82bf001c8b4947d04ee053e10687b281d303a46cc412d81f2013c096814f02be00444cc800b033a45b48e7866915d90676008875b104e293429e81390f6645ba0afc00b1b3236bc3d988270bfa1d6c6d98019081234da0a7cdab131a51f207cc0db0d5203e402790de825f0c0c0a340f9809e03e45c4802f009e03e48e4812d236e150c6d5801127ea1d6c77d88272916002c8b6412d80b6013c8d541238a7a28fa07cc05b009e036c07c91ab236e150c6609257250219e450f800722d903e606d805b009e03e43078277024636a40088a75248e1f940eb8a2312f9048e5c3925714ea369c2a186791b5d03e607c91a91b521a6c8dc40f984ee03e40088a750f7e059c09193f5126e472a091c1e7235903e613b8da71b5a150c212820d0809036e017804f239101c677f871d237d01960f3842b00bd016e02d804f005e036a02dc04f21be016c0278065009e01c4001947c80e3028c1f691b680cb01c40328daa80e301c413b800b1ded03a60058d1e80e336ac0088763248e1f945ae405b809e016c03890df0c2a45a45d38b8880e336ac86f80658c2a004455580650eea259c8e24065a2d24a348e0405b809e001c6d5898d001651f2027c05b1c9a013c032805b008a03a4038914681d3016c02787c303b625fc6c8936b059e093407482b112ce4572038c0710022502489e407184d236340ed825f12fe365c167815f1419013e027805b1c99013e027804500b6451a027c05b00ca013c02d807104d236449fa913c80e301c436e914080e309a46ca404f808a451c07c8071217e000c30a804502462baca2f875b00323de4027936a8247000c30a839f0bfa3b5c8ac84b3073a517c9508f7481f301c4003912080e336440a090be80cb00bc8ad805b80b61aa4032802f1cfd01be0088a750409019602d802f00ca1aa4911406580ca0c0c41d87d524ca0e14717406580ca12ec02781db26263eea032c6571bad016e017805b042239e40378e41008a39bc0a5845b08aa04f49c3839f26c217f473e839d00e2019473d4071a68237aa037c0711c8a3974477814b08b601bc5c140719cb23904477814b08b617f473e806f933e233c9fb80f680b701bc02280f900de0a1402d8071068247a206fc011024501ee01c88d480e301c406f834100224d8434984df0eba4c243be853d0eae47ac14f85090cca43ac3b589c3024a1f2c8f3407182f6090a037c04500de43dc02d806f00e2433c9a0832a80e3440c8679361040217f48828967220d01be02d8045005e01bc0389203000604b403d84f2825b01140f38f0d0bfa09dc9039247073a00647d4407180e204b49a080031e3104b609680031dd504b69a9860900320e747c140718c2a01c49a080030bfa04bc78e4071929e0e747c1801926a6000c773406f80de05041d9406f828201ba032c4fb01ee1554032406f9ba2052c22d8455027a4e1c6ce934127be17f46918dd31baa0a7c27d8d3b0f4e03dc00c84df261214f4032c12d0ed5) (ReplayFast.packedGroup 6 0x109c02c83d509be165428d80ad01620f441718c9510010cce1648317051e52e4180800503ae29a400a941a86630afc8ed431785920a3c006800902ba0c5c19883332972001418083410046005400f94691a2634ac11b84230a8634a432d8823106e1ea4692434180120d049fe435590ee13fa199c2bf00124d92198c0091de2002415f8ee5000a347400a8340862f0b24147866b06660cc456394b9000a0c041aa8359002a0c5c11b8dd7096617dc50d871311390c5e243831686b312cc5954355800a12cc5958023002a121c6da433186660cc4a0a8005057e2dba199c2c9001a0ccc1aa9197051e52e418080050a860d0400a8d35046e368c50e8d9e86ab00141a483410c0e45ca1a4c02317090d062a1828f29720c043ae8831110612b49cc86f28677180454442fb80123c02164c2fb27a20b0c17d833b05925044a16875b046e007c7ce433b85f600348bb42fb859204b61618009025a070439182fb104e002493580051a4d04b6161800d001225740968601234104b630091a50a8604b40028d9c85930b0c006855f00122bc4164892f0672181c77f4339896206aa164c4b30592121c8eb802316550b2625983c50c0a121c8ec84231656151c990801b09be3e641648e6a866f0cac6e44333801a0afc4b84331857e1712195c423065300549394323857e43da18fc015003e34ea18bc015003e3502161c2bf268909b6161826c86170a1c5414307808a178a157c0451d7e4354267827b00024dcc53682af0f1e3d6415290d718c603cc2224123802a09ec5ec8301002a00043c7812d096a048a17fc54324ed0bf68be91811dc60c0c7c4420b905a082c8cf84332349082e18182630e32082c8cc42a786b6109442682030bae32a213ac045241e151490a4255887e135201dc045007600543b187e5060605f438c926d0416484201dc0150eb620340228303007605f49b8871907aa082c5248faa82fb00543ad8835143e12cc24c859500021e3c0a8880d0ec6221c3f2830325d200ec29f825b14d21bc415582a707b60f7413a81d91001015e76682551d8100ee1818bd90ec61f940a6877906064ba438c8a6902fa00ec40f80a900ae0e920aac1550912119a17dcf2f04aa3c1a179c1e104c64e1405e42ed8cbe1242172c1ed061e176216bc40f0cc20fbc2ea94c10e9d0b4600d80151a1d0b1e181843d060650140c387188563202c92b82b0857f011453842bb808a157a15bc35b0ed22702158c42316150aa6258829f802a2caa148c2691b190a162588b2a8507002c4a84273808a511a138c66f288d099e30a873684bf006c00a8d0a8177006c12f406f81764d2c037423384661012131c30306b1097e0118b90849b05ec2c441b5834e06d2125c331060d091e02288bc848704748b442158bee1d62108cc7b22d108362ed891281e300840784205952e0bb20eac15d0e690596a1692268097012c017414f80663f3a024c15d009100fe01f802e81230244017409387f6024a01ec15d007900ce019802e826f078452740d781ae3f52096d26b106a49da080c02f2549013e06c861b14fe013c1c5949081c719c419c40db8a8625b2062c04500160bb202dcfd90ab63f4a017c02f1622016a03ccf3f008a3cea02dd36d007b00bc01e84530e1a00bc01e845301c500f60178b11007a481c062803d805e2c4401e8b82808f19ac14884da807b01e406d805b026e036c1de80470079036e0178b11005e04040ea802f00f204040b2814f01b608140dc802f025a19ac44482c51f7104b61068a91025a3f12106c12d1f85081600c8205041a47645b091d0841b00640a6878327b21f5c95088272862085491a40db805e2c440178079020205940a782110cea00644ed820d058e036a106c019029a1e0c9ec87d72542209c106821523a1083600c814d0f064f643eb92a1101a209c41a8c1d041a085600c856e82cb0404023802f029e116458881651f49040630186a3020211643ba8079199a011c0178f9d02cb0b14717414f80f2011c01781011622053c87382150485053e0178079008e0594588814f23a246cc5b0829b23b1053e00c8b110536505400c814f23fd090e0968f68842b006458890f328621d84000911913ee49fc9298421183a44342a2911683ab2c448e34165962211c47dc410185e2011c0178101005e11c49bd41018d461dd4351829b0bfa059206dd2d901b60e52023c101008e00ba080c02f16220754017810116c6007438682058ce20b1c10241d5805e2c44080802f04860854a2c894703aa139c7df42438bfe040210ac0c909d217fc28381d583aa18549af8a43047608540eb853d0ac212740a4882b07261ee40738167056e09bc98a423b8c2a4d7c56888bb255d04060178b1117061dd401780790476090c080802f048e11c409642478cc63da2121c02f00f208ec1218101837200bc080937c848700bc03c823b0bfa00bc331812d1ec908ee22c8019048608ec8738615067219ac0af91d4848708ec20e85fd21c6473c30a86f48477198c9f4421192024df2106d22d0a8a48c203cc0790e6200ba102d4c904da036e137830101b5080673f87ad281239b203cc079005e073e5888b82828316b40a440db8e32492c1018b7a80f304dc3ba802f1622036c03c8141189204b4102812d039d0506624814101b601e410082059f7200640a792288403)) (q (ReplayFast.packedGroup 6 0x4ddc3b4835b279905ce72e93f31f0d054609580590bee015c3328a71256618043e68151007612cc67d93388077011487d9213241600ec21582f282a304ac02c85f700ae199495986010f9a003410590d2825b05cc562405786764bac5388057025a011402c817b02a2507c9f2800d01aa2e6a0a8c12d025605ec16392dc825b01642a284d280af015c5388269008a061c302812d03160602096c18724d6209c538815100ae09a40228059052e0764224812d26ee213433e41d98bee199414b850d256a4a7436d800d0f4d061e538805704d22ada0a8ca7100ae09a40228151030e062e02c85f702f61814262942b27ca50e400a89372451061e538805704d2016433281510bee4ad40228187002a4d1426989372671061e69d8dcf1b8a375c00f8936830350ac0ec910682a301143008dd1025a49ac006937712a104b60bd90f703b220ca049c59509e1016619d80590126015c0bd8a7102a217cc0f792c3025905460a88601243d054616184b5012629c402c861502f60034300828926722b7c9cb8e78825b52c42ee83630456090423b40bd8c2a0c9c66e856b145a163c1b8821f0d4d024e97580bd012612cca058151017a024c259940b017a024c25986070c02015c2118b2b0756062c40687e7144244ca049c0bd0c0e0afc02b8093237a1f1c09640938c02015c0c08093066d060625b8607225a108c1d588d326f2203205ec601017a00348d041518c0e471205ec05903021864095827b058612d430081b900ae00340a880931b3e005405e41518c3206e40a880bc830306044a880590bf2190ca16418182560b0c13d84b500ae060404984d305fe26bc41a926b1b9d060630391c104f612d43038601135e474a0bec27b096e0eac3b8880d0a7a1e5c3f388c682a300141a4412da37a024c6e540bd94da1d6c5ec88d1055621c4125868880b34f3400492ef017a05440968811025618040bd800d051239e490f801b00b105460048bf30c0e180405e812d0be6054419194470b8a1f3400691d315e205f40028dae82a302f40968271038d04b605e800902f60afc18c812d0bce29c456f934525de0604577412d86320afc09580bd001204b497786010c0a061c3e682e927c648b40a88c0a830f180499c921f05ba134a096c00917e60afc303812b0c0202f4a2391cb2376473c3e684b504f6138a091d131226a32d488d40bd817a180409190ee817b02f402b8123025a09a42af412d8c0a04b438191ec825b002415d8601025a3c143008009046600340c34233802a36f20c3c2fd00b247848fe817d1b7d0166000878f0ec61f943eb827b096e49cc51080b1030e01640df412d80ae4502091c0bd00ae00245388045012618140968703025600340918d291dde3cb41548f1282471c0c300860500ae024c30c82330382180430291a10246368a119c057012601146e69187065609d2095c0570b6902f605e90eb017a180402b80090256011404990c3001a133c14f940b1aea0054157412b8bc602f63008009025602f4119800d23e23c14302860123ea015c134829104f60b2400a8a5b04be034c6e042c99142061c536429180ae00241489125002a192c67d42338abe02f6095800914e2003405e82331dd23c3c25c940a8467078402b80930c0e18040048aa101fe005469240ff83c21094000875d14ba214c92287d30c4a08cc1ad40bd80ae024c300800901fe02f425c919908462c9ca058dc6817b180421281e103b22a8405e835b0312061c536827b0592372a07fc0570126002407f91250c96502a191c60700ae44ba0ecc607002a49ac413885900021dec21281e1114222e44828597080904ae02281d90256157a0ecc04503b104ae3038045001a04ac00283228257109409543238c02181c0228daf239e0ca4578429fa19a0a7c6bd42dd84f612dc16e40ff8012015c8a691491b1e447c07f8c00862f090411542b9884643a202bd42d00ae1c0c15c42fb8c22213a15cc2b906be015a172c28714f50ae602b886d05710b8e8d782371f410b266ed923d1b410ae6a16860100ae0afc004817b05724d149768a71267213b4003931923210ae630092ef09da374442d8be904de25549fd41598e7e1b620a2c28f29722b1c2fb866b113a2a7439985d311b1015e02b8145001205ec36182e503920564018c26d26be07a41b78b8b01ce00c415c9314839317242d6813103bd056600485eb039250b20a2c057061200240bd83210d8622dc0a2815926be038c45d80770102511a0acc321061217ac1cb8a3702b20b62136c32103a508ee18486150d86290c9af81e906de039c0189315057227942b0823a83930c8436184db072e03444f285c90b5a52dc0ef415983920564a4d420786420e5c51b891a83bf0c8409041c98ce207a40e4826d01cd015e00492ef0586015c00681df000a254449c84b319f650b44b3933883bf0014a1682c314e208dc006831f03bd071e30681c683bf180490f817b27760a220ecc00917e50636011932882a312cc9cb405782a24f8418c81510012063400281d91a32015c935882683b30c640c6800502a212cc243829f1b0d06361918151862e0bec00682c9062e45dc1478331158e52e400282a506020ccca57819902a2097c1aa8a5a82a312cc0a68761000229a43e2879324fe494c0ef81d90c0e06340a882070c520ea424d84990852) (q (ReplayFast.packedGroup 6 0x119c080807b000e002c16486b710ca02bc1818ac91d6502be1c1804500dd006658784c70bea0eec47b85a70a7a001c03d8383020619a40228305055a049c496801900de05cc05740198032063456183030bc5006635b830327362b0c3ea801901f22e8c9374233831a31fc83241b79d5600fc768414382e642ea03dc1b702860e0c022800d012201ea0dbc2730287050c26385f5001600343348007055a0c141c1823314721a7c14c94b706fe0e2c19e81b7028229ac1a74233898e040c373800b04660c1450b85230dfa0dfc1a68141039a08741a74383808a0d3c1bccb1110850dd60108abe82070dd4081800d01220114229803f2391040e0818375008a41848444375898e4cda1b9c00b008a0812081c0450c0e040a1b4c42325d90d9e07a946515fd0d9611b816486bb01141a7803f21bd0d56538821e869f011415f821e86930c049e54341a1063f3413b8aa514c21efc92b90850caa213219dc1db19d10cde13c83ae809b12cc02643339ace425c84090751d66317c7a841418242050408d407b80f60cae54b8fcc86530ca473781cf005e17dc73d94110fce0caa198ce03263237f2195c02f0bce05c40bb8e4d032a4f0c0e9432999de00ba18bc7a72636091a100cb43008a0802179cbcd0fd211a42e589ef0f4d080673783171cfe00bc0048deb05ba00bc00683171686080473d8b83073a259c17980d526ee37f415d8d0a864717cc191432796222b1c0da82c1164109c63068270840319ec01785f31686011418b824f040218341388217064e18f431d8335069e1032193c02f03e605ac0c988ff03290c8e569831983de183c0e981d104ca0b0c11e4201805e0c645a18317000a2e0c1ce8200845308a40ca431d846a214218cc00d005d0c5e305802f0be64b445c14229805e17cc0c98369045207cc23b43119a1a396473788191c010bce02282f31cad080602282011cdd0bf69d583ce85e739846838e550b8e37e2173d281101612c456e42dd800a00ba165ce3b002e340a07cc0f101f237ea164c045160d0b1e01d809702010b0e0d288e302f100d60cc80348577004c3ad42af86c60c5a0bac7ef02e90aae25993fe8553011414fc00d0065061e15e81868523005c0088e6281b7111c06d427595a60c249648a0484e32b4c0f785f329621774132823d034a05e414982d684cb17cc0f783f50e9d097e01794610121017601d805c8497012410241e382d20c4418e41898ce606245d584a8831319cc2548b0d175e0d72029c0530e9a280a0c3c2cb02b5060e0228181800a00ca09cc03f01f600ba087c0970255040e01d9017012e472200cc01d00323d3206dc4170f621052024c1e301b605740198045007e44bc0248a6b0332230c152815d00663234022821d007e043c0058007020632ec019866f098e2c3c64386bd07162ab2087c04902ba00fc087815d006601140258a6b0332230c15294610c2a3234346866f043a322c007813916ea09e48d88f9522de36c40a5c01315d904e601984cb0c4604e435e8c870a720e2c3d2410f800605740198045021d040e2378b7481b700a498f407b805201be83785ff20c900a6852815d043e078c014941f0c1e052c134824d00f6060449e806f0206358c68b8d011ada35c422780da80df507c49e85f102ba0934307806f0876060c97690ab2596150c1be4183849a424485a8d6d0a86273c00980d31ea9060610f802900f6052c0ae824d0512183c138407b801601ea081c18308022bba03dc1e3043e040c01486e7029618640ae824d25da0a24a0584b100f5040e10f814b04d2057412681e30052507c30781030302060c0c38e2520fa4fd4838418782ba09342588187212a0624595418782ba093454884011c51060e14f8e308303357c6b18d71152235b2081d41f0c1e06040c1907903e22aac0098f4b0a1a29241f4813f071e040a0c1c15d049a060c13c9411251e1f9c5154183a122035485a418182ba09341258d5e8297087c02281e30052507c30792c304ca097ca54814b0306061c5d2818082974a0c112814a84bf00a40f1821f04ca4b0c022941f0c1e000c12f81839c563594200909c805342940f1821f005209d413482910552060c321806f076a0f3c1938a2d0aae1282154c15d049a4bb485190ab1d6609dc0f3842502ce1bac32d429fa1224fd485a42758052078c10f804502ba185413a8291023e429c84b90a3215609047594291801600a213ac66512e9092e3c48d628053087c1258269005109c617392ca805300a483a4183a11a38b46b38183149900a685181e7085642346b38b310f7e00a44fb424d808a07e4845424b8512087c12681e32586162c12592c30c2a4a0c0a5845508b603dc2aa8acf08361c5c3b58a4907aa0e9c96586fb1019097e14493df214d093610f92c3000641d4125caef21464a346b342418e8a1bec43842338cde12a210fd0a50bfe4202105c20b210a180c858420b8bfe2af20f1c15d012205920ecce33002235ba0c5cd1706fa35b206cc8ef009e28640f180d883134fe471a41878c2a41e471284011abd060675c93df1d5905ce494812a82a32cc4088412b80764bc2088c7d70f7e076c422405982220a8427e86c680af093401dc057007601643068773285900ee19d942d00ae29c409580590bee19943e692b30c02054400d801f0312003499c81730076) (ReplayFast.packedGroup 6 0x2d485394b904de059c05b87be811f200c853406b87f6094c1348d668053094c029808f00521084035402984a600a482a406b83aa04144fb806b15dd023e1fd825304d200a46ad406d808a07e48344053a63e014c9b383fb04d2075403687bf1ace29d44d587fa80db07541de8a731232083c5778d6701fe01ae06980cc80a70fec0ae906b049a1f4442987b90fae495c3bf81dd154a109419b886b0cb60c3200ec063003a03c40088d3680a31cbc421404b8076087a007c10f00a601441de804b001e4c7a029c3550097012c0ff80330012014402581ff006606742f9808f0e064c9c061856b02f6014c062874880a707fc993841b00d6014c08e86030a220f14912405380d60144007912d1ede3b4489b89f32235012e0bd806b00a2014c2f98033007e012c0229337001e12b47f890b92236031c895405380a601b402a805126d5031609a82bd29a9023e0f981a308ed003e035860b001e01540688703119a429c047800301ca4bb412680c502062bbc0698f5100264eec83a40c59abe12c4062410380220a1483a40e5801e023c00180d10c1619b42f680550e062334853856b264e204408f863115de040438782790602051c5ec80111ab5023e00780d10c1619b42f6804500aa1c0c466806b00a2154426c808f075a03949938811023e18d4080895720b903969768269049a06c4a05884113a9033e0228081019e0f3c1e9848d09450346007805502c903360098f50818b502c6af405580aa030e02280330be6182c061838b03ea1cac1fa40c380d6011401987030186060c17e83230a8a014438b80c50ad62044112845b024208a43b582f9034604d2062c2fd08fa10fc31683f9048e1e9c98281bc81870114057c0090065015602280330012011401985f300aa093c96b4055815e01140198703030601ac02a80c3232a3b9c6ce918317aa3e0a061c04500661c0c0c1854500d602bc18b85db0fd2030c22482a5019a031412c8a290fc903360228f1b1e3a3a3c786842311f90316022827b0382481202ad327008a00cc38185451e02015413d856480ab4c9c7809327008a00cc381806b0822011401981f50a8a014403584d9264e1c0c0c182ab015e0c5c2e985db02620924061829d131229e402a88ec818701145de8032815f011401981f50306061c0ca81a50639003e1aa800f015e002401981ff235502be2a280c3019a02bc0fa81f310860a2c0ca81a5018a1e7a066c60b0bd217cc319804b006602442b492cd0e1e1c1c18986c1299a07da061c05106ae030c06685f3006602441ae80ab202d03360578009001d031633682cd02b1003e305800f25a2210a007c06b0bde17cc0198091005e003c06094cb0501030e8b4806b820e17c403580af127a030c97680c5019a075455e40cd80a217c403580af021e41aa062c10f0be201ac057800b01ad030e2f8806b015e24f463940af80da0242035c06b0e060592035c2a900d5027600886ee81130dfc1b5823480d717c4029c06d1085014633a89bf05360c94028828d00a605cc086405380a2030c192828d00660a24029805101860c94146803306be0da2029c05101860c94146803313be429c14d835f25da216c137860b00a600cc7e59055075e076c3df87bb0efe495c922805f08062844044844900d6080c0418e2480a700cc14d835f25da216c1378675064a014c29e870f01761c4c092809d029e027482d81db15fa044204ec4b101ca4a7a029c033080a20743dc8053075e00cc0a787711f95014e82d877120a9014642d930d05d603342f9810b0c1617bc15188eb068a0d1c1c5837f015e00cc26c832500a218bc04e804105b21b0412886e914a20f34102809700a50276163809d00a7154402940518c1602bc06685f3006603142ab885b261a0bac2f782a3071606bc08588eb068a0d7c33a83250c7e18b4a5e843f0c421214169803301a21b045c783cd00a2081404b8332819b4c34305867510b60bac066810b015e00cc169860b1079033633a8658818b182c33a83250e1e1ca4395813101770c9409040af8cea0c941b6856903121c3a03dc03b1d65006600680af11b601ec1c180bb0032050c8334019817602bc00c841b161e01ec1c184c7008a001c47b853d080a20743e9877b018a0c1427b89250872083408080cd1aba2c1c19d89e0819b02bc1c18045083d0316119875c817702bc58784df00f60e0c263800b008a05ec01f8091036e3fc485c83051ede076c4bf8007054a2a2c6c540af800e003400c841b11b601ec33484c7018a02bc05d8045019a2a3c93192ec819b06340669056817702bc06280190836236c587807b098e011418284f711ee188429e815501761d743e9840520b102ee43282ca815f031400c8b0f020619a42fa84c7008a0c0c05784f711ee188429e8155158602ec43282c8815f0114062839f0016040c18180af019a2b041b940cd831a0dd2057c045015e3f349b88f3a818b040c03d8383098e002c022839f007e024418290df06060314057c045015e0b7c07440af85be03347464019961e01ec1c181030cd217d4263800b008a23dc00683bb000e14f42d38019007e02440178305055a0fdc49680830406081405790df0606070c9cd87d4815f3dbc6c590b90026167a00cc0450032511c263800d11ee00640818b0f0bea0eec1fb85a70a56011428b8617125a)))) (q (q (ReplayFast.packedGroup 6 0x124018802f15a605b414a896480f3005c334802f00620124042837701a2031c0178031002e19a4024808506ee03ec093817901320114002800d15a601bc10e818f00f203ac15680f681d7187428085aa810b012401780fb002e00c404c80eb02f219a406988c51546148c54e837f039a063c566808481d7005c334802f00620124069809901f62b4c085869506ee04b40e8823d0bca2a8a024c031002e011401783890091026600b8031005e003407d80a315a6183c0f7810d03a2074c11e8343034a03440bc82930b7203ac08f4017813200c401780fb15a60c6400b411f805e07bc307803101f62b4c16b4099806200bc56992c90612039c10d831515b605ac0e640178132047c00b8031005e001400680a300de08443048bcd05e603441ce85cd06fe052a08fc017006200bc006821d0c12031c0684017805e001400b9425002e04c4017800501f601bc321810f023e37147138dad167236d208fcda71c4e36da087cdb91b8a12cc98c8dce802f005c04cc03101f6190c01780d30c26210c0ab811f0285005e018802f002e08740c9816b021d005e0988031005e00140068ad300de026400b875b026a05544068827027a12cc1168441056a04e40458cfb11e6108c8f34139862204e20aac135006200bc0a180d106fe00bc002800d014601bc5e682f30b9a052e0a4856d06f5050e0178005001a01bc0a0c2f30bb60c5a09ac0170eb620344138131006200bc002800d014601bc09a813d073a312209ec13d1cca1b3c738413d827a0f642ff88ab241504f631b91a8826b1d6c4068835148e12cc24c84df026a0f0c09e8cfb235904f62a189d9239904e67358e69126e398a09ac3d314c616bc2344017826201bc0088013002e04d4017800d00620e745c141359bfe12cc19840178022005c73282911cd62ce47344131814601bc780947d005e00340518ee701463c3478b802f014610841d184b11e364e8c11c4123a0be46aa07dc031191a0b7407d8131005e17e40378123284a18241eb840a824700c401785e702ee074c18780d081f700c4017817115b603ec0ca82a50bce05dc0e98301191a0b742f985f70bf2028c037947d108631b400e876100024994929825d1d06048c8954131808a00c4646832881f717a4018802f15a64b2417280e6814700240174079888202641f982ec80930344421402f809201e4018802f01f600cc022824a809300c401780fb0066011409c806f0092404a03cc031005e00cc00580a3043a03ec0488abb04be011424985eb0272012403c946902964002087cad3191a087406382c3044503c630780c38be220f40b24031817a00c410f810f009201bc976829b064242ac0618289084601bc97680bd0a8616843b890a70e3e3aca061c9f50536087c1a7806f0016030c1d883b7079e0f9419a81df0e2e16440f884428187001c005829b215602f4018806f25da04c4078865b103a1ee40618eb5124e282a061c0bd00de4bb414d90ab043e002c00381310a860c8406181e7214503c610f8007001601bc97680bd053642ac2a1834f084a04c46b489cf16ca004c5778f53046e03c2098c06f25da02f414d90ab0a860c844fa860f03e2168c41e826d26be062c5ed90a703d60dbc1be8ebb16b23a1c294822a81e30c84067878b008211841e04031843e057401880bd869e425a037c06f017a03c484b41278cd212fc34e852d094d04765678a670c2a074444f81d281e301bc1a780bd81e2185405e805102fe03c605e86150262097a05ec61504be03c4364838901a23122037c0bd00dd036e0b581ed15b6039a05ec0db017a047410840db89260a7a05ec493006603c405e811f0be623c409a839f023a18541b885610aaa1dbc06d85db092600cc2fb85e9121e0e1c42140bd826a124c01980f107120e041cf811d0c2a002405e827106e2223409e81270282071416141278926049c019413d892600cc08e80f10322210a09ac493006609d447c40a188ae0282098c009027a185410b80f10712047c16188bb038a2f6a08ec49300660474093c0f1023f0e2415e81ac823b124c019813d0c2a085c45d813d0406185410b844915be00141c980d1284a14845c1406f80de0c840378755022b19c40b2406f822a01bc08f861501c6082a037c11d00de047e0ae8031801a00c208ec11d02ba00340188354823b094c08ac0490656043e06b800b0061016602c8108821b183c13240bd801e02f2085c16904bd02261c08088820f1b9436f41058cd6429a081c4b516ed01ee3c0840480630a240188fd100124b0c976940b096601ea018c1010206002408281ed03d21b0c0e482070bd600c2082caef03ae07bc0828009000a185457781071ad2357468b8d6b085612cc59385fd03b205f43b990a6820f00444b0875b083610ac41a8acf28ae3ad2082d2ed04d2108c00489610382345a081c10115de040c08292ed00221d6c413835708461ecc32d90b2820b08ec08194b10bba0abc180861515de004408385f7020a05e4259826f162641aa083d4b10bba0d8c1158391055e0c0430a90a708ee12c42f4906b05ce30dc3f2822702ca2e5412e41058bee00240bc8eab04de2f62081c0051acd03e625a8a4a81e30c6c18782b281cb011410f40d395a6184c0f140d195a6252a066c5b70b660f4a063c1ed095d031602281151f21007600e80f88187) (q (ReplayFast.packedGroup 6 0x16c20d93272156019c83786571ab9019e05987d714ea359a02dc355001600f401c80090006015c57781db12c2359a014c00b06aa00f401c80090006015c57792ed0846016c6ae81d5017e00a202dc42300d1015e0ed805725da108c59280dd060200a4020878b024a14f403d402982ba4bb40368f51282a035400990ab1aba003c0148d6880af1174a2d881105d2033c1ea90ab052e3d4402b87d7016641bc836842b026d015e40589ab132a35a2004c009007200f41aa81011f92016c02b92ec80b700640a7806b0e460354a0a8423214e42ac29b8545017e016a01cc03d017a00e4976805d00120d540a892a480bb19d433590ab0672429a01cc03d00120d5401c810100af3f54a2d881107aa3f4c447842b03c219244984039822a00e40018d66807300f4088880b0efe076c1aa80bd00a210ac02b8805007217b430690a280af0d5408883d528b629d45774051874e27841ea945b15dd00fe01f8283002d00fe01f80478032014201fc35500ae1c8c02b8355002e00fc04b86010006019c02e81d5008e2eca033d23300ce377a02ec017012e1804a0f805d245e3764033c543002a1d4a02ec1e71791015e00b860123d2015c00b8355007e1804961800300ce01740b24067802e39ec6ef928d28c648ac01c81d7296217741b1808480bb18044b3891715de4ce40338dd080af0d5400b8601008a4b0c00182d127750116975801680870b8c847403f802e180401d800b02024b0c805800320521f1c6a9403d80160a22010c03d15dd00661c1804506aa011400c8021225d006602280190086210a010ce8319aa0064021870c803300fc00c802118f500fe12980570032003401f402180ba01c400c80c50042000492986030122029433780951b721b3c8f3409580320314010875d0fa6108c4f892f7242d017603880190c06017400c80c500421d743e9809523da108c97b9220812b094c02b8019007e03140108703169a025202ec019018a00843ae87d300ba43ac21192f7220501c60388091003203145fd87d7014602ac6e7826303fe375a055c019018a0084000925307b2024430180a50cde09fc1d440a5a4361b3c6ea40a380e20064062802104a6015c01f80a3014a19cc5a686032451029602b8253003200fc051839f008a12aa048c01904a6015c002803e80e300641298057007e0014038866f04a6015c00c803f038e0314010800124a601742ff8d810d9e442a038c01900ba516200cc019018a011403886730122029410281ff20262bb40099466814b01c40028091018a07fc02286732356044c576409f843208840734091808a01c404880190156003404f80c501821c0c00289c522d636648b38013014a03fa060c01901560034022824281570114800800b0409024600c80450122405c2fc91688123027c0388673003201144eb81e10856470c0ff91ab05620adc42b8a3080e30174038804521bd01c602291c9008a015c00c80c5202e00145a88daa8033015c02e804509260574048866f013e0064063827704f20344180830301820fc48eb80ab00e246d2060c04503fe030400786d31df2034c66840d1818e09dc02b815d0032027c04880c501a207fc33780451582037400987d701a6000c6d380ab01d1034e0228ee105623bca068c0c704ee015c04f80c5008a2b0400980d100061aa477f40d1808a1aa46da40c7813e051c02b815d0122031c069896701a2006404f805d008a0c0c1f880ab2369034e068805702ba006404f80910cde017402281470d520ebc1f891cd0f7e0ac4215880b236a09fc1d540d180ae027c06381db028e25fc18086d3259a15a440b8121142e1c2a063c019013e015c02281db028e1aa44bf8301054a257c06091d68033027c02b80c5008a006406381990326065410182a5000e167c3af80131b61031e00c825302ba0114063800b08e9031e02b809f00320314022800703b605843df89ab04ae36c204fc04500ba437a02bc0e5013e03140728057003e232a051c60d0be61cba02bc04500ad027e02e83068133003c855406f8ec24994472871880bb0afc00b4051a68a005a024c01b04d2005c0188049283e2eca024c0972282458c6ca915f0a86027a00dc031002e00ec02e86150092006c0808205008a03640ba81ba8037014400b806f01462ecc051801700ba01bc024809901b213bc04c80450092507c03780a3002e18543008e4f22be452c00d815e8147005c0c280308133005ca23806f0092005c02e80990ba20fb4303860117ea171457893df239d0266a0f8048810b005c0bd858b0c2a01740e2822b023a0914434406f802e05ec2c580490c2a290c190935f03d61f7c5ed4049802e05ec02492c30b1601bc00b803b04cd01e6a16801680df012400b817b263e01440188017007604040228615002e01740bd84d3285a18049a293390df6090441a880d243e4e2c065828880a3185456f804994e2005a018cf19005f180400b401d808a050200bc0fb014600c4017806f001a001400b8049013202140288a6b02f20cf408585eb008a210c459801d02462bb41084051810a0dfc03c802f006201240698017008a031c0c78051021617ac0838acd108501460638017008a03ec0e58050818f00bc063808581320124018802f15a6039c10d81cd06c206b203cc099010a01e204cc049006200bc56980da810b) (ReplayFast.packedGroup 6 0x5ec034403f8012006a01ec01900d200cc0068019001201a40158033005200d401e803f1f06004c03787630eba0c0c3eb877d0fa6465c38182e9231e0a9c8bb403f807e0024034802b005200f402a937709660164a0582bb1f39016602a84b300560136a2d8a8727ad00fe00c8069005600a401a8009007a3ea48c18013282a476c40882e924020b6c90440298032020c01480690402015401a8009005600f4019815d00b61eb47378e770eb603fc16d93771cda39fc67987cc8053020c0048069005600f401487f70032020c014803700aa01a401580330eb64ddc01f800d1b3d00fe00c8035010601a401993110d02375c0f087031b9d00de00c8dc48053015401a8083001201a4015803d0022022c014814d0ec21d6c15287790f0649fc4068a6d007e010426f803707aa0f3c2248073041e130201bc019011600440198037015200341d484991f010106045801107a20f4c1ea8449013a21fc039403f81ea2a2c64c8036806b020c0048069005600f402a817b002e010401f8059128a01d4045814d009a1de401a819280eb01a40bd80171c81013600c806902f6005c01f86a1006600ac02a808300b2002401e8041128a05744d587e500ea0a94490828b151629b4510823f09be09bc1e8817907aa4034026865080eb05ec00b80291c8100fe00c8069006600fc002805980d205ec00b8d7c807f01a40158009007a0064020801300aa01a40bd8017005600cc3ad880d00b206640ca800d054a2a2c26f83d127ae0f5401f90ce80b30064020801300aa01a40bd801700561d6c4138aff24fe29141ea83cf07a20aa4a2d844909be43ac87b8b69109a2bec1cd862721b10106034817b002e3d8201eca4918da2b2c43e402b90860064034803300b6021463681a71b5601d402a807b096601641d583a900d2021455d8203019200f4351805b1936327c1ed83dd012220bc4158835248a1e3c3ad81c3002200ac1808e67015a0494020409180aa12cc02d8a1f093215cc0494059803201a40428abb040600cc63681a7034a0b3c03a805500f612cc01e805b0012201c4068809248a1e5c93f81c309320c0c26f80ef01e60a8402c8c6312c6268a042c05b010a3e4403a805500f612cc01e806900b60d9c0098aff1936327c0268a4724fe0f6c1ee857709322d342728b2b0a910216452808380320604034407b803205fa03ac21100320a7c034403d807a01a201fc3a7075212cc01f4055803201a40198055000a01ae0048d2280ab00640348033001a00640048f0d001251f4034805500d6002400980111bc637b41ce8dee80d70154035800900021d8c3bd87d700ea01ec0418f21035237b2041c06b001237ac10786810dfe14841ad84491e063374792407b9dd63ba46f3820f06b501d602a80690402004403a800f003201a4019806b00121d6c5a68835101a3c2c7788f2b183a18342fe8f2f0ee63cc203ac06b00d200244cb800f282a3bc202ac06900aa004c036c0091e3200242fe8f1d073a3a3a031c0091e350156004806d00aa50247804055801201a4036875b00c601d402a8ef080eb0024960941500e9018e004806b00da018c03d8083282a3c02041c05b001203fc771407b80123ba4a0a8f0280db00643b187d700d200cc4fc806b00120ba4a2d881108ba27a40418203169a06fc0f08f2480d701a40bd801700123b12034c04f0256013c0c2804f00a70024977404f809e0a24033801900f601a4855830300da0d540298d65213617f4289909f15de20443ff92ec80a701ac259806d00d242ac1aa848725da20445778053214e259c0b2407b801201ec00280d680f701a4855842f00d501b6033806b00d242ac05e90a304c610ac25982ee80d30d5403492ed017a01b4a05804f051101b605e804f0012130c1444069817a013c144800900ce130c1aa82e915de013c144800900d2035c035805304ee429c4ac85451ea205948518a4903ba15ea034c35505d22bbc027828900120bec8538eb300a709ec9dd895900224ae49bb87e510de1e5c510825b0d0e11ac35683510a4e03f2027c01900da14f402992ed00b6013c83f8069214e002475784b504f6005c82b8a65210603e48559327083607842368301024204940308791016101b600c805325da016c027907f00d2429c0048eaf096a09ec00b905724ee1d94942882b106a1c4c1808303108e1f9c8558687144218442b586ad0e1e19b484340538032016c027907f00d2429c0048eaf096a09ec00b9057115e42ac007800d0681013e004804f001a035c97681d500d20eb4029893d215604bc0334053802e094c029905c809f013c0368071800e359a027c00900d200341d680d7002e42ac027905d1316428a036c00900d200341d680d7002e0ba457781a120b901ae0048eb280d3002475982530012019c03490ab0a8a225c9768355001a035c029c053214501a61aa816500ce0c0c00480cb00d2183497680bd001a150c06b898312f901a603380092146331400680d680cf005c82e405b8032016c2ff83bd00123c641aa8e2700660034108405b8032313202bc7d70f7e29cc1d780dd14220b841968353045d00fe00c82b8807b05ec00b80e0801300640578008807300648a34029832a06640cb82030a42263c06f4009801205cc004803f2799002601f905d007a0d5400580390012000c02b8aef0052))) (q (ReplayFast.packedGroup 6 0x373a012c031004a009c14a809f02d9009e0128031004e0b0414386d6804f00140138d9126d60b3c00c914700b6012c7ba801301d9009e0128005054a09bc00c802700aa12cc01b803d1891009e02a802b04b21f9461088e1006d009601282cf019200d4002813f0076179c0214025806a00941b5802702f21e7c0228b11061617ac002802e808b00941b58133054a00c416a8045008e00f47ba4047800a34ea022c019001200140228d911b8a348c259805b0096502c02c8db8808b029c02a8ed6804f00941b580310012001408485e70be617dc022802705a9009601a80050076179c2f985f7004a0116588802f805e210a012c9f9006200240028109004e4bd402280251085009e00c800309b2016c0258adf0882011c01e80390c96502c89f81e1004d011e00c805b0096043c035403b82f2063c2ef40358062001401a815b030e135c01d4045810e028403f40438032016c0258adf189201b40e0840a807f0064624402799f64e742158807129a1df4013805e806b00fc19f834b023604fc01a837f0062010c03e8044808700fc19f834b023604fc01a837f0062010c101804582d6123a021c03f067e0d2c08d813f00620dfc01a82d500120d340eb805b00960f4c1e781770d7e1af41ea8699000600640df888f0fae12e45174035807e0cfc1a5811b027e2c440b58035032500fe00389f903f900c6a6a82bd034a079401880050077210c4088024806b22ec03b8081108500c60038391071207f40d28005010a065416182bd0bce00be56f8025881650943f0937c804726c4001401b802a005c00d91210c12001401e8d9c80372c4430440178512005401d801b2156005c01192ed0076016c17d804b214e0ba401d805b00965044002802e8047005401d801b2156003c00a801b0046005c004803b004a016c034804b1d5612cc98c402580760092011c017007642ac43690a700b61c8c025401b802a005c00480150076130c00d92ed0076007c02d804b000a008c24c84df15ca00be577805b009601a43ad802d132635ac6ae823705ed008e002803b15de20d40168d66803f016c026804a8037005c2a180090076121c19c81ab2916015475590a7095a208c02e828f148220dc1a4826a802f00ec05e4015801600640198fd0801705cc00140078372000e01a80170006015c2da4003800e000c01a8951002d001e01a801702f603c40428035002e05ec1b28035002a005c005801b02f64bb400b829b09a6001c00b9339063e24da00ac0470069000e01a80150092005c14d80030046012c018801f00321814300805327c64ef491a401f802e1804011804b003e08dc01f802f00a500fe00c8faa805f005c011804b046e007c14d93bd005e3f02018c0170006008c00f803f02f618040214003807e018402d8065008a0d64001803080cb012c00c80170c0250548ef4061956e005a024c015006a005c02b93db002e01245fa405780de00d2024c2690006006a00ac035002e00ec0bd80150c0201a47fd801702f601a43008009002a011c02d804900364502024c01702f601a43008009002e025c02580310092458c59c915c802b015c307803f002e0a6c023803b0012180401884b3002a04ec17a8473208d005600b819b00ae17ac00a84db04de492a02bc0e300f101463068811042e02e41004035a5ba05ec1788034809f03340448148806b019c8838b11006a42fa016c0110eb500860108056804b013c8364021810a019c03880bd00420094976802d16da2842016c1db00424bb401680bd0caa00240308eb6805b02f4203882324ae002493f80510cd619d485390ab05fe3aca012d2ed0a860262010c0250c1a00b456f8020805b00940ed8009214a2b5c2fe87d121523acc3dc8967011d00960ed8025215a00b457785fd215e08dc9898f52805b01940129077017a4f14016406580ca01c601290a280cb1834061402d80123ad2012c02d004a0a22030c0b5016e429c3358050804b0094034931e804b059402d804b017a19c401292ed00ce0774028877f016e1094030853d0a86049405d90aa804b01c40ae8619002e07ec03290a701062bbc02d804b11de019c0ee80250022026c004807b02ba00940d8891d092d020e02d804b0016001c22e82e92156359c05e8083052e0592041c067011a020c743408d82063aca032c05b0096059411b8f51000e019c0ee866b00a226ac6b34057809e41aa028c7bf0fae2112016c0190856057400b81b300a2016c004806900ce015c3dd880702ce0eac1379291005a215c42c877f0ed21f2c06e8a99060252e4755402d8f76059c0b182e10856201c1d386250b0200b43ae405788561df492288491952054c3e581bf01ba1894954847b04620cbc1a980570dc2205417087fc80af10ac654823108f6146442e88670fb61fd4109890500ae0f84405851f0755014630c842b002e0cec02d804b00ce024497681370efe202c03283a700a20eac1ea84790a3e516c1f08aef1036083c56b808d0f9e08243e8819f0f720b840b3409180b6012c2159357164a215c5188a10810b016c025408383b625bc13e80b5096a4bfc376884a80f7491c4e3827d0209012e5388019009600cc84040758022083c52381190a4101ce14794b90cd62b1c00685f716220c9c0da94af113a0cfc37e81450c22163a025c04b06f200ac897406f802e) (q (ReplayFast.packedGroup 4 0x4812001c005000200dc1008039000600640088b4d0b364812007c01900060004002800f03c210ac4b08dc4801f006473740018002073c5c180291c990006002800f16220b1400e8001001e0b04162804f2592056c2f9860d038e093c130871b02f205bc0d18128801f00041528005001e008c00f80250c1a000c0138dd11bae083c4f54027800600445a680752445009600f8001004612cc00782a5000a4b0400184b30fce00b4974940b1b85007e0008023000a007a011c009000a015468d80030022003c76f94091da63b641078050803f045c9df400180020024002802316525094588801e8047348c00893bb00aa018c0398ed68003002400280011b720704691400180221d6c000875d106a1ddc958804109be12642598f0100463c5a003c017002a004ca6a8007004a06540d18c1a804b00241bf8197046a0d8c5ed401f80523642009c017002a006c0428019006200940cb809f040627e400480050026371469184b3003e2c441ce8d911a760e3426f8499105e20ac41a92450f1e1f9c3ad8027265e00ac6e9401f800a5094009c013005e002498e84b3003e502c2054013805e0024588839d007a3dd476b80130966007ca0a913c805f006401f8b11007a451a015c0190cca07d439681c7042a09542be863f28921472013c00306b6) (ReplayFast.packedGroup 2 0x16000c01080008007000c00c803280070574000c001001a0052000c085002a005c00d8013000e0064007800124020064001800900023c32001c0190012001400080370402022c00882a5000619ec25b84d9137200e400c8b11058a269418b85db013622a407a8fa8800700640008003064e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38188 : (runProg 6 (evenMask 217) (s38188,get4 s38188 0) p38188).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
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
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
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
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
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
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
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
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h5 h6 h9 h50 h51 h52 h57 h66 h67 h70 h77 h116 h119
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u13 := (R u77 Z618 77)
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
  have good : Claims4 f s38188 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z3619,Z7522,(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R Z1147 u70 70),Z5473,(R (R Z7818 u52 52) u116 116),(R Z1147 u70 70)⟩,⟨(R (R Z1893 u5 5) u33 33),Z6392,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u51 (R u49 Z2588 49) 51),(R (R Z7062 u52 52) u116 116),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z3868,(R (R Z7599 u52 52) u116 116),(R (R Z348 u67 67) u69 69)⟩,⟨Z1335,Z5625,Z1335,Z1335⟩,⟨(R u112 Z2064 112),Z6550,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2962,(R Z7167 u119 119),Z2962,Z2962⟩⟩,⟨⟨Z593,Z4902,(R (R Z7673 u52 52) u116 116),Z593⟩,⟨Z1466,Z5836,Z1466,Z1466⟩,⟨Z2227,Z6735,Z2227,Z2227⟩,⟨Z3147,(R (R Z7266 u52 52) u116 116),Z3147,Z3147⟩⟩,⟨⟨(R u51 Z943 51),Z5106,Z7747,(R u51 Z943 51)⟩,⟨(R u96 Z1644 96),(R Z6154 u119 119),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2375 112),(R Z6825 u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3380,Z7355,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3665,Z7538,(R u1 Z103 1)⟩,⟨Z1191,Z5505,(R (R (R Z7838 u52 52) u116 116) u119 119),Z1191⟩,⟨Z1930,Z6440,Z1930,Z1930⟩,⟨Z2754,Z7094,Z2754,Z2754⟩⟩,⟨⟨(R Z405 u70 70),Z4738,Z7617,(R Z405 u70 70)⟩,⟨Z1358,Z5700,Z1358,Z1358⟩,⟨Z2112,(R (R Z6580 u52 52) u116 116),Z2112,Z2112⟩,⟨Z2998,(R (R Z7209 u52 52) u116 116),Z2998,Z2998⟩⟩,⟨⟨(R u77 (R (R Z669 u69 69) u73 73) 77),Z4928,(R (R Z7691 u52 52) u116 116),(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,⟨(R u77 Z1509 77),Z5869,(R u77 Z1509 77),(R u77 Z1509 77)⟩,⟨(R u48 Z2254 48),Z6756,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3184,(R Z7283 u119 119),Z3184,Z3184⟩⟩,⟨⟨(R Z1015 u52 52),Z5177,(R Z7763 u119 119),(R Z1015 u52 52)⟩,⟨Z1723,Z6194,Z1723,Z1723⟩,⟨(R u48 Z2408 48),Z6845,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3434,(R Z7373 u119 119),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u66 Z180 66),Z3735,(R (R Z7554 u52 52) u116 116),(R u66 Z180 66)⟩,⟨(R u96 Z1232 96),Z5540,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z1973 u70 70),Z6476,(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨Z2785,(R (R Z7112 u52 52) u116 116),Z2785,Z2785⟩⟩,⟨⟨(R u66 Z503 66),Z4762,Z7638,(R u66 Z503 66)⟩,⟨Z1397,Z5747,Z1397,Z1397⟩,⟨Z2167,Z6628,Z2167,Z2167⟩,⟨Z3044,Z7230,Z3044,Z3044⟩⟩,⟨⟨(R u77 Z762 77),Z4978,(R Z7708 u119 119),(R u77 Z762 77)⟩,⟨(R u96 Z1548 96),Z5990,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2306,Z6778,Z2306,Z2306⟩,⟨(R Z3261 u119 119),(R (R Z7314 u52 52) u116 116),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5277,(R (R Z7782 u52 52) u116 116),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1772,Z6246,Z1772,Z1772⟩,⟨(R u48 Z2462 48),Z6861,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3496,(R Z7394 u119 119),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u6 (R (R Z272 u2 2) u5 5) 6),Z3828,(R Z7574 u119 119),(R u6 (R (R Z272 u2 2) u5 5) 6)⟩,⟨Z1284,Z5579,Z1284,Z1284⟩,⟨Z2021,(R (R Z6510 u52 52) u116 116),Z2021,Z2021⟩,⟨(R (R Z2891 u116 116) u119 119),Z7136,(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩⟩,⟨⟨(R Z538 u9 9),Z4817,Z7655,(R Z538 u9 9)⟩,⟨(R u32 Z1424 32),Z5799,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2193,(R (R Z6668 u52 52) u116 116),Z2193,Z2193⟩,⟨Z3101,Z7248,Z3101,Z3101⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5055,(R Z7728 u119 119),(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1599 96),Z6106,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u77 Z2336 77),Z6809,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3323,(R (R Z7337 u52 52) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u6 Z1105 6),Z5417,Z7800,(R u6 Z1105 6)⟩,⟨(R Z1843 u52 52),Z6292,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2484 112),(R Z6879 u119 119),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3557,Z7503,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3637,Z7526,(R u66 (R u65 Z69 65) 66)⟩,⟨Z1160,Z5478,(R (R Z7822 u52 52) u116 116),Z1160⟩,⟨Z1899,Z6406,Z1899,Z1899⟩,⟨(R (R u51 Z2600 51) u52 52),Z7082,(R (R u51 Z2600 51) u52 52),(R (R u51 Z2600 51) u52 52)⟩⟩,⟨⟨Z353,Z3872,Z7604,Z353⟩,⟨Z1339,Z5649,Z1339,Z1339⟩,⟨(R u112 Z2071 112),Z6558,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7176,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z612,Z4906,(R (R Z7677 u52 52) u116 116),Z612⟩,⟨Z1497,Z5849,Z1497,Z1497⟩,⟨Z2232,Z6739,Z2232,Z2232⟩,⟨Z3153,Z7270,Z3153,Z3153⟩⟩,⟨⟨(R u51 Z955 51),Z5120,Z7751,(R u51 Z955 51)⟩,⟨(R u96 Z1648 96),Z6162,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2385 112),Z6829,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3393,Z7359,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z147,Z3680,(R Z7542 u119 119),Z147⟩,⟨(R Z1198 u119 119),Z5514,(R (R Z7842 u52 52) u116 116),(R Z1198 u119 119)⟩,⟨(R u6 Z1942 6),Z6448,(R u6 Z1942 6),(R u6 Z1942 6)⟩,⟨Z2764,Z7099,Z2764,Z2764⟩⟩,⟨⟨Z475,Z4744,(R (R Z7621 u52 52) u116 116),Z475⟩,⟨Z1363,Z5712,Z1363,Z1363⟩,⟨(R (R Z2134 u73 73) u97 97),Z6596,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3006,Z7214,Z3006,Z3006⟩⟩,⟨⟨(R Z694 u13 13),Z4940,Z7696,(R Z694 u13 13)⟩,⟨Z1514,Z5883,Z1514,Z1514⟩,⟨(R u112 Z2269 112),Z6762,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3192,(R Z7288 u119 119),Z3192,Z3192⟩⟩,⟨⟨Z1021,Z5191,Z7769,Z1021⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6206,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2429 112),Z6849,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3452,(R (R Z7377 u52 52) u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z184,Z3759,Z7559,Z184⟩,⟨(R u96 Z1241 96),Z5561,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1977,Z6484,Z1977,Z1977⟩,⟨(R u51 Z2794 51),Z7118,(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨Z512,Z4775,Z7643,Z512⟩,⟨Z1402,Z5764,Z1402,Z1402⟩,⟨Z2171,Z6636,Z2171,Z2171⟩,⟨(R Z3050 u115 115),Z7235,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z775,Z5001,Z7713,Z775⟩,⟨(R u96 Z1558 96),Z6002,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2319 u13 13),Z6796,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7319,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1077,Z5297,(R (R Z7786 u52 52) u116 116),Z1077⟩,⟨(R Z1787 u33 33),Z6256,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2472 112),(R Z6865 u119 119),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3509,Z7490,Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z309,Z3832,Z7581,Z309⟩,⟨(R (R Z1304 u73 73) u81 81),Z5583,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R Z2027 u119 119),(R Z6520 u119 119),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u113 Z2927 113),Z7140,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z557,Z4825,Z7660,Z557⟩,⟨(R u32 Z1432 32),Z5809,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2204,Z6680,Z2204,Z2204⟩,⟨Z3108,Z7252,Z3108,Z3108⟩⟩,⟨⟨Z920,Z5064,(R (R Z7735 u52 52) u116 116),Z920⟩,⟨(R u96 Z1603 96),Z6118,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u77 Z2340 77),Z6813,(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3328,Z7341,Z3328,Z3328⟩⟩,⟨⟨Z1122,Z5427,(R (R (R Z7804 u52 52) u116 116) u119 119),Z1122⟩,⟨Z1848,Z6352,Z1848,Z1848⟩,⟨(R u113 Z2508 113),Z7044,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3564,(R Z7508 u119 119),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3652,Z7530,(R u1 Z89 1)⟩,⟨Z1167,Z5487,(R Z7828 u119 119),Z1167⟩,⟨(R Z1918 u97 97),Z6414,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2724 113),Z7086,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R u6 Z366 6),Z3878,Z7609,(R u6 Z366 6)⟩,⟨Z1343,Z5661,Z1343,Z1343⟩,⟨Z2079,Z6569,Z2079,Z2079⟩,⟨Z2989,(R Z7184 u119 119),Z2989,Z2989⟩⟩,⟨⟨Z617,Z4914,(R Z7682 u119 119),Z617⟩,⟨Z1501,Z5856,Z1501,Z1501⟩,⟨Z2237,Z6745,Z2237,Z2237⟩,⟨Z3157,(R Z7274 u119 119),Z3157,Z3157⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5156,(R (R (R Z7755 u52 52) u116 116) u119 119),(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1652 96),Z6178,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2389 112),(R (R Z6833 u52 52) u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3415,(R (R Z7364 u52 52) u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z159,Z3703,(R (R Z7546 u52 52) u116 116),Z159⟩,⟨(R u32 Z1209 32),Z5524,(R Z7849 u119 119),(R u32 Z1209 32)⟩,⟨Z1953,Z6456,Z1953,Z1953⟩,⟨Z2777,Z7104,Z2777,Z2777⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4749,(R Z7628 u119 119),(R (R Z484 u2 2) u9 9)⟩,⟨Z1376,Z5728,Z1376,Z1376⟩,⟨Z2144,(R (R Z6608 u52 52) u116 116),Z2144,Z2144⟩,⟨(R u51 Z3016 51),Z7220,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨(R Z723 u70 70),Z4956,Z7700,(R Z723 u70 70)⟩,⟨(R u32 Z1523 32),Z5958,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2279 112),Z6767,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3207,Z7292,Z3207,Z3207⟩⟩,⟨⟨(R Z1038 u116 116),Z5202,Z7773,(R Z1038 u116 116)⟩,⟨(R u66 Z1751 66),Z6216,(R u66 Z1751 66),(R u66 Z1751 66)⟩,⟨(R u112 Z2433 112),Z6853,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3460,Z7382,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3784,(R Z7563 u119 119),(R Z192 u67 67)⟩,⟨(R u96 Z1247 96),Z5567,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1996,Z6492,Z1996,Z1996⟩,⟨(R u51 Z2804 51),Z7127,(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨Z520,Z4798,Z7647,Z520⟩,⟨Z1407,Z5781,Z1407,Z1407⟩,⟨Z2182,Z6644,Z2182,Z2182⟩,⟨(R Z3073 u52 52),Z7239,(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5027,Z7717,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1573 32),Z6012,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u77 Z2328 77),Z6801,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7326 u52 52) u116 116),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5318,(R Z7792 u119 119),(R (R Z1091 u69 69) u81 81)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z6270 u52 52) u116 116),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2476 112),(R (R (R Z6870 u52 52) u116 116) u119 119),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3517,(R (R Z7495 u52 52) u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z322 u5 5),Z3849,Z7589,(R Z322 u5 5)⟩,⟨Z1309,Z5607,Z1309,Z1309⟩,⟨(R u48 Z2038 48),Z6528,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2934 113),Z7153,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4848,Z7664,(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1446 96),Z5814,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2214,(R Z6694 u119 119),Z2214,Z2214⟩,⟨(R (R Z3127 u53 53) u57 57),Z7256,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u66 Z925 66),Z5088,Z7739,(R u66 Z925 66)⟩,⟨(R u96 Z1607 96),Z6126,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2349 48),Z6817,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3337,Z7345,Z3337,Z3337⟩⟩,⟨⟨Z1130,Z5437,(R Z7808 u119 119),Z1130⟩,⟨Z1866,Z6366,Z1866,Z1866⟩,⟨(R u113 Z2554 113),Z7054,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3589,Z7513,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3658,Z7534,(R u1 Z99 1)⟩,⟨Z1180,Z5499,(R (R Z7834 u52 52) u116 116),Z1180⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z6426 u52 52) u116 116),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2734,Z7090,Z2734,Z2734⟩⟩,⟨⟨(R Z400 u70 70),Z4734,Z7613,(R Z400 u70 70)⟩,⟨Z1354,Z5677,Z1354,Z1354⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6576,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2994,Z7204,Z2994,Z2994⟩⟩,⟨⟨(R u77 Z660 77),Z4920,Z7687,(R u77 Z660 77)⟩,⟨Z1505,Z5862,Z1505,Z1505⟩,⟨Z2241,Z6752,Z2241,Z2241⟩,⟨Z3167,(R (R (R Z7279 u52 52) u116 116) u119 119),Z3167,Z3167⟩⟩,⟨⟨Z989,Z5161,(R Z7759 u119 119),Z989⟩,⟨(R u96 Z1656 96),Z6186,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2404 48),Z6839,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3424,Z7369,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3710,Z7550,(R Z164 u2 2)⟩,⟨(R u32 Z1218 32),Z5530,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1962,Z6466,Z1962,Z1962⟩,⟨Z2781,Z7108,Z2781,Z2781⟩⟩,⟨⟨(R u66 Z499 66),Z4754,Z7634,(R u66 Z499 66)⟩,⟨Z1389,Z5738,Z1389,Z1389⟩,⟨Z2157,Z6618,Z2157,Z2157⟩,⟨Z3029,Z7224,Z3029,Z3029⟩⟩,⟨⟨(R Z747 u13 13),Z4961,Z7704,(R Z747 u13 13)⟩,⟨(R u32 Z1534 32),Z5978,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2287 112),Z6771,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3222,Z7310,Z3222,Z3222⟩⟩,⟨⟨Z1042,Z5231,Z7777,Z1042⟩,⟨(R u66 Z1757 66),Z6226,(R u66 Z1757 66),(R u66 Z1757 66)⟩,⟨(R u112 Z2437 112),(R (R Z6857 u52 52) u116 116),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3488,(R (R Z7386 u52 52) u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u6 Z267 6),Z3817,Z7570,(R u6 Z267 6)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5571,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2010,Z6502,Z2010,Z2010⟩,⟨(R Z2865 u52 52),(R (R Z7131 u52 52) u116 116),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z531,Z4806,Z7651,Z531⟩,⟨Z1411,Z5788,Z1411,Z1411⟩,⟨Z2186,(R (R Z6656 u52 52) u116 116),Z2186,Z2186⟩,⟨(R Z3078 u52 52),(R Z7244 u119 119),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5044,(R (R Z7721 u52 52) u116 116),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1577 32),Z6022,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2332,Z6805,Z2332,Z2332⟩,⟨Z3318,Z7333,Z3318,Z3318⟩⟩,⟨⟨(R u6 Z1098 6),Z5362,Z7796,(R u6 Z1098 6)⟩,⟨Z1822,Z6284,Z1822,Z1822⟩,⟨(R u112 Z2480 112),(R Z6874 u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3525,Z7499,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z335,Z3861,Z7594,Z335⟩,⟨Z1316,Z5618,Z1316,Z1316⟩,⟨(R u48 Z2048 48),Z6542,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2942,(R (R (R Z7159 u52 52) u116 116) u119 119),Z2942,Z2942⟩⟩,⟨⟨Z569,Z4874,Z7668,Z569⟩,⟨(R u96 Z1456 96),Z5831,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2223,Z6708,Z2223,Z2223⟩,⟨Z3137,Z7260,Z3137,Z3137⟩⟩,⟨⟨(R Z931 u81 81),Z5095,Z7743,(R Z931 u81 81)⟩,⟨(R u32 Z1632 32),Z6138,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2360 48),Z6821,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3352,(R Z7349 u119 119),Z3352,Z3352⟩⟩,⟨⟨Z1143,Z5453,(R Z7814 u119 119),Z1143⟩,⟨(R Z1870 u116 116),(R (R Z6378 u52 52) u116 116),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u113 Z2558 113),Z7058,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3615,Z7517,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3620,Z7523,(R u66 (R u65 Z63 65) 66)⟩,⟨Z1148,Z5474,(R (R (R Z7819 u52 52) u116 116) u119 119),Z1148⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6400,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u51 (R u49 Z2589 49) 51),Z7063,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z3869,Z7600,(R (R Z349 u67 67) u69 69)⟩,⟨Z1336,Z5628,Z1336,Z1336⟩,⟨(R u112 Z2065 112),Z6552,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2965,(R Z7168 u119 119),Z2965,Z2965⟩⟩,⟨⟨Z594,Z4903,(R (R (R Z7674 u52 52) u116 116) u119 119),Z594⟩,⟨Z1484,Z5837,Z1484,Z1484⟩,⟨Z2229,Z6736,Z2229,Z2229⟩,⟨Z3150,Z7267,Z3150,Z3150⟩⟩,⟨⟨(R u51 Z945 51),Z5107,(R (R Z7748 u52 52) u116 116),(R u51 Z945 51)⟩,⟨(R u96 Z1645 96),(R Z6156 u119 119),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2376 112),Z6826,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3384,(R (R Z7356 u52 52) u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3666,Z7539,(R u1 Z104 1)⟩,⟨Z1195,Z5506,(R (R (R Z7839 u52 52) u116 116) u119 119),Z1195⟩,⟨(R u6 Z1931 6),Z6442,(R u6 Z1931 6),(R u6 Z1931 6)⟩,⟨(R (R Z2756 u50 50) u53 53),Z7096,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z459,Z4739,(R (R Z7618 u52 52) u116 116),Z459⟩,⟨Z1359,Z5704,Z1359,Z1359⟩,⟨Z2121,(R Z6586 u119 119),Z2121,Z2121⟩,⟨Z2999,(R Z7211 u119 119),Z2999,Z2999⟩⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),Z4930,Z7692,(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,⟨Z1510,Z5870,Z1510,Z1510⟩,⟨(R u48 Z2259 48),(R (R Z6758 u52 52) u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3189,Z7284,Z3189,Z3189⟩⟩,⟨⟨Z1016,Z5182,(R Z7764 u119 119),Z1016⟩,⟨(R (R Z1733 u33 33) u50 50),Z6196,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2410 48),Z6846,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3436,Z7374,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u66 Z181 66),Z3739,(R (R Z7555 u52 52) u116 116),(R u66 Z181 66)⟩,⟨(R u96 Z1235 96),Z5541,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z1974 u70 70),(R Z6478 u119 119),(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨Z2786,Z7113,Z2786,Z2786⟩⟩,⟨⟨Z504,Z4767,(R Z7639 u119 119),Z504⟩,⟨Z1399,Z5748,Z1399,Z1399⟩,⟨Z2168,(R (R Z6630 u52 52) u116 116),Z2168,Z2168⟩,⟨(R Z3046 u115 115),Z7231,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u77 Z763 77),Z4982,Z7710,(R u77 Z763 77)⟩,⟨(R u96 Z1549 96),Z5992,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2312,Z6793,Z2312,Z2312⟩,⟨(R Z3262 u119 119),(R Z7316 u119 119),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5278,(R (R (R Z7783 u52 52) u116 116) u119 119),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u51 Z1773 51),Z6248,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u48 Z2465 48),Z6862,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3498,Z7395,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z300,Z3829,Z7578,Z300⟩,⟨Z1287,Z5580,Z1287,Z1287⟩,⟨(R Z2024 u119 119),(R (R Z6512 u52 52) u116 116),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R Z2892 u116 116),Z7137,(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z544,Z4819,(R Z7656 u119 119),Z544⟩,⟨(R u32 Z1425 32),Z5800,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2201,(R (R Z6672 u52 52) u116 116),Z2201,Z2201⟩,⟨(R Z3103 u116 116),Z7249,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5056,(R Z7729 u119 119),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1600 96),Z6108,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u77 Z2337 77),Z6810,(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3325,Z7338,Z3325,Z3325⟩⟩,⟨⟨Z1108,Z5422,Z7801,Z1108⟩,⟨(R Z1844 u52 52),Z6349,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2485 112),Z7037,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3559,Z7504,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z3639,(R Z7527 u119 119),(R u66 (R u65 Z70 65) 66)⟩,⟨Z1161,Z5479,(R Z7823 u119 119),Z1161⟩,⟨Z1900,Z6408,Z1900,Z1900⟩,⟨(R u113 Z2712 113),Z7083,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u6 Z354 6),Z3873,Z7605,(R u6 Z354 6)⟩,⟨Z1340,Z5651,Z1340,Z1340⟩,⟨(R u112 Z2073 112),Z6560,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2978,Z7177,Z2978,Z2978⟩⟩,⟨⟨Z613,Z4907,(R Z7678 u119 119),Z613⟩,⟨(R u77 Z1498 77),Z5851,(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨Z2233,Z6740,Z2233,Z2233⟩,⟨Z3154,Z7271,Z3154,Z3154⟩⟩,⟨⟨(R u51 Z956 51),Z5123,Z7752,(R u51 Z956 51)⟩,⟨(R u96 Z1649 96),Z6164,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2386 112),Z6830,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3394,Z7360,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z150,Z3697,Z7543,Z150⟩,⟨(R Z1199 u119 119),Z5517,(R Z7843 u119 119),(R Z1199 u119 119)⟩,⟨(R u6 Z1943 6),Z6450,(R u6 Z1943 6),(R u6 Z1943 6)⟩,⟨Z2768,Z7100,Z2768,Z2768⟩⟩,⟨⟨Z478,Z4745,(R (R Z7622 u52 52) u116 116),Z478⟩,⟨Z1371,Z5715,Z1371,Z1371⟩,⟨(R (R Z2135 u73 73) u97 97),Z6602,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R u51 Z3007 51),Z7216,(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨(R u77 Z703 77),Z4946,Z7697,(R u77 Z703 77)⟩,⟨Z1519,Z5923,Z1519,Z1519⟩,⟨(R u112 Z2273 112),Z6763,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3193,(R Z7289 u119 119),Z3193,Z3193⟩⟩,⟨⟨Z1023,Z5192,(R (R Z7770 u52 52) u116 116),Z1023⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6208,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2430 112),(R (R Z6850 u52 52) u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3454,(R Z7379 u119 119),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z185,Z3760,Z7560,Z185⟩,⟨(R u96 Z1242 96),Z5563,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1989,Z6486,Z1989,Z1989⟩,⟨Z2795,Z7121,Z2795,Z2795⟩⟩,⟨⟨Z517,Z4779,Z7644,Z517⟩,⟨Z1403,Z5767,Z1403,Z1403⟩,⟨Z2172,(R Z6638 u119 119),Z2172,Z2172⟩,⟨(R Z3051 u115 115),Z7236,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z777,Z5021,(R Z7714 u119 119),Z777⟩,⟨(R u96 Z1559 96),Z6004,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2320 u13 13),Z6797,(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7322,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1083,Z5309,(R Z7787 u119 119),Z1083⟩,⟨Z1796,Z6260,Z1796,Z1796⟩,⟨(R u112 Z2473 112),Z6866,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3510,Z7491,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z310,Z3842,(R (R Z7582 u52 52) u116 116),Z310⟩,⟨(R (R Z1305 u73 73) u81 81),Z5585,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R Z2028 u119 119),Z6522,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u113 Z2928 113),Z7144,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4829,(R (R Z7661 u52 52) u116 116),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1440 96),Z5811,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2205,Z6684,Z2205,Z2205⟩,⟨Z3109,(R Z7253 u119 119),Z3109,Z3109⟩⟩,⟨⟨(R u66 Z921 66),Z5065,Z7736,(R u66 Z921 66)⟩,⟨(R u96 Z1604 96),Z6120,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u77 Z2341 77),(R Z6814 u119 119),(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3331,Z7342,Z3331,Z3331⟩⟩,⟨⟨Z1125,Z5430,(R (R Z7805 u52 52) u116 116),Z1125⟩,⟨Z1851,Z6356,Z1851,Z1851⟩,⟨(R u113 Z2515 113),(R (R Z7047 u52 52) u116 116),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3566,Z7510,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3653,Z7531,(R u1 Z90 1)⟩,⟨Z1173,Z5492,(R Z7829 u119 119),Z1173⟩,⟨(R (R Z1919 u69 69) u97 97),Z6418,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2725 113),Z7087,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z378,Z3879,Z7610,Z378⟩,⟨Z1348,Z5671,Z1348,Z1348⟩,⟨Z2083,Z6570,Z2083,Z2083⟩,⟨Z2991,Z7186,Z2991,Z2991⟩⟩,⟨⟨(R u77 Z647 77),Z4915,(R Z7683 u119 119),(R u77 Z647 77)⟩,⟨(R u77 Z1502 77),Z5858,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨Z2238,Z6748,Z2238,Z2238⟩,⟨Z3158,Z7276,Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5157,(R (R Z7756 u52 52) u116 116),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1653 96),Z6180,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2390 112),Z6834,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3417,(R Z7366 u119 119),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z161,Z3704,Z7547,Z161⟩,⟨(R u32 Z1210 32),Z5526,(R Z7850 u119 119),(R u32 Z1210 32)⟩,⟨Z1955,Z6458,Z1955,Z1955⟩,⟨Z2778,Z7105,Z2778,Z2778⟩⟩,⟨⟨(R u66 Z496 66),Z4750,(R Z7629 u119 119),(R u66 Z496 66)⟩,⟨Z1380,Z5730,Z1380,Z1380⟩,⟨Z2145,Z6610,Z2145,Z2145⟩,⟨(R u51 Z3017 51),(R (R Z7221 u52 52) u116 116),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z724,Z4957,(R Z7701 u119 119),Z724⟩,⟨(R u32 Z1530 32),Z5962,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2280 112),Z6768,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3208,Z7307,Z3208,Z3208⟩⟩,⟨⟨(R Z1039 u116 116),Z5213,Z7774,(R Z1039 u116 116)⟩,⟨(R u66 Z1753 66),(R Z6218 u119 119),(R u66 Z1753 66),(R u66 Z1753 66)⟩,⟨(R u112 Z2434 112),Z6854,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3462,(R (R Z7383 u52 52) u116 116),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3810,Z7567,(R u6 Z261 6)⟩,⟨Z1254,Z5568,Z1254,Z1254⟩,⟨Z2002,Z6494,Z2002,Z2002⟩,⟨(R u51 Z2805 51),Z7128,(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨Z521,Z4799,(R Z7648 u119 119),Z521⟩,⟨Z1408,Z5782,Z1408,Z1408⟩,⟨Z2183,Z6646,Z2183,Z2183⟩,⟨(R Z3074 u52 52),Z7240,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5028,(R (R Z7718 u52 52) u116 116),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1574 32),(R Z6014 u119 119),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2329,(R Z6802 u119 119),Z2329,Z2329⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7327,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5339,(R Z7793 u119 119),(R (R Z1093 u69 69) u81 81)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z6272 u52 52) u116 116),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2477 112),(R (R Z6871 u52 52) u116 116),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3521,Z7496,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z323 u5 5),Z3854,Z7590,(R Z323 u5 5)⟩,⟨Z1312,Z5610,Z1312,Z1312⟩,⟨(R u48 Z2041 48),Z6532,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2936 113),(R Z7154 u119 119),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z565,Z4868,Z7665,Z565⟩,⟨(R u96 Z1450 96),Z5815,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2217,(R Z6696 u119 119),Z2217,Z2217⟩,⟨(R (R Z3130 u53 53) u57 57),Z7257,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u66 Z926 66),Z5089,Z7740,(R u66 Z926 66)⟩,⟨(R u96 Z1608 96),Z6130,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2350 48),Z6818,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3339,Z7346,Z3339,Z3339⟩⟩,⟨⟨Z1134,Z5439,Z7810,Z1134⟩,⟨(R Z1867 u116 116),Z6370,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u113 Z2555 113),Z7055,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3596,Z7514,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3660,(R Z7535 u119 119),(R u1 Z100 1)⟩,⟨Z1185,Z5501,(R (R Z7835 u52 52) u116 116),Z1185⟩,⟨Z1924,(R (R Z6428 u52 52) u116 116),Z1924,Z1924⟩,⟨Z2748,(R Z7091 u119 119),Z2748,Z2748⟩⟩,⟨⟨(R Z401 u70 70),Z4735,(R Z7614 u119 119),(R Z401 u70 70)⟩,⟨Z1355,Z5679,Z1355,Z1355⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6577 u52 52) u116 116),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2995,Z7205,Z2995,Z2995⟩⟩,⟨⟨(R u77 (R (R Z665 u69 69) u73 73) 77),Z4921,Z7688,(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,⟨(R u77 Z1506 77),Z5864,(R u77 Z1506 77),(R u77 Z1506 77)⟩,⟨(R u48 Z2247 48),Z6753,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3177,(R (R Z7280 u52 52) u116 116),Z3177,Z3177⟩⟩,⟨⟨Z992,Z5163,Z7760,Z992⟩,⟨(R u96 Z1657 96),Z6188,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2405 48),Z6840,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3427,Z7370,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3715,Z7551,(R Z165 u2 2)⟩,⟨(R u32 Z1219 32),Z5531,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1967,Z6468,Z1967,Z1967⟩,⟨Z2782,Z7109,Z2782,Z2782⟩⟩,⟨⟨(R u66 Z500 66),Z4755,Z7635,(R u66 Z500 66)⟩,⟨Z1390,Z5741,Z1390,Z1390⟩,⟨Z2159,Z6620,Z2159,Z2159⟩,⟨Z3031,Z7225,Z3031,Z3031⟩⟩,⟨⟨(R Z748 u13 13),Z4962,Z7705,(R Z748 u13 13)⟩,⟨(R u32 Z1535 32),Z5980,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2292,(R (R Z6773 u52 52) u116 116),Z2292,Z2292⟩,⟨Z3225,Z7311,Z3225,Z3225⟩⟩,⟨⟨Z1044,Z5234,(R Z7778 u119 119),Z1044⟩,⟨(R Z1759 u97 97),Z6232,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2457 48),Z6858,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3491,(R (R Z7387 u52 52) u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u6 (R (R Z268 u2 2) u5 5) 6),Z3823,Z7571,(R u6 (R (R Z268 u2 2) u5 5) 6)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5574,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2014,Z6504,Z2014,Z2014⟩,⟨(R Z2866 u52 52),Z7132,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R Z533 u9 9),Z4807,Z7652,(R Z533 u9 9)⟩,⟨Z1412,Z5792,Z1412,Z1412⟩,⟨Z2187,(R (R (R Z6658 u52 52) u116 116) u119 119),Z2187,Z2187⟩,⟨Z3081,Z7245,Z3081,Z3081⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5045,(R (R Z7722 u52 52) u116 116),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1578 32),Z6024,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2333,Z6806,Z2333,Z2333⟩,⟨Z3319,Z7334,Z3319,Z3319⟩⟩,⟨⟨(R u6 Z1101 6),Z5381,(R (R Z7797 u52 52) u116 116),(R u6 Z1101 6)⟩,⟨Z1831,Z6286,Z1831,Z1831⟩,⟨(R u112 Z2481 112),Z6875,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3536,Z7500,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z336,Z3862,Z7595,Z336⟩,⟨Z1317,Z5621,Z1317,Z1317⟩,⟨(R u48 Z2050 48),Z6544,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2946,(R (R Z7160 u52 52) u116 116),Z2946,Z2946⟩⟩,⟨⟨Z588,Z4878,(R Z7669 u119 119),Z588⟩,⟨(R u96 Z1457 96),Z5832,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2224,Z6712,Z2224,Z2224⟩,⟨Z3140,(R Z7261 u119 119),Z3140,Z3140⟩⟩,⟨⟨Z936,Z5098,(R Z7744 u119 119),Z936⟩,⟨(R u32 Z1636 32),Z6142,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2361 48),Z6822,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3372,Z7352,Z3372,Z3372⟩⟩,⟨⟨(R Z1144 u70 70),Z5455,Z7815,(R Z1144 u70 70)⟩,⟨Z1871,(R (R Z6380 u52 52) u116 116),Z1871,Z1871⟩,⟨(R Z2574 u116 116),Z7059,(R Z2574 u116 116),(R Z2574 u116 116)⟩,⟨Z3616,(R Z7518 u119 119),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3632,Z7524,(R u66 (R u65 Z64 65) 66)⟩,⟨Z1151,Z5476,(R (R Z7820 u52 52) u116 116),Z1151⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6402,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z7064 u119 119),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨(R Z351 u67 67),Z3870,(R Z7601 u119 119),(R Z351 u67 67)⟩,⟨Z1337,Z5634,Z1337,Z1337⟩,⟨(R u112 Z2067 112),(R Z6554 u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7170,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z600,Z4904,(R (R Z7675 u52 52) u116 116),Z600⟩,⟨(R Z1489 u13 13),Z5842,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨Z2230,Z6737,Z2230,Z2230⟩,⟨Z3151,(R Z7268 u119 119),Z3151,Z3151⟩⟩,⟨⟨(R u51 Z946 51),Z5108,Z7749,(R u51 Z946 51)⟩,⟨(R u96 Z1646 96),Z6158,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2377 112),Z6827,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3385,Z7357,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z141,Z3668,(R (R Z7540 u52 52) u116 116),Z141⟩,⟨(R Z1196 u119 119),Z5507,(R (R Z7840 u52 52) u116 116),(R Z1196 u119 119)⟩,⟨(R u6 Z1934 6),Z6444,(R u6 Z1934 6),(R u6 Z1934 6)⟩,⟨(R (R Z2757 u50 50) u53 53),Z7097,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z471,Z4741,(R (R (R Z7619 u52 52) u116 116) u119 119),Z471⟩,⟨Z1360,Z5706,Z1360,Z1360⟩,⟨(R (R Z2131 u73 73) u97 97),Z6592,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u51 Z3004 51),Z7212,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z671,Z4931,(R Z7693 u119 119),Z671⟩,⟨(R u77 Z1511 77),Z5871,(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨(R u48 Z2260 48),(R Z6760 u119 119),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3190,Z7286,Z3190,Z3190⟩⟩,⟨⟨Z1017,Z5188,(R Z7765 u119 119),Z1017⟩,⟨(R (R Z1734 u2 2) u33 33),Z6198,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2411 48),Z6847,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3437,Z7375,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u66 Z182 66),Z3756,(R (R Z7556 u52 52) u116 116),(R u66 Z182 66)⟩,⟨(R u96 Z1236 96),Z5555,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z1975 u70 70),(R Z6480 u119 119),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R u51 Z2792 51),(R Z7114 u119 119),(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨(R u66 Z505 66),Z4768,Z7641,(R u66 Z505 66)⟩,⟨Z1400,Z5750,Z1400,Z1400⟩,⟨Z2169,(R (R Z6632 u52 52) u116 116),Z2169,Z2169⟩,⟨(R Z3047 u115 115),(R (R Z7232 u52 52) u116 116),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u77 Z764 77),Z4985,Z7711,(R u77 Z764 77)⟩,⟨(R u96 Z1556 96),Z5994,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2317 u13 13),Z6794,(R Z2317 u13 13),(R Z2317 u13 13)⟩,⟨Z3264,Z7317,Z3264,Z3264⟩⟩,⟨⟨Z1070,Z5287,(R (R Z7784 u52 52) u116 116),Z1070⟩,⟨(R u51 Z1775 51),Z6250,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u48 Z2469 48),(R (R Z6863 u52 52) u116 116),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3500,Z7397,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z307,Z3830,Z7579,Z307⟩,⟨Z1293,Z5581,Z1293,Z1293⟩,⟨Z2025,Z6514,Z2025,Z2025⟩,⟨(R u113 Z2921 113),Z7138,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z545,Z4821,Z7657,Z545⟩,⟨(R u32 Z1426 32),Z5801,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2202,(R Z6674 u119 119),Z2202,Z2202⟩,⟨(R Z3104 u116 116),Z7250,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5057,Z7732,(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1601 96),Z6114,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2338,Z6811,Z2338,Z2338⟩,⟨Z3326,(R Z7339 u119 119),Z3326,Z3326⟩⟩,⟨⟨Z1113,Z5423,Z7802,Z1113⟩,⟨Z1845,Z6350,Z1845,Z1845⟩,⟨(R u112 Z2487 112),Z7039,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3560,Z7505,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z3641,Z7528,(R u66 (R u65 Z71 65) 66)⟩,⟨Z1162,Z5480,Z7824,Z1162⟩,⟨Z1905,Z6410,Z1905,Z1905⟩,⟨(R u113 Z2713 113),Z7084,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u6 Z356 6),Z3874,(R (R Z7606 u52 52) u116 116),(R u6 Z356 6)⟩,⟨Z1341,Z5652,Z1341,Z1341⟩,⟨(R u112 Z2074 112),Z6564,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2982,Z7179,Z2982,Z2982⟩⟩,⟨⟨Z614,Z4911,Z7680,Z614⟩,⟨Z1499,Z5852,Z1499,Z1499⟩,⟨Z2235,(R (R Z6742 u52 52) u116 116),Z2235,Z2235⟩,⟨Z3155,(R (R Z7272 u52 52) u116 116),Z3155,Z3155⟩⟩,⟨⟨(R Z957 u17 17),Z5129,Z7753,(R Z957 u17 17)⟩,⟨(R u96 Z1650 96),Z6166,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2387 112),Z6831,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3397,Z7361,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z151,Z3699,Z7544,Z151⟩,⟨(R Z1200 u119 119),Z5518,(R Z7844 u119 119),(R Z1200 u119 119)⟩,⟨(R u6 Z1944 6),Z6452,(R u6 Z1944 6),(R u6 Z1944 6)⟩,⟨Z2770,(R (R Z7101 u52 52) u116 116),Z2770,Z2770⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4746,(R Z7623 u119 119),(R (R Z481 u2 2) u9 9)⟩,⟨Z1374,Z5716,Z1374,Z1374⟩,⟨Z2136,Z6604,Z2136,Z2136⟩,⟨(R u51 Z3008 51),Z7217,(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨(R u77 Z704 77),Z4952,Z7698,(R u77 Z704 77)⟩,⟨(R u32 Z1520 32),(R (R Z5930 u52 52) u116 116),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2274 112),Z6765,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3202,Z7290,Z3202,Z3202⟩⟩,⟨⟨Z1036,Z5193,Z7771,Z1036⟩,⟨Z1749,(R (R Z6210 u52 52) u116 116),Z1749,Z1749⟩,⟨(R u112 Z2431 112),Z6851,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3456,Z7380,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z186,Z3763,(R Z7561 u119 119),Z186⟩,⟨(R u96 Z1244 96),Z5564,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1990,Z6488,Z1990,Z1990⟩,⟨Z2796,(R (R Z7122 u52 52) u116 116),Z2796,Z2796⟩⟩,⟨⟨Z518,Z4783,Z7645,Z518⟩,⟨Z1404,Z5773,Z1404,Z1404⟩,⟨Z2176,(R Z6640 u119 119),Z2176,Z2176⟩,⟨Z3055,Z7237,Z3055,Z3055⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5022,Z7715,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1560 96),(R (R Z6006 u52 52) u116 116),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2326,Z6798,Z2326,Z2326⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7323,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5311,Z7790,(R (R Z1089 u69 69) u81 81)⟩,⟨(R (R Z1812 u97 97) u115 115),Z6262,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2474 112),Z6867,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3512,Z7492,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z320,Z3847,Z7583,Z320⟩,⟨(R (R Z1306 u73 73) u81 81),Z5586,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R Z2029 u119 119),Z6524,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u113 Z2930 113),(R (R Z7146 u52 52) u116 116),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4831,Z7662,(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1444 96),Z5812,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2207,Z6688,Z2207,Z2207⟩,⟨Z3115,Z7254,Z3115,Z3115⟩⟩,⟨⟨(R u66 Z923 66),Z5072,(R Z7737 u119 119),(R u66 Z923 66)⟩,⟨(R u96 Z1605 96),Z6122,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2342,Z6815,Z2342,Z2342⟩,⟨Z3333,Z7343,Z3333,Z3333⟩⟩,⟨⟨Z1126,Z5434,(R (R Z7806 u52 52) u116 116),Z1126⟩,⟨Z1853,Z6358,Z1853,Z1853⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R Z7049 u119 119),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,⟨Z3572,Z7511,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3654,Z7532,(R u1 Z91 1)⟩,⟨Z1175,Z5493,Z7830,Z1175⟩,⟨(R (R Z1920 u69 69) u97 97),Z6422,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u113 Z2726 113),Z7088,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z385,Z3881,Z7611,Z385⟩,⟨Z1351,Z5673,Z1351,Z1351⟩,⟨Z2084,Z6571,Z2084,Z2084⟩,⟨Z2992,Z7202,Z2992,Z2992⟩⟩,⟨⟨(R u77 Z648 77),Z4916,(R Z7684 u119 119),(R u77 Z648 77)⟩,⟨Z1503,Z5859,Z1503,Z1503⟩,⟨Z2239,Z6750,Z2239,Z2239⟩,⟨Z3163,Z7277,Z3163,Z3163⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5158,(R (R Z7757 u52 52) u116 116),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1654 96),Z6182,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2402 48),(R Z6835 u119 119),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3418,Z7367,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3706,(R Z7548 u119 119),(R Z162 u2 2)⟩,⟨(R u32 Z1215 32),Z5528,(R Z7851 u119 119),(R u32 Z1215 32)⟩,⟨Z1956,Z6462,Z1956,Z1956⟩,⟨Z2779,Z7106,Z2779,Z2779⟩⟩,⟨⟨Z497,Z4751,Z7631,Z497⟩,⟨Z1385,Z5731,Z1385,Z1385⟩,⟨Z2146,Z6612,Z2146,Z2146⟩,⟨Z3018,Z7222,Z3018,Z3018⟩⟩,⟨⟨(R Z745 u13 13),Z4959,Z7702,(R Z745 u13 13)⟩,⟨(R u32 Z1531 32),Z5964,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2285 112),Z6769,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3210,Z7308,Z3210,Z3210⟩⟩,⟨⟨(R Z1040 u116 116),Z5227,Z7775,(R Z1040 u116 116)⟩,⟨(R u66 Z1754 66),Z6222,(R u66 Z1754 66),(R u66 Z1754 66)⟩,⟨(R u112 Z2435 112),Z6855,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3465,(R (R (R Z7384 u52 52) u116 116) u119 119),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3813,Z7568,(R u6 Z262 6)⟩,⟨Z1255,Z5569,Z1255,Z1255⟩,⟨Z2004,Z6496,Z2004,Z2004⟩,⟨(R u51 Z2806 51),Z7129,(R u51 Z2806 51),(R u51 Z2806 51)⟩⟩,⟨⟨Z522,Z4804,Z7649,Z522⟩,⟨Z1409,Z5785,Z1409,Z1409⟩,⟨Z2184,Z6648,Z2184,Z2184⟩,⟨Z3075,Z7241,Z3075,Z3075⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5030,(R (R (R Z7719 u52 52) u116 116) u119 119),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1575 32),(R Z6016 u119 119),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u77 Z2330 77),Z6803,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7329,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5345,Z7794,(R (R Z1094 u69 69) u81 81)⟩,⟨Z1818,Z6276,Z1818,Z1818⟩,⟨(R u112 Z2478 112),(R (R Z6872 u52 52) u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3522,(R Z7497 u119 119),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z326 u5 5),Z3859,(R (R Z7591 u52 52) u116 116),(R Z326 u5 5)⟩,⟨Z1313,Z5616,Z1313,Z1313⟩,⟨(R u48 Z2044 48),Z6534,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2937 113),Z7156,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z567,Z4869,Z7666,Z567⟩,⟨(R u96 Z1451 96),Z5816,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2218,(R Z6700 u119 119),Z2218,Z2218⟩,⟨(R (R Z3131 u53 53) u57 57),Z7258,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z927,Z5093,Z7741,Z927⟩,⟨(R u32 Z1628 32),Z6132,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2351 48),Z6819,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3341,(R (R Z7347 u52 52) u116 116),Z3341,Z3341⟩⟩,⟨⟨Z1139,Z5441,(R Z7812 u119 119),Z1139⟩,⟨(R Z1868 u116 116),Z6372,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u113 Z2556 113),Z7056,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3613,Z7515,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3661,Z7536,(R u1 Z101 1)⟩,⟨Z1186,Z5502,(R (R Z7836 u52 52) u116 116),Z1186⟩,⟨Z1925,Z6432,Z1925,Z1925⟩,⟨Z2749,Z7092,Z2749,Z2749⟩⟩,⟨⟨(R Z403 u70 70),Z4736,Z7615,(R Z403 u70 70)⟩,⟨Z1356,Z5692,Z1356,Z1356⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6578 u52 52) u116 116),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2996,Z7206,Z2996,Z2996⟩⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),Z4922,Z7689,(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,⟨Z1507,Z5865,Z1507,Z1507⟩,⟨(R u48 Z2248 48),Z6754,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3181,(R (R Z7281 u52 52) u116 116),Z3181,Z3181⟩⟩,⟨⟨Z1001,Z5164,Z7761,Z1001⟩,⟨(R u96 Z1658 96),Z6190,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2406 48),(R (R Z6842 u52 52) u116 116),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3432,(R (R Z7371 u52 52) u116 116),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u66 Z178 66),Z3716,(R (R Z7552 u52 52) u116 116),(R u66 Z178 66)⟩,⟨(R u32 Z1221 32),Z5534,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1971,(R (R Z6472 u52 52) u116 116),Z1971,Z1971⟩,⟨Z2783,Z7110,Z2783,Z2783⟩⟩,⟨⟨Z501,Z4760,Z7636,Z501⟩,⟨Z1394,Z5742,Z1394,Z1394⟩,⟨Z2162,Z6622,Z2162,Z2162⟩,⟨Z3035,Z7226,Z3035,Z3035⟩⟩,⟨⟨Z749,Z4965,(R (R Z7706 u52 52) u116 116),Z749⟩,⟨(R u96 Z1546 96),Z5982,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2295,(R Z6775 u119 119),Z2295,Z2295⟩,⟨Z3226,Z7312,Z3226,Z3226⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5249,Z7779,(R (R Z1063 u5 5) u17 17)⟩,⟨Z1765,Z6242,Z1765,Z1765⟩,⟨(R u48 Z2458 48),(R Z6859 u119 119),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3493,(R Z7392 u119 119),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u6 (R (R Z269 u2 2) u5 5) 6),Z3826,(R (R Z7572 u52 52) u116 116),(R u6 (R (R Z269 u2 2) u5 5) 6)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5576,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2016,Z6506,Z2016,Z2016⟩,⟨(R (R Z2887 u116 116) u119 119),(R Z7133 u119 119),(R (R Z2887 u116 116) u119 119),(R (R Z2887 u116 116) u119 119)⟩⟩,⟨⟨(R Z534 u9 9),Z4808,Z7653,(R Z534 u9 9)⟩,⟨(R u32 Z1419 32),Z5796,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2188,(R (R (R Z6660 u52 52) u116 116) u119 119),Z2188,Z2188⟩,⟨(R Z3099 u116 116),Z7246,(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z883,Z5046,(R Z7723 u119 119),Z883⟩,⟨(R u32 Z1580 32),Z6028,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u77 Z2334 77),Z6807,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3321,Z7335,Z3321,Z3321⟩⟩,⟨⟨Z1102,Z5413,Z7798,Z1102⟩,⟨Z1833,Z6288,Z1833,Z1833⟩,⟨(R u112 Z2482 112),Z6876,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3553,Z7501,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z346,Z3863,Z7596,Z346⟩,⟨Z1327,Z5623,Z1327,Z1327⟩,⟨(R u112 Z2058 112),(R (R Z6546 u52 52) u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2958,(R (R Z7161 u52 52) u116 116),Z2958,Z2958⟩⟩,⟨⟨Z590,Z4882,Z7670,Z590⟩,⟨(R u96 Z1458 96),Z5833,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2225,Z6732,Z2225,Z2225⟩,⟨Z3141,Z7262,Z3141,Z3141⟩⟩,⟨⟨Z941,Z5100,Z7745,Z941⟩,⟨(R u32 Z1642 32),(R (R Z6148 u52 52) u116 116),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2363 48),(R (R Z6823 u52 52) u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3375,Z7353,Z3375,Z3375⟩⟩,⟨⟨(R Z1145 u70 70),Z5464,Z7816,(R Z1145 u70 70)⟩,⟨Z1873,Z6384,Z1873,Z1873⟩,⟨(R u51 (R u49 Z2586 49) 51),Z7060,(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,⟨Z3617,Z7520,Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z3635,(R (R Z7525 u52 52) u116 116),(R u66 (R u65 Z65 65) 66)⟩,⟨Z1159,Z5477,(R (R Z7821 u52 52) u116 116),Z1159⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6404,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u51 (R u49 Z2591 49) 51),Z7065,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3871,Z7603,(R (R Z352 u67 67) u69 69)⟩,⟨Z1338,Z5648,Z1338,Z1338⟩,⟨(R u112 Z2070 112),(R Z6556 u119 119),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7175,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z611,Z4905,(R (R Z7676 u52 52) u116 116),Z611⟩,⟨(R Z1490 u13 13),Z5848,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨Z2231,Z6738,Z2231,Z2231⟩,⟨Z3152,Z7269,Z3152,Z3152⟩⟩,⟨⟨(R u51 Z954 51),Z5118,(R Z7750 u119 119),(R u51 Z954 51)⟩,⟨(R u96 Z1647 96),Z6160,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2378 112),Z6828,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3392,(R Z7358 u119 119),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z146,Z3670,Z7541,Z146⟩,⟨(R Z1197 u119 119),Z5508,(R (R Z7841 u52 52) u116 116),(R Z1197 u119 119)⟩,⟨(R u6 Z1937 6),Z6446,(R u6 Z1937 6),(R u6 Z1937 6)⟩,⟨(R (R Z2759 u50 50) u53 53),Z7098,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z472,Z4742,(R (R Z7620 u52 52) u116 116),Z472⟩,⟨Z1362,Z5707,Z1362,Z1362⟩,⟨(R (R Z2133 u73 73) u97 97),Z6594,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3005,Z7213,Z3005,Z3005⟩⟩,⟨⟨(R u6 Z689 6),Z4937,Z7695,(R u6 Z689 6)⟩,⟨(R u77 Z1512 77),Z5872,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R u48 Z2261 48),Z6761,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3191,(R Z7287 u119 119),Z3191,Z3191⟩⟩,⟨⟨Z1018,Z5189,Z7768,Z1018⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6202,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2428 112),Z6848,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3451,Z7376,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u66 Z183 66),Z3758,(R Z7557 u119 119),(R u66 Z183 66)⟩,⟨(R u96 Z1238 96),Z5558,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z1976 u70 70),Z6482,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R u51 Z2793 51),Z7115,(R u51 Z2793 51),(R u51 Z2793 51)⟩⟩,⟨⟨(R Z508 u73 73),Z4769,Z7642,(R Z508 u73 73)⟩,⟨Z1401,Z5751,Z1401,Z1401⟩,⟨Z2170,Z6634,Z2170,Z2170⟩,⟨(R Z3049 u115 115),(R Z7234 u119 119),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u77 Z765 77),Z4993,(R (R Z7712 u52 52) u116 116),(R u77 Z765 77)⟩,⟨(R u96 Z1557 96),Z5998,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2318 u13 13),Z6795,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7318,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1072,Z5291,(R (R Z7785 u52 52) u116 116),Z1072⟩,⟨(R u51 Z1785 51),Z6252,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u48 Z2471 48),Z6864,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3505,Z7489,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z308,Z3831,Z7580,Z308⟩,⟨(R (R Z1301 u73 73) u81 81),Z5582,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R Z2026 u119 119),Z6516,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u113 Z2924 113),(R (R Z7139 u52 52) u116 116),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z548,Z4822,Z7658,Z548⟩,⟨(R u32 Z1431 32),Z5807,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2203,(R Z6676 u119 119),Z2203,Z2203⟩,⟨Z3105,(R (R Z7251 u52 52) u116 116),Z3105,Z3105⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5058,Z7733,(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1602 96),Z6116,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u77 Z2339 77),(R (R Z6812 u52 52) u116 116),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3327,Z7340,Z3327,Z3327⟩⟩,⟨⟨(R u6 Z1114 6),Z5424,(R (R Z7803 u52 52) u116 116),(R u6 Z1114 6)⟩,⟨Z1846,Z6351,Z1846,Z1846⟩,⟨(R u113 Z2507 113),Z7043,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3561,(R (R Z7506 u52 52) u116 116),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u66 Z87 66) u70 70),Z3651,Z7529,(R (R u66 Z87 66) u70 70)⟩,⟨Z1164,Z5484,Z7825,Z1164⟩,⟨Z1911,Z6412,Z1911,Z1911⟩,⟨(R u113 Z2714 113),Z7085,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u6 Z357 6),Z3875,(R Z7608 u119 119),(R u6 Z357 6)⟩,⟨Z1342,Z5658,Z1342,Z1342⟩,⟨(R u112 Z2076 112),Z6568,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2987,(R (R Z7182 u52 52) u116 116),Z2987,Z2987⟩⟩,⟨⟨Z616,Z4912,Z7681,Z616⟩,⟨(R u77 Z1500 77),Z5855,(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨Z2236,(R Z6744 u119 119),Z2236,Z2236⟩,⟨Z3156,Z7273,Z3156,Z3156⟩⟩,⟨⟨Z967,Z5137,(R (R Z7754 u52 52) u116 116),Z967⟩,⟨(R u96 Z1651 96),Z6172,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2388 112),Z6832,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3412,Z7362,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z158,Z3701,Z7545,Z158⟩,⟨(R u32 Z1206 32),Z5520,(R Z7845 u119 119),(R u32 Z1206 32)⟩,⟨Z1951,Z6454,Z1951,Z1951⟩,⟨Z2772,(R Z7103 u119 119),Z2772,Z2772⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4747,Z7625,(R (R Z483 u2 2) u9 9)⟩,⟨Z1375,Z5727,Z1375,Z1375⟩,⟨Z2141,(R (R Z6606 u52 52) u116 116),Z2141,Z2141⟩,⟨Z3009,Z7218,Z3009,Z3009⟩⟩,⟨⟨(R u77 Z707 77),Z4953,(R (R Z7699 u52 52) u116 116),(R u77 Z707 77)⟩,⟨(R u32 Z1522 32),Z5942,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2275 112),Z6766,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3206,Z7291,Z3206,Z3206⟩⟩,⟨⟨(R Z1037 u116 116),Z5196,(R Z7772 u119 119),(R Z1037 u116 116)⟩,⟨Z1750,(R (R Z6212 u52 52) u116 116),Z1750,Z1750⟩,⟨(R u112 Z2432 112),(R Z6852 u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3458,Z7381,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z187,Z3764,(R Z7562 u119 119),Z187⟩,⟨(R u96 Z1245 96),Z5565,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1993,Z6490,Z1993,Z1993⟩,⟨Z2797,(R Z7124 u119 119),Z2797,Z2797⟩⟩,⟨⟨Z519,Z4784,(R (R Z7646 u52 52) u116 116),Z519⟩,⟨Z1406,Z5778,Z1406,Z1406⟩,⟨Z2179,Z6642,Z2179,Z2179⟩,⟨Z3056,Z7238,Z3056,Z3056⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5025,Z7716,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1561 96),(R (R Z6008 u52 52) u116 116),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2327,(R (R Z6800 u52 52) u116 116),Z2327,Z2327⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7325,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z1090 u81 81),Z5312,(R Z7791 u119 119),(R Z1090 u81 81)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z6268,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2475 112),(R (R Z6869 u52 52) u116 116),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3515,Z7494,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z321 u5 5),Z3848,(R Z7584 u119 119),(R Z321 u5 5)⟩,⟨Z1307,Z5597,Z1307,Z1307⟩,⟨(R u48 Z2035 48),Z6526,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2933 113),(R (R Z7152 u52 52) u116 116),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4837,(R Z7663 u119 119),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1445 96),Z5813,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2209,(R Z6692 u119 119),Z2209,Z2209⟩,⟨Z3121,Z7255,Z3121,Z3121⟩⟩,⟨⟨Z924,Z5073,Z7738,Z924⟩,⟨(R u96 Z1606 96),Z6124,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2348,Z6816,Z2348,Z2348⟩,⟨Z3335,Z7344,Z3335,Z3335⟩⟩,⟨⟨Z1128,Z5436,(R (R Z7807 u52 52) u116 116),Z1128⟩,⟨(R Z1865 u116 116),Z6362,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u113 Z2553 113),Z7051,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3578,Z7512,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3656,(R (R Z7533 u52 52) u116 116),(R u1 Z92 1)⟩,⟨Z1177,Z5498,(R (R (R Z7833 u52 52) u116 116) u119 119),Z1177⟩,⟨(R (R Z1922 u69 69) u97 97),Z6424,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R Z2731 u119 119),(R (R Z7089 u52 52) u116 116),(R Z2731 u119 119),(R Z2731 u119 119)⟩⟩,⟨⟨Z389,Z4733,(R (R Z7612 u52 52) u116 116),Z389⟩,⟨Z1353,Z5674,Z1353,Z1353⟩,⟨(R (R Z2105 u9 9) u33 33),Z6574,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2993,Z7203,Z2993,Z2993⟩⟩,⟨⟨(R u77 Z654 77),Z4919,Z7685,(R u77 Z654 77)⟩,⟨(R u77 Z1504 77),Z5861,(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨Z2240,Z6751,Z2240,Z2240⟩,⟨Z3165,(R (R Z7278 u52 52) u116 116),Z3165,Z3165⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5159,(R (R Z7758 u52 52) u116 116),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1655 96),Z6184,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2403 48),Z6837,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3420,Z7368,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3708,Z7549,(R Z163 u2 2)⟩,⟨(R u32 Z1216 32),Z5529,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1958,Z6464,Z1958,Z1958⟩,⟨Z2780,Z7107,Z2780,Z2780⟩⟩,⟨⟨Z498,Z4753,Z7633,Z498⟩,⟨Z1388,Z5737,Z1388,Z1388⟩,⟨Z2156,(R Z6614 u119 119),Z2156,Z2156⟩,⟨(R u51 Z3019 51),(R Z7223 u119 119),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨(R Z746 u13 13),Z4960,Z7703,(R Z746 u13 13)⟩,⟨(R u32 Z1532 32),Z5976,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2286 112),Z6770,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3211,Z7309,Z3211,Z3211⟩⟩,⟨⟨(R Z1041 u116 116),Z5230,(R (R Z7776 u52 52) u116 116),(R Z1041 u116 116)⟩,⟨(R u66 Z1756 66),Z6224,(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨(R u112 Z2436 112),Z6856,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3467,(R (R Z7385 u52 52) u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3816,Z7569,(R u6 Z263 6)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5570,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2007,Z6498,Z2007,Z2007⟩,⟨Z2807,Z7130,Z2807,Z2807⟩⟩,⟨⟨Z529,Z4805,Z7650,Z529⟩,⟨Z1410,Z5787,Z1410,Z1410⟩,⟨Z2185,Z6652,Z2185,Z2185⟩,⟨(R Z3077 u52 52),(R (R Z7242 u52 52) u116 116),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5043,(R (R Z7720 u52 52) u116 116),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1576 32),Z6020,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u77 Z2331 77),Z6804,(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨Z3317,Z7332,Z3317,Z3317⟩⟩,⟨⟨Z1095,Z5357,Z7795,Z1095⟩,⟨Z1819,(R Z6280 u119 119),Z1819,Z1819⟩,⟨(R u112 Z2479 112),(R (R Z6873 u52 52) u116 116),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3524,Z7498,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z334,Z3860,Z7592,Z334⟩,⟨Z1315,Z5617,Z1315,Z1315⟩,⟨(R u48 Z2047 48),Z6538,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2939 113),(R (R Z7158 u52 52) u116 116),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z568,Z4870,(R (R Z7667 u52 52) u116 116),Z568⟩,⟨(R u96 Z1452 96),Z5830,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2219,Z6704,Z2219,Z2219⟩,⟨Z3135,(R (R Z7259 u52 52) u116 116),Z3135,Z3135⟩⟩,⟨⟨(R u66 Z928 66),Z5094,(R (R Z7742 u52 52) u116 116),(R u66 Z928 66)⟩,⟨(R u32 Z1629 32),Z6134,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2352 48),Z6820,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3351,Z7348,Z3351,Z3351⟩⟩,⟨⟨(R Z1142 u70 70),Z5442,(R Z7813 u119 119),(R Z1142 u70 70)⟩,⟨(R Z1869 u116 116),Z6374,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2557 113),Z7057,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3614,(R (R Z7516 u52 52) u116 116),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3663,Z7537,(R u1 Z102 1)⟩,⟨Z1188,Z5504,(R (R (R Z7837 u52 52) u116 116) u119 119),Z1188⟩,⟨Z1929,(R Z6434 u119 119),Z1929,Z1929⟩,⟨Z2750,Z7093,Z2750,Z2750⟩⟩,⟨⟨Z404,Z4737,Z7616,Z404⟩,⟨Z1357,Z5697,Z1357,Z1357⟩,⟨Z2110,(R (R Z6579 u52 52) u116 116),Z2110,Z2110⟩,⟨Z2997,Z7208,Z2997,Z2997⟩⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z4924,Z7690,(R u77 (R Z668 u69 69) 77)⟩,⟨(R u77 Z1508 77),Z5867,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u48 Z2253 48),Z6755,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3182,(R (R Z7282 u52 52) u116 116),Z3182,Z3182⟩⟩,⟨⟨(R Z1014 u52 52),Z5176,Z7762,(R Z1014 u52 52)⟩,⟨Z1712,Z6192,Z1712,Z1712⟩,⟨(R u48 Z2407 48),(R Z6844 u119 119),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3433,Z7372,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u66 Z179 66),Z3733,(R (R (R Z7553 u52 52) u116 116) u119 119),(R u66 Z179 66)⟩,⟨(R u96 Z1229 96),Z5538,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z1972 u70 70),Z6474,(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨Z2784,Z7111,Z2784,Z2784⟩⟩,⟨⟨(R u66 Z502 66),Z4761,(R (R Z7637 u52 52) u116 116),(R u66 Z502 66)⟩,⟨Z1395,Z5743,Z1395,Z1395⟩,⟨Z2165,Z6624,Z2165,Z2165⟩,⟨Z3041,Z7228,Z3041,Z3041⟩⟩,⟨⟨(R u77 Z761 77),Z4971,Z7707,(R u77 Z761 77)⟩,⟨(R u96 Z1547 96),Z5986,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2301,Z6777,Z2301,Z2301⟩,⟨Z3250,Z7313,Z3250,Z3250⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5266,Z7781,(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1770,Z6244,Z1770,Z1770⟩,⟨(R u48 Z2461 48),Z6860,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3495,(R Z7393 u119 119),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u6 (R (R Z270 u2 2) u5 5) 6),Z3827,Z7573,(R u6 (R (R Z270 u2 2) u5 5) 6)⟩,⟨Z1281,Z5577,Z1281,Z1281⟩,⟨Z2018,Z6508,Z2018,Z2018⟩,⟨(R (R Z2888 u116 116) u119 119),Z7134,(R (R Z2888 u116 116) u119 119),(R (R Z2888 u116 116) u119 119)⟩⟩,⟨⟨(R Z536 u9 9),Z4812,(R (R Z7654 u52 52) u116 116),(R Z536 u9 9)⟩,⟨(R u32 Z1420 32),Z5798,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2189,(R (R Z6664 u52 52) u116 116),Z2189,Z2189⟩,⟨(R Z3100 u116 116),Z7247,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z894,Z5053,(R Z7727 u119 119),Z894⟩,⟨(R u32 Z1582 32),Z6102,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2335,Z6808,Z2335,Z2335⟩,⟨Z3322,Z7336,Z3322,Z3322⟩⟩,⟨⟨(R u6 Z1103 6),Z5414,(R Z7799 u119 119),(R u6 Z1103 6)⟩,⟨(R Z1839 u52 52),Z6290,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u112 Z2483 112),(R Z6878 u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3555,Z7502,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z3866,Z7598,(R (R Z347 u67 67) u69 69)⟩,⟨Z1333,Z5624,Z1333,Z1333⟩,⟨(R u112 Z2061 112),(R (R Z6548 u52 52) u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2959,(R (R Z7162 u52 52) u116 116),Z2959,Z2959⟩⟩,⟨⟨Z591,Z4900,Z7671,Z591⟩,⟨Z1463,Z5834,Z1463,Z1463⟩,⟨Z2226,Z6734,Z2226,Z2226⟩,⟨Z3146,Z7264,Z3146,Z3146⟩⟩,⟨⟨Z942,Z5101,Z7746,Z942⟩,⟨(R u96 Z1643 96),Z6150,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2364 48),Z6824,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3378,Z7354,Z3378,Z3378⟩⟩,⟨⟨(R Z1146 u70 70),Z5472,Z7817,(R Z1146 u70 70)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6388 u119 119),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u51 (R u49 Z2587 49) 51),Z7061,(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩,⟨Z3618,Z7521,Z3618,Z3618⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38188 ok38188)
