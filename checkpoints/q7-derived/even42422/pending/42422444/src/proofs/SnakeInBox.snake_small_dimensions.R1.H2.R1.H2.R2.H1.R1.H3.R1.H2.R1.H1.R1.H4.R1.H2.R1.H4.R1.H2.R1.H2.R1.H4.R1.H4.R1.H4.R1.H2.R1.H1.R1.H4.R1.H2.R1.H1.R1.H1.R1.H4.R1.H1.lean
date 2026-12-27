import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s31403 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 8855193839290336739344) (lf 1071965570885075014) (lf 1106053)) (node (lf 22542605918217) (lf 9150368781461153497132) (lf 22542605918217) (lf 22542605918217)) (node (lf 50033081294923) (lf 1157540563022135318) (lf 50033081294923) (lf 50033081294923)) (node (lf 128108474212521) (lf 675618016679084046) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 43432789811215) (lf 8855256894083166552088) (lf 43432789811215) (lf 43432789811215)) (node (lf 3288719405) (lf 8043618185729653817398) (lf 3288719405) (lf 3288719405)) (node (lf 8781650092566125297806) (lf 945863684692525124) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15369674933) (lf 7305658332095684329492) (lf 15369674933) (lf 15369674933))) (node (node (lf 47281013456919) (lf 9297996768450533867548) (lf 47281013456919) (lf 47281013456919)) (node (lf 1548475) (lf 9372062995410194464846) (lf 1548475) (lf 1548475)) (node (lf 122609976533143) (lf 639585921125171208) (lf 122609976533143) (lf 122609976533143)) (node (lf 3383707) (lf 7453223280784909303834) (lf 3383707) (lf 3383707))) (node (node (lf 990895282853224596) (lf 8855274911780210950174) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 117111747322053) (lf 107762944606220) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523604059) (lf 909809593067159564) (lf 8523604059) (lf 8523604059)) (node (lf 3506553) (lf 8560199067492894195748) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13355786375) (lf 8855220860888101011472) (lf 1071984262045859944) (lf 13355786375)) (node (lf 128104447385737) (lf 8855355984270085161004) (lf 128104447385737) (lf 128104447385737)) (node (lf 1679437) (lf 945844442769276954) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 7748371179367729233934) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7600842263877932630150) (lf 6420178592157042720796) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16174686353) (lf 9372062982216054931510) (lf 16174686353) (lf 16174686353)) (node (lf 16174948557) (lf 1071965573770756166) (lf 16174948557) (lf 16174948557)) (node (lf 69826975031351) (lf 6051225692985136201750) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 31337759301653) (lf 8043744272225569259548) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685058205) (lf 9372081028500401651824) (lf 12685058205) (lf 12685058205)) (node (lf 14564384969) (lf 693629116653715464) (lf 14564384969) (lf 14564384969)) (node (lf 3359007) (lf 7748515301152875118618) (lf 3359007) (lf 3359007))) (node (node (lf 7010483411371519295630) (lf 9371909846634584522782) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 5771952199) (lf 725160913396727822) (lf 5771952199) (lf 5771952199)) (node (lf 761945) (lf 909817289648668684) (lf 761945) (lf 761945)) (node (lf 878304192388087836) (lf 7748515307749944885286) (lf 878304192388087836) (lf 878304192388087836)))) (node (node (node (lf 92919001325703) (lf 9298275985030361579536) (lf 92919001325703) (lf 92919001325703)) (node (lf 4094009381) (lf 9298276000423524368428) (lf 4094009381) (lf 4094009381)) (node (lf 121509793849541) (lf 909817295487451172) (lf 121509793849541) (lf 121509793849541)) (node (lf 140203907735727) (lf 8781532962685419290638) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 114910844559497) (lf 8043537106642709839900) (lf 114910844559497) (lf 114910844559497)) (node (lf 1482917) (lf 9150512912042392404040) (lf 1482917) (lf 1482917)) (node (lf 46734814781461) (lf 115459526328402) (lf 46734814781461) (lf 46734814781461)) (node (lf 15772377275) (lf 8560036930209727168534) (lf 15772377275) (lf 15772377275))) (node (node (lf 50031738724379) (lf 8043537107742221467678) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325179) (lf 725162012505718792) (lf 17114325179) (lf 17114325179)) (node (lf 121510733439131) (lf 8560172030501967134728) (lf 121510733439131) (lf 121510733439131)) (node (lf 3522881) (lf 8560235090792355086362) (lf 3522881) (lf 3522881))) (node (node (lf 2953117733) (lf 7600842277067709333544) (lf 2953117733) (lf 2953117733)) (node (lf 1646665) (lf 945844441963970574) (lf 1646665) (lf 1646665)) (node (lf 2105553) (lf 107759387836428) (lf 2105553) (lf 2105553)) (node (lf 1144052856904466556) (lf 8781695105466144456742) (lf 1144052856904466556) (lf 1144052856904466556)))) (node (node (node (lf 7379454317793297612932) (lf 8855148807692109463576) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7449468967) (lf 9150512897748741242926) (lf 7449468967) (lf 7449468967)) (node (lf 131405666967755) (lf 909818394999078950) (lf 131405666967755) (lf 131405666967755)) (node (lf 111225898279995991998988336) (lf 8781695092272004923406) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 117110136316053) (lf 8043564128240474112028) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825541145) (lf 9298122895628379537484) (lf 3825541145) (lf 3825541145)) (node (lf 1761367) (lf 141303217045614) (lf 1761367) (lf 1761367)) (node (lf 17114718399) (lf 909809595349286934) (lf 17114718399) (lf 17114718399))) (node (node (lf 981886983952621706) (lf 8855220868584682405918) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1515697) (lf 1071945231127920648) (lf 1515697) (lf 1515697)) (node (lf 6241820701) (lf 1071931486024613896) (lf 6241820701) (lf 6241820701)) (node (lf 3375457) (lf 8781397866791225835556) (lf 3375457) (lf 3375457))) (node (node (lf 3624255527) (lf 9298077839840896450600) (lf 3624255527) (lf 3624255527)) (node (lf 128107132035271) (lf 1157533965818052628) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040927463) (lf 127550597431308) (lf 16040927463) (lf 16040927463)) (node (lf 7895909104260166680592) (lf 1044942872938086468) (lf 7895909104260166680592) (lf 7895909104260166680592))))) (node (node (node (node (lf 1597575) (lf 7379472327789397770256) (lf 1044946171472969802) (lf 1597575)) (node (lf 57727112224777) (lf 8855256905078282829868) (lf 57727112224777) (lf 57727112224777)) (node (lf 6040420427) (lf 141297311383574) (lf 6040420427) (lf 6040420427)) (node (lf 136904835670185) (lf 7231817309306648477710) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 42884040622095) (lf 8043618169236979400728) (lf 42884040622095) (lf 42884040622095)) (node (lf 7583703085) (lf 8855355989767643299894) (lf 7583703085) (lf 7583703085)) (node (lf 5436465169) (lf 107762944933956) (lf 5436465169) (lf 5436465169)) (node (lf 136354744402100) (lf 7748515297854340235284) (lf 136354744402100) (lf 136354744402100))) (node (node (lf 118208171548823) (lf 9371846795140289593372) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094124077) (lf 9372081013107238862932) (lf 4094124077) (lf 4094124077)) (node (lf 972895731106496662) (lf 8781316786604770230280) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3490065) (lf 8781388854094412939290) (lf 3490065) (lf 3490065))) (node (node (lf 52228882915351) (lf 7600959365160463040542) (lf 52228882915351) (lf 52228882915351)) (node (lf 125908377247941) (lf 111061479538700) (lf 125908377247941) (lf 125908377247941)) (node (lf 6375989279) (lf 82471291109388) (lf 6375989279) (lf 6375989279)) (node (lf 3416479) (lf 8560235096289913225252) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11208417415) (lf 7896026197850478526480) (lf 11208417415) (lf 11208417415)) (node (lf 8560118009301034123428) (lf 7896134299634698403884) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 51132458688581) (lf 1157552657918656538) (lf 51132458688581) (lf 51132458688581)) (node (lf 1957999) (lf 738668412133474318) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 7526983236581629083676) (lf 1187857) (lf 1187857)) (node (lf 1523892) (lf 9298077849736501100602) (lf 1523892) (lf 1523892)) (node (lf 16174948497) (lf 945866983227408458) (lf 16174948497) (lf 16174948497)) (node (lf 13872528070710259286072) (lf 693636813235109910) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 84628054252200188107210760) (lf 9298140883638609985564) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228341815) (lf 88520619204628) (lf 4228341815) (lf 4228341815)) (node (lf 16711885013) (lf 7305649318299359805448) (lf 16711885013) (lf 16711885013)) (node (lf 3506473) (lf 882790197279359002) (lf 3506473) (lf 3506473))) (node (node (lf 8191210140627843072142) (lf 9371927861033094037534) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 113812943986823) (lf 725164211931660302) (lf 113812943986823) (lf 113812943986823)) (node (lf 1827037) (lf 90167872618508) (lf 1827037) (lf 1827037)) (node (lf 927848736225869854) (lf 882796794349125670) (lf 927848736225869854) (lf 927848736225869854)))) (node (node (node (lf 92918464454789) (lf 6862891440528599253016) (lf 92918464454789) (lf 92918464454789)) (node (lf 59926403915789) (lf 8855256906177794457646) (lf 59926403915789) (lf 59926403915789)) (node (lf 120960239378634) (lf 945846090358997028) (lf 120960239378634) (lf 120960239378634)) (node (lf 131407411798191) (lf 8560181040999756775438) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 936845490254913672) (lf 7527046286976412385308) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 65424767508503) (lf 9371909869724328706120) (lf 65424767508503) (lf 65424767508503)) (node (lf 14564368595) (lf 141301337997394) (lf 14564368595) (lf 14564368595)) (node (lf 138554170359994) (lf 7453367393773962166294) (lf 138554170359994) (lf 138554170359994))) (node (node (lf 49481915793435) (lf 7600833264370896437278) (lf 49481915793435) (lf 49481915793435)) (node (lf 12819226783) (lf 747686057956655112) (lf 12819226783) (lf 12819226783)) (node (lf 14967070923) (lf 7453376393276635529224) (lf 14967070923) (lf 14967070923)) (node (lf 3424585) (lf 1044919783193903130) (lf 3424585) (lf 3424585))) (node (node (lf 125905692598437) (lf 7379517376979811090472) (lf 125905692598437) (lf 125905692598437)) (node (lf 40136939708425) (lf 88520216379406) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925349) (lf 1044943972181000204) (lf 1925349) (lf 1925349)) (node (lf 7379382255796850196496) (lf 7453376426261984362564) (lf 7379382255796850196496) (lf 7379382255796850196496)))) (node (node (node (lf 13624270987) (lf 7379454317788934766616) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122137102) (lf 9150548926545760272430) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405666967695) (lf 1044926383820439590) (lf 131405666967695) (lf 131405666967695)) (node (lf 1153054011731804368) (lf 675621315213967380) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 117110136283269) (lf 8043591149838238384156) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416639145) (lf 9298239989218691383372) (lf 12416639145) (lf 12416639145)) (node (lf 52232641470487) (lf 882780298318807048) (lf 52232641470487) (lf 52232641470487)) (node (lf 1056893) (lf 945838392368316438) (lf 1056893) (lf 1056893))) (node (node (lf 51129237069845) (lf 8855247890182446678046) (lf 51129237069845) (lf 51129237069845)) (node (lf 2105521) (lf 88520215609356) (lf 2105521) (lf 2105521)) (node (lf 14832853205) (lf 882783596853706764) (lf 14832853205) (lf 14832853205)) (node (lf 3490145) (lf 7748515306650433257508) (lf 3490145) (lf 3490145))) (node (node (lf 100616656707719) (lf 8855401018067335692328) (lf 100616656707719) (lf 100616656707719)) (node (lf 128106595147913) (lf 141297177165844) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 7919730700) (lf 16040911015) (lf 16040911015)) (node (lf 6862900443329807499280) (lf 1071964471373447236) (lf 6862900443329807499280) (lf 6862900443329807499280))))) (node (node (node (node (lf 13221568645) (lf 7895981161854204739600) (lf 111058594136138) (lf 13221568645)) (node (lf 101716168335525) (lf 7527172396562072010796) (lf 101716168335525) (lf 101716168335525)) (node (lf 120410282221707) (lf 141297311465494) (lf 120410282221707) (lf 120410282221707)) (node (lf 9150634525732254580904) (lf 8559982882616152113166) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 113809185431687) (lf 9371846792941266337816) (lf 113809185431687) (lf 113809185431687)) (node (lf 11879702701) (lf 9150512902146787754038) (lf 11879702701) (lf 11879702701)) (node (lf 7583965257) (lf 909835987185123398) (lf 7583965257) (lf 7583965257)) (node (lf 8121147479) (lf 7453376399873705295892) (lf 8121147479) (lf 8121147479))) (node (node (lf 118209782210711) (lf 8855355975473992138780) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094009373) (lf 9298276023513268551766) (lf 4094009373) (lf 4094009373)) (node (lf 8120901719) (lf 675614718144200712) (lf 8120901719) (lf 8120901719)) (node (lf 3473689) (lf 7453232287984164061210) (lf 3473689) (lf 3473689))) (node (node (lf 52228882882575) (lf 8855355976573503766558) (lf 52228882882575) (lf 52228882882575)) (node (lf 7822338331541218279556) (lf 127554154201100) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17114587355) (lf 891797393312530444) (lf 17114587355) (lf 17114587355)) (node (lf 3539325) (lf 1044925280752042020) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1122313) (lf 7527172381168909221904) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034107016) (lf 9371900847131911159852) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 59928551710733) (lf 1157555956453589018) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826438094895) (lf 7748380186566983991310) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 26939175854089) (lf 8043492070646436053020) (lf 26939175854089) (lf 26939175854089)) (node (lf 33538661720085) (lf 9150566947541339553850) (lf 33538661720085) (lf 33538661720085)) (node (lf 6107619411) (lf 111061479817290) (lf 6107619411) (lf 6107619411)) (node (lf 1153058409375531192) (lf 7453223278585886048278) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 6789122479188201341064) (lf 9372080982320913285148) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4228309023) (lf 141300800765985) (lf 4228309023) (lf 4228309023)) (node (lf 1794139) (lf 738665113598590984) (lf 1794139) (lf 1794139)) (node (lf 3424565) (lf 891797395863027738) (lf 3424565) (lf 3424565))) (node (node (lf 270361) (lf 9372080983420424912926) (lf 270361) (lf 270361)) (node (lf 127008023109831) (lf 747686058359308302) (lf 127008023109831) (lf 127008023109831)) (node (lf 1826977) (lf 945847186716147724) (lf 1826977) (lf 1826977)) (node (lf 963877534318641198) (lf 8781541983078813581350) (lf 963877534318641198) (lf 963877534318641198)))) (node (node (node (lf 110512261111941) (lf 8043483061248158040088) (lf 110512261111941) (lf 110512261111941)) (node (lf 11812577444) (lf 7600959373956556062766) (lf 11812577444) (lf 11812577444)) (node (lf 52232104534087) (lf 90170758889508) (lf 52232104534087) (lf 52232104534087)) (node (lf 9372026984762366017742) (lf 8560199055398266290190) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 46732801155093) (lf 8043555121041219354652) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819292327) (lf 9298276015816687157320) (lf 12819292327) (lf 12819292327)) (node (lf 14295916741) (lf 127554154315880) (lf 14295916741) (lf 14295916741)) (node (lf 1711438235534327868) (lf 8781532967083465801750) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 120409073885339) (lf 9150359766565317345310) (lf 120409073885339) (lf 120409073885339)) (node (lf 96718788214909369626001440) (lf 891801246032773128) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14698504347) (lf 945830695786921992) (lf 14698504347) (lf 14698504347)) (node (lf 3490125) (lf 84670315069466) (lf 3490125) (lf 3490125))) (node (node (lf 1026915284316102788) (lf 9371765736944066543656) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 99135754527527676485877828) (lf 88520216461326) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925315) (lf 945866977925742604) (lf 1925315) (lf 1925315)) (node (lf 9371630615761105649680) (lf 8781541999571487998020) (lf 9371630615761105649680) (lf 9371630615761105649680)))) (node (node (node (lf 42333143965709) (lf 7895981166252251250712) (lf 42333143965709) (lf 42333143965709)) (node (lf 131404458746023) (lf 9372026949020989390894) (lf 131404458746023) (lf 131404458746023)) (node (lf 131406606491851) (lf 1071947981584711718) (lf 131406606491851) (lf 131406606491851)) (node (lf 1153054011328954544) (lf 7231862348601457147924) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 954862087250813060) (lf 9371765730346996776988) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12416622745) (lf 8855401038958056620110) (lf 12416622745) (lf 12416622745)) (node (lf 52232641372183) (lf 1071931485486940168) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105597) (lf 8781695096670051434518) (lf 2105597) (lf 2105597))) (node (node (lf 85835946946058649289785356) (lf 9150404802561591132190) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1630403) (lf 88520752545804) (lf 1630403) (lf 1630403)) (node (lf 14832804045) (lf 78072573444108) (lf 14832804045) (lf 14832804045)) (node (lf 3441009) (lf 882795694837497892) (lf 3441009) (lf 3441009))) (node (node (lf 819750800968704134) (lf 9372026945722454507560) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 128107668906121) (lf 738678859641421846) (lf 128107668906121) (lf 128107668906121)) (node (lf 66528037642313) (lf 666610817424326670) (lf 66528037642313) (lf 66528037642313)) (node (lf 7895918111459421437968) (lf 8781560015069509140550) (lf 7895918111459421437968) (lf 7895918111459421437968))))) (node (node (node (node (lf 882795696851320965) (lf 7379481334988652527632) (lf 1044950570190569554) (lf 882795696851320965)) (node (lf 128104984289447) (lf 9371846803936382615596) (lf 128104984289447) (lf 128104984289447)) (node (lf 8043708269824413548682) (lf 891801247240732698) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943819) (lf 6125057700878335901710) (lf 16040943819) (lf 16040943819))) (node (node (lf 113810124955783) (lf 9372062965723380514840) (lf 113810124955783) (lf 113810124955783)) (node (lf 11879686313) (lf 9371909859828724056118) (lf 11879686313) (lf 11879686313)) (node (lf 14027448521) (lf 1044943976006484038) (lf 14027448521) (lf 14027448521)) (node (lf 66528440148023) (lf 1044916484659019796) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 963870386017198214) (lf 9371873816738053865500) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12685107373) (lf 9298239996915272777818) (lf 12685107373) (lf 12685107373)) (node (lf 8120901705) (lf 7305604282303086018568) (lf 8120901705) (lf 8120901705)) (node (lf 3440925) (lf 8781397861293667696666) (lf 3440925) (lf 3440925))) (node (node (lf 86441664369572614550765582) (lf 8855364983772758523934) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1630279) (lf 130852689133580) (lf 1630279) (lf 1630279)) (node (lf 14967038111) (lf 1071941381091704844) (lf 14967038111) (lf 14967038111)) (node (lf 3539327) (lf 90167873208356) (lf 3539327) (lf 3539327)))) (node (node (node (lf 40134926082057) (lf 7896125277042280857616) (lf 40134926082057) (lf 40134926082057)) (node (lf 376876) (lf 9371927868729675431980) (lf 376876) (lf 376876)) (node (lf 59928551661581) (lf 1157516374705487908) (lf 59928551661581) (lf 59928551661581)) (node (lf 69276682272814) (lf 747675611388231694) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 82209907429036952849072136) (lf 9371657643955939688476) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12685058213) (lf 8855355999663247949896) (lf 12685058213) (lf 12685058213)) (node (lf 117661972979906) (lf 111061479899210) (lf 117661972979906) (lf 117661972979906)) (node (lf 16980467931) (lf 8781388851895389683734) (lf 16980467931) (lf 16980467931))) (node (node (lf 7969822190145161560200) (lf 6862945487022662680606) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8523341855) (lf 141296371073032) (lf 8523341855) (lf 8523341855)) (node (lf 50033349713947) (lf 747672312182259720) (lf 50033349713947) (lf 50033349713947)) (node (lf 3408193) (lf 8560199061995336056858) (lf 3408193) (lf 3408193))) (node (node (lf 1319065) (lf 7822194198753371848744) (lf 1319065) (lf 1319065)) (node (lf 7896134315035445444742) (lf 891801246435426318) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1810593) (lf 91267384262668) (lf 1810593) (lf 1810593)) (node (lf 1080973874818842696) (lf 8781559997477323096102) (lf 1080973874818842696) (lf 1080973874818842696)))) (node (node (node (lf 110512261243017) (lf 7379409281792660979736) (lf 110512261243017) (lf 110512261243017)) (node (lf 1433647) (lf 8855355985369596788782) (lf 1433647) (lf 1433647)) (node (lf 61028197523471) (lf 141298250989604) (lf 61028197523471) (lf 61028197523471)) (node (lf 9372026984762097385646) (lf 945833994321805326) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 46182978256917) (lf 6862972507520915324956) (lf 46182978256917) (lf 46182978256917)) (node (lf 855785096552431766) (lf 9298086866831360507980) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 119311307415701) (lf 141303216980076) (lf 119311307415701) (lf 119311307415701)) (node (lf 2089087) (lf 891795196839772182) (lf 2089087) (lf 2089087))) (node (node (lf 837756402579759242) (lf 7379481342685233922078) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 2105535) (lf 945844441561317384) (lf 2105535) (lf 2105535)) (node (lf 8389369947) (lf 8781695088973470040072) (lf 8389369947) (lf 8389369947)) (node (lf 3539285) (lf 7453232293481722200100) (lf 3539285) (lf 3539285))) (node (node (lf 30239724216359) (lf 7896107275837910876200) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912455614661) (lf 1157509776561881108) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241445) (lf 1044950569250865164) (lf 15638241445) (lf 15638241445)) (node (lf 6862891436130552741904) (lf 8560235113882099269700) (lf 6862891436130552741904) (lf 6862891436130552741904)))) (node (node (node (lf 41784394776589) (lf 7895990173451506008088) (lf 41784394776589) (lf 41784394776589)) (node (lf 1071953480082833550) (lf 9371765743541136310324) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 131405532684431) (lf 891820489163980868) (lf 131405532684431) (lf 131405532684431)) (node (lf 16711852213) (lf 738671709997269012) (lf 16711852213) (lf 16711852213))) (node (node (lf 47830836387863) (lf 7822257242551085383708) (lf 47830836387863) (lf 47830836387863)) (node (lf 1531963) (lf 9150666037728258162766) (lf 1531963) (lf 1531963)) (node (lf 119311441649815) (lf 7231763262812585050120) (lf 119311441649815) (lf 119311441649815)) (node (lf 3449251) (lf 1071939182606008342) (lf 3449251) (lf 3449251))) (node (node (lf 846764701413228692) (lf 7600896314765679738910) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 46734412161093) (lf 90170758299660) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832738461) (lf 1044916484389896204) (lf 14832738461) (lf 14832738461)) (node (lf 3408249) (lf 891802893421166628) (lf 3408249) (lf 3408249))) (node (node (lf 1035927981531652230) (lf 7527055302971760164908) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8560262138234951729288) (lf 1157533965952270358) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 65977744687144) (lf 7231799294908138962958) (lf 65977744687144) (lf 65977744687144)) (node (lf 6346436645261274316816) (lf 8781596043866528170054) (lf 6346436645261274316816) (lf 6346436645261274316816)))))) (node (node (node (node (node (lf 1138821) (lf 6420241635954756255760) (lf 8560235117180634153034) (lf 1138821)) (node (lf 57727112241189) (lf 9297942734051098345516) (lf 57727112241189) (lf 57727112241189)) (node (lf 49483258363979) (lf 1044923634303172630) (lf 49483258363979) (lf 49483258363979)) (node (lf 136905372803273) (lf 8781325797102559870990) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 43433863553039) (lf 9150404799263056248856) (lf 43433863553039) (lf 43433863553039)) (node (lf 3288719377) (lf 8855337975369133785142) (lf 3288719377) (lf 3288719377)) (node (lf 8781650092566125265038) (lf 1157540566109143108) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 138555109966036) (lf 7453232284685629177876) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 47282624069655) (lf 9371783744745506291740) (lf 47282624069655) (lf 47282624069655)) (node (lf 1564859) (lf 9372081009808703979598) (lf 1564859) (lf 1564859)) (node (lf 999917878962176198) (lf 8781289765007005958152) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3408145) (lf 7748371185964799000602) (lf 3408145) (lf 3408145))) (node (node (lf 1302559) (lf 9150422816960100646942) (lf 1302559) (lf 1302559)) (node (lf 125907840344261) (lf 141300398063628) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376087583) (lf 945838390622994444) (lf 6376087583) (lf 6376087583)) (node (lf 3539321) (lf 909817291930681380) (lf 3539321) (lf 3539321)))) (node (node (node (lf 10134610055) (lf 9371729694952907980816) (lf 127551268552808) (lf 10134610055)) (node (lf 128104984289417) (lf 9150503889449974857772) (lf 128104984289417) (lf 128104984289417)) (node (lf 44535388921925) (lf 945840592800858138) (lf 44535388921925) (lf 44535388921925)) (node (lf 68726792233005) (lf 8560027918612425900046) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7600842271574581174410) (lf 6641539521041959993372) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12550856885) (lf 9372080996614564446262) (lf 12550856885) (lf 12550856885)) (node (lf 14027432081) (lf 1157555959406379078) (lf 14027432081) (lf 14027432081)) (node (lf 2039929) (lf 7231817313704694988822) (lf 2039929) (lf 2039929))) (node (node (lf 48929945346069) (lf 9371909845535072895004) (lf 48929945346069) (lf 48929945346069)) (node (lf 16980091061) (lf 9372081032898448162936) (lf 16980091061) (lf 16980091061)) (node (lf 16711885015) (lf 8781343808202534502408) (lf 16711885015) (lf 16711885015)) (node (lf 3408159) (lf 8560172040397571784730) (lf 3408159) (lf 3408159))) (node (node (lf 8191075032088930599054) (lf 8855419026968287068190) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 5772001351) (lf 1157506477624295438) (lf 5772001351) (lf 5772001351)) (node (lf 1056857) (lf 945846087204503564) (lf 1056857) (lf 1056857)) (node (lf 981891931620196380) (lf 8560172046994641551398) (lf 981891931620196380) (lf 981891931620196380)))) (node (node (node (lf 110511187370119) (lf 9372080975723843518480) (lf 110511187370119) (lf 110511187370119)) (node (lf 3020201997) (lf 9372062976718496792620) (lf 3020201997) (lf 3020201997)) (node (lf 990906280989769924) (lf 1157536165915082788) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 132507191861423) (lf 882783600209592334) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 936836693155233928) (lf 9371702679952213475356) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1482901) (lf 9371873840927309676616) (lf 1482901) (lf 1482901)) (node (lf 12544200349672429731860) (lf 141301337915474) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 139654890078426) (lf 747680008763654166) (lf 139654890078426) (lf 139654890078426))) (node (node (lf 50031738740763) (lf 6420241643651337650206) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819292335) (lf 725164211529007112) (lf 12819292335) (lf 12819292335)) (node (lf 14832853195) (lf 882780301003620360) (lf 14832853195) (lf 14832853195)) (node (lf 3547567) (lf 945840591391571994) (lf 3547567) (lf 3547567))) (node (node (lf 3489988645) (lf 7895990182247599030312) (lf 3489988645) (lf 3489988645)) (node (lf 44535120453701) (lf 1157540562485264398) (lf 44535120453701) (lf 44535120453701)) (node (lf 1712289) (lf 1071964470836232204) (lf 1712289) (lf 1712289)) (node (lf 5756068777307456864272) (lf 1044926380934758438) (lf 5756068777307456864272) (lf 5756068777307456864272)))) (node (node (node (lf 7379454317793767399558) (lf 9371657641756916432920) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 4228243471) (lf 9298086850338686091310) (lf 4228243471) (lf 4228243471)) (node (lf 114912858300559) (lf 1157536166049300518) (lf 114912858300559) (lf 114912858300559)) (node (lf 111225898279995991730552880) (lf 1044913186795225102) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 99516339626117) (lf 8855220867485170778140) (lf 99516339626117) (lf 99516339626117)) (node (lf 8120639529) (lf 8855419052257054507084) (lf 8120639529) (lf 8120639529)) (node (lf 48934106587159) (lf 666607512983797768) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153061708313116862) (lf 8781559988681230073878) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 1286173) (lf 9371729702649489375262) (lf 1286173) (lf 1286173)) (node (lf 1515681) (lf 1157555955245629448) (lf 1515681) (lf 1515681)) (node (lf 8389369933) (lf 693632409685573644) (lf 8389369933) (lf 8389369933)) (node (lf 3408225) (lf 747687706016137252) (lf 3408225) (lf 3408225))) (node (node (lf 100617059377319) (lf 7896134297435675148328) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912455614601) (lf 909815645347594260) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 1071984262045827084) (lf 15638257863) (lf 15638257863)) (node (lf 8043483056850111528976) (lf 1044942873609175108) (lf 8043483056850111528976) (lf 8043483056850111528976))))) (node (node (node (node (lf 106661890015364) (lf 7527046280379342618640) (lf 8781695125257353756746) (lf 106661890015364)) (node (lf 89464347826477860678582280) (lf 9371765739143089799212) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 6040436811) (lf 1071945232067444758) (lf 6040436811) (lf 6040436811)) (node (lf 9150666052579048063176) (lf 7305604285601620901902) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 42884040736783) (lf 7822320290746845429784) (lf 42884040736783) (lf 42884040736783)) (node (lf 3288670225) (lf 9298077847537477845046) (lf 3288670225) (lf 3288670225)) (node (lf 5436448841) (lf 141300398391364) (lf 5436448841) (lf 5436448841)) (node (lf 138553767657652) (lf 882786898073387028) (lf 138553767657652) (lf 138553767657652))) (node (node (lf 100615582834823) (lf 7600977378459460927516) (lf 100615582834823) (lf 100615582834823)) (node (lf 4094124061) (lf 9150666042126304673878) (lf 4094124061) (lf 4094124061)) (node (lf 999917878962077846) (lf 666607519560531976) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3522833) (lf 738675009203240986) (lf 3522833) (lf 3522833))) (node (node (lf 34636696870927) (lf 8043681222930297585694) (lf 34636696870927) (lf 34636696870927)) (node (lf 117111747289221) (lf 141300800765964) (lf 117111747289221) (lf 117111747289221)) (node (lf 8523603999) (lf 738675003700232204) (lf 8523603999) (lf 8523603999)) (node (lf 3441021) (lf 945846088949710884) (lf 3441021) (lf 3441021)))) (node (node (node (lf 13355901063) (lf 9371765723749927010320) (lf 13355901063) (lf 13355901063)) (node (lf 8560081976655523119240) (lf 8855364991469339918380) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 59928551710789) (lf 88521021685786) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826572574799) (lf 7231871352502177021966) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9346855575561) (lf 7600770212876601507868) (lf 9346855575561) (lf 9346855575561)) (node (lf 1523894) (lf 8043735281518988918842) (lf 1523894) (lf 1523894)) (node (lf 1728595) (lf 1157540566511796298) (lf 1728595) (lf 1728595)) (node (lf 113643749955258445145505848) (lf 693636813906198550) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 84628054252200188107194376) (lf 9371927859933582409756) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4228341807) (lf 88521021857818) (lf 4228341807) (lf 4228341807)) (node (lf 14564368537) (lf 7453223270889304653832) (lf 14564368537) (lf 14564368537)) (node (lf 3506477) (lf 7453376403172240179226) (lf 3506477) (lf 3506477))) (node (node (lf 1318945) (lf 9298239963929923944478) (lf 1318945) (lf 1318945)) (node (lf 127008023060679) (lf 1157509776159227918) (lf 127008023060679) (lf 127008023060679)) (node (lf 1827033) (lf 882796790993436684) (lf 1827033) (lf 1827033)) (node (lf 981891931754414110) (lf 7453376409769309945894) (lf 981891931754414110) (lf 981891931754414110)))) (node (node (node (lf 110510650499205) (lf 7379400274593406222360) (lf 110510650499205) (lf 110510650499205)) (node (lf 90673421238059478307602444) (lf 9150404811357684154414) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 120960038027460) (lf 1157540563961659428) (lf 120960038027460) (lf 120960038027460)) (node (lf 140203773452495) (lf 891790798793261070) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1220629) (lf 7600833263271384809500) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 9150666034429723279432) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510330785989) (lf 141302814310504) (lf 121510330785989) (lf 121510330785989)) (node (lf 139653681987770) (lf 7748515298953851863062) (lf 139653681987770) (lf 139653681987770))) (node (node (lf 49481915809819) (lf 7895981169550786134046) (lf 49481915809819) (lf 49481915809819)) (node (lf 516153) (lf 1157516372826439688) (lf 516153) (lf 516153)) (node (lf 14698569931) (lf 7748542312855034740744) (lf 14698569931) (lf 14698569931)) (node (lf 3457353) (lf 8781695098869074690074) (lf 3457353) (lf 3457353))) (node (node (lf 99517145063557) (lf 7896026211044618059816) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729796874311) (lf 141296774512654) (lf 57729796874311) (lf 57729796874311)) (node (lf 1876163) (lf 108858899480588) (lf 1876163) (lf 1876163)) (node (lf 7526956208386795044880) (lf 7748524331441874059332) (lf 7526956208386795044880) (lf 7526956208386795044880)))) (node (node (node (lf 13624369291) (lf 7895963151853741735960) (lf 13624369291) (lf 13624369291)) (node (lf 97318524477583) (lf 9371909855430677545006) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609439695047) (lf 1157552658723962918) (lf 122609439695047) (lf 122609439695047)) (node (lf 1153054011731804336) (lf 6051225691885624573972) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 810733705035423876) (lf 6863008536317934354460) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12416639129) (lf 9372026965513663807564) (lf 12416639129) (lf 12416639129)) (node (lf 65426781003847) (lf 945830694041518088) (lf 65426781003847) (lf 65426781003847)) (node (lf 1056889) (lf 8781596017478249103382) (lf 1056889) (lf 1056889))) (node (node (lf 33537051025421) (lf 7896026205547059920926) (lf 33537051025421) (lf 33537051025421)) (node (lf 2105505) (lf 141296773742604) (lf 2105505) (lf 2105505)) (node (lf 14832853197) (lf 891790796242665484) (lf 14832853197) (lf 14832853197)) (node (lf 3514795) (lf 8560172045895129923620) (lf 3514795) (lf 3514795))) (node (node (lf 127005875314855) (lf 9150548923247225389096) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107132035269) (lf 1071945231933227028) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 130849803452428) (lf 15503777959) (lf 15503777959)) (node (lf 7379409277394614468624) (lf 7748542346939895201862) (lf 7379409277394614468624) (lf 7379409277394614468624))))) (node (node (node (node (lf 11074183301) (lf 8043555114444149587984) (lf 1071967769908330570) (lf 11074183301)) (node (lf 92919941079177) (lf 8855337969871575646252) (lf 92919941079177) (lf 92919941079177)) (node (lf 129206375243915) (lf 747686059164614682) (lf 129206375243915) (lf 129206375243915)) (node (lf 9150666052579047833768) (lf 693632415188598798) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 113811198713999) (lf 8855401009271242670104) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879702697) (lf 9371900852629469298742) (lf 11879702697) (lf 11879702697)) (node (lf 5436416017) (lf 1157536168196784198) (lf 5436416017) (lf 5436416017)) (node (lf 8121147447) (lf 909808496508747796) (lf 8121147447) (lf 8121147447))) (node (node (lf 819742003801809030) (lf 9298077833243826683932) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 8389107757) (lf 9372062999808240975958) (lf 8389107757) (lf 8389107757)) (node (lf 5973385289) (lf 675614718815289352) (lf 5973385289) (lf 5973385289)) (node (lf 3490073) (lf 7748380193164053757978) (lf 3490073) (lf 3490073))) (node (node (lf 86440483642843358226989070) (lf 9298077834343338311710) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 8412634141899923931268) (lf 141302814277644) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14967070879) (lf 945840589646282764) (lf 14967070879) (lf 14967070879)) (node (lf 3359103) (lf 8781695104366632828964) (lf 3359103) (lf 3359103)))) (node (node (node (lf 22541666230281) (lf 7600959357463881646096) (lf 22541666230281) (lf 22541666230281)) (node (lf 3959808045) (lf 8855401020266358947884) (lf 3959808045) (lf 3959808045)) (node (lf 59928820162629) (lf 88521021767706) (lf 59928820162629) (lf 59928820162629)) (node (lf 69276749652046) (lf 8560036925811680657422) (lf 69276749652046) (lf 69276749652046))) (node (node (lf 44531361898505) (lf 8855148809891132719132) (lf 44531361898505) (lf 44531361898505)) (node (lf 11363464596172608667668) (lf 9298140900131284402234) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 49483795300435) (lf 141300801044554) (lf 49483795300435) (lf 49483795300435)) (node (lf 17114833131) (lf 7748371183765775745046) (lf 17114833131) (lf 17114833131))) (node (node (lf 7969714099905612644488) (lf 6346436652957855711262) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8523341879) (lf 17247862817) (lf 8523341879) (lf 8523341879)) (node (lf 51133398278171) (lf 7231871349203642138632) (lf 51133398278171) (lf 51133398278171)) (node (lf 3359035) (lf 8781541976481743814682) (lf 3359035) (lf 3359035))) (node (node (lf 270353) (lf 6420241649148895789096) (lf 270353) (lf 270353)) (node (lf 118211393151111) (lf 1157516373229092878) (lf 118211393151111) (lf 118211393151111)) (node (lf 1810649) (lf 1044926379994693644) (lf 1810649) (lf 1810649)) (node (lf 1144021519950659638) (lf 7748542329347709157414) (lf 1144021519950659638) (lf 1144021519950659638)))) (node (node (node (lf 92919001391241) (lf 6198817661073102192664) (lf 92919001391241) (lf 92919001391241)) (node (lf 12617908397) (lf 8855337970971087274030) (lf 12617908397) (lf 12617908397)) (node (lf 61028197556295) (lf 141298250907684) (lf 61028197556295) (lf 61028197556295)) (node (lf 9372026984762366017710) (lf 8781559984283183562766) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 46732801187861) (lf 8855211860285916020764) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819292311) (lf 9372062992111659581512) (lf 12819292311) (lf 12819292311)) (node (lf 117112149942421) (lf 141302814392424) (lf 117112149942421) (lf 117112149942421)) (node (lf 14020102025498287898684) (lf 882787998256103446) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 102815008776331) (lf 9371720695450234617886) (lf 102815008776331) (lf 102815008776331)) (node (lf 1564857) (lf 1157533965012746248) (lf 1564857) (lf 1564857)) (node (lf 8191345281055680184474) (lf 8781596009781667708936) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3359055) (lf 1071941381629263898) (lf 3359055) (lf 3359055))) (node (node (lf 1026919682362613892) (lf 8043618178033072422952) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 99135164195684672269221896) (lf 141296774594574) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 128658297356482) (lf 1044946171204288524) (lf 128658297356482) (lf 128658297356482)) (node (lf 5829873768000938803216) (lf 891820486278299716) (lf 5829873768000938803216) (lf 5829873768000938803216)))) (node (node (node (lf 42334217707533) (lf 8855211858086892765208) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403384938639) (lf 9298276001523035996206) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405532717199) (lf 1157555957258895398) (lf 131405532717199) (lf 131405532717199)) (node (lf 974931) (lf 7305649324896429572116) (lf 974931) (lf 974931))) (node (node (lf 954862087519248516) (lf 7379535384781250838556) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 16711622837) (lf 9150548944137946316878) (lf 16711622837) (lf 16711622837)) (node (lf 65427317907479) (lf 74774709633032) (lf 65427317907479) (lf 65427317907479)) (node (lf 2105593) (lf 1044917584841736214) (lf 2105593) (lf 2105593))) (node (node (lf 85837127663781805736280084) (lf 9371765731446508404766) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1663171) (lf 141297310679052) (lf 1663171) (lf 1663171)) (node (lf 16980353237) (lf 1071934784021839884) (lf 16980353237) (lf 16980353237)) (node (lf 3457393) (lf 7453376408669798318116) (lf 3457393) (lf 3457393))) (node (node (lf 1035927981531660455) (lf 9298275998224501112872) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8560262142083443769540) (lf 747686058896179222) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642281) (lf 8781316789903305113614) (lf 66528037642281) (lf 66528037642281)) (node (lf 8043492064049366286352) (lf 909835984299442246) (lf 8043492064049366286352) (lf 8043492064049366286352))))) (node (node (node (node (lf 9597689991) (lf 7527055287578597376016) (lf 1071972167417954386) (lf 9597689991)) (node (lf 101716168335497) (lf 7600977387255553949740) (lf 101716168335497) (lf 101716168335497)) (node (lf 8634004080183119200394) (lf 909815645750247450) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925323) (lf 7231862345302922264590) (lf 1925323) (lf 1925323))) (node (node (lf 113811198697607) (lf 9372080980121890029592) (lf 113811198697607) (lf 113811198697607)) (node (lf 11879686289) (lf 9371927874227233570870) (lf 11879686289) (lf 11879686289)) (node (lf 16174948559) (lf 1157552660871446598) (lf 16174948559) (lf 16174948559)) (node (lf 8523800663) (lf 1044916485330108436) (lf 8523800663) (lf 8523800663))) (node (node (lf 963870386419851398) (lf 7896161312436369653788) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12685107357) (lf 9372026973210245202010) (lf 12685107357) (lf 12685107357)) (node (lf 5973286937) (lf 7453178234893030866952) (lf 5973286937) (lf 5973286937)) (node (lf 3473693) (lf 747682208457998362) (lf 3473693) (lf 3473693))) (node (node (lf 87421577519247) (lf 9371873817837565493278) (lf 87421577519247) (lf 87421577519247)) (node (lf 47834058006599) (lf 141303216979980) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587343) (lf 84670314397708) (lf 17114587343) (lf 17114587343)) (node (lf 878288798419763216) (lf 1071946879187402788) (lf 878288798419763216) (lf 878288798419763216)))) (node (node (node (lf 39584029343753) (lf 9298077826646756917264) (lf 39584029343753) (lf 39584029343753)) (node (lf 475180) (lf 9150666019036560490540) (lf 475180) (lf 475180)) (node (lf 100344827939109294114947084) (lf 882795697723179044) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507192090799) (lf 7305793436785970806798) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 82209907429036952849055752) (lf 6346436651858344083484) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12685058197) (lf 9150503904843137646664) (lf 12685058197) (lf 12685058197)) (node (lf 119860996235458) (lf 141300801126474) (lf 119860996235458) (lf 119860996235458)) (node (lf 16980467899) (lf 738672810179985430) (lf 16980467899) (lf 16980467899))) (node (node (lf 1269787) (lf 7379454321087469649950) (lf 1269787) (lf 1269787)) (node (lf 12819325111) (lf 725157614459142152) (lf 12819325111) (lf 12819325111)) (node (lf 12765570287955624935450) (lf 747672312853348360) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3440961) (lf 909811794372542490) (lf 3440961) (lf 3440961))) (node (node (lf 1319057) (lf 8855211866882985787432) (lf 1319057) (lf 1319057)) (node (lf 8486430125394151096454) (lf 1157533965415399438) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1777873) (lf 891820483057057804) (lf 1777873) (lf 1777873)) (node (lf 1117004870861127756) (lf 909818392113397798) (lf 1117004870861127756) (lf 1117004870861127756)))) (node (node (node (lf 6198790635083801870468) (lf 7600770210677578252312) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288719399) (lf 9298077843139431333934) (lf 3288719399) (lf 3288719399)) (node (lf 100948774286038799349235726) (lf 1157532867514368038) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9372022478413690945710) (lf 8781596013080202592270) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 99516339658901) (lf 7379481341585722294300) (lf 99516339658901) (lf 99516339658901)) (node (lf 8120639543) (lf 8855392030659290234956) (lf 8120639543) (lf 8120639543)) (node (lf 121510330671253) (lf 10805493868) (lf 121510330671253) (lf 121510330671253)) (node (lf 14093889002893308837950) (lf 891795197510860822) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 981871590655615114) (lf 7600842271570151194654) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1548465) (lf 1044923633363648520) (lf 1548465) (lf 1548465)) (node (lf 6241869853) (lf 1044909888260341768) (lf 6241869853) (lf 6241869853)) (node (lf 3359067) (lf 7748380198661611896868) (lf 3359067) (lf 3359067))) (node (node (lf 29689901285415) (lf 8855337967672552390696) (lf 29689901285415) (lf 29689901285415)) (node (lf 119310502125765) (lf 747686058761961492) (lf 119310502125765) (lf 119310502125765)) (node (lf 1876165) (lf 115455969345548) (lf 1876165) (lf 1876165)) (node (lf 7379400270195359711248) (lf 945863681135755332) (lf 7379400270195359711248) (lf 7379400270195359711248)))) (node (node (node (lf 41784394874893) (lf 7379508360984463310872) (lf 41784394874893) (lf 41784394874893)) (node (lf 1071961176731410574) (lf 8043618184630142189620) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 131406606491791) (lf 1157533969039278148) (lf 131406606491791) (lf 131406606491791)) (node (lf 16980418773) (lf 8781388850795878055956) (lf 16980418773) (lf 16980418773))) (node (node (lf 47832447000599) (lf 8043618171436002656284) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094124059) (lf 9298239990318203011150) (lf 4094124059) (lf 4094124059)) (node (lf 122609976631495) (lf 7453124191697502322696) (lf 122609976631495) (lf 122609976631495)) (node (lf 3482023) (lf 6125057707475405668378) (lf 3482023) (lf 3482023))) (node (node (lf 990879889489084564) (lf 7822257243650597011486) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5100863557) (lf 141298250317836) (lf 5100863557) (lf 5100863557)) (node (lf 16980353181) (lf 81371108376588) (lf 16980353181) (lf 16980353181)) (node (lf 3424633) (lf 8781541981979301953572) (lf 3424633) (lf 3424633))) (node (node (lf 1384489) (lf 7600842279266732589100) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443769480) (lf 909815645481811990) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789404873) (lf 7453160223793056235534) (lf 132506789404873) (lf 132506789404873)) (node (lf 6420223621556246741008) (lf 8781695123058330501190) (lf 6420223621556246741008) (lf 6420223621556246741008)))))) (node (node (node (node (node (lf 1597573) (lf 6641602564839673528336) (lf 945866979670638666) (lf 1597573)) (node (lf 57727112241161) (lf 9371729710346070769708) (lf 57727112241161) (lf 57727112241161)) (node (lf 49483258363979) (lf 1157552657650221078) (lf 49483258363979) (lf 49483258363979)) (node (lf 136905372803241) (lf 675618017350172686) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 43433863667727) (lf 9371765728147973521432) (lf 43433863667727) (lf 43433863667727)) (node (lf 7583703087) (lf 9150485880549023481910) (lf 7583703087) (lf 7583703087)) (node (lf 5436465229) (lf 1044942876494856260) (lf 5436465229) (lf 5436465229)) (node (lf 138555109966004) (lf 747678909252026388) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 47282624118807) (lf 7527172387765978988572) (lf 47282624118807) (lf 47282624118807)) (node (lf 1532059) (lf 9298239993616737894484) (lf 1532059) (lf 1532059)) (node (lf 8191327264458147414166) (lf 639585921796259848) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3440913) (lf 8560027925209495666714) (lf 3440913) (lf 3440913))) (node (node (lf 17044242358287) (lf 9297996769550045495326) (lf 17044242358287) (lf 17044242358287)) (node (lf 112713432342661) (lf 108862456250380) (lf 112713432342661) (lf 112713432342661)) (node (lf 6376054815) (lf 1044917583901540364) (lf 6376054815) (lf 6376054815)) (node (lf 3375485) (lf 8781559996377811468324) (lf 3375485) (lf 3375485)))) (node (node (node (lf 11208351879) (lf 7379508356586416799760) (lf 1071984262582747240) (lf 11208351879)) (node (lf 128105521160329) (lf 9298077842039919706156) (lf 128105521160329) (lf 128105521160329)) (node (lf 59928820162635) (lf 1157540563290570778) (lf 59928820162635) (lf 59928820162635)) (node (lf 61579966644268) (lf 738668411462385678) (lf 61579966644268) (lf 61579966644268))) (node (node (lf 7600842271574581174406) (lf 6862900449926877265948) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12483739828) (lf 8043699252721969889338) (lf 12483739828) (lf 12483739828)) (node (lf 16174948553) (lf 108862456643654) (lf 16174948553) (lf 16174948553)) (node (lf 13872528070710259417176) (lf 7453178242589612261398) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 48932092846101) (lf 8855419025868775440412) (lf 48932092846101) (lf 48932092846101)) (node (lf 16980091053) (lf 10805583884) (lf 16980091053) (lf 16980091053)) (node (lf 14564384921) (lf 693629117324804104) (lf 14564384921) (lf 14564384921)) (node (lf 3424553) (lf 882790196608270362) (lf 3424553) (lf 3424553))) (node (node (lf 8191210140627843104918) (lf 9150566932148176764958) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 118211393167559) (lf 725162012908371982) (lf 118211393167559) (lf 118211393167559)) (node (lf 729121) (lf 90167201529868) (lf 729121) (lf 729121)) (node (lf 878297595452440606) (lf 882796793678037030) (lf 878297595452440606) (lf 878297595452440606)))) (node (node (node (lf 110512261111943) (lf 5829873772398985314328) (lf 110512261111943) (lf 110512261111943)) (node (lf 7315234853) (lf 9372080991117006307372) (lf 7315234853) (lf 7315234853)) (node (lf 990906280989769924) (lf 945846087204503585) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 140203773485263) (lf 7453376396575170412558) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 936845490254913678) (lf 6420241642551826022428) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 12148056213) (lf 8855401035659521736776) (lf 12148056213) (lf 12148056213)) (node (lf 12544200349672429617172) (lf 1157555960211685458) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 139654890078394) (lf 8781397859094644441110) (lf 139654890078394) (lf 139654890078394))) (node (node (lf 31887850700827) (lf 6862963501421172195358) (lf 31887850700827) (lf 31887850700827)) (node (lf 12819292319) (lf 738678858701897736) (lf 12819292319) (lf 12819292319)) (node (lf 122610245066955) (lf 8781532959386884407304) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375433) (lf 8781596019677272358938) (lf 3375433) (lf 3375433))) (node (node (lf 3490021413) (lf 8855220874082240544808) (lf 3490021413) (lf 3490021413)) (node (lf 48933166964805) (lf 1044923633766301710) (lf 48933166964805) (lf 48933166964805)) (node (lf 9445732885817342951584) (lf 909835981346619404) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 6346364587667236257808) (lf 1071947978162143270) (lf 6346364587667236257808) (lf 6346364587667236257808)))) (node (node (node (lf 7379454317793767399556) (lf 6346436649659320827928) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 7449468943) (lf 9371873826633658515502) (lf 7449468943) (lf 7449468943)) (node (lf 131405666967751) (lf 945847192018108454) (lf 131405666967751) (lf 131405666967751)) (node (lf 111225898279994892218925104) (lf 78073245302798) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 117108525670533) (lf 9371729701549977747484) (lf 117108525670533) (lf 117108525670533)) (node (lf 8120639513) (lf 9298140910026889052236) (lf 8120639513) (lf 8120639513)) (node (lf 65426915254295) (lf 675614712372756488) (lf 65426915254295) (lf 65426915254295)) (node (lf 2105473) (lf 909809596020375574) (lf 2105473) (lf 2105473))) (node (node (lf 15944730714125) (lf 6862999530218191224862) (lf 15944730714125) (lf 15944730714125)) (node (lf 2105529) (lf 88519813808136) (lf 2105529) (lf 2105529)) (node (lf 6241755165) (lf 738668406630367244) (lf 6241755165) (lf 6241755165)) (node (lf 3440993) (lf 7305793448880598712356) (lf 3440993) (lf 3440993))) (node (node (lf 96218610196615) (lf 8855364989270316662824) (lf 96218610196615) (lf 96218610196615)) (node (lf 128107668906183) (lf 1157540562887917588) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257831) (lf 127551268519948) (lf 15638257831) (lf 15638257831)) (node (lf 9371648630159615164432) (lf 1071964470836559940) (lf 9371648630159615164432) (lf 9371648630159615164432))))) (node (node (node (node (lf 10000343173) (lf 7600833256674315042832) (lf 1044946172144058442) (lf 10000343173)) (node (lf 89464347826477860678565896) (lf 7527109346167288709164) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 120410416455883) (lf 1157555956185153558) (lf 120410416455883) (lf 120410416455883)) (node (lf 9150666052579048063144) (lf 7453178238191565750286) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 96216999387275) (lf 7896107267041817853976) (lf 96216999387275) (lf 96216999387275)) (node (lf 7583703081) (lf 9371864823832450269238) (lf 7583703081) (lf 7583703081)) (node (lf 7583965261) (lf 1157555959272161348) (lf 7583965261) (lf 7583965261)) (node (lf 1135043460841767092) (lf 8781532965983954173972) (lf 1135043460841767092) (lf 1135043460841767092))) (node (node (lf 118209782161559) (lf 7822338307344378200092) (lf 118209782161559) (lf 118209782161559)) (node (lf 8389107771) (lf 9298239994716249522262) (lf 8389107771) (lf 8389107771)) (node (lf 999917328870719638) (lf 7453160220494521352200) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3408153) (lf 7231871359099246788634) (lf 3408153) (lf 3408153))) (node (node (lf 52228882915343) (lf 7600977379558972555294) (lf 52228882915343) (lf 52228882915343)) (node (lf 125907840311429) (lf 115459526115340) (lf 125907840311429) (lf 125907840311429)) (node (lf 14967070935) (lf 747682203089190924) (lf 14967070935) (lf 14967070935)) (node (lf 3473789) (lf 8781596025174830497828) (lf 3473789) (lf 3473789)))) (node (node (node (lf 13356032135) (lf 7379535378184181071888) (lf 13356032135) (lf 13356032135)) (node (lf 8560118005452542083208) (lf 9298086849239174463532) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 42336231399437) (lf 141297579819034) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574767) (lf 7305658328797149446158) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 26939175854093) (lf 7822131141761518780444) (lf 26939175854093) (lf 26939175854093)) (node (lf 1482805) (lf 9371909862027747311674) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 1044946175029739594) (lf 5839167571) (lf 5839167571)) (node (lf 13872528070709319761976) (lf 7231862349700968775702) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 84122774184073) (lf 9372026939125384740892) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228341791) (lf 91270270689318) (lf 4228341791) (lf 4228341791)) (node (lf 14564270233) (lf 7748371176069194350600) (lf 14564270233) (lf 14564270233)) (node (lf 3359023) (lf 7748524308352129875994) (lf 3359023) (lf 3359023))) (node (node (lf 270367) (lf 9372026940224896368670) (lf 270367) (lf 270367)) (node (lf 118210990497927) (lf 738678859104550926) (lf 118210990497927) (lf 118210990497927)) (node (lf 1827025) (lf 891803990382395404) (lf 1827025) (lf 1827025)) (node (lf 1080971123556745246) (lf 8560181054193896308774) (lf 1080971123556745246) (lf 1080971123556745246)))) (node (node (node (lf 92919001325701) (lf 7526974227183351070744) (lf 92919001325701) (lf 92919001325701)) (node (lf 103365905588388) (lf 9371765740242601426990) (lf 103365905588388) (lf 103365905588388)) (node (lf 120960239378628) (lf 1044925284308811812) (lf 120960239378628) (lf 120960239378628)) (node (lf 140203773452463) (lf 8781541969884674048014) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 29139004497941) (lf 7822194192156302082076) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416639143) (lf 9298239987019668127816) (lf 12416639143) (lf 12416639143)) (node (lf 14832804051) (lf 1071984265468428392) (lf 14832804051) (lf 14832804051)) (node (lf 2072701) (lf 8560172038198548529174) (lf 2072701) (lf 2072701))) (node (node (lf 102814874558603) (lf 8043555122140730982430) (lf 102814874558603) (lf 102814874558603)) (node (lf 516145) (lf 882794046778015752) (lf 516145) (lf 516145)) (node (lf 120410684874907) (lf 909801898767892488) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490121) (lf 1044919783864991770) (lf 3490121) (lf 3490121))) (node (node (lf 810742502202318980) (lf 8855256902879259574312) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 57729259986953) (lf 1071945231530573838) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925351) (lf 1071965570347876364) (lf 1925351) (lf 1925351)) (node (lf 7600743184681767469072) (lf 8560181070686570725444) (lf 7600743184681767469072) (lf 7600743184681767469072)))) (node (node (node (lf 111061010333835) (lf 7379472332187444281368) (lf 111061010333835) (lf 111061010333835)) (node (lf 131403519221927) (lf 9150666020136072118318) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405532717255) (lf 91270270517286) (lf 131405532717255) (lf 131405532717255)) (node (lf 1153054011731607728) (lf 7453178241490100633620) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 954848893111279748) (lf 7379517370382741323804) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 16711622839) (lf 9298276018015710412876) (lf 16711622839) (lf 16711622839)) (node (lf 47834326425623) (lf 1044909887320064008) (lf 47834326425623) (lf 47834326425623)) (node (lf 1056881) (lf 945838393039405078) (lf 1056881) (lf 1056881))) (node (node (lf 51129237069837) (lf 8043600158137004769310) (lf 51129237069837) (lf 51129237069837)) (node (lf 9445588753034933305504) (lf 88520618311692) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16980353243) (lf 945833992576417804) (lf 16980353243) (lf 16980353243)) (node (lf 3539297) (lf 882795694166409252) (lf 3539297) (lf 3539297))) (node (node (lf 127004935774343) (lf 9150666016837537234984) (lf 127004935774343) (lf 127004935774343)) (node (lf 128106595131529) (lf 88520619114516) (lf 128106595131529) (lf 128106595131529)) (node (lf 1071984270166769830) (lf 7231790287708884205582) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 7526983229984559317008) (lf 8560199086184591867974) (lf 7526983229984559317008) (lf 7526983229984559317008))))) (node (node (node (node (lf 13221666949) (lf 8855211853688846254096) (lf 1044950569519480914) (lf 13221666949)) (node (lf 128104447402149) (lf 9150485875051465343020) (lf 128104447402149) (lf 128104447402149)) (node (lf 120410416439435) (lf 1157516374034399258) (lf 120410416439435) (lf 120410416439435)) (node (lf 9150666052578913616040) (lf 8781343811501069385742) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 113810124955787) (lf 9371909843336049639448) (lf 113810124955787) (lf 113810124955787)) (node (lf 11879702673) (lf 8855401025763917086774) (lf 11879702673) (lf 11879702673)) (node (lf 7583965201) (lf 945864784204152902) (lf 7583965201) (lf 7583965201)) (node (lf 69827109511255) (lf 8560235087493820203028) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 963857191877664902) (lf 8043708243428550230044) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 8389107741) (lf 9372081014206750490710) (lf 8389107741) (lf 8389107741)) (node (lf 8120901717) (lf 6051225685288554807304) (lf 8120901717) (lf 8120901717)) (node (lf 3522841) (lf 8560036932408750424090) (lf 3522841) (lf 3522841))) (node (node (lf 86441664234464075638292494) (lf 7896134291938117009438) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 8412670170696942895236) (lf 10805411852) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14967038159) (lf 1044919782924828684) (lf 14967038159) (lf 14967038159)) (node (lf 3383707) (lf 1044925281423130660) (lf 3383707) (lf 3383707)))) (node (node (node (lf 40133852274697) (lf 7600977371862391160848) (lf 40133852274697) (lf 40133852274697)) (node (lf 3892690988) (lf 8855419034664868462636) (lf 3892690988) (lf 3892690988)) (node (lf 44535388872717) (lf 141297579900954) (lf 44535388872717) (lf 44535388872717)) (node (lf 69276749652014) (lf 747675610717143054) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 82209907356971112272592904) (lf 9150296715071022415900) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12416622757) (lf 9371927876426256826426) (lf 12416622757) (lf 12416622757)) (node (lf 120410953392339) (lf 1071967772794011722) (lf 120410953392339) (lf 120410953392339)) (node (lf 17114833115) (lf 8560027923010472411158) (lf 17114833115) (lf 17114833115))) (node (node (lf 7969822190145161576596) (lf 6420223629252828135454) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4228243487) (lf 17247944737) (lf 4228243487) (lf 4228243487)) (node (lf 51133398212635) (lf 7453232278088559411208) (lf 51133398212635) (lf 51133398212635)) (node (lf 3391803) (lf 891797396534116378) (lf 3391803) (lf 3391803))) (node (node (lf 1319071) (lf 7379472340983537303592) (lf 1319071) (lf 1319071)) (node (lf 127008023044231) (lf 882794047180668942) (lf 127008023044231) (lf 127008023044231)) (node (lf 1810641) (lf 91266713174028) (lf 1810641) (lf 1810641)) (node (lf 963877535123947578) (lf 8560199068592405823526) (lf 963877535123947578) (lf 963877535123947578)))) (node (node (node (lf 110511187435657) (lf 6420178589958019465240) (lf 110511187435657) (lf 110511187435657)) (node (lf 12617883812) (lf 9150485876150976970798) (lf 12617883812) (lf 12617883812)) (node (lf 43435743043599) (lf 1071946882073083940) (lf 43435743043599) (lf 43435743043599)) (node (lf 8855513644349823500462) (lf 909805197973864462) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 28589181566997) (lf 9297933718055750565916) (lf 28589181566997) (lf 28589181566997)) (node (lf 12282290327) (lf 9372081006510169096264) (lf 12282290327) (lf 12282290327)) (node (lf 14295916693) (lf 130849266565153) (lf 14295916693) (lf 14295916693)) (node (lf 2072797) (lf 7453376400973216923670) (lf 2072797) (lf 2072797))) (node (node (lf 120407194820747) (lf 6715398556030482104350) (lf 120407194820747) (lf 120407194820747)) (node (lf 1564849) (lf 909815644542287880) (lf 1564849) (lf 1564849)) (node (lf 6241869909) (lf 945830696458010632) (lf 6241869909) (lf 6241869909)) (node (lf 3391829) (lf 7231871364596804927524) (lf 3391829) (lf 3391829))) (node (node (lf 1026919682631049348) (lf 7527172394363048755240) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 99135754527527676485877768) (lf 725162013311025172) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908965) (lf 111057922768908) (lf 1908965) (lf 1908965)) (node (lf 6346382602065745772560) (lf 909834884116725828) (lf 6346382602065745772560) (lf 6346382602065745772560)))) (node (node (node (lf 42334217805837) (lf 7379481339386699038744) (lf 42334217805837) (lf 42334217805837)) (node (lf 855780697969049742) (lf 9372062977818008420398) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 131406606491847) (lf 91270270599206) (lf 131406606491847) (lf 131406606491847)) (node (lf 16980582613) (lf 7453223277486374420500) (lf 16980582613) (lf 16980582613))) (node (node (lf 1237015) (lf 7527109337371195686940) (lf 1237015) (lf 1237015)) (node (lf 12416524441) (lf 9298122896727891165262) (lf 12416524441) (lf 12416524441)) (node (lf 65426780905495) (lf 6051171642093026263048) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105585) (lf 1071939182069121046) (lf 2105585) (lf 2105585))) (node (node (lf 85837127663781805736280076) (lf 7379535385880762466334) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1728707) (lf 88521021014028) (lf 1728707) (lf 1728707)) (node (lf 14832803997) (lf 78073244532748) (lf 14832803997) (lf 14832803997)) (node (lf 3482023) (lf 7748524313849688014884) (lf 3482023) (lf 3482023))) (node (node (lf 1035923583082487942) (lf 9372062974519473537064) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7969930299079227113608) (lf 882794047717539862) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129453998121) (lf 666610818095415310) (lf 62129453998121) (lf 62129453998121)) (node (lf 8855148803294062952464) (lf 8560235114981610897478) (lf 8855148803294062952464) (lf 8855148803294062952464))))) (node (node (node (node (lf 10134560903) (lf 7600842263873569800208) (lf 115456640647250) (lf 10134560903)) (node (lf 128104447402121) (lf 7896125292435443646508) (lf 128104447402121) (lf 128104447402121)) (node (lf 8634058123378647646346) (lf 1157536165243994138) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 68727060930637) (lf 7305649321597894688782) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 6420178585566483398790) (lf 6198817663272125448220) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11879653521) (lf 9150666024534118629430) (lf 11879653521) (lf 11879653521)) (node (lf 14027448465) (lf 108862456561734) (lf 14027448465) (lf 14027448465)) (node (lf 8523800631) (lf 81371780186132) (lf 8523800631) (lf 8523800631))) (node (node (lf 1253401) (lf 8043735265026314502172) (lf 1253401) (lf 1253401)) (node (lf 16980091067) (lf 9298276037806919712880) (lf 16980091067) (lf 16980091067)) (node (lf 8120901657) (lf 7748326140072920563720) (lf 8120901657) (lf 8120901657)) (node (lf 3490077) (lf 7305793443383040573466) (lf 3490077) (lf 3490077))) (node (node (lf 122606218076303) (lf 8043735266125826129950) (lf 122606218076303) (lf 122606218076303)) (node (lf 47284235075655) (lf 10805493772) (lf 47284235075655) (lf 47284235075655)) (node (lf 778329) (lf 882795691481792524) (lf 778329) (lf 778329)) (node (lf 963877532305375248) (lf 7305793449980110340134) (lf 963877532305375248) (lf 963877532305375248)))) (node (node (node (lf 39585103085577) (lf 7896134284241535614992) (lf 39585103085577) (lf 39585103085577)) (node (lf 475182) (lf 9298239971626505338924) (lf 475182) (lf 475182)) (node (lf 100344827939109294114897932) (lf 891802896977936420) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203907735783) (lf 7748515294555805351950) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 114908697059465) (lf 6862945485923151052828) (lf 114908697059465) (lf 114908697059465)) (node (lf 1548469) (lf 9298077857433082495048) (lf 1548469) (lf 1548469)) (node (lf 119861130453186) (lf 1044950573076250706) (lf 119861130453186) (lf 119861130453186)) (node (lf 16980336827) (lf 7231871356900223533078) (lf 16980336827) (lf 16980336827))) (node (node (lf 32437673631771) (lf 7600815249972386922526) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325103) (lf 1157503178686709768) (lf 12819325103) (lf 12819325103)) (node (lf 121510733439179) (lf 7453367386077380771848) (lf 121510733439179) (lf 121510733439179)) (node (lf 3473729) (lf 8781559990880253329434) (lf 3473729) (lf 3473729))) (node (node (lf 1351717) (lf 9297933724652820332584) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 909815644944941070) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2105561) (lf 945863679390810124) (lf 2105561) (lf 2105561)) (node (lf 1080981571400237142) (lf 945847188461338662) (lf 1080981571400237142) (lf 1080981571400237142)))) (node (node (node (lf 7379382255801213173892) (lf 7895918115857467949080) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4228243495) (lf 7896134300734210031662) (lf 4228243495) (lf 4228243495)) (node (lf 100949364644900102929432590) (lf 891803996489564198) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856946281) (lf 945833994992893966) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117108525703317) (lf 7527055294175667142684) (lf 117108525703317) (lf 117108525703317)) (node (lf 3825639449) (lf 9298113888429124780108) (lf 3825639449) (lf 3825639449)) (node (lf 14295802005) (lf 17247944812) (lf 14295802005) (lf 14295802005)) (node (lf 14093889002892771967038) (lf 7748542320551616135190) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 981886983952629915) (lf 7895990176750040891422) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1548449) (lf 1157552656710696968) (lf 1548449) (lf 1548449)) (node (lf 6241820749) (lf 1071931485487726600) (lf 6241820749) (lf 6241820749)) (node (lf 3391835) (lf 8560036937906308562980) (lf 3391835) (lf 3391835))) (node (node (lf 3087335463) (lf 9298059825442386935848) (lf 3087335463) (lf 3087335463)) (node (lf 128106595147973) (lf 882794047583322132) (lf 128106595147973) (lf 128106595147973)) (node (lf 1876133) (lf 1071972167417741324) (lf 1876133) (lf 1876133)) (node (lf 7600761199080276983824) (lf 8781596042767016542276) (lf 7600761199080276983824) (lf 7600761199080276983824)))) (node (node (node (lf 1171471) (lf 7379517368183718068248) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715618958) (lf 9372026952319524274228) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781650092566125297862) (lf 909834887673495620) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980418741) (lf 738671710668357652) (lf 16980418741) (lf 16980418741))) (node (node (lf 47832447049751) (lf 8855274910680699322396) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228341787) (lf 9372026966613175435342) (lf 4228341787) (lf 4228341787)) (node (lf 122609976631447) (lf 7748272096877392019464) (lf 122609976631447) (lf 122609976631447)) (node (lf 3514795) (lf 7231862351899992031258) (lf 3514795) (lf 3514795))) (node (node (lf 8117414157133615939732) (lf 7896044219945569435678) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5637734469) (lf 91270269943820) (lf 5637734469) (lf 5637734469)) (node (lf 6376087639) (lf 738672804676943884) (lf 6376087639) (lf 6376087639)) (node (lf 3449251) (lf 891802894092255268) (lf 3449251) (lf 3449251))) (node (node (lf 26940786663461) (lf 8043564137036567134252) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262142083443753096) (lf 1157536164975558678) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108608430249) (lf 7748308128972945932302) (lf 128108608430249) (lf 128108608430249)) (node (lf 7379454313390888255504) (lf 1071965570348187718) (lf 7379454313390888255504) (lf 7379454313390888255504)))))) (node (node (node (node (node (lf 1138823) (lf 6862963493724590800912) (lf 8781596046065551425610) (lf 1138823)) (node (lf 31338833158153) (lf 7379508371979579588652) (lf 31338833158153) (lf 31338833158153)) (node (lf 5235114059) (lf 88520753250326) (lf 5235114059) (lf 5235114059)) (node (lf 132506789159081) (lf 6051225688587089690638) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 25290780835855) (lf 7379535382582227583000) (lf 25290780835855) (lf 25290780835855)) (node (lf 3288702993) (lf 9371846809433940754486) (lf 3288702993) (lf 3288702993)) (node (lf 5436465225) (lf 1157552660737228868) (lf 5436465225) (lf 5436465225)) (node (lf 138555109834932) (lf 747678909923115028) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 100615985504407) (lf 8043681221830785957916) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094124085) (lf 9372026969911710318676) (lf 4094124085) (lf 4094124085)) (node (lf 999917878962176150) (lf 7748299118475156291592) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3457297) (lf 738675008532152346) (lf 3457297) (lf 3457297))) (node (node (lf 34636696870935) (lf 9371783745845017919518) (lf 34636696870935) (lf 34636696870935)) (node (lf 117111478853765) (lf 141300532297740) (lf 117111478853765) (lf 117111478853765)) (node (lf 8523604047) (lf 82470620020748) (lf 8523604047) (lf 8523604047)) (node (lf 3391869) (lf 909817292601770020) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13355835527) (lf 7379517363785671557136) (lf 130849803452524) (lf 13355835527)) (node (lf 6789194545579406164104) (lf 9371864818334892130348) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 44535388921869) (lf 1044923634571608090) (lf 44535388921869) (lf 44535388921869)) (node (lf 68177036410924) (lf 8781388847497343172622) (lf 68177036410924) (lf 68177036410924))) (node (node (lf 7600842271574514024582) (lf 7379409283991684235292) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1491124) (lf 8855355991966666555450) (lf 1491124) (lf 1491124)) (node (lf 14027399313) (lf 141300532691014) (lf 14027399313) (lf 14027399313)) (node (lf 13872528070710259417144) (lf 7748326147769501958166) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 84628054252200188107210772) (lf 9150566931048665137180) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16980091037) (lf 88520216551438) (lf 16980091037) (lf 16980091037)) (node (lf 14564368585) (lf 7231862342004387381256) (lf 14564368585) (lf 14564368585)) (node (lf 3457321) (lf 8781532969282489057306) (lf 3457321) (lf 3457321))) (node (node (lf 8191210140627843104910) (lf 9298140884738121613342) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 127007486189767) (lf 1157507577135939598) (lf 127007486189767) (lf 127007486189767)) (node (lf 106390194915959185433296928) (lf 1071946878649925644) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 878304192522305566) (lf 8781532975879558823974) (lf 878304192522305566) (lf 878304192522305566)))) (node (node (node (lf 84122371432581) (lf 6346382606463792283672) (lf 84122371432581) (lf 84122371432581)) (node (lf 7315234829) (lf 7896026214343152943150) (lf 7315234829) (lf 7315234829)) (node (lf 114362968260804) (lf 945846092506480676) (lf 114362968260804) (lf 114362968260804)) (node (lf 140203773485231) (lf 7748524301755060109326) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7674638256168252850312) (lf 7379472334386467536924) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1499191) (lf 9150548940839411433544) (lf 1499191) (lf 1499191)) (node (lf 119311307530437) (lf 115459526410322) (lf 119311307530437) (lf 119311307530437)) (node (lf 139654889947322) (lf 747680009434742806) (lf 139654889947322) (lf 139654889947322))) (node (node (lf 49480036745243) (lf 7527046288075924013086) (lf 49480036745243) (lf 49480036745243)) (node (lf 17114325175) (lf 1157515273314795528) (lf 17114325175) (lf 17114325175)) (node (lf 14967070931) (lf 882780301674709000) (lf 14967070931) (lf 14967070931)) (node (lf 3408201) (lf 945840592062660634) (lf 3408201) (lf 3408201))) (node (node (lf 99517413531813) (lf 9150368779262130241576) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259987013) (lf 1157552657113350158) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892581) (lf 945864778902454284) (lf 1892581) (lf 1892581)) (node (lf 6420151563962208682000) (lf 91267384836134) (lf 6420151563962208682000) (lf 6420151563962208682000)))) (node (node (node (lf 10403045515) (lf 6715371531134182948888) (lf 10403045515) (lf 10403045515)) (node (lf 61026049777679) (lf 8855401021365870575662) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858267791) (lf 1157540564095877158) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192074449) (lf 1071934784559497230) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 117110136348821) (lf 6862999529118679597084) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416639157) (lf 9150666036628746534988) (lf 12416639157) (lf 12416639157)) (node (lf 65427317907539) (lf 693629111150673928) (lf 65427317907539) (lf 65427317907539)) (node (lf 1056895) (lf 8560235088593331830806) (lf 1056895) (lf 1056895))) (node (node (lf 33537051025429) (lf 8043591150937750011934) (lf 33537051025429) (lf 33537051025429)) (node (lf 1450145) (lf 141296371941384) (lf 1450145) (lf 1450145)) (node (lf 8389369885) (lf 747675606019325964) (lf 8389369885) (lf 8389369885)) (node (lf 3473761) (lf 7453367401470543560740) (lf 3473761) (lf 3473761))) (node (node (lf 127005338443943) (lf 9150512894450206359592) (lf 127005338443943) (lf 127005338443943)) (node (lf 119310502125705) (lf 1157552657516003348) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911047) (lf 130849266565132) (lf 16040911047) (lf 16040911047)) (node (lf 6346391609265000529936) (lf 107760059252804) (lf 6346391609265000529936) (lf 6346391609265000529936))))) (node (node (node (node (lf 11074084997) (lf 7822194185559232315408) (lf 1071967769371443274) (lf 11074084997)) (node (lf 97318121824421) (lf 8043618180232095678508) (lf 97318121824421) (lf 97318121824421)) (node (lf 113813212455051) (lf 88520753332246) (lf 113813212455051) (lf 113813212455051)) (node (lf 8855486620552901755048) (lf 7748326143371455447054) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 113809185431691) (lf 8043681219631762702360) (lf 113809185431691) (lf 113809185431691)) (node (lf 7583703057) (lf 7896134305132256542774) (lf 7583703057) (lf 7583703057)) (node (lf 5436448785) (lf 141300398473284) (lf 5436448785) (lf 5436448785)) (node (lf 8523817079) (lf 882786898744475668) (lf 8523817079) (lf 8523817079))) (node (node (lf 100615985488007) (lf 8043699236229295472668) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094074909) (lf 9372026971011221946454) (lf 4094074909) (lf 4094074909)) (node (lf 1777753) (lf 7748308125674411048968) (lf 1777753) (lf 1777753)) (node (lf 3424537) (lf 7305658335394219212826) (lf 3424537) (lf 3424537))) (node (node (lf 52231030431771) (lf 8043699237328807100446) (lf 52231030431771) (lf 52231030431771)) (node (lf 8412670172896167502018) (lf 141301337702412) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14967070927) (lf 882790193923571724) (lf 14967070927) (lf 14967070927)) (node (lf 3506557) (lf 945846089620799524) (lf 3506557) (lf 3506557)))) (node (node (node (lf 7305658333200028598407) (lf 8043618164838932889616) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8560118009301034123400) (lf 9371873825534146887724) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 51132458688525) (lf 1071945232335880218) (lf 51132458688525) (lf 51132458688525)) (node (lf 62129856700463) (lf 7453232281387094294542) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 44531361898509) (lf 7895918118056491204636) (lf 44531361898509) (lf 44531361898509)) (node (lf 31339638464533) (lf 8855419042361449857082) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107603027) (lf 1157552661139882058) (lf 6107603027) (lf 6107603027)) (node (lf 16712016057) (lf 7305649325995941199894) (lf 16712016057) (lf 16712016057))) (node (node (lf 119307280507017) (lf 9372062967922403770396) (lf 119307280507017) (lf 119307280507017)) (node (lf 8523341883) (lf 108862456733766) (lf 8523341883) (lf 8523341883)) (node (lf 16711884953) (lf 8781388844198808289288) (lf 16711884953) (lf 16711884953)) (node (lf 3506479) (lf 8560181047596826542106) (lf 3506479) (lf 3506479))) (node (node (lf 270365) (lf 9372062969021915398174) (lf 270365) (lf 270365)) (node (lf 127007083520135) (lf 1157515273717448718) (lf 127007083520135) (lf 127007083520135)) (node (lf 2105567) (lf 909818389160312844) (lf 2105567) (lf 2105567)) (node (lf 963877534184423468) (lf 891803992932794406) (lf 963877534184423468) (lf 963877534184423468)))) (node (node (node (lf 110511187370117) (lf 7822122132363240767512) (lf 110511187370117) (lf 110511187370117)) (node (lf 103365905588388) (lf 8043618181331607306286) (lf 103365905588388) (lf 103365905588388)) (node (lf 1695823) (lf 1157552658589745188) (lf 1695823) (lf 1695823)) (node (lf 140203773255855) (lf 891790799464349710) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 46731190542357) (lf 7895981168451274506268) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639127) (lf 9372026963314640552008) (lf 12416639127) (lf 12416639127)) (node (lf 121510330785941) (lf 1157555961688080488) (lf 121510330785941) (lf 121510330785941)) (node (lf 1711438235534458972) (lf 882787997585014806) (lf 1711438235534458972) (lf 1711438235534458972))) (node (node (lf 120407060603019) (lf 8855211861385427648542) (lf 120407060603019) (lf 120407060603019)) (node (lf 466993) (lf 1157532865501102088) (lf 466993) (lf 466993)) (node (lf 14698569883) (lf 909801899438981128) (lf 14698569883) (lf 14698569883)) (node (lf 3391821) (lf 1071941381092376602) (lf 3391821) (lf 3391821))) (node (node (lf 1026919682631073957) (lf 9150404808059149271080) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 57729259970569) (lf 1157555955648282638) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892547) (lf 108859570569228) (lf 1892547) (lf 1892547)) (node (lf 7895891089861657165840) (lf 891820485607211076) (lf 7895891089861657165840) (lf 7895891089861657165840)))) (node (node (node (lf 24740957921293) (lf 7527046284777389129752) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403519221903) (lf 9298239972726016966702) (lf 131403519221903) (lf 131403519221903)) (node (lf 113813078204559) (lf 141298385125414) (lf 113813078204559) (lf 113813078204559)) (node (lf 9445818464106941382832) (lf 693635713723482132) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 954862087519273109) (lf 8043600157037493141532) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12416622761) (lf 9372081008709192351820) (lf 12416622761) (lf 12416622761)) (node (lf 65426781003799) (lf 74774038544392) (lf 65426781003799) (lf 65426781003799)) (node (lf 2105599) (lf 1044917584170647574) (lf 2105599) (lf 2105599))) (node (node (lf 51129237020685) (lf 8855256897381701435422) (lf 51129237020685) (lf 51129237020685)) (node (lf 1614019) (lf 141297176444940) (lf 1614019) (lf 1614019)) (node (lf 14832853149) (lf 1044913185854963724) (lf 14832853149) (lf 14832853149)) (node (lf 3408241) (lf 8781532974780047196196) (lf 3408241) (lf 3408241))) (node (node (lf 127005875364007) (lf 9298239969427482083368) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107132035209) (lf 725164212468531222) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 7453151216593801478158) (lf 1908841) (lf 1908841)) (node (lf 7600770206279531741200) (lf 909835983628353606) (lf 7600770206279531741200) (lf 7600770206279531741200))))) (node (node (node (node (lf 13221798021) (lf 9371720687753653223440) (lf 8781695129655400267858) (lf 13221798021)) (node (lf 97318121824393) (lf 9298059827641410191404) (lf 97318121824393) (lf 97318121824393)) (node (lf 8634058124478226456770) (lf 882794047985975322) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1958123) (lf 693632415859687438) (lf 1958123) (lf 1958123))) (node (node (lf 113811198697611) (lf 9372026936926361485336) (lf 113811198697611) (lf 113811198697611)) (node (lf 16174686383) (lf 9150548930943806783542) (lf 16174686383) (lf 16174686383)) (node (lf 14027448525) (lf 1157540566243360838) (lf 14027448525) (lf 14027448525)) (node (lf 69827109511223) (lf 945837292856688660) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 963870386419859607) (lf 8855364982673246896156) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12685107381) (lf 9150666044325327929434) (lf 12685107381) (lf 12685107381)) (node (lf 5973385241) (lf 6125012661583527231496) (lf 5973385241) (lf 5973385241)) (node (lf 3391773) (lf 747682207786909722) (lf 3391773) (lf 3391773))) (node (node (lf 86441664369572614550798358) (lf 8043708244528061857822) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8412670172895966150788) (lf 17247862796) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17114587351) (lf 84669643309068) (lf 17114587351) (lf 17114587351)) (node (lf 3506559) (lf 1071946878650515492) (lf 3506559) (lf 3506559)))) (node (node (node (lf 40134926016521) (lf 7822338300747308433424) (lf 40134926016521) (lf 40134926016521)) (node (lf 3892690988) (lf 9298140892434703007788) (lf 3892690988) (lf 3892690988)) (node (lf 59929625468997) (lf 747687708901818404) (lf 59929625468997) (lf 59929625468997)) (node (lf 61580100878382) (lf 8781397854696597929998) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 82209907429036952849072140) (lf 9297870667660967264284) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1515701) (lf 9372026955618059157562) (lf 1515701) (lf 1515701)) (node (lf 981902380739748034) (lf 1157555959674814538) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 17114833083) (lf 738672809508896790) (lf 17114833083) (lf 17114833083))) (node (node (lf 7969822190145161576584) (lf 6715371534432717832222) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8523341871) (lf 88519812939784) (lf 8523341871) (lf 8523341871)) (node (lf 52232909840411) (lf 7748380183268449107976) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375425) (lf 7748542322750639390746) (lf 3375425) (lf 3375425))) (node (node (lf 1319069) (lf 7527046293573482151976) (lf 1319069) (lf 1319069)) (node (lf 8486466157489772093634) (lf 1157532865903755278) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 2105565) (lf 1071947978161569804) (lf 2105565) (lf 2105565)) (node (lf 981891933633462330) (lf 909818391442309158) (lf 981891933633462330) (lf 981891933633462330)))) (node (node (node (lf 110512261177481) (lf 6862900447727854010392) (lf 110512261177481) (lf 110512261177481)) (node (lf 103365905588388) (lf 7896125293534955274286) (lf 103365905588388) (lf 103365905588388)) (node (lf 61028197556239) (lf 1157555957124677668) (lf 61028197556239) (lf 61028197556239)) (node (lf 9372026984762365821102) (lf 8560235084195285319694) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 46182978224149) (lf 9371720694350722990108) (lf 46182978224149) (lf 46182978224149)) (node (lf 105015642742935) (lf 8855365009061525962828) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564368581) (lf 130850541650028) (lf 14564368581) (lf 14564368581)) (node (lf 2072765) (lf 7748524306153106620438) (lf 2072765) (lf 2072765))) (node (node (lf 120409073868939) (lf 6862972508620426952734) (lf 120409073868939) (lf 120409073868939)) (node (lf 1564833) (lf 1157536164036034568) (lf 1564833) (lf 1564833)) (node (lf 6241869901) (lf 1044909887589253128) (lf 6241869901) (lf 6241869901)) (node (lf 3424597) (lf 7305658340891777351716) (lf 3424597) (lf 3424597))) (node (node (lf 1368103) (lf 7600959370658021179432) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485861384) (lf 725164212334313492) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241477) (lf 111058593857548) (lf 15638241477) (lf 15638241477)) (node (lf 6420169578360718196752) (lf 909834884787814468) (lf 6420169578360718196752) (lf 6420169578360718196752)))) (node (node (node (lf 24191134990349) (lf 7600842268271616311320) (lf 24191134990349) (lf 24191134990349)) (node (lf 1071961176731410598) (lf 9372080992216517935150) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 122609439662223) (lf 141298385207334) (lf 122609439662223) (lf 122609439662223)) (node (lf 16980582581) (lf 7748371182666264117268) (lf 16980582581) (lf 16980582581))) (node (node (lf 30238650343447) (lf 7600896313666168111132) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622809) (lf 9371909873022863589454) (lf 16711622809) (lf 16711622809)) (node (lf 119311441748167) (lf 6124958618387998687240) (lf 119311441748167) (lf 119311441748167)) (node (lf 3416479) (lf 82471291813910) (lf 3416479) (lf 3416479))) (node (node (lf 85837127663781805736230924) (lf 7527109338470707314718) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1613893) (lf 141297579147276) (lf 1613893) (lf 1613893)) (node (lf 16980353229) (lf 738671705165299724) (lf 16980353229) (lf 16980353229)) (node (lf 3506545) (lf 8560181053094384680996) (lf 3506545) (lf 3506545))) (node (node (lf 1035927981128999046) (lf 9372080988917983051816) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8560226109437932765320) (lf 891801246972297238) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66527500509225) (lf 6124994650483552600078) (lf 66527500509225) (lf 66527500509225)) (node (lf 9371657637358869921808) (lf 945864780647383110) (lf 9371657637358869921808) (lf 9371657637358869921808))))) (node (node (node (node (lf 11208302727) (lf 7822203192758487072784) (lf 1071972167954841682) (lf 11208302727)) (node (lf 128104984289445) (lf 8043699245025388494892) (lf 128104984289445) (lf 128104984289445)) (node (lf 8634058124478159274122) (lf 945840589646340122) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930605) (lf 7453223274187839537166) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7600770206283894702214) (lf 6346391615862070296604) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16174686377) (lf 9372026953419035902006) (lf 16174686377) (lf 16174686377)) (node (lf 14027432137) (lf 141300532609094) (lf 14027432137) (lf 14027432137)) (node (lf 7986667575) (lf 1071938083094380564) (lf 7986667575) (lf 7986667575))) (node (node (lf 13745439023113) (lf 9371900838335818137628) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685058221) (lf 9372063014101892137072) (lf 12685058221) (lf 12685058221)) (node (lf 14564384981) (lf 8559982879317617229832) (lf 14564384981) (lf 14564384981)) (node (lf 3522845) (lf 7453367395972985421850) (lf 3522845) (lf 3522845))) (node (node (lf 105014031999119) (lf 8855401012569777553438) (lf 105014031999119) (lf 105014031999119)) (node (lf 5235081287) (lf 17247944716) (lf 5235081287) (lf 5235081287)) (node (lf 778321) (lf 891802890870751244) (lf 778321) (lf 778321)) (node (lf 878288799225069596) (lf 7453367402570055188518) (lf 878288799225069596) (lf 878288799225069596)))) (node (node (node (lf 39585103151113) (lf 9372026932528314974224) (lf 39585103151113) (lf 39585103151113)) (node (lf 1417261) (lf 9372026947921477763116) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 1157533966891794468) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203907735759) (lf 8560172033800502018062) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 114910844559503) (lf 7379454319987958022172) (lf 114910844559503) (lf 114910844559503)) (node (lf 12148056213) (lf 8855365006862502707272) (lf 12148056213) (lf 12148056213)) (node (lf 1744981) (lf 1157552661676752978) (lf 1744981) (lf 1744981)) (node (lf 17114554555) (lf 7453232285785140805654) (lf 17114554555) (lf 17114554555))) (node (node (lf 50029859676187) (lf 7895963155152276619294) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325087) (lf 1157506477221642248) (lf 12819325087) (lf 12819325087)) (node (lf 14832853203) (lf 7748515291257270468616) (lf 14832853203) (lf 14832853203)) (node (lf 3506497) (lf 909811795043631130) (lf 3506497) (lf 3506497))) (node (node (lf 28590255439909) (lf 7379481348182792060968) (lf 28590255439909) (lf 28590255439909)) (node (lf 8486466157489704943750) (lf 1157536164438687758) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1777825) (lf 1044942872669356044) (lf 1777825) (lf 1777825)) (node (lf 1144046259834699888) (lf 1044926380263669798) (lf 1144046259834699888) (lf 1144046259834699888)))) (node (node (node (lf 7379454313395251101828) (lf 8043492068447412797464) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3154436111) (lf 8855364992568851546158) (lf 3154436111) (lf 3154436111)) (node (lf 114912858300615) (lf 1157533967026012198) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129856946257) (lf 1044913186124136462) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117108257235077) (lf 7600842270470639566876) (lf 117108257235077) (lf 117108257235077)) (node (lf 8120639541) (lf 9150548943038434689100) (lf 8120639541) (lf 8120639541)) (node (lf 8117540287063797563540) (lf 130852689199214) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114718431) (lf 8560199059796312801302) (lf 17114718431) (lf 17114718431))) (node (node (lf 981886983818403978) (lf 8043564129339985739806) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 2105533) (lf 141296371859464) (lf 2105533) (lf 2105533)) (node (lf 8389369941) (lf 74774710419464) (lf 8389369941) (lf 8389369941)) (node (lf 3539291) (lf 747687705345048612) (lf 3539291) (lf 3539291))) (node (node (lf 3624206375) (lf 9371846801737359360040) (lf 3624206375) (lf 3624206375)) (node (lf 110514274869385) (lf 891801246838079508) (lf 110514274869385) (lf 110514274869385)) (node (lf 15369543845) (lf 115456640434188) (lf 15369543845) (lf 15369543845)) (node (lf 7822122127965194256400) (lf 945863681806843972) (lf 7822122127965194256400) (lf 7822122127965194256400)))) (node (node (node (lf 25840603766799) (lf 7896026202248525037592) (lf 25840603766799) (lf 25840603766799)) (node (lf 1071961176664227982) (lf 9372080995515052818484) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8191291231262545068174) (lf 1157536168062566468) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980287669) (lf 7231871355800711905300) (lf 16980287669) (lf 16980287669))) (node (node (lf 29688827412503) (lf 9150422815860589019164) (lf 29688827412503) (lf 29688827412503)) (node (lf 1414164371881811994) (lf 9298276019115222040654) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 118211661586583) (lf 8559928836122088685576) (lf 118211661586583) (lf 118211661586583)) (node (lf 3547567) (lf 7305649328194964455450) (lf 3547567) (lf 3547567))) (node (node (lf 990895282853224602) (lf 8043618172535514284062) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 5637767237) (lf 141298384551948) (lf 5637767237) (lf 5637767237)) (node (lf 6376087631) (lf 882787994900283404) (lf 6376087631) (lf 6376087631)) (node (lf 3473785) (lf 7748542328248197529636) (lf 3473785) (lf 3473785))) (node (node (lf 31338833174565) (lf 8855220876281263800364) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663051) (lf 945844442500841494) (lf 1663051) (lf 1663051)) (node (lf 132506789388489) (lf 8559964868217642598414) (lf 132506789388489) (lf 132506789388489)) (node (lf 7600815242275805528080) (lf 108859570880582) (lf 7600815242275805528080) (lf 7600815242275805528080)))))))
set_option maxRecDepth 524288 in
private def p31403 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bbc55186f30dea2a7c1b4835f172e187c34690cf141544de37786f5153e1bc455185c10b6e44f430e8a8d14f244e489b844c94f31bbc37a8a9f0de22a8c30f8a0b0de62a841b4835f05c60b7c4e890cf14f144e637986f122722d742ea8682a2731bbc3798aa1152614543788aa30dca1ab43bf86fb0e4e1bd454f913d0c3a2a3430f8a0b0b8216dc1b4835f2272113412b8383037a083434681c713a144f637786f315422d7c89f8ccb07d2327c1e0913d0a220e8289fc2e305ca274402c8884a27b2d7c66583ed0dde1bd454f9139227a1dc437c877b0de62a8437286aca27b1bbc37a8a9f0dca17042db8665091a44ee2268a8ca2730a3414789d100ae20aa89bc6ef0dea2a7c3788aa307022a3430e8b5f07da332a89ac7890f0d44ce2e0836b06d20322898c2ad0d0944be3be878a8e2b1bfc38a512d830223c2629c4dd0d0519665cb824318a5195e32c85cd0cad44ae2de836b06ca04d400e8138a2530c14155512799b2098463751258bba40ea891c06702c14486661911f8ce6337288ec30502b1446e2f383bea2331bc437786c30a9e174288bc36906b200b40138274a0af0dd482b511589fe0efa889c0670015054e19f8153034d444614c81c7044d443e37585110afa169a1dfc371077d43fe24f90fea1db16bc37790eca21b0d642d781a6a2170534005510985e20a9a872c5a721ca13123a8c6e70aaa1d42883c3430526078c13a5105836e05fa881c2f105d60a9a880c29104a543fe1c083f48ce31bd4252867097072e045c1836ca1fb17f430085d2a1f71bd433850f98e720d4287bc65d0c6d2626206844892b32624041808112b126264c4807f14a143d611382310bca07e2879c36f072943c60e38230a1df0dc41d4800aa1db11fc24186190ca543ae37f876ca1d31be43bd50c58b4e1c5c3c4876282e343140b850e7836e15e40bf50e58ec61e4e3c487548ed31bf43b485a68ea3169c3b087010f261b6a395c1b70aea05fa21ec313049500be1d4802e8497158c311824b087a1cac3b58750a1c708bc01683faa1c316cc1fe50df8bae0e5286ec30305a20a9286dc5eb0ba5436626e80eca1af0c0c16882aaa1ab17740ea50d396f62de41b650d185320c7c867c1c7049943360dc90b70b7a0db2865c17705661c64398c77d0e6143262f285d2826306e409841a1836a0682863c527093e0e041fe50c58e3a0d4437e873e90a706d40dc8852a167185c85950c386ea134425d50c185f242fe16182a8a17b14ac85b50bb857e03aa85cc2c1054d04de0dc852d026d42de0dc8136a16b06d419f81a0a167179c2e950b185ce0b62857c5df0ba542b627484e30b4d42ae26a84ba8e671e5439950a186ea4282854c6170ba50ede1b883b6a12f0b1c84b50a78f121c5a852c6ed0cc6428e1a887730eea1cf2850c4d30975427e2ee85d2a13b1e543a9509b84be077284cc2c503a9425e17c82aaa12b1bd437886ef160618b457d50938b8216dc00e800b00221132848c36906be005c12b4b678b820dac1b480c48ba31bd437886ef0ba2185c36282f916ce421c329508f84be08f2846ccdd048e2e7a845c23f0475422600d809e96cf174430b86f10dde1b1417c86f516ce195c843c25904792d9e5b385d1089e185c37886ef0d8614c436282f90476102c659824717152d9e2e885e10b8e185c37886ef0d8a421c3398b66a0e71bd4379907296cf422417c8cd3046a077411f8b66a1131bd437782590cae11cc339825f17a5421e2e886170de21bbc361854b0d8a0be437a823d04b2097c32b84731785421627f802b02352d9e0fd820504062d9c62c800f03a1420e37a86f32103182c83fc3c1073d41f61e083c7079a323c5b38011072541ee008800aa0f3004c0055077802240fa83ac6f50de617d42fb8a9ca0e717d42fb8b0aa0e3176c2e9414982ca0522837c01d001541b600e822ea0d7098411c505d84ce07822e8c5d10de21bbc82e86c4a0d333842298ca6a0cf0f1c1cf506582ca0362831c5c70dea1bcc2e085bd0bc60fd430a506189a21a0a82fc6f30de21354341505d85f2413c66c823b048e2e6a82dc4210811413e17c902ca0971a8453a50498d322c0281dc6f30de20b043424a038dea1bc48258a02949310ac20449ed8dea1bcc37789f513da18b44e345d18de21bbc30d903b0d8e41242db85af0aa614c40eb835906d209dc2e885cd209e33641308a490815293682682aa9493075c37a86ef06ca0d64227845708a62f2c64f8027077e337427f8c0905b20b2c524862b14994166229840aa09f4124298904f081210c45cd505789a20e5a827d04f0555415625a8682a0a70e0422150518b8216f42d7836b06ca00ac27f84b9077a0efc08c811b09020254005804f01be04e2827c261209b0b1c0f0504b8dea1bc4310862314dd41262db85af0aa6075c1ac836904ee172465b826119661bd437986f10b8216dc1b4835f0d061a1426884430582310c127824513f2280e501861d13fd411e16581dea07b008c005503b8b920be437986f10d0a0b0481e903aa08b08040e15043849210c4820c16500f540fe00d800aa07b40b411d824518ad40ee8168cd8a07310ac1bf50378de61bc43425035986232dc29c8cc4a0671744818c4ff09792c663108623163140be22983a2a05b098411e502b86d20d940f18228a05317042de83a507e5) (ReplayFast.packedGroup 6 0x1a1c1b583650b7a04e4018912b0ec61d1c37786f51642159c0d787bf163e1b942d7800b23320ddc2ed84d117ca466c1c08acf01ba014c41f84930b4e0f4c27383990a062c3a8cdc6ef0dea1efc513839300e2015441f5199a06e2eac2ee8a271416432c5f451978de21bcc15685c10b6e1a1c8a9919589ba1132550c5ef0dde1bcc37a8b1f05be1bc459083150ace0da41b28b6f16e62a8409681bd167208c410489f0a3270b7c0d7851d019a049a8c8c7750e4d455e0d89156a31f1bc437786f51642159c2af892d01ce2c1a8c6c6f30de24182387c77d0e1d462e2e0836b06d2024c063473b8e760d428c4c5d70c15461e2ec85d2a2eb17bc35650ed8dea1bbc2e090ed0cad43be00380010dea1bbc37985af06d60da41b283590056009c01681a9045e089c4d685e30bb245d43058b0f21de03e457e8081174d461614580330dde1bcc37a8b1f05ca14740d885c10b7a1c3c392812901ea460c1fd85ef0416075c8bd5183800e000437a86ef0b5e0dac1ac90ef004e2bf459e81a9010226b28c0d125044d45fe0d8812b017645f6387877d0e0945ee37a86ef0b7a16bc1b283590a160b6458780fb00a145e62e085b722a6417c8bbc5db088545d637a86ef0b820dac1b483b300420eb457e80c7159e20fc01a8081167945ce1328c72a2e306bc09f8583218b43140ba4bab8dea1bbc2e085b706d60da41af8445082201a4035840f163603140bf910d15fa20fc49689ad010204fc5d5516f85ca1aa4095916d8f0245ae3b58712a2d30f1c64784eb19050a161428664a2cf317c1308ca2a2c301a48b051478bea451a8b2c6f50dde17a41398652a2c7326c6578453199d4586012800aa267043485b4c7b862a05da478d13311e231ec1e68c86a297182c022860c81bb1bd437780dd0be2452a06ec6f50dde037456750f186d20d948784aeb8be62baa8afc5a7016e1bec3b340918b820dac1b480910189450e2db836b06be450c07646fb8df61c1a8aec7950e4144be8978756a2b700541cb5153a2a61bc4379915985861a1a8abc12b0e2e05da8aac21316a5454e26a8a27224a282c8659120a2a3282c865513391e20f3c899513b993e330c2758cdca1971bd437886ef219644ec590514f8de61bc41618684a26f44dc8a6c4bf06f9452e2fb89f0a293323c2158cba81bb17cc4ef40db8de61bc406e80db0d0d451e01b8b5ca28b1bc437786f316461bd459085c10b7a0ff456a85f1006a2d7289fc6f30de21bbc5918699162944ee3108a44858b29dc3178b028083000416285dd01d601040e951398bba1a12865c6f50dde432a899c3c91935438e37a86f30c261bbc58f889713e22b3c2fb803916b9432e30e8623147d424e37a86f30b8216f41b48365044e0fd42f2860aa0c70fb41c9503f8dea1bcc2f2821d0c191bfe37f870a944f44941b4835f04ae289a575c03316b9289e89286ef0de22bbc37a8aeb144e187c32c4b538bba074a5a7c023018d2a860d790ca953f17042de836906ca01148714a9b805a08ba549c5c106d60da402b80c8951b176437a86f30bca08543064a87a24a093238bc7170f121c323b9c6fb0ee5282e1b4835f04ad185630f806f172d184e30a85c70c2523c65a98b4f078e2d723a5c6ad07ae1dfc3ba874a9057005c00882308f670da41b28229045e003c81f405190561bbc37a8a9f0de62a840288a870be2146424886f115461ecc37285bd0b6e0dac1b2835f15261754342906314160a2430f83130cca1dbc3b886f70df21e1c3bd86d30d5a159c2ac856305ca23c454d8a8d110a039c0be8139026a053c84950639526175437986f10dea0144342861506d20d7c8674a938dde1bd454f86f31542014454385f10de22a8c665861f141629e61b4835f04a520ae37786f5153e1bcc5508051150e17c43788aa30f6620ac4e89091141629e430f8cca93a3176c1ca482b8dde2a4c2db85c10dde1bc455186f5153e0144543913b0c3a0de4645468d8de61bc42ed868280a31bbc3468a8d00a200c42e0836b06d2032489c882a8d1b014401886f50de617042de868d13a20e041fe90630baa18324e8c6ef0dea2a7c3798aa10d1a27442f982e300a200c43788aa30dca17042de85b706d60d9454985150abe1ab43bc86f70eaa44cc4158033110a04e4065912d898a0ddc2264a798baa44da346c05100621bbc37986f10b8216f42db836b06d20d941af8a79227e17bc1fe823107020e0c549868d058a44b45f4513f94f217042db8ccb0c0244dc89ec381089944de37986f10d0529e62e085b7089a1bbc3788aa314f2014401886f315421b942de85b706d60d941af837707022a4c28a855f226e17bc35687790dee1d5426280cb225b04e444280cf225944de37886ef15460e0437983830dea2a7c02880310c3e282c1b48365227a08c2028c6ef0de62a8437a8a9f0de22a8c2e085bd06d20d9489b85ef0be627440288b5f07fa08c430f861d0bbe282c54681c707021a32028c6ef0dea2a7c3798aa1226e17cc4e880571056014454691398dde1bd454f86f1154618741b4835f172e01cc1298a0a80a31bbc37a8a9f0de62a8489b85f313a2015c4158051008a1ecc2e085b706d60d7c226844907020e0c89c913f141601bc478914382fe4506035800aa27f1bbc37a8a9f0de62a842f989d10de20da41af8257227b071c34651398de2)) (q (ReplayFast.packedGroup 6 0x1bcc58f86e50b7a16dc2d7836b06ca0d6428a8195027606944d6813f1636154c25586d10f161be43ab84c30196033c06f41958dde1bcc37a8b1f0a2a1bc45908041016203d418a8567035e17042de85b706d60d940ca8897026a032c0b987190df21d5c2628377088a454a0cac515035e0b94067812b0e2e05ca020c6ef0dea01040ca85511635065605880f50dde1bd42de85af06d60d640ca857f0b0615f457e89ad161e06a4237850a832b010409d83ff0de21bbc37a8b21062a159c372853b0eb61c043c286d081bf04d444b40418de21bbc020861b0d85010605880f50de21bbc37a8b21062a159c0d785bd06d60d9402080df112e04d406581730e3a1bf43c7819481bf1bbc37a86f300821bc41e98b07019e45645ec40418dde1bd41ac85af016203d41b581a5135a06240208b0701be225c067824a81bf1bd43778041160e0d642d780b101ea0dac0d289ad031216f41b281350196092a020c6ef0dea02c407a836b0b7a0d941e98897026a1bbc37a83d3112e037c020841122a5010637786f50c361efc020800a87a71bbc37a83590b5e02c407a836b034a26b42de80f9161e0b7e25a850684971bc437786f516420c542b381af0de62c7c37285c106d60da428a86d10f0e1e2c3c786f70df21bf438687630eae1c742d384c518f610d4513840d15fa1224243883f159e03245498055006227c444b82e30255058e1518686816712d426f409186be0da41268a2721961962020c6ef0dea0d642d780b101ea0dac0d289ad030a1efc1b4836506be01040b18a270836024441f807116d6006c01290cd1672089c059889682c70ffc37a86ef081a092c57e40418162061407a81630b7a0d9416f8b6b02ca2e8c1e98041216d0f4e058818516d605945d1800102c642ea16fc0f50dea1bbc1b4836506be0d6400d8027004a43348bd889684971bbc37a83590b5e02c407a836b034a26b40c481850b820da41b2835f038e1e143c3878b0e021bdc37c87530ec6092c00d802501924334113883f112e27c48c290e284971bc437786f51642159c0d786f3163e1b942e0836b06d2031441f84890b4e116c28885190741071e37786f50de22c840cac3150ace1b9436840b1a24a1bd4377836906ca0d7c1ac8257147e02c40ca824521a5065605886ef0dea0d7c1b4912504ae091c51f40b18dde1bd405886f70f0e1bc459083150ace1b94369419380ea2e5a0aac5df072902d62e085b706d20d7c03582530892432c51340b3806627c2058c6f10dde1bd45908315035e1bcc58f86e50b8216f41b583690e1a1de40588a7d0166225c28e82e50252049c01880cf01922c1c41f8033006a27c456780b5037a071c51f806f02aa45d41fe4155850e0ddc1c08a27091e092a05ac6e506d20d948ba823081671bbc37a80b114fa16f41b5836501660b0c09a40b38ef21bbc37986f5163e1b942e0836b06d202d45878511016620fc0649197025a014c02a89f10c260b8c5c98be70d5605940ca40b38dde1bcc37a8b1f016a2c3c28880b114fa1d8c39186f11642159c0d786e505be064c1a582e305b627c40288155020e04b44d685850b4e066405980af1671064e3bc86ef0dea02c453e86f3163e02d4587851105be1ce43788b21062a06bc37283510d521a640288107135a0cb41518ab682ab0dac1b285bd027200c489586ef0de61bd458f85110ec61c0c3788b210ace06bc3df86e500b2013456784930b4e443c05c8585163601f44d6910d02aa002a05ac6ef0dea02c453e87790e721bc45908315035e1bcc58f86e50b820dac1b48109021a26b402882db06620d4405a812d01c20324583883f0a2a0a2c14386ad13e228fc2f790f0816b1bbc37a80b114fa1c8c0d786f3163e17042de836b06d20d9409c80b505be20fc02980c5232e184c03e8be7172605940c942df8dea1bbc145828713e2434451f40b58dea1bbc02a8059107e0a2c4f840b18e721c8c38686f10dde1bd45908315035e1bcc58f86e50b820dac1b482df2326225c05a859d0a22145428c8b0f160e2b3c3a38109021a26b4028833106a2066403e80c5107e0f4c05847478dea1bbc3df85bd06d60da41b2835f06b204d486680df22a613740218bab00150f4e37a86ef0b7a0d941a6828b015a27c40cc8059135a042485b40b18dde1bd43798b1f016a14645678511161e16743869193112e0b7c39c87230de22c8418a81af0dca2dcc084810d135a0144198835103320a2c05889f100b22ce205ac6ef0dea1bcc58f870d2326225c16f82ad0ef21c0c0d787bf0dca16f41b583650d5a0f4c06580d3027244ac58380310e8e002c5509197107e29c405a80ba94e31bd4377848f0926289c5678381175502d601886f50dde0da41af835905160a1c14189f1147e29c402c8acf049a124c8aa80b500fa09d28cbc05300aa0372550c36b06ca1bbc37a86f3163e1c348c988970b7a0f4c065813505be1bc459086e50ef21aa439c8723062a06bc2e0836902ca06545878109021a26b4028833103260d4403e80ad154106563b187230de21bbc37a8b210ace06bc3798b1f0dca17041b583690d32014408389ad0b0a169c0ca807d015e2a86062883e87a71bbc37986f5163e0b7c37287790d521ab43869193112e0ab42de836b06ca2a848cb81390e8e0f4a8cccb0f0d3201423a3c04f009a03721e9c6f10de6) (ReplayFast.packedGroup 6 0x1bbc5c990d100de29120cbc6f10dde16f42db84df0ea62c22083c6ef0de224c40d786f70de62c8c02086e506d616f41b283770e2e1a9c56a84910be214645f38cbf0e0e00c43a583d706960d3c16d82e305ca1d143a68749154627dc44d87950ed61df402981350e421e04382884301ea043408386a501762c544d8816509ce065a383c0410de21bbc3798b230be20dac2e085bd06d20d9409c8b5d113600d406488428d4f1bbc37889310b8216f402b80b107f5015e37886ef0de62c8c02b82e305ca27dc02c889a80af0f7c01887170dee1bc437786f31646010437285bd0b5e1a9c44d851d0eb617cc4fb805710860a3c24a876f0d52140c58a870715de0e0458480cf17ca1d5c5f04707835e159403880bb0e161c1c3a187750eda1c442d384f302511dbe0208495051e1bc437786f3164614740d7877b0f021df43b587050e2602ec0958071019e2bbc1c08b088eb71bc437786f316461a9c44d851d07be00c438b81af0dee010437285bd0b5e2f9c65f86ad019e1dec3c08b090efa1dac1c087650e262bbc094848d0aca03d4856850516291a9e1ef80310e2e06bc36986f10dde1bcc59180410dca015402c884313ee0a3c24a85f3197e326c3ab86a70ef61a0c3be83810e0a2bbc03880ba8eaf1bc437785bd0b5e13ac2818b148e9712442f885190e951d5636986f30de244c2369c5db0dee1bc4377836b0b6e0d7c369871d0302291457781c700ea24c23a9cbe7190e130465f46f78de21bbc3e09153229e171c2e486f68e8f1bf455147238dea1bcc2e085af090211fc2f083a90c151aae1228c4e81cb177484c40b18de61bc405891530e3a176c62940b194f21aac05883710dde17042db836b06d20d7c0c080e50e8e289c0e383d3018a03240cd800b0dde0f4c00880470e46104e27f8114838f071c51340e58b6e29e41af836b0302104c072837101621d1e38e85db0de61bc4341838b001503961b583650b7a04d41af85b703021bbc2e08369144e432c5f48c09172e039439185db0e7203245af811f0fa11ce61b8801107be0e4a391d0cb19862fa437785bd0b6e137c64584c1123e01d4518441394f21aac05885af06d60d6438b871d144e432c5cb8c8b085a32cc2a6815b082606a238ec5c10b6e113238bc5db23191bf637886ef227e1bf458a470d83620b9428e812722da1ab2380c76b0e391bf607d8c108d570dc402085c10b6e174435586cf0dee1be630d84488def17042db85d30bb61132367c5eb0bc6179c6398c6b0cba31ba355d15314f20104513848d0b6e0d7c1b5817f0de61bc437786e521961aac5cb892f1262235c07285630d9e0a243f287870dee1dbc33285f30be2230c54989088a2314444958903028622e2288c511130e04fc55a46d386d20d7c2ee8256890f17042db844d071a4632209c3710de61bc42e085b708de106420f85c90b9a0eec89e8682816b0dc481840b186d20d7c54384130b6e0d7c1b580b502fe02c42e6806906e217042db836b06d211245138435219603240478cb3172e0eec21683df191502c603480b10b6e0d7c1b5817f0dde17042248a27086a432c355808f011a239402086ef090e33643178918882716dc1af836b016a05fc2e0836906b2031453c806d086a10442078413090e09ec36985b706be0dac0bf80410de21bbc37c89310c3e235a37cc36b221a17041b480c500821bc437786f90c3e210c53b8b0300de020c5b546f980821bbc5178a0512a628e4317813f18611b4e1b4835904f617041b580c50dde2e5c5e58cd904ca208c472806f140910d651390cb08691aae6168b9702ca2fa22ced0a30cc914460a0813d1351121e37a86ef01b7179c32840b58b8216dc1b5836906be02d40358067018a02c40c080db086a289a22dc1d918d510d6377836906be2e5c12983d381ca1f9403a881681cb01c403988d681b716dc03585c1089102c62e085b70892454a020c6f50dde17042db836b06d20d7c3df8041125a06040bf80b1001a036c8a980e50042002c0338bab018a0f7c02e40e586be16dc1b586ef0dea0104496818122a602c4006817f0f7e1704072800b072b01ac22440e58dde1bcc37a8b1f06be16dc1b58041125a060406580db112e06c405880310dca14748b785bd0b5e0d941ac801f003a0b642859198816302c437786f5008224b41af85b706d6060437886f30b8203948ca868681cb1bbc37a8041125a0d7c2db836b0302037c06d80b10f7e170407380e5072a450c22443958dde1bd444b85c106d20dac064883f21de00ac4f890e30066460a072c6f50dde0d7c2db836b008224b40c080e7160e463c06f86f3163e036c44b82e50a3a02c406587bf0dca17042de844d06ee176c26283950eaa0fec37b85ef0ef21ab206fc6f30de2038c072868681631bbc37a836b0b6e0d7c020892d22a60602020c6ef0dea17041b5836906ca0d7c1ac80b101ea037c06490cd107e225c0208a2700e22ce408f915316dd071e8658b968083170402081958b6e112206fc0410b8216dc06f8449144d037e0d786f10dde1bd45908567062a00c406f8b07032a071c0ba836906be01d45438a3e838f1c7437e878f038d092e60e843116ed065602080b101ea1bd437785bd0b6e16bc1b5836506b204ec0d289ad027e2c6c2a983d3112e45e409a40df808202c407a86f10dde1bd459083150ace))) (q (q (ReplayFast.packedGroup 6 0x1124001836b06d2065c8658091019231bc3aac21303a11d4e5cd843119b11d2e2e687478dea1bc4377865704b21b143a2c2f904791c4e39383ff06d20d6437b827b179e2f2c1ff85c10b6e1c4c2248b6b04c2091c21889f88e5319742298af88e4f0da41af8727049918be318862f00811c9e2e3903a8e43206c41a80850fd91c4e2e085b7089216bc5b58bbf17662f2c2f485eb086212045e78bbb08a61c1a386c0810106257a385c6f50dde266c4cc862d12b5055e2e686f10dde1b140ab86c28e132b94571861f143d1c1e51386f50de22b5c37ec62b1436187c56c46f78b9a17042d786630bce11fa369ca51158618b455f46a7882a1b0a352c959106519960c2808a8cc71bd4377836906b2195c32885e904e9019637a8a6d0de229cc1b4835f0c3e095c500406380ca00040314591835e033c170812a89e300d4143806f22fd139e33d85d28923164437143f99496412c53443f787ee16ec1fc43d7893e15ac2e243918dda198a1a7c4a7018906060db818085370a6c129434b8022175c83142db821a0bac10642c58a42165424c85c4851b008c04e4177836601c42b28176850b0dd4855420d8a4a04d20e3cccf04c231aa0cbc5c10b6e0da41af8253089210d20c8c449072105be37a86f30bc60f748c4410785c6083202cc0cf0ac2455a02bc77700ab1dac3844053851e125405b404f8de21bbc3798b230dee013c895889b05ca015c2f786e50a3a1ab43bd877d0e0a06c4020836b0b7a16dc1b2835f030224c40298843051e125402a805900fa009c01280b7017201bc0388035006629145778ad513ee444487f868680b3010437786f1009e014c421828f0dca1bcc59186f72256226c17280570bde1474356877b0efa1dc424a86630c5217042d7836906b20164083802b0052120c13e82c4820f041c0558ba3023e2e9a083cb6f023e2dca02cc6ef0de2013c029884300aa010424a835f0dee16dc1b5818112621bcc591912b11360b9402b85ef0dca147435687810ed61c4c3bd877d0eca06c42d78359167a2ce459f812902de03d42d381a9032226c202ac041051e1b9437886ef0de62c8c37b804f2256226c17280570bde1474356877b0efa1dc424a86630c521c140d8836b0b8216bc1b483590062008400f801d003602e40d4848304fa26c4581808514ed014e1b585c106d2032400d80c4809f015c2f786d30dee1bc437786f316461b941b585bd0b6e16bc1b2835f06b2041c018903f009e0fa40c08931035e014c44d82e50a3a1ab43c0876b0e2604a407a850b05b21d1a029c6f10dde0d7c37b85b706d6060449881af00ae041c02783ed006217bc36986f316460da402a8059108627dc171805300de291481d824c80a7010424a828f0b8216dc1b4835f01761c243b58729041a06f412b844d038d013e1af86f700ae041c37a86f30c26088437886ef06d616dc1b481811262013c44d80531086093437886ef148a01bc5cb824516f5013e02b81070dea1bcc30982210da61bc434286ef15aa013c0188b230f820104372836b0b8216dc1b4811d05ca01743a580c506ee002c03490d1088a0244522404f820e00c402b85ef0dee1bc437786f31646010437a86e506d616dc1af8181126206bc0278ad50c26124428c804d0092226c42182e5051e1ab43bd877d0e0a02ec0378a791489013e37886ef06be1bdc2db836b030224c40d7800f0062015c2f786f3164601043728369009e012c44d884305ca147414784950d5a1dec3be8705017601bc12b8a44820f17042de8107032e02c41fa41978de21bbc3798b2306d60d9437b85bd0272226c28e82e500ae17bc37286ad0f021dac38981b1032e03d409481070b8216dc1b4835f050a0e045778181019224c44219193006601c453f89f721a2071a142c6f10dde1b9402b85ef06d60d9437b85bd0272226c3798b23032e03d438685b706be2c2406781811261065e05881070de21bbc3798b2306d60d9437b85bd0272226c17280570bde1b9428e86ad0ef61df43b886d300821bd42e085af06b20fd438b850520761a0c1c08aef091a1bf455182d90bca18340f18a7722a20a12083c6f306ca015c36986f506d2184c30585e52076089a02bc6f706d616dc1af81810dee1bc437786f3164601041b585c106d2041c895889b00ae0a3456a80c9153e210c57589f680af1bc437786f316461bdc083912b11360b94003893100821b941b585af06b200c4010801d003606a44d8805715aa17c43a58be7180a2f1c1bb80cf01f206140cb8b09162a30a425a815a80af17042de805707e50a3637786f10dee44ac44d828d06ee1bcc59182e500821b941b585c106d217c43a58be7006a047c4218b4f18090a3637886ef06d617042de836907fa451456a884311e2009c06341078dde1bc42e085bd020e0a341fe8ad5016223c2146c1070dde1bc43798b23008217042de828d0be20b6c56a428d8de21bbc3798b23051a14741728031126206bc37286ad0f021dac389812901ea1dec3be87650dee041c6438be70b8216f42d780b117260fcc64d816f15aa0f0c2d384f10a162c52146c1070b8216f414682db81620fca146c6ef0de200c43aa89310de62c8c02086e515aa12442f8851905b627dc14682e30d5a1dec3bf877d0eea1dc43938665041a29e4522824917250b6e37786f1113629fc02988430de2) (ReplayFast.packedGroup 6 0x317c22c8c72923f24b44958ca288b7173437886ef08b631dc3e8c8330d891dfe3e887e5138e17c44df445b8b7a16bc281815300fa0da41ac827508b61de41fc82c70efe1a9c82e891e93371bd43788a5f0c3e298a3bfc6f30dde29ac3478a688ef3097c8b9445b82a616f42d785030bc2266c3bf845b058e1dd43bc891f135b097c0f04923847e073a48fcc5f09d6319a3bcc4150ef11dd603685cf06d20d941148775045d1de60a98c6b135a078220ac6f3082a247a22dc77f0bc20da41ac815300fa09d41fc82a70ef226b43c3892308b526b612f8c6a933716f42d7850306ca0d6416c82ab0b8e0be481d836906b2054c03e827507f2054c12f8c3918de24c6122823a925b115c22c8c928d4f328c2758cc4882b1bcc3539073082924ae22a8cb692471bcc06e86970d4224aa22dc6f30dde248c06e845b13bd248e34b86a1158d247e3538ac70be6276248cc923027a2ab248bc61d144d24260b280768fa31bd437987d08f83008c3e048e382ca051244dcce109ea3032411c823123e329a411c917104520fe5808a610c5a2be230ac6f50dde185452e4153907e17942f485eb02a6226a421c6f30dde010458985f115912086547869715e5054e2f585bd0b5e210c28180250bd2179437981530ede238c484891903de079c06e87870d422082495d07313d524662f5881b05aa07ac48c8917123f325c2778bf8923303743df862d0d4d245e27584f518011a9e37a86a69037173c036800b0b8e1bcc37885bd0b6e0da41b282a703e2072c40d49098bca240e3398cbe91c71bbc2e686f10d8a1b0c2f485eb060a210c2e7876f0bca054c2d785b70aa6171c37a836906be334c65388e3081a41f466e865d159a2ae431182531425238e37785cd0de21b1418282f9210e238a46bc2d50235210e37785cd0de21b1418285eb0bd2179436185310b8216bc2a5847d02a6235c47181ef03ce239442180dc91cb32bc8b1840a91c7173c012806d00160dac2d7836906ca0d6405380a1034a0b5415381f10396012487a48d78dde173437886c30a9614c465d90690815226e37785cd0de21b0c2e085af17a62f1c5e784831776226c5df854b0ce62f0a44dc6f50de6114c5e5865d00821a3c57c489789da0e8a41fc6ef0b9a1bc436185310d8a0be403685b70b5e0da41ac883f112e09dc44d8027060a174460a88d70aa611bc05381830295235e37785cd0de21b1418285d10d86152c63188d70b9e009c036800b0bc60dac2e085bd0b5e0d6405380a1034a13fc25c83b900960e1c1fe48d78dde173437886c30a62230e227840a9137173437786f10d8a1b0c298889711860c142e88c7718be416444d8c62918720cc63948978dde173437886c5060a174444b8c769137152c3398c66912f178437785cd0de21b1418285d118d6179c03685cf0b8e1bcc0a987b301ba1a1415188438d3a1e1a41fc6ef0b9a1bc43628bb310670c142e841578dea1bcc3788156904733242768c108d4f27a48398ac481bb1bcc377804101ba1a9c2fa8ad290431a5c4f59073158d206e87a800d0022205e26f86828f7f1bd437987be8fcb17cc2fa8a548fa329b44e285f714a51f060cd811a8f7f29a44e185f314cd1e2e27a83a28f0f1bd4379878720ea2a0c2f98a848f0f1bd437989cd139e17c44e4477f8bce17843bdc06d0b9e17042de83f307f6004483747798bd2178403685cf06d20d94114822f039641ba3bac00f20dd1dc64f289e70be2275a353c6f30dde03744fa43f98de61bbc1fc461595ee18b457843f987f2185434b8695148d185637786f307f2014434c8a6a886b008c0cd80a6882b17c44f5441199921c5c647417f801e002a0abcb1d13de17dc566415380da173c2e085bd07e641dc1fd409199b2114c64f406d8b9a1bd437886ef06d617042db85af06d20d7c1ac809100fa1a9c13d86c50d86055c0a9806d082a1044062817f04a610d430a86f10b9a1bbc361806d0a961a9c3b7ccc50ce63382036c6ef0b9a1bc436282f901221a9c0368cb70eb7099411e461584ca1d2c3ad8a5f14c6207430a88de8eb718ac410808112c11d2e4ff862b13f51a9e048807d0b9a1bc437786f70d4e198a367cb7f048e31ba036c15700d918c63778a2f0b820ffc2db84490dea286c51589fb0c5a1d4a036c09100fa0ffc036409181221b3c3a5806700d218c42e085af0bd217ac23e4757997619cc38b8caa8e97024436785cd0de21bbc3538bbe8d9f000c2e785c70dea17042db85af07fe0f4c033874b08fa17ac1d38a7908920e4c2e88c5b16fe31bc367842d048e28823a5c5cd0de21bbc2f485d10d8a2dfc637872785f21bf6123823a87a717042d786f70901024637a86f301220f4c033806917161c9c65982470dfa32dc2e88c630bca32bc65d865d0e2701043478a3a8dfb17a4318c5d118c50f4e04885cd0dea1bc4377836b0b8216dc1b4835f06b2198c13d8bcf177e01ac0628b6b02fe29e45e5824707a61b0c20884350dfa28821e9c6f50dde0f4c50186310c5a28aa0cbc3c706f502462e686f10dde1c9c38980670e96174436286c305f214c4048840883272e6c1238cd8812316dc1af836b02fe0da41ac8753012209dc20585eb08a62e1c2188c9e81231bd43a983ff047602440c9840b140618ac5cb807511c5064e37a86310c5a425448b8623032502462e385c10b6e)) (q (ReplayFast.packedGroup 6 0xd140d44a5588560dea529c2451471294616189ce949727441dd4a45885628fe260837e947308240e04a3189c2113c1df4a29847607143bec2f90ef9280613981f493f707e44fbc259047127d60fd80608dab1b5436449f1815601e24f5c2d5055527a616a912893cf08e40fd825903e927961b7907093c7185c1b885e7213d27662ef8017072d275e12384310c4d27462278406939f0c1415449cd802e07524e1c407078210841c949bf87be008402e47898862101a3bec2ad05511db622a83a28ed70dd48284171835e05c23a8c32f0ea113c624984f083230dbc0c847678ab645c21b5c62906d5016628b80588ecb0dbc4e8474380ca420a2c8c5170b211ab637586ac82eb06bc0ba4173835e05ca36dc6e70db51b7637386dc8d531bac35440bb836602ea05bc1b3016d04ae0d8812a824f06c40934129836204a2368c6e90da1198637686608e3f1d0c38f474d8ed61d323a4c77d0e911d763c4875c8e9f1e243a747358f121cd22d3c76d0b4d1d8e3b385a68ec31d942d3473f8ec6169a39ec7610b4d0d4639f8350835b1cf41a840b9836602e20ccc1ad033112463778490869f06ec1a7420d837208320aac01702a925ae18c910081cb004c07240538366014a496c00f22a9240e1b7915a91af00ac88a482980ca43b2410c52721fd1f461b790de8f2b18bc84a40c983760322061c1bb0185031e0dd80c682fb06dc0be439386de0e4a062c1bb018905ee0db817a82f306dc0bc441b86e6106a0d4c1b5035106960da81a48cdf1bd4337466d8dea19b2335c6f50cd519a637a8668872f0dbc1cb44b986ea12e225bc375096d0e3e1b7838e877b0dc41de43b986e20ee21ddc371077512ee1ba84ba897b0dd425e441786e6105a20fc373083d04e60dc8138826706e40994135837204d220cc373083110761b9841c8dc71bbc37146b18de61ac20d1c1b50345069e0da81a686970dbc1a542db83720b6a392c77d0e491d061a885a721d61d0239bc35105fe1ccc39b47758e6e0d42396c3510e861d0238ec5e708f21c2e01383be886b066c891427f80ce10d213cc27906aa09fa37bca8d00ca1bd4379860d207e424a22dc5af0b82120c6708bcf123e116a350c45b0c5e0fe2331c7950e59185665d84eb1955121e00a800a88b7116c37986ef10410f4e01488d686d7247c2298bbe83db01942e941eb86e6079e2ea85d282ff1a0415341538eea0372058d125045101b64b5808110510196032815300fa01b42e785cd0b8216bc1b4836506be02c40bf85e50bd607b40f381eb0906002c15381cb04620134008824d0e3a106c48f84870b5e170403e848306d616f488681130a1626fc1e9845b19c10f4e1b5807d221a1c2c22d8c35030a30420bfc06500da173c1b4836507a6178c0bf44878b9a1bc437783050d89116e37986ef08b64124028445b8d2a1a84548406580ca17ac2d785c102a601f42f484830bca173437886ef13861b0c3e88531123e1dc4472406580ca116c2e683d30bc6446463543d38fa2054c058845b0b9a1bc4377891f0d864464298840b18c50196032836906b2054c03e827508b601b42e785cd07a6179c3bc8ce10efe0ebc1d3800b125a115c65d848708350f4e2f785ed0163054c03e87d10ded01962f7836906b2054c03e827508b601b42e785cd0de617042de83d30cc61de42f6877f125a0ebc1d5800b0c2a12e41c383fd001e02c4481869500ca33621e9c15300fa1f441e949c59946197464f49c38bd6179403685cf0b8216f41f983fb1047007c83d47718dea1dc441185f70be62afa411c6f50de62be42fa8ac08eeb1dd420a481b840a077a3e8c45b0b9a1dee37886ef0a961b0a3bac6a10f0d116e0a9807d06d20d6422d85e70bd609f43bd84e10ef21f440fd877507f2077463b47758fa2116c2f585e306ca0d643ba82d88fa31f4440d815308b617ac2f3877900fa0d641b4827d0bc601b42e785cd0b8216dc4118cd30efe0ebc49684571976106c0058385089924b637a86f3138229842f98a5e90471f4440d815308b617ac2f387790ef601f41ac836904fa1bcc377882312061a4453a49038dea1bcc34a862b14d9208e37986ef14ca1a5453047d182a6116c2f585e70ef21dec270807d06b20da413e85e3074e1dfc63587d119a5206e0a9845b0bd6179c3bc877b09c201f41ac836904fa338463987d1a09a0fe23bdc45b0bd60da42f1806d0b9e0d943bd817f845208bc010817e8ef7054c22d85eb0bce1de403e835906d209f42f1861507561dfc4818cd28c2b054c03e85eb06b20da42f3827d0bc6173437886ef0f7e1f44635445b82a601f42de85af06d20d6422d85e50bd2140c13d8615125a208c35382651036116465383f903d61dec3bf481b82a6116c2f486150d4e09942f2892d06d20d6403e827b0b5e170424186f514be197489d461582a6116c2f485af00fa16f4281836906b209ec30a81ed03d6206a30ac06d0b9a173c2d785c102a601f42f484830c2a247c20d85e5138a16f420a83fb1386271e00f800a8c2b17a42f286f50de61bbc5788af715e618546708ccf0d2e17cc54781eb13c5271664d8459199d20864108af68d4f1a9c67049c38b8216f41c283f2937f1bcc3778af715e62a3c4d8869719b91dfe379877e8ee31bd4379877093631bd43788af115ea187c514492d9936334c2758cbe9257) (ReplayFast.packedGroup 6 0x44941278c39048a28ea324c539162d17de0588cab0ce632ea208c06506e242a2058c0b1197612ac1e58371009a0f0403286f50de617042db84110bee1c5c21586490886289c57385d30c5a1e1e30b8ce081630f2c02686f50de61bc42e085b706d20d7c05891250e2e093c6218443048a288c51d861d148102c61e5804d078217bc1b483650bee19243cb87b30f0e2a6c1e080650bee17bc1de80b103f21f9637986f10dde1a0c34284b505461b1a058c36906ca02c23c3c06506ca0d6406e869d0d361e1c20a83b309fe07d416c47b38bde43143b8479780ca1bd4377844f14ea0eec32b8027005a1b6e3bc8bce8c9317bc37a86f30de229cc536877f0c3a274486245f780ca1bcc37886ef04b2445c1de823d05f2415436343cb8782019437986f10dde0f2c01683bd22421a0c3429125096a1b1c151865913f50f2e02683c118de17441b885ef0de60da41ac833304ee336489383cb0fca27b453080670f650cce03286f50dde185c199865087971bd4379836906b209dc8938a6c809b449402643378d1e1b6a026c5f1009a17bc1b48365045217dc37a835f049e19644dd433380ca1bd4377836906b211e430b82750ca501361e585f10082323c2c085190bee0f042f780650dea1b941b4836506be00b41dd804d224a08c4127911503ea26ec2ac8313231620040d98493036329a439f404d809a0f042f883cb06e200b40328a790776323c0d881f5066601741b485c1018a023c005433386be0da412780410b02146437a86f10dca16dc00680490302196440a8a3d13fe21cc46981b309260a0c2ac833705ca0c543a041b18be217dc53c835f06d2093c0268041191e160428c86f50de21b942e085b70892196451e89bb10e628842ac81e30362122c3b48a090f2e0ccc34b86da809b0f041e58371005a01941dd8b3503ee41cc026800b0c92174a32cc659048a091c5bd4b3587820f2c0168065077a1bcc3788b350d0941f62db835f00ce4412324c5c10b5e192404b8480966b0b6c37986f101c21a0a53cc213001e29e40e843cb8de2323c29886ef0be2010436186170d1e0f2a52cc3c114b2450c5ab43cb8b8216bc23e85f10082323c2c085190dea1bc43728b351976329c670906907962bec2ac86370ed20cdc3cb86da991f17c402085c10b6e1a3c8518ca7078e323c1b7844920f945460078754a14717c4020868f19760dc403285f10ba6010434783c10c2e338446185ef00ca43141dd911721454316032836906ca0eec54dc021153506be0d7831100ea43128a2c3c1078e0f346458b5f228700441c9511180ca444441f41958b82065289fc39310570da41b2882aa2471bc43779122a263080c0ee512b85aa044a891c6c30a62102a88ac3c10de61bc40ab85f50be227ca888d0ef0775443e16382ad054d443636286c322030c142a949bd8dea1bc44de85f31479185630a8c92a1ff333c1e38ca2a1eb07ec0e050f180ca1bd4377846d0ca143be1b48359004e00b413e50ed8406077a875c26703b9438e01083bca1bf0084537c00d0015012e02580c8907f29d437a86f30dde20fa530ca750de617042d78481219629824b7c62b14dd220644080f912dd43460168226a19b115c2298bbaa19709941308bb28e971bd4377874aa15b084c8554a758c5e1bd437986ef14da18ac53a4a59995e324c1e38c7e940b18ac52c474b945e1d2c5024a2f8c5e1bd43778a2b0c5a28ba855c01f03e9428e3bf862f0ee12d2e8518b5d04062d2a851c201041231aa84cc64f0dc5425617686b0a1270a5406250838aea0c6c882507b80d2002a83ac0170725264e2e485cd07ca0ef4291860a9227264c09e8912a0e700b40fc507184f209ec016829303ed41be1a481a6a0c7149c28f83b6976f2ed45db85c4a0af153c25d504fa09e0aa2828c0a7013e413614a80c8a097114c2034c03980a300c1b6504989de29c281dc525027140c6368913521f131ee22b8265164208e2633c42b06fe1024629c4bf0a6212ea614c2bf0551309625f84b8982b17842e94c11897e12da600c54f09792a0e11f8a8297f30b041544be5834a029a148c31f05220db25f0c5e707752e3e5c78b8d06d92f666128c2106d92f4e33f86c8979710c42158daa97870ae45354b4f8bca2d3a5d5d0e90d592e8e1e48d1e970f13ac1d04b7f89360eea5a7c21503e92cfe12380789647176411083e90c1d2c8620386210c6d2c7e2e383ba9637178c1dd4b15805a009c71847d187da1f42589c4ff11ae0ef424c83bd097a0f945724a4b94960dea587c4bb097213dc5724b098d921b141a38490960f078c4fd4b0388ca0f841dd49c393860e7a580c2f90d952bf61f083e515ca12f425d84fb099a171257bc5d707ba0e4a57ac4bf06fd133e26784ba95e3176c82b4a4b8782292a577c53109c212f2572c53f0a8e1712571c5db07252b5e26884b895ab185c4f24ad38bca09b4567c21903e92b26008805e958b00b45504ac385960782560c01107be43ca55bc3d907752ad62f183dd07752ab610081c09547099411c47d180221f42550c5e307ba0ef254fc24514512a4e1b785d70ba50a9615682f905492a462988408951f097c11c4a87879a0e82541c1fb03a129fe1e78d1894fb084c0e64a7788aa101a538c11f020529ae18082a88a5f14bc07846df8dbe1942534d1350da1299e10781f494cb)))) (q (q (q (ReplayFast.packedGroup 6 0x1bc42e486c30a62010442187130bb610cc4dd85dd0dea1bcc1b4835f0806188c8a4868f049e28ea421c7131976058e3bd89bb0e261754657865d0082172437a86f30de21bbc36186c50ce61a7434d868f19562a740b18b0a8867176c219451596f6082459c44338ef61c4c37a86f10b8216dc2218433144e14543158ae8886710cc4dd836906ca0d7c1ac8587885610c45c145158ef626ec2e087130b6e110c48b80410bba1bd43798ae70a2a1a3c62c45158b821c4c2db84430dea0da41af824f048a288221bd0e90ec110ce3bd862f089e08dc4dd85dd0e26019437a86f11662310c472804f108618ac2c390ef13de0eec1e089c518fe1bd437885c10e2616dc2218ae9086610dc3798b1d05c6453437886f30dea2c7402786e5160a14543b487810d1e1aa24e2c7130bae0f7c657820916ad23962ed89bb0ef61c4c2e085b70886239448bc62b122d239602087130b8216dc22189bb0dea1bcc4e2862311ca2b9a4e2c5dd06d20d7c12780410dea1bcc51d88e58e261c1e3478cba846f26ec2ee87130ef6172437886ef0d8a0be4383862f0ee2091411b47719886114c61f47078bba0d7c1b4824f0e2617042d7847d13761dec37a86f10b6e1c1c5168afb0cba188456c84430bae1aaa383c5dd06be0da412787130b8216bc23e89bb0ef616dc47286230e0e110c1c185d70ee21aaa472c6ef0de2172436185310bba0d7c1b4824f0e2617042d7847d13761dec37a85b71456197430e87070886175c47249bb8e26172465989bb0122448a0b1c4b502c526ee66e89bb0e2632cc2e480650de21bbc3398cc322321b0c6378531005a230c1df49bb99ba172403286f30de21bbc36186c50ce6330c25a91190d0e31bc151883f805a07da3bdccd90e2632dc37a86f30de217042db836906be176c2ee8c8d088610ac5138ce10d1e2bb4573861f049e288a3b7c36906ca008486847138e261dec2e480650dea1bbc3b7883f223e27dc12289bb0bba31624ddc673107d25be22783a28d571aac665476f8ca61dba44dccdd048a316241fc7130ef6172403286f50dde33143298259107e08fc11c483f91361dec2e48713198a43c464b8cc30de217042de883f0bde176c2ee83f31906312c1e38245142d226e3bd85c90e2633148788c9719860da41af883f0bb617741278c8311360f1c30e837a9137325c66186f50b8216f441f85ef0bb617741f98c8318960f1c1228a129087013c37a86f112de298a41fc5d5197d2056020861d009d1c4e40a877b0b921bc437786c505f21c4c33985dd12623162389c6f50de60da41af8cc90baa177465f824f189619741228712902b1dec89047bb84a6254a3dcc06b0a9a10723d9c38d08991e5e310861f15511dee2e4877a8f0f0da41af82530c62266c1238265173518561b4835f04a6115c0c9880b010627e206ec0dd0c2a1c5c890461581ba02c437986f11916453434140dd816217bc37a86f10b8216f42db80dd0c2a1c5c22183f30e5218843118acc8e531bd43788ab90c3e2af2324cb7316de29c459c461581ba09148928c590ce6312a06ec5ef00ca17042de85af01ba0fcc1b787170ba6185c23e876f04720da41af8253145d037630a86f301621bc434280dd0c92329a30ac0b10de61bc434280dd0c92185437a85c10b5e0da41af87290f2e284c12787870c52114c23e8abe8f0f1bd43dc80650ba61e1c55c90750856185c646479781621bcc378868501ba0da41af865d0be61e5c50b90cf13b91e5e32486f30de21a141b4835f0c3a1e1c50890cf13a91e1e03285c10b6e110c1b787870ba51ca6379836906be094c50a46498dea1bcc37885c10b7a16dc2d7869b0d1e2b1c5658ad10a06187438b844315750376377836906be03748678a188c2b02c42f786f50de61bc42e085bd06d20d7c6598cbb0ce632ac38b91250d0a0fcc1278c43055a09140df8a130be62852058c7290b8202c42d780650c2a0dd42e9861708fa013432484e1097a1b042a782ab0ba21e5c6518c7305aa226a3cbc3c106d20d6441f827703c603743dd87708e53170405885ef0b6e324c1e6844914b1192605885c10b5e019430a83750ba6185c23e804d078217bc37a86f30b7a1e5c5858af90a1641a43248ca321fe0f3439446498de61bd4020836906b220fc32482768f2f170405885af00ca18541ba85d30c2e11f41e085ef0b6e27141e383cd0e521dc43cb865d089245123cbc5c10b6e3234224913e8e5317042db8453191a1e5c5b14615816201341e086f50de61bc42e085bd0b5e140c400861708fa18545858b1110862bcc3158cd9196e18743d946158b8216bc23e87290c29200637886ef0b6e16bc88647bb8d3641a23d9c5af016216f4281804d00ca1bd437985c10b6e1ecc22187bb15ce2b7c2e991690c2e27123d9c5af016216f4281804d0782019437a86f30b820dbc2e9861708fa1ca44218af3161618ac3b74729a2761ca464b8673194d1ca637a86f30e521dba3cbc0110bef11241c943cb805a0ef2058c41101621dbc1e580b1009a0f0403286f50de617042de85af0cba44440208481004e0ef43cb85f70a0e3324324c2d50d3a2a722fbc3c1009a0f2c05885f70b8216bc8888481004e1e5c03283bd0cba19cc37a86f30b7a16dc2d7850713d2154c3248c348f2f197437a86f306d20d6413b8a6d04c21bd4379836906be) (ReplayFast.packedGroup 6 0x17042d7809b0c2600bc01680dd08fe01140e88a8d03ca2f1c6658829123e333c132899a808b024c017802d01ba00a4309809b00ca1bd437985bd0b5e1aac30681e903ca142c41485c10b5e11fc44d86a108b500be309809b0126019437a86f30dde0da41b2835904ea00bc27080c7008a183435580dd00560b6444d83f902a6064c1d48656808b024c03286f50de60da41b28227008a08a2063c02f09c2184c1b4835904ea026c00080930dea1bbc1b281d1018e00ac010822f05b21c8c32b819307f24232063c09300020744017861306d20d6413a809b0b8216bc1b280dd08fe20a40c980c7045e0dac64f8bbb123e266a1b5c0930c260da41ac8275105200bc27087090d4e0dac3a140c786d20d941af8359003a08846018c9b09ea334a017c001012600bc0e881fb018d00be309809b0126019437a86f3005e0374219914b0d550116022860a805f0da41ac82750dea1bbc01580210ede10cc1d681930cae0ecc0178414875b1dfc1d687be8327432c36d40c78c260da41ac827501360004025809300ca1bd437986ef0b8216dc1b281d1018e0084117860b02de1c8c1d684430cae058c0c986cf04c2295a063c09300020744309836906b209d402580dd1052031c1108bc71996326c0e38a0314ed031e309836906b209d441485c10b5e11fc049800103a20d9411787070e26031c3a3c2c703bd031e1b4835904ea20a4025845b04c2031a389cc6f176624ac4d84709813612f42a785d10d9d1c1e2e085bd01261bd403286f3000207441b48365045e182c1fa85af0e2e140a309c09b01260094013801b01ba4494219c09300ca1bd4379836906ca1aac113860c818f024c37a86ef07f2329c3a1844f0cae41a204dc36906b210cc01280c704ee026c32940c78866009c04986f500ca000406381d1004600940fd86ef0c2617042d7847d0e9618c66398c0d03be0b2c67044338126000406381d100961bd437785c10b6e0da41b28433005a445c010822f02de1c8c22186570e962f3c3bc875313f1031e04980650dea1bcc063863108662ebc016911700421dbc61c8b470c1a097c6278205136518c604980650dea1bcc1b48365004a009c00d80dd044e183462740c78002024c03286f50de617042de836906ca0d7c1ac80c7004a009c011801b01ba42dc113860d07f62d2c6018b5d136a219408f88f117ce13743b240c78126019437a86f30b8216bc1b48359086600b4015911700421dbc0d480c70c1a2d2c49987f9136601fc5d98aad167910ce21989f7105110ce2e085af08fe012c1b48359080609ec5e7891f0c61012e0498433009603746578a8d18861bd403286f30c1a07ec659865f848a0702219c4330eae31fa219c65f195e024c05884328cbf05bc63f80930dea0194379860b078244da199c0930821012e025836906b209dc199804b01260da41ac8c9301ba09dc6578743089e194e30b87468097318c03286f50dde012c1308cb70c27185c3294433812644da025cc630126019437a86f300960374657860d03f60772025c6130866318c0328371004e0eec2e880670142002c2e083690095184e3098cb70126019437a86f30b8216bc1b4836508fa197c657860d0c160fa48c0465f99661bd4379865d00821c1c53646138866024c37a86ef0cae11e42278c9301ba1d0c6574433977e318c37886ef0ba20c1489486c5058e185c82e8cb687a32acc09e892881271bbc37885c90d8a0f442e480930e2610cc5df91651066318a219c3d10e261bbc2e480650dea024c328807d0ca60964659836906b209d4219844f0bba0c146218c1d048a19944fd82d517f9161e16c82aa82af055c573451995ba187c56d44338b921bd437780650126194c32887130b8216bc88b809b08fd0f462e486ef00ca1bd40498651089e448a11bc13f128d072637a86f10e11058e1b4836506be0d640b18431170610ac0b1cc8b085a2e5a049c09302c6072450541638bba1c4c2e085b722ee1c4c11b8cb3196e1754657865d02c60f445c544038b8216bc1b48359090209ec3a543d18e2632cc21c85db18fd08de2ea8236871b087413b42378e26024c03286f50b8216dc1b483650bb6177422182310452007c505823719b2322c32c8b9713f610b48158a2713f218b451042378bba176c1c68c57046e32321c6c3d10cba0e321e8c5dd0bb6313c11b8c86871b0da41b285dd0b821c4c2db85db0886282c1af83590b0e058a11bc6f30de208dc34382ad01260b8e0fd81c2846f12fc81c41638dea196451041578de61bc4576861f1445024e4dd815701261dec32e8843085617542ed8c8681271dec201804f02ae26ec32e8433046e1bcc378809302c62b6457683a515c21a542ea8cd282c71c4c2e085b70706110a049c403009e1dec0ab862d086608dc38986f50de61bc42e085b70b5e184c0b18aff15da27cc5398ad10902110c1c690ef0126017c8a3884082c7100c38986f10b8216dc0b191771579058e3bd89bb02ae1974201804f0c5a197c219823707321c4c28c81630e9a1e042ed87130de217042db844313c20b8c35641638de217042db85af07a20f541bb844315b2296c4f08481012600dc41d41578b821c4c37886f5080610cc57d86f3163a013c4dd85b70bb617542218ae922921a545868163205210ac0ab8c868807210c21989bb0806187420344038dde)) (q (ReplayFast.packedGroup 6 0x11245b9825303522d9c5d3843104fd013e02086f50de61bc41b4835f009e037c21e8b1d0c42094c520443d8082037c02786f50de60da41af861d0c46094c51d414f8c56101a06fd125009e010437a86f30b8216dc1b4835f0892095c0ab404f81ea01142e085bd0b6e0da41b2814f009e05bc00a90910022005c20181350892032406f8659084b1bd4437880b14422bac4db40df829e013c00b804b008210c45bd86591451013e06f804f02fb17042db8443008201141b8809300ca0da41af914f224a40dc2e980e9049e05f4212845b08661b041518153046e10f434b889a887b1bd4378843c88b701043479148887b2a2c30f8a88880705bc415414f829e0142140c90f131e04f4552414f808a03d402780df029e0ecc0338b6701260a0420883f986d20d7c12980410b8216bc1ac848104f60fe45b58bcf048e100a1fcc5c10b6e1124020804b0c2a1e1a140c36906be094c2e085b708920104022804b0b5e0d642188b6b0666120413d878705021d4a1d9c36906be094c2e085b70892010402580930de21bbc2d783b30d8e154c21284330862058c5cf83970d2a0fe2219c6f50de210542198797154d10ce37a86f11226187c4c8813d1221105650688c9027a251a1d9c36906be094c2e085b7089201040228371012601942de85af0ba61b040a983b309c2141c25d8415084b1a3c61a441586d20d7c12985c10b6e112420a83f9046d1056892865887f317042db84490082011402580930862058c5cf873909a61a5c3244237846e23221d9c36906be094c02085c10b6e11240a98045005e012c03283bf097a113c1d985390496101a1d9c68f19910eb644f894d028225121d4c33300890c4e25a8552829f024c2db85af06be0144189814f02fa417c2a942818c5e280c140431381261bc437785b706be1b1c0a6914f02f90a0637a862f140909fe12381c9928e202c0e3c081080d037e06f80f50b5e0d640d281a900ce01141b8802f039205bc00590911056005c32c81950de228944de81c6839317042db844301be03d42d78359034a06a4033804506e200bc02586f1039241e414081630cb228920e4c0f50b5e0d640d280e981261bcc37885bd0b6e072440b40df81ea16bc1ac81a50352019c02086f504fe0c4c18a805101be0654074909111920dae30e88d281d3024c37986f10b7a16dc342868301d20ea213fc0f50b5e0d640d281a900ce011404986f30de216f42db836504fe014406f86850d0603a409a836b0753072426f436b8dea17041b4816f2122004441580170192196445d87d511a62bac4234281808a0dc4017836906be41e412b40df81ea16bc1ac81a9034a019c02885b706be037c0c0427fa24a03d42d78359034a17042db84490ace04ec027804100960da41af82570da21e143c787330e0205d421883050cb2283419782fe83d305d402986fb0e3501460228371005e002a027c5c10b6e010422481928083011404986ef0b7a16dc2d7836506be0d6466e86730822330c0e4905f01ba1744616817d18de079460481a5026a07a4020868f0d2601443f282a312322682020ccdd0ce6330c0498045082207242e88c6f03ca30242d78359034a16f41b2905f026a07a46168be9224a1c5c64586f30de21a0c25f85b706be05f41b4824f0b82110c59980410d3a29c45af903f199602c41be40418de61bbc3728041009e289c4d78a43125e22642468563062a06240c38289024604843a041e98de61bbc34d8691135e03e444c41e5808a019416a876a83931bc4377854f060a1b1a0c9c815144d054e37a86f102a6287c51b861d1469054e11f86f50de22c640e440dd812640da048c4bf0d19011604880450c2e4464400409b8856101a022c045012217440eb85c10b5e0da41ac847d04ee09fc04d40458122012c2e085af08fe194c06e815303ae0da41ac827501261bd437881930e86298c0228c9e82a7012c866891f179d03762e085af08fe024c06e804b22c6054a048c04b0b8216bc048844f08fa185c89141c79996012c2188b928123024c06e809118d6071c0f481e50501054e6678ccb06d20d645e3827b04ca054a140c09301ba332c02585c10b6e0da41af8443190e10ac1298a1a83cb07a40e3809301ba332c37a86f10b8216dc1b4835f03ca093c5168a2b0c3a112450d41e98126037464d804b0dea1bbc8b184550cae09cc5e341e581260da41af801703ca094c3aa41e5802e024c2e085bd0b6e0fec2fb41c78126037489286aa8123012c048912518de024c37a80650de6182c1e0860d06d20d9411383ed14aa316a048c65306be0da4546824f01261bd403286f30c1a00bc02581c7012207943b88245160e1d2a0f2c1c70096024404986f500ca1bcc546860d03f607920e3c0930dea01943798a8d0c1a07ec0e38cd903cb197c62b41c78096024c37a80650de6182c1e081c7073e327a0e3c0930dee0ddc37886ef080e102c21884250a62071c17c86c6838f08f411d82810f2a091421e40c7926e272c07c8866805f0da41af8253005d026e063804b0126037404d80650dea1bcc2e085af08fa054c0e3908122cd054e37a86f1008a298a063c09301ba012c03286f50de61bbc227865722c618340fd80c718be459c0ee40c788a618c204dc6f50dde332c64f809b089e195c048409b81261d0a022c4070c3a297a017c0010126) (ReplayFast.packedGroup 6 0x6ec0da835d06ce0d5c0dc8b7d0eca018c59b876b16da004c86982010ffa24ec434875703b60b1c07b811316e11dbe25f82ad01dd1d5e0008003037606d43ab476b837606e43b28063166e1d0c1b18357019600643b5876f05b21dc43bd8765037606e403187430196006400081b5022a02cc44580d30eff0b0443d40b38b7e16e4059477b837206d442c8003036e056c447813f16e91dc63b281bb0372018c59b8b7d0e86032c00c876b019a1dc43bcc03303bd1dc60dd82c110491dbe0dd81b9139221f401988268ed70b1c85c476596fa00040da81b90eaa0b1c0898b7105962e723abc25900fe02745b4475583f6077a3a9c1bb036e06e43ed884b006622fc3a582590e9a0b1c0f181db16f91d360dc81b7109606d44538001022623b407b8b708e9706dc0da88a703761f6c0008003013a1d4c46d474380222cdc1ab836706c60d7400b90d30e9607ec100874316f91d2e0088b37002a2db43a5811f0e991d4e03f8b688e9b00040dc81b516e2044c16381df08491d2e008803f166d1d0e1ab836706c60d7400b90d3002a075c00280010b861d0c1048b910bca175c30781f502ae174a399c0010e651d0e5b681b910d21cce08f842486270a8c08942ef879e0f1c5a842e785de0b9c0fb40a58ad2163418940a38146001c052443580ce066c21a8159030315bc0c0472987d200841dd47238fe203dc3e7425598c20b2c5fd425184a20d6c12a471b84a6073238bc06100b61484253804c8a1b0a3c24a839082530b9428e812922fa02e2284c50d0b561422389c07f066a0662384c2e90526078c117470785ca1aa237bc01d02351bd637b82ab216a0cfc0d384fd0de91bde1a2843d034e1bd62c984bc8de71734378c1f903ee0a9c155833d05260bbc15e804a8ddf149c28f83bc8dcb0d1c2cb86e28db701a4237841a8d9f185c32a46238c462dfc33746718ce22dfc87d436d852e0db431183688d5700942f48a008d4f179430746a18862102234ec61908e6106a16bc02905ae07e234dc11f01a91a6624d86688d2f07dc1a182e7005d1a3624f90e108991946328865b052e43ea28ac58d0a29196632e86248ca7166483746498bce1952321c579030118ee2ba81808c630f3c1bd462f8a3e142a1b4c02d06d1188e252866e8c4300942f4827303f1187e2b8804c8c2b074418f81d28c2708542f281d1000207da2fdc02d077d112e8a882130b8e07da223c44b0b6a111a2fbc00f14f917461e4837a8b8b166c84c45c18bd641ca2dec11f007d16de30482308b5f163c2ca84bc8b4b152c25e4563843a42aa28cc4a90542031228ac52100a1123622083db0099116e1748318887b0d140888599035110ce22b840a86330a6418c804a87af2fc45a081bb0372007c1eb442596fa0fe45b8441197aa05945f74403982605945ed43d7801e0f5a1fcc1b5037244aa1ebc21300b50ece00981b7037242ea1d4c01501d90e1e0db81b901d90db624d8643052e19ba1b4c5eb07750d96252866886bf147c1acc59500990cce00083a1007e077c270811d058e046216fc54b08390b161d0869903bd0a4603482898c3610720cac61f032909fe29186b08497147c16f41ed8c2e07962f081e6839716842d185a5065e40c20cac2890cc1064e05280a10b3204441a28067034905f60be807100ea20220bec8c700e61f6a0b7c2a10191058e10285f882af18ec3364153a1f619b42fd861703cd03a62a584ba81bf15bc2ba84ba81bb15ac2b884ba8163022c5188104805f00bc1484095805e2bf2049c02f162502460178b0e80cb00bc5724051805e0f5a027c02f0589013601785c480970db4017c02f0c360dcc04981ec808b1084227841a808311bc20f402f80a202c401781cb01b900be1b485c100a202c400780c90b7a0d94009813900820654022809106be094c025809502c6037c027802f0126019437a86f30c1a0ff421283bd0e5213fc0268c04816301040ca804501220da41af8253009602540b180df012610440c985af06b2196482f80e902fa17440d284ff03ca287434a8c76812b065438b809186d20d7c12980510122010404a82470161037e37a86f302ad02c63798a230082064c02586f504fe1a3c67089d10ca5025602880910082064c022804b0dea025413f8333173502561ac836906ca0d7c5c786f50de216f42db8659002e004c5c18b6f09be130428c40918082011402580930dea1bc4218816302de1ce48488017080602445c9851501620254311862113dd02564da8387137101460ca8051008201141b8802f0096024c2db85af06d20d941af83590016037c0338253075210c412581630e720e5c04a8553171e14e40a94095808a00bc03285bd06ca13fc46b84d3012a04e408a43a9812601141b88065005e002c06f80670ba60ea41b4835f04a641f402081950326014402586f50766235c81980950d8210cc5bb8c31048e09fa1d9c045005e0dc400580df00ce0ea41b4835f04a601040ca819300961bd42db85af06ca0d642a98153206a09fc123908d0ce62e3a13fc14f1441037e022809308220da41ac827b0082012c1af8b6704a60fe42188a030ea609945b5405181be065402840df809e0104025843116e5014602081930b5e0d6402880df034a1bd437985b706d20d7c12991050766055a06fc04f0082012c2e085b70b5e0da41af835900ce))) (q (q (ReplayFast.packedGroup 6 0xd9c336863f0502265c051895f09121c341958b27035905c641282e1037606d409e87f3051600cc18581ab0b860d9c373832f02e21cb41a881650f32015405d859f092a1b744d186290cd9055e0da82b3027a20940ab82e505ba26944b381b5027a1eac26286770d8d13162df85b106c60d5c194c7e50d61055e159813d036a1eac0db815706560ca4197895f12da1444184c1e30612131432386c8898b0d9c1ab8276861316c41ab86b31086212437142818b860d9c320866c82af0acc09e81bb036a1fcc2e1836705020a0c147895f1346055c33686410d950a06159813d036a0a044b3882503761fcc0d5830906161cec387835100aa00d4380872d0eb21e442db867f133a15840bb428183560acc09e830906161cec3878825019a0a040954177819e05dc1bd84c48b6f0acc185813d036a209c2c4c6d1134d16162e183670c0e43ea01ac0350926110e095816501750c260da86ed0dd6268c30289a4850306d4159813d03761fcc3d588250b860d9c01a898b05021bb40a989a285030acc0da813d104a06ec3f98035131600c406687ab061616fc0d581b70b8616e439683510eb21c040bb8281061226741c083fd088618042fe83378c36174a184c5c30b72158489642b3904a0d8c0dd81b5035606dc1b381b911621f8c196884112520c2433b867511d203bc48e830705ba034428b8b2902e223043028925051e1cec387873102560acc0188035037a16dc483417180660a2c0b8812a86130d740db8841125206d4458832d104a170c1b3892705ca147430690fb124a0cdc359858506120c1c46888e90582095a2c2c1b703761f8c24a828f0a3a0b9437581ab0e5a1dd41a8878322ba198c02a86ad0e0e17c42f989070d2606dc0dd87e3036a22c42df85c30b1216140c68915124202e41d2803107f51a4e2d883570dc618a40db88c103761f8c14781b511621e8c1b1869311de2124470871300fe09a407a81d705b121261b183670c9a078c84f8228866f06dc0dd87e306ce170c412892705ca147430690fb124a0a3c37581b511620cb40d585110b160bec3968799066d18360db89270dd60d740da88b1065a06ec3f187a30356170c1b385ef03da1754356866d0f062494147872d06120c1c46888e910861b2c2e690cf0c19210e2d883570fc9210636686c70d9a16c41ab86e31077185c36446a983561aa2419c1bb036a1fa41478980905b06d40db8983027e23fa415c1b5036e06e4424813f10ad1aa63b487810d5120a60298165024d209e09e8567134d20960da81b70372217c09e88508c0b170c1b3860521f506b605c86fb0359205e60d881596ea10c4615480984860702070c2f101c2200629581388ffb099431b456f8ade44123f2c1ed0dc50446088859903491f6e88d851517c11f3e1de8499077d1f2620e8497083d1efe2b584488f2f0f7c871445b8676075422d8b5287b70f6c879435f892e037425e835f09751e5630c841e82ab0dbc0aa460f8bc60f742eb860e8f0f09dc04e4785849207023bfc2c116a51dee031805d001e08a23b8c1bb036a0d9c1ab80a3013e009413b476b836a06e454a899f01ee224a3b2c1b503722a644d080f711291d5e08981170056140a3a9c67317391d363398bd08e97008c04f474389d613b460747338b8616e4549844c8e4706ec0da90888b8b16fc0dd85c30372016c031801107e510960dd81b50827009c237809e84972d041008bf0840f06d40dc841283df16fc2d885c30b722edc2608bc082e31c3c39d40d3862a1b42059c5bf0b6217ac28540198e8606d40db8b81003202cc4538795037606d405987eb003205c43a18b8106c60d741b38357084a2db2059c0190e862e041b181bb036e0d741b38357040e02cc06987db0ea605c459b800f03dd02ce1038019037606dc2e287db105a02cc066824b104d171600c875702e217145be87650e9a0b1c0ed41ef83de434a2e2c019040e1d0c5c081bb0372171459b80630f2a1d2c0f1874c8b8b075c10387330031081e00c874317022db40068b370ea6034c103817106ae0d9c1b1835d084b004c3c290d2840f2db40068b370ea602cc0dd8827105a081c125c2a31049081e3a18771170107be1be80d1038505c60dd81b903f600cc0318b36803306e40db80191095034e00181b5036e0be409e815916e900663b280b3037221f40dd87c9036a21643ab887503de1dec0eb80010b7e16c41ab83f9084a2e74069850b04960da400c85c506722242069c1b9111a0ef427a8b84803306ec0dc8765016621f43e481b510b21d5c43a81e300c61d0c44581710196034c3bf801882e306ec0dc87c90eca02cc43e81b510b21d5c43a81e310d20a2c0318b3706c606dc1ae836706ae2db400980ef21a60a8c1038887027a2db40098b25000606d40db835d06ce2dd40b88159061e0c44151824d140d02ce3b280010b7e16c40dd81b503720b1c0898b71016607ec03181f7166e17ac5ce850b170a13d43918033111902ce00081b9036a0b1c0898b710ed61d94059821300262cdc2de8b6c816700040dc81b5058e044c5b8874317020d8c1ae836706ae434c3c38b37001a2db43ca88590ef603f444680b31116034c0e14795819e0df23c3c74317020d5c1b3836306ba434c01880190f0b070c3b8c1b9036e0ab48a680ee8ed706d40dc893b01ee21a23b2c00106c6) (ReplayFast.packedGroup 6 0x50c0a081b5036e1604288857f1156193c450832b0c96191431481b9108a1e7c2be88af098a22d417281bb0fa604a44598495051e06ac85285f1114e0e940c54129806a06d40838143028206dc3cf813c806b06ec0da85c306ce04a43d387e9006a1254249898102a625d201ac1b50252041c41581b7114a055c416851d0312156c0d580350a2216043b487810d1e1c1a01ac5b106ae1b8c0c481071056055c416851d036a06dc09488a50ab606ac0bb87690f020b942e18367006a43ec2f786ac806b06d409481ad12f218a40c481071056055c416851d036e22942ad81ab02ee169c38a86ff0e7a42743b4877705ca06ec3f487a70b7e0d8c2e18367130220cc0b68391006a06342f98975006224e411883fd07f6177c1cc85e708ba020c4ab86470ba506b63148189020e20ac0ab882d0a3a06d40db8129114a156c0d581770b4e1c5437f87690eee0b940dd87e90f4e16fc1b185c306ce05a4322864b130220cc0b68391006a17cc4ba8939031a063e0188231215e0ff20c6c7150dfe110a0bbc10702ae20b40da81290f4e15f429b857f12fa25e40b4898102ee05c4322864b031606d41d2846d12ea17c4656418b8b7e16c428186c909ce12ea0bbc5b106ae1b8c0b6c129036a1e9c0f641698b860d9c31f866c82af06240da81290f4e041c0db817702da05a42c08156831306d409487a7036e170c1b386ed0dce2604288884321f505b60da8129036e1e9c083882b0b7e0d8c28b851b12f625d4262851103121ac40b68833036a26040bb81bb0fd20d9c1ab85ef0c1224e401982e101761c1402a87250eee082c1c881d70c5218b413b8956831306d40dd87e9036e22942e185b900e244f44bb416d8b860d9c0b64177836a06ec3f485c306ce1254249898112ea05b630190fa82d3041c0da81b7025222942ad81bb0fd220ac0d585c306ce1da439f85a70f1e429c3c986ff0e2a05a44c090fb0c0a180c49c897505160b8401a4169820e06d40db8129114a156c0dd87e910560a3c0da81bb0fd206dc45280d3130a19d433b897b12ca0b74187803502ed04a6083882b037606d40d581b7037204fc2c187d902521444373816911fa12540c486cb0c3605b441686750cee23e447380ef0aaa145c068873f17c61e4c29c84c282db16e409486cb0c3617242e681bb036e041c09f87d902d223f424a81b50a221b9c2c1882b0b860b9428e818d031e17c4479818b036e041c09f816911fa06d409485110d1e05b20c7c1ab195a1ab429a8436831b1a8c0dd81b70fb223f424a81ab0b8616e42f7860b0d5a1e043b4818b8aae155447a905311f1062609486c6830f185c3654169836e041c09f87a1027b170c1b38166825306dc083813f0f42170c1b3812902ce23f2094c129036e041c09f87a10b7e16c41b18357027a05c40b48329105905a631481bb036e04fc3ec88d900fe125414786ed0b0620ac0d5851d02d21da439e872f0eee457413483910e2617cc07b81de82d306dc3d085bf037606d42e185590aaa14cc48088f903da1acc0b485e70c96028c5e28bc10be213441f988f282e316c41ab86e2827b041c2d88357027a1b8a0b6c1071056147417281bb036e04fc3ec84950dda160c354413d837606dc09f87d90f42160c41586290c8e193432788f7010205a409e84c5105904f628e813c82d306dc3d085590aaa240427388f8827b06ec0db87d9092a0a3c37685bf0356170c3b4873d0b4e1ddc84e86ff0722117405c85ef0be20e6401883fb11e504a60dd81b7020e04fc3ec87a1105606d41a683390316061c19a83310a2223644758281098a23f44168495025200cc18488bc820f041c3db85c306ce04f455781678cda07b487d413d8372041c444813d156214741728171036e23ec0dd882f036a25fc0d5835d06ce0a3c24a816d02d20c3c188816702d629ec507917f0066433c4e9416d8f6e06e444481bb105e06d44bf81b70672062c0c38335066214440948a4f1502210c01880330e12274a0b4c189092a0a3c3a0835102d205b402a916b00a606140934189851e063c0c6818906a201548b58828827b05c408387b7037222240db81bb105e06d44bf82b3027a0b8416e89d314f618142628aaf0a2212542c581b9111206dc47d81b512fe06ac33c867715560f442b08517036105c608387b7036a25fc0db85c306ce1bb437386e9155e14441e886b30cda43ec31e81e6827b041c24482b3027a06e444481b711f606ec41781b512fe06ac1a890f922d644d40d689d3006616440b88aaa835b041c24482b3027a06ec4178605035a125455744898f6e06d44bf81b70672055a159c1b7020e23ec0da897f061e0c5453d867707a106b60dc8889036e23ec0da897f03560d4487c916b226a05c455585610a2e033c3a08189024d05c633a83d10ace1b4209ec1bb105e0a2c14789d30c0a2aba083c1bb036a06ac41282b3027a0c2c3f981070b46168428b851b0a3a26744c589a502e206b4244872d05160a3c4a08585134512260da82dd0cf2259a0d6c1b50f2219d42c44171836a1eac0db832f02af13142884107836a0acc09e81bb0fe61eac1858825036e055c4a0803305160b840b88511035a268c24a84c5134a17cc08380bb17561c12083c2e1051600cc0da81b706ba0d9c0378165075a04ac12b8711037a464408341ad837606d43f981ab0b86)) (q (ReplayFast.packedGroup 6 0xdea068c1b301a1041e0d98106835f15940d740938bc6024a105c5e70d9d081e2ee845a83d30f6424641cb8a3613c202bc49700ad014e1478052824b18a409240d38ace034a0d8c5db002a137487941ad845a0d8411541958a3a1c1a0c7c0690825063630d82de8317007c22541898bb2184a0c3c247047105de2f18b2282e7179c5814111868a04420b8c02b040d05be034842482db17ac2fd41698bc61ca20b3c5eb0795055e254816e82a70f3c1be414f85ea04d205bc37121b5015e24c8ae280a7125405b805700a5050e2f4802904da07e20a0c4f5074104ae7248e6108a63942092c1d7036a06dc1b3835700fa099c13e88a0820f0a3c24a859c81a3123c038873f0e9e10ea066c5e1152502ee2398794815b0d9c1ab82750bd209ea029c28f0cc100d60568035036a06dc0ae8c2b03760d742e185b906ce2dd4129824700a6112440b880a80a706d40db815d006a02b41b3835d04a630ac5ba82470376201c40987d50616156c029858303721f141ff861b0a761d7c38f8173019a033c4028bd3101d02b601a81b5036e05740298c2b015a205460d80d100d22dd45d48247017503462108288815b06d40db815d006a30ac0a085c30b7202b422481b5036e057401a80d1175208e403481bb036a0964051809d08e6009461782611825034602980bb80fe08e2057c22103a102b601a81b5036e05740298b2b03560d741b381b916ea094c464886f143e28342ad8583065a0c2c05d8c1b052214ec5d4875f0eba02b4057871f0e5a1cfc09281728177101c05d823880ab19cc6194053806a06d40db815d00aa014c068810702560dcc0b886b3185607b40a085bf06c61ac41b981bb036a0d741b38143213e17a4326864b1826028c5d4825304be250a0a1cc2706c606ec0da835d06ce093c3f389510be217cc499822916ea17a403889e506f6305a095c1b5036e057401a8c2b0282205c0954141848e2dd209ec2c103a904ae0da835d0b8616e41b3844904a6251a094c457080d041e41d817101a3014c01a81b5036e05740c386cb0c360344083898681a306d40db815d006a30ac0298187185e1974613835d0d96186c02a81bb06ce0d5c18580d10ab6041c3fb812904f601f40f4806f0f7504a60da835d06ce258c132826104662ea46098953004a2d3c1274107985e306c40b814e81a330bc60d81b5135218ac20540bb84b206ec0da844f0175014e0da81b702ba00d4068810700a60a044cc864f0279014e08380d1036a014c4ad816912c1014e08380d100aa00d40da81b702ba06e4095861700a6050443087ad133226ac3258128828306d42e1836721f618fc3d481ec825706d41ae85c306ce19b40958980827b30bc36c8632820f034401a81b5036e0574365861b020d04ae1198253129d041e60d8817080d034602a8035036a06dc0ae85c30b720d9c083812b030e1b2c336861b01a2268a095c44f037606d42e18367025619b487d828101462ea40dd81b5027a020c3cd81ec827b1e940f6412b889e06ec0da87f513561acc09589610177028c05d412b836a26ac3d681b910c21b640db82590c6a30bc326812982a6139c4b480ef019a2f5a083c035036a06dc0ae85c30b720d9c36680530cda268c364861b01a3306c2008449132101560da81b70b860d9c3cf805502ce22ca02ac1b5036e057401a8c2b0b8616e402a88b70c3a22a437c86c880ab06d40db815d006a30ac02a8c2f0cba309c0dd87d3092a0a3c3cf81b9108a22c44528b2b0356210c45c832f0b02034445186770cfe22d4456851d0d1e1d42068c30705ba1cda02ac1b7037606d43e9803502ba014c45b818700aa193432588a1014622ac05dc0831751015630b81b7036a1e7c0dc884502a6139c45188ad01de03445eb40538d9a20ea01ac053030e014c314813d036e041c01a8143037606d40a087d3025222cc24a86ed0f3e06ac02a8157017614343bb87690ab2155445b88ad0d66139a05dc107006a050c0a08053027a06dc0da8129116617bc0ab81b7036a1e7c0dc88450b7e0d8c3588617116a0b942f885f3114e22740b680bb0ab2155445b84e7115902ee0ab80550c5206dc0dd81b50fa6125414786ed0f3e06e442281ab0ec21d8c38786fb0ee604ac05d866102ee22dc0a984e7114603444564177832a187403d416d836e06d43cf85bf06c6170c1b3818e82af06dc0dd81b50fa616fc1b185e10bce17a4326864b0d62228405188ab116a020c5e88bb9178a2ec42f885f30589014e2d883570dc6014c2e686ca80ab06dc0da879f0372211428e84c51169014e09e81b7020e00d40a181bb036a05043e981291166125414786ed0f3e06e442281ab00a622dc2ac830d0da21e3c3b485170a3a22b445a8679098a228c28882dd0395014e09e81b7020e00d40a181bb036a05043e981291166125414786ed0f3e06e442281ab00a619dc33f867d116a22b42e982e50a3a155435987690a220cbc17d835080a716e41ae813d036e041c01a8143037606d40a087d3025222cc14786ed037221140d585c306ce0d5c451830705ba05c428886cb065e186c1a8872d00aa1e6436e862d114209ec03e80530892094c4548073075904f608381b7036a16c41ab85810a221b8c0db8107006a05040a181b50afe22ac2c085110f3e192c09e830d060e22dc45181538cfa42a209ec035020e) (ReplayFast.packedGroup 6 0x2d32417c3050a9e00d2405c82f1922202c650482f88aa116465a482d81f20e8a415cbcd209e2ec201cc25903c100de12f81bb036a06e44d681dd058e07ec08b882b09c22d541d08039006e1f1a415c1bb036a06e4007806300b60f0400e83a117f620a607d80fd10a9209e17c823a904b06d40db88df00fe22aa40ec01d00b920661b890b2902f0d741b38252902b16c42dc9100875f06d40dc83ab075e0452409c1bb037221dc40e80331381202e22984571771201e12f913084af0d741b38256900b06ec0dc837b078243d4031474b837606d43a547f78412081461b47f58b62170c2f185e109051fce3a68bc08fd72d248278b608d4b06ec0da86a48fcb0dcc3f247e988e609da177c2ef16b60f2464c46a592b21a9440c80850fd51a960dd81b50d49136e29882f9006904a660581291749136626c84db00991c562ec87148fcb006c83d47e38d761a123edc2b5054d1f662ca85068f770b042ee86888f6f1e9409a47ad897a12ec28f85950a1509fe358827f0f5714a425c47a983ee0a4c0fc47a7842e09ac855420b805a09b40fa829f0415124637184910b2e12f23d2c5250a5612e2057c5d9015d0d1628f85730099068e1a2811903451e8e01181188f430074089479f86e6450221bc2950cad0d0e1a184368f370cec16c47998bbe07422c0c5dd0b01081e1608206887b0c6c2b740e7854612f425d80e702ba057c033843c8c770c8431d4795899a12ea085c10b00151e4617587908de3081482345cf8b9e0024378472b84c2077216bc26b14cd09c613882d68a5f175426a84bb09721634297850a81d703ac39580f08f27178c2e947918a4a44ca3b0ca71058e0a9c156876086633edc7cf84391b5d0c1e18383308f070b043c1478f81c2045a3c1c5dd039d1e0615590b105511dde28485070a420eea32dc65b0cae178487d44a9895219ba2bdc57b22091dd601482d503e11da600082c1054e081e10382a88ec712e400085db0a291b7e2f384750dbd1d8608f80d68ebf00ac27c813902250b162e682c48663147c198475d879a0e7a3acc5690a3e163402645158a2a43ca297c52f0d111d4621684088a2b0e5c28a84ba8e9f163c026461fa1e60e4c28f861e8e9319cc6cd473f8ce635d239dc67320491cc63398e668ddb178c0f3464384862a3a04cc09902c1038e0718642820f1bb408340938056024a19bc373066d08ae034822a85bb186c16e46978bb21a5a397c011137d18ce0358632898b01ac26242898bc60a221fcc02907f11cb60dc81b701da2f6a028c3e500a119c614f8670864b0a6419282528e5311b488d472586e6179438fc61b03cd0cbe2f2821d065d1c661b890de8e2b0884389c00f03a51a5e00280090d2d1c4629887948d9f01a423780270d9d1c3e1b991608e1711bc38545fb80d217ea386c2ad038918ce30d8632898b186c26242e3855a0b8a384c2cb13591c1e308829f0cd91a5e2f286968e0b0b1c36c4693897e1a4a058c18501611bfe2168db48df3090c11d46eb885a361a374d0950d111b9e37186c28dbb098432246d9830a0412367c3bb04560efa0a5c18502951b1630d841e8d6719cc7c346ad84c21ab2115c16f08de08ac36d413d847e04f2356c23915060772354c47902d11a5e5a7821503a61a5c0e8434186821b8a351c47904e6082a179c68b0d060bcc13f430f8c320c3a349c2ad0d1519de22b863c8ceb13040a94663840643aa330c2030cbd194612f86648c9f0c6c0bc464787824532322c245047119063a487188c7f0f3c08f8209007d18f613286648b7b0f3c2de4635809a019426684b688ef11dc233804c8c67154420e45658a861b52068c56501a118763398f1a8c2719cc785460d8cfa1b12304c4570c6d18161228aa28c0719cc73e46018ce63a6a2fdc16f0bf5103620f841b081a0da428a816c8bfb09244f845fb8db611bc1b4822b02d917c61e685b7823e16be102803e8b4f14e452445a38bb63c922d0c43105010d96335836505420a7c02f459f840607022cec455081516462ee85d51e0916262ee85888b170f1c1e8457d8bba15f22c4c5d51f0116162ea8f388b0717742ed8efc8b03176c7b6457f848e01ea2bec5d51f21159e2ee8f8a8ac317742ed8f688ab717746d14559848607122aac5db1b8114ee2ea8ee68a6f17546ec453584062022299c43906fd14b621c837a8a3b17746d2444b878e112a288c439032d01161e3839f008a065a278c45904ce1992262c551083d126612289e70381124e26484b6891f0914547448d88b20e8a244c5c90b8e194222ec1f503f20ba4118445b8ce6351a225c4c106f9110e1e4839e829f053c02f41e383c604c402d443b8ce63f4a21bc29500950d263398f7c834b0d240d244258a7212ca209ce3d0ce6390a1e8c4ed07410f2e27583a2826304c409a852d00bd0eb628f84de863f10ac525424f863e093a1c8c24503890d7e10181c286b316ec285434d87920e8219cc33b06710cd62e3833486730cf42e0433589ee1bbc25c4331883e1f241ac432f803e07da196c2eb02690cae27b83e502cd0ca62d7847e861f11b420f87db08350c2e16a82a68613098489843078ad215c420e42df878e0e8216ec54b058b06341af841e856715a4026428980420fa41de42818a721022134c3c706f908b6210837e8457145420f422981d642f407941b38782))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa8c08b81130ebe001c011815b062600dc092838798322f7c0b28b84806f005c2ef881703a20a3410a80af06de06d40dc81d5007200d4151811300460c4c19482f9006e423c5a4432997621ab45e643138bc242a201bc36706ae09f440b80170bbe07441468215036a06e40ea8039006a02bc1518113004609d400381b702b616c42e183b3022e0d8c3af847f05f20c4c01b8c60862706ec0db8455211e2df420180ab0fb90a3640b80170bbe07540e88039006a06d40dc831306c60d9c014906c84fb00e41b18367051a0fe413e80070002007430d841d083e0e1c117877f06510ebe3bc87f718d10ca613e8007000200e430d841d04ae16fc01585c3003a0a3420f85b109060e1c1fd83f90b7211341d785c70c9643cc361867f09a20a9c28182c707e62ec45e88bc1177213ac19443f3807209f4003861b0b860a3401585b1083e120c1d7864b0d8616e4000841d089a16fc00e838707f6171c879867f054e0b1c1fc840e875f170c13e80070072186c20e85b913ca11321c3c7f50e6509f61fc828d06e600e401a81b50372044c16382a3070e000c30d827d082e0ebc1f985ed0fea079a2f6c40f17622eb45e2853516d1103e1b3835d049a0d8c11381bb135a31b45a48c3718d22df412287f701561fe21f9c36306ba0d9c1f9822f0e350fce3fa9186875f00e41c3861b04fa105c0da81b9000604541b985bf0b6206ec2e1877b00b60e9487e850321860fca13ec039036a06e408a83f90b7e16c42e183af04fa18ac207850307e60e0425d440f8376170c2dc81b90e5e113213ec039037206d408a8387075e103c2df85b104fa0f042f68be10a06430c17745ed86c60fe41b38039037206d408a803502260e1c1518003075e08bc13e83c1081e108430d828d06e60be42f681710776171c0e9836706ae09d432d8bb10e962f0232dc36306ce08bc3f5865b18da30dc2fe8b7c8cb706ec0da87790cb6097c3fd80811269196e0dd81b510261ffc03f893c8bdb16fc2d885030bda0bbc25d83890ba50ebe30d85bf0b621ccc2f185030976170c2dc838b89a2113213ec387081e00e401a83570c3606d40dc8113054604541b3828d07f209d42df85b104fa1ccc2f185e10a0620ac25d88210d4909f630d80350b7e0d8c358827d0b8616e41b3844d0cb6176c35b868484fb16fc2d885c30b720d5c371827d089a0fec1d789e4870f00e40da81b9022a0dcc2df85b10016186c20e841f070e11b4281838b09751de6100820518990e2e1c587578b8616e42264387807206d430d841d083e0dcc00581b9022a0a342d885c30b72120c1d887b30ba50a360dd81b506ce0d5c0118069051a027c23983f904ed00e60dd81b506ce0d5c1fc8039070e008c034828d0fd2027a1c3c0390a960e1a3a9c8cd00e2203a3a5c673211e2f421c3c5bf0b6206d40dc8387058e1d5a1c3c7f307f226b41c3473d8fc2204403a88388e4319cc5e04085837606d40db80850e421cf44fc806f11b91cf603f808313190ca60dd89ad16d22cec39e832910211cf60dc83290ef221c2194c247179100e61fc85b1036a06dc2dc80390aa644748948067058e0ca206ac53101a91b4e3398b8c86530ca41c3cc650ce631d2194c9ad0fe506663a98b8c81ab1024205844f0109033e6548673197100e61fc81b50b8616e40dc81710072324463080cf0046045408984e1096a0b1c28b80030eaa2d541d083c10792064463e40cf836a0fe401c8c6103722ef40678113058e26b2067c81702e200e42e1832906ce0d5c1fc827518c22ef412f80d5096a324429881bb036e06e4000801d070e2d545c486d301561f1c3eb80cf103d03565de81b50b8606e408a801d16aa2e243df8824807303540da81b90332008c08982c70a6206ec01c872d9186028a28bc1bb036a00e414640d587f22df40da83f902e2317459681b90332008c08a84b500fa14c407a81ab11861d2c00180670e5a0354609419982e2205c1fc85c306ce0d5c1948275033205c42988427103910be4d69097211d109e298859c833320bc2988199176a1d445b4419982e22ee45d48b2701ea06ac1d48ba116d2035629881650812102c0a48147085e109c22882f905fa0664154915d055a1cf4832851701a920c68478c5c903b10240428b84815b02b403f88c48ef706ec0dc881c803300640bec1bb036e05f4482883100de2842369c59d17c50ea60db81b909a60ea2337c5e5152518ae1b181bb06ce06e400e877a84fb170c1b3866f06c608bc1ab827d0d4a2ec45e68b3b178a1b4c10289db0c56277a092cc5d194216c40dd81b70b860d9c1ab8bb9090609f413381250fae020446f46c18d82079a3aac1bb03721d5402d485f89c20e8242cc01521b10dae1b588d490af1bf45e44825837606d404280ab0e4102160dd81b5104a215c42c80750fce02144014859837606d40db87d7010a1f4a42bc1b5036e01cc0408071113d20964068071104920360dd81b7101a01d43ee485586c60d741b38357166e2e141e48b8290a3019c88e484b80ce056a424cbbd16aa27c45c4484596ca19cc5ac483d89da13d4663483396aa047c5f1480b8b62170c23f81bb036a0d9c1ab827b1016265441e807f14b904a60948bfa85df20cc1778c7890872e9459d8a71174107ce10a85e503e52106441887f0d2a221241dc2f9211520ce1778c85079a) (ReplayFast.packedGroup 6 0x2b402c85310066052c5bc82f917f1016601a82f903b500ce5ba80ad030a2c941ff836306ba0d9c1ab85310a9600cc0a3814b171e0be417d82a905560ab416383910386071436c80ff05c208cc27184e900b2021c068837e80672dd405681850a62052c17c82a905560ab416381c3038a03fc1198033010d021611b808516ea0394042836306ba0d9c1ab8b8916da05645c78a45172905660ac905681cb02140db81b9102e2e24072800301da056625f9039172903960db8363036a0d741b3835702b20be407290d312622e52207c2c301dd0216042842d087232c2042c237037606d4042840f1836101c2278c2b0a2e028a207c1b5036e21421fac40f07e911f60db81b909b62132042c47d102e0214658824704722cfc03f83f4810b205c2038409089e14c404280350bdb09643a24517848e27da23ec47d1779136e0dd81b910de01bc3e5447d881214c45e48727006911160c2814509b6051a207c1bb036a06dc20788a900de1fb2207c1bb036a06dc03a80730fa508de2078817088a03940da81b708fa10b43a885310a7208dc1428243188d11f60db81b919623104299876f0ab1111640b81b7088a2f8c65881650872091c4644445803206ec0da81b7085a1d4420385310a7208dc22780350486091c17c8c51198208f425e85dd058242e412c84e103aa0b1c04280a3001e210a207c36306ba0d9c1ab840f171208ec22290d3048a2e52222c23d04b206ec0da844516d2028c227809b1729111605686770296423c5cc853916fa185c2f48b8d08230dd484f440f85f200d42988b89081210ac5ca440380d21a721fdc0690ee10fe60dd81b5047a096439643f5837606d40db8947113e01c43f342ef837606dc41a8a1b00de242a148c1b70372211c038886e83b708f41328b990c32423c5be85e904760dcc5ca8245213e2de20bec2431451051e0c28146827b20f41d1412985822732056c019025202b45fd8b710862301a056c0ad027a005c00c85db0582075411f82a7058e0aa417c877f03f606f40be84dd17aa2dc409484210c660a445f781db174902b6177813d0032176c5b8835d06ce2fc419b8291049a090c0564291803204a4210863317de04f40be84dd17aa12fc5b882910a6205243be83f4815b06ec0db87d5036a227c00c80ad17490bbe09e801902fa13745ea8b71025210840b2863317dd05f62ed812908420e5c1c78003078204a421080190c360cdc20d844f074e0e7c5fb417189a203a209ec01916e204a45fa8439180d04a600c8b7102e22e9409e8bf507f227c45a0880500322dc41fc812917f62fc41d98bd5181e01ec0b28bef07e605f209ec01916e204f412182ee827b00642ed8bf1002e04f4177c019181e2dc403d817d00322dc40948bfb0752134425d854d0821092e121823882e300640dd81b502e204a45fd8069004a027412c8b71030e301a0b8c01902522fec03481bb036a2fcc0b88c0b08e6028c391809f04b200041254171803204a45fd816f17ee01a43148171003204a45fd8069037606d41b3835700021e1a0b8c1bb037205c400d872305de01720b8c01917e606ec0da8b4102e2113c0518259049707740fd877f049505c600c839f07460f242708bf515ae05c2094c1bb036a0fe409489d113ee028a0e4c5c30b7211220e3c65d144104a61fc83ff102e00640dd81b50b8616e45d281290c2e071c2f489e5088a07220e3c019174a205c0dd81b506ce0d5c5f9827504be200c0e3894287f300645b88247180d0fd600c83f917a90fce0da81b707e50f5e0da81b707e904962a6812483b7059400c814500ee02ac03f83d703b62fca1fcd06517dd0fd6033815887e71534194c06b02b50bbe227907e851b220c07c8a9684fb006460b8bb502962fd20e6c1bb037200441f6805c83330dc4376417d8ce62ffa0b8c0190e8620f45ff40af80aa308201cc4d509710066057803907f22df41ab835d06ce0d8c057801921a606d40dc800702260b1c0018755166e08040ef403987f202bc01c803505f216fc2d881b5037205c40be8b7d211e2da4011811500160dd4281417d836a00e41fc80af006a0be40dc800102260b1c0be4171815e05c40cc417d96fa423c28b8b68815f0fe40574125836a06dc42540af815e096401c8745006902be0da81b9015e008c089811509c2006401c8035054606ec0da80a3089e049461b904f0746315423c8c3c824b00d417c86f8815f006401c803505f202bc00c83f9007200d417c86f9211e30da08bc42d080d02be37c8bac806f175440c401987f2205c01c8035036a06e400c87a1001e0a8c86a401984fa00dc40b85bf0b62170c2dc836706ae02bc1cc83f500320004004802304ea11fc222811705de21542ec8313010a0ca208bc17d0d4a2da200cc0370b8616fc0da827d0072045c057839907ea00d41ab88170b620d8c0dd85b906ce06e408a81130546140c1ba800b0bba1e0c222822f00320c4c42a827708fa0274042882a822f205c01c803506c606d41b381b90006001c08982a303aa07342ec822e815f205c1b18367058202bc1178782815f00e401a835704fa00dc40b82f90b6206ec0da85c30b720d9c2ec81d5000600040028313088a09dc04e8481015e05c40cc808510ad02be4188bb8806f205c01c803506c606d40db81b906de005c2ef81d103aa0a3410a80af0766)) (q (ReplayFast.packedGroup 6 0x112406840cf80e201bc2028848818f016440b803309c2001c5508003037206ec397801906c60d9c1ab822f0f3203ec16c80c6815f171c1d3839280db102c5c4403580aa08a401a405980aa06d40db911c806b01540da81b710a200cc0db81b9006a01640368bdf192a005407684bf096501b6019806d01fa176c40c406d806606e40db885880b320bc02a4035815a015401981bb036a06dc0dc911d060a20bc8948007006a0b1c53880590e5e211202cc817006632445dc8b8516a207342e2910701a901562df80190b62016428580550b4a02bc02a85bf003216c402c850b015a01b42d280cf198e3294276896f03762e740da80a304b2061c66d40cf8b7e00642d880590a16015403685a500d202b40dd81b5019e20f41d1844f0146027c12c802515862df40c38c6c819f16fc00c85b100b2142c02a85a502dd021600887e480db16fc00c85b100b2142c02a8033019e01b40428129075205ba042c0ad030a13d404283a10db20b242d280f702ca1b4a07bc1b503761fc40dc885d06ba0d9c0e58253129501b605680cf030a00cc0dd85bf003216c402c850b036a32945ce808500da0ea441e87f100de252c1d98256819f01542df80190b6201642858bd10b4a1c82036cb9d17a22fb40b2808480ab01b401984d100da12fc02c80ad00aa329464a8c19192213bc2124055815a20f42d885b90aa600d417c80cf00aa06ec0da83a3089e1db45e0908701450156212805480db00cc2ed85bf003216c402c850b01ee12dc01a82f900da32940b7c673192901b6056883d00da05bc6198cc7197214e41fc416f815a00cc0dd81b507421e2c1e0844f21e6000c000809e80db02b441e87f300b216fc00c85b10a1600cc1b78363037606d41ab880b215217a41d1876d05b201b412a8cb88253016460c8387010a2ee207bc5bf003216c402c850b0b7212e42a940c781ee031a07ecbeb174210cc5f14059806601642ef8817025103de07b80ac81f70ebc5ad8b4504062d2202cc5b1003216fc0e48507037200cc0dd872f015a0d8c2e1836706ae05bc16c822703ee185c38e85e7019a09d487d8655089e016406383af16862cec3288b48818f02b40da81b9018d01661b38363044e02b402c81d901ef03dc07e80fb10a507660ec83af169103de05681b5037221ac07b893e83ef0d8c1ab801905b200cc2d883670dc609dc0fb860f04f60a3419482e10c5a0162146c5bf06c61ac41ab85b10dc602b41468765148e2a5c4e5862d0be63332146c5bf06c61ac41ab85b10dc606d4146895512e625c4316869519bd0a362df83630d6202b40dc80f9051a210443385f319a109ee05681b5037209ec440876a83ef170c1b3866c80b302b40da81b903ee0162170c0ad05c231c2194c0ad036a06e43b280fd01f6218a170c2cb19bd09ee05681b503721dac07e80fb10c107de05681b5037220a20b7c5b1003216fc0e48507037200cc0dd872f0b720d9c1ab85eb005a2b1422e81f7006a154c0b7872904f507de2d880190b7e072428381b9006606ec39785eb005a0d9c5628363046207dc15189e500660d8c2d880190b7e141c56286b10b921f8a0e4c033218600cc2df83630a960b842e486b909a21a0c35883dd03920e3a170c03313ca16fc1b1803304fa1ac400c83570b8e17ac3c086bd20c109f62f18a92849b001c02e423788123242114c1b5036e07be035911c83b70ab42ac40338eae00ca0c6c1b5036e0ca2059c1b5036e056a02cc95d01ee21e2019c033170202b401980590c66305c0c68bb5030a02cc1ae836703b614c401a82f9049a0ecc4718bdc83b700cc0c68bb500b218cc60b80b3047e021413e816505f22f741d982a90e1a30ea0c6c03300b2063405640b3806601643198c17015a02cc0c28bb5031b01a40b7840307f6063463c844f112e32020acc47d01a201c4072c0750f89016602c853100662e0463e84090862322202cc033170200d417c8059047503460dd81b7037211f442380730f8502ce01983f51701021622280ac80b3091c644403380b20d9c1ae8033015a02140c2825307e9021601980850c6602cc07484bf01a102ce042863300b200cc30d8363036e0d741b3835703722f64059800302b203b45eb84c101a314cc61540b3815a0d5c1ae836306ce2f6420d841d089e14c405984ed183211b4617826515460224045823f00e603e423e40b386ae0d741b1836717b206dc0dc84b3097e13042078bd680b3021431980ad06c60d741b3835700b22ea4034816f08060fec0c68c19089e225c5ec40598066021431980590006001c03480b301a203940acc5bf06ba16e40dc84df058603aa072c0ad003216fc2d881b5036e06e40768ba102ca213c45680f90a0e246a068c1b7037212fc0f780ed174102ce30d80190b620d8c0dd81b70b860d9c1ab81b90a96169401a841709c20be406880b301ca09ec24181f9074a0b1c151805d0452210a072c54b08da1eb2068c44f176240b45e6846d07462ee202cc0850c3606ec0da836706ae06e40c6841b089e01645e0816f080632541cf83c107920f1c5ac8cbd0036018c1c6809c80b3021402c816f0e99021e816826105f2293202cc0ad00b213bc2768ca480b3021430d841b089e0e8c3398ca480670214056836306ba0d9c1ab803316d201a40b7840307f606345c2844f112e2e3a019c63316ea) (ReplayFast.packedGroup 6 0x119c01383d907710fe621f804c813b027461443bf8a5219e484a82a681cb105c07283be8437086c153407188be01c2103d0b9212a1eea0fcc7a903f20b9c10343f58bae04a215dc2bb14d5054625a815101dd0fce03480ba87db00d425c43d789f6132c026409d857e027415342578c321ca42f38007076e095c20d41ef8d7a07ba1d9c5c70d110ebe29c859c87530f1c16482de874f118c20d43a5877a1f641dd439780ca12f2091c4a102450e561e4839d081613842988c1106f90e3629084b883d311d40f4438785860a9a1bcc2a906cf0be484743639a5a0d763398d3086af0afc1854351878e2e1a1a2c37506250d0e16c820f009508be1aa82d1045d0cfe22c863c8673391c194c6731c9d0c6616687da836308740d8404180d20102188c4bd061f12e4183c3bf0f9e163c2b486ef00990bde368912f09850a262ca81228357175c00882890fa21ce40b4851f0ae216540d5804c81ab176406a90c883a70dc43c9409d867607540e982e901390bbe280846b077106c62f290ab003e0dbc1f680110696017c25189c7011a424a0a6c42d06f5042e13581f081e310e412386268087176c344868b06de00540d880f105520a9c07982f7063a15ec0a6910b0216010a08bc457022d0ace1518b0883bb0acc0ee42e18bd620fa16ec2dd078e2e8a16eca7f1e5d06a621586ea82b7056c0d4815e85931384612837c858b10ac53b429189fe0a4203fc07f09790ace041803c852312f4015807e851f1724151860c81f712f407d84ba851b0c0c365834705550a1e20b84190b92000c1cb4019803242e213dc51306f2439213ac2a1086d069e2c981a684c707246c582471e0d06a619f81a88087010c09b42578ae2127c02641b9892a06e212ac2371ef2091c6cf4237848a090c6e542298bb60e3a113c4971311086e0fc87a905ce0aac103c317067a012a09ec5e500520b542ea80ad027a174a0fbc4c7009903e626880f883df12d434541e988ca01320ecc20103b9068e0d181a6839b39e41238d76839736742158da08393090c1228d9683773db42168f8283730a3c05c4129802a134c09441b78bd605b43e7858f0099051e0b28146806b045408d852b006906d62c98599097906be10b821b009506ae24b83eb072506762688128831b0fa4010805e82df186c3674129825212e2002c0050ba5057615582a706720c5c02540198032081a0acc0190ed104f600c85ce8253006428a412580320d0a091c0190c3d048600c84d881fb00641a240fb80320c1a07cc0190ec503de00c82c481cb00643ac40518032014206ac0190d2d034600c840c819f006431a40c7803211da05dc01905b902ce00c830e815f006438b40ad80321bca04ec0190631025600c81e8805f0064017409380320252048c0190125020600c809080cb0064032404f8032013a026c0190099012e00c804a80ff00642e383bf0b1e1f3c25c8335056501c621f80710006106a038c3d9087e106c1c98007163d01b600c802700d20ee43ac841e80b301a405d405580ce0674828403585d604e2019c01900220f7c27f83b9077a171c05790f3016a037424b84c70e9d00662dc80190b8601541ca8058803300cc04e80fb006a2da400c80b31676004457840199772015405680190b7e16c45e0850509da18cc0db8817177a031c068840900e601c4467403581f602740568035170a03540368b8d09da033c3b68b8880db2e145928055006602b42d881bb036a06dc2e181b907e60ea423f8b8916da1154036853102ba101c17c823d047601fc3e687dd0102048c188848b0ecd035607d8035170a2c9404e8055027600cc05685b1037606d40d581b70b8606e406a83f30752205c23f8b8916da11544c6894900da1fbc45582870622155c0ba808b10b61c04131812106a1035607d8035170a027405680190b7e16c40da85c3171a141427680cf08fe2e2422a8994819f18cc02a403581f6027402a80190b7e16c41ae8367019e0fcc07b85050a62094c01a4081815a03e41ce4035806a02b41fa80d1010220b406a40cf803216fc2d885c3102e11fc1fa80cf0102142c068c0ad07ea034407c81bb036e1cf2068c1bb037211f407280d081f70e64063803481ef063402a40c7836a06dc02a8531060a0572059c033015a06ec0dc83a9102e2e8408f8158813b06d40db805500ce056c05980c7102a02cc29880c700660ea404e801b05f203dc1fc8b8881ef031c17c8817037606e40ac80ad07f220ca06ac47d00e60a42067c1b705de203403980711195027602a80c705f2019c0dd81b5210e0272063c3d700a902ce02a8067016614c420180ad006a01540338771089e049409e40b38166015201ac055036a06dc0f78035018e324405680d509d2138c0678b2f00aa04ec0dd81b9046e205c2058421090a2e1406881af00e21f1206ac035018e13840198ad71929033e01a80c7015a03e41ae8367170a033c1298055006a031c0da8c9d048e15444a640cf815a00d407c80c7102e324482d83f4818f138402a8033015a06ec0db81b90e5e0164001806b102e031c0b3816d089e033c07c806d07ea10841c080ed080a20ca067c4e1018e05b422781670782015402c806b102e06e401981bb0e5e06dc06787c30f8a01b401d8075080a2d52067c05500ce01ac0b6844f102e01b40dc803303761cbc2e185b9019e))) (q (q (ReplayFast.packedGroup 6 0x33f436c8d1c84af01bc00380bb0186179c12b859906d63a2212bc37708da01bc00386c50a86186420d802b0176152422680db8bce16ec24f8507076d01be061846d0bce18641b983bb0e52427c06d825700de10540e683ac882b1054260861906e6174c1e0845b048a0eb222dc52d0ab510561e0837c875b16642908619047608e417c82590caa12942b2855480df01bc06182571d3a19cc74b425788da03a412b848280df0dcc2f386190ba6023406d909f04a2166423683bb0e52148406184c508fa10542108483082e15242a183ad02f6013417283e300de1d4c2608d511e86396405581650fa901be121806f09823e2a20ac5e701b611b40d983ba81b711b42f383bb06e618642e9909f0b321ca429080c3098a036c1f185550a861b5420b82f90842105404685810b463a2c1219040882b172c11d436b8ce63a3a06dc46d0bce0eec1b981ed0c32427c12885990e52148406184c508fa0ff434685b5094a120c20b817b0caa036c35f86b50ca610547ed8dbd1e423a24123836a882b157c2bc845a86d705941b584148af319cc7b88a531fc51556026844d0b1a105a061c2c301850e0610082b0818729ac06142578bce0eec1c0857881cb179c236906301c9030e059846d0bce155483180c301cb001c01580bb0d8a152428382568187179c059855508da18641dd80c300e20e0407240c38bce02cc2aa846d0e520eec26280eb0c3215e424180e501861e4415345f78472172e12382451b3915e62f383bb093e15c422640b380060004059455588da131430c80f3220a15bc2bc841684230f94026420f841e084402541e3859a078a24ec2d501590d1e122842b0c4d01d616087bb21720aa4357879a80e72a4425d406f80de1f7c039890c80df01bc03a8836851f0c0c15582a9068e0a3a231cfdd0ce63fa215cc6731bad06a62e3801f035207d410b860d05a206bc2428a6a835306a42f682a88353007c30682d10b920a8c242867d04da2c220afcd7f03523602098c595013d018600f860d059a18ac2e3815f215a084c007806108c60afc15c81250261118e2fb896b055106de01681b6841b080c23190ec80bf171c01083e307761274031805f2206003410641f78a8a14f40fb84b8811b02342aa415f8b96003c4e34061a15a084c030408d8afa0234677815f0a3b12fc0a9415f811a33bc0af82ad069e376c256c4bb0baa0aa435e82ec811b02346e5857d095a0ea46ed44ad8afa0f1c1be84ad05bd02363368db5011a0d3c6ed408d8afa14741018399011a411c6f4466d87320d3c6ed808d004201fc27081511b2e171c30690d7058e1b646b887a70c6712142e7415f82be15f21a7c6731bd1057e289851c811b361c1488dca80c3001c001806100b6023414a834e80870b0c02140e380060c144e786330aa2038c0af463b842e042a073c4bb05560aa40af80e70c75196e03580ba8ca309641254635840218b631a81c28afb15f40be862c8c9707841638745055518d688781de8c5b17546f0462b80520b5430640df81be05ea30fc02503f10bb6153868705da09fa307c285007203bc2c687a50a1518362e3821a8c17008c05342e7889e1c420d7c1af2155057601687a902ba0b9c15345f388b21e2a2bfc43102ca15fa2e7ca6b054e1716166804a8b8711641cf45bf8ce638a22dcc6731ec516c61a68d2c8b33186c4f24597840a1caa2c9c185023e0402238c471009906462d9819084630d4c118458f9e5219cc79045758aae3da22b4cfa10ce63ea22b1c6731e51157e3398fe68abb27d482345578ce63dc22a9c7070c1511ee2a9847b1c55154e12f82651f4d14ae29e804c8a531a143458529212914560038118851335b41218e20836f15a437781b680af00b42f580110f2e0f7c02b82890775015e02b8ab68a2708240e144e989d20a9a061c5ad0185095e236825686870ba41a1406d88de01b202ac5ad00a908be1a9822e8087137402141b7805a06da105c5e90415042e012810a85df00ac17742278ad6089a019c0210065141630b86de85af009416b446588f21192280c5e50ac509c62f4827086db0db422244e9803a008c25c86f50f1d138e01482d5023100ee08f803a890f0dbc24344df851a1b9a26dc523009912a62f2873a894f092455644958946112223fc47f048609146b840af815e0172240c49b090111ee1308e4085cb1484253804c832b098471640c5813e11ec24a40c38b7604b41f18504815f013429280c501860a74057412785ca049c0ca42a1854212a226cc455073d130e100872a839b073412182451af50a4e1498276896f097c1328fc0892b11a402643418b2e0d0219ec33d005d0bde2af82f689170ac46a082031a65049e8b68126890b0adc21ec2bd009505462a79057139e0c14894867f17a61b1c1a38617092103be16182a90072135414280ef02a210f2241c61b0a96105a23fcd65048e389223ec069004e02ca23bc00f003111d633f86c688cf0f24229839e88cb009c5f04463a21e070a22ec3cd0281111601685eb03e9056e2a6806b083211ac22f84bb097a056c28f85750099069604f81a5014110de001819d8bb60672126c00304990ac66938f6b040a3d5213dc48b0a26157413d82b10e8110967aa8f5d078e3d5a20ece1b040233e2207c20104063562071c32101c5103601482d50435101630d841687f7) (ReplayFast.packedGroup 6 0x154e35e82f2882b0ed427080311e560cbc68d83c900620e8479543b5882a0ed479c8f110b02154c78045819e220ed479c841521d9154e00c800f1036346a297cd1b084f00440ce4415858e42e478883b51e720b1c7808203054e0ab40e143b59e220ed478084e100623cac16080190e2a005c68d834d1e3d0fc60e4906a877f17541ba858d0a1607b42dd83f10a46154a1dacf3706ea07b41b5cf3d0dba3cea006c36b0586003429740319e6e00c478f8ad7076a17ac0188f1f084e0c1c79b43b59e6e00c478f84271e222b5c27b84fb09fe0c1c2e385e7076a0eac1d88f3d1e7e3a9416584d1086e10541c7804d094641740d28e0c860f13ec27b85db09a21054177804c806300c42138f370b060c1c2e384b9097a0b041df82a90d7a1a12183cf39097212f425f8307004216022c1c42700623cdc27b8f390032081c00784bf0b03054c68d40319e02109c01885eb1e223ce42cf82451e7500c679b84271e720c3c7528581036e00b427b84fb043614740188f3b009a346c25083e31e7a0da427c86051c19160679b84271e723c44101830f1d4a411c79f457b89f20eea018c031041216f43c880ef1cd90c3e27f802b061e02d2213cf37084e3c442f1802d04360b3416881b709f60cac04885ef0b0a024c58d851d009a126c353852b0af30af4535455b94e239b2213cf371e7e17bc1ba8585084e0c4c79e442781223a941308ac2845f0b042ee90b90a5208bc16a8343063a0aa21ecc4271e020f6477f85790ac9109e213855b1dfd15e62a585910b0615ae25e84e105bd156e2c885830a233c1c2888d8a884f109c784855b0acb184c781455b8b2204cc68a802100fe0cd427d84a10a3b14fc3ca44a1804201340f483e317c1109e78385830856101c78385830b8e113c22b84531c0e3bfc01383bb078214b46c543d98b2201442e481331a2a008478586731e0603a42a5807f0cf613ec26f416384be061a0a7c14f000e006c05d84bb1c0e109c780414f9dfa00441b78437001504ce7858673029e3c0c77f81331dfa0f3c28e80e91e0e295478041338062176c09484d115ae206473580811e0e13dc27f8f0907b204cc750865d04c609441c7811f094221ca0a7c3cd073200c43398f030bde2a1c0a084e10d3e1a4475084b915ae058c1df83f71df60b54542405d829e0172295c04b04320b62293c3cd079e36ea095c12b0a4e402c22a8ffa8a4f116422b8fec89b7163426d452199de350c2168d4c89f313dc0634471848641aa0d1c1a3022907e60fc82a688bf18342e9439387c6013209cc2f102710c9e193857a80e30f6422f807109f20e4a230c619082e118423843938b920e4a1f5c3eb071d13e60008003083617341dd419580d209940ca415b80d615343dc84192066056a1c6c5270719032602685230f55012614e84a300920322257c0270771116e01083b887b7396432e8e5687af19746e4428789ee13ec1ed83d7095e172414343d789ee117c1eb806f09750a1e27d84f707b612bc2e6828707b2116c55b428789f613dc1ed83d700de0a1a257c07100de105a24fc4971bb6090c7c54497848e09146d1448b87c201a4037804d01ba10620adc46f02b511b60348027034a0b941dd41918022148428f819088b700041c944158bb60bcc2b690c285df0f64879838f0002125c55b422ba0123e041248dd280db186c038802700d2010423786cf0db608ac036858d0aa2171c1778ac106a90fe680e901f0cba40621aac1a5019241341aa8be487b711041fc4135865a442409a43ad8b1a165420b43a780d20e9a1c1c6db0ad60102177c02b08de0bbc21f83b909f201321c0c04d00ca13f425e436b825a03ba12bc409095e40e20dbc5eb097206dc25e42118bc61f3c10883bc81ef01ac2a680f6828f122c158838104123e8a072c6070ce102ce059837a81870aac18b82a681673e2c21c8da280df15142954051816601440378007017600ac77480b308da01bc00386c50a6202ec01080c3098a11f40728cfd1a3a341c0a38cea81cb01bc06180b300a211b400380bb098a11f40168f431cb2407474b8fbd030a0b2c08f80fe816711b403780070c32106c210836b147e02ca06dc6731cc902ce028855f08da1864037800708361b142a18549005602ec06d804d06d6095c2f3853108fa039401080b307b60e0c1db84e10ce610521b5c0c300a219cc74e4257818601bc01580511cd211b4037800700a2186420d84210bce28fc56a802b1d9d01462f3846d00de001c3628549005602ec30c841b08420084016825706d613841db83c100a202541d6867308b60dec765445b86f634fc7d085b71fb10eb61d6837b1fbd0eb61d6845b06f6351a22dc11f06f63f8c2d78fa8875b344c77986751da50dae236806f000e1b1401580bb04ae179c29884c508fa0084016836b075a1054763842f1c09105626284151a4a34140a38cf2882b105425984c115aa390a20ac5930966130456a8f28875b35547a38e5d0b263bb21b5c46d0c3201bc003841b084202ec010802b06e60dac1d686731a1e0dec1e781ed1dcd0eb61b5846d00de001c36285430a9200ac05d86190836036c026842101ca0084059847d0ce637f47658d0f07b6177c6c185fd1d650dae12b806f000e02ec010802d08da131423e867306d60eb41658a7086d734dc165836a875b2c542c98f1286d7)) (q (ReplayFast.packedGroup 6 0x3d3470b812d043b00941358ace8417017c105821d0ce63cd2072c02d08ca1a8c07286aa843b017c0a786730769082e309805e82bf114c09cc3a315de102a02fc14f044a017c7908f031e823d1c09c8f2d02be1034753415f878e050209cc32b1e85017e006805f07c1026e29f84ce80bf0894006814f00be026c09c8a9f1e4904e60968361081a00340c681390c1e1edc0f4820b004a057a105c3c718ce136470941e998ce15f20afc00d04d61e9c0fa82dd07ee0a6422381c9142221b4215842d02be148408f8e6e82730dd485485d302720efa04dc2211df9017e01681b7043613dc04d805f1e4a091428e812d017e38245518f27032707a4105405f805a086c16381b709ee13ec270840d0a3a04b40c9804d07d60cac10e8e6f14e2348410b805e87d70b0c26a84ac83270dd485483bf005a086c0db851d025a02fc1958e1303922a8a05fc4fb09ee013401684f904d602fc0c9409b836e13dc27d8efd1e0a3c1c28e8133009a34541f18369089e026a1ecc4530f150cae0168498844b0cac112814f001a0f647908f2d1e86026c22a84531c1e3d1435581fb0cbd0f6600683d907c33ca46338f5087b317541a2800d07b23c947938f1d209610c46c743d98baa0d1400683bf001a0dd40f3814f027304e40c6845318ce1e2c75443bf98ce3d3a195c14f005a089419584991e850ed601684991ea10cae0a782198656175486b81b70126147427d8369009a126c35382190c6508961128f02872f01341f08268844b3bf40068f0708560dd400681ed1e1208948258efe844b053c006809313a20da20fecf330dba3cc20d5c4c106fe12c40fe418d98ce3cc20a7c14f1e3608940a781ab031a3c5477d8f1714a60dae2138d168357053c0d5832d8c3a3c4a0d5c32d0319053e0a781ab067a19cc0d5814f031a00341cb8011033a3d04101836a872f0e5c56a83b5077e347c68c8d230cba114c1308636877f27942ed820106d613441dec4bb09721ae417943b59e923d3c2cb8d20872f0c1c0fccf411e86080c3c28d928357053c0c681ab1ea22b540fc41ab831a053c339800d065a0e5c68e81ab06963cb42108ad520963d121cbc20106d72b543958f44865b003454980c989a2175c25d851d0a62151c35c84090d0610841f580c8861b12ec298905885df175c26882ef0101053e0c68f0b061a0cb47828377060e3bfc09984d1029e3452183c30715ad0cb63398f02861b175c1b7830c843b0c3c6338ea8831b0cb4786818d043a3bf479182c721d90cb60c6832d1e163c6c19ecf4d0cc23d42196c673031a087419e800d065a0dac16390ed1e910dae1228c67068f167c7a0433d9df63c0c1ba83d9061b42a411f418d831a158c006867304c73d4412bc42b04ad07f620083a2831b06347858f4706ea3d4478d81ed03f31b747a9418d831a3c3479083751e4a3bf4122823904c207b4793418d801a06340fc8f0f1e263c5c1ba81ed04c63c620fcc21d031a00340fc82c7067a3d0c6118c1f048a070411c81ff03fa09741a3823b061a1cda19ec5d5068a0cf42158245068e07141bf86cd0d250cf67a7826103c1098e229809a831b0034131818d065b3c4c18dcc671e2d06361b881ed031a319c36e8f4484d3009c2bd83bc831b0dc40f68f43031a3d3a131c3711df607b411fcf0904c2098c11c42258ce63c4a111c3c714a9088677f8f0708560dd482583d921523c2210fc8270555087615582f904c608ea0fccf031dfe3c1c215837503da412c78441f38dba3d420e1c6dd1e490636130809115863aa20c5c2ab05f224c20bbc2ad208904e6014849c825b435c3194119802a176c16190bf09ba03cc18d90e712050296007822102d205dc0c6808f0a3100c609682d8801b00343398f3e801b029423b800d1e6e12f4052803101df177416090b905521af42944031814a00c404ec215058205643c182a912d62d3a018cf3f00623c42009c013013900c668d800d00623cac79b8ad71e3e0f2407785e11e7a04640a08ea48233029485c82c105520cec1678bc30096087c835823f0f0503be79b80a505820aa400684bd06ea1b02052c0a51e7e3cdc00684b900623cac01c8ad709923c7c08c80ef05aa0b341968ea509ea0e841e083c71e7216142f2821d03161402077cf37001a2b5c78f84b9097e00c4795832f01dd046600680311e56346c1e483a109ea3a942718139061502967808f111e7e3cdc00684b9097e00c47958ad71e3e0294077c2691e71029605280ef03f6089411181c3055a0a9c154833b14d6012a077c0ef0bc20daa077c0a50baa3cdc00684bd09720dd40778f37001a12e426483ef072d03be30886790d820aa2052cd1b0402077c0068f37058e0b2c75284e909720a9c0708118801b029478f800d1e7213840188f2b1e6e2a1c29740a589c2003479c803105be3caa006c0a501de0ed4280821d00623cac2f28f37081a0b3427085d5001a0efc3db84bb07420f040c5c0630c22049433c8a6a81df029468d8791076a179479b840d1d4a062c27080ef0ab507c6861858d0d7214fc28586830b76136a0c5c2c7014b42e405241898426007c0c5833d03e102b60f9833d0311029679b83b5014a3c7c15580f90bb61344056866f0b01029678082a7055a0aac1da84151e72144c68d801f015a18340fc85e91e6e0d042c080a50b0719fc36145818976) (ReplayFast.packedGroup 6 0xbec083413f8486156415282348117022c09f862d04060804676864319fd04fe0458031027e02540ca8289155a33f20cac1950c8633aa0cac20108860f240ee418f9aa61b746a8413f81160dcc3168201027e07b41c382c3058e26b48278d02827f18b4100813f098219cc1bf8cf30872357a09fc17d19c5022e0458031012a04fc0b1c17d1ad904fe0188095011626b412f82c70c8a376c0ed82a681f7127c55140958a9612ec25f84bd09c20e8c1bf844f0842120a045c08b0c5a080c217817d1add022e045809501d711fc514409586e607b43398deb02c6409a045c031011611fc09f81c4811713c422c905d04ce0e8c1e5808b058e13840c182a70dee0ab42ac8d88806302540ca803102de014430d83730ba603ec07582030afa1b7473040fb84be1914898857c812b063c018c1950c36178c01882790db610840368051012a14d41848dc30c6233c204ac0fb0e5620246f1406d8c3601042a4838308de1b6c013806d012a0ee213cc031032a178c028829301f6426c3958e6081f70804207847119d900c60ca805103ae186c09d8021006201a436d846f070601042a48109009a0f9c1dc806d089900c60ca805101f600c413c880708fe41ac39842798bc609e413fc6731cc509e62e3873908420f7c01085e304be426c0fd8ac90c8a02a46f0824300f100c60ca85e300a2075c018847b226236fc3218e3e81d711fc0e0403181f606542f1805103ae04ec13f8003006209e410684c101d635bc2478de081d714cc832813f204100c615d82c3217e0e1c075830305d600c213fc5e300a21c6413c827f052714d418488071ae509fe26085e30ce63794299902284f3180413c866308fe41aa13cc8071be5070e2108402832b0954514418f86e61c7a07dc1c301f606542f3818f0406021c4048ddc831f178c2f38dd908e2405a084c02108de0f8c25184af031e06940508109033e0a4c031423f810e3fe20cac0fb1b8e065429a8ff483c3006c537419581f6371c0e185e108e23fe209fc2ad209d033e2a5813f0c36107c3e483b108d6033a09fc4f7092503ee2a581c30c3603ec25e84bb0006001c28f8195027e179c2f180b507620eac27d841709be03f425184d50cfe0174153840f0e8d04fe0e181950a9612ec25f861b01f6000c1f9813b0dea067426a80df047e078409f82639ad638ec2998e4a827f097c09f864d0d8619fc1bc423f897612fc2f08dcd1fa214cc7fe41e183c23fea0cac54b0976186c07d828d07e604ec37a81d70c5209e40f9819509221b2c841813f84a204fa0f9c61b0a9618a425e84bb09f6137c33f904e83870dcc30d81e7038607cc11f906b048a3fda11fc16f047e41ac1228e58847f08fc1568378847f15644038dd8844b169427d854b01d2186c1b984e709bd07ce19b80e90d02413a09fc255118a27f409f89428387186c1b981e7038607cc0b780510406201c4048d7283e7070c0f9820303f3197c7fb41f387e6080c40388091ad507864038e4c83930e2426584608387070c7fd8ff50a960cdc02c8e491b92097c0c3857c8387075c028816f202e39841878ef1204a12dc561418d8266070c02f81c9031a19cc78581e11ea617a478d41e18ce60cf20c6cf0303f206320e4c133038600340e481fd08a63c0c0f08f131e8e1e2c75382d5043e09147a141e186123d020e4c05f039219cc0f08f350bd63c6a0f0c1f31e150726099805f039204cc78181c303f1072678985eb1e59063678985e91e8905362708ad68267063409981c300be00340a681e1044a0b7411f85e9025a0d8413f826309a20ecc15681c90389098e7948f2708a6098c121821f05aa1e2c75142dd85ba0cb656b830d89c22a1a16eca531e49098e6c7819d0022339a11fc36b1e19078679190c31e9214c43508d94829b06340e1800d03c20f1c633814d1b2d07866338f48831b04cc0e1800d03c23cbc0c68f1d033a3cc40088d19044236420f0c1330386017c2e3800d0bd6078478a831b1e1a08fc78b8d171b1a0886104878483c3017c2f381330386171c0f08225044108fe2688ac0844b07242cf42219e463d2c2688ac10986347a0f0c00d00be04cc2f383f1077d04ce0e18f0500be00340f08efb0bd617a477f8f090266345411084271df90886229906683c3070c78281331a2a109c0e18f0500be078477f85111df907862f3823e8387070c02f85e5065a003402f85e10bc6070c0f08f531e6a3d1c0fec453081612c41d141e180be17840e181fd044a078400641fd80be178c11081c3801a017c0e185e50bc2178c13181fd0416430c7a785310d4236620fec1fd1e1d098e77f8f090417134418641c38386163c02f85e104163d4c112c6731e89082e2f2832d001a082c1318f46841708940f0c26104160782112c5e31e6a08863398f2c84171a7c81741c380be17942f0822104163c340e18f268417003402f85e30bc208941df8c670416365a112c18d1e39088602f85e30bc2003477e8eff1e12362c105c42d209507c627a876c8193176c094405f80be19cc7858a9f1ea1017e02f814f001a082c064840d03e23d1c7538ad507b23d120f8c40d0bb6279426881f115ad0326105805f001a3cb42ed84d113ca03241de420b829e017c110820b153e3d0a110cf0304170864183405f80be082c2b1814f001a19cc7a8842b081a3aac27681970eda)))) (q (q (q (ReplayFast.packedGroup 6 0x7be54f8fda831f01641b8808503da178c013818f208a0c7c156904f2035074e08781ef046a0dd40f681d283df021411f4169821e021402c81ef054a05a41f4844f05620a4e2f1829285bb1b0c1a086c8856336f420384311fb50a960f780851f960dd404381ed1fa107be02c81ef0bc60fa414282938a3a09a2142c08504ff127c51441ef821e02140f7823f068a319c0b9808c847f2a7c7fb41ef847e074e0b980871b9905ce216875118a60dfa087c031021e2a7c7ea410f80620164042827f050a009c08780f50406185c38e817308ca074c1e083e50bfe0df428284bf0102141a087c1ef048a0704100810e850b3524100865f1fdd043e0878d4a84ff0214018805904fe1aa40d68fea84ff00c4101416b82d60bda0f7d0051fde024477040cd86de41da042c031031a07bc0428673010e2a7c140842104fe185c0668fe684ff3f941a586351ab909e654f8fe484cf2a7c7fe4235953e3f3a101ca9f010e403a042c1ef010e2a7c01880850c2e03347ea41f3810e404a0f7c031031a07bc29c87510b4e0d3a0f7c03102fa0ae20eec40b09660e6c1be41c389da1db20d6c37503d9069e163905c8347131c1c041979bf2319c7004035805602d427f85470972068c01a880106a6069a09bc28500720fac85f82c303dd049e7f880911dc5043e6a480911a1904262f182ee81330f0442f409588aa04e203fc02110320cd403f84fb0941022630b80cc810b19cc8094059885e03aa022d04506be0f52018c04507e6011401880590a9612f40d684ba806300c402c80851c36097c2fb8f6c810b02540224059810a01142a580b500a200c40f980591d721c247cd408580620222022c1090062021402280991e0504260188085026e022c78140318212026408483f3006202140878f211b26186c12184711e8a03341a3410f806202140848d9306e6043c79684711e8a100c21081ed032e3d02087c24308fa070a084c08b021e152c018812702120772087c0850062043a0eed0c31b1d06b6270810712de120a093c08b024e00c404281ad03ba080c7058d6300a2090c8358e148407152c30d81d7051a0d9c3c041dd9e5a364c0288243038741ac7a241278116049c0188085035b02540874127811600c4042810f0a9602d46c886431c15043e70786431b25038e04c808a810b038c045808481c70264042c0e3010a184a071c10f024e02662a884c500d20dcc07183050132444a0cac177139d049e042817d0e91043e04580850e92043c045c06b0aa2131430d808a821f0214084c373048614d483586431c2a07b4708408b81160c14084859b0d950426894830514ca0582045c06b0aa20dcc0719129060a002c0878160810b12ac022406d8a663de202cce1d00a2389a022c03100b2075c09b806d008a3da4034861b06e6021469680871f1a100c0668f89035a127c1288205079a3e3c4da9047070a022a02cc13700da011433981950062021c7ca8f71010a04242018059084210fc22085491f3201346988da9048e143c10283cd0bf2410401f83d1024d04266978205079a2a1c40d803f07a21384163811d0f463ae2045d03d1d650116045806d026e01a4018861b021201147c44109811600c46d18377026e186c0438f8d0bc2100c23980590a863e2c22686670a2e1952045c19500da04dc03480310c3619cc0228f9480db04dc01881dd01163dd40368f68811704dc0ee808b03ba00c40eb813b038601440368f6f02120ac4395410980da014408441c380620d22045c0310c36070c04580871ef5077601881d7027607741018f891eea01447c682350b2e34b211ac05106ee0422101c1dd06ee00c40eb861b0276021c101834900a21b6c2108631021234ba101cf7700a23e4a0ffc6731d75042630d80410a920e0c36d8069021211320eec0310c36070c7ba80310c360d240e1c5e30d9d04de0188137085e00c42df41379c42368c12f8136832b0dcc04381ed006203ca09bc031030e3e2a090c0871f1903ce3398f9a81db10bc710408b8c3601442f08a931ec902262178e1c806302241f98031011603b430d80f31bb2080c24f81c081e703340ee40ed81da022c3398de50cc237a2076c08b0062186c0668673010e37aa045c031011206541f981c30116070c1f9806903ae0dcc09d80150576078481e81ff080611cc02c843f0a9215bc09080ed01e60bc409b90f309121b8435f85868387090c1f9861b019a41ac04281c283ff01a41b981e1010e070e0c784a72035065604486730062090c29a906b032a021481184a71ab5065630d80690ce60dcc0668195155a35820cac34b03c210848208e9e80630224018817d027e0fcc6de81951bb20c240cb81c31bb906561f9819503bb021c6ee41958bde0fcc1b98537062504fe0be8673145209146f4408b848614d48358e95202e070c8204089811210bc045813f041a35ba09fc13f032a14d40b88e56832b14d471f413f8a6a09fa083c43f0ae20e2a044c08b0c360224217813f020e03340b88cfd0986396a083c373083a1cac083413f81160224217813f08fe06540b88d6c832b0d2c210861b019a175c83590411cb604a46f9413f9ad2090c1b9906b020f07b47204089811600c4044873f0c36090c83586731c86033473340898bde0dcc12f909b135a19140ff82c7027e02341898de708b21d6c3fe808905fa) (ReplayFast.packedGroup 6 0x7cc2f38123051e1d143c0411580e2017402c802b016a1c2477180fd8582413a05ac0b500b101c64f1805880bb016401585dd02a20b0485c80b5001a03bc1548529058e12f435d84e1016e1b6475f405980ba0164038828703ee12f202ec0590062016402e805101d216940cb81db097e0ec47aa822d0905017602c8051017603a42d28045032e186c2a581db0006001c25f84e109ee13ec27f83b10756137c24180fd0842128c09b805d06fe073202cc02b00b2045470f85e7061e3ac40a78f59061e3ac43848f86829f054409985e7029d04560158059022a011409aca9f1f6d0166015813500b23e1401584ff036e3d6470f81510dea069c8424059826a13fc0db8058826b05440158133026a3e1470f8f871d6206ac7ac82cb20b906ae2f5814e826b04cc09a80598056016209ac1ab00c700ac6fd802d0bd6086c16381b709ee138409b81351bde018c5388cfa835700ac2f581b709c200b410d82c70db23b8c13286451dc1065e2a5861b06e217ac2d280e909ce0b7202cc19300b23ee43028fb6832738bc02c8e1e82431ea4170823120e103066a38a711d1d00ae09080b50326065c060802b010e380a0cbc121178603d401581d721720b04154830305b20d0c1b082530f05065600b819c816b024407780b48327278c090c02b008a030409080871c4d048601580450bce03047128c6702410306217802a806f3f8c0b98de4806b16cc2d584f7042100ae01b802b0bd600b40db821b09ee425401a841105820aa435d9138806b00ac0db84f70bd60c3c01b822f026a00d4031c1b709f613dc096851d042e01341f180c100c500d601585eb006e0c1c1178193005a086c16381b709c20c3c1ff8151031a00d40d58197032a07a477b419598ce3ab4302819483d33adc77a8d111d9e115c13283cf041207a20d5c02b0bd605441ff818d006e0c1c117802d04360b1c0db84e1061e053c0d58c671be229c46804215859a0b440e9804b06460aca0f4c5f90d1e18e201ac02b0bd60c3c01b803503d2319c76641e9805617ac01b814f0656388a0c9c02b022b06dc27b812d0a3a064a01ac5eb061e3d2472f814f1ddd00ce025826d035d00ae0158035061e00cc05a85e71c563e9c2988432806b054401a802b006e07a408a8ec518f63b0a0f4ce2b022f38d40ce8017153e386208ac11715ae134418390c3075614c42048421045100d601585e7006e0c1c7d289e3153e3d52015c1e9046a173412d86f5042a13fc01580b5022a14c42a3853f0f4a013409b803507c6230c22d421583d208d42e6825b006e085212dc54f18020c1489482418dca1b2a11ac1e9006e0c3c0a88215842a3b046fb8ec51d86115c13290f6842b0c6c633821483d30dc42f38137061e185c0f4851d213e01fc6338e851d863d7c31f8d3883d30dc42f381e9215108be26a803909ee0fac1c382c30dd1089625c8647076d04a63c48431030e020c59f41179e1a19dc7d3403389fe0a440198c01025200d201bc037013a00dc2ec8116843312fc2708760822f04241a281171c563e9423d8fa71546115c5904117806e17641a28c671c6a3f1408b8db4814b0dc4010800f014a002a01bc219006d053e01681b70436138438240378212024401b8ebd18ce3b0a01bc109040a0ffc08485e302a2053c01b821518ce38ac3028fa6842b3f1433b8e34840b3d7c6338f548407085411741c9898e0722100c5eb06550776174852a837f16a40df41db80a208920c8c5bb032107662f5815c83a7435c2e740e58bd60392091c375215101c621f8070808b06f402240d989ee0362000c1230002120455a412387ba175c0918af6839b3af469987611cfd06fe2b680fd097506ae6fc8ded14e233e20cacd451d1a29c4768418f8a821e52090cad51c3503b65c38eba8037006c022812080370114076801b08ca0f040ca8045031d068e24282a6832b006c40c80450ac1006e022801b1eea3da41e3818f86f605ee2158f8a803701147ba8f8f00363acc0228031085e3884087818d1b46010c73b857f1f15040e10283cd10362a1c01f8333058e138408e85152079006e02286f11a5a011400884f505961db4710801b02060e8408e83c10ab905d63598f7e82d302d429f84ff07f6068a09dc4bd097214c425f81490efa4192022ca9f041a01140be8de0821f019c011848702f5033603380cc81b3178c27d8396810b0fa41494045810a05440228059010a019c06685d706de0c4c0ca8a9f010e3572022c085139e0b0c13f808502d2011406c818f021d036651481cd098206ac0ee4045810a273c1618169010a063c022808501af273c156849f038901160878085139e0ab409d81bf098207141bf82410852108c1be80d701b2146c0ba8641008906fe04289cf055a07340e24169806205a4042418f83b6273a0bdc305139e019c0cd8435064244720b4c9cf03b60ae46e84085806205a41428085031e021c2eb8345025204e42288427153e074c018818d0a3a2b5c26882511aba379c1218cd519ae13840bd820103b205940df90410742097412d88cd055e09ea0e9c6351a11063e2eb8345040505a604285d7050a0d14084808704cd0216042817d021f2a7c6e04085810a043c1428c6702be05cc04683451bcd043e0188a9f02fa3752042c05903a60214049c5e30a3a024c134408583a605a40878085031e)) (q (ReplayFast.packedGroup 6 0x364759878b1f1d036669684530eba04f47c440938126032e33980c7810e3d8a049c0bd012602ba060c025222502be2298673112e3aea049c2d501260e1c30140938106024c16a813d05560be4229875b19ea1d74711409381960b5405782ab031a0be429c8673012502f60418f7f01061aca053c65d014d020e05e8083017f175c2f28336817b05c4018808e816b03cc7c640af8046066c15387c102260adc81d408387320ffc0418096812739f40498f0a8107010c04140a788b21ff2041c0a702e2020c3398f888107038c0b886731f1a3e2c32e861b1e0639dc1288da3093e0594041866b03a6234c190817881073c0c73b8da302ca0d6c0bc88d305421a6433482970faa232c21f83a7118a020c71040a781c6026e7ca8f9b1f32197430d8e7d1e1636a41288165048e04b41ad817911a60a8434c8669052e1f54465843f074e23140418e28812f025c7b980311ead025e04d8175014e025c7c040a79f02109c56b830d1a55026e01885b90135027e7b88e7d08963e5204dc0311eb605c421280911ea9025e1d48f66812705246d4409185920e82047c5b91eb5020625f80e880ff09941254071805608046ed40639f7619cc7d9402180220f7c010802b0f2e0eec2ca83a50b76018a037c4c11cf9018e29285b3015d002e00883df004200ac1b8816706d216540c8800b0a0e025c04785c1021a1cba00dc01b008a3e2201ac80903f61944222402b806a13fc25e809101de00aa01ccbcb0dfd00ae01a84ff097a14fc25c84c9070200ac01380c707720f8c0db807101221c7401c8063008a3e147c085971a55018e7da8d351eb2294c7db40398056009c01a84ff0e3a300425e81b7007214fc25c84c9018e0e041dc83e302d214c4038809100c6011403784090ea201d60e58da480df051c3958f6e80c702d43a8809e806f1e240dd8406806b00d40848036808336146728d7d14a6361a01bc151006e171c01a802b004e10dc268851d15ae020427c84fb07560694251838e806f0c1c01ac0370056009c2f1831101b201d4037802b004e00dc2f1831101b216d40df803500c6010403f8d4f1f0e175426681770d1501fe031807f014e018c01b804100fe01bc01580270bc60c4406c85b5037e1754266868b055a319c8228d5e80ff3dc454f8fe6808301bc03f802b004e00dc2f1831109c200d4031809b1f76024c020409b8056009c037807f00c600dc2f1831109c2026c05e81731b7102f6015802701fa00da04dcfa9017e024e163821a80ff00dc01580270bc60c4404d80d88083353c7728a711d2500de0498063045e0104037807f017a00dc7b88d471fc6294c7f340bf81823b4a05ecfa91f863d8c7438ec70c7e34ea037c47700dd00de05e80371bae14d4806403780c6083401b40bd9f0e029e0b98da880c700ac0138063014e178c18880d900eb02742668074814f018c049c02b012603bc25e802b004e054400c82c12172278c28e800305520cec08884f905b2029c1b0827681272f0c18c90d7009617ac16b40638056024c05f806f00560404232838d07fa1294028847900c6011430b864904b202f40c380fe817f01bc05f8062820301bc03180450202045409384b9097e053c165808710363e4a0a7c1531d69049e031806f045e01140388101022a13840938eb102e635f2093c2cb010e29c473d4115810e34ba080c0871edd02fe0eb8147008a411c7564063817e018a07ec5e3062203642da81bf04360b4404285d5099a0af434540bf812600aa042c5e3004e086c16681dd009609ac222406380c601c403f82051eb1018e020806f010a01fc0be80631b5d021603f8d331f46294c7d2407f8056009c2f581b70436147405f812c80df01bc04280fd00e2011407f8c67010e147403f8f8481ff05cc7c140fd80de01147b685cb04721474130807f1edd02160378085017b01c40228da518ce3682042c0451b3901be015808500dd027e0318daa80df03f403780410056009c6d78fb71f3e0cc4123837f097e12e425d84f720ae14fc10f8065026e044427c80bd07c60b6c126809e81fb00ac1b8806f01fa078406783ff01fe054409940fd80de00ac033822f01f903fe7d28dab0afe39fa07ec0b5019f05cc03140b587fe04cc22382511f4a36ac73f85cb0862059406f88c880df00ac01385eb036e086c3d3806f05a216d40df8485099a0bb2031cc671b6901060318040814b113c1e08b1a806b00ac01380350bc611bc3858b1b09f6122a038c02b00d211bc2a586c480c7063c01580f70a9a056c0378269218e12ea020c04100c501be015802700e101062e6802b004e01a42378041083615140d284a300de13dc1dc83e706a9018e015806908de1b3c38585c909f611b429e84cd00c61062038c31109f613dc015839304d1016602c8d3080c715dc179405d81fe1a7c08040598402357a015c02b0a96186c028805906e2177484f80cf0006169407482dd0cfe2d4c19281d480570164015805d00c638bc03880fd1ca5018e02e80b500c5017602c819500b201742ec85e300560e6409180a5022a021c0934115814a016402e85d90bc6048c015870903e5029602e8059013a00ac7cf8059013a17642f1812300563ee413280a51a6a024475f81510026003474186650b26113c270822480bb045402e802b016a3b9202ec11500ba075c01580f504be) (ReplayFast.packedGroup 6 0x9fc034409185aa087a043c0490259014e3d8808705320a7414f87af0f3a1ef4122824300a5021e0e9824f05461ebc11987b481070c2c171877480df04fc037407582fa37a2037c349003a17a420681ff09da00742f4861704e61aac096829f12de1952036c5e915a901ae0058f8c806f00dc3874069803a3dd2033c17d1bbd01767748ee714a6343a024c5e5043900de2f480368077176c01d403780d211cc1398037080500ee26b838e806f0094050804903e9002e005802b0c52007401b80871ead00de314801d001600ac0a88eff006e387437a805d1ee600ec33b8eae807718a44f5840d06160f4c1a085cd007610ca02ec02b01d212fc6cf817100da3d9201bc6290016007401b802b07e63dcc213803f81b23d9201dc531007500de005802b0c5200740a88eff1ce634a401f8eaf00aa14c401b8d9e80ab12f410c84ba807f002c0158629003a435c24881511dfe39cc4f5840d06160be42e6803b0a6205246cf403b8b0612ea01bc16502921df434d400b806e03f404180371efe002c7b48e770c52039c01d805d1c4100ee0ec8f8f058e17ac2068eb31efe3114624807d0076019c696403b94e2047c27084f309ca05b40b3844f0782101c01d803f085210b4211806a806f021c31480e70106002c02a86b3006e16e4033c5eb0f4e04b202ac08701061acc02a800b010600de2df8457080e00dc03a40558b7218a40738055001619cc7b8806f1a62054c7ca40558bd6103486b85790109002e00580fd0196002e041800b00aa38847bf805d98f63e2a02ac6731c523e1c7cc81291b51000601685eb07ba19bc5508ab5074a16540008992801701540418f7f1cee18a407385eb081a3acc7c5800b1f1e34b408f805d0306019c02f857f1b45019e03389cf060a447415e818102c1015631480e70bd6020c02a805f0ce63e1c7cc85a11b51015631480e70bd61034041837100ce208c02a844f0ce63e1c7cc87891b51020e018809101063d6a048c09b0c52039c048861b06e217ac016845f081a0b1c07680d11c423acc13280b081a3186c31483710bd600b422f821506b60b4420680ff035e096414a81e30006034422781ff0cca16fa07fc6731ee201bc698815301ef1c947ca40ed81c6159204dc62901ce00c430d837701363d6c2b080b68137020c31480e701c6186c13e867301350246018861b0121015601685eb02da01543bb40e7803a03861a48f7481b300ac6338f78812317ec0474077805a17ac1b6829f0c4501be0378f70808f0d4c023406b8516457a023c361059e068a00ec077003a011c7b7806b1c4e024404a8f84812300c42d28f6109c20b7c3928f9280d73dbc6d383f302e63e12023c04702be0072023c04700d6024475880871eb23e1c27a834d05be34ac7c085011b4209640c38f828123011c00e80910c36152c07485a5097e03646b285331c4903663ad82f904820aaa057c4bb0c5e12f2035c0af00d6387c04f80fe80d702bc03580ff05aa18ec09640af803a024430d854b01d2169405780c785ba030e33f830a81230fcc00e406b808e01ac69583c90122007205ec85f180101ae00e83f300d602be018861b0a960a3470c849101532c043ad406b881a00a416a830b01ee1bd408980e101d1011e00e80771ece011c7b38ead00d60fcc70d406b88b218f477e806b0a9a1d6c17c80e6808f01dc00e804700623d52023c2d505560be41f9875b1c35008e270848c803b02d40118077003a011c7b48eb301fa3e3c27a82df1f12140412c849f0471011e00e8077015e155c02380830d65011e05483c70ce63e543928f86803b011c07e804700ee3da400e8f7f08a605ec203401d808e008c03b8f6905aa0cbc7c483c7073200742e18e20803b0b5400e4047808e008c03b80cb08a60b5419786731ee2419c7ca40478d66008c02380838ce600c47b1404785aa011c33982ab020238a2023c2d50732007603487e50c7600740cf81a2803b00743d086f7025e011c09885028047008c03b8f6f1a5e0f247c683a109d63e6a011c0230106119c1b1408380ee15d2011c077004615d40418d2d1d660f241d084f51f1d020e1ae83c90151008e03b80231ece3dfc69583c9074213ac7c34023804602f40418d2d1c420f242e14083817a0d741e48083073e11640438e18817b386c0188f55013f04044f5402380463da469683c90742138404f80311eb5027e16a83d309c6067c08e803f03f60c2c08582f10186012a011c35d00460f2404183a109d6031a041c2d5069a13ac09e8387013d008e69380311eaa008c04180d88047008c16a80bc81b32a1c7b540a987a203b2049c5bf1c41020e7b484eb1ee101de06c842701b2024c0418f851a5e042403b8eb9022a14c42048da708623e5a03bcf851a5e04cc0938f6106de192c2178e270206369c7c983f51cf6059409c844f086e008c12c860b0142060c0548145046601da093c40d0bca0cb47c94115897612f485084bf09c21d8473d410982a203660498f8d01e6024e06c84270125040617c875a81b3024c041820b1a5603fc06c84d307ea12e41868f8081b303647588e751f0e13d42f98a71150e387c1638f81004a02f207fc0871eb1036620685e5065a3e0205ec5e50435024e05e809303fa03f42298f8f01b21e2c75940d9802218ac22989c2812702f404980d901fb021c7ad40d988a6))) (q (q (ReplayFast.packedGroup 6 0x2601084f50eda001c09f8035004213d400082df200604b40f6800915a500d601a8021027e001c000804108aa0404206809f0bca419c80b40419dba027c8034035827e008400380a6804304fc01080351dae10342f480c0806b17ac20682011dd1008609f8021047e185c1008035011a02da010c007027e00840208ff90cee3cb44e782ad07223fda020c13f040200d46ed40219fd617ac0168084800f00040108041000e39740288e470bd2015c72b83c7028201d202bc5e90c3207aa003c02100ce01dc0208021000217a41b990a9081a001c02b805d003e126477440578bde14ea003c0e30c3217a41b984f500ae0aac22f82f9000e007c03f814b05ce0e8a02bc4f521ae038c2f482c7059a1b6402b807f869a347203bc0410042014411f4041808200841448a2880eb10346fe40418042010403f810080830084000804100ea038c80f833f1e8d01d604584f50be63d1436c83a1058e0f1c1e48d53065e405a020c021008217ac07d8ff8808303ec7fc832b203500f616a82710286068a010c021000200f41b985e92152010454f80750bd2103477b407586a215f2020ca9f0b1615f201ec051153e19cc7ff40218042000401e804101c619cc70b8e0505aa0c2c15683871bea13048328d74808319cc392858b1cc500f601e80410ce63be418582ad0ab237aa020ca9f0b1615f42548336807b116404f8897073e19cc1e387251de5008601e83290bd6186c33981991cc6399452980211a0900f601e867300823b6c4f582f90df2373a020c5eb005a1034084403d81c62a7c3398fff1ea217ac016815d058e02c41329026800300040f7800100ed00462938dbe8003000401e804100da01d40d8801f00220d9472c82451cb60f6c05580911bf902ae72e839901ea13d42848251146501d600880ab01da115403a81010c56270a055c1b1003e00443cf80bf06ca127c12880ab0122040205fcf450c0a3d0a055c39901ea14240c281c5055a43740d0894f129613d41fc40a78be613d43b69006808301b401e80010082058c03f8075020101fe4f582f912621d6c80d407580ea401c0f8901e80eb11643c58074808300f4020800080eb181480e40418c3619bc0208e5901ca33f2020c61b0cde010408089eb05f2127c11d4041808213d403a901e808312341d08d53079a405a01ec06d007a000403f80410ce6399c72a8e6508a6091444b80911c0901fe020867300fd020e1258dd68083007c30d804100221e7c0d8836508fe09443398e171cce398c7328d75008619746fa816511a60c9c3278b09043d010633982510362007c008836500820e6428480831df23bdc0538ef2810713b41e8848d204a37ac12188090bea28ca01ec06d000200f4339807f1cce07f472a407f80fe11541d78897031a07f44f48ef880ff404c3029010807b0004339803d1a0a399452980bf1cc500f605f803c80eb099422c8645073e408c1e68d5e807b01d401e804193d617b4041403d80823bcc01e8d1280eb13b40718043091a03446b090271ea602ac6f540578af200ca010c1a9066d000602b833900ae000403684128003015c209800100fe395c72c802114a633f2000c075000101fe10080da804317ac206802080af015c07e85e900da01dc01680e680ef2a7c2af405781e6015c03b80ff0bca00b424c8fe500fe370203bc00104ce08dc55140018bca1034000405781e6015c03b40ff9fa218147e7407781fe118c33986051fcd015e02b80770181035e7f886051fdd01de3398ff3200231ec7ff40578bd610342ed804300ae01dc06b81019dd6181477440d78bd600b408080d700bd01de03b82c70bd610340168103005a17ac339810989323bda081c10300be273c54f82ad02123a6481190491aad042654f851302fa33ba081c6d9016213bc13290271ac2294c81241018202126480d41018c0a19dc80240f381e6014407ec06d020103ce07980fd020310ec7e540fd81fa03fe7ed86051fb903f630d80b701c603f479386050b4503f62f5815d058e103401684630ce609940588ed281e716642f580f30ce63fe47fb80cb1b8d03ce6e78fff01964002076d0050c0a401a073c4991fb503965298e5681b3217c2d2403d879a00f2055c0ab0492242201ec2090079034674d8e9f1a1611643ae40cb84ca061a060cff90c0a3fda05ec42d1f9d026e02c854b039203a201ec0ab0079021624c900480fb10b42158da480ef00b42f581210b8101d630d827c80e30dd40f3406f80163dea02cc5e90245014e1e480bc802b014c02c8015006a01c200ac059002a014c07285eb02de3dfc7c58f691f1a01ac20681d908560aec1688251093e111c0428077038e3e2202cc05300b201bc01a834e80df2a7c02cc05900d319cc7cc405980a617ac0b780e5002a1acc01286731f363dc4005842b00b21e9c86b821b0576171202cc0151ee2014c0728f9b001617ac02c840d21ae0aec04286311f290056034827f00d2014c0728371002a01aa034c0690ce601d402985eb004a1262034c05301ca03cc02983710016005600a80c10231014e03485e9081a142435581fb00de014c0fc8f7480a71aac0fd86210bd21034139862900fa026c03680cb153e3f6c80e84f500a6034416f901481a317a485485ef0af9032e32f8ee8813717a42068f8f1d6613d456a812d1ed2085c2d8406980de) (ReplayFast.packedGroup 6 0xab40358cf880fb01dc30d806701d212fc2a5856b1ade14cc72f40799bf20b7c6ff4077806a01e471580771c5e03a46b384bf0a6638d203bc03506ea01dc0f68e370056057c7164079806a045a03bc0351c6601dc0ca84271c6a359c010822119ed01de01a8e331c5600ac01a83a91c5901ae1098712806f00dc00440698226046c81d82f10105019e1f980d5001101960de800107e60052029c05d13d60c2c18b820e808719cc7e340418ce638e201dc17d1b61009e3398e868037014c7cf400b849201da003c0450062006c003800b217e0be481690bf05f201b46d386fd1f2d002e339806d00163e6a003c01b000e009c03686731f0e01b403e802103661192013c007003601b433985e715aa3dc200dc06d000e00ac01d806b005601b47bf806d0056010c7b4806d0056368c2168021004e006c02080a5080d00ee003806d004211941e0802b00763da4020c06d016500ee036802108ca00ac7bf83dd0035001e0168007008a01b40704007808a001c016806d06ea367c09b808b02e63dca016c02d006301b4018402d808a01b4016803b00d23e2a01dc02d007601b40ba403b800e00b4036842b007642fc17c8a51031a08ec1408496807710ac2e8806d04ae39dc03c8da2805b01b4003803b00da0dd400e81d718ce00b201dcf8302e63692003c007006b01b40228020800f011401a800700da15d201ac04500da010c020836f000e075c033803500ca033430b803b00da0634021808480cb00d41b7806d03ae010c020861700760224032810f031a02163398da91cfa15fc7cc40658ce601b40468d30806b01b40218041006a3dfa003c007008a0dd403681d7010a01941ff86190075019609b806d1ce205440998f671b3a15fc7b64007808a010c03683750116010421b85db01f2134421390c315ae14740a8808905e61b5c35a86bd05560aa408882b7000e0194062846902ae049432b406780860ffc03681d7012e01042eb8066811b01b47be8e7d1d7617c47ca408b87fe01b40eb8097008217540334085803a3d9203cc43100f1020e17a81ce80ff10c405e4079848e2a3c2bf8187047609744eb862500f601e418a81b905fe1cd438140058bba185c002801880ef10c432c4075802e006202fc46900bd00460088ce880df01bc1d04071950e01be270813a80db42e42ee82c1058e0aa40ef82f903f6248c11d40678c32305202fc26f04ea028a02ec2d306060aaa02bc3a1074604ac1e38a8719f2015c69e4003800602ea02dc1d10c2a0a6c02d405788aa115c7e840138bba004a01cc37700710146109820280830074037403f802a3d6a000c1bd0001005600a8008804300847128021007e38841ba802b1c3a00740f68e230012386401881930082088c70d4041804200fc71083750056387400e81ed1c46134421384b9061a33d201fc5bf0043008401f8009085e3d6a01fc009085e16e201dc1e5012d00d6044801a805b07b404b402180420074015803e804300240158021085e3d5a010c3750c2e07940158095012d007e30c80708013002401d8009000200ac00f801d019201ba00fc06d0013002400080411c4200ac70e801d006a387c70d8c671c490026000804100423da400f80091eea0dc42f380511efe00b48548a4b0856159a010c009000200ac010803f826e01ba010c02b004200d47b94021805600fa004c041000200847b4801d0bd210340a88efd001200d47b340099d5a06147b884f5003a00240914021800200742f4804100ae008400e85e9081a017401a8eb080bb0b1475b40578002015c02e801d0bd2048c01a83a90b1101760a8801d0bd20ffc02f84550cca419c02e82590f1614047ca405d872a1e2c6984057800201047c784f500ae3c0c1d086d907920f1c1638d2d065e3e2202bc0010082022c7bf817b14ed010600085bf0956007c00086731ee2010402b8f0b007a3aec1d78f870b1603da02bc0010956007c339805701163e1a02bc04113d2070c75d40419efa01447c3802d1ee217a4525842b1f3100ee036801f8002007c0494021881a3aca00fc001016a0004132800b218208f2000c00101d5001e2dd838d089200ea000c0010082001a004c59d020a14c4163817f0975001e0008151000e017400086f500ae002400f813d0c5627ac1e98021096a154a010c40d0b9a00841e9401f812a3b8a004d0d70922116404f806700120e7c1e483c71a1a3b7c00f85e509323b82033c009091a0534764405d8002015c01590d70a9603a430d85a502e2124416e84bf0a3e1b2c061850b05f20eb43ad842106fe3b4202bc057000e000402e84e109ea12f429880670b3a404a033c2650866020a02ec00700ae123454f876d201d015e000803381ea00ac2a580e90c3616940b88032800f0004003804180b22a7c0be808c806b185c2f4840d0056152c07485a5013600ce05787ad0a3e16a42d685548043031c25d40078002001c86b8491001200ac133400984ca10cc11e853105f212ec23a82a8800f001c00080210056002476a89eb05f21be46e240098056152c074861b0b4a0b7425f80c3001202ba010c02b01ae03d4015854b01d2186c2d280af097e002611683ac800f000401580d7005605c407f4001827e058c000813f00cd000600480350bd2008409f80070002103476e84550bd2103486b812d06b60d8401984431a1d)) (q (ReplayFast.packedGroup 6 0x41ff8032800b000400280370065001600085e900090006000800905560a9c00585e5001d002e008800b00ee006402b40118062006c00b80108037002415582f907e61d6c01740098036007401183ff002e002401e861b0a96169401780110dca02a2011c0090046015c0058019802e0062011c01b003b01cc005401b802e0024001806d0016006c00cc01108a600647d287891b550066008800b0072412a008c00b1f8a3e9c0278db68013000400880090092074c16882cd0002004400480490879002e00580010022021c0044011813a0002007c063056a02b2005c00b000e005c0158f9d001b01f4025400b800e005c04980568003005c000802b001a00bc0058fcf1fa2032c6dd400b8056002c000800d005e003c6e6808304ca01343048dc4801f002c000800f00563ff40268010801f00ac005800d0012000401780cb02a201340148f31001e19dc76c400d800200ac0068fd100563ff41f9801198ce3fc2006c001005600347e68fcf1b76091c1f98fc900fe1962006c001001a05cc1f9800f800200ac7f78fed048e10e432c400d8056372c1f98c671b89002e0038001005601647d68fb11f5e19746d6807d048e1892000c017001600040048477001d002e00b800100320034005801d00ca2a7c0af8fd480170004012800b001f01a40068001001e00ac0168023002205046bf402d809a0112011c72717f1003e7f38fe11a861174767400b8632003c109892d00d6018402d82bf0f6d0006000801d001a01b400b8fa5058236ac39382a8800300640068007002e3e8c7d28605000236ac005803c8033005c006801904f2007200cc0171fca2fe417c86fd1b8500361d48023001a00ac0168db3026e05446bc8019003a00a423b80ef1b0a0154676401998ce01946e9400380060062000c0010081008e00683a91bc10036027802302a23d241e380d902e60032027c439048e01ec078852d01a61e343b986fb087217441e183c7167e091c0c3828301722a8c28686248047008c21c837f004610e4255837b0872091c1e280f1208205ac03d404b95ea03a2011c04b000e014c02e8fbf068a3f14011804e80bb012c00383c701b2015c21684070066114c7e240538096001c2be83c701b2013e0b98056809701340b9804a809b0fcc00180190011012e1d4817d201202747c1402993d60c0402e83190052014c02586f504d61dd2023c5ad06b101160428fd680470ffc01e80410046169201ec3f300ad00ce0198137008e00f403685dd00d242e423b81590582015c16982a90102011402781ad0a52081c2b9831d0d6e01340258151217201b401580ef097a00e4088805f005e29dc046404f836a13f41f6404580da005c03484771cfe36ac699801700b20dd40f681511f4601c4786403d806604dc00b803d009e025c02280571cfe05440c68fa5048a037c6d58251088e2f2c0374045802e00cc01e804f008a025a02cc02b000e3e72027c033007a001c044805680670544019806d009e0164033805680b3013c019805900cf0144355405980b200cc036801706ea024404581ed00cd022e02c803300da06b40454091806601640368375012207b47604091802e01b475e82231d85019e7d18fa909ea11dc0368a871a650166019806d00b2019c00b809280cf019c0194059806617740368098809f00cc2ee806d013200cc2ee8059009e00cc015806d002e0242027c0330bba01b4027809980b2015a027c095005d00ce02780090066001c020809500ad00ce015804f0012005c00380910065013e1ba81ed009d025e0038f548113001c067404f826e063400b802b01be02242f486ab04a2111c0fd804f012e026412a8e911b8a3fbc0b284391191026604c83a90456070204cc02b1ee60ea47c04097805605cc6338de10752372a027c04f1faa197c7b3404f809e3db4738857f1b39013e02788091b81022600b80970066001c04580891ea9025e0198007012700ac048cf9d011b05cc6d6408b82e60ea46d9408982fa36aa042c02b1fa6057c7f440839b960f5c6e6408189921a2429184b880fb36b421c8fae809f013c24c4079802e3e7203bc06d00e7011400e404f804a0002019c00700ad005e003817109a2415c2ed80c90056005c0178033078205541c7818d0012108402b8a7700f900ce019804f08421344039404f802e00bc0b884d120ae03240158ad713b213840c6800900ae01f422a839c8067005c0b8803300ad005e1f984d120ae10dc07c80c90056067400b90c3097214740c6854700f2013c17280a100ee015c04c807d9f5e36b474090431ead01e62ed843707e613441c7851d092a03e48618227014201dc21085310812015a03bc26b0259018e30f800880af04d47ac801b80c606540158fab1f3e11dc6d78d3506ee006c006813700ae3a0a037c165119101ae18c82d5061606241554041805e0104718406985aa42e202bc3c900dd00be017807700670654004402f8056015c71d802b00ae392c0198c671c8900a686b8bc3041e0c64014862b061627ac1ab82d50eea00bc0c4806880af01dc004806b006600ac04e80ef08ee065425e84e100ad01ae03b800900cf185c2f4841080670204015803302e2098a019c0770012177403b81710c36019c01980e9097e169427080790cb6002403e8d691c1238fc03583571bd901ae0049065150e) (q (ReplayFast.packedGroup 3 0x26004800b05820144154883b0f05002e0058009000201b42b4400b801201b40058673002600342608fc70a6636e2006c06d004d002e000806d05823ef415487271b6100260038001007e00542dc4005953e010c000803a8007000403a80148003002c01a80010066000c00085e1003d000e00480050006005c7d2400380560014004807900060914002800b008200ac004818b012a015c2a580e90b4a02ec27083a30742113c1e0840501ba041c2268fa3008e128c51c810d049a34ca004c009075200240028fbf009e36ca004c02b000a000400680328007002c010806d000a002400180568017001c002803d0013) (ReplayFast.packedGroup 1 0xe00040028002800300240008014801306f4001c0010012000c03a8007011d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31403 : (runProg 6 (evenMask 217) (s31403,get4 s31403 0) p31403).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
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
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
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
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6675 := (m.poolC false [53, 54] [63] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h21 h50 h57 h70 h73 h89 h118 h122 h123 h125
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u85 := (R u21 Z1042 21)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u61 := (R u125 Z3105 125)
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u193 := (R u129 Z3317 129)
  have u194 := (R u193 Z3318 193)
  have u195 := (R u129 Z3319 129)
  have u196 := (R u195 Z3320 195)
  have u197 := (R u129 Z3321 129)
  have u198 := (R u197 Z3322 197)
  have u199 := (R u129 Z3323 129)
  have u200 := (R u199 Z3324 199)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s31403 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z4795,(R Z7792 u123 123),(R u65 Z19 65)⟩,⟨Z992,Z5428,Z992,Z992⟩,⟨Z1873,Z6268,Z1873,Z1873⟩,⟨Z2670,(R Z7063 u118 118),Z2670,Z2670⟩⟩,⟨⟨Z309,Z4998,Z309,Z309⟩,⟨(R u32 Z1203 32),Z5658,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2027,Z6542,Z2027,Z2027⟩,⟨(R u122 Z2992 122),Z7218,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5146,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u125 (R u89 Z1499 89) 125),Z5836,(R u125 (R u89 Z1499 89) 125),(R u125 (R u89 Z1499 89) 125)⟩,⟨Z2233,(R Z6743 u118 118),Z2233,Z2233⟩,⟨Z3341,Z7403,Z3341,Z3341⟩⟩,⟨⟨(R Z723 u70 70),Z5264,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1749,(R Z6062 u70 70),Z1749,Z1749⟩,⟨(R u48 Z2404 48),(R Z6924 u70 70),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3863,Z7540,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4822,(R Z7833 u118 118),(R u65 Z118 65)⟩,⟨Z1031,Z5477,Z1031,Z1031⟩,⟨Z1924,Z6322,Z1924,Z1924⟩,⟨Z2750,Z7088,Z2750,Z2750⟩⟩,⟨⟨Z349,Z5059,Z349,Z349⟩,⟨(R u96 Z1247 96),Z5706,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2070 112),Z6586,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3018,Z7293,Z3018,Z3018⟩⟩,⟨⟨Z568,Z5178,Z568,Z568⟩,⟨(R u96 Z1557 96),Z5871,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2273 112),(R Z6788 u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3460,Z7446,Z3460,Z3460⟩⟩,⟨⟨Z771,Z5302,Z771,Z771⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z6102,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2461 48),(R Z6951 u70 70),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z4148,Z7590,Z4148,Z4148⟩⟩⟩,⟨⟨⟨Z175,Z4901,Z175,Z175⟩,⟨(R u21 Z1100 21),Z5506,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1955,Z6370,Z1955,Z1955⟩,⟨Z2822,Z7133,Z2822,Z2822⟩⟩,⟨⟨Z398,Z5083,Z398,Z398⟩,⟨(R u122 (R u89 Z1342 89) 122),Z5765,(R u122 (R u89 Z1342 89) 122),(R u122 (R u89 Z1342 89) 122)⟩,⟨Z2145,(R Z6634 u118 118),Z2145,Z2145⟩,⟨(R u125 Z3151 125),Z7326,(R u125 Z3151 125),(R u125 Z3151 125)⟩⟩,⟨⟨Z628,Z5203,Z628,Z628⟩,⟨(R u96 Z1602 96),Z5966,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2328,Z6842,Z2328,Z2328⟩,⟨Z3619,Z7468,Z3619,Z3619⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5332,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1818,Z6142,Z1818,Z1818⟩,⟨(R u112 Z2484 112),(R (R Z6996 u70 70) u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z4732,Z7619,Z4732,Z4732⟩⟩⟩,⟨⟨⟨Z191,Z4933,Z191,Z191⟩,⟨(R u21 Z1161 21),Z5563,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2006,Z6418,Z2006,Z2006⟩,⟨Z2864,Z7159,Z2864,Z2864⟩⟩,⟨⟨Z501,Z5110,Z501,Z501⟩,⟨(R u32 Z1430 32),Z5805,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2189,(R Z6696 u123 123),Z2189,Z2189⟩,⟨(R u125 Z3252 125),(R Z7372 u118 118),(R u125 Z3252 125),(R u125 Z3252 125)⟩⟩,⟨⟨(R Z670 u73 73),Z5231,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1652 96),Z6014,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2361 48),(R Z6879 u123 123),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3758,Z7497,Z3758,Z3758⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5388,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1850,Z6200,Z1850,Z1850⟩,⟨(R u113 Z2602 113),(R (R Z7022 u70 70) u118 118),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z4762,(R Z7754 u118 118),Z4762,Z4762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4803,(R Z7803 u118 118),(R u65 Z27 65)⟩,⟨Z1005,Z5450,Z1005,Z1005⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z6276 u118 118),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2674,Z7072,Z2674,Z2674⟩⟩,⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z5007,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1216 32),Z5676,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2039 48),(R Z6550 u118 118),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u122 (R Z2996 u121 121) 122),Z7250,(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩,⟨⟨Z545,Z5156,Z545,Z545⟩,⟨(R u32 Z1521 32),Z5852,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2239 u123 123),Z6760,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3397,Z7407,Z3397,Z3397⟩⟩,⟨⟨Z737,Z5269,Z737,Z737⟩,⟨Z1755,(R Z6070 u70 70),Z1755,Z1755⟩,⟨(R u48 Z2410 48),(R (R Z6930 u70 70) u123 123),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3875,Z7546,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4843,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1037,Z5482,Z1037,Z1037⟩,⟨Z1929,Z6328,Z1929,Z1929⟩,⟨Z2787,(R Z7093 u123 123),Z2787,Z2787⟩⟩,⟨⟨Z353,Z5064,Z353,Z353⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5723,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2076 112),Z6602,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3075 u58 58),(R Z7302 u118 118),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z590,Z5185,Z590,Z590⟩,⟨(R u32 Z1573 32),Z5887,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2280 112),Z6797,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3514,(R Z7451 u123 123),Z3514,Z3514⟩⟩,⟨⟨Z775,Z5306,Z775,Z775⟩,⟨Z1798,Z6110,Z1798,Z1798⟩,⟨(R u112 Z2472 112),(R (R Z6957 u70 70) u123 123),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z4224,(R Z7595 u123 123),Z4224,Z4224⟩⟩⟩,⟨⟨⟨Z179,Z4910,Z179,Z179⟩,⟨Z1114,Z5528,Z1114,Z1114⟩,⟨(R (R Z1974 u70 70) u118 118),Z6375,(R (R Z1974 u70 70) u118 118),(R (R Z1974 u70 70) u118 118)⟩,⟨Z2829,Z7139,Z2829,Z2829⟩⟩,⟨⟨(R Z405 u70 70),Z5093,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨Z1370,Z5778,Z1370,Z1370⟩,⟨(R u122 Z2165 122),(R Z6648 u123 123),(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨(R u125 (R Z3156 u121 121) 125),Z7354,(R u125 (R Z3156 u121 121) 125),(R u125 (R Z3156 u121 121) 125)⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5214,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1606 96),Z5978,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u125 Z2335 125),Z6848,(R u125 Z2335 125),(R u125 Z2335 125)⟩,⟨Z3654,(R Z7474 u118 118),Z3654,Z3654⟩⟩,⟨⟨Z922,Z5353,Z922,Z922⟩,⟨Z1822,(R Z6150 u118 118),Z1822,Z1822⟩,⟨(R u113 Z2507 113),(R Z7003 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z4741,Z7733,Z4741,Z4741⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4942,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1173,Z5574,Z1173,Z1173⟩,⟨Z2013,Z6426,Z2013,Z2013⟩,⟨(R Z2887 u118 118),(R Z7183 u118 118),(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨Z505,Z5122,Z505,Z505⟩,⟨(R u96 Z1444 96),Z5812,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2202,(R Z6721 u70 70),Z2202,Z2202⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7378 u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z678,Z5243,Z678,Z678⟩,⟨(R u96 Z1656 96),(R Z6030 u70 70),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2375 112),(R Z6891 u70 70),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3762,Z7524,Z3762,Z3762⟩⟩,⟨⟨Z970,Z5404,Z970,Z970⟩,⟨Z1854,(R Z6216 u118 118),Z1854,Z1854⟩,⟨(R u113 Z2614 113),(R (R (R Z7029 u70 70) u118 118) u123 123),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z4773,(R Z7764 u123 123),Z4773,Z4773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4807,(R (R Z7810 u118 118) u123 123),(R u65 Z65 65)⟩,⟨Z1017,Z5464,Z1017,Z1017⟩,⟨Z1906,(R Z6288 u123 123),Z1906,Z1906⟩,⟨Z2678,Z7076,Z2678,Z2678⟩⟩,⟨⟨Z333,Z5020,Z333,Z333⟩,⟨(R u96 Z1229 96),Z5684,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2047 48),Z6570,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u57 Z3002 57),Z7257,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z557,Z5161,Z557,Z557⟩,⟨(R u32 Z1533 32),Z5860,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2248 48),(R Z6774 u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3436,Z7415,Z3436,Z3436⟩⟩,⟨⟨Z742,Z5281,Z742,Z742⟩,⟨Z1760,(R Z6078 u70 70),Z1760,Z1760⟩,⟨(R u112 Z2430 112),(R Z6937 u70 70),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3879,(R Z7552 u118 118),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z141,Z4859,Z141,Z141⟩,⟨Z1041,Z5493,Z1041,Z1041⟩,⟨Z1934,Z6336,Z1934,Z1934⟩,⟨Z2807,Z7100,Z2807,Z2807⟩⟩,⟨⟨Z359,Z5068,Z359,Z359⟩,⟨Z1324,Z5744,Z1324,Z1324⟩,⟨(R u57 Z2095 57),(R Z6610 u118 118),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3103 u123 123),Z7312,(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z612,Z5192,Z612,Z612⟩,⟨(R u32 Z1578 32),Z5922,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2295,(R Z6804 u123 123),Z2295,Z2295⟩,⟨Z3566,(R Z7456 u118 118),Z3566,Z3566⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5312,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1808,Z6118,Z1808,Z1808⟩,⟨(R u112 Z2476 112),(R Z6964 u70 70),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z4400,Z7601,Z4400,Z4400⟩⟩⟩,⟨⟨⟨Z183,Z4916,Z183,Z183⟩,⟨(R (R (R Z1144 u70 70) u85 85) u118 118),Z5543,(R (R (R Z1144 u70 70) u85 85) u118 118),(R (R (R Z1144 u70 70) u85 85) u118 118)⟩,⟨Z1988,(R Z6382 u118 118),Z1988,Z1988⟩,⟨Z2834,Z7146,Z2834,Z2834⟩⟩,⟨⟨Z475,Z5097,Z475,Z475⟩,⟨(R u89 Z1397 89),Z5786,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u122 Z2170 122),(R Z6666 u123 123),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R (R Z3181 u58 58) u61 61),Z7358,(R (R Z3181 u58 58) u61 61),(R (R Z3181 u58 58) u61 61)⟩⟩,⟨⟨Z654,Z5219,Z654,Z654⟩,⟨(R u32 Z1642 32),Z5994,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u125 Z2341 125),(R Z6864 u118 118),(R u125 Z2341 125),(R u125 Z2341 125)⟩,⟨Z3677,(R (R Z7481 u118 118) u123 123),Z3677,Z3677⟩⟩,⟨⟨(R Z932 u81 81),Z5362,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1839,(R Z6162 u123 123),Z1839,Z1839⟩,⟨(R u113 Z2516 113),(R Z7009 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z4750,Z7737,Z4750,Z4750⟩⟩⟩,⟨⟨⟨Z262,Z4960,Z262,Z262⟩,⟨Z1192,Z5583,Z1192,Z1192⟩,⟨Z2017,Z6434,Z2017,Z2017⟩,⟨(R Z2892 u118 118),Z7205,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R Z509 u73 73),Z5137,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u96 Z1451 96),Z5824,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2207,(R Z6727 u70 70),Z2207,Z2207⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7384,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z692,Z5255,Z692,Z692⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6038 u70 70),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2385 112),(R (R Z6896 u70 70) u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3828,(R Z7529 u123 123),Z3828,Z3828⟩⟩,⟨⟨(R Z983 u81 81),Z5414,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1864,Z6238,Z1864,Z1864⟩,⟨Z2645,(R Z7048 u118 118),Z2645,Z2645⟩,⟨Z4778,Z7772,Z4778,Z4778⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u70 70),Z4816,(R Z7821 u123 123),(R Z87 u70 70)⟩,⟨Z1022,Z5472,Z1022,Z1022⟩,⟨Z1919,Z6314,Z1919,Z1919⟩,⟨(R u113 Z2719 113),Z7082,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z344,Z5055,Z344,Z344⟩,⟨(R u96 Z1238 96),Z5697,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2061 112),Z6578,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3009,(R Z7278 u118 118),Z3009,Z3009⟩⟩,⟨⟨(R Z562 u73 73),Z5171,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u96 Z1547 96),Z5864,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2259 48),Z6784,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3454,Z7419,Z3454,Z3454⟩⟩,⟨⟨Z749,Z5288,Z749,Z749⟩,⟨Z1765,(R Z6086 u70 70),Z1765,Z1765⟩,⟨(R u112 Z2434 112),(R Z6942 u70 70),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3886,(R (R Z7559 u118 118) u123 123),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z161,Z4870,Z161,Z161⟩,⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z5502,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1943,Z6352,Z1943,Z1943⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R Z7105 u123 123),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z378,Z5072,Z378,Z378⟩,⟨(R u89 Z1338 89),Z5757,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z6622 u123 123),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R u125 Z3139 125),Z7316,(R u125 Z3139 125),(R u125 Z3139 125)⟩⟩,⟨⟨Z617,Z5197,Z617,Z617⟩,⟨(R u32 Z1582 32),(R Z5956 u70 70),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2313,(R Z6813 u118 118),Z2313,Z2313⟩,⟨Z3615,Z7462,Z3615,Z3615⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5320,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1813,Z6134,Z1813,Z1813⟩,⟨(R u112 Z2480 112),(R (R Z6969 u70 70) u123 123),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z4576,Z7608,Z4576,Z4576⟩⟩⟩,⟨⟨⟨Z187,Z4927,Z187,Z187⟩,⟨Z1148,Z5555,Z1148,Z1148⟩,⟨Z1996,(R Z6396 u123 123),Z1996,Z1996⟩,⟨Z2838,(R Z7153 u118 118),Z2838,Z2838⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5104,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R Z1411 u123 123),Z5794,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2177,(R Z6676 u118 118),Z2177,Z2177⟩,⟨Z3211,(R Z7365 u118 118),Z3211,Z3211⟩⟩,⟨⟨(R Z665 u73 73),Z5225,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1647 96),Z6002,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2351 48),Z6870,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3715,Z7493,Z3715,Z3715⟩⟩,⟨⟨Z941,Z5376,Z941,Z941⟩,⟨Z1845,Z6176,Z1845,Z1845⟩,⟨(R u113 Z2552 113),(R Z7016 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z4757,Z7748,Z4757,Z4757⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z4973,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R Z1197 u85 85),Z5597,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2022,Z6534,Z2022,Z2022⟩,⟨(R u122 Z2988 122),(R Z7210 u118 118),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z519,Z5141,Z519,Z519⟩,⟨Z1466,Z5832,Z1466,Z1466⟩,⟨Z2224,Z6738,Z2224,Z2224⟩,⟨Z3333,(R Z7393 u123 123),Z3333,Z3333⟩⟩,⟨⟨(R Z718 u70 70),Z5260,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1723,(R Z6046 u70 70),Z1723,Z1723⟩,⟨(R u112 Z2389 112),(R Z6911 u70 70),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3859,(R Z7534 u118 118),Z3859,Z3859⟩⟩,⟨⟨(R Z988 u81 81),Z5422,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1868,Z6260,Z1868,Z1868⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z7058,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z4784,Z7778,Z4784,Z4784⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4799,Z7797,(R u65 Z20 65)⟩,⟨Z993,Z5429,Z993,Z993⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z6270,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨Z2671,Z7064,Z2671,Z2671⟩⟩,⟨⟨Z310,Z4999,Z310,Z310⟩,⟨(R u32 Z1209 32),Z5668,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2028,Z6544,Z2028,Z2028⟩,⟨(R u122 (R Z2993 u121 121) 122),Z7219,(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5147,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u125 (R u89 Z1505 89) 125),Z5837,(R u125 (R u89 Z1505 89) 125),(R u125 (R u89 Z1505 89) 125)⟩,⟨(R Z2236 u123 123),Z6744,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3393,Z7404,Z3393,Z3393⟩⟩,⟨⟨Z724,Z5265,Z724,Z724⟩,⟨Z1750,(R Z6064 u70 70),Z1750,Z1750⟩,⟨(R u48 Z2405 48),(R Z6925 u70 70),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3864,(R Z7541 u118 118),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4825,(R (R Z7835 u118 118) u123 123),(R u65 Z125 65)⟩,⟨Z1034,Z5478,Z1034,Z1034⟩,⟨Z1925,Z6323,Z1925,Z1925⟩,⟨Z2754,Z7089,Z2754,Z2754⟩⟩,⟨⟨Z350,Z5060,Z350,Z350⟩,⟨(R u89 Z1281 89),Z5707,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2071 112),Z6588,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3052,Z7297,Z3052,Z3052⟩⟩,⟨⟨Z569,Z5182,Z569,Z569⟩,⟨(R u96 Z1558 96),Z5872,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2274 112),Z6789,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3462,Z7447,Z3462,Z3462⟩⟩,⟨⟨Z772,Z5303,Z772,Z772⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z6104,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2466 48),(R Z6952 u70 70),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z4172,Z7591,Z4172,Z4172⟩⟩⟩,⟨⟨⟨Z176,Z4903,Z176,Z176⟩,⟨(R u21 Z1101 21),Z5507,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R Z1971 u118 118),Z6372,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2823,(R Z7135 u123 123),Z2823,Z2823⟩⟩,⟨⟨(R Z401 u70 70),Z5087,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u122 (R u89 Z1343 89) 122),Z5767,(R u122 (R u89 Z1343 89) 122),(R u122 (R u89 Z1343 89) 122)⟩,⟨(R Z2159 u58 58),(R Z6636 u118 118),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u125 (R Z3152 u121 121) 125),(R Z7327 u118 118),(R u125 (R Z3152 u121 121) 125),(R u125 (R Z3152 u121 121) 125)⟩⟩,⟨⟨Z634,Z5208,Z634,Z634⟩,⟨(R u96 Z1603 96),Z5970,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u125 Z2329 125),(R Z6843 u118 118),(R u125 Z2329 125),(R u125 Z2329 125)⟩,⟨Z3620,(R Z7469 u118 118),Z3620,Z3620⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5334,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1819,Z6144,Z1819,Z1819⟩,⟨(R u112 Z2485 112),(R Z6997 u70 70),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z4733,(R Z7621 u123 123),Z4733,Z4733⟩⟩⟩,⟨⟨⟨Z192,Z4936,Z192,Z192⟩,⟨(R u21 Z1162 21),Z5564,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2007,Z6420,Z2007,Z2007⟩,⟨Z2865,(R Z7161 u123 123),Z2865,Z2865⟩⟩,⟨⟨Z502,Z5111,Z502,Z502⟩,⟨(R u32 Z1431 32),Z5807,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2193,(R Z6714 u70 70),Z2193,Z2193⟩,⟨(R Z3262 u123 123),Z7373,(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨Z671,Z5234,Z671,Z671⟩,⟨(R u96 Z1653 96),Z6016,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2362 48),(R Z6886 u70 70),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3759,(R Z7499 u123 123),Z3759,Z3759⟩⟩,⟨⟨Z967,Z5391,Z967,Z967⟩,⟨Z1851,Z6202,Z1851,Z1851⟩,⟨(R u113 Z2604 113),(R Z7023 u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z4763,(R Z7757 u123 123),Z4763,Z4763⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z4804,Z7804,(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z1014,Z5453,Z1014,Z1014⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z6278,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2675,Z7073,Z2675,Z2675⟩⟩,⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z5014,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1218 32),Z5678,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2041 48),(R Z6552 u118 118),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u122 (R Z2997 u121 121) 122),(R Z7252 u118 118),(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩,⟨⟨Z546,Z5157,Z546,Z546⟩,⟨(R u32 Z1522 32),Z5857,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2240 u123 123),(R Z6762 u123 123),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3399,(R Z7409 u123 123),Z3399,Z3399⟩⟩,⟨⟨Z738,Z5272,Z738,Z738⟩,⟨Z1756,(R Z6072 u70 70),Z1756,Z1756⟩,⟨(R u48 Z2411 48),(R Z6932 u70 70),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3876,(R Z7547 u118 118),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4848,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1038,Z5484,Z1038,Z1038⟩,⟨Z1930,(R Z6330 u118 118),Z1930,Z1930⟩,⟨Z2795,Z7097,Z2795,Z2795⟩⟩,⟨⟨Z354,Z5065,Z354,Z354⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5733,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2083,Z6604,Z2083,Z2083⟩,⟨Z3077,(R Z7305 u123 123),Z3077,Z3077⟩⟩,⟨⟨Z591,Z5186,Z591,Z591⟩,⟨(R u32 Z1574 32),Z5895,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2281 112),Z6798,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3533,Z7453,Z3533,Z3533⟩⟩,⟨⟨Z777,Z5308,Z777,Z777⟩,⟨Z1799,Z6112,Z1799,Z1799⟩,⟨(R u112 Z2473 112),(R Z6961 u70 70),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z4236,Z7597,Z4236,Z4236⟩⟩⟩,⟨⟨⟨Z180,Z4911,Z180,Z180⟩,⟨Z1121,Z5529,Z1121,Z1121⟩,⟨(R (R Z1975 u70 70) u118 118),Z6376,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨Z2830,(R Z7140 u118 118),Z2830,Z2830⟩⟩,⟨⟨Z459,Z5094,Z459,Z459⟩,⟨Z1380,Z5783,Z1380,Z1380⟩,⟨Z2167,(R Z6656 u118 118),Z2167,Z2167⟩,⟨(R u125 (R Z3157 u121 121) 125),Z7355,(R u125 (R Z3157 u121 121) 125),(R u125 (R Z3157 u121 121) 125)⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5216,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1628 32),Z5980,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u125 Z2338 125),Z6856,(R u125 Z2338 125),(R u125 Z2338 125)⟩,⟨Z3656,Z7475,Z3656,Z3656⟩⟩,⟨⟨Z923,Z5357,Z923,Z923⟩,⟨Z1824,(R Z6152 u118 118),Z1824,Z1824⟩,⟨(R u113 Z2509 113),(R (R Z7004 u70 70) u118 118),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z4742,Z7734,Z4742,Z4742⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4946,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1180,Z5576,Z1180,Z1180⟩,⟨Z2014,Z6428,Z2014,Z2014⟩,⟨(R Z2888 u118 118),Z7188,(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨(R Z506 u73 73),Z5127,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u96 Z1445 96),Z5813,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2203,(R Z6724 u70 70),Z2203,Z2203⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7379,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z679,Z5252,Z679,Z679⟩,⟨(R u96 Z1657 96),(R Z6032 u70 70),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2376 112),(R Z6892 u70 70),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3763,Z7525,Z3763,Z3763⟩⟩,⟨⟨Z971,Z5405,Z971,Z971⟩,⟨Z1856,Z6218,Z1856,Z1856⟩,⟨(R u113 Z2617 113),(R (R Z7032 u70 70) u123 123),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z4774,Z7769,Z4774,Z4774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4808,(R Z7813 u123 123),(R u65 Z69 65)⟩,⟨Z1018,Z5469,Z1018,Z1018⟩,⟨Z1907,Z6298,Z1907,Z1907⟩,⟨Z2679,(R Z7077 u118 118),Z2679,Z2679⟩⟩,⟨⟨Z336,Z5043,Z336,Z336⟩,⟨(R u96 Z1232 96),Z5692,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2048 48),Z6572,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u57 Z3003 57),(R Z7270 u123 123),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z559 u73 73),Z5163,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u32 Z1534 32),Z5861,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2253 48),(R Z6777 u123 123),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3437,Z7416,Z3437,Z3437⟩⟩,⟨⟨Z745,Z5283,Z745,Z745⟩,⟨Z1761,(R Z6080 u70 70),Z1761,Z1761⟩,⟨(R u112 Z2431 112),(R Z6939 u70 70),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3880,Z7553,Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z158,Z4860,Z158,Z158⟩,⟨(R u21 Z1044 21),Z5495,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1936,(R Z6342 u123 123),Z1936,Z1936⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),Z7101,(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z360,Z5069,Z360,Z360⟩,⟨(R Z1333 u58 58),Z5745,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z6612 u118 118),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R u125 Z3133 125),Z7313,(R u125 Z3133 125),(R u125 Z3133 125)⟩⟩,⟨⟨Z613,Z5193,Z613,Z613⟩,⟨(R u32 Z1579 32),(R Z5934 u118 118),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2302,Z6808,Z2302,Z2302⟩,⟨Z3589,Z7457,Z3589,Z3589⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5313,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1809,Z6120,Z1809,Z1809⟩,⟨(R u112 Z2477 112),(R Z6965 u70 70),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z4512,Z7605,Z4512,Z4512⟩⟩⟩,⟨⟨⟨Z184,Z4921,Z184,Z184⟩,⟨(R (R (R Z1145 u70 70) u85 85) u118 118),Z5547,(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,⟨Z1989,(R Z6384 u118 118),Z1989,Z1989⟩,⟨Z2835,Z7148,Z2835,Z2835⟩⟩,⟨⟨Z478,Z5098,Z478,Z478⟩,⟨(R u89 Z1398 89),Z5787,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2171,(R Z6668 u123 123),Z2171,Z2171⟩,⟨(R Z3184 u58 58),(R Z7360 u123 123),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z658,Z5221,Z658,Z658⟩,⟨(R u96 Z1644 96),Z5996,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2343,Z6865,Z2343,Z2343⟩,⟨Z3680,(R Z7484 u123 123),Z3680,Z3680⟩⟩,⟨⟨(R Z933 u81 81),Z5368,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1840,(R Z6164 u123 123),Z1840,Z1840⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),(R Z7010 u70 70),(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,⟨Z4751,(R Z7739 u123 123),Z4751,Z4751⟩⟩⟩,⟨⟨⟨Z263,Z4962,Z263,Z263⟩,⟨Z1193,Z5584,Z1193,Z1193⟩,⟨Z2019,Z6436,Z2019,Z2019⟩,⟨(R u57 (R u49 Z2907 49) 57),Z7206,(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩,⟨⟨(R Z510 u73 73),Z5138,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u96 Z1452 96),Z5825,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2208,(R (R Z6729 u70 70) u123 123),Z2208,Z2208⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7386 u123 123),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z694,Z5257,Z694,Z694⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6040 u70 70),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2386 112),(R Z6897 u70 70),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3829,Z7531,Z3829,Z3829⟩⟩,⟨⟨(R Z984 u81 81),Z5415,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1865,Z6242,Z1865,Z1865⟩,⟨Z2646,Z7049,Z2646,Z2646⟩,⟨Z4779,(R Z7774 u123 123),Z4779,Z4779⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4817,(R Z7823 u118 118),(R u65 Z115 65)⟩,⟨Z1023,Z5473,Z1023,Z1023⟩,⟨Z1920,Z6318,Z1920,Z1920⟩,⟨(R u125 (R u113 Z2724 113) 125),Z7085,(R u125 (R u113 Z2724 113) 125),(R u125 (R u113 Z2724 113) 125)⟩⟩,⟨⟨Z345,Z5056,Z345,Z345⟩,⟨(R u96 Z1241 96),Z5701,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2064 112),Z6580,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z3011 57),(R Z7281 u123 123),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z564 u73 73),Z5172,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u96 Z1548 96),Z5865,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2260 48),Z6785,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3455,(R Z7421 u123 123),Z3455,Z3455⟩⟩,⟨⟨Z761,Z5291,Z761,Z761⟩,⟨Z1770,(R Z6088 u70 70),Z1770,Z1770⟩,⟨(R u112 Z2435 112),(R (R Z6944 u70 70) u123 123),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3984,(R Z7562 u123 123),Z3984,Z3984⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z4874,(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z5503,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1948,Z6362,Z1948,Z1948⟩,⟨Z2817,Z7128,Z2817,Z2817⟩⟩,⟨⟨Z379,Z5073,Z379,Z379⟩,⟨(R u89 Z1339 89),Z5758,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z6624 u123 123),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R u125 Z3140 125),(R Z7318 u123 123),(R u125 Z3140 125),(R u125 Z3140 125)⟩⟩,⟨⟨Z618,Z5198,Z618,Z618⟩,⟨(R u96 Z1599 96),Z5958,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2319 u61 61),(R Z6816 u123 123),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3616,(R Z7463 u118 118),Z3616,Z3616⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5323,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1814,Z6136,Z1814,Z1814⟩,⟨(R u112 Z2481 112),(R Z6992 u70 70),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z4612,(R Z7610 u123 123),Z4612,Z4612⟩⟩⟩,⟨⟨⟨Z188,Z4929,Z188,Z188⟩,⟨(R u21 Z1149 21),Z5557,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1999,Z6412,Z1999,Z1999⟩,⟨Z2839,Z7154,Z2839,Z2839⟩⟩,⟨⟨Z497,Z5105,Z497,Z497⟩,⟨(R u32 Z1420 32),Z5798,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2180,(R (R Z6682 u118 118) u123 123),Z2180,Z2180⟩,⟨(R Z3234 u61 61),(R Z7368 u123 123),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨(R Z666 u73 73),Z5227,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1649 96),Z6006,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2352 48),(R Z6872 u123 123),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3733,Z7494,Z3733,Z3733⟩⟩,⟨⟨(R (R (R Z957 u3 3) u17 17) u147 147),Z5378,(R (R (R Z957 u3 3) u17 17) u147 147),(R (R (R Z957 u3 3) u17 17) u147 147)⟩,⟨Z1846,Z6182,Z1846,Z1846⟩,⟨(R u122 (R u113 Z2556 113) 122),(R (R Z7017 u70 70) u118 118),(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩,⟨Z4758,(R Z7749 u118 118),Z4758,Z4758⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z4981,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R Z1198 u85 85),Z5603,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2023,Z6536,Z2023,Z2023⟩,⟨(R u122 Z2989 122),Z7211,(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨Z522,Z5143,Z522,Z522⟩,⟨(R u21 Z1474 21),Z5833,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2226,Z6740,Z2226,Z2226⟩,⟨Z3335,Z7398,Z3335,Z3335⟩⟩,⟨⟨(R Z719 u70 70),Z5261,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R Z6048 u70 70),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2390 112),(R (R Z6912 u70 70) u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3860,Z7535,Z3860,Z3860⟩⟩,⟨⟨Z989,Z5423,Z989,Z989⟩,⟨Z1869,Z6262,Z1869,Z1869⟩,⟨Z2660,Z7060,Z2660,Z2660⟩,⟨Z4785,Z7783,Z4785,Z4785⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4800,(R Z7798 u118 118),(R u65 Z23 65)⟩,⟨Z999,Z5430,Z999,Z999⟩,⟨(R (R (R Z1893 u5 5) u33 33) u165 165),Z6272,(R (R (R Z1893 u5 5) u33 33) u165 165),(R (R (R Z1893 u5 5) u33 33) u165 165)⟩,⟨Z2672,(R Z7066 u123 123),Z2672,Z2672⟩⟩,⟨⟨Z320,Z5001,Z320,Z320⟩,⟨(R u32 Z1210 32),Z5669,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2032 48),Z6546,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u122 (R Z2994 u121 121) 122),(R Z7222 u118 118),(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5148,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u125 (R u89 Z1511 89) 125),Z5848,(R u125 (R u89 Z1511 89) 125),(R u125 (R u89 Z1511 89) 125)⟩,⟨Z2237,(R Z6746 u123 123),Z2237,Z2237⟩,⟨Z3394,Z7405,Z3394,Z3394⟩⟩,⟨⟨Z735,Z5266,Z735,Z735⟩,⟨Z1751,(R Z6066 u70 70),Z1751,Z1751⟩,⟨(R u48 Z2408 48),(R Z6926 u70 70),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3873,Z7542,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4828,(R Z7838 u123 123),(R u65 Z126 65)⟩,⟨Z1035,Z5479,Z1035,Z1035⟩,⟨Z1927,Z6324,Z1927,Z1927⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R Z7090 u118 118),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z351,Z5062,Z351,Z351⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5720,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u112 Z2073 112),(R Z6594 u123 123),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3073 u58 58),Z7299,(R Z3073 u58 58),(R Z3073 u58 58)⟩⟩,⟨⟨Z581,Z5183,Z581,Z581⟩,⟨(R u96 Z1560 96),(R Z5879 u70 70),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2275 112),(R Z6791 u123 123),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3510,(R Z7448 u118 118),Z3510,Z3510⟩⟩,⟨⟨Z773,Z5304,Z773,Z773⟩,⟨Z1796,Z6106,Z1796,Z1796⟩,⟨(R u48 Z2467 48),(R (R Z6954 u70 70) u118 118),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z4200,(R Z7592 u118 118),Z4200,Z4200⟩⟩⟩,⟨⟨⟨Z177,Z4904,Z177,Z177⟩,⟨(R u21 Z1102 21),Z5508,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R Z1972 u70 70),Z6373,(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨Z2827,Z7137,Z2827,Z2827⟩⟩,⟨⟨(R Z403 u70 70),Z5088,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u122 Z1353 122),Z5775,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R Z2162 u58 58),Z6640,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u125 (R Z3153 u121 121) 125),Z7328,(R u125 (R Z3153 u121 121) 125),(R u125 (R Z3153 u121 121) 125)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5211,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1604 96),Z5974,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2332,Z6844,Z2332,Z2332⟩,⟨Z3652,Z7470,Z3652,Z3652⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5336,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1820,Z6146,Z1820,Z1820⟩,⟨(R u112 Z2487 112),(R Z7001 u70 70),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z4736,(R Z7623 u118 118),Z4736,Z4736⟩⟩⟩,⟨⟨⟨Z193,Z4937,Z193,Z193⟩,⟨(R u21 Z1164 21),Z5565,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2009,Z6422,Z2009,Z2009⟩,⟨Z2866,(R (R Z7165 u118 118) u123 123),Z2866,Z2866⟩⟩,⟨⟨Z503,Z5114,Z503,Z503⟩,⟨(R u32 Z1432 32),Z5809,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2199,(R Z6715 u70 70),Z2199,Z2199⟩,⟨Z3264,(R Z7375 u123 123),Z3264,Z3264⟩⟩,⟨⟨Z676,Z5236,Z676,Z676⟩,⟨(R u96 Z1654 96),(R Z6022 u123 123),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2363 48),(R Z6887 u70 70),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3760,Z7522,Z3760,Z3760⟩⟩,⟨⟨Z968,Z5393,Z968,Z968⟩,⟨Z1852,Z6208,Z1852,Z1852⟩,⟨(R u113 Z2605 113),(R (R Z7025 u70 70) u123 123),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z4767,(R Z7759 u118 118),Z4767,Z4767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4805,(R Z7806 u123 123),(R u65 Z63 65)⟩,⟨Z1015,Z5455,Z1015,Z1015⟩,⟨Z1899,Z6280,Z1899,Z1899⟩,⟨Z2676,Z7074,Z2676,Z2676⟩⟩,⟨⟨Z329,Z5015,Z329,Z329⟩,⟨(R u32 Z1219 32),Z5679,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2044 48),Z6556,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u122 Z2998 122),Z7253,(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨Z548,Z5158,Z548,Z548⟩,⟨(R u32 Z1523 32),Z5858,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2241 u123 123),Z6771,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3433,Z7413,Z3433,Z3433⟩⟩,⟨⟨Z739,Z5277,Z739,Z739⟩,⟨Z1757,(R Z6074 u70 70),Z1757,Z1757⟩,⟨(R u112 Z2428 112),(R Z6933 u70 70),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3877,Z7548,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4849,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1039,Z5486,Z1039,Z1039⟩,⟨Z1931,(R Z6332 u118 118),Z1931,Z1931⟩,⟨Z2796,Z7098,Z2796,Z2796⟩⟩,⟨⟨Z356,Z5066,Z356,Z356⟩,⟨Z1307,Z5742,Z1307,Z1307⟩,⟨(R u57 Z2086 57),Z6606,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3078 u58 58),Z7310,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z593,Z5189,Z593,Z593⟩,⟨(R u32 Z1575 32),Z5903,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2286 112),Z6799,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3536,Z7454,Z3536,Z3536⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5309,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1800,Z6114,Z1800,Z1800⟩,⟨(R u112 Z2474 112),(R Z6962 u70 70),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z4240,Z7599,Z4240,Z4240⟩⟩⟩,⟨⟨⟨Z181,Z4912,Z181,Z181⟩,⟨(R (R Z1142 u70 70) u85 85),Z5531,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R (R Z1976 u70 70) u118 118),Z6378,(R (R Z1976 u70 70) u118 118),(R (R Z1976 u70 70) u118 118)⟩,⟨Z2831,Z7141,Z2831,Z2831⟩⟩,⟨⟨Z471,Z5095,Z471,Z471⟩,⟨(R u89 Z1388 89),Z5784,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u122 Z2168 122),Z6658,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨Z3158,Z7356,Z3158,Z3158⟩⟩,⟨⟨Z652,Z5217,Z652,Z652⟩,⟨(R u32 Z1629 32),Z5990,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2339,(R Z6858 u118 118),Z2339,Z2339⟩,⟨Z3658,(R Z7477 u123 123),Z3658,Z3658⟩⟩,⟨⟨(R Z930 u81 81),Z5359,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1828,Z6154,Z1828,Z1828⟩,⟨(R u113 Z2511 113),(R Z7005 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z4743,Z7735,Z4743,Z4743⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z4956,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1181,Z5581,Z1181,Z1181⟩,⟨Z2015,(R Z6430 u118 118),Z2015,Z2015⟩,⟨(R Z2890 u118 118),Z7194,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R Z507 u73 73),Z5128,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u96 Z1446 96),Z5814,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2204,(R Z6725 u70 70),Z2204,Z2204⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7381 u123 123),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z680,Z5253,Z680,Z680⟩,⟨(R u96 Z1658 96),(R Z6034 u70 70),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2377 112),(R Z6894 u70 70),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3764,(R Z7526 u118 118),Z3764,Z3764⟩⟩,⟨⟨Z972,Z5412,Z972,Z972⟩,⟨Z1860,(R Z6226 u123 123),Z1860,Z1860⟩,⟨(R Z2626 u123 123),Z7043,(R Z2626 u123 123),(R Z2626 u123 123)⟩,⟨Z4775,Z7770,Z4775,Z4775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4809,(R Z7818 u118 118),(R u65 Z70 65)⟩,⟨Z1019,Z5470,Z1019,Z1019⟩,⟨Z1912,Z6300,Z1912,Z1912⟩,⟨Z2680,Z7078,Z2680,Z2680⟩⟩,⟨⟨Z341,Z5046,Z341,Z341⟩,⟨(R u96 Z1235 96),Z5694,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2050 48),Z6574,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3005,Z7272,Z3005,Z3005⟩⟩,⟨⟨(R Z560 u73 73),Z5167,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u32 Z1535 32),Z5862,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2254 48),Z6779,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3439,Z7417,Z3439,Z3439⟩⟩,⟨⟨Z746,Z5286,Z746,Z746⟩,⟨Z1762,(R (R Z6082 u70 70) u118 118),Z1762,Z1762⟩,⟨(R u112 Z2432 112),(R Z6940 u70 70),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3881,(R Z7555 u123 123),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z159,Z4868,Z159,Z159⟩,⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u149 149),Z5499,(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u149 149),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u149 149)⟩,⟨Z1937,(R Z6344 u123 123),Z1937,Z1937⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R Z7102 u118 118),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z375,Z5070,Z375,Z375⟩,⟨(R u89 Z1335 89),Z5746,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2110,Z6614,Z2110,Z2110⟩,⟨(R u125 Z3134 125),Z7314,(R u125 Z3134 125),(R u125 Z3134 125)⟩⟩,⟨⟨Z614,Z5194,Z614,Z614⟩,⟨(R u32 Z1580 32),(R Z5946 u123 123),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2304,Z6810,Z2304,Z2304⟩,⟨Z3591,(R Z7459 u123 123),Z3591,Z3591⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5317,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1811,Z6130,Z1811,Z1811⟩,⟨(R u112 Z2478 112),(R (R Z6966 u70 70) u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z4532,Z7606,Z4532,Z4532⟩⟩⟩,⟨⟨⟨Z185,Z4923,Z185,Z185⟩,⟨(R (R (R Z1146 u70 70) u85 85) u118 118),Z5548,(R (R (R Z1146 u70 70) u85 85) u118 118),(R (R (R Z1146 u70 70) u85 85) u118 118)⟩,⟨Z1990,Z6386,Z1990,Z1990⟩,⟨Z2836,(R Z7150 u123 123),Z2836,Z2836⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5100,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R u89 Z1400 89),Z5788,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u122 Z2172 122),(R Z6673 u118 118),(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u125 (R u122 Z3190 122) 125),Z7362,(R u125 (R u122 Z3190 122) 125),(R u125 (R u122 Z3190 122) 125)⟩⟩,⟨⟨Z659,Z5223,Z659,Z659⟩,⟨(R u96 Z1645 96),Z5998,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2349 48),(R Z6867 u123 123),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3708,Z7491,Z3708,Z3708⟩⟩,⟨⟨(R Z934 u81 81),Z5373,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1843,Z6170,Z1843,Z1843⟩,⟨(R u122 (R u113 Z2550 113) 122),(R (R Z7011 u70 70) u118 118),(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩,⟨Z4753,(R Z7743 u118 118),Z4753,Z4753⟩⟩⟩,⟨⟨⟨Z267,Z4969,Z267,Z267⟩,⟨(R Z1195 u85 85),Z5585,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2020,(R Z6442 u123 123),Z2020,Z2020⟩,⟨(R u122 Z2984 122),Z7207,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z512,Z5139,Z512,Z512⟩,⟨(R u96 Z1456 96),Z5826,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2209,Z6734,Z2209,Z2209⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7388 u118 118),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z695,Z5258,Z695,Z695⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6042 u70 70),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2387 112),(R (R Z6899 u70 70) u123 123),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3830,Z7532,Z3830,Z3830⟩⟩,⟨⟨(R Z985 u81 81),Z5416,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1866,Z6254,Z1866,Z1866⟩,⟨Z2647,(R Z7051 u123 123),Z2647,Z2647⟩,⟨Z4780,Z7776,Z4780,Z4780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4818,(R (R Z7825 u118 118) u123 123),(R u65 Z116 65)⟩,⟨Z1025,Z5475,Z1025,Z1025⟩,⟨Z1922,Z6320,Z1922,Z1922⟩,⟨Z2748,Z7086,Z2748,Z2748⟩⟩,⟨⟨Z347,Z5057,Z347,Z347⟩,⟨(R u96 Z1244 96),Z5702,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2065 112),(R Z6582 u118 118),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z3012 57),(R (R Z7285 u118 118) u123 123),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z565,Z5173,Z565,Z565⟩,⟨(R u96 Z1549 96),Z5869,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2261 48),Z6786,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3456,Z7444,Z3456,Z3456⟩⟩,⟨⟨Z765,Z5293,Z765,Z765⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R Z6094 u70 70) u123 123),(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R u48 Z2457 48),(R Z6949 u70 70),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z4028,Z7588,Z4028,Z4028⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z4877,(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z5504,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1950,Z6366,Z1950,Z1950⟩,⟨Z2818,Z7130,Z2818,Z2818⟩⟩,⟨⟨Z386,Z5077,Z386,Z386⟩,⟨(R u122 (R u89 Z1340 89) 122),Z5759,(R u122 (R u89 Z1340 89) 122),(R u122 (R u89 Z1340 89) 122)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6630,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R u125 Z3141 125),Z7322,(R u125 Z3141 125),(R u125 Z3141 125)⟩⟩,⟨⟨Z621,Z5200,Z621,Z621⟩,⟨(R u96 Z1600 96),Z5960,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2326,Z6840,Z2326,Z2326⟩,⟨Z3617,Z7464,Z3617,Z3617⟩⟩,⟨⟨Z883,Z5325,Z883,Z883⟩,⟨Z1815,Z6138,Z1815,Z1815⟩,⟨(R u112 Z2482 112),(R Z6994 u70 70),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z4680,(R Z7613 u118 118),Z4680,Z4680⟩⟩⟩,⟨⟨⟨Z189,Z4931,Z189,Z189⟩,⟨(R u21 Z1159 21),Z5560,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2002,Z6414,Z2002,Z2002⟩,⟨Z2841,(R Z7156 u123 123),Z2841,Z2841⟩⟩,⟨⟨Z498,Z5106,Z498,Z498⟩,⟨(R u32 Z1425 32),Z5800,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u122 Z2182 122),(R (R Z6684 u118 118) u123 123),(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R Z3235 u61 61),Z7370,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨(R Z667 u73 73),Z5229,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1650 96),Z6008,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2359 48),(R Z6874 u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3735,Z7495,Z3735,Z3735⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5380,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1847,Z6194,Z1847,Z1847⟩,⟨(R u122 (R u113 Z2557 113) 122),(R Z7018 u70 70),(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,⟨Z4760,Z7750,Z4760,Z4760⟩⟩⟩,⟨⟨⟨Z300,Z4992,Z300,Z300⟩,⟨Z1199,Z5649,Z1199,Z1199⟩,⟨Z2024,Z6538,Z2024,Z2024⟩,⟨(R u122 Z2990 122),(R Z7213 u123 123),(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨Z531,Z5144,Z531,Z531⟩,⟨(R u21 Z1480 21),Z5834,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2228,Z6741,Z2228,Z2228⟩,⟨Z3337,Z7401,Z3337,Z3337⟩⟩,⟨⟨Z720,Z5262,Z720,Z720⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R Z6050 u70 70),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2402 48),(R Z6918 u70 70),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3861,(R Z7537 u123 123),Z3861,Z3861⟩⟩,⟨⟨Z990,Z5426,Z990,Z990⟩,⟨Z1870,Z6264,Z1870,Z1870⟩,⟨Z2664,Z7061,Z2664,Z2664⟩,⟨Z4789,(R Z7787 u118 118),Z4789,Z4789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4802,Z7799,(R u65 Z24 65)⟩,⟨Z1003,Z5433,Z1003,Z1003⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z6274 u118 118),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2673,Z7068,Z2673,Z2673⟩⟩,⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z5002,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1215 32),Z5671,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2035 48),Z6548,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u122 (R Z2995 u121 121) 122),(R Z7225 u123 123),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z544,Z5152,Z544,Z544⟩,⟨(R u32 Z1520 32),Z5849,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2238 u123 123),Z6757,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3395,(R Z7406 u118 118),Z3395,Z3395⟩⟩,⟨⟨Z736,Z5267,Z736,Z736⟩,⟨Z1753,(R Z6068 u70 70),Z1753,Z1753⟩,⟨(R u48 Z2409 48),(R (R Z6927 u70 70) u118 118),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3874,(R Z7544 u123 123),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4839,(R (R Z7844 u118 118) u123 123),(R u65 Z127 65)⟩,⟨Z1036,Z5480,Z1036,Z1036⟩,⟨Z1928,Z6326,Z1928,Z1928⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),Z7091,(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z352,Z5063,Z352,Z352⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5721,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2074 112),(R Z6596 u123 123),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3074 u58 58),Z7300,(R Z3074 u58 58),(R Z3074 u58 58)⟩⟩,⟨⟨Z588,Z5184,Z588,Z588⟩,⟨(R u96 Z1561 96),Z5883,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2279 112),Z6796,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3512,Z7449,Z3512,Z3512⟩⟩,⟨⟨Z774,Z5305,Z774,Z774⟩,⟨Z1797,Z6108,Z1797,Z1797⟩,⟨(R u48 Z2471 48),(R Z6955 u70 70),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z4212,Z7593,Z4212,Z4212⟩⟩⟩,⟨⟨⟨Z178,Z4906,Z178,Z178⟩,⟨(R u21 Z1105 21),Z5526,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R Z1973 u70 70) u118 118),Z6374,(R (R Z1973 u70 70) u118 118),(R (R Z1973 u70 70) u118 118)⟩,⟨Z2828,Z7138,Z2828,Z2828⟩⟩,⟨⟨Z404,Z5092,Z404,Z404⟩,⟨Z1360,Z5776,Z1360,Z1360⟩,⟨Z2164,(R Z6646 u123 123),Z2164,Z2164⟩,⟨(R u125 (R Z3154 u121 121) 125),(R Z7330 u123 123),(R u125 (R Z3154 u121 121) 125),(R u125 (R Z3154 u121 121) 125)⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5213,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1605 96),Z5976,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u125 Z2333 125),(R Z6846 u123 123),(R u125 Z2333 125),(R u125 Z2333 125)⟩,⟨Z3653,(R Z7472 u123 123),Z3653,Z3653⟩⟩,⟨⟨Z920,Z5337,Z920,Z920⟩,⟨Z1821,Z6148,Z1821,Z1821⟩,⟨(R u113 Z2506 113),(R Z7002 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z4737,(R (R Z7625 u118 118) u123 123),Z4737,Z4737⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4940,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1167,Z5573,Z1167,Z1167⟩,⟨Z2010,Z6424,Z2010,Z2010⟩,⟨Z2872,(R Z7168 u123 123),Z2872,Z2872⟩⟩,⟨⟨Z504,Z5116,Z504,Z504⟩,⟨(R u96 Z1440 96),Z5811,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2201,(R Z6716 u70 70),Z2201,Z2201⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7377,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z677,Z5242,Z677,Z677⟩,⟨(R u96 Z1655 96),(R Z6024 u123 123),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2364 48),(R Z6888 u70 70),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3761,Z7523,Z3761,Z3761⟩⟩,⟨⟨Z969,Z5394,Z969,Z969⟩,⟨Z1853,Z6212,Z1853,Z1853⟩,⟨(R u113 Z2613 113),(R (R Z7027 u70 70) u118 118),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z4769,(R (R Z7761 u118 118) u123 123),Z4769,Z4769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4806,(R Z7808 u118 118),(R u65 Z64 65)⟩,⟨Z1016,Z5459,Z1016,Z1016⟩,⟨Z1901,(R Z6286 u123 123),Z1901,Z1901⟩,⟨Z2677,Z7075,Z2677,Z2677⟩⟩,⟨⟨Z330,Z5016,Z330,Z330⟩,⟨(R u32 Z1221 32),Z5681,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2045 48),(R Z6564 u123 123),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u57 Z3000 57),(R Z7255 u123 123),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z555,Z5160,Z555,Z555⟩,⟨(R u32 Z1531 32),Z5859,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2242,Z6772,Z2242,Z2242⟩,⟨Z3434,Z7414,Z3434,Z3434⟩⟩,⟨⟨Z740,Z5280,Z740,Z740⟩,⟨Z1759,(R Z6076 u70 70),Z1759,Z1759⟩,⟨(R u112 Z2429 112),(R Z6936 u70 70),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3878,(R Z7550 u123 123),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z139,Z4854,Z139,Z139⟩,⟨Z1040,Z5487,Z1040,Z1040⟩,⟨Z1933,Z6334,Z1933,Z1933⟩,⟨Z2797,Z7099,Z2797,Z2797⟩⟩,⟨⟨Z357,Z5067,Z357,Z357⟩,⟨Z1321,Z5743,Z1321,Z1321⟩,⟨(R u57 Z2089 57),Z6608,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u122 Z3093 122),Z7311,(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨Z600,Z5191,Z600,Z600⟩,⟨(R u32 Z1576 32),Z5919,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2287 112),Z6802,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3542,Z7455,Z3542,Z3542⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5311,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1801,Z6116,Z1801,Z1801⟩,⟨(R u112 Z2475 112),(R Z6963 u70 70),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z4348,(R Z7600 u118 118),Z4348,Z4348⟩⟩⟩,⟨⟨⟨Z182,Z4914,Z182,Z182⟩,⟨(R (R Z1143 u85 85) u118 118),Z5537,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1977,Z6380,Z1977,Z1977⟩,⟨Z2833,(R Z7143 u123 123),Z2833,Z2833⟩⟩,⟨⟨Z472,Z5096,Z472,Z472⟩,⟨(R u89 Z1389 89),Z5785,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2169,Z6660,Z2169,Z2169⟩,⟨(R (R Z3179 u58 58) u61 61),(R Z7357 u118 118),(R (R Z3179 u58 58) u61 61),(R (R Z3179 u58 58) u61 61)⟩⟩,⟨⟨Z653,Z5218,Z653,Z653⟩,⟨(R u32 Z1636 32),Z5992,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u125 Z2340 125),(R Z6861 u123 123),(R u125 Z2340 125),(R u125 Z2340 125)⟩,⟨Z3672,(R Z7479 u118 118),Z3672,Z3672⟩⟩,⟨⟨(R Z931 u81 81),Z5360,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1834,Z6156,Z1834,Z1834⟩,⟨(R u113 Z2513 113),(R (R Z7007 u70 70) u123 123),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z4745,(R Z7736 u118 118),Z4745,Z4745⟩⟩⟩,⟨⟨⟨Z261,Z4957,Z261,Z261⟩,⟨Z1184,Z5582,Z1184,Z1184⟩,⟨Z2016,(R Z6432 u118 118),Z2016,Z2016⟩,⟨Z2891,(R Z7197 u118 118),Z2891,Z2891⟩⟩,⟨⟨(R Z508 u73 73),Z5133,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1450 96),Z5816,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2205,(R (R Z6726 u70 70) u118 118),Z2205,Z2205⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7383 u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z689,Z5254,Z689,Z689⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6036 u70 70),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2378 112),(R Z6895 u70 70),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3827,Z7527,Z3827,Z3827⟩⟩,⟨⟨Z980,Z5413,Z980,Z980⟩,⟨Z1863,Z6234,Z1863,Z1863⟩,⟨Z2628,Z7045,Z2628,Z2628⟩,⟨Z4776,(R Z7771 u118 118),Z4776,Z4776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4812,Z7819,(R u65 Z71 65)⟩,⟨Z1021,Z5471,Z1021,Z1021⟩,⟨Z1918,Z6310,Z1918,Z1918⟩,⟨(R u125 (R u113 Z2718 113) 125),(R Z7080 u123 123),(R u125 (R u113 Z2718 113) 125),(R u125 (R u113 Z2718 113) 125)⟩⟩,⟨⟨Z342,Z5053,Z342,Z342⟩,⟨(R u96 Z1236 96),Z5695,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2058 112),Z6576,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3006,(R Z7273 u118 118),Z3006,Z3006⟩⟩,⟨⟨(R Z561 u73 73),Z5168,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1546 96),Z5863,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2255 48),Z6780,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3452,(R Z7418 u118 118),Z3452,Z3452⟩⟩,⟨⟨Z747,Z5287,Z747,Z747⟩,⟨Z1763,(R (R Z6084 u70 70) u118 118),Z1763,Z1763⟩,⟨(R u112 Z2433 112),(R (R Z6941 u70 70) u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3885,(R Z7557 u118 118),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z160,Z4869,Z160,Z160⟩,⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5501,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨Z1941,Z6350,Z1941,Z1941⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),Z7103,(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z377,Z5071,Z377,Z377⟩,⟨(R u122 (R u89 Z1337 89) 122),Z5749,(R u122 (R u89 Z1337 89) 122),(R u122 (R u89 Z1337 89) 122)⟩,⟨(R Z2130 u121 121),Z6616,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R u125 Z3135 125),(R Z7315 u118 118),(R u125 Z3135 125),(R u125 Z3135 125)⟩⟩,⟨⟨Z616,Z5196,Z616,Z616⟩,⟨(R u32 Z1581 32),(R Z5954 u70 70),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2310,Z6811,Z2310,Z2310⟩,⟨Z3614,Z7461,Z3614,Z3614⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5318,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1812,Z6132,Z1812,Z1812⟩,⟨(R u112 Z2479 112),(R Z6967 u70 70),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z4536,(R Z7607 u118 118),Z4536,Z4536⟩⟩⟩,⟨⟨⟨Z186,Z4926,Z186,Z186⟩,⟨(R (R Z1147 u70 70) u118 118),Z5553,(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨Z1993,Z6388,Z1993,Z1993⟩,⟨Z2837,Z7152,Z2837,Z2837⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5101,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨Z1403,Z5792,Z1403,Z1403⟩,⟨(R u122 Z2176 122),(R Z6675 u118 118),(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R u125 (R u122 Z3191 122) 125),Z7363,(R u125 (R u122 Z3191 122) 125),(R u125 (R u122 Z3191 122) 125)⟩⟩,⟨⟨Z664,Z5224,Z664,Z664⟩,⟨(R u96 Z1646 96),Z6000,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2350 48),(R Z6869 u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3710,Z7492,Z3710,Z3710⟩⟩,⟨⟨Z936,Z5374,Z936,Z936⟩,⟨Z1844,Z6174,Z1844,Z1844⟩,⟨(R u113 Z2551 113),(R (R Z7014 u70 70) u123 123),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z4754,(R Z7746 u123 123),Z4754,Z4754⟩⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z4971,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨(R Z1196 u85 85),Z5586,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2021,(R Z6444 u123 123),Z2021,Z2021⟩,⟨(R u122 Z2985 122),Z7208,(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z518,Z5140,Z518,Z518⟩,⟨(R u96 Z1458 96),Z5827,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2217,Z6735,Z2217,Z2217⟩,⟨Z3331,(R (R Z7390 u118 118) u123 123),Z3331,Z3331⟩⟩,⟨⟨Z697,Z5259,Z697,Z697⟩,⟨Z1712,(R Z6044 u70 70),Z1712,Z1712⟩,⟨(R u112 Z2388 112),(R Z6903 u70 70),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3831,Z7533,Z3831,Z3831⟩⟩,⟨⟨(R Z986 u81 81),Z5417,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1867,Z6258,Z1867,Z1867⟩,⟨Z2648,Z7055,Z2648,Z2648⟩,⟨Z4783,(R Z7777 u118 118),Z4783,Z4783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4819,(R Z7828 u123 123),(R u65 Z117 65)⟩,⟨Z1028,Z5476,Z1028,Z1028⟩,⟨Z1923,Z6321,Z1923,Z1923⟩,⟨Z2749,Z7087,Z2749,Z2749⟩⟩,⟨⟨Z348,Z5058,Z348,Z348⟩,⟨(R u96 Z1245 96),Z5704,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2067 112),(R Z6584 u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z3015 57),(R Z7288 u123 123),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z567,Z5177,Z567,Z567⟩,⟨(R u96 Z1556 96),Z5870,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2269 112),Z6787,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3458,Z7445,Z3458,Z3458⟩⟩,⟨⟨Z767,Z5299,Z767,Z767⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R Z6096 u70 70) u123 123),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2458 48),(R Z6950 u70 70),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z4124,Z7589,Z4124,Z4124⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z4900,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨Z1095,Z5505,Z1095,Z1095⟩,⟨Z1951,Z6368,Z1951,Z1951⟩,⟨Z2821,Z7131,Z2821,Z2821⟩⟩,⟨⟨Z389,Z5078,Z389,Z389⟩,⟨(R u89 Z1341 89),Z5764,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2136,Z6632,Z2136,Z2136⟩,⟨(R u125 Z3147 125),Z7324,(R u125 Z3147 125),(R u125 Z3147 125)⟩⟩,⟨⟨Z622,Z5202,Z622,Z622⟩,⟨(R u96 Z1601 96),Z5964,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u125 Z2327 125),Z6841,(R u125 Z2327 125),(R u125 Z2327 125)⟩,⟨Z3618,(R Z7466 u123 123),Z3618,Z3618⟩⟩,⟨⟨(R (R (R Z904 u2 2) u17 17) u146 146),Z5330,(R (R (R Z904 u2 2) u17 17) u146 146),(R (R (R Z904 u2 2) u17 17) u146 146)⟩,⟨Z1817,Z6140,Z1817,Z1817⟩,⟨(R u112 Z2483 112),(R Z6995 u70 70),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z4720,(R Z7618 u118 118),Z4720,Z4720⟩⟩⟩,⟨⟨⟨Z190,Z4932,Z190,Z190⟩,⟨(R u21 Z1160 21),Z5562,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2004,Z6416,Z2004,Z2004⟩,⟨Z2843,(R Z7158 u118 118),Z2843,Z2843⟩⟩,⟨⟨Z500,Z5107,Z500,Z500⟩,⟨(R u32 Z1426 32),Z5804,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2184,(R Z6694 u123 123),Z2184,Z2184⟩,⟨(R u125 Z3251 125),Z7371,(R u125 Z3251 125),(R u125 Z3251 125)⟩⟩,⟨⟨(R Z669 u73 73),Z5230,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1651 96),(R Z6012 u118 118),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2360 48),(R (R Z6876 u118 118) u123 123),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3741,(R Z7496 u118 118),Z3741,Z3741⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5381,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1848,Z6198,Z1848,Z1848⟩,⟨(R u113 Z2558 113),(R (R Z7020 u70 70) u123 123),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z4761,(R Z7752 u123 123),Z4761,Z4761⟩⟩⟩,⟨⟨⟨Z308,Z4996,Z308,Z308⟩,⟨(R Z1200 u85 85),Z5652,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2025,Z6540,Z2025,Z2025⟩,⟨(R u122 Z2991 122),Z7217,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z5145,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R (R Z1489 u25 25) u61 61),Z5835,(R (R Z1489 u25 25) u61 61),(R (R Z1489 u25 25) u61 61)⟩,⟨Z2230,Z6742,Z2230,Z2230⟩,⟨Z3339,Z7402,Z3339,Z3339⟩⟩,⟨⟨(R Z721 u70 70),Z5263,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R Z6052 u70 70),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2403 48),(R Z6922 u70 70),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3862,Z7539,Z3862,Z3862⟩⟩,⟨⟨Z991,Z5427,Z991,Z991⟩,⟨Z1871,Z6266,Z1871,Z1871⟩,⟨Z2666,Z7062,Z2666,Z2666⟩,⟨Z4791,(R (R Z7789 u118 118) u123 123),Z4791,Z4791⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31403 ok31403)
