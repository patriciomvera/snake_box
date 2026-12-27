import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s44941 : Store4 := (node (node (node (node (node (node (lf 1589410) (lf 3473751) (lf 1589410) (lf 1589410)) (node (lf 3288719405) (lf 918844286085726280) (lf 3288719405) (lf 3288719405)) (node (lf 8707800064226900869260) (lf 9076689871766028861448) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1639378441399271468) (lf 1098968476816850980) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 114908697059469) (lf 810737552788455440) (lf 114908697059469) (lf 114908697059469)) (node (lf 135802505322647) (lf 1144052854756982908) (lf 135802505322647) (lf 135802505322647)) (node (lf 102762089264516544363790356) (lf 9076680866765797359628) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139654621749462) (lf 1098989367538040870) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 119309428007049) (lf 1116982328255512604) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228309039) (lf 738678859104550926) (lf 4228309039) (lf 4228309039)) (node (lf 5973286937) (lf 6051207677487115059220) (lf 5973286937) (lf 5973286937)) (node (lf 17114816759) (lf 1099008059235991602) (lf 17114816759) (lf 17114816759))) (node (node (lf 99517413531813) (lf 810743601377476654) (lf 99517413531813) (lf 99517413531813)) (node (lf 117661570228418) (lf 1157536168196784198) (lf 117661570228418) (lf 117661570228418)) (node (lf 8523604055) (lf 9224470996535902896148) (lf 8523604055) (lf 8523604055)) (lf 3227941))) (node (node (node (lf 109962438246537) (lf 3408241) (lf 109962438246537) (lf 109962438246537)) (node (lf 16174686381) (lf 963882481382768716) (lf 16174686381) (lf 16174686381)) (node (lf 113813078204559) (lf 666609713215078412) (lf 113813078204559) (lf 113813078204559)) (node (lf 131957100495022) (lf 8707755005684329529380) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 46732801187861) (lf 734172511369134104) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639145) (lf 7896017195049270280216) (lf 12416639145) (lf 12416639145)) (node (lf 121510330671253) (lf 9224434963340837355532) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905641107641) (lf 137447141163050) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10478020867438799912972) (lf 918823944785068062) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 9371806279240076607646) (lf 90162772344865) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 52232909905995) (lf 9002749779680795328532) (lf 52232909905995) (lf 52232909905995)) (node (lf 2105593) (lf 9224434994127162933316) (lf 2105593) (lf 2105593))) (node (node (lf 10920724719606218129416) (lf 1135014320159031342) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 13490512009) (lf 639585916427550728) (lf 13490512009) (lf 13490512009)) (node (lf 778321) (lf 1062931982679588886) (lf 778321) (lf 778321)) (lf 3375413))) (node (node (node (lf 42334217707533) (lf 3506553) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339638464533) (lf 1144027565989544014) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436448785) (lf 7305649320498383061004) (lf 5436448785) (lf 5436448785)) (node (lf 16175177905) (lf 9224480012531250675748) (lf 16175177905) (lf 16175177905))) (node (node (lf 30238650343447) (lf 954852741401444376) (lf 30238650343447) (lf 30238650343447)) (node (lf 11585104751533025091634) (lf 6715425577628246376478) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 65426780905495) (lf 9076473702282449567758) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144052860663447770) (lf 1098989367538040874) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 1302559) (lf 810740302842593320) (lf 1302559) (lf 1302559)) (node (lf 2105533) (lf 111061479538726) (lf 2105533) (lf 2105533)) (node (lf 14698569931) (lf 909808493555695636) (lf 14698569931) (lf 14698569931)) (node (lf 3440913) (lf 9076861044835752968266) (lf 3440913) (lf 3440913))) (node (node (lf 59926672416811) (lf 1116991674574110772) (lf 59926672416811) (lf 59926672416811)) (node (lf 1053962173398212802) (lf 7748308125674411048968) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 2105561) (lf 1098960780235522070) (lf 2105561) (lf 2105561)) (lf 3227973))) (node (node (node (lf 113810124972175) (lf 3383707) (lf 113810124972175) (lf 113810124972175)) (node (lf 1098981675520925844) (lf 1117010366271782998) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 185823237144659) (lf 891789696731267084) (lf 185823237144659) (lf 185823237144659)) (node (lf 136355885252788) (lf 135247849472038) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 1253401) (lf 810737553593761820) (lf 1253401) (lf 1253401)) (node (lf 12685107381) (lf 9298140910026889052236) (lf 12685107381) (lf 12685107381)) (node (lf 135804116066455) (lf 909805195020812302) (lf 135804116066455) (lf 135804116066455)) (node (lf 139105067180221) (lf 1098986069003108402) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1318945) (lf 810742501865848876) (lf 1318945) (lf 1318945)) (node (lf 178126521466949) (lf 141303082745898) (lf 178126521466949) (lf 178126521466949)) (node (lf 14832853197) (lf 8707745989688981749780) (lf 14832853197) (lf 14832853197)) (lf 3490073)) (node (node (lf 130304812884109) (lf 1135007172595253302) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724082829) (lf 1107960283042988040) (lf 114912724082829) (lf 114912724082829)) (node (lf 16644964520) (lf 9076897045045469675542) (lf 16644964520) (lf 16644964520)) (lf 3408207)))) (node (node (node (node (lf 40134926016521) (lf 3318163) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288703017) (lf 954873085252239432) (lf 3288703017) (lf 3288703017)) (node (lf 1695823) (lf 9002920909869565952008) (lf 1695823) (lf 1695823)) (node (lf 132507057627309) (lf 891802890870865956) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 97316510998665) (lf 918823943845543952) (lf 97316510998665) (lf 97316510998665)) (node (lf 135252682399894) (lf 6346364587667236257808) (lf 135252682399894) (lf 135252682399894)) (node (lf 134704738771155) (lf 9002902897670079692812) (lf 134704738771155) (lf 134704738771155)) (node (lf 2039929) (lf 1108000964973576230) (lf 2039929) (lf 2039929))) (node (node (lf 7969822190145161576584) (lf 878294296917508126) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8523341871) (lf 909815644944941070) (lf 8523341871) (lf 8523341871)) (node (lf 16711885015) (lf 7305586274501646270484) (lf 16711885015) (lf 16711885015)) (node (lf 17114816703) (lf 1126035154961088562) (lf 17114816703) (lf 17114816703))) (node (node (lf 98967590576290) (lf 918829992434565166) (lf 98967590576290) (lf 98967590576290)) (node (lf 44535120453641) (lf 1098993765584617505) (lf 44535120453641) (lf 44535120453641)) (node (lf 8523603999) (lf 738672805616582678) (lf 8523603999) (lf 8523603999)) (lf 3211559))) (node (node (node (lf 352269) (lf 3506545) (lf 352269) (lf 352269)) (node (lf 8855234388183685070992) (lf 1135019267223158860) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14966972615) (lf 7305577262904345001996) (lf 14966972615) (lf 14966972615)) (node (lf 1657395039200706640) (lf 7748542328248197529636) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 1243039680132481045) (lf 756694357796782104) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12416622745) (lf 9298113862040845713436) (lf 12416622745) (lf 12416622745)) (node (lf 8117540287063797563540) (lf 666610813532012558) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 69827377979483) (lf 1062957271447273514) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 85837127663781805736230924) (lf 954870333990141982) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 499761) (lf 891802890870751265) (lf 499761) (lf 499761)) (node (lf 121510733439179) (lf 81367216209940) (lf 121510733439179) (lf 121510733439179)) (node (lf 3449251) (lf 9076707920249398837318) (lf 3449251) (lf 3449251))) (node (node (lf 12416524453) (lf 837768497676632116) (lf 12416524453) (lf 12416524453)) (node (lf 119310502109321) (lf 9002650693891923230728) (lf 119310502109321) (lf 119310502109321)) (node (lf 729169) (lf 82466727870486) (lf 729169) (lf 729169)) (lf 3359035))) (node (node (node (lf 112711552868493) (lf 3244411) (lf 112711552868493) (lf 112711552868493)) (node (lf 93091568025198314593337380) (lf 1080980469741125716) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027448521) (lf 9002749775282748817420) (lf 14027448521) (lf 14027448521)) (node (lf 68727597867061) (lf 111055640805414) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1252030385236410391) (lf 981874339165716504) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 137451705696443) (lf 7896017198347805163550) (lf 137451705696443) (lf 137451705696443)) (node (lf 135804250415315) (lf 7305649321597894688782) (lf 135804250415315) (lf 135804250415315)) (node (lf 2072701) (lf 1098993765584617514) (lf 2072701) (lf 2072701))) (node (node (lf 10551960982613844549646) (lf 918826693899681832) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1450145) (lf 3355787297) (lf 1450145) (lf 1450145)) (node (lf 1810525) (lf 1107966880112787476) (lf 1810525) (lf 1810525)) (node (lf 3195157) (lf 9076861049233799479378) (lf 3195157) (lf 3195157))) (node (node (lf 59926403964941) (lf 837769597188259894) (lf 59926403964941) (lf 59926403964941)) (node (lf 42336231399437) (lf 738665108229881864) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925315) (lf 9002893895968383074326) (lf 1925315) (lf 1925315)) (lf 3211591))) (node (node (node (lf 113260302041231) (lf 3506559) (lf 113260302041231) (lf 113260302041231)) (node (lf 31339772796967) (lf 1144031964036055126) (lf 31339772796967) (lf 31339772796967)) (node (lf 981902380739748034) (lf 1098955282677317644) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 69827109511255) (lf 1062957271447273510) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 84628054252200188107210772) (lf 900809546141335580) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685058221) (lf 725157614727577612) (lf 12685058221) (lf 12685058221)) (node (lf 9076770979996205891734) (lf 891790796242960398) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104127525053) (lf 945864778902454322) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 270353) (lf 900814494413422636) (lf 270353) (lf 270353)) (node (lf 116561655931074) (lf 141300398063666) (lf 116561655931074) (lf 116561655931074)) (node (lf 16980353237) (lf 9002902902068126203924) (lf 16980353237) (lf 16980353237)) (lf 3440925)) (node (node (lf 1062952877965025420) (lf 900827140340645946) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 130306960629963) (lf 891787497708011528) (lf 130306960629963) (lf 130306960629963)) (node (lf 16846266603) (lf 90163309232164) (lf 16846266603) (lf 16846266603)) (lf 3162451)))) (node (node (node (node (lf 1188989886728896521) (lf 3473761) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 7583703081) (lf 1080973872671359048) (lf 7583703081) (lf 7583703081)) (node (lf 114912858300615) (lf 9224479997138087886856) (lf 114912858300615) (lf 114912858300615)) (node (lf 1080994218401956012) (lf 1098968476816916516) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 7674566190327676371080) (lf 963859940119330832) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8120639543) (lf 5829873772398985314328) (lf 8120639543) (lf 8120639543)) (node (lf 121510330785941) (lf 8707773006888699510796) (lf 121510330785941) (lf 121510330785941)) (node (lf 13872528070710125068344) (lf 1126035154961088550) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 14698373277) (lf 878297595452440606) (lf 14698373277) (lf 14698373277)) (node (lf 12819325087) (lf 882786895388745748) (lf 12819325087) (lf 12819325087)) (node (lf 14564368537) (lf 738671705299648532) (lf 14564368537) (lf 14564368537)) (node (lf 140204310257855) (lf 9076689904751377694788) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1384489) (lf 963865988708352046) (lf 1384489) (lf 1384489)) (node (lf 12101460473106039078920) (lf 630578717172793352) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 14967070879) (lf 9002749780780306956310) (lf 14967070879) (lf 14967070879)) (lf 3457325))) (node (node (node (lf 614443) (lf 3309941) (lf 614443) (lf 614443)) (node (lf 168229171806259) (lf 954876383787122766) (lf 168229171806259) (lf 168229171806259)) (node (lf 8191291231262545068174) (lf 9076464693983683182604) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577380161132188794928) (lf 8707809048879858073636) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 117110136316053) (lf 878297595049787416) (lf 117110136316053) (lf 117110136316053)) (node (lf 16711622809) (lf 7600815249972386922526) (lf 16711622809) (lf 16711622809)) (node (lf 9003002018649834291348) (lf 9002677718788222386190) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1702429936701104218) (lf 909835981346619434) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 12684861581) (lf 1080953531370700830) (lf 12684861581) (lf 12684861581)) (node (lf 1564861) (lf 1098968476816801825) (lf 1564861) (lf 1564861)) (node (lf 14832853195) (lf 945837291111497748) (lf 14832853195) (lf 14832853195)) (node (lf 3178761) (lf 9076897071433748742214) (lf 3178761) (lf 3178761))) (node (node (lf 828759099802157192) (lf 918841538447507508) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 7969930299079227113608) (lf 9002677715489687502856) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1827033) (lf 1062931982679621654) (lf 1827033) (lf 1827033)) (lf 3408193))) (node (node (node (lf 112161729937549) (lf 3375485) (lf 112161729937549) (lf 112161729937549)) (node (lf 134702591025317) (lf 1135023665269669972) (lf 134702591025317) (lf 134702591025317)) (node (lf 16174948557) (lf 76969169698828) (lf 16174948557) (lf 16174948557)) (node (lf 1675405039931916340) (lf 135247849406502) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 100615985504407) (lf 1144003925751349272) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094124061) (lf 9298113875234985246772) (lf 4094124061) (lf 4094124061)) (node (lf 135804250415255) (lf 9076536752677232869390) (lf 135804250415255) (lf 135804250415255)) (node (lf 114852675792889672658419772) (lf 1108015258624950314) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14966579351) (lf 963862690173468712) (lf 14966579351) (lf 14966579351)) (node (lf 1630403) (lf 108856349114401) (lf 1630403) (lf 1630403)) (node (lf 6241869853) (lf 909808493555761172) (lf 6241869853) (lf 6241869853)) (node (lf 3162391) (lf 9224471044914414518380) (lf 3162391) (lf 3162391))) (node (node (lf 59926403915789) (lf 954863187500105782) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388872717) (lf 9002749773083725561864) (lf 44535388872717) (lf 44535388872717)) (node (lf 974919) (lf 8707754997987748134934) (lf 974919) (lf 974919)) (lf 3244363))) (node (node (node (lf 1187857) (lf 734172510832263184) (lf 1187857) (lf 1187857)) (node (lf 65425170161715) (lf 1135026963804553306) (lf 65425170161715) (lf 65425170161715)) (node (lf 1744981) (lf 945832893065084940) (lf 1744981) (lf 1744981)) (node (lf 8523800663) (lf 909835981346619430) (lf 8523800663) (lf 8523800663))) (node (node (lf 101715094462613) (lf 927848736091652124) (lf 101715094462613) (lf 101715094462613)) (node (lf 16980091053) (lf 76968632786956) (lf 16980091053) (lf 16980091053)) (node (lf 5973401685) (lf 7453376396575170412558) (lf 5973401685) (lf 5973401685)) (node (lf 9445872513899808129212) (lf 945866977925742642) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1319057) (lf 954870334929666092) (lf 1319057) (lf 1319057)) (node (lf 5302198343) (lf 945863679390810145) (lf 5302198343) (lf 5302198343)) (node (lf 16980353181) (lf 9002920916466635718676) (lf 16980353181) (lf 16980353181)) (lf 3359007)) (node (node (lf 26941189349391) (lf 954865386523361338) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912724033677) (lf 1107960283043020808) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846250187) (lf 1098968476816818212) (lf 16846250187) (lf 16846250187)) (lf 3293523)))) (node (node (node (node (lf 110512261177481) (lf 3244397) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879702673) (lf 1144024267454660680) (lf 11879702673) (lf 11879702673)) (node (lf 114912858267791) (lf 7748272099076415275020) (lf 114912858267791) (lf 114912858267791)) (node (lf 16174932143) (lf 7748515306650433257508) (lf 16174932143) (lf 16174932143))) (node (node (lf 1220629) (lf 1116982327450206224) (lf 1220629) (lf 1220629)) (node (lf 3825541145) (lf 6346391613663047041048) (lf 3825541145) (lf 3825541145)) (node (lf 134704738771141) (lf 8707809035685718540300) (lf 134704738771141) (lf 134704738771141)) (node (lf 16712130777) (lf 115454224252970) (lf 16712130777) (lf 16712130777))) (node (node (lf 119859250970780) (lf 837759151492251678) (lf 119859250970780) (lf 119859250970780)) (node (lf 17114325175) (lf 82466190925846) (lf 17114325175) (lf 17114325175)) (node (lf 9150562459341049888920) (lf 7305649324896429572116) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1056889) (lf 9076707919149887209540) (lf 1056889) (lf 1056889))) (node (node (lf 26940786663433) (lf 1080959579020197934) (lf 26940786663433) (lf 26940786663433)) (node (lf 110514274869385) (lf 8707493781512778776584) (lf 110514274869385) (lf 110514274869385)) (node (lf 17114587343) (lf 882787994900414486) (lf 17114587343) (lf 17114587343)) (lf 3227955))) (node (node (node (lf 3020136461) (lf 3408249) (lf 3020136461) (lf 3020136461)) (node (lf 33538661834773) (lf 1080977171206242382) (lf 33538661834773) (lf 33538661834773)) (node (lf 7583965263) (lf 738667307253137420) (lf 7583965263) (lf 7583965263)) (node (lf 1974481) (lf 9003074047650059616292) (lf 1974481) (lf 1974481))) (node (node (lf 116560313385109) (lf 878304192119652376) (lf 116560313385109) (lf 116560313385109)) (node (lf 67624193450035) (lf 7822194193255813709854) (lf 67624193450035) (lf 67624193450035)) (node (lf 65426781003847) (lf 675618012249899022) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204713140443) (lf 1107994367903711274) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 121506572181645) (lf 1144003926154002462) (lf 121506572181645) (lf 121506572181645)) (node (lf 2105535) (lf 10804871206) (lf 2105535) (lf 2105535)) (node (lf 138003676356811) (lf 1125981278890672148) (lf 138003676356811) (lf 138003676356811)) (node (lf 3326217) (lf 9002956974950468698186) (lf 3326217) (lf 3326217))) (node (node (lf 1342104577880981547) (lf 963869287243235380) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1486237360290627659) (lf 675614713446580232) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1810649) (lf 882787994900512790) (lf 1810649) (lf 1810649)) (lf 3522881))) (node (node (node (lf 43432789811215) (lf 3473789) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702859460757) (lf 981902377450422358) (lf 134702859460757) (lf 134702859460757)) (node (lf 16174948497) (lf 1062926485121449996) (lf 16174948497) (lf 16174948497)) (node (lf 136905641074869) (lf 111055640870950) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 100066162573463) (lf 878294296783290396) (lf 100066162573463) (lf 100066162573463)) (node (lf 8389107765) (lf 9298140897932261146678) (lf 8389107765) (lf 8389107765)) (node (lf 135804116164759) (lf 909805195020779534) (lf 135804116164759) (lf 135804116164759)) (node (lf 139105067245805) (lf 1126035154961088554) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 105014031999119) (lf 1116985077504344104) (lf 105014031999119) (lf 105014031999119)) (node (lf 46734412161093) (lf 111061479538730) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369933) (lf 1107966880112853012) (lf 8389369933) (lf 8389369933)) (lf 3375385)) (node (node (lf 130304007577741) (lf 981884785264377910) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344237589254090412032012) (lf 891787497707978760) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16712081577) (lf 9076707893861119770646) (lf 16712081577) (lf 16712081577)) (lf 3440973))) (node (node (node (lf 82209907429036952849072136) (lf 756694357259911184) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 65425170161703) (lf 1135039060579942512) (lf 65425170161703) (lf 65425170161703)) (node (lf 64327135158341) (lf 7453367388276404027404) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204444672215) (lf 1107994367903711270) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 119309428007063) (lf 963877533110681628) (lf 119309428007063) (lf 119309428007063)) (node (lf 4228341815) (lf 891789696731193356) (lf 4228341815) (lf 4228341815)) (node (lf 5973385289) (lf 8707773007988211138574) (lf 5973385289) (lf 5973385289)) (node (lf 14093889002893577470014) (lf 1126010965704917042) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 1315079681447624741) (lf 1080958479508570156) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 118211393167559) (lf 1157560357318737988) (lf 118211393167559) (lf 118211393167559)) (node (lf 6376087631) (lf 9224317874148572020756) (lf 6376087631) (lf 6376087631)) (lf 3490079)) (node (node (lf 11879702671) (lf 981886984287633466) (lf 11879702671) (lf 11879702671)) (node (lf 130305886822541) (lf 7453367386077380771848) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722466349) (lf 891802890870800420) (lf 62129722466349) (lf 62129722466349)) (lf 3539285))))) (node (node (node (node (node (lf 1122313) (lf 3359067) (lf 1122313) (lf 1122313)) (node (lf 3288719401) (lf 918844288233209928) (lf 3288719401) (lf 3288719401)) (node (lf 8707854109071898132620) (lf 9224263824355973709832) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127639757) (lf 1107975676205809700) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 97316511015049) (lf 819744752043212816) (lf 97316511015049) (lf 97316511015049)) (node (lf 104465954168982) (lf 1144052856904466556) (lf 104465954168982) (lf 104465954168982)) (node (lf 102762974726248130400632852) (lf 9224254819355742208012) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139654621749430) (lf 1107996566926999590) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 6789122479188201341064) (lf 1134996726765027356) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4228309023) (lf 88520215805966) (lf 4228309023) (lf 4228309023)) (node (lf 8120901657) (lf 675621310516346900) (lf 8120901657) (lf 8120901657)) (node (lf 140204578889951) (lf 1126029657402867762) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 810742502202319010) (lf 819750800632234030) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1646665) (lf 1107994370789785670) (lf 1646665) (lf 1646665)) (node (lf 6376054815) (lf 9224480003735157653524) (lf 6376054815) (lf 6376054815)) (lf 3260709))) (node (node (node (lf 109962438312073) (lf 3441009) (lf 109962438312073) (lf 109962438312073)) (node (lf 11879653521) (lf 981896879892283468) (lf 11879653521) (lf 11879653521)) (node (lf 14966972619) (lf 666609713483513868) (lf 14966972619) (lf 14966972619)) (node (lf 139654084542638) (lf 9002902910864219226148) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 1243022086335823893) (lf 878287699444989976) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12416639129) (lf 9372062965723380514840) (lf 12416639129) (lf 12416639129)) (node (lf 134705007206549) (lf 9076897039547911536652) (lf 134705007206549) (lf 134705007206549)) (node (lf 16711884985) (lf 891820483057057834) (lf 16711884985) (lf 16711884985))) (node (node (lf 10478164982626875768844) (lf 918841536971112478) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 516145) (lf 90170758348836) (lf 516145) (lf 516145)) (node (lf 67626072694859) (lf 9076536755975767752724) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105585) (lf 7748542346939895201862) (lf 2105585) (lf 2105585))) (node (node (lf 97318121808009) (lf 1144009973803499566) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027399365) (lf 639585917232857096) (lf 14027399365) (lf 14027399365)) (node (lf 778273) (lf 1098960780235423766) (lf 778273) (lf 778273)) (lf 3391797))) (node (node (node (lf 42334217805837) (lf 3539321) (lf 42334217805837) (lf 42334217805837)) (node (lf 64325255864357) (lf 963886879429279828) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436416017) (lf 7453223273088327909388) (lf 5436416017) (lf 5436416017)) (node (lf 16174948529) (lf 3355787302) (lf 16174948529) (lf 16174948529))) (node (node (lf 47830836387863) (lf 954870333587488792) (lf 47830836387863) (lf 47830836387863)) (node (lf 11585104751533025091626) (lf 6862999530218191224862) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 103367511432038939215151126) (lf 9224047654872394416142) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1144052860663447738) (lf 1107996566926999594) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 10551816850933027094542) (lf 819747502097350696) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 1515697) (lf 141300800765990) (lf 1515697) (lf 1515697)) (node (lf 16846119123) (lf 945837291111530516) (lf 16846119123) (lf 16846119123)) (node (lf 3457297) (lf 9224434997425697816650) (lf 3457297) (lf 3457297))) (node (node (lf 33538124898341) (lf 1135006073083625524) (lf 33538124898341) (lf 33538124898341)) (node (lf 1679437) (lf 8707538817509052563464) (lf 1679437) (lf 1679437)) (node (lf 1777825) (lf 1107967979624480790) (lf 1777825) (lf 1777825)) (lf 3260741))) (node (node (node (lf 113811198713999) (lf 3408255) (lf 113811198713999) (lf 113811198713999)) (node (lf 1098979476296204436) (lf 1117010368419266646) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 185823505580115) (lf 909804095509184524) (lf 185823505580115) (lf 185823505580115)) (node (lf 138554908508340) (lf 137447141163046) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 13745439023113) (lf 819744752848519196) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107373) (lf 630578723279699976) (lf 12685107373) (lf 12685107373)) (node (lf 9076798002144061571270) (lf 1062927584633110542) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104664527069) (lf 1107993268392067122) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 270367) (lf 819749701120606252) (lf 270367) (lf 270367)) (node (lf 117111747322053) (lf 134148203560993) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980353243) (lf 9002893894868871446548) (lf 16980353243) (lf 16980353243)) (lf 3522841)) (node (node (lf 846773498580074636) (lf 1144014371850010678) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121509793849541) (lf 1125974681820905480) (lf 121509793849541) (lf 121509793849541)) (node (lf 16107765928) (lf 9224470997635414523926) (lf 16107765928) (lf 16107765928)) (lf 3440975)))) (node (node (node (node (lf 40134926082057) (lf 3375457) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288702993) (lf 963880282359513160) (lf 3288702993) (lf 3288702993)) (node (lf 43435743043599) (lf 9076861008551869251592) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104127393965) (lf 909817289648783396) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 114908697043081) (lf 927831143100301328) (lf 114908697043081) (lf 114908697043081)) (node (lf 1515577) (lf 6420151563962208682000) (lf 1515577) (lf 1515577)) (node (lf 119311307530389) (lf 9076689873965052117004) (lf 119311307530389) (lf 119311307530389)) (node (lf 13872528070710259515480) (lf 1099008059235991590) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 7969822190145161560200) (lf 774708756708950046) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8523341855) (lf 738671705165406228) (lf 8523341855) (lf 8523341855)) (node (lf 14564384921) (lf 7748308132271480815636) (lf 14564384921) (lf 14564384921)) (node (lf 140204578693311) (lf 7453376426261984362564) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 30239724216359) (lf 927837191689322542) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120437257) (lf 1157560358258262098) (lf 44535120437257) (lf 44535120437257)) (node (lf 14967070935) (lf 7305649325995941199894) (lf 14967070935) (lf 14967070935)) (lf 3424553))) (node (node (node (lf 614413) (lf 3178869) (lf 614413) (lf 614413)) (node (lf 32439284441139) (lf 1144026466477916236) (lf 32439284441139) (lf 32439284441139)) (node (lf 122609439662223) (lf 7453151215494289850380) (lf 122609439662223) (lf 122609439662223)) (node (lf 1657395039200706608) (lf 8707773020082839044132) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 1243039680132513813) (lf 774708756306296856) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 16711622837) (lf 6420223629252828135454) (lf 16711622837) (lf 16711622837)) (node (lf 9003002018649834406036) (lf 7231790287708884205582) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 69827377979451) (lf 1098986069003108394) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10537312397) (lf 963859941058854942) (lf 10537312397) (lf 10537312397)) (node (lf 499745) (lf 891802896977936420) (lf 499745) (lf 499745)) (node (lf 138003542139091) (lf 882786895388786708) (lf 138003542139091) (lf 138003542139091)) (node (lf 3482023) (lf 9224281872839343685702) (lf 3482023) (lf 3482023))) (node (node (lf 11342749833) (lf 900818892459933748) (lf 11342749833) (lf 11342749833)) (node (lf 13490495625) (lf 6051198663690790535176) (lf 13490495625) (lf 13490495625)) (node (lf 663585) (lf 882787994900447254) (lf 663585) (lf 663585)) (lf 3391803))) (node (node (node (lf 112711552966797) (lf 3277179) (lf 112711552966797) (lf 112711552966797)) (node (lf 93091568025198314593337364) (lf 1080980471888609364) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16174948559) (lf 9076536751577721241612) (lf 16174948559) (lf 16174948559)) (node (lf 66528305913909) (lf 115454224187430) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1252047977422454807) (lf 1080953530968047640) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1548349) (lf 7822230229749414133804) (lf 1548349) (lf 1548349)) (node (lf 119311441748119) (lf 7453223274187839537166) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727732084845) (lf 1108000964973576234) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 86441664369572614550765582) (lf 927833893154439208) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105521) (lf 10804936746) (lf 2105521) (lf 2105521)) (node (lf 6241869909) (lf 1125981278890704916) (lf 6241869909) (lf 6241869909)) (node (lf 3277077) (lf 9076897078030818508882) (lf 3277077) (lf 3277077))) (node (node (lf 26941055082509) (lf 900819991971561526) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132458688525) (lf 738665108498317320) (lf 51132458688525) (lf 51132458688525)) (node (lf 1925283) (lf 9076680872263355498518) (lf 1925283) (lf 1925283)) (lf 3424585))) (node (node (node (lf 113261375783055) (lf 3539327) (lf 113261375783055) (lf 113261375783055)) (node (lf 31339772698647) (lf 1144031966183538774) (lf 31339772698647) (lf 31339772698647)) (node (lf 117661972979906) (lf 1125976880844193804) (lf 117661972979906) (lf 117661972979906)) (node (lf 69827109511223) (lf 1098986069003108390) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 84628054252200188107210760) (lf 900827138327379996) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685058205) (lf 666609719321985036) (lf 12685058205) (lf 12685058205)) (node (lf 9076798002144061472918) (lf 1062927584633176078) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445872513900345131228) (lf 1062958370958917682) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1319071) (lf 918828892922937388) (lf 1319071) (lf 1319071)) (node (lf 116561924366530) (lf 141301337702450) (lf 116561924366530) (lf 116561924366530)) (node (lf 14832803997) (lf 9076689878363098628116) (lf 14832803997) (lf 14832803997)) (lf 3473693)) (node (node (lf 1062952877763625100) (lf 918836589504331834) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 121509793849485) (lf 945830694041763848) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906726091) (lf 891802890870767652) (lf 15906726091) (lf 15906726091)) (lf 3195219)))) (node (node (node (node (lf 1188989886728962057) (lf 3490145) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 7583703057) (lf 1117002669690388552) (lf 7583703057) (lf 7583703057)) (node (lf 14027448523) (lf 6051171644292049518604) (lf 14027448523) (lf 14027448523)) (node (lf 1135037413930401964) (lf 1107975676205875236) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 7674638256168252850316) (lf 963877532305375248) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825639465) (lf 7895909108658213191704) (lf 3825639465) (lf 3825639465)) (node (lf 134704470319301) (lf 9002920912068589207564) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712130805) (lf 107756703334442) (lf 16712130805) (lf 16712130805))) (node (node (lf 14698373279) (lf 810737553727979550) (lf 14698373279) (lf 14698373279)) (node (lf 17114325179) (lf 945837291111456788) (lf 17114325179) (lf 17114325179)) (node (lf 16711885001) (lf 738671705568083988) (lf 16711885001) (lf 16711885001)) (node (lf 9445881521099733975230) (lf 7748542345840383574084) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 26940786663461) (lf 963877534318641198) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455614661) (lf 630578717441228808) (lf 114912455614661) (lf 114912455614661)) (node (lf 14967038159) (lf 9076536757075279380502) (lf 14967038159) (lf 14967038159)) (lf 3359023))) (node (node (node (lf 1197998185629466636) (lf 3342709) (lf 1197998185629466636) (lf 1197998185629466636)) (node (lf 1482805) (lf 963883580894396494) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 7305586270103599759372) (lf 1712209) (lf 1712209)) (node (lf 1974509) (lf 9002956954059747770404) (lf 1974509) (lf 1974509))) (node (node (lf 117110136348821) (lf 810737553325326360) (lf 117110136348821) (lf 117110136348821)) (node (lf 9150418326558640242840) (lf 7895963155152276619294) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1761367) (lf 9076464695083194810382) (lf 1761367) (lf 1761367)) (node (lf 1702429936701104186) (lf 945864778902454314) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 14832345229) (lf 1116982328389730334) (lf 14832345229) (lf 14832345229)) (node (lf 1564857) (lf 1107975676205760545) (lf 1564857) (lf 1564857)) (node (lf 16846135515) (lf 1062930883167961108) (lf 16846135515) (lf 16846135515)) (node (lf 3211529) (lf 9224471024023693590598) (lf 3211529) (lf 3211529))) (node (node (lf 32438747504683) (lf 927840490224205876) (lf 32438747504683) (lf 32438747504683)) (node (lf 1663051) (lf 9076464691784659927048) (lf 1663051) (lf 1663051)) (node (lf 1827025) (lf 1098960780235456534) (lf 1827025) (lf 1827025)) (lf 3440961))) (node (node (node (lf 112161730035853) (lf 3391869) (lf 112161730035853) (lf 112161730035853)) (node (lf 134702591025301) (lf 1135023667417153620) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027432081) (lf 882782497342275596) (lf 14027432081) (lf 14027432081)) (node (lf 1675407238955171892) (lf 137447141097510) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 118208171548823) (lf 734173611149213724) (lf 118208171548823) (lf 118208171548823)) (node (lf 8389107771) (lf 8043618185729653817398) (lf 8389107771) (lf 8389107771)) (node (lf 122609976631495) (lf 78068144455694) (lf 122609976631495) (lf 122609976631495)) (node (lf 114852675792889672658288700) (lf 1126029657402867754) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12819095695) (lf 963877533915988008) (lf 12819095695) (lf 12819095695)) (node (lf 1663171) (lf 108862456250410) (lf 1663171) (lf 1663171)) (node (lf 6241820749) (lf 945837291111596052) (lf 6241820749) (lf 6241820749)) (node (lf 3211543) (lf 9224480056511715786868) (lf 3211543) (lf 3211543))) (node (node (lf 90673421238059478307602444) (lf 954870335600754742) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 51132458639373) (lf 9076536749378697986056) (lf 51132458639373) (lf 51132458639373)) (node (lf 974887) (lf 9076689879462610255894) (lf 974887) (lf 974887)) (lf 3260747))) (node (node (node (lf 82208726765350394861289480) (lf 878287698908119056) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 30239992635415) (lf 1144034163059310682) (lf 30239992635415) (lf 30239992635415)) (node (lf 48933972369477) (lf 1062926485121548300) (lf 48933972369477) (lf 48933972369477)) (node (lf 8523800631) (lf 945864778902454310) (lf 8523800631) (lf 8523800631))) (node (node (lf 119307280507029) (lf 954852741669879836) (lf 119307280507029) (lf 119307280507029)) (node (lf 16980091037) (lf 88520081621004) (lf 16980091037) (lf 16980091037)) (node (lf 5973401673) (lf 9002902898769591320590) (lf 5973401673) (lf 5973401673)) (node (lf 9445872510601273245884) (lf 1062960569982206002) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1351843) (lf 963864889196724268) (lf 1351843) (lf 1351843)) (node (lf 5839069255) (lf 1157540566109143108) (lf 5839069255) (lf 5839069255)) (node (lf 9298154428528259072156) (lf 9076707892761608142868) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3408159)) (node (node (lf 34637770743847) (lf 954870335869190202) (lf 34637770743847) (lf 34637770743847)) (node (lf 130306155323533) (lf 909801896485994504) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941613) (lf 1107975676205776932) (lf 1941613) (lf 1941613)) (lf 3342675)))) (node (node (node (node (lf 110512261243017) (lf 3309933) (lf 110512261243017) (lf 110512261243017)) (node (lf 16174686383) (lf 927853684363739212) (lf 16174686383) (lf 16174686383)) (node (lf 14027448463) (lf 8707502790911056789516) (lf 14027448463) (lf 14027448463)) (node (lf 17114456239) (lf 8707745998485074772004) (lf 17114456239) (lf 17114456239))) (node (node (lf 29139004497941) (lf 1134996725959720976) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639529) (lf 6641539518842936737816) (lf 8120639529) (lf 8120639529)) (node (lf 119311307415701) (lf 9076743917160580661260) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130745) (lf 129749620244522) (lf 16712130745) (lf 16712130745))) (node (node (lf 14631256220) (lf 878304192522305566) (lf 14631256220) (lf 14631256220)) (node (lf 12819226783) (lf 1107967979624341526) (lf 12819226783) (lf 12819226783)) (node (lf 1794139) (lf 7453223277486374420500) (lf 1794139) (lf 1794139)) (node (lf 1056881) (lf 9224281871739832057924) (lf 1056881) (lf 1056881))) (node (node (lf 31338833174537) (lf 1080971124630487086) (lf 31338833174537) (lf 31338833174537)) (node (lf 14027399367) (lf 9076428662987640897544) (lf 14027399367) (lf 14027399367)) (node (lf 14966972575) (lf 891795194289373206) (lf 14966972575) (lf 14966972575)) (lf 3277107))) (node (node (node (lf 5167751181) (lf 3424633) (lf 5167751181) (lf 5167751181)) (node (lf 29140480991253) (lf 1117005968225271886) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436465169) (lf 738667307521572876) (lf 5436465169) (lf 5436465169)) (node (lf 1974449) (lf 9224434976534976888868) (lf 1974449) (lf 1974449))) (node (node (lf 116560313417877) (lf 900809545872900120) (lf 116560313417877) (lf 116560313417877)) (node (lf 67624193450027) (lf 7895981169550786134046) (lf 67624193450027) (lf 67624193450027)) (node (lf 47834326425623) (lf 675618012786769934) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204713140411) (lf 1126008766681628714) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 121508719730837) (lf 774711505823563816) (lf 121508719730837) (lf 121508719730837)) (node (lf 1548473) (lf 8657387558) (lf 1548473) (lf 1548473)) (node (lf 14967070923) (lf 81367216242708) (lf 14967070923) (lf 14967070923)) (node (lf 3358987) (lf 9076743951245441122378) (lf 3358987) (lf 3358987))) (node (node (lf 1417261) (lf 963877534721294388) (lf 1417261) (lf 1417261)) (node (lf 120410416455883) (lf 675614713715015688) (lf 120410416455883) (lf 120410416455883)) (node (lf 1810641) (lf 891795194289471510) (lf 1810641) (lf 1810641)) (lf 3547567))) (node (node (node (lf 43433863553039) (lf 3506557) (lf 43433863553039) (lf 43433863553039)) (node (lf 134702322458773) (lf 981902379597906006) (lf 134702322458773) (lf 134702322458773)) (node (lf 8855378520966094717072) (lf 1107962482066243596) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 139104664330421) (lf 115454224252966) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117658348617879) (lf 774708756574732316) (lf 117658348617879) (lf 117658348617879)) (node (lf 4094009373) (lf 8043699252721969889338) (lf 4094009373) (lf 4094009373)) (node (lf 135804653068487) (lf 1062927584633077774) (lf 135804653068487) (lf 135804653068487)) (node (lf 139105067245789) (lf 909834881834975282) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 122606218043535) (lf 1134999476013858856) (lf 122606218043535) (lf 122606218043535)) (node (lf 1459212463857270853) (lf 111059332055082) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6241755165) (lf 1125981278890770452) (lf 6241755165) (lf 6241755165)) (lf 3408153)) (node (node (lf 103915460010125) (lf 981891933365026870) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114947084) (lf 909801896485896200) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16174882985) (lf 9002956946363166375958) (lf 16174882985) (lf 16174882985)) (lf 3457357))) (node (node (node (lf 82209907429036952849055752) (lf 774708755769425936) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 65424633159703) (lf 1144046257687216240) (lf 65424633159703) (lf 65424633159703)) (node (lf 46734814781461) (lf 7748515293456293724172) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204444672183) (lf 1126008766681628710) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 101715094446217) (lf 981874339434151964) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228341807) (lf 891801246301208588) (lf 4228341807) (lf 4228341807)) (node (lf 8120901717) (lf 9076707889463073259534) (lf 8120901717) (lf 8120901717)) (node (lf 115457138711704186634616894) (lf 1098993765584617522) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 160531650773029) (lf 1116987276527599660) (lf 160531650773029) (lf 160531650773029)) (node (lf 963883583378350274) (lf 909835981346619425) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 8523604059) (lf 9003074038853966594068) (lf 8523604059) (lf 8523604059)) (lf 3522847)) (node (node (lf 12819226767) (lf 1116994973108994106) (lf 12819226767) (lf 12819226767)) (node (lf 130306960629901) (lf 7453376393276635529224) (lf 130306960629901) (lf 130306960629901)) (node (lf 68726792233005) (lf 909817289648717860) (lf 68726792233005) (lf 68726792233005)) (lf 3359063))))) (node (node (node (node (node (lf 22541666230281) (lf 3391835) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288719377) (lf 927851485340483656) (lf 3288719377) (lf 3288719377)) (node (lf 8707854107422429315212) (lf 7748542312855034740744) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091597) (lf 1125990074983727140) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 114908697059465) (lf 837759150552727568) (lf 114908697059465) (lf 114908697059465)) (node (lf 135252682408119) (lf 5756068777307456864272) (lf 135252682408119) (lf 135252682408119)) (node (lf 102762974726248130400518164) (lf 7453376395475658784780) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136356019486902) (lf 1126010965704917030) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 7969714099905612644488) (lf 1144003926019784732) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8523341879) (lf 78068144414734) (lf 8523341879) (lf 8523341879)) (node (lf 14564384981) (lf 675621311321653268) (lf 14564384981) (lf 14564384981)) (node (lf 140204578889919) (lf 1108019656671526962) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 94569275629730) (lf 837765199141748782) (lf 94569275629730) (lf 94569275629730)) (node (lf 48933166964805) (lf 1157560357721391178) (lf 48933166964805) (lf 48933166964805)) (node (lf 8523604047) (lf 738672804811276310) (lf 8523604047) (lf 8523604047)) (lf 3309861))) (node (node (node (lf 900812294652559497) (lf 3457393) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16174686377) (lf 1080976071694614604) (lf 16174686377) (lf 16174686377)) (node (lf 122609439694991) (lf 666609714020384780) (lf 122609439694991) (lf 122609439694991)) (node (lf 139653681889454) (lf 9076689887159191650340) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 1243039678521868309) (lf 734173610880778264) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 16711622839) (lf 7822338307344378200092) (lf 16711622839) (lf 16711622839)) (node (lf 134704470204565) (lf 9224479999337111142412) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445854497302812229816) (lf 909834881834975274) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10478164998020239958036) (lf 927831144039825438) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 516129) (lf 90163309215777) (lf 516129) (lf 516129)) (node (lf 12765696389844770185298) (lf 9224110708565712601108) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3318163) (lf 8707773038774536716358) (lf 3318163) (lf 3318163))) (node (node (lf 11879653541) (lf 819754099167117364) (lf 11879653541) (lf 11879653541)) (node (lf 114912455598217) (lf 7305550239107557474312) (lf 114912455598217) (lf 114912455598217)) (node (lf 761937) (lf 1107967979624382486) (lf 761937) (lf 761937)) (lf 3424565))) (node (node (node (lf 95118293082253) (lf 3187075) (lf 95118293082253) (lf 95118293082253)) (node (lf 33538661720085) (lf 963886881576763476) (lf 33538661720085) (lf 33538661720085)) (node (lf 7583965201) (lf 7748371178268217606156) (lf 7583965201) (lf 7583965201)) (node (lf 2007157) (lf 107756703268902) (lf 2007157) (lf 2007157))) (node (node (lf 47832447000599) (lf 963859940656201752) (lf 47832447000599) (lf 47832447000599)) (node (lf 16845873339) (lf 7379508364282998194206) (lf 16845873339) (lf 16845873339)) (node (lf 103367511432038939215052822) (lf 738668406764765198) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1135045110511911098) (lf 1126010965704917034) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 10551960966121102950414) (lf 837761900606865448) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 1515681) (lf 141301337702438) (lf 1515681) (lf 1515681)) (node (lf 16846119115) (lf 1062930883167993876) (lf 16846119115) (lf 16846119115)) (node (lf 3490065) (lf 9076897073632771997770) (lf 3490065) (lf 3490065))) (node (node (lf 24741897609229) (lf 1144013272338382900) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921925) (lf 9002686722688942260232) (lf 44535388921925) (lf 44535388921925)) (node (lf 2105553) (lf 7453367393773962166294) (lf 2105553) (lf 2105553)) (lf 3293509))) (node (node (node (lf 113811198828687) (lf 3441023) (lf 113811198828687) (lf 113811198828687)) (node (lf 1098981675319459988) (lf 1135024764781297750) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 185823505596499) (lf 945832893065019404) (lf 185823505596499) (lf 185823505596499)) (node (lf 1135043461982617780) (lf 909834881834975270) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 48929945329673) (lf 878301993364799516) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685107357) (lf 74769609531400) (lf 12685107357) (lf 12685107357)) (node (lf 8191327264458147414166) (lf 1107963581577904142) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104664527037) (lf 1126007667169984562) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 270365) (lf 878301994438541356) (lf 270365) (lf 270365)) (node (lf 954875284611965122) (lf 135247849406497) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14832853149) (lf 9224254823753788719124) (lf 14832853149) (lf 14832853149)) (lf 3375389)) (node (node (lf 1062952877965025444) (lf 1144021519950659638) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 130305886871749) (lf 74770146476040) (lf 130305886871749) (lf 130305886871749)) (node (lf 16644636840) (lf 9224480004834669281302) (lf 16644636840) (lf 16644636840)) (lf 3457359)))) (node (node (node (node (lf 1188972293469110281) (lf 3408225) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 7583703085) (lf 963880284506996808) (lf 7583703085) (lf 7583703085)) (node (lf 12322848423588720623630) (lf 9076897037348888281096) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 1135039063399416012) (lf 945846087204618276) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 114910844559501) (lf 954852740864573456) (lf 114910844559501) (lf 114910844559501)) (node (lf 3825655861) (lf 6862873421732043227152) (lf 3825655861) (lf 3825655861)) (node (lf 121510330785989) (lf 9224263826554996965388) (lf 121510330785989) (lf 121510330785989)) (node (lf 113643749955258445950812216) (lf 1108019656671526950) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12550660253) (lf 878296495940796446) (lf 12550660253) (lf 12550660253)) (node (lf 12819325111) (lf 81366679298068) (lf 12819325111) (lf 12819325111)) (node (lf 14564368585) (lf 9002686729286012026900) (lf 14564368585) (lf 14564368585)) (node (lf 17114783967) (lf 7748524331441874059332) (lf 17114783967) (lf 17114783967))) (node (node (lf 3691323431) (lf 954858789453594670) (lf 3691323431) (lf 3691323431)) (node (lf 48933166948361) (lf 5460866824533992112136) (lf 48933166948361) (lf 48933166948361)) (node (lf 14967070927) (lf 7748371183765775745046) (lf 14967070927) (lf 14967070927)) (lf 3457321))) (node (node (node (lf 352271) (lf 3228021) (lf 352271) (lf 352271)) (node (lf 168228903354419) (lf 1144026468625399884) (lf 168228903354419) (lf 168228903354419)) (node (lf 13893165199) (lf 8707529812508821061644) (lf 13893165199) (lf 13893165199)) (node (lf 13577380161132188794928) (lf 9002920925262728740900) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 99516339658901) (lf 878296495538143256) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416524441) (lf 6862945487022662680606) (lf 12416524441) (lf 12416524441)) (node (lf 9002984002601856041108) (lf 7305577264003856629774) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727731871803) (lf 1107993268392067114) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 12684861589) (lf 963877533244899358) (lf 12684861589) (lf 12684861589)) (node (lf 401441) (lf 1157533966891794468) (lf 401441) (lf 401441)) (node (lf 14832853203) (lf 891794094777745428) (lf 14832853203) (lf 14832853203)) (node (lf 3514795) (lf 9076743949046417866822) (lf 3514795) (lf 3514795))) (node (node (lf 11879653513) (lf 900827139937992756) (lf 11879653513) (lf 11879653513)) (node (lf 14027399305) (lf 666607514191822856) (lf 14027399305) (lf 14027399305)) (node (lf 106390194915959185433296928) (lf 891795194289405974) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3350935))) (node (node (node (lf 94568470151309) (lf 3309947) (lf 94568470151309) (lf 94568470151309)) (node (lf 93091568025198314593222676) (lf 1117009266760155220) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027448465) (lf 9224110704167666089996) (lf 14027448465) (lf 14027448465)) (node (lf 68727329169461) (lf 129749620178982) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1252047979033067543) (lf 1116982327987077144) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4094124085) (lf 9298113870836938735660) (lf 4094124085) (lf 4094124085)) (node (lf 135804250415303) (lf 8707601871202370748430) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727732084797) (lf 1126015363751493674) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10671546511) (lf 954855490918711336) (lf 10671546511) (lf 10671546511)) (node (lf 9445588753034933305504) (lf 17247387690) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241869901) (lf 882786895388885012) (lf 6241869901) (lf 6241869901)) (node (lf 3293461) (lf 9224480037820018114642) (lf 3293461) (lf 3293461))) (node (node (lf 59926672416805) (lf 918834390481076278) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928551710733) (lf 738665109035188232) (lf 59928551710733) (lf 59928551710733)) (node (lf 1597603) (lf 7453376400973216923670) (lf 1597603) (lf 1597603)) (lf 3457353))) (node (node (node (lf 927837191354318991) (lf 734170311808974864) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 65424767508519) (lf 1080983768276009050) (lf 65424767508519) (lf 65424767508519)) (node (lf 119860996235458) (lf 882782497342373900) (lf 119860996235458) (lf 119860996235458)) (node (lf 8121147479) (lf 1107993268392067110) (lf 8121147479) (lf 8121147479))) (node (node (lf 84628054252200188107194376) (lf 918823944650850332) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16980091061) (lf 675616918576742412) (lf 16980091061) (lf 16980091061)) (node (lf 9076798001593970114710) (lf 1098956382189010958) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445872513900345131196) (lf 1098987168514752562) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1319069) (lf 927836092177694764) (lf 1319069) (lf 1319069)) (node (lf 1630279) (lf 135247849472033) (lf 1630279) (lf 1630279)) (node (lf 16980353229) (lf 7748542319452104507412) (lf 16980353229) (lf 16980353229)) (lf 3490077)) (node (node (lf 1433647) (lf 918841538850160698) (lf 1433647) (lf 1433647)) (node (lf 130305886871693) (lf 1062924286098227208) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056427) (lf 909817289648685092) (lf 2056427) (lf 2056427)) (lf 3227987)))) (node (node (node (node (lf 92919001391241) (lf 3514795) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879702701) (lf 1135017068199903304) (lf 11879702701) (lf 11879702701)) (node (lf 114912858300559) (lf 639588115719241740) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114734799) (lf 1125990074983792676) (lf 17114734799) (lf 17114734799))) (node (node (lf 7674638256168252850312) (lf 981874338628845584) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3825639449) (lf 8043483061248158040088) (lf 3825639449) (lf 3825639449)) (node (lf 117112149942421) (lf 9076707888363561631756) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775554777) (lf 108856349179946) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12483543196) (lf 878300893987373086) (lf 12483543196) (lf 12483543196)) (node (lf 12819292335) (lf 1098959680723755028) (lf 12819292335) (lf 12819292335)) (node (lf 14564270233) (lf 738671706104954900) (lf 14564270233) (lf 14564270233)) (node (lf 1056895) (lf 8707773037675025088580) (lf 1056895) (lf 1056895))) (node (node (lf 31338833174565) (lf 981880387217866798) (lf 31338833174565) (lf 31338833174565)) (node (lf 119310502125765) (lf 630578717978099720) (lf 119310502125765) (lf 119310502125765)) (node (lf 17114587351) (lf 82466190966806) (lf 17114587351) (lf 17114587351)) (lf 3162419))) (node (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 31339638579237) (lf 963883583041880142) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436465229) (lf 8707538819708075819020) (lf 5436465229) (lf 5436465229)) (node (lf 16175177937) (lf 9076743930354720194596) (lf 16175177937) (lf 16175177937))) (node (node (lf 98966516727957) (lf 819744752580083736) (lf 98966516727957) (lf 98966516727957)) (node (lf 1531963) (lf 7379472335485979164702) (lf 1531963) (lf 1531963)) (node (lf 48934106587159) (lf 6051207674188580175886) (lf 48934106587159) (lf 48934106587159)) (node (lf 1702428837122097210) (lf 1062958370958917674) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 14832607389) (lf 1134996726899245086) (lf 14832607389) (lf 14832607389)) (node (lf 1564849) (lf 1125990074983677985) (lf 1564849) (lf 1564849)) (node (lf 138003676356819) (lf 1098959680723795988) (lf 138003676356819) (lf 138003676356819)) (node (lf 3260681) (lf 9224480031222948347974) (lf 3260681) (lf 3260681))) (node (node (lf 3959791659) (lf 954862087988478004) (lf 3959791659) (lf 3959791659)) (node (lf 50033081294923) (lf 9224038644374604775432) (lf 50033081294923) (lf 50033081294923)) (node (lf 2105567) (lf 1107967979624415254) (lf 2105567) (lf 2105567)) (lf 3473729))) (node (node (node (lf 1171471) (lf 3416479) (lf 1171471) (lf 1171471)) (node (lf 103915996881045) (lf 1144030864524427348) (lf 103915996881045) (lf 103915996881045)) (node (lf 16174948553) (lf 891789696731234316) (lf 16174948553) (lf 16174948553)) (node (lf 139104933028053) (lf 107756703334438) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 118209782161559) (lf 878288799225069596) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094074925) (lf 9297996782744185028662) (lf 4094074925) (lf 4094074925)) (node (lf 135804653068499) (lf 78068681326606) (lf 135804653068499) (lf 135804653068499)) (node (lf 114852675792889672121417788) (lf 1108019656671526954) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14966579343) (lf 981877088682983464) (lf 14966579343) (lf 14966579343)) (node (lf 1728707) (lf 141300532297770) (lf 1728707) (lf 1728707)) (node (lf 8389369941) (lf 1062930883168059412) (lf 8389369941) (lf 8389369941)) (lf 3277079)) (node (node (lf 97318390243469) (lf 963870386754863158) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551661581) (lf 74769609572360) (lf 59928551661581) (lf 59928551661581)) (node (lf 581671) (lf 9224263832052555104278) (lf 581671) (lf 581671)) (lf 3293515))) (node (node (node (lf 82209907356971112272592904) (lf 734173610343907344) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 65424633258023) (lf 1117024659922944112) (lf 65424633258023) (lf 65424633258023)) (node (lf 51132995625029) (lf 1098955282677383180) (lf 51132995625029) (lf 51132995625029)) (node (lf 69826975031351) (lf 1062958370958917670) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 101715094462601) (lf 954870333855924252) (lf 101715094462601) (lf 101715094462601)) (node (lf 9298010295745849426076) (lf 76974471397388) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8120901719) (lf 9076689875064563744782) (lf 8120901719) (lf 8120901719)) (node (lf 2089087) (lf 1098989367538040882) (lf 2089087) (lf 2089087))) (node (node (lf 1351717) (lf 963877534184423468) (lf 1351717) (lf 1351717)) (node (lf 5839118407) (lf 1098986069003108385) (lf 5839118407) (lf 5839118407)) (node (lf 1826911) (lf 8707809040083765051412) (lf 1826911) (lf 1826911)) (lf 3440927)) (node (node (lf 25841409253391) (lf 963872585778118714) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306960629957) (lf 1098953083654127624) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930637) (lf 90163309264932) (lf 68727060930637) (lf 68727060930637)) (lf 3391829)))) (node (node (node (node (lf 92369178460297) (lf 3285391) (lf 92369178460297) (lf 92369178460297)) (node (lf 11879686313) (lf 954875282128011340) (lf 11879686313) (lf 11879686313)) (node (lf 122609439695047) (lf 9076437672385918910476) (lf 122609439695047) (lf 122609439695047)) (node (lf 139654084772046) (lf 9002893903664964468772) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 46731190542357) (lf 1135014318145765392) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639513) (lf 7822131139562495524888) (lf 8120639513) (lf 8120639513)) (node (lf 134704738771093) (lf 9003074034455920082956) (lf 134704738771093) (lf 134704738771093)) (node (lf 16712114393) (lf 134148203626538) (lf 16712114393) (lf 16712114393))) (node (node (lf 14631256222) (lf 900809546275553310) (lf 14631256222) (lf 14631256222)) (node (lf 17114325167) (lf 1107967980363235350) (lf 17114325167) (lf 17114325167)) (node (lf 67626206978131) (lf 7748371182666264117268) (lf 67626206978131) (lf 67626206978131)) (node (lf 2105599) (lf 8707809066472044118084) (lf 2105599) (lf 2105599))) (node (node (lf 10920724719606218145828) (lf 1116988376039227438) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 14564270279) (lf 5534662808028219293704) (lf 14564270279) (lf 14564270279)) (node (lf 17114587295) (lf 909809593067290646) (lf 17114587295) (lf 17114587295)) (lf 3309875))) (node (node (node (lf 24740957921293) (lf 3449251) (lf 24740957921293) (lf 24740957921293)) (node (lf 64324987412517) (lf 1135020366734786638) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436448841) (lf 738667308058443788) (lf 5436448841) (lf 5436448841)) (node (lf 16174948529) (lf 9076897052742051069988) (lf 16174948529) (lf 16174948529))) (node (node (lf 954862087519273109) (lf 918823944382414872) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 67623924949035) (lf 8043555122140730982430) (lf 67623924949035) (lf 67623924949035)) (node (lf 65426781003799) (lf 7305586271203111387150) (lf 65426781003799) (lf 65426781003799)) (node (lf 139105067032763) (lf 945866977925742634) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 121508719730829) (lf 783718705078321192) (lf 121508719730829) (lf 121508719730829)) (node (lf 1548465) (lf 17247322150) (lf 1548465) (lf 1548465)) (node (lf 16846151899) (lf 882786895388819476) (lf 16846151899) (lf 16846151899)) (node (lf 3375377) (lf 9224317903835385970762) (lf 3375377) (lf 3375377))) (node (node (lf 26941055131685) (lf 981883685752750132) (lf 26941055131685) (lf 26941055131685)) (node (lf 1053955576194228418) (lf 675614714251886600) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 2105565) (lf 909809593067388950) (lf 2105565) (lf 2105565)) (lf 3178821))) (node (node (node (lf 43433863667727) (lf 3539325) (lf 43433863667727) (lf 43433863667727)) (node (lf 846777897163456660) (lf 1080981569252753494) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1728595) (lf 76969169731596) (lf 1728595) (lf 1728595)) (node (lf 138555110105300) (lf 129749620244518) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 117659959230615) (lf 783715955829489692) (lf 117659959230615) (lf 117659959230615)) (node (lf 8389107757) (lf 9298077849736501100602) (lf 8389107757) (lf 8389107757)) (node (lf 122609976533143) (lf 1107963581577871374) (lf 122609976533143) (lf 122609976533143)) (node (lf 139105067245757) (lf 945863679390810162) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 122608365592727) (lf 1144006675268616232) (lf 122608365592727) (lf 122608365592727)) (node (lf 178125984563269) (lf 115454224187425) (lf 178125984563269) (lf 178125984563269)) (node (lf 8389369885) (lf 7305793440084505690132) (lf 8389369885) (lf 8389369885)) (lf 3424537)) (node (node (lf 130304812884133) (lf 1080963977066709046) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114897932) (lf 1062924286098194440) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16711753897) (lf 9076743922658138800150) (lf 16711753897) (lf 16711753897)) (lf 3490125))) (node (node (node (lf 79724190736521) (lf 783715955024183312) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730989123407757334) (lf 1135043456478969976) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327135158293) (lf 8707745985290935238668) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775308983) (lf 945866977925742630) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 119307280490633) (lf 1080953531236483100) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228341791) (lf 1062926486531309580) (lf 4228341791) (lf 4228341791)) (node (lf 5973385241) (lf 9076743918260092289038) (lf 5973385241) (lf 5973385241)) (node (lf 14093889002893577273406) (lf 1108000964973576242) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 160532187643941) (lf 1135001675037114412) (lf 160532187643941) (lf 160532187643941)) (node (lf 113263121064130) (lf 909835987185123398) (lf 113263121064130) (lf 113263121064130)) (node (lf 6376087583) (lf 9076861015148939018260) (lf 6376087583) (lf 6376087583)) (lf 3178789)) (node (node (lf 104465417232526) (lf 1135009371618508858) (lf 104465417232526) (lf 104465417232526)) (node (lf 8707854109071898132676) (lf 8707754990291166740488) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1639378441600868428) (lf 945846087204552740) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3408215))))) (node (node (node (node (node (lf 40133852274697) (lf 3440987) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583703087) (lf 954873083104755784) (lf 7583703087) (lf 7583703087)) (node (lf 8707854109071898083468) (lf 8707773004689676255240) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104396091565) (lf 882795691481907236) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 114910844559503) (lf 900809545336029200) (lf 114910844559503) (lf 114910844559503)) (node (lf 135252279746710) (lf 5829855753602429288464) (lf 135252279746710) (lf 135252279746710)) (node (lf 119311307530437) (lf 8707754992490189996044) (lf 119311307530437) (lf 119311307530437)) (node (lf 139654554370230) (lf 1098993765584617510) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 7969822190145161576596) (lf 756694358199435294) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4228243487) (lf 88520215838734) (lf 4228243487) (lf 4228243487)) (node (lf 14564384969) (lf 7231799298206673846292) (lf 14564384969) (lf 14564384969)) (node (lf 17114816735) (lf 1126034055449444402) (lf 17114816735) (lf 17114816735))) (node (node (lf 98967322140834) (lf 900815593925050414) (lf 98967322140834) (lf 98967322140834)) (node (lf 40136939708425) (lf 1157554860700041298) (lf 40136939708425) (lf 40136939708425)) (node (lf 6375989279) (lf 738672805079711766) (lf 6375989279) (lf 6375989279)) (lf 3326245))) (node (node (node (lf 122893) (lf 3482023) (lf 122893) (lf 122893)) (node (lf 16174686353) (lf 1117004868713644108) (lf 16174686353) (lf 16174686353)) (node (lf 13893197967) (lf 7231790286609372577804) (lf 13893197967) (lf 13893197967)) (node (lf 1974385) (lf 9224263839749136498724) (lf 1974385) (lf 1974385))) (node (node (lf 10182981059645553180693) (lf 878288798956634136) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 12416622761) (lf 9298077833243826683932) (lf 12416622761) (lf 12416622761)) (node (lf 9003002018649834406084) (lf 666610812726706190) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056315) (lf 945863679390810154) (lf 2056315) (lf 2056315))) (node (node (lf 10478164998020239958028) (lf 954852741804097566) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1056831) (lf 882795691481792545) (lf 1056831) (lf 1056831)) (node (lf 12765696389844770185290) (lf 81366679339028) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 3350935) (lf 9002920943954426413126) (lf 3350935) (lf 3350935))) (node (node (lf 101716168319113) (lf 878301994975412276) (lf 101716168319113) (lf 101716168319113)) (node (lf 14564270277) (lf 8707502788712033533960) (lf 14564270277) (lf 14564270277)) (node (lf 761889) (lf 1125982378402299926) (lf 761889) (lf 761889)) (lf 3522871))) (node (node (node (lf 112710479126669) (lf 3219847) (lf 112710479126669) (lf 112710479126669)) (node (lf 64324987297813) (lf 981901277938794580) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027448525) (lf 8707601870102859120652) (lf 14027448525) (lf 14027448525)) (node (lf 68727597867093) (lf 108856349114406) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 47832447049751) (lf 963877532842246168) (lf 47832447049751) (lf 47832447049751)) (node (lf 16845889723) (lf 7600869293167915466782) (lf 16845889723) (lf 16845889723)) (node (lf 119311441748167) (lf 738668407033200654) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144052309766652090) (lf 1062964968028782634) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 10551960982613844549654) (lf 900812295390167080) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 2105529) (lf 135247849373729) (lf 2105529) (lf 2105529)) (node (lf 9224371956933029675210) (lf 1098959680723828756) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178773) (lf 9003074072938827055186) (lf 3178773) (lf 3178773))) (node (node (lf 59926403964965) (lf 1144021519816441908) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551710789) (lf 9076473698983914684424) (lf 59928551710789) (lf 59928551710789)) (node (lf 9445732885817342951584) (lf 7748515298953851863062) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3342661))) (node (node (node (lf 95668115996815) (lf 3473791) (lf 95668115996815) (lf 95668115996815)) (node (lf 1499191) (lf 1135024766928781398) (lf 1499191) (lf 1499191)) (node (lf 120410953392339) (lf 1062926485121482764) (lf 120410953392339) (lf 120410953392339)) (node (lf 2023543) (lf 945863679390810150) (lf 2023543) (lf 2023543))) (node (node (lf 84628054144109948558278664) (lf 837759151358033948) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 16980091067) (lf 88519813185544) (lf 16980091067) (lf 16980091067)) (node (lf 9076798002144061571222) (lf 882783596854001678) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664395965) (lf 909835981346619442) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 270361) (lf 837764099630121004) (lf 270361) (lf 270361)) (node (lf 112163609419970) (lf 141304022384682) (lf 112163609419970) (lf 112163609419970)) (node (lf 14832804045) (lf 7453376399873705295892) (lf 14832804045) (lf 14832804045)) (lf 3391773)) (node (node (lf 1062946280693858444) (lf 900822190994817082) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 112713566560397) (lf 882780298319052808) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941739) (lf 90162772361252) (lf 1941739) (lf 1941739)) (lf 3539279)))) (node (node (node (node (lf 1188989885655154697) (lf 3440993) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 3288670225) (lf 981894680869027912) (lf 3288670225) (lf 3288670225)) (node (lf 12322848423588720590862) (lf 9224470989938833129480) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1135039063399415980) (lf 1062939679261081636) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 114910844559497) (lf 954870333050617872) (lf 114910844559497) (lf 114910844559497)) (node (lf 3825655833) (lf 7822104113566684741648) (lf 3825655833) (lf 3825655833)) (node (lf 134705007206611) (lf 7748542315054057996300) (lf 134705007206611) (lf 134705007206611)) (node (lf 13872528070710259286072) (lf 1126034055449444390) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 14698143901) (lf 783715955963707422) (lf 14698143901) (lf 14698143901)) (node (lf 12819325103) (lf 88520618491924) (lf 12819325103) (lf 12819325103)) (node (lf 16711885013) (lf 9076473705580984451092) (lf 16711885013) (lf 16711885013)) (node (lf 17114783935) (lf 9002902928456405270596) (lf 17114783935) (lf 17114783935))) (node (node (lf 1324087980348211239) (lf 954870335063883822) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 12101460473106039095304) (lf 6051162634893771505672) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 17114587355) (lf 8707601875600417259542) (lf 17114587355) (lf 17114587355)) (lf 3244331))) (node (node (node (lf 614415) (lf 3277173) (lf 614415) (lf 614415)) (node (lf 168229171789875) (lf 954876381639639118) (lf 168229171789875) (lf 168229171789875)) (node (lf 14966972559) (lf 9002677717688710758412) (lf 14966972559) (lf 14966972559)) (node (lf 1657395039200477232) (lf 9076707901557701165092) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 117108525703317) (lf 783715955561054232) (lf 117108525703317) (lf 117108525703317)) (node (lf 16711622825) (lf 7379454321087469649950) (lf 16711622825) (lf 16711622825)) (node (lf 9003002017000365523092) (lf 7748299121773691174926) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69827243499579) (lf 1126007667169984554) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 14832345237) (lf 981874339568369694) (lf 14832345237) (lf 14832345237)) (node (lf 96718788214909369626001440) (lf 1062939679260966945) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003542139083) (lf 909808493555662868) (lf 138003542139083) (lf 138003542139083)) (node (lf 3547567) (lf 9076861042636729712710) (lf 3547567) (lf 3547567))) (node (node (lf 12416524425) (lf 918833290969448500) (lf 12416524425) (lf 12416524425)) (node (lf 14564270217) (lf 666607514997129224) (lf 14564270217) (lf 14564270217)) (node (lf 1827037) (lf 945838390623158294) (lf 1827037) (lf 1827037)) (lf 3375425))) (node (node (node (lf 112160656195725) (lf 3342715) (lf 112160656195725) (lf 112160656195725)) (node (lf 101716973625493) (lf 1117009268907638868) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027432137) (lf 76968632827916) (lf 14027432137) (lf 14027432137)) (node (lf 1675407239156768820) (lf 134148203560998) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 1252047979033116695) (lf 1134996726496591896) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4094124077) (lf 7896026217641687826484) (lf 4094124077) (lf 4094124077)) (node (lf 119311441649815) (lf 9002749776382260445198) (lf 119311441649815) (lf 119311441649815)) (node (lf 114852675792889672658419804) (lf 1099008059235991594) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12819095703) (lf 954870334661230632) (lf 12819095703) (lf 12819095703)) (node (lf 1614019) (lf 107756703268897) (lf 1614019) (lf 1614019)) (node (lf 8389369947) (lf 891794094777843732) (lf 8389369947) (lf 8389369947)) (node (lf 3326229) (lf 9076897092324469669996) (lf 3326229) (lf 3326229))) (node (node (lf 59927477723173) (lf 927841589735833654) (lf 59927477723173) (lf 59927477723173)) (node (lf 59928820162629) (lf 7305649318299359805448) (lf 59928820162629) (lf 59928820162629)) (node (lf 15705063586) (lf 7748524306153106620438) (lf 15705063586) (lf 15705063586)) (lf 3539273))) (node (node (node (lf 113261375897743) (lf 878285499884830736) (lf 113261375897743) (lf 113261375897743)) (node (lf 34638307680295) (lf 1117012565295038554) (lf 34638307680295) (lf 34638307680295)) (node (lf 119861130453186) (lf 909804095509250060) (lf 119861130453186) (lf 119861130453186)) (node (lf 66528440148023) (lf 1126007667169984550) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 84122774184073) (lf 927831143905607708) (lf 84122774184073) (lf 84122774184073)) (node (lf 12684992669) (lf 738667307118895116) (lf 12684992669) (lf 12684992669)) (node (lf 1777753) (lf 8707745986390446866446) (lf 1777753) (lf 1777753)) (node (lf 9445872513900345000124) (lf 1107994367903711282) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1319065) (lf 954857689941966892) (lf 1319065) (lf 1319065)) (node (lf 47834058006599) (lf 1157533969039278148) (lf 47834058006599) (lf 47834058006599)) (node (lf 14832738461) (lf 8707773011286746021908) (lf 14832738461) (lf 14832738461)) (lf 3522845)) (node (node (lf 26941189349415) (lf 927843788759089210) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306155323589) (lf 1098953083654062088) (lf 130306155323589) (lf 130306155323589)) (node (lf 1925323) (lf 1062939679260983332) (lf 1925323) (lf 1925323)) (lf 3277139)))) (node (node (node (node (lf 110511187435657) (lf 3539297) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879702697) (lf 1135017070347386952) (lf 11879702697) (lf 11879702697)) (node (lf 14027448519) (lf 7305550241306580729868) (lf 14027448519) (lf 14027448519)) (node (lf 17114734767) (lf 7453367401470543560740) (lf 17114734767) (lf 17114734767))) (node (node (lf 7674638256168252833928) (lf 1080953530431176720) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120639541) (lf 6198817661073102192664) (lf 8120639541) (lf 8120639541)) (node (lf 134704470319253) (lf 9224281840953506480140) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905775554745) (lf 111055640870954) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14631026844) (lf 819744752982736926) (lf 14631026844) (lf 14631026844)) (node (lf 12819292319) (lf 1098959681596850196) (lf 12819292319) (lf 12819292319)) (node (lf 16711884953) (lf 7231862348601457147924) (lf 16711884953) (lf 16711884953)) (node (lf 1056893) (lf 9002920942854914785348) (lf 1056893) (lf 1056893))) (node (node (lf 22542605918217) (lf 981891932828155950) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512069) (lf 7453115184498247565320) (lf 13490512069) (lf 13490512069)) (node (lf 14967038111) (lf 82466727837718) (lf 14967038111) (lf 14967038111)) (lf 3195187))) (node (node (node (lf 1946296333) (lf 3375481) (lf 1946296333) (lf 1946296333)) (node (lf 33538661834789) (lf 981897979403911246) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436465225) (lf 9076473701182937939980) (lf 5436465225) (lf 5436465225)) (node (lf 16175177905) (lf 9224317882944665042980) (lf 16175177905) (lf 16175177905))) (node (node (lf 116558702772373) (lf 837759151089598488) (lf 116558702772373) (lf 116558702772373)) (node (lf 34638576115755) (lf 7527046288075924013086) (lf 34638576115755) (lf 34638576115755)) (node (lf 52232641470535) (lf 675618011981463566) (lf 52232641470535) (lf 52232641470535)) (node (lf 1702429936633724986) (lf 1098987168514752554) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 103914386137229) (lf 1135014319085289502) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564833) (lf 2818883617) (lf 1564833) (lf 1564833)) (node (lf 14967070931) (lf 1107966880112754708) (lf 14967070931) (lf 14967070931)) (node (lf 3293449) (lf 8707809069770579001418) (lf 3293449) (lf 3293449))) (node (node (lf 3959808043) (lf 954870335466537012) (lf 3959808043) (lf 3959808043)) (node (lf 6107537483) (lf 6051207670890045292552) (lf 6107537483) (lf 6107537483)) (node (lf 1826977) (lf 1125982378402332694) (lf 1826977) (lf 1826977)) (lf 3506497))) (node (node (node (lf 25840603766799) (lf 3441021) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702859460773) (lf 1144030866671910996) (lf 134702859460773) (lf 134702859460773)) (node (lf 14027399313) (lf 909804095509151756) (lf 14027399313) (lf 14027399313)) (node (lf 139104933028021) (lf 108856349179942) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 118209782210711) (lf 756694358065217564) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074909) (lf 9298077847537477845046) (lf 4094074909) (lf 4094074909)) (node (lf 135804116164807) (lf 891790796242862094) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792886373586534460) (lf 1126034055449444394) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14966841503) (lf 1080956280485314600) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 111055640805409) (lf 1613893) (lf 1613893)) (node (lf 6241820701) (lf 1098959680723894292) (lf 6241820701) (lf 6241820701)) (lf 3326231)) (node (node (lf 130304007577765) (lf 963877534855512118) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947140) (lf 74770146443272) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16712081609) (lf 7748542320551616135190) (lf 16712081609) (lf 16712081609)) (lf 3391821))) (node (node (node (lf 82209907429036952849072140) (lf 878288798419763216) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 65424633258007) (lf 1135039058432458864) (lf 65424633258007) (lf 65424633258007)) (node (lf 51132995624981) (lf 1107962482066341900) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986667575) (lf 1098987168514752550) (lf 7986667575) (lf 7986667575))) (node (node (lf 119307280507017) (lf 963859940924637212) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564735) (lf 882782497342234636) (lf 1564735) (lf 1564735)) (node (lf 5973401625) (lf 9224263827654508593166) (lf 5973401625) (lf 5973401625)) (node (lf 69827243728991) (lf 1107996566926999602) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 29140078370853) (lf 981879287706239020) (lf 29140078370853) (lf 29140078370853)) (node (lf 1468220762757857351) (lf 1107993268392067105) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 6376087639) (lf 9002956945263654748180) (lf 6376087639) (lf 6376087639)) (lf 3473695)) (node (node (lf 11142112670088899641358) (lf 963877535123947578) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 121509793800333) (lf 1107960283043086344) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930605) (lf 882795691481841700) (lf 68727060930605) (lf 68727060930605)) (lf 3424597)))) (node (node (node (node (lf 109961364504713) (lf 3375473) (lf 109961364504713) (lf 109961364504713)) (node (lf 11879686289) (lf 954875284275494988) (lf 11879686289) (lf 11879686289)) (node (lf 13893198023) (lf 6051198665889813790732) (lf 13893198023) (lf 13893198023)) (node (lf 139654084772014) (lf 7453376408669798318116) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 46732801155093) (lf 1144003925214478352) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639157) (lf 6715425574329711493144) (lf 12416639157) (lf 12416639157)) (node (lf 134705007206597) (lf 9076861010750892507148) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712114361) (lf 135247849472042) (lf 16712114361) (lf 16712114361))) (node (node (lf 1286173) (lf 900827138461597726) (lf 1286173) (lf 1286173)) (node (lf 17114325151) (lf 141298250334244) (lf 17114325151) (lf 17114325151)) (node (lf 67626206978123) (lf 8707601874500905631764) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105597) (lf 9003074065242245660740) (lf 2105597) (lf 2105597))) (node (node (lf 10920724719606218145800) (lf 1135002774548742190) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 119310502125705) (lf 6051171642093026263048) (lf 119310502125705) (lf 119310502125705)) (node (lf 778333) (lf 945838390623125526) (lf 778333) (lf 778333)) (lf 3326259))) (node (node (node (lf 42333143965709) (lf 3473785) (lf 42333143965709) (lf 42333143965709)) (node (lf 64324987412501) (lf 1135020368882270286) (lf 64324987412501) (lf 64324987412501)) (node (lf 7583965261) (lf 7231862344203410636812) (lf 7583965261) (lf 7583965261)) (node (lf 16175177937) (lf 9224471005331995918372) (lf 16175177937) (lf 16175177937))) (node (node (lf 1237015) (lf 927831143637172248) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665770) (lf 6641611579735509680158) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 65427317907527) (lf 7748308128972945932302) (lf 65427317907527) (lf 65427317907527)) (node (lf 140204578660539) (lf 1062960569982205994) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 8117414157133615890572) (lf 878297596123529256) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1548449) (lf 141300398063654) (lf 1548449) (lf 1548449)) (node (lf 138003407855819) (lf 891794094777778196) (lf 138003407855819) (lf 138003407855819)) (node (lf 3408145) (lf 9003074068540780544074) (lf 3408145) (lf 3408145))) (node (node (lf 26941055131661) (lf 1080962877555081268) (lf 26941055131661) (lf 26941055131661)) (node (lf 1053962173263995074) (lf 7305586267904576503816) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1777873) (lf 945838390623223830) (lf 1777873) (lf 1777873)) (lf 3195205))) (node (node (node (lf 96217938927759) (lf 3359103) (lf 96217938927759) (lf 96217938927759)) (node (lf 1098981675520925860) (lf 1080981571400237142) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 50033618231379) (lf 882782497342308364) (lf 50033618231379) (lf 50033618231379)) (node (lf 138555110105268) (lf 134148203626534) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 117659959279767) (lf 878297595318222876) (lf 117659959279767) (lf 117659959279767)) (node (lf 8389107741) (lf 9298113888429124780108) (lf 8389107741) (lf 8389107741)) (node (lf 135804653068439) (lf 891790796242894862) (lf 135804653068439) (lf 135804653068439)) (node (lf 139105067180253) (lf 1062957271447273522) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8191210140627843072142) (lf 783720904101576748) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 178126521434181) (lf 129749620178977) (lf 178126521434181) (lf 178126521434181)) (node (lf 14832853205) (lf 7453367392674450538516) (lf 14832853205) (lf 14832853205)) (lf 3473689)) (node (node (lf 130303739076749) (lf 1116992774085738550) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323595) (lf 1098953083654029320) (lf 130306155323595) (lf 130306155323595)) (node (lf 16644964552) (lf 9076861016248450646038) (lf 16644964552) (lf 16644964552)) (lf 3359055))) (node (node (node (lf 97316511015053) (lf 878297594512916496) (lf 97316511015053) (lf 97316511015053)) (node (lf 135802102669463) (lf 1144050655733727352) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327135043605) (lf 9002893890470824935436) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204310192311) (lf 1062960569982205990) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 119309428007061) (lf 1080971123422527516) (lf 119309428007061) (lf 119309428007061)) (node (lf 8523341883) (lf 725160913396727822) (lf 8523341883) (lf 8523341883)) (node (lf 8120901705) (lf 9224434964440348983310) (lf 8120901705) (lf 8120901705)) (node (lf 14093889002893308837950) (lf 1126015363751493682) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 160532187676709) (lf 1144008874291871788) (lf 160532187676709) (lf 160532187676709)) (node (lf 117661167575234) (lf 909835985037639750) (lf 117661167575234) (lf 117661167575234)) (node (lf 6376054863) (lf 9076897043945958047764) (lf 6376054863) (lf 6376054863)) (lf 3195173)) (node (node (lf 1450033) (lf 1144016570873266234) (lf 1450033) (lf 1450033)) (node (lf 8117504253868195217548) (lf 9002902895471056437256) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1639371844329504812) (lf 1062939679261016100) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p44941 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xefa7b3c5eb1ecd1bce38f86f28d4b1c84352418582e606120c1c173030506260b981888e271c7438946f18e3e1bc2377c71f0ddd1bb638f86ec8dd71c7c375506b82e24202807c34f201d3d7e0b7906a8f67067c19787b30f1720f43c547b9865e16b47af87b88f5f1ebc197508b865e1eec3dc5089829a01a25b5c42d07012b6603e805095a7053408e479390c21e4a0bcc23d02f120063f2882710012a0e2a083c09097207442549e595a62a0c38f89e515a61aac56c4b45829a037a56ec14d00dd2b565a2827516d52b4e38f89e515a61aa456a4a838d5e1ab45414adb8e3e28b456e86a915b51f3e0b2809d053203b23b1c0ed071e1f3c3b145c3800e082c01e8740827f170c2dc82eb027d421e10f8092a10b1654271508381f602e2840c459044e025283fc2f30de13ee62238fb8a0fb113c2b085c68c5f1c6c317507b82de034c0af507988ae024a83bc65b0ad21bba83ac16d027d41ce10f81e8a0e30b7c36a506f8b4e167c0619061028e41b63b88758a0d703541519054a0d3141c2c984490b8d419e2f38624a0cb175c2ec8020a0c70d6421e83dca05316b4814814a824b05941688124a0c313dc06180e8a0bf05a401f855b025141760b282db007a04a282dc7170aaa193436b5059847a091c6a7505786aa125c2364743853a140c2d6874301d141562858106a00b40141af5053872e4002828c1ab00411f3e3dd87cea09f02742ab9020a09b20a43a2c8150e89412e109844500ed2a0e38e871f15022a0c00050498aba40ac82186d6a08f05cc000472d82ce0a74281872d01d141162ae82df0dae0494821c85b0edb20543b6477b86a2173a397c72f0ef541060878068a07f0594076876702493fe61a0833905911d8616f855d0da63fe4346472d8ec21cb44208690a07b0594092478d904e1e32810c167204140ee390871d0d051d7641e875c8f4f1ecc197474182ce03b403d875d107a1d0213ec84304fa1cbc3d3503983fa187a81bc1650afa3ebe7d78126a06b0a7434680ed20672104818c8150ec118c61038630a05f179c30e502d81aa3e22815c2df02513ff63248ffca0531dc4405502780fa10c23a1c75d107a203a395c72b0e85409640f877190c21dc2811c5e70c3d408607687670251407e230901d9ec608b23d2c7a50495406e390871d068e0ce4141828509c21a0280cc0ef01b9404e1a79012a02f3fbc1af418782e6061a5bccb79078e2e1280ac0b30cb9404e252836aa023402c1ae500f87560d9a806c36120173fbc0be500984ce08b2516c71d145a28ac000500786ba40167f7817a8ecf1d9c42a875a904b1cac4125003907e1f3641387cca0031c8c39085de93cb1c744f189e500013ffe10984450c613ff616c86d69ff70b7c2ae86910dae3fe641c885390aa214a7fbc64709f6155434884830fea20e27facff306c10d6e1ad8ff38f8e3fc6393817e9fdf1e143e2c8090f891e963d2883d10ad3fb639787629fd73dec41c4fe9857a3d927f3c7230e3e179c3064fe5859204727f1c7210e3a1a02398c8450e613f8629184629fbf1c742cc85c69fbb15442bb8fd49fb708740c081b09fb313d438c8291060219bc7ebc32f0d1e1ca43d94fc3889e3f0a7eacfaf02513eb62d68fad09093f4e38a854b0d5e3f3e2d68fcf0df53f462d68f7f1f9f3e8c4054fc182da3f027e6c35509c93f062b28fc09f6b0a5c38c8fb490bf217c43088509f6b0b343578fb49f9705b4172830d06993f2618a82829f8f0d0c7e2c33303f93f0e1b183b09f8316342e34fbf8a1a12aa1cac34f089216347dd83950b8e0eec286836a9f7b09dc13d8c508b6f16d42db834c9f77157c2b0836a9f730eec21847b18f620cba1cac449072a171a7dbc3bb08050da61a783689f6b1bec7d2cfa5065d3ece0b981b0872b0e542184fb184e634da551c7150e322a8a7d4c2bd04613d7e397881690770c147d447539ebe1d4a394c72910753ebe2d6876710aa20327c8cf9102413eb640687f590aa1fd2409c72d102616b271ace25097638d27d5c5b108611f7640a87dc9f530a3433a8fa7865e3dfc7d2c7af1f47218442f4fa1908e1d4a3d1c8550f450936126832f0f4621543d84f9f8bd2184a7cec21d05d206040f14f9b907a1e927ccc1811f2f0ba412f4f9585d208741a6410382de040a7c9c5e90b9d3e463b6832f0e5a1eda5a6c56d0de52d2e5a68b4b06992cf659c8b3d06993e3e1a880008fa31f443a94f8d855a3e2e2888f88821305bc28a81089f1305bc0844f87869e00027bec2df1ef91ea643087a89f0b17b42e74f838e021a1a1bdc35106f53e0638085ed0c391bfe38a85850dfd3dfe38a86fe9efb1c5c2ae832f02521ec47bdc8550ecd3de638d862f1eef0cbc41288270f693dd63f68849906a21223fdc8610ff51f7e43087de87030d441c047f188c61c963f886530e4a20c27b9c25b03111d5640e87548fa3211c3f547bd906a1f423c3c7bd108a1e52393c7270f0d3d9e391871f1ecd3dc61a983e706d53dbe7ac87e88e8f21143a34f6d84ea12e47b24f6b845e3d8c2314f6990121fc23f7c81d0fdd3d9e1f2860c9ecb11941188f638fe220243ce4f6189661a027afc8470f2d3d763ca877d908a1df27adc23d045d1e6e40e879a8fab20243ea4f59908a1ef27abc07d00d51f2642387c88f1f20d43c74f5580fa100a3c4c8470f11) (q (ReplayFast.packedGroup 6 0xd06317904d00f10ce619c8b430baa2d5219cc339068e0d041a58b3d00622d0a5c0c27304592d0e390871d068e0ce45a18b810ba62e147f184e105061a0a570c1910bc12b6e38f8a2d15c21aac56d4b6180622d825b3c03116cd459614d8690a2c71ca4405516188f20d7a8afc79b045945760958052a2b71df40bf5159825602ea81cc8110bfd408e1f383bca003001c3a04fe78e461c742f6861d0e461c741a58339085a17b481c4fafa0ea04527b3c16505b6010c7d74b6f828e1cbc2d64b2d840a052403c872b0eed17062e08383200117062e09053165a2dbc5aac03116a92dbe1a5834706820ce42ea803116792cb62e090531ece2e0258fc24702f9170639187210e3e17142e085e10bbe064481183b10356179c7f3860f078606ec5b79007163e17545964b6f96de175459f4b81970217545a15023a0461c8c38e834b067207f42f3842d0c39455e2f385cea2a71c8c38e834b067207f4213861c9ecf3d9c2f59152a2ab3fcc1ae51538e461c7420f861ca2a306440dd817aa29f214c3db514d9ffe4134825514b8776151a8a4c6a90ec1451e2ea8b3ca28b20944334ff78bd23fda8a1c5eb07da0ef27b3cf670bd61c8c390871f0b8a17041a583410bbe183c30685e107620fb40d581e2a0471c8c38e9022a28317ac1de513f85de07a289ec01b055a042a89dc54308d944e61c185e2a26f0c5489ac2a3050944ce03780692263086404b512f98aa3f74696512d87060dfa895c2d30da6214c3d8512980b601e2893c54308dd449613d8cbaa2470d5400051218a861b1a88fc2e9042a0d3288ec6c70d86158c87d511b8cb61b1288cc4790ca5445e13a822c98db0f341e38c6ca22b11e469a51138a22041a888c1ab030d443e3948690a21b3e9437e510b8c42089c0355109835209461288186a20f096c0c3510588c20e0c881c4b306fd44063e28360a1ff0f1c1b047878f0e08ba87ec6c70d820b9c37950fb85da1bca87cc2a50d4943de02890efa1de013a87ac41721e70e6c1be50f184ee08c21ccc39906fd14d61b4836b08da11ac283853485132754143c28906660a1a877c2ef03c914d629a907ca1db124423650eb84ea2ef2874c09b01d9439e2f185df055e1a92872c1e51215438e29585350b8d438603f804ca1bf094c330504982563f7408b80b701760b14163816b209143760988114a1b708cc11650d98bda40da86bc11702da04cc2e350d588fa1182869c79b045d434613b90baa19f0eac1b450cd853a1ee21c9c39306f9432e0cb817aa1931de419750c78e522192136c27904da1ee2862c7e51019430e1cb837ea1830da41b385050ace171a85fc5090d4942f60778022a17708f411650b98bae187a85bc285216b0a8c06d50b380fa0082858d0a3215142be3ce822ca15b053403350ab904a18ba851c2c5214542a62f686c70d8a1c2436e834ca14f08fc11650a588a60252851c2c70699428628b80b8a13f15c41799074a13b20e442986d2a13708b43289099901e1e5284bc3f706d542563cf822ca1270f1c1ae5091878e11ec1b0508f9ed21e12846c42d06f9421e11d9060a0e31b6c3625063847a4186116904f9eba05fa824c2a9069941163e088110c0140de1a785cea06b1b2431385fca05711847fecf6f06c13fee326822e9fef05cc2e74fdd8256046a7eac22d0ea603323b1c5010ec53f4e0b28fd49f2305947c84fb582ca3f727cac2ff1fa53df617f8fb48b87110c2e147618e2e1d823a1c1670e8521860b2904890ab1c5c7fd48478e3240d2422c551206d20f61508fc8906b13f4827482f82ca4112415c7171fed209e0b28f7c8f9f13f43e7472d8e321cb240ec16720c120662a99062902b1c5c83848098e323ff2318c71b0c611eee0b2902a8f5b0a9c7ca46918e321a42347c7190d1d1a2e38c868a824f0594093412182ca0482091c165024504a60b281288df71c5437d46fd8e2a1bf237cc7150df101ce0b4807280eb05a403a468d8e321a32368c7170da101ee0b4807a80ef05a403b462b8e3618aa314c71b0c5103b60b380ec81cf059c07340e982ce03a2075c16701d51b4e38b86d28daf1c5c36b46cf8e2e1b3a36ac7170da918b638d862c8edf1eec3b74779902a1de23cfc7ad0f3d1d5e3d687568e9f1eb43a747398f5a1ce23a6c8090e991cde40487368fcb209c3f247db904e1f6a3c8c8270f211ffe41e87fe8fef20f43fb47cb907a1f2a402c85510091f5e42a87d68f5721543d5403390c200ca401c8611005205e40e882e8e9720743a54811906a2062399c8470e65203e422882a8b5b205c2d6480d902216b2405c80f0b591ede40685ac8f6b202c2d6432f8f6e0cba39dc7b5065d00ce39d8032828b058c0a2414782c6051a0a4c1630291050e0b1814280f305a403c414b82c6052a83dc59720f53ee62c68fb8a0ef1c7c83b507f8e3e41fa840c171210d41e60b89078a0ab05bc82a505b85b2416a825c169209504962a881249fff1c6c7ff4fbb869e3eea7e1c50d1f853f6e1538fda969b1c7c5a64f99854e3e6204bc171012d02460b88090812b05c404a4367869e0d9a049c17101250ef61a983bc82bf05ac0af436b869e0daa235c35508d511a61aa846886cb0d3c1b2437f86a20dfa1bec35106f911b61aa846c88df0d5423743c186a60f02085c16f021504160b78104820f05bc08343bf86a6) (ReplayFast.packedGroup 6 0x17ac1f25277894a0da2847c3a7211d49d628191da9ff3179c7fc516b854645aa8bac58b22e9406e2f3901aa0a717c48294a8386aa2a0a40ac55d10291eee2ae87baa42b0bbc90a51fd863e47f28ecc31f23b145de2849176a1af116486b50b1856242c28dec3132379447e2b6911ea27b145489e507f8ae241fa7b9c1731ee549ce1568106a4e31134049526f85e215a4378526d8c661782935c44906cd49a619a83430505499e10a81fca4cb077c0c2473b859a0a3439d5263842e498618a81fca4bf0d0c19e825ca4bb11241de525b853a1a3a92cc0ed090a1fd43ad525789c20dfa92ac6450d21494e412862ca4a301ec3a288290c59493e2a786ce8e4b08f43928460a49b18cc2ef524b8e021b1a924c6050c39490e2f386330c3d3dde10984451eee490a923c427161149163bc88691efd490e109862ca483410c09350cd8a06433291fc5eb07da0efa0b5c16b02da04622e0c5c100f548f62a786ad0a4d48ee0d58184a4731a4c2ef52378d26178291ac29510693f5e14e85031fad48ce04c903ca4631bf4855886695af162456b509da13a1a42917c80b245b1ffc261522b8e561cea914c56120e1489e9138d2108f63872913c47908fa345a912c58b09c9488e25d80caa44309cc064521f855202c490ec5110215486e2b482f3015e41d2599cb6d047a2cca90cc4f30afe16b290bc0230129485602591b6a427087c04b52118a22129a907c499093e0d321f2c3e5077d48360e38b40a4170dfc2248380a4130ba412e520785e208540f15205877e111c1e052038bd21b64362520183ce25aa8ffc47b06be1f0c3f78f74a3fb1674389519f8cba0aac33150fd8be243f28c4c30d0312467c0c35181888e3f9c237918108d9423e24383689eeb11ec2314b098bde0f021a2c4631eea1ad219bc337161205c40b58069085a0d12584c3371611413e847817e95f72d4c0148afa960f0ad4117433782da05ac2a2833695d32c1c574433f8d961fc219bc33f066e4622583c029004e2c1a5acc17102d610840344b09961200c40178b0696132d640168b089683413c117434596820d128a3c23b045d1ef6349865e86931ef41dc4345868a0cfc1a48337228e2d4a5a0c031168147ee81e81470ee21d928fcc127221e1da28fbc1910bc947d62c4830b029147ce16f86d295e705ac8f94ae995d200b457951f382da045a8e0c44d238147c60ef8188a3df0534569811523db159483a41eb87420df20f3c1e7067a07aa8f5c29f030d47a6011801d0a0e115c1a651e78446085c03544ed8426111431744e989da16c427451e586aa0d441a98593086216fc27151e386aa0d448f0c50709c5477e1a88353089210c28eec4410aa6202a8edc29d0d1947662ce815e83bb1434282837e83af07740eb8264a3af07540ed8264a3ab11847b7cf6f06bd41de1769076a3a710841de51d18db21b0a8e7c5f10b9d47362f791cb884e0ef28e4c4bb08c1471e3a787c6a38b158c37851c38c9237028e0c21900c6024a8dfc479231d46f62c786bf0e2546ee18c8712a3730df41c091a18b1646828dbc56f20e946d639987bf06bd46ce2b59074a36306241538184a35f06141748186880b0b840c44401880a16ec20051ad98da31ba8d5c2eb00a546a600a810aa34f16342c9846ea34b163c38951a38a7e11ba8d0c50716c1467e1509196a33b0c5c06b919b8b2e057a8ccc59b0b3a18928cbc21d05c609928cac47f06bd464e3a787f2a3230de4218518fa3160d828c6c3c306c1462e7b78462a3130b2408a4b7d8786013a5a0cb7d0baa2d028c3c60f0c220bb48c2c56d0ddd460e22391818a0a45fe2c9834ca2fb1c04340517b84ce03728bcc61d00c6187a8bbc67d21f145a62fb9168a2eb141423384e6a2e713642355171813613dc07447b185f20a343d8516f8aba010c2fd916d824e410c36a516b81a2041a8b4c20d0c59459e01f8122a2a7165418c867f0e2545061f29140a23f0bc430586f0a1c7145c158810aa1af089c04b50c18a0e145406e50b18a2e041a854c1370169428e083810b201e12b425884d90abe11ba83ec76701d141a61d385e4a0a714fc1df504987f20d9a81dc6330bbe195c307501b8c663fe4805c31d0c393fe631986209fcf15842b3846c9fc7014c027821f01293f3e05d80b705523e227e5c5e707f63f0631986109b7336fc23c8db886730ce488f4535867214d25c5c33920912e1e19c90b0970b0ce48544b79867243025b9c33921ad2da619c90e296cf0ce48514b61867241f23d6c33920d10e5619c83948e470ce47e0471d86721eb22e3c3391f950d3619c85c684cb0ce41a6426384ca0cec131433986721c8c38e85ef22a6187a5a1c361167f1f144184b3d8f3e08ba1a3d00b06bd0ce61a38fe706712b6e2c4830b1f9d2b5e18586fc95ab11e48154a2d8a86045a4f2c1110d851c862e586c102261b0a38fc07d003d0d1e5a1834716cd1716093904b0b831cac3b545bd8e521a3a2dac29d0a061a3c1a5c62f104a20fa1a3cb6106721c8c39085df07420d2c1a385e11f66448c19c901b207617142de85c120a60ff43538b430e3e16d42a389e50a462cf45c58a2d15aa1aa456b49e58672406c81d85c50b7a170482983fd16862dcc56d89e5078e2de459f827516d12dce3538ff896c32d0c2e08b6096ab047c3a380aa967b17045c383c716e5))) (q (ReplayFast.packedGroup 6 0x4f36319860ca797179c30953c98baa35aa9e3c6d90c194f160ef8f72a787088c04a47d18fa211829e0c5231ee94efe31985e28d6f213c35b4b8197024cb29dec2a1050946368c68612a74f198c32f929b274d0e7e267839ea69f1c9c9a753bb998e00bc6fd53b9806237b27fec47b077a0f041e1851b1ff94ede36c86629ffb3ff47ba53b581c603329d9c031276300ac62753af9b6a00b46605193a32611829a2d34504594eb61568f88a7571fec26253a98ad612a29d3c50f09514e9610f92ec8bff17fc0bd53a39b2a09dc72853a184e609dc744539f8d264e54994c65f0ad212a28afd15f26591ee611e8afe88eb08cc994447388ea11cc3dc50f18272013a7b1c4bd1ec643c29cec031273700bc66953998bda3a127bfcf7f272f052c397c72f10d54e563498660a727174c77b53918946198a9c7c6930d01332e6658031005e331a665d3631995107e2f7841e9de33bc40188e98a4df1a4c0c4866124de197a9c6c6610cbe1b6c254538b885a07aa9c4c31905054e1e12b8188a70b17bc93d5383847e388a9c0c27b1ab14dfe0448264a0071a3c801838ea5ff0fcc97f537d8e121b0a9bdc47f1a854de607180a8a6ef0cec083441fa4f6107c19b83c08ff31dbc3fc53758966107c1c0442b885610641a6537388560e029b8c38321194dbe2168cd2a6db0cd40f2536b869a136c9b4c42907014d9e8218814a6cb15141df4b01960249ea9b1c02d1bf54d860148c6ea07340e41b0535f85e21b0a9aec07d009d4d6e0188d3ea5df0f0497783be96b307f4310442196b21082882c7f30f8e441293cc7c51ed2474e1b0927908c546e61ce84cd06fd10868e9842123714d6623e8462a6af089c1128020a6ab00c47494ad589762b526dbcdb71f0636d23c9c3910f961f620fbc79303ed028e0b2816701454d4e92d9351a06603aa9a7c79f02fe06d4117534d8e52496a9a5c7f709054d261238f00a68f11e48e45337a66e1b529a2c7470f294d0e1119270a0f3007483c8022a66b11ec99a534188f611e46bd4f5d9eba08ba7f6cfed10b94cfe11d8c2ea67b11f48e4533b847a08ec6a353399c9a0744627533790a2200c293533588f2351a953c47b254d4cce28685110e3d4cc60168e00a65f15141e0532d847605f2995c29f04b94ca63648600a64f08ec6a2532584762bfa991c07d00394c8603e804ca63f1b2c88c483585a220d296ec4d122f94aae23c92aaa00f00741c18191200d17fe96e85fea63b3f7c340531b902217f298cc47b0476403298bc23f0151213e3cf884ea32b0e1c8ca531588f60d7a956c38708f24ab2989c38708f64ab6956835ea62311fc7a35273a4e600828e3c24708fe02a48e38360a61f4c1400e5039a0721f02986c21904c94c2e23c847b1ad13fae7f5925aa6131b243605307843e0792982c103020e145401053038a0a12a2980c5af0b72139297fc3fb06994416882835ea5fb04ac05b52fba5060d3497cc41107794bde2599290a5eb2cfc32852f38442089c02852f18c2a0df2977c41d2505429602690a500a54bb617481e4a5d7097c17580b682e30aa42858f8882db05b40b8804ca5d3141425847378e6e1e12973c2e104bd4b96291833e9edf47241c38f6ea5c70aa405b52e18d961ad296fc139016d18060bf860125bb20443c04f639ec61182949d29319e14b6e1c38346a5b3175466452d788e2456296ac3fd1fc54b4e18e8682a5a3071c83052cf861a0992941c3e125054b260dd9060873f0e7c1bf517f878248148bf4acf8b7616fc2584ac18e021b0254fcacf1582030c54f4aa1a5922b240608aa0a59b18dc30e52cb8546041a964c0c7018a2a6a963c04f05de014295fc46b257e11ba962c31b02bd4b0e09c80ba82df05bc0b680b4a583086404a4ca9995232c411d8ceca57f157c25852bd873a0dfa95dc13104c94ae60be915fa2be1e0a84ad0950f8d4ade3978842a56b158c37541d983c2076413252b3902e1942654c23d048e32a284cd0990ca54ac63808682a55f0ad47ad52ad8f861fbc8e452ab847a118439287e90efa3d640bf85fb06c11ece17c87b2a55340cc07652a78fe61f1c230837306bd4a961c3835ea54714bc1df52a1873a133c1bf529f894e144405a529d8d12194294dc55f0ace0efa94cc0fb00454a5e2c7861ca303104c1f083bca0a702e4009c0e1002514fe29f905323020f0294ac77d0f2a3d6a949c03119bd4a461d0837ea25b44b41af43b78f8a3da41b083b708c52e060c6822c895f08f45c044ad895e16e42564fd581c23f5266cccd300623362947c8170f054a361e391be95ff0af490640bd82de05b405e8afea51712cc13386890d094a2634c8680a50f151491f5285896645f2941c3eb06994a0631d81fc9f1702d47c580baa4ff0ef41e083c30a36463a93ec47908f632c293cc51b24f149ee20f83bd237346e41e0527987860efa90cc1bb00a543360b390cc90771c5441d4f7782d23dda7ebc1671fad40ee2f3903aa14714448514adb82c62b6a7b3c55b1ecd1d8e0b387629f2b15ec7ca4f7d8af63df239dc2f90e75477621b9218970b05a48ee47b1859a1ec20b5c16b1709170e28085c28e871c643a1486185be2182423c167108d49ae223926aa3d70a848f5520182e648028b3c55b22cd45c614a9170a2df0b748b7482f8e2e20ba92dc50324b547ce2ae91f287cb) (q (ReplayFast.packedGroup 6 0x4e5434982ed0c7608cc2f28191054e05f413287830e1e1e6c8048682960311c41b48e45167211ac1bf8e4b1c8e11e423d85d11c9e349c72893d127ea48e49ca869305da18ec12986850502099257dc3e706cd2ba64cc895f0bee267a573c47926f52b6e0e8817e90c30af47b540338066213e1a99046907704ac8524757a0da0522019c5d5006517c62c0883a8a7f46e49b544b58e363dda1f6c71515b509361a991ce833717c429f41998e2e21820b7c5ef230105b615381b08067107c2f7803302de05b413991cb084e0f0c1e0932f0a36389c15e85d3046238943ce91bf0f8a388c427836082df00cc5918df8817b066c0cc824c806700cc25a85ef04e6065c95c823b046610840b7802d07da441423880bc82df09cc0cb92b9047608cc9c2816f161d12d61398033032e4ae411d82330bde12d4573802d00520fb46568757182d2b9e0198273032e4ae425a85ef047608f41198003017e337c75b8d3f004e31848c0915902563f8c7e1849d016a3e24156869f0bc912d62f782730066065c95c823b047a08cc0018353017e109c00083c1077a146c25a802907da1fcc8e98465096612f42388afb08e24c2c8ac8c88896b02fc75b90db096612f475c84b50d263f0c34285e524d20a847d94757a5ae474a1f6c7270f3e432c0da8230851304ac08a40cd8552097a019c0cd00660d4c000816d1646172c0168b0082db3324067c02d1bf1033601983530002033c066816d005a2c0a0b6cb39270903369ba875706a600042e582731cea11c423d80cd04e60fb4144823320c206ec0b69384851300b405ec0bd270903361a980010b9649e4139845d05121fcc3e384650a360efc1e1835d07060dfc2e583c1083a02fc5748233045a1e5c3ca8fa10efa03340be80e103221794011850917262b9c9774ae995d2351c8ac8c6895d34e54330869d09cd0a261448b0f24f51d5e01a83ed95d24e12144c2730eae1e7c06694030459033e0678cd7005a391a067c0cf0b9602fc139927907da12cc25e828923a611c425a80bf005a33cc9fa8cf495f72c249fa91591ad512d675b93f51d710a2605f845d06ae1e7c1168231046608ec15a84b5005a0af460b8cad051233da25acb5317d2318475b8d3f1d723f740959159191a14ec05a849d002a4a0c02743ed84e639d4238847b096a00b460b83ed195912d61398c611a7e0fb60959159016e08cc7ea40cf8052009c66f403386a600042e580bf0842033c25984bd006638948e583ed08e211e49fa8e2287db0f0c1b087c30fde4fea019c4bd09662bec2e58421017e00cc7238e7907da11c423c93f51ced0fb625e8e790966474c393879f07da099c34286931cee08f49f881b502fd0fb6116823104760ad415e912f0a8a39ea019c5cb24f209cc25e84b509662bec21080bf0066474c238847b08be454458493f5050e2e0c6008d6b13b201f4095853b07da013a584cc2919161a4c9ca86810d0a094c9c440338b9649e4139842100aa0ecc05f845d06ae1c9c3cf822d046208cc11a823704760ad401982bd036a05ec0c88b09165632346b582891e69323634993950d021a142f283190a1a0a0c9cf82a3179f04ac05a4b2ba81e3232584cc891ad23ccc144c5451fb900ce63080331d723adc69f8765106e1a4c09581210d1e2402067c35300022bec2e5842121b60a246f58b2b179e310413980cf08c21194238847b0a3634641e083bf025610941f6c0b701fa4a0a067c07d0fd61fcc7d0879f019e0334118814101c20ad403481150e3e047420a83af0e450a262e5842108ba0a2462a8bd9281a0fb473b8479047a4fc48e981b51fe10a262e58421017e117413992791cea11c423d915116120a228a8cc8917fe35a403e812b22b2013411992c89ceb474c8ea902b0eae1e7c21e80cd045a0a5411d876287db01f4210869322a211c423d939527a234b411986c90256013c02683c307da06ec3008e74a2a3474c8ea902b0e4e0e0c1e185e522a22b6286dc5cb084237e4723927921b63ada57dc5cb084202fc01a802915f637e47238be924f23adc86d84b3097a3ae434986810d0a0c64141829f05424e5491b85e5253611541d78fdf069a504629d83c0a1b7172c2108e4704e602fc22e90db051313a414450db9c8e2c26139842716120ef428d83c308ca40ac3f984710f3e436aa07c427265d503605f84e9050e39e413b89d4a8170af473d54098db21b02a03c5d11ca150162e88df2a80708cc07080b896072c0c9c2527988f249e425750dba1b64e52239c3c508e54dae87a936aa51711e411e865108c24a2c11654018d2645f29ffc69922f92c8e5919384a31b08b4830879d03761f148c653fd8b261a1a9fdc42708c6146c584484f88e2213a9fcc38323a9213e9ca93d104661b24117884f0d694fde1a98000a7eb1a4c9ca86850d020a7c9c44f339cf6389c2578f329f3f1b647cf53f38baa379a9f6c17f0d924fb29f8d2791eb5456e0dd915aa7df113c1a653ed8376184a9b2c5f126c94cbe2f8932ea7d706bc15952a9a5521a429f4c0fd06994f9e2e98f28a7cb1ea416140a582ca059c05253e38a0a1a129f0ceb127bf00ac63053dd82c6059c064518b8a46462a9edc5d31d7149e693c879ca317462c87f51d38f8e1fcc8e953d98baa390a9ebc8530dad4f562138ffca7a7056c03453d18d2619729e7c5d31ddd) (ReplayFast.packedGroup 6 0x5c43e489b50b96119c2588023032205f480687830786205c1df86511c921a241e385df0c663932258ce4302e6379c727823d136a14141ab85cb01c220c469384b1015215ac7f3929b238e1d2c7248783079220ce0bf9219189d20c628280371c8605cc6f38e4f047a2ce424880ef069a135414393a313491f2672181731bce393c11e8171135600dc59c847108f211fc1ac8e4b1a4e26bc235846d01723f9c2c593e882e300dc0b98b3904c605c4723837f06fa164c5bc8e450f922cac0588b028f9305cc59c803702e2391c1bf837d0b262de472284b31706097c19e8e4f1f66179428486a509ae1f24725417182e62e0c12f833d04c6379c7278e43047a2c247d985e50d1205c4722836908e202c424a86511c9620c44198f690f3e4724230822d1b2a12cc8bd417197062c240b9825f067a3ecc2f286891bce2f5417582631c9e390c11e838702e202dc23892f506bd2e0e1538b53855617920b8c17304c6393c15480b104be281c19e84791f66392c2f2846b0a121a948b98170961305cc1318de71c9e390c11e83711c8a2c24595c17304c6390c6f38e4f047a172c01181911f3206bc12f82eb05da02dc238900d0786014c3098c4f07aa39321b8c36707860dc2584c2a901de03f40588b2b0efa203c0be81910bca178c34486a50ca211e4725846b08da13545844b2b9c86365401b81731bce393c59c87950fd24d1c8688e4b1ca211ac23684d5105b14b41a6481b935626cc1b789b88c9f037406f851106b7166c1a64037806e39441ad839b0bfb1744723435b806e16fc31c90e6868f172c1e183671c8a0ef42fe40378b960d6c1e18037068e177c1b3844b0c7e39141de8e4d0bfb0f1c7244347806e393c1ad83c302e6379c721823d0b960e0c224845507460eb41de85e11c8a2f547248191078e05f41a38e4d0efe11c423f86110e66349c7cc9052806f0d6c1e181731bce393c721823d0b961a2401b844908aa0e8c1de8e451c920f1c72686110c1a06ec364817f06e74a3c32740378d360d6c1e185cb06ce391401b83bd1c920f1c1e48e4d189e18fc30885e308b6087c0458fb2806f05cc6f3835b07860d9c722869b0d12393c721823d089a112c2f18191006e05f44d5878306b24aca1adce4f06b61a6c2fe8e4707360df4223844b06e517f6727835b0d36390c0b98de7047a172c31c8373089e114c22385e3006e26ac4d9836f137219e430e403782e6379c2e58f9904be0bac176804d0c1e313c72681d111b600dc43d43739c8605cc6f38e4f047a172c4d78a2504be0ba4176861112d628a42fb8e4c86b705cc6f38e43047a18e42ef85e107060e8c0c890111c89073e1b885d11ca22ce42e581730d26073c238939527a20d6c1b985fd069a112422a83ad0bc218841538217036117f62e88e51039e11c49ca82330d260dc41c18e43074e141c722868506ba099c84a43738b9615b42b186db08da288c1df8e531c96148c724435b8b961c3434086830b26137c14f85fc839f1744728869306e22ce42e58373039e0e9c1d1835b094a0dac9ca93d104a615b41a6870d0d021a0c2c984df0bfb3f24312435b87460eac1d38693167205cc693835b272a4f4450e82ed0ada09741a6829f06ef1c34341435b97aa2ce41b1920f135e1c3490f8681117a137c0718d94839f0dcc2e88e510d260dc41c1836d166e2cec72181731bce39141b0900d06b61f043e38191041220443a7879f0bc249b431386391c9a17f40e786c90cba14341d8800306ee349c054822f045a0a3c3d9437786e21744728869302e6379c1b087c110220dcc80681910bc2189c9368e4d0bfa1b2432e850d0c722ce424b84a31c960d34815870d1ec10dce2e88e510d260dc41c18b391c8605cc6f385cb046608ec9ca87bd1a4e14342b48497094a392c72291d5231e12cc28d868122fa1c34729834d0a46481472443718ba2394472181731bce0ddc1b892390c4e18cc7268373046608ec3de8d270d9249dc2fe8e452202206a1b9c5d11ca20dc434985e5032248e431c837716062ce472181731bce4034722920f0e1a1a0c13392b886e30ddc5818b391c8605cc6f38e4f047a2d4c7228367105a159c4d5837106e626cc8c189b8905b05cc6f383771c9e390c11e8b531c8a0d9c5818b3904c602c4059849b094220b4153825f067a0b840d8801f08a60d34591c1150b22046a416ce4302e6098c5818de706ee393c11e8b531c8a125472584a1093617447288b390b9617942f186890d36189c31986390ca2097c72690fb069a20c4416883305c21c347b488110f3e1b0c23185fd1eb61ab47294b039c8605cc6f383691c8a2c8c2e88b0306ee39447278a07047a0dc41b989b5145e290c5958b5386c240343e18191102e4a742f24b2b8b26393c1b48e451672390c0b98de707862cac72692ab078e392c724846d099214a4209834c9657172c31985e31f321842591ce4706fa2ce49c2936f161f00bc72447c99c8605cc6f3823d0b9611e4955910520561c94726872707864fb21bbcb01096605cc6f3847106d2391472185cb0ba239445818e4f047a11e4725846d0992135428d8b090bbe178c33c81910c3a05f4204877f0f0a1f243ea837706b20ee42a08e489613393c59c86330c7239345b4834d1ca64ad42948fe70d9639241e38a289607174472881731bce2ce472193d12472)))) (q (q (ReplayFast.packedGroup 6 0x2cae815872788e22c0a35ac0371c8605cc6f3846d20ae11c42498d271c8a08ec1b0900d0f8e06443a780a901c2008c5ea800b135619642f2437189660f0c59c844f0a0e0d341b8847106c639141b087c30fde118472584d309aa0e36a038e4686e3172c59c87ad078239242278507069a165425980371c8611b472583710cc61b041198e530a4611945398a710fe61aac59e43718b962ce43d683c11c92113c283834d0b2e12cc36483711ca6148c23287ed1092047415a86b486e3172c59c87ad078239242278507069a165c01b86d90806045c0238069273505c60958116806f2ce472181731bce172c727803702e20dc425985070e4e39145958e4b071a0dac8d08c2908fa349c6448f5b0f3a3da42328cad1c92148c7298cc90ada0d343d685950d8e0b1492486f299931b043628595058a0d342b780b7019a02ea656d1a107c61eb41e04c8998522ce41b881710e4e39141c6836b2342141c01b8e4302e6379c727823d0b960ad464489bd195a29c436286471ca629bc35582ab14e619e43524cad8ada0bb41a686ef191b16543634c89856a2ce41b881710e4e39141c6836b23422cac7258507006e172c644856d069a1eb42ca83c10d8e39242918e5299132ce41b881710e4e39141c6836b2342305c15a8b2b1c96141c01b85cb0d8a394c3578523150239242ca83e30699305e15a85cb0d92305a614cb3906e205c43938e45071a0dac8d08e431656392c2598e4f02e6379c2e584610e4a291c3f986c90f3e3d6c15a8c178d5a1b14729438d9656392c3938e4506e212cc0b8847106c611841c687e896571c9c722837102e2390c0b98de71c9e08f459c85cb105a0d8c233848d092a0efc3d682631c9226cc4de83b5135d20b61b591a108d91c9e0b883710a0e12cc1c180371c9e2ce45958e4b0e4e11c4236858b10591c9e0b98de71c86393c0b8838306e212cc5958e4b047a0d7c3e387c30e4e1e7c40b817f0ca630a47ad837108ce1b2472181731bce393c11e85cb056a1b1472986ad137a305c1314c298d9206ec1b881711672172c23691a1143a184c2fd8e4c982f0ad4059846702352cae23c91d486e305c41c181731bce393c721823d06e239145958e4b08f247541af87c70f861e7c3f78817182e1942595c1731656098c01b8b3908d611bc248848b0a6e0d32595c1731bce0dc47228171070600dc7278e43047a2ce44dc8b2b08e214341af87c70f861e7c3f788170ca21a2460b8e4b08de157c1a6858f138a1a043348e50982f05cc6f38e43047a4a2c116866f1ca12cae72181731bce08f423589b508f2392a1b8ce4302e6379c727823d06e211ac7258b2b04c6349c23e89b496570dc45958e4302e200dc0b98de71c9e08f460b89b9017602e428a8723070226cc1ba8e46982f0dc4595864f08d6392c0b98c1704be0a7c15582a9108a03743428d95097a394260bc171006e2ce417582e1016e14541a6859102292cae2358e4b1c8605cc6f38e4f047a2cac61489bd182e20c6721829f05560aa406e883113b130a622f8c289657390c0b98de71c9e08f44da8b2b04be0a7c15582a901ba20c44e84c299c8605cc6f38e4f047a26e44228c1784be2cae1758b0985c2046a422ce43053e0aac15489d501ba20c634293a28f93313c0b98de71c9a079c0e889728c9f11ac725836b02e6379c7dd909707ea12c662781e71c9a07444bb896f08be25ca1b8c1711c8605cc6f38e4f06c60dc47dd856b071a1e54957811a86e305c4286803716720d341d5817106c6390c0b98de71c9e08f41c6879506e2099c25893a30d0e3d6c2ce858f056a0472258c5cb01be03742cd8591243e26cc1e089bd135e0ed4724438d88e205cc6f38e4f1c8608f42e5877d101e05fc32981bb0d92184c72685fb03a226bc62782630166014a1b8ce4302e642ec6f34171806e05cc6f38e4f1c8608f459c8171135612c45ea837106fe26e4723881b070e39141b4836708e2159c3e48e4b097612e46ca8e51071a3f7c343868104ce1a2484d438d86d205cc288850f20d203742ef822507170a840d8437182e200dc72181731bce393c11e8b3906e2391c1be859316f239141c589b508f211fc7258d2708da131c39180ba871712c45ea8e4302e6379c727823d02e226ac59c803706e2391c1be859316f239141c6838b1676172c282834d0ad615a42b3929b0abe23844e189af1c9226f416f83c9189e21147f1804f00c2244a1b8c1731bce12c45ea8e431c9e08f40b889ab070e0dc472244b182e200dc72181731bce393c11e8b390b9612c4722836906ce159c3278b790b2a164c2cb858b06fa26cc1e08e471c92102c669861d00d218cc7aa464f896239141b483670ace11c40b8803702e6379c7278e43047a2ce41bf89b91c8e206c3e48e4b097612e46ca8e510c9e099c11687950efa203c32886890bca1a040c88fdf265a126c69347c988de423c2c6834c896305c401b81731bce393c721823d16721f244da84b106fe26e4723881b1062392c237858d0abe0d3428888b30046064495c8267018a193c6ca483189620dfc72381711c8605cc6f38e4f047a26e43e489b506ae117425d84ad1b2a406407782670046064495c44b19c8605cc6f38e4f047a05c43e489b506ae172c25985050962392c25392ab08c215a42b38e4d0fd2456c30944b19c8605cc6f38e4f047a) (q (ReplayFast.packedGroup 6 0x8cc32b86b5144628a41ae8c170f0d1ad639380370cae0dc41f2836b1c8a05ec2e583bf0d6a3922422c1390ae51c9e1f2846d1c960dc41b58e450b960efc72480371c8605cc6f386630e4e0f241e38c4f1c9a1b647298523137a08ec8ac8d268e4f0f942368e4b06e20dac72285cb077e392450e8a2308f6148c69384231ca50f962e58371077e392401b86451c8605cc6f384710caa19641f28a23145226bc60b854f047608d411b89eb1a4e129424b8e451c9640ac29186d310ae216c3ae876d207a23b4057810d117a207449043e5806e196432a817b0b960dc41df8e4907ca349c2528e450d6b0f1c72685d70c190f9623885cb06e20efc72480371672390c0b98de7047626f44e183b5182e26cc1f28e4b0a4608bc3ce87950e9a1df4055916f02fd0f96237848f0f5905ee2e58371077e392401b8b391c8605cc6f383671c8a0f94284817b1c9611b482b86b5091e195432c8d27078e08ec72689bd0c1a0ed44d985930963112c1a6417b87ca12cc0bd872708c112661e38e4c884700dc0b98de70cae1b648ac8e4d189e0744900417b8fd23d6458185cb06e20efc724817b0a46394c211845d07ca14241b38e45006e11c432a90ff0d82393484292f10c1905ee72183e5096605cc6f3837106ce39142e583bf1c9200dc32284651446283c3f4835907920f1c3be8a47189e393432a86590c2629c44de81bb047605ec0cc819111f60114010889500122f52211c693006d0f9601b837f1c8e17443498e5086e300dc59c83c306e211bc72584b107ca394459e84231c9212644248845069a482c580484986e211bc72583e5167a037c06d82a3050a0c3408e48458b36056c1c08cd31c8e102c25c8a328933126401b442386e211bc72583e5167a0f0c01b842309331a7424c80dd218203e607b80f90fab17943e4c5df044a3eca211c5cb078248142588b39084512663cc80371c8605cc133822d0f3a1f1424c865d0cc20a7c176825d050a03cc18b80da893300dc238849919ed1ace35085170d63037406d864f862e0a12211c42306990f9601b8371271e1f24258837108de392c1e18b390b961bd41f28a371c921c04729864f0a46213452c87d5077210241c08e4706de283c38693ee8c9f148c35843e58c9e0dc401b864502e61a5434283190f321c041f289b9108a2984176828304ba0b2408e80bf01a2026439688c487cb0dc401b86950d0a390c32782670f3208b43808e530dea1acc61483e520fd1e6601b8e4302e6379c119823b0cc2127469343e58f921e743cc87c510921ac41b8846f1c960f0c22f852306c20f9472446b386e200dc34a868504ce1bd43e48e4304621e6442487010d66394a1f2c3e51c89193e3e484b106e211bc7258037167205cc5328a7108be29446f589fd0c9e394c3818cf3069a1a5424e865f0d0a0b849954cf394ca113c223920b142a33cc51e4deb8f9229c4258837108de392c01b8b390b9605cc15a86c51ca630a42918cd71c921a5451bd2051fbe0f023e4c4b106e200dc59c85cb02e61b243e482b5182e1b1452c8e5318521aac539811d23fa167466b8695069a113c223920b141e28dc679c36f1c8d335e32f865d0d0a0bac14f80b304b91f2636484b106e211bc72580371672172c3e489f50d8a27e422f8e530a461aa44f88e4913fe48141e0811d23fa3f7c30a850d24711f26364864f1ca6335c364864f1ca633cc2e586c1062612c41b8846f1c9600dc6f587c9050a0a7c152865e8f930c4c01b817301be03742ce87c90cbe197417082a9016209723e4ce511672172c28b82b1069a113c22884532416178c72391970972183c02687c89bd71b243278e530b962b0267bc3611c8933ce2e586c106260dc401b8173021a335c06d80df0546171c142867b0cbe1974058925e99af172c360837108de392c3808b3d9b2a390c728828727462cf2327c37108de392c72186a70c9e045c17282c906260c3434380df1ca24e8c6ca8b3d897a2752327c6a70962390c1b8846f1c9600dc59c85cb06220b2419d82e105c6198c32f84710a1e193c726860f08a20d340a8859d1b2a0a0c3438f631ca1193e2388371078600dc3278e4506c60dfc580c1cf1c8d193e258837108de392c1e180371672172c8c581cf1c92391c90283c1083a0d32258c37108de392c01b86450a9215bc2b3856d0c9e198c72284b11602291c47d8a7108f60b7c6938259167a17cc200803502521db442d86d30d4e30a44fc8cc985920c4408b4b3d8ace15bc1b8846f1c96193c7228b01148e11ec2b68a7111f600dc322882e960312c472483710ace193c72280370ada198c1198e4308de392c1e185cb0a46394c83882b5045e1e743e2835d06c20e0c58044b18ace16e42d7837108de392c59c81731bce0fa494184b086e300dc59c8e4302e6379c1b885af0b7215bc2b38fe70ada198c1198b3d1c920fa49418e4d189e079c0e8817f12ee25f43c18c1721a52cf601b865d0cc60aac1198e431c9616e42d784b30b9605cc08d82b5045e1e747b48465022e0b84291825d1ca602dc3608b2b81a619e4273437189660f0c01b8e4302e6379c1b886b51c962cf411d8d2724ee39141e18b2a967b390c1e183710d6a392c2598037167a391493b83691a4e11c423087e90fe61d1c3cf8cad815608bc644c11f18530ad408d4b3d87860dc435a8e4b0966) (ReplayFast.packedGroup 6 0xd343918b610ac620cc32e906102fe1e147b48465006e1a4c33b8e5093f314e4336846b096205ec01b8b39280e1a4c9e886810ac61ae41a687878826151a29cc46b1c9600dc29c93f5167914e61c08e470cda14e42358e4b096205ec28d80371672172c3c38465097239444fc8b6106d60ef47228f751a4e03bc1d885bb0d264f442a386b90d0127e62358e4b0702391c0bd851b0f0e119425c8e510a720f9401b8369103639141548f750d2648e42f28d27044a03bc7d947878702391c1f28e430fe61e7c1168267280e00dc393c6930d0919b6721846b1c960f940bd851b0b1a16441c08e470e4e394459e84b90cda037a393c17b0b1e4e3c01b45399c8611ac72583e502f6146c29c858d0b1e16441c080db1c8e365459e84bb0d0e19b62328267203914e60bd8539016e15942358e4b0cda12c401b8b390b960d3439386570f0e20c41de8b61109b11442ef483188921e6622585de8f0f05ec2b28e4b0a8e1ae4087868101b62cf2393cb39096205ec29c80b70aca0d342e58b0316c21154224836b0c1a0ef47228e4d1c920f1c0958697945248042fb8a248a7311ac725866d0a7212c40bd8b3902e6172c693825d24120cc417582ed0d2e1c9c2b08b61069a0da42288453088e3914307804d1ffa1002393c36b10663914358c47b12dd1a5e0bd858f0b22036c59e82830d0d19b625883e502f600dc59c8663017226d445985631a4e11ec04e8e4511c20da41b582f320ea2d841fc853d238914e62358e4b006e14e43308697054a1c9a29cc29f05561e1a258c03702e612c432e85390cc20bb412e829f05521ac4725866d0f0f1a14393c0dd167919b601b84b10cc214e40b9865d05da19b412e46b1806e12c4330853902e61974176825d08d619b62838b828a7312c427780370c8a390c04c853908d6131c26484cb0a16141c7238287274649dc45a89cb13be391414e8387255114e625883e502f6146c0b98de71c9614e4259850708ca1fa43be91f702f914e672580370846094c258817b0a721a043428319050603cc05b810f01b514e659e80f30d6112c601b85090d2a1acc23584b08847428433043e5806e390c0b98de7046608ec69383e50f32127485043e58a720f940b98de71c8608ec693823302f62ce42e5842316c20ef4224834d0e464a6c05d44238a720f942118e4502f62ce42e585410a62392c1a68b0308e2104c93f453987ca14ec0bd43e58a720f940b98de71c8608ec693817b006e19b42af84970a8d19b672481731bce390c11d8d27046645649d8453982f6162c2c683811c8e163c01b85d1271e3942258cb3d1c95108e72183e502e6379c11d8d27046605ec01b8b390b9649dc25286610cc602ec1b5851320fe2d84302858d252d0f960b98de71c8608ec693823302f600dc59c83710cc202e428b83e51c8a0da41b583c323422d842c6838116010f961ab8037046605cc6f38e430476349c1b886630db23934330817b0a8a45647248401078e108a1b8c17b0a3600dc59c85cb08e2157c2528497093a3914725918f07860dc472686d90c1a0f9472483c9189e12c41a684590256013a258c53d02f50f9693f853909610dc61e183c726ca39220bdc0371672172c1b883bf1c9205ec1f284710e4e1e1c69384a3094a125c24e8e451c96148c72988310466197c36c8e4d078e40ac51381cf096619b472383811ca2482c98e48318b960dc41df8e490e4e00dc1f287871a4e125c72585231ca6390c0b98de702f620c432f86c501660ad44198b409063172c1b883bf1c921c9c01b83e50f0e349c24b8e4b0a46394c2528e450cb61b6424c89ae8f0f390c0b98de70b9608ec3c38e5310621d343ce884d160e1b1a426c8310e961e0c3c38e5302e6379c721823b0e4e0f942e58371077e392401b8b39109a0ad488d9203135e39341da83c7136605fc72285990bf20d9c9078455137d2136418874d0f3a05cc6f391471c8520c60b98de71c8608ec1f28471015632247ae803707ca05cc6f38e430476047c1b888310cb621260bf883382e6379c2e581bb00a6184c99c48318f0e394c0b98de71c8608ec0bd85cb06e20efc72480370cbe26bc36c8e4d079a20ca3c3c1731bce390c11d83e508e21e1c3a5879b19591e1e0b98de707ca00dc2e58371077e392439385231c96124c7228e4308e205ec3c187c3265a0d7c0c883830bc91c9e1f28471006e390c0b98de70e4e349c11d87871c8a124c72584631ed61fa45aa8c288f0f1e1c01b83e502e6379c72187271a4e08ec4de865b06e2288c23885cb077e39241e38e4d0c2606ec174920902fe0ccc3c282c90e9a27e464480aa8f0f00dc1f281731bce390c3938d27047626f432d8371144611c42e583bf1c922ce488d86c1056a0b847b5825d1c960aa441882a7091e124c24488c90b2a47a44aa8e45069a2f541e3800b1c9a283c22a860c8e4f0dc451183e508e2172c1df8e49006e129424b8e451c960f1c2318e4d0fd23d641af838302f649321f2c17b0b960dc41df8e49006e0dac236865d0cc2391472582ed07ca0f241e38c4f1c9a1b647298523148e11ec69386b59fba05c4300c31105910f960b98de706e20dac722817b006e1984119865d0d9211b472585cb077e392450e8a2308f6148c6938e530db2393430081bb03a24574627417b86e200dc721817b07060f941b58e450e4e))) (q (ReplayFast.packedGroup 6 0x20e0b08b3704622c34077816702ca05a4578875304b209940138b0501062a3c0598a848ea7058407780b50ea6099417987bc8ea703bc578816702d21d4c111886f90da21bc0004753803a020c0138b0486b70bbc132821d06b508c61188b21014a059c0b2816102d21d343ce822d046617540c3818916a2068c0eb91d724ae44fc00c8c88846308ec9a280a4814f2d8c0518b5d014e11c423c8230814f2d8c08c8b1902ce058c1338b49014e2c340778753047a2c8465688a7208d32b608c8b1904ce2d8c5a480a7161a03bc3a98233016a08f459091eb02c20c5c656801d034633ca656c0b502c232b4679c26505de0622656c21f0446060a60bd0a926fd1d4e08c8b1904ce2d8c5a480a316ba029c58680ef045a1e747b4846108c612cc06d816702ca1d4c451c8a319591d4e28d810d15a604ac582802715e1029e0b38165214e08fc3ce874d014d0d6e10f801c8233028c5ae826702322c349ee87510e8e0294238847b0463433c5a7411984ce2cdc08c8b6316924f747d08797045a12bc1198cf28233099c9ee8fa10f2e0464119822d1691046613380a316ba4f747d087eb0f2e02fc5a4835b046202ec05a82b508e203ec23182830a360c5c08c435b84ce028c5ae93dd1f421fac0b3816102c61d4c60b8471094612740578461239212cc5a88f8f24160e041ad88a4982f099c9ee8fa10f2e08c415a80bf21060a0c18b811c8ea7146c231846508e212cc25d80b916a203f490587230701028e5a48c1701461d4c67b8b0d1bd62c8411e8b63092e11ac14384d7167137ae60b911099ef08ec679d11116411d4e0518b4906aa33cc586823b0ea533ce0518c1716920d5407780b9092e2d8c11e8753a08e2c82051c2671692028c5868c1706aa059c3a98b1901de334e4598000982f2d241338233182e028c5864c8980362a12051d3450145305e5a4835502ce05941338c17191202cc656c8a1000132261338b49182e0a7c1198c890ea62c62644c16702c645cc891864f11491d4e0b381630ea5305e119816702c603bc3a98b1896ab0bac83a4b3d891e11b2550c2a3154118c6412863096770a7c9674b39892e11b423593950b16108c2754753845a1d4c0644aa18a1640b254fcaa1153d2c1e1d185e29607157c2c7834c960302c40834ac19c6a364a507ce7f1cca0f5462b41cfa536073a4fcc2ab0d0520ce3d98e671cd611f469547b38f66445469847b388fe11ec7434727855203622fec4e909ce141c1be43e5859a0f92258c66f1b250f9614987ae8727089c0494371862a086c1324349823e04521a3c6110c1a0bc42b486ee839f14148bf417b8bda2b0201bc5cb006e05ec28d84b108e219b41c98e450e4e196c0e78409088e112c3068e4d0826392487f83c706921f020e7c03709621c9c32d86590bfa05cc6f3866d0b7e16cc0bd8b391c860d1c4fc8371039e1a1466b849716c2099c6938833210d0d1e0b98de70726391433685bf0b6612c423883e51672172c1de928307be0f0c6278e4d06c207447f941cf8f66391c01b84b10e4e196c32c85fd02e6379c1c98e4508e20f9472185cb13f21a14133918d1c9a0d1c0e74371872619b42df85b302f612c42af8371095127e61c9866d0b6605ec258855f08ce0dc498147278726391433685b302f612c42af847107ca172c39387b31c8e27e440d84671c964c0c93f837186e2151a4fcc7270f66391c1f289b30726391433685bf0b6605ec59c85cb16c2115422b83bd135e26fc4408e49078e0f24205914c8f6717f41c98e450cda12c4238920b09ae0df425993f91c951c9e2fe866d006e112422592388bfb39443368727241617f2393c3931c8a19b42df85b302f612c42af84710b9612cc23384e31c964c0c815837107864be42a343938cda16fc2d984b1006e124c93587270726138c01b866d07460d9c22892388e4f0f9472184b1006e124c72584a51a4e05ec28d847108c61fcc3cf822d04ce1fa43a380a901c203743938b3c8cdb12c423883e502f6146c01b8b391c8614e4336858f0b221ecc72284a50926349c72584630fd21fcc3a3879f015208b4070826701b61a1c59e47b38cda12c423883e502f6146c0b98de713f2392c3d984630376413a4fcc17b0a6e19b23d9c35702f616342d884b10abe11c428d85cb1c9612a48c7927f078639248ae83c9189d19b60bd84b10abe11c41f2851b006e2cdc59d8b391c8605cc6f3920f069a391424e848903ba349c7258e4708c63dac3f487f30e8e1df47ac879f015202ac0bf817d06be08b414782d104120e1c3d945398abe14142c5834c896305ec28d8b39096214e4259858b141e392c23287e90efa27e41a685630cd927e60bd851b0a7212cc5078e4b08ca1fa43be858b09620f9401b81731bce27e40be81910bca178c349844b06fa138a4fcc17b0a3614e42598a0f1c9611943f48f590efa0f9459c81731bce172c1c191a108920e8c22a83bd1c8a27e472490931c99283e0bd85390b1612c459c85cb141e14a41a68b0323424972507cb390a7205ec2c584b11c9214b41a6802b005e313c6698b03010246842249041009d27e60bf817d0376064430891a10bc521267ce85e2905b1974176825c8cef20b41b4466d87ca05ec0b98de70aca1584424453989620f940bd851b006e2ce472181731bce11ac725866d0a7227e4723920b06fe) (q (ReplayFast.packedGroup 6 0x389c5fa8247175d389e11e823b1761388e2f6924a9bd70e8c1b34cf78b260d9c2238b3099e71b8c3314cad8a0a138a43bc8770e461cb44fd4877991221dc0d9872d12f53226457872d1339073e0e783bf008e02da501c0b5016e08cc238901e866f0cdc2354677889211547c0452f9402280c2e7416f82de14bc1a64337866e19da0c1c33703052ace19b8ab292470cdc4914371866e0dc20e7c337039d28de19b8a36982f0cdc8bf4b03866e2c0a29cc3370a712cee19b8b3a95270cdc549435b866e0d6a542c337150914fe19b853e97130cdc97f442b866e10aa0cdc33703352e1e19b928296f30cdc97d41d9866e07625bac337241d2dc619b91d683af0cdc0eb4b69866e47a25b3c33723412d8619b918896bf0cdc8cb4339866e0ce229ac3370a692cd619b8b8696630cdc5bc4b2f866e2da2594c33716cd2c9e19b8b608f5b0cdc3d64395866e0e52592c3371fbd1c7619b871c869b0cdc1a64265866e09923d3c715060a1e9a589c04924252c460c283670c12178a585c15522652c060a68b4515f3036c57bc2a302152bce355876095df220c0c5887c959318cc3074ac78706493219bc33715e5050e8368142958b08f495c4ac38476457a55fc47925b52af613384b3203d2aee0b98f8e957306c42f14ab7a2720d7255ac1910bc52ace24d84a1069909f613e868e956315c483a4aaf855a4152556c56709552aae28790a095371d1c9bc4a999516041a549c187232e0622546c50f08d51bb637691c5167a1bc2545c50b0a2211aa544c511160124de1118096924714142b4834c92370bb437749118b0a1c541098fa691ab1a1438948b9855202b408348b18d7647f2451c28d0456092a42fc5810d561bec42f86d290df0d9c25445ab815e41522d1c3b50a9a0e3e3db80a3900a149a041c0a30546020c18b886e865b0dbc1c7416186de103a041c08302c10c962d5832d064a168c91845a7a28a1bf20b0c16302ca23544698000814705940b388a30107020c2d380a3062e05341414083917222c4041816702c20cf41729261114d058605185a7117222c418b808302ce058408682650e4621dc10c8909842e00722d3c8b91162169c051808306860a8483c810d1212017c0b388a78e4621de43b88a7000124260b38169151206d454648b99162169c051831702c20bbc1ad834323d6078a458c0a3062e22b22d3c0a3062e169c456c2a310df034414145a782ce05a42d3807d10dd169e051831702c2169c04492bb0106028c2d38089021a011418b81670e4622b400081fd10ed22b67e388a7915606cc4574877915a06cc4584723916e22e400045a781460c5c041816702c205a4549801d1512498c54581b3021a2a321b2c2ef03c5028e0b18167114e0a8c05180ef06ca0cd414143658106028c491812b025a2a6c0b082a3030602bc05680fd0b8e0d9408e84530e4601bc049432b843a078a0c1c315261904fe22983fe8147028c84f8923002a028c0c1813f0b4e061c19545a782c615ac2d3432b8306248c00b80a3219e058c19585a7a0ea0bbc486432b9ebe15bc2b2813508d20cac1bdc21f03c50cae0b18abb156a2adc55e8877157104fe491801501460a8c1758b55027e16ec083825d02c206148398a9503ae0c348f741839246005415181bb03060bac0c2825c830706ec4918017002a028c7af82a30106058c0c185a705ca0cac5628ac9158606cc55f91c1158e0dec48845a79246028c0419075236e15ac1b2432b82c60cac49a893700010cae17281bb0306058c1958aad02ee00a4577432b85ca0cc40dd81831532169c19583250366242436a88510f520b0448d817716162cbc59a823f0bd22cc4142865f0cf61b0a48dc163155e2aac55991c106f62ac4488c36f15f2071459449098376060c0b182bd164a05dc48389090001028e0b4816301460a8c57b8b110262020c0b081630112171c13283151626246c0d989109627058c0418001152e06cc4874b1182c6243257bc16902c601140514a9b82c602b4486892305de087c0228015030e078a491c16902c6028e43a80a286cb06ec0b18015002e060c1b28a9b123e24a41ac892112460002494c929124e000248fc91d123e000254dcaf7038a2c9a54cc1c703922bba486c90b121a000254bc9191236000254ac04521012a4e00e82a106b52a4622980470ade100a543d10f10ad0e4e22c839290ef0d6422f8b70823304645b88b1308fe2e2208cc119162211f45ba411988f211ec58a40a785d60972051c8770001020e0b4816301462d7408c8b19010611c405380ef01a22c3423d8b4f069e0da400b88750001029e0b38163014e229e45288a70001029e13380a7150e020c2388119163202e45a48233045a1e743e2825b1642096414f80b702c20c5c1ad826515222d3c95c8191004600741c18a85044e0d7457883c307aa0f245af8b570bd61842548c0b724ee0dac1d283a915212a1e0518b5d02322c64041847102ce05940b08b0d08f62d3c1b4836b074a0ea454380d715222a4c22f8a950b222d82548c1610ade05441a64a8782ce05940b4816315222a1c2b78047242a00645aa818515322a5c54d817716412a3e1bf8b508107020c3a9cb650ba62cda118c3172779020e053811916320584133827f05022d2459b8231161a03bc0418753150b022460b825904c91d4e0b3816910dd) (ReplayFast.packedGroup 6 0x87419a81650ade146c32283790f761db442d8f1523e50de601c851b08da19142dc85af0a92294453b871b088a1c9453287f706f248dc27147f78b9618821e7c7d90ade1e0c28d864505d216e42d781730fee17cc5c4837b03c60cd40ff83ce8fef15bc3ec88fd12061c5c01c88f302e60ba432e82ab04ba02dc3c1851b08da026432285b90b5e15240f392ed009208744388169088a1c9447b923709ce034c08b47d982e6088430492ec8f071e0c3ec856f0ac223ea3ecc17305d200e432e82ab04ba026432280b10a92172c13881390e8623cc47685f30c1a175c3ec88e88f0705cc17480390cba0aac12e80990c8a02c42a485cb023e1e0c5388a510ac228a413887430be618342eb8a150fb313e41ac8819090a1fdc3ec42718b9605cc13881e68f07047c05882e902e606643dd85f30eda079c976885b0e860cd48f985611e2902c617485490b9605cc01a81e706f6078c2f9833503fe0d0c110825f0c8a1b8c306856f0ac20f3c3c18a6d14e2225416f844501621b5a3c1c2e9006a05cc1bd81e70be6078c19a81ff04420d0c12f86450dc6172c306856f0ac20f3c0b280391eee02dc7f3865d013216e42d78549105e294444d8a77088a1c6c08b811b05921b043928b2b14c91c962bb845f09e24d2c40543cf91f6240c43888fd0f06111492780b1a4a6216201cc5cb02e6159c2b483cf016200d401c81e705d209c6306822103c502c6138855f0ad615a42b385cb02e61c9405886130c1a1914251865924120ba4199828b05523cfc47d8903114224043c18503150e493a79fc6450a92172c0b28f3f167a28a45388a7d0e32140c7b04b3d8c8a152459e4f3f919e2cf616f92410dad09c62b5856702e617cc13884af8e86079a058c17304c602c404c855f095e15ac2b485670b961c94309860d05d23e5c199828b05560a7c59e8fb51e7e232446787bb0eda216c40a86a70d5a0b243914fb594de29f43dd876d10b6205435386ad059227ea79fc1650b961c642818f3f145229c47b0ce690d4e1b042d1861514793cfe3dd876d10b6205478ac6a71cd30b2408d4c8f832e251259ec5490b9623ec48188ed11422404471871702ce140c3c18b3d10ae1b5416988e705921b042d1861511dd168e2bc84350b452cf628185b90b5e1ca43ae80e9017e031447b84e70cce1a3a3c1c6a70d5a0b2447347258ad6159c392874382e6013c9d280528e4b172c94d8b08895f05cc8768b3d04c50f3e2dd85af02e62dd45598262807300e42b588db0ace25ac01f887b04e2157c4bb85cb0ad2184c02983cf07920ed47348ea912da47044af81f519de018408b43cf82e6172c94d85690ace184c138803912d6386c2af897708e208cc2a48e7f1de63c541e8817f0f0a1e0c3a687c51ed21e6c40b835f079e098c79f8099092202c42578f37115619443a1857708c10f3e2e585690ace184c94d82711de639fc2b5803911b625f416f84710466152432284a30cb21b5c6b7897b10ae02a427f91170e52476a138c56b007215a42b3896b0b96014c2af929b046605cc13882630cb23d8424783cf07aa0f3476d8e171d4a30a490643cf82e61c941e78c428e4b25f42fa897912ee172c1e383b518f625b42918724879f172c6318c6f15fe483464b82b50d8909c62b5803911b615a44be82df0e2e157c4bb856712d6014c2e5929b046616ec2d781730132128c5598491016222ac1388c8f079e310a647c97d0bea25e44bb85cb078e0ed463f896d0d961c9664186150d810f3e6498c79191e31bc95583cf09ee3ed2138c5cb02e60f541e68edb1c2e3c5c752920d0d960ad43628f1a807315ac2b380530abe15a42e5929b08e208cc2dd85af0a9205cc138826301322acc24880b10e4a3d8c01c81731f923f7e621803118753f2616d81c7006e318c6328c5f18ba31a41e3900d255622f40ca819709ee4082392c5cb0c26014c39288ed16123e9e0b98e1b038a38c675f83c91d51386e70d83c91c551c960b982630132172c309805304660b6c3928b090086288c45e8fa71c6238ac291936720793e9e02182db038a00dc7548ec7201a06540cb902b09ee40fa584cc910062319a57ec6a705911c9616d816502e628a453888cf0086324457e8c7d1932311c64e8c73024e0f1429087251ef613dc3db42718ad6157c584827084f3071476942719f92196425186450b9615a42b386130ad615240b9825d05160a9c154829f1f4e240c48088d71142238c38b82dd0dae08240b3885710ba422c394927504f209c472e4fa782e6128c12e829f054e3f2432c86450b9615a42b386130ad6014c2af854905b63f7c36b885b0eda049c0218a231f4e289a7efca2912b62784021818d18b13f2625186590c8a15a42b3856b0a9205cc7b182db1f9228a453e80431faa0b8412e828b0552233c28191f89fab157c2b5811a9f93159c2b4856b1ec60b6c25186590c8a157c2a485fb1446289c5848fa782e60974199828b055222f4281909d0d4e1ab416489ea9eef05cc92f4f63920617ec4764f618b7616bc5ba836b0ada19727accd0d1a6a09cc6ab4f55852a40fa03cc21300f13cce19e834304c112561548102866f125419b4e878b1a0e0273dc381241616341a64af781b6037c2888af69cef053406d4e75822e0b941644e6b81de036a728cf3f047a38aa5e8ce27179a2f4411f8baa9c4f))))) (q (q (q (ReplayFast.packedGroup 6 0x174c62590e119a130e66c781cb02e630e41f593b89b1f00e479081730f76211432e82ab0396172c76f922905c2097405b85610d820c4c13282b508e63f9c05882331e7e07240e28d8f1e2a37ba6c7c117028203840b98f1b1c1e08bc3cb8fa11e8648846c74f43829a009c6664f3f816e038408b8173006e3cfc6fa8dfd045e1e5c7d08f4304e6361c0a68027198d3d0e0b9814101c203246c380d301a227544ec845f13a13cfe01b81170282074478d8e9b045e1e5c7d0802719c605349108db09e37172c78ac6370c1d3b7e0e585611e4232860e6811a95ff18dc31044738396158479080b115fe11ca614d04323e52bfe05887bb12fa3c8446d82df039600e4422865d055619142a485cb02e61a9c91491f305c2216c12e876d246511ce6148967039b0b8466441cb9e421eec0588039046616ec2e5836b0ae6014c3098473039625ac4be88db12ce073401f887b0a6632842fa8979044e2bfa650c533186a0f2465085311d7d328665085311de5328615e85311e85313676f83c91de5073605887bb039625f479088db05be11cc4b3803912d6172c30980530ae60dac42286450a92073435386b7a48247ca0e6c2df0a922cac78a8531024e1db442d86d3057a46b20e5c4730b9602c43dd86131e42014c01c857306d6072c4818a2913fa010c0e68531057705cc15c81c718be0f1c63142b9987e0f1c62141cd8a662caa0e5c4730b9602c43dd86131e42014c4228645046615240b982dd0d6e23b44f58f3f039a1b5c595827910ba072c15e81c51c1d072e0b282dd0e2e05cc01b8dff1d36072c15c908b032a09a495c41cd9e7e11cc35b8f2111da152401c87bb108a191405880530b96184c7b082dd0e2e19742d785f7144a07341bc888907261a4c08a81530e2507364f58173189a3c6c4f58c4d057623b40b28173006e30ec62e81cd024e04543b691fd065e19ec13489cc8d6f1eec79080390ae614cc2a488450c8a17ec11980390f763c8405880530b96184c2b9851b08e63d8437a836b19423ed4473804318e61adc1174fb5965614c47d34f6185ba172c3618e3b0bf61b5c42d876d19423d8448289ff00862caa7b0c2dd0d56239c0218126994309e4650804311cd38ee0b989eb14561aac13c8c4d03a20724702427982e62cac13c8e3a88e7172c05887bb0c263c8402980390ae60dac1708f3f059214b4298811305ee0c4c186830f1ec23ed448188f311da241447188d311ba3d8c38b82dd0b12058c1008fa718fa31cc62c8c91193209a42394fb59ec20b8479f82c9061e0c4c19a87bb00723c842b9811302e6211432e82ab04ba026405880530c8a16ec2a482db207a1d943b88fb51f922a0449a899f23ea015402b809311353f262fd882e9f6b28ac490898923ea015402b809311113d861708f3f05920c3418982f70f7600e47908573022614b40b988450cba0aac12e8099016216e42d7854912fa236c4b1897f12160b7c2c491fb017e031c4b9869309cd3cfe3dd80391e4214cc2b94f218f7600e4422865d055605cc175812f04b921160b98263025e2112734c647213921162e581730072098c05b82a904be0b843dd88450a661b12422c1730072098c05b82a904be0b844228fbb023521160b9803904c602dc154825f05c2211470bc5610235309e197876d2079211642281730072098c05b82a904be0b8416580990f7602c42b98053184e385c7908e69008607440e48a291c021b2c7024e698a9204a4626876d10b639a2790c9fd0bf627aa734c54902e639a45148f151e37071c15e8c3c9e2b317c1e3853118c50aee15d82b918b939a63658e68989b05cc62681c718d539a63698c69057a31d270bcc2701621eec029884502e600e413180b70552097c165833d013208cc2dd854912d625f44b785f512f22bfc09487690e52385c1ac89690f06175c49d897b09f6191c8b24e1798fe1b2c6414aff92d605cc01f83d5079a21ec04991cd1e363b6c7528aff1c2d309e2e580b10f76184c029884502e600e413180b70552097c170833d0b76309c4b5896f12ce2cac01f887b012e005c4b48359186b3c8475482bd1dbd309e2e580b10f76184c02980390ae621140b98263016e0aa412f82e105960cf419885b9184e27ac4f88043193a31f46398c59101611e43528c9922e60a0c61a82731391309e04c85bb165600f402188891452024c04b80170e2e172c29781650a9240f43b781150a5a01840a6837d14364c048ee8a209657328463982bd18cd211642280390f7602c42e588db11f623cc2b08fbb00a6184c4768f630a5a14c47d38c9d18fa11e464c412594a227c409286ad26cd21160b9803904c602dc154825f05c2146c08d480b93fa27ec32389f08f7700e40b982ed0ae21eec13192e304bd1eee2b185710f76045c188811a8fb323cc1ac88ec8f77158c36d82ed0ae239a23c1c01b1f6512be1e38c26879f25bc0218a1c86f300f401f896a816305cc1bc80b10ada15c437184ae86f30ba401c817304c63e5c1a182a925be078a058c2e9007205cc32e82ab04ba1e0c28d80b1108a09c2058c2e90b7216bc0b980b125da2e240f140b1879e1f6401c817305d21974155825d0f06026432280b1066a087c10e87bb06f2178a3ddc89b0f761db442d91f30d4e1ab4164888486f300e4058817305d21974155825d01321e0c3ec83cf042a) (q (ReplayFast.packedGroup 6 0x3262058c0390a92172c0e581252536159c2af8afd0162270c4708941135e26f416f8165032606540cb87cf1992045c171861300a625840e28c91024e0ed43b5802d13661cac0398c1b00c222023e7c03913861c5c2a485cb0d4e1b0436a885910ba209484581f31302185c31589be81632bf4092855f0ace172c94d81cb0a9202c40c9819502ee1f3c309897d11b625ac4bb81650fce25dc4be85cb12fe1b043548f03047608f441747e785b21c5c2a48d3312f2185c30a895f12da07d40f98579086a0ed484587e7081934ce16c843f0c563de441081f310a6257c36b861b047a25b41da8ef28f9f05cc1718271009e087c0f285cb279902c64ad88d705b21f3c0588c0705c63324353916c980f172c309805318e502c601a81c5016224ea57ecc3902491f3e11d823d187511ce21a83b5081904960e580390a92172c05d84730f9e301c52888f3129a26d40c9819502ee08f44b78d5515fa049452385612799209e17b882695fb059416f871705c640f43b6885b065e205417b8afc980f1f3c23980390176301c6aa8c7b1a9a11e46a98d2b8a5a11b263dc3f506d5301e3e78473007202ec33181cb0b72152411e89c311c2250438b82df0c8e064c0ca81971382301c4d2917721f219ec4dc89c509e2059401c85b90a9240f481f876d11660cbc8b5830b1225301e0ca819302ca0b7c38b826f184d1f3e23980390176198c0e585b9048e270c4708941136a191c04e847d08fe270445990e321620ac486786a522e63b7478e87cf031a421a3e7c5b90b5e172c0dd81c50c262e2463d4473839600e423987cf1282235c050894c8f9f00e405d8193032a1f3c55b8b15938602845284ab782ca00e42dc85490e2e0b7c36b885110b221743fd882521160bdc55b823b04de26d44d2809d11663d7c151916b259617544dc8285122602fc2c184f10cce131255bc6631e0218cc31589bf014229223e7c197007202ec33185cb11c223cc11d8e271e02433c770847b1df63f9c9e64473807202ec33181cb0b7216bc0b98b151af6355c58b8c3b032606540cb8bb108e6238448188f302ee08dc82d88db10ba422c17b81f3056e23744739267042a0b8c0f18b8926b911ce01c8663032e06540c98b171aae35ec58a854902e620bc4e18a5102ee08dc4be903d0ed21db43ae832f0f9e0bdc13781f3056e233c4f0899f13fa0a8c10a82e303b2078a0e5c03908e6072c12389c311c22adc3228099007216e44da8647013a270445990b121c60ac435290cf22e620ca55bc0390ace157c603811b0abe159c01c88e10c030b8c08b8ab70c01301e2e580530c2625840e28c58956f00e44d789c305be152435382c522de20544b0885b04e21db43ddc035024d072e23980390b961eec2b3855f039608ec72f8e5d0cbe046c08b86130c1a0b8c1888221156d072e01c85491386238416f86d710b61db40938035038a072c4b04b4185c6046a3ddc0990072198c7458e5f047626d43d98fe707ea20ca3d9c0390cc60dac2b9852d106511ce0b984730f762d040f38c0704e20b8c3d98c398abe046a3d9c645007202ec1b585731a5234ac296823d0f6626d2603c6450072159c7f383f5017620cc694823d13692d0601c85cb168207144b0897d047a193472e896f0ace184a5a0c0390b96316461086130ace02ea3ddc039006a2d0472e8d3322b21eec2b39218968300d401c85b90b5e172c5c4805303761eec6949159253621160188e588f7700e42a4823d1386238416f81290eda216c40a82bd168111ce2dc85af0b961eec2398b8900a6078442292f30c19211601c88451a6a198c32f855f022e046c1888ab78d3e0992422c0390b9602ec251929b00623a023ddc0391a663a2c25180ba88e700e42e587bb1a6a11cc33147bb8072172c05d84738ace157c30981cb823602c617182708073172c01c80b10f76211432e82ab0396158476f92290d820b8418982651e2a30e42398ab7038e363c79081cb0ac2172c4228edf24520b843dd86c1022e00e40b9865d0556097405b82b50466301c62c8c73045e1e543be817d032e37bc5cc4c0781623c840e585cb108a3b7c91482e10f7600e432e82ab0ac21b04189826518722adc23981c702e6097404c864507d6013411180891876301c0188e7e980f065c0188c069877256c41788d6956f363c0e585cb108a3b7c91482e10f7600e432e82ab0ac21b041898265056a0f0c79080b1046630ec78d860f18ce3a6c84b804d045e3aa41118ab69e3730ec6c781cb0b96211476f922905c21eec01c865d05561584360831304ca3c840588227009a18dc6334c3b806e30e46c78f21039615842e588451dbe48a417087bb0d82045c01c81730cba0aac12e80b7056a08cc2f98c3b18ba08bc3ca877d02fa065c5c98def81de433c8ec9247080130ee01b8c3900723c840b987bb108a197415581cb0b963b7c91482e104ba02dc07085610d820c4c13282b508e60f0c0588233212e01340388227044602246f7819717ca30ec1174def92b617dc4ab4c3b806e1e5c3998ab717ce065c0064ab78f3a1f1455b4c399b1e072c2e588451dbe48a417087bb0072197415585610d820c4c1328f21016205cc61c8c3b07d6013403f93ba99a307d45744c398396172c4228edf245230e46c782e10f7600e432e82ab0ac21b0418982651e4202c40b9802d02f6) (ReplayFast.packedGroup 6 0x3a6a1e2c0b1048200e42e580bb027204ec2b7857104e2198c3098e9b047a3b3a120c0390b960f1412080bb027204ec2b785650ae209c44d7836b077e184c7188c66848300e41e289b5091a090433186e30db615b43738d450dda0dac763847b1d5112361e28d2b00720f144da843f18f63b1c23e8d44887f2b9c753847d1a790f1601c85cb0ace15a42b5855f135e238408d860112c2184c029804318cd090676782411d923f9c296846d0ad600e447085cb0ad2157c30986010235090676780390b96090494d85670ad215ac2af8ec10c2623844de85230c021b1476b4241807226d463d8125a66a3aaa058c5cb02e602c42b78571024a1834309822102660d92092c0b10ad600e42b88663024a04bc3e74125816215bc2b2856b08da0dac01c85710cc626d409282411bde4d049884241825e02c2092cf1d1e3e11f40978d60816300e40b980b1087e090431883c5017626d4092821d03ce079484b833b05c63ecc08d8561135e013c3748019116626ac04e83591ac1049601c8241078a26d405d843f024a198c31889c3016225840e2848d1fce215c7a38c9d1af611ec84b8f1e90af26d432389c10bba0da46f7847f08fa3c72246c36b00a631f464e847f18590f16318843f024a00e412089c305be02c40c885490b964a6c2b3855f135e26f408d82b50c02258402981c5037a2cf46038c9d19220ed44d988570ed61db4412885b102a148c3548c99138a123463e8615078a18b44df485782524a5458f4631848210fc09285cb0c62159c2af86130c0230e4318c43f024a090405885cb0c62215c2908e172799215e01c89b5138616e42d785cb006a2e2430686e90bb2215a318c039048226d421f8125138602c42e5860f12c218c42ec81c510af22cc4e0809d0c8e0662290c173043a1482318c039048202c405d913d135616e4156810b002a22042218003136a10fc09289c305be15242e5860f12c217640e281bd138201ec32393d70e7d16a60b9852185c6078a120c43f024a02c429086310072090405a843f024a02c42dd85af0b9605cc71387cf2536159c2af8b750b52014c10e8839968207922d4c5a9047620e2120c521087e049405880390b7616bc2e5824110ae198c2518b752536159c30686e9107335846b788391859215e290843f024a02c401c85bb0b5e172c0b986311c4e1f3c94d856715661ba42d4823d1ca23c7c64e8839838a0f2490046e9855a014c027821d002a3eca318c5b90b5e172c0b98630848302c41568521087e04942dc85cb013208ec12382410142042c00a86e90f9e397c306856714a222345248213156d1ba621f8125007216ec2d785cb0cc62dd494d85670c1a013c2d4cc73038a31349004521887e04940588039044a16a437482ad0f063ecc50a80150bb2226c53e865f088613fc290823b048e028452885671452013c01f8c748a430a5c44d82d70a9205cc290869110723dec094905f20ba00d4514897d101318240f345218e32226c16b85490b9608f43258a512536159c2af8a29009e29c401f8c2518de3f4c248852118e11ba621f8125016200e405a85d90cbe18cc3e745a98162089421f82d7024a00e42a485d90bb6197c3748a130b52202442b885b0eba1db46998a270ace389c5268609014225ec0e281289a671db416b85bb0a92049c01a803f113224dc0018015119a0a54874480985ae15242e5905b102a1b5c52686a7047a4a6c2b3855f06ce289c53786ad13f633241718613189a301a2d4c43f05ae049405885bb0a9216a427984f90a02298452688cd0a72159c1568a6f144e3ecc0018015113200fc40488150dae1a9c356823d13f6301c500c2e31991202601f88590e5600b403a46e985ae15244048649150e216c27f850309f61db445d8a07055a159c7d98a01002a013c443803f20be08ec63a443f816200e42a488e1087e1ba448185d90bb6240447484ff150d1f9e04f80ec8dd302c421f86e9007223842b1856901761f9c6ad46e9807223842a485d90bb6240447484ff150e240c2b486e90dce363a543c29710121924543443f816216e42d785cb02e634cc21f86318c1a183c2b08b89043a2d040f1443f80722384699890305b223f405885490b96389c94d85670abe23b431888fb087e0cf419d8fb3201e18a441088530daa1b5c356823d11ce31341718c069c4f198c6c7c0bb0f9d18c601c88e11a66240c16c88fd016215246c780b50176128c156855f11f618c466488e70d5a3c0c11e8f508c6323b421f89030b961a9c36286c10daa0c4c31888589b1f23f4476843f00722384699890305b202c42a485cb0f9e1914331865f0dae157c15788591b1e1b1436083130c63099410b863111b9363e2af8d5a9a6700e469988e09aab1b9c6ad40b1807202c42b185690176049447088d70fce05dc46d82f11ab5181e17881730c0e2bf611081e4824b15a42b6836b007202ec2b1846d0b7235544da89bd024a0cf41a18d8f0db61b7c57e86bb022e27146f7809d1166041c8b580d3134a26e4343867508be3d226f7cd61268235d26c7c5631ab7332408d4d55807234ce2b480bb0ac61f9c57e82e719912bf62b1811a8fcf1b6c36f87cf8f9e08ec9a447cf9aaa08f46bd41cb9ab608f46c041258ac6046c01c8569136a02ec2b1846d0ada05cc1738cc90db61b7c0f2805312c207146168c9d08fa))) (q (ReplayFast.packedGroup 6 0x19b409d8139016217cc01c8173138607844d785611fce15bc2b3811b0cc626d405d82b5091e191c21f89c107ee0da42ee81e7128225840cb81d1219e2e4a247cec9266a08bc755879507ee1df456d8c6883c300e409d89c3016217cc0b985f50bf626fc4b0822103ce079417782e30236157c7dd8663136a090c0f0933506b226ac2eb89c10c8e14b476441e19d561b2c21f852b1d5d04ee09c80b1007208f409d85290c6212bc24781e10cc6090c3588c6883c3123c31884af0a5204ec09c823b046e08f405885bb0b5e1524238856b1566128c2488eab03c23b22247c631095e14a409d8139047608dc11e80b10072152499d8663093e123c238856b1a7a350c0f0c3c7231628a40f088ec8dc7410c81e46318a5204ec09c823b016217cc01c856d0ad215c412280bb0d62308a294c13b027208ec01c85cb0a5215b42b185690ae20efc05d8d408a5304ec09c823b047a00e42e584af0a524a6c1df86630aca02ec99d4529807235049c88ec0895f04ec09c80390ade159c05d8663267504ee09c823b047a00e42e5813b0ac215b42b785670176198c0188d71078200b42138ca883c330a481e413b806202c42f9813b02e618c405885f30276091409c823b047a00e42e58663048607846b8424380724b0a09dc0b1038e04e411d823d0be600e42e5817303ce4804121897d0bea25e4257813b06d6198c37183d51e2e14a46b146e38072172c6498c2f0a530efc2b280ba827717cc90085cb253614a41ab83d50276128c649452982e617cc0f3856b11b6172c94d92010a520de443d90d7201e04ec2518f168a53324c63c84a5185512be0b980b10be6079c0e39201027208ec121897d0bea25e411b823d0072152435883c7095e157c2b5897711b60ed4094896d0eda216c8f986a90c2a25fa257c36b0cc631fa121c0b10072172c2b185690ae20efc1b580bb02761ac4257413b98560f546af4139816217cc01c85cb02e604e4121813b0ada158c2b48571048a0efc05d81e71d2e35440e381ca848704e405885f3007205cc121856d0ade159c3768663136a02ec0e3896103ce0fac1fb8edb1aa211fc77a4243827202c42f980390b9605cc1218563048a0efc0f38e97038e2582121c039135e04e405885f302e6270c2fa85fb137e258411081e703ca0cec17782e311c2013c08d855f1f76198c4da80bb0486209c6a88d4d1aae1b8c29486cb08f23bfa413c173016217cc01c896103ce16e404e88b3021601f400b89ab06b200b467342439d263a7423f8d3a827302c42f98039027200c437689af04860f344b08c5d0bf609144e146ed80723f9c2b6856f0ace3a6433189b501763a7423e8d3a848705cc2f981e7007226bc12283c7138617d44df822103ca0bbc171811b0abe3eec33189b501763534770847d0d963b742958ee4827302c42f9824302721ac462e81c7240231b41b5849f094231d4373c24718491ac62f981d1079a480209cc243016217cc0b98245027218c62af856b00a60f8e027821f107109160b9857100a6013c17893068273090c1b580b1007204e433182471dc20f1c50e847b01423bec476856508d9090e05885f3007215240b983c31fce15b42b785670272198c12282471df63a740e3802d0396079c01a804907ee3b8423d9039111a171447941cb92de028446d413b8272091c05885f3007216e42d781730276159c7f386631df63a7477a81c707c62e1c77081e70d6104ee09c8247016217cc01c81730276072c0278053043e079417182431872198a121c2470b963bd40f0c531077d072e01c85cb0ad6159433183bf1de904ee09c8247013202c42f980390b7616bc2e5813b0cc62dd424793a71d2e3b6c63781c707aa480209dc0b10be6172c74e8ef518ea071c94d920106d60f547704139816200e42e581e10cc6072c05d8139027615bc2b2827106d60efc1218c6d1db60f546374243945228744b5864d038e3a720e5c03903c2198c05885f302e634ec6ab81c70c621b2c32681cb12de079c12186e38b7216bc2e58b87254518c601c86631aae17cc0b98a5112fa079c84b8d4d08f2354c7f3846d145214a41e38d5083c3172c94d81e10c62090e1218d3a8c631a9c2af856b0ace172c94d80b10b7616bc2518ab3092218c43658a2914e21b8c74b81c712fa280408d46e3878e148c76e46319dc23bd477d83c70a46288a121c0311aa107860f0855f0b964a6c0188e5904863be21e2d307009d090e0bd939283c3157c01b8ea10ba605ec74f40b1807216ec2d785cb016200dc12083c52536159c2b4856b0abe18c404c84a31566124405a86e3047a3a6c74b8e931d321834309822103c2148c750811b022e2ca42d482ad01f6013c7f18be500c2065c4a583b5129107862e586130c1a0884121823d006e23ec5388a230c920f245378c5d0bb20ac40f089551696064c41346e381323b047558ec90dce3b5c2918a2307921b8a373c5cb1d9e184c3068221013200dc36286c105c616a418986e904ca03ec5f78197187518c61e2855f0ad615a42b385cb253602c41208039091a183430982210c6208ec11e933b1a82197c2478d43168209c401a86e30a46352c08d869f16511b8e47d819914e118c61e285690162090401c8d3b048e3a7401b85d30f7a3a7a1e2c0b104820f14246863126763a741238d3a8c6300e4679448da64e) (q (ReplayFast.packedGroup 6 0x23b41da857905b24cda0e5c1c1007215a42b3813b0a920b5c093876b0eda1f6c42d8815145228f41da843507b5070601c856b0ad2157c09d854914e223ec16c916c825f3f5401cc0b1007205cc097856d0ac615c41b5846d017607041e281cb12de0bc46ad86df048a079a0e5c12f0ada05cc058836b007215c405d856308da07041e28a1d11e606ec0218053091d070609785630ae20f8a097c13b016200e40b98663025e02ec0e08d2103a607840e58d2b078a425c63d81e683c3074c0e08039025e02ec33180b10b9605cc0dd81e11c72184c63d8fe70789078609d8173007204bc05d86630162070469081d3014207840e48f6318923f9c84b83c483a704ec05881730072198c0e08e11025e02ec690823903c2152452888f303a6090c71c81c90bf6312450e85611fce0fac5238e331c5a148c35b424383a606ec0b980390cc602c40e081e10b96090c30941d383a604ec0b98039025e02ec33180b1038234845288e11047215244b782b91c721b5c63d860910b638742b98a1d0eda0fdc62483c90a6238b21fbc7bb11e50ae64b781d30c4e04ec0b98039025e02ec33180b103823484479809b118207842dc85f303ce14a401690970676333c70e810b207201f45be41d3827605cc01c812f0176198c05881c11a4223cc5288e11047207842a48a4903a625bc15c85f30bea079c0168a1d006a01242e2888c857302c401c8663038205cc0f085cb1c721834121c3e9006238b20e9c5cb02e606ec2fb860f1c71070601c812f0176198c09d80b10a9205cc6958243006a425c1e28a5111e60b641fb811b024e1dac3c881c119920b8c4b782b9149217dc10681d2857316e401c866302e602c4695812f0176090c84b83c5027629443248a4d07ee046c0e08cc906760b8c4b782d90a9223cc01a81270ed21e2c2ec85d7129a281c14982090342000c005810b1181070609d8173016234ac01c812f0176198c1219097078a294416c854911e600d4093876d10b60fdc2b9811b07f60ae43248a4d02ca1c5c0f085cb0d4e1b0416286d5095e29242ec894d052614a44b781c1065e185c0f9898c8a5305cc57e44af806a05cc2fb896f0092079444682150b8a07d44c643f782e602c46958039025e02ec3318243212e0f141fb89f10ac228740f0813b0a6614c42578529047e0af4692452982e6382c70783c71c0d12be09d8173016234ac01c812f0176198c1219097078a294416c854911e600d4093876d10b614c41fb89f103c217cc40a82bd092300c470543f79a56090c097856100a600e405d82b902e602c43319097078a04ec5288649149a23cc0b282d90e2e00d40f085490b960b8c09c860d0bb225341498533024e0b243b682f7061e0cbc0f7898c857304ec05881731bd208fc688424383c200e409780bb00520fda120c23f1c1d04be0f080390cc604ec05881730ade0dac0978e071c3a08fc68b8243005230fa097c56508da15bc1b580390cc602c40b98241057204bc1e28a1d079204cc247cc4907ef04ec0588173183e08fc61e42b98b9615942b783bf0072198c09d80b102e6382c7168e2b047e18343098d1b0442090c1b242418aca11b42e5856f077e0dac01c8663027602c40b982411c1638b4714823f08f2346c50e824307aa0ae2120c56508da15bc1b580390cc602c40b983c707ee28720f0c0390cc604ec05881731bea380411f8d13025e02ea09dc0b10072172c0b9848f03c2090409d856f0aca15ac4d7836b077e37dc1e38dfa8277123c0f082410072270c05881730276198c4da80bb1c02344c365847d092238146fe85351bed04ee247855f0275124624781e1016200e40b9847108fe198c700448f816200e40b9856d0ac615a42b8836b08da26d405d83c507c71b6c6aa41e1816200e40b981e10cc626d41f1856f0aca0dac23683f7825e0f121f1c03903c226d433180b102e602ec24783e307ee3eec29583c487ef078424783e30d4e00e405d88e1136a198c4e180b102e626f42368573078a0fd41fb836903ce258424f809d1166045c05880390b7205cc8b58491134a0a2c15889c10c8e13ec3b08df104ea384224fcd1f0392307a248c0b1007216e40b981070216034c00b89b91102117c01e8c4487c700e405d89b50cc6270c058817307c611b42b98cc9078a0cec1fa84911a4a38fc23e8e36892300e405d88e1136a02c40b984911166027469086cb1a3d12462dc90cf02150f8e058817307c5123e01c81e1017626d433180b102e6046c1f1cfbb0a5a0f169138e191c6611fc68e41e18abe15ac09dc11b007215ac47085670abe270c2e5813b0be61804309413b807215ac4708567135e02c40b9813912c2014c2fd8043188d04e60b981e705c60f12058c03902e602c42f9813b091e07840e3896103ce04e42af85670ad60f8a09cc173016217cc09d8039091e07840e3896103ce00d44e185490cc626d41219097027226bc2b08fe70ade012441988e111020b7c08d82e303ca08541108981137e07d42e2413982e602c42f9813b0072123c0f081c712c2079c12189b5006a270c09c8549078617d44df822103ca0b2c17782e311c226a415e81270ed21db43e5885b23e6191c4e085d90bae25044d5835909f210f41c881970f65123e09d80b10be600e42e581730ada158c2b48245135e0efc1b581e712c2074415d41e18b76) (ReplayFast.packedGroup 6 0x1eba507c59d0c2e01ba502c17313ba3b3c1c080dd14ba0314707867514f6163c2378c07032e09d46c444b180060d041e5803905560a941588343116612c4005888113560254289834d140a175c4df4a058aea26cc45989a50b96189c10884391d9e26e4062862100aa017c489862f060640940a5434187960aac1588341140a22cc258800b1102115c4d54341855e3b7c15882ab055e283c71482a5134a10cc1e5845708aa22044df820f06822e8644089b3130201ac0c5805b17410d067e380550681283e00e8457004528161e585cb055e0a941588e8b17be3f1c772838308ae113c22a80690c3a1a6c87a83a3031a28141158e610ba2395a502c5cb077a283c0028a05110a22246bd81131cb20ed444a4a0f8b960ef445f8723117a044c458810d141e23226bdc6f50b960ef45028885111235ec458810d141f0ed4306804f141d3b961578edf8c72178a76ec8af000a21f2745c8b518f6001422b88829c530ac471481730d3e0aac5e880b90b7e16cc34f8039055e0ccc34d851f0c721c4c5839127094d38a628f82b10b7e16cc15286791c5138664ee914d11052f7e2e586390c412ef65eb8bdf047a2f2228fc5cb0c7218721e5c69f055e0a94158869b1d1638641e582af1c321a6c34f8e8b0a3e0ac445482ab12820a944a1803902e60a2c1a1834d0aea2ef42eb8ecf01ba254463784f71c1e03ac33a875912ba1dc42ce89070606051a767c5cb178b165430e4bbd8aea22a44a181730046251c5e88bbd0a0202642ca859701da25744838bc50eb20c1406092170ee201540a54e199d160aac15789410d3e0a941588e3b1c313a2e28f82ab055e250434f82a5056214242898023177938ee2248e378896178a718c4590c392f1643c801d129622a44a180d9120e01a4060805917392ef6454817301ba31bc5dbcbb7177a08f45e2451f8d36147a716c5cb0c39147e15782b11152147c70586a3054a1a7c1e5c3cb0b6638a62e590f50c7218842758fc7029a03621e5c94b086622a40b385cb12a215fc27b86390c42255c8738fc70e36115c227805510f2252410984ed103e20a43ef8745102610341e580768a3f1a8c15582af12820ac445482a512861a7c01c8173069a386434d851f070203744a88c6f1c1e19d44ae858f08de301c713c2751c3b36ec25c8dbe8a3f1a8c34f82af05620a9415589411c3200e41a685751152250c2e585970b2a162c483895d12aa0304181851f128e175c30e451f8e2a241c4a5800302ce0e0c2808007086e178c43c906b00aa052c3bb87710ef21f943da886915ae147c2064e1980720d3459293fd1152250c01c8173069a2c942cd859312ba036463489511c2f19d4707cdc31b2608f46f04e0b889a112443c8dfb800e251a6c7c94912ae21e42e580511276184402085f917312f8613b827317c135ee441889f112a08ac8de8884940b281422b888a9adf002445d4d6192d638ec5144ce7876a48f25e9c5cb0c1a25044ad894912ae24ec46b85f51f4e339a5d9c1731ac209d45d98bd29ac305cc5e4823b17592ece11d82751765356e4a5894706de25426aac0050016221a699c5950d8134ae16b812099e713f42808a06906b25044d588e1136a002c41a4ce781360662672cfc70c412f8e01b82bd17c531fe49e817712bd31f613982751a1d31ee4a1800b139531c62cb84e298df250c062895098db25b41b7897298d331a44ea80c1125531a606180c5122d311647488f706de23ba61fc09f013623ca61cc0631f8d30be2c985950c49301e6cd8da50972367a5c3c8a9031622ba41ac8b3106a26a25bec963008a238a59ec59701b213a215bc2b70b122cf23d9c2a10f652d2e01c850b0c720d3259ec2bd0e5f051c39786fa95fb160c2c48a6895cf192c14b868c95b705cc056825c956f0c3489a456b8ad6374a538c5d51ddd291e2ea8f2c94030c3c73a49bd8b961892426c03109a51bb6940861c89a7134c37680370baa4da475c46ed806e213426986ed0072482c298c39d0699134e26986ed0072141c298834d11f70e6c8f045318a6200bc67245318b2e16542ba8e9f006e01542ea8eb909ba0a1c6da8273122e278c8fa830b2489134e37680370072175475c84d3073a14c23b0c48b08d51bb63b086ed1d7200bc2168ce490af2fc40b98e031d3e352411d8037050e36d413980e3134a125445a484d8baa3ae2416c5cb104f036c2b980df0c4a1eee15187b386320a123c8c50522751dae4ea836f13951d861be8eb90ddb175401b46df842e07f236bc6b90c191ade286850708d519b601c837f06fa164c318c417069918061fc836a8ae7036c89b80de8ae317546e9456b8baa369229ac46b0b1611b2298c39b0699134e26983810b1a11ba295c0311b6912c60038005135617744a044afa02e05fa247c44700a10fde050809f11410fae226804e87c711ec2e5927e857329f4528864b138509160b98263055220b2121c44f1099078607e80b683a7145415687c8839703740b98a4d148623044e880c50961070610e8fb2827728ec1b78a12825f055408b806f022a14f418780b185ce0b2201cc03902e604bc2e5929b016204ec0158dfa827700a4097c5cb0072159c097813b0ad6014c94d80b102e63f7a09dc5cb007215ac2b485670abe04ec2a4813905c633242f9860d04e21a9c3608035038218540e588ef1206)))) (q (q (ReplayFast.packedGroup 6 0x58c25d83870196003c398875090e705940b4802f00562c14578807d025621cc4388000a20b00cc5a451018bda3e04312821b24c143e61a9835117f543b634984a6a1d70c3418b8114a1d31e2c18d8114a1bf095413250dd82e63e1286dc1a50309435e1aa8f849f5716fc7d550d3829a434c1328b2921b9434e0fc807f00cd434611d8efb08f63b82863c2cd04561ec43d582c0a17720cc0cb83c4a173145428885bf0b720da41ff50a7851e031407450a1841615742e0509b861e2d7a59dc2e11675425604d82d722e21d9c81e50938b1a111c1a6508f8a261a92841c5931661420628793e2a0fb0f9c8e6507186620cf40fe46a18d42127486f506d8b26414a82ec0632581415e11e81c520c13f1610b8fc503611cde14f82850662097a008c73700214156004827f0d09414e1b38369088e2aca827d2eb0171413608b8ce50235410619e834304bd40461c38197202140e6040804ea05b125c89d50258a1602da80fc08500d140761c0920b1649405e24b846aa013163421885bb0a8d3a2e2c08e8a974716045d14ff38ee2051a7f8c0d102bd3f9e11282a104c93f9604e855720fa40f22e0d05d007a17020f4c1e91fee078a7efc7010bda187a596c71705fa44aa2d2c057060e167c2d28b2c9fab005c0844161886e05823c6c64b0f193eee03091d89eff162402e8f7e9f6f0ab40d84fb58af60c143358fb18df6431c34741278aba0b7c0934d03813a155c09141a198fa06846814fad863a1c4a7bcc60d240e18427b0c50706993d7e17382649ea30d541a7929f01753d261aa83531e8f163c2a3474188861404003829501361d027a1c4ed209a01e279fc59b0b26036a790c2af04c93c6e04d809d136d3c5e27c83591f593c561d383689e07084c7bc45ad8b5a1dbc81e486f88ce21ba780c03f1fa53bfe34c834c9df3158c35c871324721baa77ac69d06993b969b983b09dbb0bf40a44ecf884e100a745c6690df538a632a86a49c4315b430290cf080d385e060828f01d52b9e27d8ae69adf117c2bb922e8ccb08cc34484710c9619941ac80a11ac5355615885171f113396188815e9883159c61cc44f06992c4e2298b12977b2b64177804e976f145c15886a4974719d437d41618afe05825cfc1670a06204a5bec679217d01e6222807895df2df45778eb503a231825bece21188207246fc4aef838e071464347e7852a1f9a502c447069a28141dd83ff090e183c2f48546953f142c1a64a05888e3eda3c6c2970d21030e06180ea89ab1354237478b85c20c3c13243cb8c6640ba1a0c44d126d002615782ab054a0ac434f83cb00120d042d985b10b1a166c2cc8593174211bc3c58a05116a31ec2eb878c940b1a1c5028c69114a031c4624a0582e6281454f80051166234470b88c4953f05cc44f88911c2e2202502c003007205cc1a18c39012a10ac50281970316364c4d18675132128160b98c071b0a365c6d1823d13711e3600185cb068622d4002888322f202523c5c3410d3e0a9400485990b261a1c1588ba10b36172c15782ab0f1600740118c3921711e2e0b9878b0c5e2ef454f8bb88f1705cc45a89a518d22eda351c51308920d3221cce3706990d060048039055e1a8c71d834c841f35546b7886c834309dc7d8419f8b961c3430e400980120d041e5869f007205cc15782ab054a0ac414583430d461a6c1a6820f1742067c21c85d70046025c31788b5134a272c5e88501013202d4076811f0ebe2df43c6817704120682317caef21d62f1a21cc3410d4600e41a685cb06760ccc30e858f0b3a33920cfc00907961a7c0b982af05560a94158828b140a26944e78bbd0046175c4ee82110872067c3c588230c5d2816107834100721a8c1a6869b00120abc15282b106760d0c1998b9f0046175c01c834d1746172c5024ce58e0e3f925d1c5cb1c512e8606c859701b92e7e04a8bd717c22ee40ad80d8841f0d0401c86a3069a1a6c00483cb0d3e05cc15782ab054a0ac400e820f17ae2ef44d28ba117c23f1c9e98bb8841f0d0401c86a3069a083c5c3c15500d12bbe5f0827b17ed083e1e582a51f8e2bbc15283cb1f8e12c415882af033a0074004869f02e60aac145833b068610ec3fb85d7041e26944c1805b17522e7c11e8ba2841f083c0b98ba103162f444c380990a0203b43a0875f006a1e340f18c7f034112c64e7818b131506765c388b480130d041e5803905621a8c1a6819d096221b400488bb0bae33942e580691c53167430e4ce58b963392258c34100721a8c1a6819d09620f2c34f85cb054a0ac46aa869b0bae2f14002888302e60e0406e8891018a383c33a889f0b1e16742378069180e3f1c0c58edc9af7136c1c04a0f859a3de20cec3430682000c04a819d02aa189c2e5833b0666281630e8707123f163c7f247a790d21de48fa419d8aea0d0c1a08003012a015425883cb0d3e00e40b982a505620a2c19d891f116a22fc4658a0f11a21c541828155114a058c31986f303ca233c45582d902ee08243d387af0f163e8c3b8819d0dfe09ec0a5491f8d360d0c1a08003012a12c41e5869f055e0a941588167001628142eb8c7b123e03140608a0b0b2e247248fca0f14320c1438a837d0aea247c03789870b2e056c2c8818b141611bc603491f80aa00e40b9828b06760d0c02f8633123e1bcc0f2814b142a25a43b882d90412) (q (ReplayFast.packedGroup 6 0x13cc5778972a13315642ad8902a0db24845158949135e25ac0b18afd06160a4c1048b36a06728a44b590a111d93fde38d871914e90606319818096af05940cc8a51142a28f45148b5715011c2e18e830f0d85060636c85e90c1a197434e8181213241b49db90330e160aac2f1844f069a267c47f8ff8933f1b142c786c28e171a7436c85e90c1a0ba415585f30c8a1c742e78ff71f3a026401a80491712012c38586c311fe267c0cc88dd10e223bc85d88fc933f28f453b889b133e42ee02d914ca13300e48ab506d888e424c592874aa0bb0c3414248ff861e0ce20a0c141096631a406388b4860f241446e830711dd21262dc85bf07fd1ede2c493970df11b3e38a85498b122d221f9c16909e61eda0c0c34f06a20d4c9db903305d21b6432e82ab0bd217cc32286a720ba18341f988492176060484c906d0d3a178c0ec826507620ffc1bd81ff000615242d7856f1ff248248ef809900aa2274367882f10b223fc53cc8250c55227653c8f4311390606174871d030241b285dc31d0671426688381d724ca46dc189831f022941b619a8313063e078c025811490930d3c1a985e90db21b0c3a582c70ac207641ff43f38db219749db82ab20660ba482e85e90c1a113c1f98848a0bb17a436c822116524df4132505b8ac2162c1a6503580de01a410c878aa06717a436c8ac8a01f12f413d89d49ff7145c85880df0b220d327fbcff704b93fbe92d85031fdb40cc0744ccda7a240d491c4c13a13208ba0e4cc13039233327bfc23d21323d6a60fcb05047e08f460f4e338cf646ea012d00f219e0eac91d9111035601240128a8985522a226cacd9506a600c46ce4b1fa32a3fbc58f4ddb844248da588c1ab07562c426e4c12b00991b6e36c86db08050e861cb83a09b231b643074d898636466a684ce33047e383263fcd0918fe343a685cd0b1a1a372423d8dda9a172b44685847f1b8d34066c88d89047e3402683c8650ffe1312568c47d08f2341a1ebc55307ad2b36030815e95972b2c56682d515a12b2e16e82d915953d562d885b922951ede22187b69e2f0dbc02c8cf498ff12e468547e78fce3fb482d4adf85ae3d521ebc43d07ad2aa632680a1105d2a9e2c08c7e954b2aa455285550aae2a9a552caa9154a157456f4aa98aa615642ad8aa8953b058c0b3811915390f5e1ac83d69d930b1436149c786a20d4c0308430936307ec03749ad82d2204a48ac9ad136e26c44e3891509f210f42a983ec98eb19542b484a68adb15b463a4e878b1a189259ec35506a22cf268ec23b048e370263fc7151fa1195e176865698eb18141fe4c4982c62d22621c307130130a663f8177121625fc4b68307860e3dfa5bcc36902e6002c85d8a0696ef026c04e89b496cb31f46824b63850e286450389ab139622ec505809f018a19d46874b57886e1c542c2843e8fcf13f43f34b51840600148944b4f86b2154c2964b49887a154c78b4b378e2a443221fc55309f220343ed8818824b10fc0928ec89643354c6ab84791a992c6668e8d77047a354a586c17707892c16624933f18e92bc66318c91038e310a572c3590b021c54182867516ee3f42547c7150b0219d47e846038ada180c3784a858d7a471232bc2ab0cae097a439c30b0df51f4661481268eff141c284924c8eab16cc2df84e48ea711441a647518baa00dc2e7474b8bd250222e0c20b0b8114b627e925889af112422b806888d31b243f7879b0bda1c040bd86c30a360ad47fd846287430dfc67b837c801f135c1d08b51001a2d74905800f08d23a1c29692a1069914b60068b5d09ae003c2968468801f1d4c1c1874b169e1d44572816702d211c4007475387422d4426b837e8ea30e845a884d725211d2e26b83a121862d4226bc3a116a200345ae84d70ea51cd626580f701b91cc607780d8819714dc26a40c98a220d32006c731001a2d3c1cb800d169e0da40648b192206032a318c4290c61032e238816702c6032a1ccc39920da0df2065c7d1019503260068b4f2186032426e84cf001a2d3c1a7814d160a009c017800115e22d5c2e5803916f10326064800d169e059c0b188a51f0d03260068b4f218600345a78b49069e058c27080d501a62d940648275122e0002064c00d169e0d3c01b8000814b15bc1a6400d966e0294572875116c61cd4590816702d2065c00687330efe05f411980c90e9611c42e9939516c91cd62ea87348ea3029457280c902ce05a423c874b16422aec5a88387001f46d4007474b82ce05a40cb800d0e661efc1af8383070e2a3a064c0c916320e845a884e10ea51d26226905c814b0294398cb510743175459b40a58106032458c83a120322c3423d80a50e961f0c89643a18e62032458c84b307422c3423d919301490e8604180ef01b203bc1d081eb003e008c03081ad035e49c40a78a848e632aec59080c91632020c5b18479252212cc23091d50fd20e0c3a3877d014a2c3407780d9003e008c0c881ad03d605f40308233179e49c2064c0c91642059c0b18731161a02943a48fa11576488c5a8473181922c843aa8ae50e621cd655d8b508193059c0b180c915ca1cd45a884bb0ea2032a39ac0c915ca1cd43a8c7510e8e0294586875590e62cdc8828b568e6b059c0b180cb01924bdc57240a588f60292064c16702d2058c59b8197001a1cd43aa80c904e62d22398c16702d2) (ReplayFast.packedGroup 6 0x429c45240bd926a11c4495865d1266191c33480bd060e2adc06f43079e0a3a341438de104e6245a05ec0db114a0a1c6348de0801f11c4235892b09e224e438a858104e21a9c35e8a9705fe003c49986691d16218c43288691ef61fd4394875d15ce244c05e80db114a0a1c6349275053a377423e80e8817b0bb4238803902e609141548099015a097c46986450db205941688557102604a42428433006a0f441ab84071241003e49c86bd152e0bfc238846b0e2a24ac13881730012195c48982cd060e19d448b8287050a15cc06d8331066a243c5db86450db2079448581b3001e02f4077859f1d3237f411d8d428b3f12e42cf40bd806e00240b981b121c6241c04c8177017a2f2a2cfc4712522433c0778ea308f634fa183c1730cae244c35e8a9708e211ac4958271060e037c48b822b1b863bf463484bb114a3bbc292d2911aa90c1e35389391256160435e8a9705fe1bec43484f10e2a09c414380db0a2e201c41642718d4e199c3438681001209c4183859f125624e42c087150f9a249c27885250d7a2a5c17f86fb10d21a64403c58d0072424c1a68921086611342a989ad10e9149627889390b02172c35386c7125e0c342a5845f0506149405f922d100d1f362cf89391256160418382710d02002434386670072172c32a850f0f9a1b1c237830d09560a0c08b80af01b51f3628786550e2a05cc32b891300721a9c35e858d21262a5c351834d12420d9c17f82cd0896113456786fb126221d404c886310d6084c0b48f7b2116417c14a88d3015e22922cfc30704e21a0400486870cce00e43538867062a0a0c05f80db0a2e30a43e6859f0b1a424c351834d0896341c3978a549a0f036c00486552146178c73582171f65167e33386870d020024138830710ce0c5414180db0a2e30a43e680bf00721a9c23781170e5e167a614c315050602fc01c85cb0d4e10cc1a6858d0d8e0b9c0c183710e5e29ec222889e8f9b1a1c340800910ce0c5414180bf02c609c433385cb0d4e1f3436382e706e21cbc5348a7314f62dbe278854b0e3635ba3e6c6810d0e002443383150506036c28b80bf15fa058c18382710cce00e435386bd0b1a424c1a6844b0e5e1f3453489ff14f6154c27882fd0e362dba433c3070d0209c400486870072172c4338331067a0b9c14186c701b6163428b83850699219e13888670d012d5e278911714152c362ab855311d9219e01c8fdf0d26168631986f28b3f295432a80af09550c1e340827100121a1c2e583070d8e0b9c31283711f010c1e34385cb060e0fb618a8624864b260449e85a1042208244cc860712bd0c1e13886bd02e61a0432b80090d0e199c3538283017e0fb41928afd060e440c2cf45a1930a0f9449e459f8cce05cc4ff8a41138a24144ae82f31f02181c1b8897f134601bc614805d0366331a183c32504e21a0434386a7060e2414179859e860f2bf43438009050602fc3338039061621cc4338869104a1de40a5805524c60c1c17982651fce07fc11186930de617cc315889700b228e2192c1730d0209c432b80090d0e199c3538a97125624e4469891305fe160417986fb04ca3e8c19289070b3f3f9c7c0432583fe1c5417f83e502d20c9443a822712610fb613886bd069109c634080090d0e199c01c85cb0d4e1b0c360830d050602fc06d851704e2424c586811116ae0fb42cf85a1142a299449a8a3d09e60dbc68388728b3f234c47b83ed188a23a443984f31a0d0fb62cf83ec8b432c3401c85cb0d821a0434380090d860c3414180db0a2e09c484986670d4e15745ab8e3907db16842c0858507da282a71cc6810b961b0c3608687061a002414180db0a2e09c401c909316ae15740b28b0d0e2a02fc33386a71c72440e185887310d21de40a58055220138e649589250f6a24725abc0392126175c7c04b0d8b961b04340868700121b0c186828301b6145c13880bf0cce29a449c8a810b06058c58647b589e60dbc21b87b4961b1c5c01c9093148214f40888b27069a241450c84330aba13cc1b787b5a7561ed23e6c92114561cbe57e830b0e5d17ee2fc85fb14ed09060b987cf1a3e090471c4613889a00821f6ca33124a290427983ec84e3172c360854304e10e1631c911484e31a9c34085cb0d861a1c1868009050602fc1c287cd01b64e3c00485cb0d861b04138851700722c348368613067a445431c85d7069a281c4b48a151356163417288e90142010c2fd864d16ad184e00482650c76184a836c17325cd2c3601c84a709560d9c1d18ab30bae16340cf46138a2e002401c817304be099429e81110c260d3405d85e3075a438a3e6c92115fa440a309c173208206b4871811101750e161c183670b961a0400486c30d821a1c18682710c260a0c06d85170cce00e435387cd0d26441413285c71676445416580530bb218e41c2906d165e10f41ac9099094e249c1f68a548f9b0e0c1b386810012172c36186c10d0e0c34138828301b6145c01c86a7271e44141328b3b059644542ec863920da0d345978575094e445c2e385170072129c21e90990176438c001808307221f34586871510192c360b9895d14aa25fc58689c4a22f13e42798a42a22b00e47ef8f8103fa1634886c41b0699441631d85e3042e3f7a138c2e3022209c40ec8138a20728ac18590bb95ae21a43bc8146870b0e0c1bf8173070a))) (q (q (ReplayFast.packedGroup 6 0x25fa269c9fb036626721f2c27101be036c1518285066a0bdc82e8573017e02f40078afd02c605cc5db87370f2a134c0d886fb0e2a19a44fd899d07ca256237dc16313fe268c53f895d0e320f961018ff307c9134e05e827101b62edc06f81730e6e1e541518285066200e42e5905d0d861bcc36384d3064a39ac37d87ff0972201e403823b047a35a2403d3831a311bee73580db01ee1bec59747ff82e62c64684817304762c623cac9c50cd2270237dc0db151611ac95f8af7074a0fbe1f78366864b02f42e88325017a003c13880390df60a1c3ca837f07021f343d286a30a4a10740a08dbd006236a23e6c6690cde278a3d2ca7f0cea277a3cac2871b761e5425e814113c63ba4334846b13be2a245db8b3921611bee19280bd04e2172c0b9857301be036c151905d050a1b0c3638331066a134c74a8e090df6268c334899d176e1b6477581e5038e257a37dce571d2a172c0fa8ce90c4a109c214c0311dcd0c9605e82710b960c94214857301be036c4c882a320ba1b0c36389f509a63a540d986fb12e510a65348039050e2754335879514c20dfc1c084290d451e566dd827b1cad1cbe1bf85130f9914ae04c86450caa19640578a65137223dc14682d90f4a47ca1e8d12519a90c962e880bc84d70a9c83640bd801e2bf413886a7017a398419280df1b8631a41e880c704d62314534887310ca1ca4295880714e114ae27785170d1e29821e8c0bd04e20c9406f8dc3001e27540a091271dfa12ec777837f0a2a201a192c271017a172c14380db0546417436380db09a60a5e77782698baa398205ec00f04e202f414b83250b3e11ac57e86a7050e09a44f189d113aa050443988690ef247d41e884bb08be2764269802d1d710f460168eca864b003c57e86a704e202f413380df064a031c534887310d21de41398037005a47d2192c46b07a21a9c184872f0a8a29a452a845f14e50a5e13880bd001e0a5c13380df0b961b1c08a8545064a27d40638308864b08ac18480c1018e23144dc80ad21620912184c52b1bb10a5e14b85cb0d861b2436380bd04e205cc18483250ffe38bc431822d0f2a203c4338f410db23d1482b9119192a180478c486782e64b447174863861209c43ff8e8302e638bc05e85cb0d8e08cc11d823d1ae63d1421187cd0baa3ca23ffc031052d134e1bf85150f990c962358e890baa3cb41bf839d0f990c262e585450d8d0a5e2e586c704e2134c2a28ec2817b003c57e82710b961a9c05e83090d860a5c06f89e313aa2724185887310c621a44358fa30f561de43ff81411512269416682c313921ffc0a08a89134a0b34185871502c647d402a886705160ab47e3908b03e20c92433d113105b02bc08a47ff856e36d214bc5cb06121b1c28d86c3017a11c400782710d4e0a1c05f857301b60a8c28882851c520bdc57e816302e61cbc0a38a69134627fc53f87730eea1dc438c84f50f561ca43ff84c308c61fcc3cf822d059a0a5c3d782c30d1a07bc11e8df2861309c4184859f8b3e037a184c0bd001e2bf413881730d4e0a1c4f189d510e621a43bc826902822a244d291f5005a134c7018ec3047615146a48307815e045a134c2870e5e278a05ec00f04e2099c18180df017a29a40638da504d20c2415a8a6908e22bf40a391270ee61dd46ee88530e5220b432288670caa0c1c53f48678b961a9c3608a81022247cc482482d82e6364c2e58de11c1e3dac7bf851b26110c262e581730d8627fc11583091389196e0598262817b2bf4353887310c63dec05e872e860f13d434640bd88e205cc06080c704e623146f98a89137208ec11e823703423a3424b84a5015e4e8473688f72056156c81e400f84e205cc353892b1272003c49380bd050e245c1828675174621943ae865b105a0c1c4528c6909ee0a3c85380eb1b4a364c04c81970476241c48982a7090b0b8412e430784e224e40078927017a196c416892b0d4e0a1c48b8305174621ac33a87150b9605cc2888a8912260a344338273090a00dc6f98b471cf208f411b87cd060e422c360874b03fe06f417390e490cf0a1c48b828d02e62c6c6d28d93046e422c6da81ef037a064c487890b120e0ab484d448592560a1c48b867502e609cc25d8df3090a08ec11e81a1092e0c1a416c92b050e245c33a8dc31d3e31a44528511100e3bbc25d8485234600c477b48078072482c1c0834d109a107477b465b92561a9c49c8271017a0a1c48b8305174621ac33a800f124e1c542e581730d862a5c32d8c69114a2a2448982cd051a08ac5b68e611d3e384c84581ff037a064c48589070c0e3edc00a8931042621d23e6c0391cf5196e54b8287122e05cc6e1822b12260c2632d82630166045205ec00f124e24e438a892b0b0209c42e586a7017e15cc06f80db121e099c15185110612417436186c7152e38a428d89330cd213d4745886510d61ca43ff84c3017a3a7c0d9890b0df7181c30f40bd82e6118c3f9879f045a0a5c166868d166608f48458df303de380a007c939125609c42e5847108d602f400786c7125e117c24282870b3f42d482e44859256037c48b86751dfa0f4674482731bb902f649c892b04e2172c35386c3126a02f4004905d01be245c18286751746218c43288530eba0f44322864d20da244a1e8d05d122e24d4278847102e60c1c33182e123e609744698099015a) (ReplayFast.packedGroup 6 0x3f417e486b98fe091423d823b1369219e2888369151617547968f111d723bbc019885d80623ca2421c66101fa0912407cc07101e39e425d8e888df71bec007480f897a1304739470384ea09ec70e46738276003c01c85150ce50e764268cfa8397301c71383088277003c01c813b06fe0e7480e413b801e0c9429380bd0282037c4078843101e1c0c0e585df001e0c9429380bd0282037c433885d0276366a433c7030396177c0078325017a050406f813b1b75217613a8dd30277185409d48438cde15aa407c325116a1c0c4ef80bd0396272c2f285df0322003c0a080df101e18544e7480f82e60dbc6dd8d8b158a2b0c39646fb807219ca0e5c703001e0c9429380bd0282037c01c86a7065e1bec35c86bf0b1e0d34277850d1e2a0ebc0e588b513be27444f089c9053a0b4c2aa8e6883971974603872f0c5e1c1c4078a4d0396294433781970c92374c55f8dca901f1cbc6dc847904ea372a383cdc104ea378237dc0bd064a0504007852701be0cbc60387030072172c0b98707146e0f041df850d1e2a0ebc30d83c30df61cbc317884308be23245378995051e19bc0c58dc3101e364a421ca4d039623043378291032e370c407cfef2632372a37dcc0702e6245c4ec89d10df6117c1198d8d1b9e371c8088bc08e0f301c01c81730612387413a891713b21c1c592861b0b321854218850d075e178403386fb054e088c0d8472f9bba09d46df4707980e00e40b98917139e1c1c1a6850d1e2a0ebc4e886fb08be08cc6c68dd71b9e371c5e083b520211c0e00783250a4e02f40a080df007214ac339c707069914ae00481730a26143c78a869d06fe11ac8278c7f04c6342c4da8d1d1a01149e01c87031dfe1a12197c46f0d6e2cba0a0c14118d22292192c00f064a0a8c06d8526864b003c18c803905060a1406d87030cf60d34183c51501f10bf60e985e4817b003c05e82d981be0c6406d82a303e31c0414241bd8bca11542f040bd801e1c0405e40e9810a019a05ec0e9017a27d44958163001e05cc353828713aa07c4530811d0d72299416c82fd045626e418381150a8a0bac56d825d04be231409580b30c8a0a3c5218181061215540f38275165a25cc0de8d84860f00dc13a8db485fb1a9c05e81f114c2003c08e86b905b2370c2e98d9685b327d453282d3050e275449580c1118a2edc28b90b10c8a026416c852b1486198c2aa88b90da61b8c47b42d992560a1c4ea80c1118a27d411589b9117204520f8c0e9017a003c16c81f104e31ae408e41f18d120a1c4ea89f514ca09c44dc865f045619240f842718d1209c216cc68901d202f4007811d0d720bf41388a650d120b644dc42fd850e27544fa822b137209c608a820382e60bac12e901504bd03a649580bd13ea0bf40b1800f051600245308271118a0c1c4dc829f054e31a44a8820301d20b3c169897314ca084630385e08407080c10889910c2e2972074c5030e3205cc197908b2062210c074809924aa098a183c00f0a4e08cc13888c50012298405e89f5001e2754634822b023a1ae453282d98cbe470a138c00914c202f44fa800f05460aa44ea8685137208ac08e86b914ca197c3248dc103e3397c13d8f04817b003c35d8a65017a07c43398c69118a09c400482a9064909c605e800f0d7629940f8867318d2231432286bf20da26e43268a43060e444a0f8c72f017a24ac00783130d7e29642be86bb14ca153c353827114c2002414189d518d20c0c462880f13720b6414681f0901f0b8456d811684e31cbc05e892b001e0c4c35f8a590afa1aec532854f0d4e149c4ea8c6906060a44462880f03e20b2c16c82df13722b6c47b41f18e2e058c369885110ba1dc4845814903fe01540f88270901f1c5c0b182a9055a26e44a882d90da6214442e877121160524101820900aa264493389728e5f02f400783130d7e296435d8a650a9e1a9c397880f14c2218c4ea926905062cec14582a31372231416c85032139218e01b826704e609ec3428e9e901f00dc004828313aa31a413988c51d3a145c8588117100b22e405786628e5f00dc05e800f06261aec53280390ce62754634827304f6231474f82c50d0a1c0c00485171aaa09941a68643875a06b432185e28ce70a1c934867b16760c965308649137102f600786bf0d76299423782b502e61a9c1928daf1b52361c08b86730c8a02f2339c1731b6619cc4ea82870cf6335a339cda9006e099c13a8db6864b24ac00786bf14b21aec532852713aa0c0c2be854f0d4e0c92293c701050d0c960a38773100a00c4293427184ca41c44c840bd847a3d6c4dc879d20da3da400484610c8e2982007c271017a0c940078a69050e19cc4ea400f801e0c94534830b15fa1a9c05f90ba864b02f419285d3006d19a64d18669133919c64ff866913f514969f287ae87cb12e425e8dac864b0c9405e827107ca203c33882870f9a1e9400485cb02e6278c13a82770a4a271483686570cb21b04235872f180d14960b98d850b9608cc11d823d0342368c80b8aab180e149439790c3017231d4360480f817a09c41f282870f9a1e9419285cb02e61b0c32b880f13c627fc11589c4901f19c405e46fb850e27444d28141116a02e404f8c7e87cb003c57e82710b9605cc35380bf0ae6037c06d82a320ba0a1436182f706620cd41f286d903ca42ec4ff89a30366)) (q (ReplayFast.packedGroup 6 0x3fdc007831f0eda092419d8343086600e42e586a707860f6c39281bb041601041ee80510c222164379872b0bf601dc7ff8c6718b201540fa81fd13311c961e1833b068600e40b986d71ffe17d42f981e50de625f236bc33b0686172c0b9897914da1b5c0f243dd878600e42e581730376010402886110de617ec7ff8c67188e29dc0e185590da90f6e1e18169241610cc01c85cb02e6146c2bb854d08de481440687db07b606ec02080510c222bbc37987250bf60d5c1ee43db807205cc1ed85f303ca1bcc3d1c9790bea25f21edc54d0b7e10cc01c85cd1ffe25e40f4803507ba0f6c1ab83b5094e28e4524844906b22842106c0bd001e0c7c2d9876d04920cec1a185bf086617342e581730d4e224444b820d10f607940f485f31712183444486b9112a15dc2a687a3105218a23d1c00911323fdc2198b9f10da196e15681bc841b002444c8897067610cc01c85cb0376083432d889b0de617cc308862d088e113c40f86211116221c3ef8fc700aa058232dc1730bee0b748b4882110a61b4440a86490c8e21c4440865b11191db622c8c7e849302f419d920b0b960924225845108aa185c31a8529077a01441b3806b224e15ac3b68973144228cc4c8804100b60aec60d476d8b960ef43b6896912da257c636805b25251db61b385cb077a05cc57787250a5e0dbc50d472580820aec4d6456b82e6224443d888b110e0afe1b78aee8493191405e800905160cec1a1843302e615ac36c81e50492224444b889910f613d410682be869703140e542bf86961a42124c173017a0cec1a1856b0db2079435c846f001e22c40048ff70c8a0a2c2df86a70bc2177c15082ad054e0e8c15f938d01321c9452e89f512e6275412489b88e4b13d4348883f1082209481884ed13ba429c46542bf9fee277c53a89fb12f62704124c2cf042605a417c822b0e761ec441287a30f563ffc12481c7057d15ae05e80090cbe0a9c0de44b98fbe05820dfc8710fa2226a05ec00f0652191418f863918fe0a1490585cb02e61a9c89381bf088e113c12186210bc6085c0d8826516522cd40fe801f05961b740878055029a15ac40780bd21621c0c04c87a0837f003c194831f0c7231fc2e58173037e0b0413286dd05de183402781e68583085410e8e3b17bd06fe9b29127001e0ca418f863918fe1a9c02881bf021e043459a86390b9618441948645063e31fc142920b086600e40b981ff067a021c8ec80dd0da62b6c25c907524d6026405782c102d21db43928aef00820aec2ea8c588973116c1d690e3013202bc25c82c19106220444282cd058112e62e58611241610cc0b9816917821db4392804109722bc41da8a588e4b1c944b9476d939a28944f58b6d135d1c964bc897712d625bc38d854d0e4912e60b98aef15e2102c60e84b9183106fe00783290c8a0c7c62481be8da718e42f085df042e11245ef43298c7216fc2e586a521ce178416c84490647085c31041bf80a618e42e58611224e003c63f920b086605cc353856b158a06fc16188ed10e2236c7b188a285871f448f9837910b242ac44b41bf8c7216fc35381ff06460ca41328b2905b20bd44fe86a50cb22a94369885110b2216c3d488250eda0b0c64c812706f206fc43d4c9991fa13b44384c7f8b961134206805f0c41312645886b9023530a631c85bf0b9605cc5db90e70bc21124603cfc50c412b162e5861102e629dc44d8a29158a25f2451caef008226b23d0c8e302762782160c2f9114608ac3d087a9058127f64fe89eb11ce45bc4b34bcb938626bc4b0916f11c12f064e78a3913de26cc5b6c71b16670be48634ac5808217e457789ad993e12e464c440d8b9611341928620879b1cac3f2882500ee10341e68ffe91a709bc915487588e6153486246e38836172c03584590c41021e20d81f9010e01aa339ceef09763bf22b5ca5d1122299427688f71042214c8f942d98c7205cc2f085df075a06c205ec645059605cc2f181b10006007c858809904b202f409d8a771e86226a09dd1f30aba1b8a05ec8e711c2238c622822b1ddd003e00780bd027616fc905867305b226b40048ac5050e1a942b581411aaa42c40018b2d075a178c00a81ad10ea0c7430d8b3890eb026421985cb02e61a9c3848bdf04ca111c16586dd04b2183433180af009e079c5998875126a234c850890a9667058c2c180c713ba272c4e689e109e62cca5a3c983018e243a59cc173042e06c480f81fc9667156438d85f5229e1b52597cb2f121e016c43a4b2f80ba016443e4b2d88b24192555c45908aa00824d6c00f0e022cb455582d90ce604ec90585bf017a0a1c0a081bd055a3e24001801b002a26b406389cb1106177c2258f17139d26b64d689171266247414885df0866112c492836f20052cb609d800f09ae2adc30b85de9637250c0638906958b1c040074abf9b6a36940fa8cc0956f019c226806e955704ec00782d90ce6482c380856a85b30b640074a818aa2153447649ad89ea13cc509486b8e2e27044da89131356191c62447bb8aaa156450e4673801e199c33980df0f76036a339d1270ce51bee2e5844708961832339c6670276482c43580bc864b08640fe413b817a0c9406f813b0ce60dfc37d851715161a1440785d310cd21ce545886b8ba6203a433c5170d0a2a2c1bf880f0a220da40b988671b86364c6ee8dcb10d6) (ReplayFast.packedGroup 6 0x24926832e8963374c707881a865f002419d834300ee003c01c81730d4e07942ff8b9722fa12c42ce86170c2a0cbc1a682a1054e176c27780dd23b2449c087810d07b64cbc03586f315221a8437381670b462f045cc45a393be27644e687190b46273a5e0c381101e05cc38180c51ba6364c6e1885916c91b9e06e8381118a22ec45f88b5114e0dbc4318dac8963216c007432f80ee00245cb85e5065e45f42ff833b001e00e4353859d0c2e18541a6838109de1434834810f07b64cbc37983fd0cc20a7c06e86e709622e7e462819d101d12c61c0816709622e665308a5914662e6451044b182ce203c258834b13be27644e68b998e32168a373c0dd0dcd2e5e2ff833b001e00e45cb86f307b52e5e2ff800f1732216c00482a70cc201dc00780390b3a0d3442ac50d0bbd1b9e454894312a231bc0e545ff8676002403b800f007217fc42a829f0dce166c1a68b9f0e422e5c3794b9f8dce17fc30a8b99801217822fbc8cb115617dc4674b9791da19825b6c031172d2c56476834c960b172c2c8859d0d8d2bc6004828b11e62944526855d0c924272566c3f7187e2302373c00922fa01dc01c800f00122154566834d265e0a7c05a85ff02e60cec1a181e506661a9c143814d03fa26f4624865f0bca0ebc1d38095214a0ff41bc86e717952b362ce81510d020a1a42ac3430666003c2e588450bfe0024159817306760d0c0f2807700720d3442a932f159a2bc42868023012e014c1fe849b16ea098a578c0dd0666003c0af8acd00be21542ff800905661a142e58173016e098c32e8c490c492b36007833310aa4cbc1c0912701ba057c03b8039069a00242ff817306760d0c0f2804d003a01ac2018379135a143405b836b0d0a178430b87a5186e30c464d8b9b19024c4c64549ad8012179242ac07700720d342ff800910aa23b405b48558bfe05cc03b8039069a0024159826310aa1974476c50d0bc921560b985ff00120374199800f02be018400e833b06860794026806500ee00e41a6868518921e9442a840706f2316c61b8c311736038c0ce4855801241a22ffc333001e0a8406e88ed0bfe166c56645ff8686003c19985cb0bfe21160aa81fd233117fe1c0817306760d0c0f2800f00ee0a9c05a88ed135a014c1e182a101ba00243428191066600e41a6815f09de449c997807d07fa3c541d38b750bbe2d3431385ff158a21142e88806908b0a843ff89fd10aa211401b49fd9a3a341242ac2a1201e09ec42a8e988fff05cc68087ff1bd2403c70647ff82e634043ff89fd201e3442562c9b9134a29de381880e93fb05cc6848d01047e403c6f845ff82e6215c2ff80311c5d17fe4fe8241038e17fa4fec38112c2206c0e38f2e90ab0a9c15080090516277c4b189a511c6278432481c710a926b61a181af012d23b615380b5054203740048685032205cc19d834303ca0ccc03b800f009a26b42cd815f13fa0de447687a518ee312c62d8c37186209cc56149fd80723b3a4d6c17306760d0c0f2804d00ee00e44d6932f080526b61c0817306760d0c0f2804d00121a14007837911da1e9462d85d5191523b60b986a718922f2c32f86e7983e2c143738c3c80ef23b422580770a3d23b603b8821001d0afe15f88be9163172c5af821d0d860bc413247a382e60cc49b643798f460de44b5449f82e6127c61148a38b964f1a42dc5cb021e043436348218b96187c30e841b063611240fe82170bc51f36224844d0042208445447a58f9a1e9453048598476206a3e6c7cd14d219ac4ea40778e0201da428c29d1fdd20862238e0b1b1d0afe0b988c511760afc455480d98b2175464347db8d721aec08d47b191b6258404d88aa86f31e8c1bc88da8f5733e467783c918351e8e3d5803d0f451eae438804111d9127e24f81c5038e30b23d4c883045622121edc5cb021e0f6a3d1c379111117ee2fd87a28e4b05cc62c8c47032e2e621bcc379008621ea106c17303ce083451e46d786f2171236ad033111117e643d80071155153e0b98223002a06c2196c4f306590f76090812716290b760b988db188a2bba106c17314ca25f415f8a14817b05cc4a8893b12960afc4a340778c72003c18f80bd00120d0c2e5807700aa0f7203bc0bd001201dc53a820d06760d0c2e6817305ba25ec0f281e90be613b601a914c85bb02f4004807714ea08341248243144d092602085f9229901de89380bd041a01dc414874505ba13b402a86d5001e1b8c20d83c3104a05a40048ff7063e1db4124833b0686482c2df84330a9e1c9401a8051209606ec51c86d70afe21d2392c3c302d200e42e581731ef2078c3798ac50ab220342bf896d1472010482546d586760d0c0b98a5d209600d402081e312e5153e01c817309ea140c27d8a5d118a290c82584ab006a00fc02080af03c6236a276c00f063e02f400483430b960f760fe86210892177a16ec077105208340b480bd00123fdc007831f0eda092419d83430b7e10cc01c85cd0b9605cc16e83dd12d628840f281e909ea183445886b908de288c2bb88131fba152c2558a1c87bb002412142dd9042214c007831f0eda092405e800906761a9c12182dc87b7043436242dd837600e42e58a250c221bcc51485f705ba205436a88ed0a9e043c5114077841a01dc2768a5c80ef083405e84f500ee13b40048243144901de10680bd0012)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x177a15fc077007215ac1a68519017241d401a8615001e0c7c197828300c2015413281ff00ee00e42b5834d0a4e1a7437985f31c320afc8a6822905eb059c43642bf94ba232c062852a84531c6c315914d104a220439d888483e30cbc00791d91c46193c06e410380c2019411440bd865e003c0f88153017a2c1413240bd867a0cbc0f88077007215ac1a681030a26145c15f8173265e003c0a980bd079e1f6c17a81e70e3e3ecc287836907fa013c02f8035016e4824165814d050601541c091270a4e2e7c331840316ee0f743b287df0c8227545328a43137219347ac46419782273c0b089ca880723dc5e088e285eb144c28783690a2e172c0ec88490c1a176401180970c2e01aa15fc077007215ac1a681030a1e145c00783cf016e02f43ed82c502e60afc17a818104c50f3e17983da857f4cbc03b80390ad60d3408185130a1e0da41fe82c5059602f428b838102e61a9c3ed80b700a60bd410682bf05ba098c32287d1027602741e740bd80ee00e42b5834d0206144c28783690a2e003c0f88153265e449c2e5817310b61c8432b8403067a0bc436e82e70dc20ff405e85d90c3902f61c08053057e02dc0b98023017a025c14c8b7906f22f4441a440380ee00e42b5834d0a26143c1b4832f0b9609941f290e11092100c3208610880700e434e86f287cb087c10a806a8207003c0f88153065e0534141932f224e01dc01c856b069a13bc353810308062cd442d8c4b04ca438439086d90db62bfc53088f714d228cc4b983e51441312e2e586dd1d912cd620181030c8a003c0f88153065e05341418381224e01dc01c856b069a13bc0b986a7160a2ca41328b3505961b74087865f0cba14442868c4b036240ec2ef871f057e0b7410686170aba17fc14e909c989701dc2b58103001e07c40a9832f160a099436e865d00722c52201c103001e07c40a9832f160a099417882e90cbd040e19785cb0206100c30e8b378b96181c1108b290d85100e00781f102a60cbc0a6828302061e9403b80390ad60d3427786a7080629844ea8a6914660a4418285851f61100e0f8800f02060cbc0a98403160a172c59482650dc21b0a201c00f0206216c0f88153065e0534141932f224e01dc01c856b069a1a9c57f83fd080643849908fb320d12bfe1c08685101e1e94277805315fe30fc1bc805f166e25ec4808043144d2cde0298381101e30fc277871905222cdc4b688db12be25ac4bf858502ca0c0421a855b1fa12cde1c0817315de2cdc62285150696228259bc16505b6010c50d8989145616141808201166d2bfe4ef89cf13c6238c4b189cd07cb1c642c284351ecd040e00781f102a60cbc0a682830d0a4cbc1c091270ad601dc01c85cb02e61a9c57f83db160a0994165810305d2098c1f286210c1e017c026840306f221544078c490dce277a624c703187f30dc1398c7690ab23dc532897322de28821f2c1730206098c04c800f03e2054c197814d05062c1413282e905962ca457f83db0702449c30b85ff0e320f944ea88f714ca27d44c88973052205942ae82f90402309a1f2d1270702003c0f8814d02a60cbc141856b0d0a2c14594810304ca0ba430b85ff02e6098c57f82cb07b64cbc03b86a7101e0f9431986e70cde1e8613986728dcf026401c88e313c2258c3d0916f0c8e27344e88ab307f90f9634283810dce27244c18963036636d41f28dae8dcf0e04342880f0bfe19bc2b845ff8d0a29844ef899d13f625ec40781b30e06218c6da4103820615ac03b8039069a17fc28a85de8bff07c4007856b02a60cbc0a6828315fe0f6c9978381224e01dc01c834d016a21541fbc68507ed040e007832f03e2054c2b5814d05061a1457f83db160a2ca413282f5265e0e04893807700720d340b986170dce079c7ab81c11f161794081850d07ef0fdc2ff46e78c2e3fe21fbc6e707ed2c162e581f922152bfe01c85cb0fb60bcc13286f303f22bfa0f8c077007215ac1a6800f160a47640f880d10b4507c60078b0523b20c7c19781f101b930f624e8180983b152c6b74b05960a44043434c19959a2ddc4594b05801e01dc01c856b069a0cbc32785a302be0c6c4de45b78cc21c1a2d1c0dd2182145c07c456b865e01dc00780390b9605cc2d8859b0b2216745828381078211bc360831105ce04342db815103fe0a0c34385a30f4a1a9432b86550db22b1405d90b11c5a175c113860706d22d8c02683fd05ba15ac15f83790e81168e2e5861d0072089c303804d0b460de430284028b47213464a432f80ee003c01c85cb06660d0c1978c190a2a168a60cc32f00120ab42f24bcb841e21e46fd88a8908b00dc41989f112de06cc4c645a3908a0d32197c0090b4649b41974b99916623044508aa9119d2e5e36c865e8b47449c1978009001e00e415082a70b461c8442d87a50db202d43838fbf095a0d9c30285de8e0f037434283f70e0e233445988c1116a192c5668f588e0f1c1c4ef89a513a2192c04f8d7e8e0f05cc0628da516ca383c5bb88e087ef037453089d5148626e432583f71eb1168e15080dd00121a141539127065e01dc00780390b3a47641a68b6b0b4614340c080b90bfe503c3738a6113aa290c4dc864b013e3d62373c34b13be26944e8864b013e35a468684c11afd17fe06e8685118a233445988c1116a203c325866f1e623d2c25d87068b47) (q (ReplayFast.packedGroup 6 0x1ff60b98bcd17ca07145ca47f584e609d49a947d1816a007c0b9896312f625a43d88961115617e45d58bad175e08f4139872c8ab3007c17a817312b2250c4a388a910f2235c38c829d000e110c382893b0ab2079a382c2db041600f403d8b9111a62e522acc5f30c0e18244ad89490ab20b7c40a803f24811b9e0df91f68db705cc44c8901007e00f4513880912f50e6e2ef81bf801e172c01c87ad0b2e141c1a684550c42003c2cb80390a0e0d341cd814d029e06fc36981fc8d17140c2bc88748c83499c3104557840e084c43e41bf8736172c01c800f0f5a165c283834d089e11540b981bf009e0144177855703ca085431045578012053c0ec41bf801e172c01c87ad0b2e141c1a6844f08aa05cc0df83f79ef218820dfc00f0b9600e43d685970a0e0d3422a861d0d160cf40b981e700120fdc007839b01a6172c01c87ad0b2e141c1a6844f077a1154353867916fa19141d683a321ea17742ab91e1227640b4714907506f22f4c3208005037d1a2e004800f0736172c01c87ad0b2e141c1a684550db60c7c34582648db7003c2cb80390a0e0d3422a87ad1c591a2e310814d20e119065b68b928bff05cc32b8009001e1c842ff8b7c87ef0fdc1cd814d029e003c2e580390f5a165c283834d08aa3ddc5ac43f7801e165c01c8507069a11543d685cb073605340a7817307ee41045ac43f7801e00e42cb8507069a40b41fb88fa8aaf05cc0f388ab115222f42ab886c8bff05cc32c865707b602da2b5cacd183223822abc04105761c921cdc00f0b2e00e4283834d07ee0e6c275452b919e1f444504527815e0412241c00f0b2e172c8ec8ce522410fde007859700720fda1f7c00f0b2e00e406b828707de0fde283867706990fbe00780d7050e0c5c14182a1069719f42f2432f80722b3c1f786f284f710641be4211900e3bb482c8e0883e305cc13188c5119a22cc45d88cf117e19241b788071dd902f65378a4d0a9629842bb845f0179040e14e8fed24e902f626184830fea1ff2050c0030016001c4a0888104463eca03bc68b053a4d42007c00f0142216c18f832f02060bbc132821d07b6181c03b80390ad60d3405e85130bc502f600780a110b60c7c197810305de099410e821107b502860818077007215ac1a6832f001e05cc05080bd0a26143405b92090cc207c48be864f01ba1c1c8ec87a483e301dc01c856b069a02f42868513065e040c0b980a1016e4824007814d16d60fda05ec00f017a0dfc0508077007215ac1a681f10a1e09ec3208061065e040c00f83078382179213dc32f001e053c1a580dc83e30dfc0508103017a01dc01c856b069a0cbc007851903e2053c0a680dd24ce10c414293650a8a1c0434a8fdf0c1243f20f8c103065e028405e800f06fe1904030801f0382178c30a8b368143040c03b80390ad60d3419781730a2a1444050827b2411028603b80390ad60d3428a837f0a22145c05d830703e20282081c077007215ac1a681030a4e0c1e28b83068a4f15ac007810300ee053c01c834d065e03749ff8284869745f4142410380ee00e42b5834d257a040a15fc1730a4d040e0818077007215ac1a6832f02e60afc28a85130a1a0d2c1fb852784c6097436e865c87ef0cbc007864102a60a0c8938661281e0fda15fc32f001e040c320815305063e0c15f834b020602f4007864100c201348938077007215ac1a6832f02e6193c295850f06d21b6c08d82c504ba149c1bc940f1091149e00f804d0a4e17fc2ab8ac5159a068461246db80ee00e42b5834d017a003c081864100c214ac2878369065e193c15f801f06960134893854507fe0de429385ff0db63ef42abc8e312c6272c4e88883088602742ab80070b811b6e2e88c328c8302f42b5807708621514826452b801e14ac197864f0f4a0afc1a58103224e013400f8857005217fa315c8a1115600f443645ff8a4e30dc5cd80e3186114ae1ee80bc8697040c05e912700ee00e42b5834d065e003c2e581730d4e02d405b850f093a07c412f906d0c9e0cc416582ed0236057c361854500c2019430a804d0bfe183c50286e710aa0de420142bf820601dc01c856b069a145c28881f1014209ee0f082298a2e0bf20f8c32f0d021c141418684814301dc01c856b069a144428b8245065e003c32782bf0cc229844ea88f7148626e405081cb8c963d62081c0bd224e01dc01c856b069a0cbc00785cb10b604341ed83cf063e09940ff81cb0a2e14542888adb06fe0da433086f30be607c4141815f1f761a1402a8065281e1854081861103a642e407e8035108a0d2c13d886713aa290c52e8119045109ee0b98ac50ffe09ec8078b19048e43444e8434b80ee00e42b5834d0a2e003c18f832f05061a1428a851106d20dfc6858a43057f21cc43341f1869a05340798431250e41d20e5c00f10b6043408781f100ee00e42b5834d057e1434289800f10b60c7c19783cf04ca07fc086810f017a449c353814d00c201941418685281e2dac30a85ff1fee0bd41a581cb11890d2e14e852b069625cc4fa8991059e0be40d985248a5727544b189c9130627744ec888313a20b3c17d85770a96111486641cb8d0a22d445388630395149e46288b50807312440742f582d20bd215fc00f10b60f3c1ed810d021e02f403b80390ad60d340b981f1029a100c28c8657057d100e28783dd8c2a) (ReplayFast.packedGroup 6 0x2340878052811b00f41ed800f0b2e00e40e1834d08ae0df404681bf07de150c27284e3029e133c35c82f10d06002413244cf801e070c2cb803d00720d3422b81bf0a861164390862b0bbd070e01a83db037e0e641f7800f0b2e00e42df84ef0a0a1424285850706d2150c08780b7099e02fc0a781c300a63f8c0018b690e3a15ac3a087db154a048c07388bd119a228445988c10cca22ea091c75b20623dec420812311c224043c688f28e8300f41cc832507b626f20e1c00f07de0e641ed8509037e150c2678035007a01240e144cf8b2e17f48ec8682838706fc087800f0a1614140b980b70a0e0da41ed932f007216fc1fe818104c615ac2f985430a1213bc1cc803d0d4e02fc267906b0ada000c5cc80e70eb6214c7bd81c2899f00f41cc814f064a1fdc1edc039001e165c01e8399089a1b443d69083069a06fc2e58545021e3eac2678fbb0e42362430f86070ada014a0dfc399007a003c2cb8039037e11343d6834d0a121d041ed906b0bbd1d0601c800f0b2e00f41cc81bf089a1b441a685cb10b6011c7dd83bf099e3eaa1edc039001e165c01e8399037e1134368808907b60d342858b690a1214142e5904d0236133c1738b2908620a9c1df923f0cc22d321edc039001e165c01e8399037e1134368834d0a0a2e2c236850b0a1213bc3d690830b961a9c39086c507b619747dd861b165214ac267856b086218541df923f00921d0409288331bde2ba40fa8caf24fa32aa3a0cacb15e226d2368c34d0a161d021e7c5fb1439070e2958b990ad6197405b83cf03862b2c09088f2838705cc1e281251a06070c47089031202192c36841bf87321d4c01e831f001e41ec2cb80390f2241ac1138b69035e06fa3c8c753073200f418f83250fed1d4e01e83990b961b1c188832513791d06049809104462da2382c77f0de5120e1398d0b136a08ac4f84399829a003c1cc803d0b2e120c3c880610e0217f2373c1af16d11b6e0b98d13024a4cec4da43cf879e2582241c03d00c2017c4de43cf915625f43f3896e873300f402f800f0b2e00e4371834c837f099459483cf023500f61f7800f0b2e00e40df803d01a6142c1a68399090609ec95884ea8cb3311c639823d1939120e1cc800f007a142c06983ef0b2e120c8ec868309cd18fe03a914d0e7e28445248a250fae20622ffc881229a26fa1ccc173001e00f406981bf0a1617fc39086571aaa008485880090072172c42d80bb0caa06b459486c70a8648941cc84a68bff165c33684ff8cf213aa01ec1bf007a13fc0df801f007a17de5c187d4860f181c3028050807b00f40df800f0b2e00e418382f310b617dc89d862b0cc21bcc2ff877f069918ae28486790cda31c22fbc03d10b60c1c17981bf001e165c01c89230bee1bcc2ff800916f917fe31f85de8bef003c01e8597060e248c282885b05e606fc01c86550bee41d481685df08960df438084e28bef17dc12180508bef181c2ef4559915215644ac430787b600f60df801f001e165c01c8173007a013c026839b0442182422881e5069a0cec284830687370e6c2e1c21d0bc5156628181028a5705cc05b865d04c50cbe0b9832e8737007c0b985df065f002455c42d7869a0b0e28485e48337007c3ea40a1801e00e42e586d903023e7c30785050ea500f60df801f07de003c2cb803902e60e6c0048509069a13fc05a80a1116a21b445088b3051a0b5c0cd81bb041600f42ac820f115217640d8821711960cf4457871b06023e4425a856b0bee1954197419b814206fc1cd84ff016a007c0b988ab0336079c39086d90a5502860df839b09fe02d4007801f07de02840cd872105861a4c295c009003e100430384938382178a200c01f02e625a44b085f917a10b0e007850900120fbc2cb81730d4a38a436c913b19e6079c273896312c2236c4b780bf051e0b5c7f2419b801e165c01c8509069a10cc00481bf0b9605cc353867916fa1f6c322866d0cc63b7c31c8c71038206c4307819b0926236c4be81ff08020b0a27fc00f0a12165c0b985ff04c6195c32c8721227619e433684e28143165c01c8509069a10cc004801f05ea13fc4d589a511c22204050828f007a2b8c38244ff8012007c27f852b11d200f4443452b8b2e00e4284834d03760de4223845105aa0a5405a843305ea170c280852b000e00f43fe87ff176623bc47e826f04ea19e448889048a570b5443888971116026c38d88090f52044c44a85510af216b227fc2d5052a02d400f81730a56170c2ac800b000e21e443881b1013607fc27f455982e61ff45c7823b171914ae16a8295139623a4443809b041613fe5758809184209bc7c8439b837e007c1f785cd0d4e0e6c37385590f92089419d82a703d202d43e884ff142622ec4e588e9110e26ac01e809b1012201c61044ff87de06fc353839b0dce156400f87c9054e1734112833b03d21f4427f88cd1132240436d89c104161d0227fc3ef037e007c353839b0dce15643e4828b054e1734112833b03d21f442e180b505ea1c6427f87f5104a21b431588b304162ccc45b811311923ed446887db0a561924467482582e6001c438888101362024403803718420714688480982e6309468a81c51a75201e139827510a1170e45a888311c6269404d85c28feb1ffc3fe84ff0e320bd43fa886d1142110c38247ff82e600dc5e481c51721))) (q (ReplayFast.packedGroup 6 0x9ac59880430126014c2e5861f20d6189401c81af04ca0b9c3bf88098d8210061dd83fc8087141c28485050b7e00e4026801f08021f24150877f01b21a0c2038043039628723ffc0390b960d343fa86df0ffd1fd620d8e310c551f9635e8721056600f400780390b96142c156867f235218ac3f38b4b0c3e1b7e18786de8d7b0acc390826b0d7a02d233fc2b3007a003c01c85950e121c0433f834c8d7b012415982ad0a9e013401c800f0fb61f843f287f50b161af423385391696129c33b8f81140a0d9a3fac03d022d1f9601c803d001e1f6c15982ad0a9e18ac3f0811722ea14e40778c288fc302dc05d82a920d91f6e28290248e4300f408a43858b961b1c0f482b3007a003c01c834d0fea0cc419e83850a05072e029828702e6098c390804312c625ec0e5896080870a1c0b98263101206844d288e30086307a24fc05312de23cc50e8043093d1b6e0b982630db634ea3d3ccb30ba6329a3bcc46d0bf91bf61a18223033519fe28183430651140e2df93bd0072172c19482ad01b211cc33684ea886b1c5c38c8a7c8567003c0b9803d0566098c33f85030b96097c176906d0d8a1b0c38086fd0a160cc421a9041007211cc3ed46fd81b245d48274503856610d40b99041007a003c01c85cb06662e0c239c7ad0a0e19041a6806908aa2d6221ac173208200f400780390b961a9c2ba85930b1616541ed81e90252189487d86570f160c3c0fe860500aa0ed60518327924228ac3d38ad68567003c01c82b30f5a21242ca83db0fb20f2c37940a381460c9c0a487770ef21f9443486fd148211cc53940a3924a24bc2a68473076a028c3f0432782c60c9c1858303148229fc53989e3086a21d4151850311a10f260b985fb04820cdc32c8c4d1c36394411e83c91e3d19660b98658909300e400782b30a0e0d342e587ad08aa19dc01e84d70c423f1c19447918c9a0ae2159c03905660cf476f85e30c6e1bcc1ed834d0586003a159c00f0566142c3c887d90fb520d64b18177134920960108aab100f02142064791801e0acc28580390b9626b41328709100e0d342c98790900f1c242e587f5061e1ffe30f87fd889618923fac0490072172c36186f30c6a187422386108fcf00f400787a38b16045a3c8c1e9061e1892159c7a30f220acc132800f0fb20b0c3edc0391dbe0d323ecc3db05ce07a23e8c2f3099d0ace00482b28f471e8c011832f0bc11e8e38483310f22003c01c87a30d06142431c93bf069a1bcc1ed47a38666003c85f85e48f23003c8bb85e48f1b34d43adc5d51ad119fe00785cb02e6410414f87371676097c33f82ed0d8515f61b3883302e60f145908b190e4231f411e891713963d9458b857d16911d4e4b7898d124e27444608a4d14aa0b5410083030cd61c647eb474181b2244c4d289b511660304685472182e6098c4d789cd0396289a37cc90b00ae21ea35cc02116d2113454f46418a0e115c1a641e9801e172c2c58c8c82df1424285868301b217f2024c00f0072172c0b780490f5a141c22b834d0b2a07a41ed42c1922e273c02e8982838706846ac85d31a5101260e1816f0c82022c00780390b9601242ef850903c30d34094c593178901260e1816f0c8201f4160800f011600e430383db069a14242f281af0a160114282852b0ad619840248aa503c213bc0018035007a1dfc3d18529027222c41658615025226cc48989af1386161c435412986ce05cc35c81291a2e353411e8d628d7322ec4749235140d04a63ec81290eca1da43b887290d72249c4c68a2f13e201742c38edc8d730d6437c42c18c320b02320c64103821a2419d8009249a14a2320c1c302de19043a482c10102003c01c85e30bca181c28483db069919060b786b9007a003c01c8ab700de164c320834c8df31e3451346b9843e172c8358095089a1882344c1c10ccb00242ef46418a1219020b7c00f02de141c284850b003e19060bc85e48583172c933870b0e1207a6303861c82f3141c28481c10efe177c19d852882df070c0dd803d001e00e42e5817303d21b2430382f10c560b0410a9267063a079480d830f0db21eb42c986c70cda178c2ef816f03221a2432086650baa1ae40188e9502f23ada35ccf2702f23b9a332c03700623a040bc8e588c8305cc32085d5006e00b4662464182e60dce70f80311bf10b0600780390b9605cc310861f1fbe1eb459290e7088e0b0445181e482f308f41b981788c5701a4217910c87332b5c37c89330cd6245a0f4c1c3007205cc1ed834d03d21144979804f05de18d40f241e980720f6c1a681c3007a172c0f487a30732111c0348640899f172c4f286c0873305cc0e183db03d2013c17781e500720b041a641e98b962e2430641c3807a00e42e5817303ce070c304860b07b60e640f4834d0df601a4310870b24cd0e660f48398899b13341a643ef96620ffa1edc00f0b96162c699439982e6079c0e1860b0072172c10f84530b52267c1a641e982e6079c0e1860903d2003a0e1c17303ce18cc0b981e7001e172c7bc81c30b261882138cb2f124a222c02b898a8387003c01c81c3069a07a628485070bbd070e0b981e70b9a172c30682f1058207a20dfc919110a015c4c2408d807a1aec138403d87b600f401c800f0b2e0e6404686d108ae0df42df8393037e150c7c084e2811b06fc01e800f0b2e00e40e1834d08a6) (q (ReplayFast.packedGroup 6 0x115c00c93c2856709945b890da839f09dc73640a38eaa14e2050c6870d064c043aa8597009314241a6403d86360c5406c400f807a0acc00780a30a12141c021c6190bbd00f61598043001e028c28485050cba1b7433080490b62028428385bf1662142c27780390b9605cc01e895f133a22bc4c3829d057e26241fe8407077600d45c1825d0132073c43e84430416400215fc00f0146141c2828509008619841618b83057d0b0e00780a30a0a00f44c685530a0e261c1ac850b115e14244ce829d0086191404c86a10a5a000c00587c9127900f61598043001e028c28485050cba1b7401e850b011a198402485b10142141c2df8b3109de191401c81730d4e0b0c153825d0f9202643ed8003003e088c2ef82650c2a0bdc1e783db07320c34206896b1242289c51589eb04022b5c38c84ce881b103450c8a7f08e62952206c715081a24744b48a1313ce2b5c10084cf853a0b3c7d2440d881a24cc4938473853a2d3a206c7150b122b5c5a48865149a1ca414e869087b7023445288bb11822a8c468854911790f3e023840687330f34076875920623e8c42083990d2229fa1e6c28f053a277a161c00f0146141c16143858baa3a8a194c5d527b50ace007803d0146010c2d885090a0a198432e86dd0a0e172c2ef85e51706089413287090c4a0dc43c5912102dd04a600f85f68147028c31c812884f7286c4908059111107a6485896d00b221ea0f0c40b143504a6051812900aa003c01c85cb069a0e140f440a3801e00e42e581e100920acc2d9812900aa172c30e8709081a028c22780511f0200f413d9071001e43d48f08a2d008600e419440a38146178a159c0a3001e00e415941298146003c01c812905671eb42c984388253010c01e800f0072172c159812908a20d3482d859503d21f9c6178c170e960c3c548821b0c5607f2094c2b30146003c01c85cb02520d341dac44f0bc50ace051803d001e00e42e582b30c560ed409486410bc50ed601e82b300de07ec01c862b160a003c35384590c2e0d342ba858b0fb2099400483b48567003c01c85cb05660d340f48129070b30bc193c30f25010ace02180491f3e172c1de803d02e610cc31c8f810c3a18843848fc7064a07f4142805103fe0acc0e4890b12da21ec4bc896b12c6161c1e683030eee05220e4c1c9038a071c60d42b382e6331c6708ce30d62305213dc5cb0c42116413841d1838a074467140a3807a003c01c85cb04f6028c2c987ff069a1b0c3fa844b0c3e3f1c3d68043001e19b42ef92391c5244ec27140a384f600f400780390b961a9c312861d042e176428f834d0aea162c0f487d90fce1b7c187826500aa18ac0d780a3126e011c193427b807a003c01c85950e121c043d9834d0566085c30d81fd1672135c13d82ad01b213aa159c039001e16541a68bdf007a00e40078595069a1c043d98709089a111c20b908509d6036415682b304ca28b402182e50a8605aa159c04900a2010c01c833d05660ca68169074856700f45164043801e010c15985950e020f6c1a1832885670f3c02182b3007a003c2e583850c4a164c3ff43cf80860acc01e8217079e0f6c1c287e70ffd0f6e02182b3007a003c01c85950e121c041ed43cf8566085c021803d001e00e423983cf0b2a1c241edc50306990f3e00782b3042e00e41e78473093e010c01e85cb0d4e0e143ff811116521b7c2ba859307b604a402a86f30c0a0ed2239c04305661c041c28b2900120a8495843cf80860cec3ec87d10e020ca20e5c9611156027c4b7408d82c6059c4524043807a003c28580430e020acc38493bd01b2141428385090b6244ec0e5404382e6010c04c8263001e1414285856b00721f4438284ce8087010c04687d1056600f400780390b960f3c1c287ff07b6168409443cf801e00e4382808d099e010a046c2b3009200f400780390b96165438487010f66127c1e7867f06860ab4153850301b20d342398505166202e4046913b0db61d042fe84e90c2a186c216860f108a1e9c66882408cff003c380849f079e0acc3d987090b2a010c01e85cb0652142c28380d90dfa09942ef82f30c2a1b142a185fc8afb1e4415c864713810ca601c83290699127e00490be879f1c2402186bb056609ac08882b50e021ecc0078595009200f425980390b96127c1a182ad0a0603641a684730a0a2cc423680b9153a1d042fe84e90c2a107c30783fd048215f41e7449f8e02003c2ca82b30072172c59482170446089431087ad0f92007c285834d0cda111c84284eb06ce11b407792e880870acc01e800f0e421f9402185950e021afc33f87b30a0a142428380d908da072e1ee85fc80871c84159803d001e1f9c3ff850903960c3c02182a110924ef2021c1cb001e00f402482b30e4209ac35e87e50fce1ffc28385bf1662010c187832500c628b40b741cb801e00f415987210fce1ffc28487e50b961894404842d03960a8406c8683145a13a20e5c5cb0c4a2024213800f007a0124159872104d61af43f287e70ffe141c2df8b310086142437e850500723ecc38f877f027e127c0e5905d061a212696e82828397036434181ca9013172c312800f007a0124159872104d61af43f287e70ffe141c2df8b310086142437e80390126014c42483310efe1bcc404484980920acc007803d0e421f9c3ff85070fca1af428486fd0b7e) (ReplayFast.packedGroup 6 0x88c164887d130a001c5f18bd6871705cc14392690cfa0e2c2f2450195020c34141442d8856261c02a8003085a246401188af121e14040a189830d1e0c34150828282870c0c06081431c2d10b6001842b00aa164c01c850b0dae0d344c2868f0896111c22689831332262443e80210e36084c03c8169155e1cfc39580991ef61cec8b38981015a237204bc5d5012d10ae04b85d500c600dc4ad88a307b22f2c018842717b50f660b98217008600240d8409787b2025c2168427006e164c00780390a8e10ac0188e708857131c215442d80ca2bfc08e409787b2261c41880971306228c457842d1b362f640608007121e018443e48a38b2600e4585483187b200dc00780391062142c36b842b130a502c72b483187b200dc2c989190e3e2adc56b9083106200a462a48318a0a003c01c85cb0842131c1f78547140a26544518e6487b310b441883d902e6256c4c286d71232008c00f871f15ae088c2d4895f0efe2bba540c00f16411b5e02a8593001e00e4285834d15ae112c223844d02a6044c0868999004221f4164899511ba2a041568b5f05961b5a4adc03900ca018c00f850b0c5520c620d80970b26003c01c85cb069a142c4188af10842131c4ad854715fe261c45789830c5e002c003893d10fa088c7d98b2186660cec1644aff801e01945004af18072164c1a685050a1614241ec8aff130a018c5784aff8072164c1a68505106213a4236850902221f6c0b985f7008619841088980906300e42c9834d0a12025c3ebc3dd0d05025e00782870cfa20c404b830d05921dce19d828287b30ad457f82870cfa20c404bc68f24d20a1c33e8b19001e454c2c98039069a13bc28284c9012e010c1438667130e2674457887d053a110c0039002812f0154007803900c6018404b89871346243c4c6811d022a00d402391f50a8e26245028773076610f42a987d707b11a3e143867d1632199c007915300aa2464011801f023a20f42268539133a22bc4d1890f19e60a748fa92b70d1d2c662c980390a162c5e3cc834c95ff164c01c8aff1617142c8864aff8b2600e488682b512b62be4284850515fe010c4c14aff95e2018c03088af0182243a57cc00f1b7636b415e8dd495e305cc00f85f70086260405c86610421256e2c9800f0072172c210842b0832131c26685470a160a1c08e806500c224644c388af130621f4003862e8f070ab43c1481d801e172c30e85df0d321c4a400c4571dbd1ebe17682eb0a551d762e59198898b112c4ad42398afe0dbc0b088010989052e2c1816302961dd43b8875d0f5e08e440e4aeb8a2203cc1224ae3a16e0a1a56fc25d0cc12b5e01c806f156e164c1a64acf85421782566c1730012143c34a89f1209e342a556c6990d092aae63481411189235e46b834c95471e9418447238e46279c0038884953f172c30f4a9d82e641c47e3825c921b25cc4b180c712192a462c786248ddb18942e5803d0dd92a3e8a980d886e318942e590711f8e0dc430e4a8da4d24982542d2610c4929ce5e58b9c8ed71dac4e74a33839607b40d988a7145f27c404f89a8945b172c20983bc94372a341a64a078cd63982502c989131a0d644c349e5807214c24e3c9ef14821aac51e49bf80720da41b5850718710f9e10889a8875317546a743958072172c57d83e720460efc1ca83a90829267e0ef87d8931705441a6442588922c9220ac4150849256e22c806a927f08fc38c49378e420e54312492f801e435a493caf901bd24860f292c703cd1f8e3e587e29233018400f44db9802038c6b544cd89b61332488c36b16ce0da23fcc7f92079242e2f387d91ff218cc80d81d71ef1240e23e823f0fe123f68ec80a08a63482c298837e87d31c4c0fe862487bf0fa41ef834c91f737bc47d8f1d08fa3c7a47dc47b262123be1238d0883a3436c132417d832e05f20e4c1c9182a074466344dd86fa0e0426e8c3891d3095c1324397872e423246dc07d177911d69ca847527a120566d38da123163672093c8152086049a46bc5090bbd234e36e865e91630da455683669153087479048a59fd640f2451ce6f0a46399a435c86b1835225631b861e90eb41c431048738446007a435c02d18cd219687f83c72089218e0078f8484fb0be4148827c8a4f1444293485f861e3d7a42dc45320b521562798a8e90a724fc49e8000802b0ab400a8f8890930d447e64809854e1e2a3fac01519a5161e00a80d88293161c0a447e799c60af467547e58a0e13923ecc5e71f811f468fe8115023a15947a34425884a0d323e6c50b0e3d1ede13a8ac28f670afc01047a784763d7499641cf84e6073a3c8c31100cd1dde90f8495049e04241b4474b878e43fc1ae847107063332394c63b0bc11c862868b028dfb164c8c845a78b4e3ffa1b1c39906c61bf238cc2bd0d96304a382c33521d11bf62d98ee48db7163c77c44f189e23072169c2d310bd108e24e84228da712b436d46c588961f3235fc30b0f6d1af604d8ade8af315e467346b189fa3f9233fc4511c4119b62d98b0a8afb11c42be42d98da60b6209dc2df0275168621d8b50818713dc061456d88e22d5a2a4c50f18e9150e7aa83ba8a5b166c4e3451f88a215b2281c3171fe1133e1828ba288e7096c5b0440d85ce2a121ddc56121250e662868c40801b00345ae42c38d2619741769394857f079c10e90ee8033)))) (q (q (ReplayFast.packedGroup 6 0xe240f79029029641bc28e84771ed510464a888c50016282a200c039234e286a061caab177e2ee4061819c879300e434386991649030e5dc8bbb07de2f1c4a1898313aa245c25f829903e61d5c06142d7837e008c04b8bcb0bca178c16b861900cd0b5e2258009007205cc0aa8615079106fe01181bf1796025c1bf85e308960b5c2f2840115562efc2ea8bb88803002401c81730b3647641e4c34d0d0e1a7428783ef209e098c1c5cbd113490b5e2f1844b012e00e4143850101da0d3430a928884d71a1c8ec8aaa846f140434341bf812e003c01c85cb089a1d2404a906b066a0cf493482c901da0d3430f8aad0e2503b62c6859b0239025e01c8593012e0b5c71b8097812e33dc2c9803904d603b428582ad069a112c0df838b0396177a11acfa7079225820e5c2ad1f12000c223844b020e05cc0e588b9025a04ac19582ad0a9e003c2e581730c2241fc0d6826505ee080443582d51f4e313470d897912c221ec11b823509690e2e01c8593069a172c2088c170a82139216ac9cd135e48045128889051a0b5425a42018b9618442fd86968397111c225843301320ab42a781730dd202ec32b8f9d0df61b541bc85fb10d506fe01c85930a160d3400785ab209a119c27281238822151a076c09719ee164c00780390b9605cc076834d0896111c226801f1f8a1a242ef80510c2200240d88335067a057c16486f1023a04548f6812308ce43b48ba412382be04742ef80090b961844028800f02e6413c34984e70e2615046b085fb0f5606fc5958c351f4e1be450240ed812e164c01c85bf0a12141407692fd01721b44153801f0f9103b61c585050a1213bc2df826b012e33dc2c9800f007205cc20087c90006007c02185df0da200d430a84c519ca057c17b833104ba198437781cb209a15ac22e8053154a14a409185f301da2e620e5c4350cc2043c54a804708da13a4422836d098e072c04f8125131a295452688c113a22b2c100866b1fad027e51988a7131a027c4c044c78da610e445389cb139a0f3421e8762898b003c2c9850908021f242ef86150072025c2df801f0da200d40d68043000614141358cf702e60d6c263833104ba198437784c502222a5423687410ea60f14092802d19511316282850909de003c08b856b08ba2a94262812301db0f3407644c7801e09945af82e5022e014c22ecfb9098e150a1adc11506420d6a200c5090b7e025c67b859300720ccc1a1833b1502057c08e811523da06bc04a85df0c6605e420080508833261c457800710f90e2e284826b0fad0d2e2ea821084d7025c67b8593001e00e42e68173151a467414392690cfa1404150811d022a199c0d880030bbe112c1a684cd0a7213bc28584c91f72007c92686d1152a41fc97e865d040621142ea821113561fd44e089af087a0a748014097801e05cc04b81ed04d60a1c93491530cfa14043338b1906960a840d882830006020c48c871f06622b5c08e811509de1414264854323da0264827864507b6211c53f8933142629343678a26869709ac1a5828684d7164c01c838b0d7209ac20c85d90c2a1a0a216c8a7108e10ae269897a8833164c01c841b11ad0e2e2c9803907161424886438b87161f52135c38b0b2600e420c834d0a1209ac3ea442198f622d21f7c62f08562f5a1adc13104c909ae01c859308320d3428585090716025c0f689190bbe0d6c1358615064109ae1988039069a142428585df00461c7c001850509de01540b9831307de09ac12e86450cba026433f83db079a03b43ac90310ee221043488a7f23ea24ca1f7c039069a1414285850909de015400780b90cc241d437781170ad6108422e854107de13141e680ed09d61d640a1877123ea278a1adc0390b2610641a6850b00460e2c0d6871f1232000c282850909de0154007871304ca0b2c1ad82e105ce0b9408b856b084211742a083ef154a10b4262c8c10afa0f6a216c3cd09d640fc0a188e286b70e2c01c859308320d342858023035a099400787130e3e246400185050a1213bc04b81ed00aa33dc08e811506b60bac179842108ba15041f792431ac210b41e684eb0286277c4d289d1098a2782275c933122624a449a84c5813e20aa216c01f0046173445b88bb116a23043fa88a706b208ac7494421801e00e42e584e90842151a1c5c09703da164c01c833b15020e2c2168419069a142c282891900461c7c08a82a7017241d2216c593001e00e43718427069a142c26489190a8e04721c5c0090fae0024451838b119a22d454088b70666164c00780390e261064468834d0cd6141446085e5054e22cc330822b0c963c121c5c0090716179220cc5930b7e1064275442b8c5e2f845dc438b91462a04004833b012e07b42c9800f00720a9c2ef84c50c2a0d3434184ef0a0a02e433086ef071610b431784390856038c6d48179146510e663e938116c910b601c833b001e002433086ef15020a2c4ef89c9134a278c4e889e1059a192c3558555213910ae0078a2f085626944e289c304e609d43558de4885708ac04f89d087170e2c21589c9135227c404f81a088570e2c01b800f17c60af46d380e31a710e2e6cb8bd701c634a204bc42b130e025c21688a3115e0e2c4c184390d1e00241538a81133a177c4c089850c2a08ac4d18683140d10e62c980390bca142421c468f801e05cc0d88335067a) (q (ReplayFast.packedGroup 6 0x18c156826d139627441f99113015e3dec04c916711c509b60df844102d200ec04b813f0d0e001c031837f0cea0c14433826d10aa279a136c2ad020e09ac115826d015a02bc4da426d855a041c04c8f89000611041368a891f3a25bc2e088f284db160438a84411356238427982d11e0109ae33a8296837f03b401d8097027e1a1c0038063055a153c01c889113aa29a451089f502d21c5418281bf148614445449113069a26e404c80af08960a3416688f714ba156c0e5c213184d06fe4488a0b088628841b381730ada154c1ac81bf12e6087415f8f9d03c60d9417885f3137223dc5548a64837f1c540b4800f0082082c1678c8118a6320c37b826c827f018c01d80970b960a1c41e86810bb2187a074c3d706b21e4a031c5e5000e030c01c8d55216200842f1844d26ae0d342c6859b02e210bc049403b800e00ec03180c38a2e1792031c097000e166401d8063066600e41a686131f11018e007806311aa0236151828280c700e428b8d55104a0d3201dc007007200ec592851707b900ee0318007055a153c007861b012e172c0b985bf0896111c7c48107011a0bdc19a8319063e03a408a828911720d94308907f040221ac16a803b005236c201dc03b121902362238367000e0ab42df810700c6003c30d8599012e0a0c46a86e30826057c41681ca80c7001c156854f001e186c2cc80970072172c280831316be235430a82c90a2e42c417282e7069a372430784470dc60de4100886a800f025c00381bf089a018c0468599062609aa046c0630a0205cc0468007037e088c0d8809706fe003c01c85cb0d0e030c2d8858d0b36045c55582e505ae1c7c20a852120ea0c243d285d90d4a49dc09f861120fe08042e88dd085af018c28080970186166c555800f0b1a280408b8687037e02342e59343008e0efc30f85d91545030e0318501012e1a1c00381bf089a030c01c834d05ae339455583410f4a4eba16bc0630a02025c3438007011a05cc0df82230362030c38f891915560d040a5c7a51b6a00a461b4063800e02340b981bf044606c422680c3012e00e4076834d05ae4a24143806302960d6a1a0d289050e2aac0b9850f0d3a0da4827826306810d6e076822302be4d0c0fe835a80c70cc416b8039037e1134076834d000e02340b982230362030c04b837f001e0a1c03180430bbe1464190815308620e4c31983950de20e2432f849d04b90e260b9825f179e12b2031c28706620b5c01c81bf089a03b41a68007011a05cc06180970bb2143c34e8369209e097c54f8063258a2aac1a0c7411a16383c52189d10cea295216bc039037e1134076834d000e02340b982230362030c04b837f001e186c7dd811d022a150c1b3826b06620c645568aab0c2a177c0a5850f0d3a2a54827825f1a1621143a08a4313a21c0c707426b801e0a0c46a83c90e2506fe00380c3011a025c1bf800f003e0f647d987c9066a0cf493482c901da06fc1e486e30826057c804811c837f001c046801f1f660cd4007833d059203b4934822503fe1f240e083d90186025c1bf80390b9605cc38981bf03de3ddc820865720a63724322869d0c1e0d3422382011ac209ac1f78c0b17862ff426089d484d70dfc00784190e462cac61a83d304d628645058a1513960c0433a82d284d705cc2fc838715dd06fe00f81bf07de1064391801f07de0bd411582cd04d617e40d980371d323a7c8078da884d728642f88a0a837f0bd44c189cb116a272444189dd08860a5417d8a0e800f023404b800f066600241508a81054e1a1407687130f4a199430c81bf003e07bc00383ef17ee30444e482bd17e1001e20c826b139622d4003888284d70bd413588c510da233445b820505ad09ae342826b000e08145058a1313ce0b5e1668fd884d722443d480c51b8507be00f89a5135622cc440800707dd06fe04681bf012e0024150800f06662a0407686850e261e94153834302e606bc1a08095179e018442b8aab1a1e370c6f28d9304760b5a0a5c0ed001e00e448c814a837f00243cc40c3837e1e640df8097011a07bc1508685054e030c237854108d6469c1bf803902e610c41a68761091209ac1f7838a84d72a0419d80390e3e24647d741ef837e025c237854108d6469c046837f001e00e40b987c9003e177c2268431069a246424486330c2a1a041438aab0f4a37846da8dc31bca364c3dc8dde837f030c046809706fe003c01c85cb001217642008447089a007c7d981c1067a184402886f104022f742ea8bfc8187025c8d3808d06fe003c01c85cb00060f6406180090bb210047d981c1088e113419a833d24d2184402886f1040206fc371826b1ba217546d041bf801e172c389861e8187023400183d9012e11ac8d3819106fe003c01c81730f92177c19d82a11502112c30a8685069a1e943b08487091218cc42b8529114e030c0718d231afa35fc6c187b91ab1030e6878dcb1bc2374c58f8d92811b030c04681bf012e07bc2f2800908020a0c18a8ab683df02340f781be85af0af44d440c3811a14040df80c3023a07be0a989ad0505030e0df808d0a0203b400780390185052e08e80c3884e151a046c097037e0b5c0308aab011a018c226805500460dfc00781730bca0f24061842108021044407819d0e5e1c0c14784f7163a374c6da8dc31bca364c25b826f057a065c4a3893d120e) (ReplayFast.packedGroup 6 0x6fa01dc0070072003c2e5803b0d46175c2c6859b0b3204fa01dc01b007600e400387ad012e02742d886b704d6031e1d782b6813b025c00d8007089200e43d6834d0b360274555818d1b49027601c800708920d34076800f0b36163408b82e505920cd45408a01012e00ec0b98107117205c405786610b5202745a38e0f1301027600d803b0072001c3d681730396062c063890d1be605dc48940978076001c224800f0072025c04e834d0b1a166c8d380ed04da276408b8a01122e2a0400b811f1306019c441829700ae117c67e409d875e001a04bc01b13be00ec003844900721eb40078097116a09b41a6850d0d6e274415b814123fa278c15d89c9059a27642a1810f161a238c04e82d111490b36357845f1e990aee0078113021a073405b85b6856f05cc6d28d93032e2f1a136c039000e1eb4007858d0b3603b45558a010396260a04bc007089200e428a8109069a2a04076401b800e112401c87ad012e250c2ee826d0f4a0adc15d834d0b3603b45558a810036042215dc039000e1eb404b89430bba09b43d282b70076277c2d88515023222d40a0815f00c201944418983040a176c4ee84450b6909b6224800f0072166459281190e25025e01d8007089200e43d6800f012e166c8fe834d04da0adc35b803904d714c40e9c7a1101d025e01d8039000e1eb40e9826b0c3609b415b8aab012e2c6a15bc039000e1eb46d283090ae200e420e853084d7214c5a3890f0bba160c1818147133a1dd427a82910cde16f20e9c03b0072001c3d6800f03a616342cc80ed022e0b94164833504d6072c136c7a50cea17744ae426b95561e0c58d41d38076001c22480390f5a003c351834d0a2a05040e587a50cde1c4c08c895883972afc2138308823305cc1998335023100ee003844900721eb40078173007629a42cc8b250d46235430a8333066a2b844a88119875e06c201dc039000e1eb400785cb0dea00ec08c87a50d4606fe2eb859b027f03b4500861e823300e400387ad0232254401d86f50d0e2754224800f027e018c28a834d01da166c5408a0112563f544c8889100ce062c02b8cdc827f296400781730236073466489b905c60b9c4b98a6502ee1aa47204119807600e400387ad0dea00fc2ee87a500c6025e28a801b2759018e52c86f50d0e2754007806313ea1abc7848e9104e63792031ca590af62754182810d155624ac9228146807f1124007803902e6046c664811715020cf42cd81b1075e0d3201dc039000e1eb437a868713aa11242c686a3069a1e9428a850d118a290c01d80b711ee02746ac8c7d1a6d00ee37a86870222043c4fa8aab125636d415b8dc2800f025c003803b00c60ab42a7813f007e046429081bf06ce072c505889114d228844b984410e2a074c2c68113022224ac47b8afd1ece13bc3ff41d3855a153c4488a2100821c5422081690b960efc52c82bb0af6153421f8a431f1a444c05780030132170447b41cb8a421a1c156854f06fe072c4f18a2b1432227c4bf843d09e601040e9846f0805074e0898111127224142c180c715da3d9a0e5c5210d0e0ab42a7837f039619d40e9811106f230fc62d41d38cea172c23783bf101e1e8418441cb8b021c541b385cb1396220c4e6896309e610f40b480411ece238c14b8111087e0efc15d41bf80c600fc08c803b000e0ab40078039088e06fc083834d0776166c08b8a01015e0da492184068233001c03182ad0072046422381bf020e0d341dd859b02e106fe09f800700c60ab42a7803b012e003c2778517151614440e980fd0f4a150c1228867141622445348a61148626e452c844302d21c54573854b0af6458a08cc03f000e018c156854f012e0dfc2e586e900a20434088812b2136019c1df8fab020d00fe09f800700c60ab42a7803b012e003c01c8173023200fc37492c700a204ac56d82bf020e444c85886610be613bc3d286ef10ce299453089b90f762a1a08cc0ed027e001c03182ad0a9e00ec04b800f0072111c1a684ef0a2e2a2c28881d301fa1e942a18369048a219c52c86611416224453489f5148604642218f94807f00ec04b813f0d0e001c03182ad0a9e0dfc1b381bf007e11c42b6846b0396154c136826b110e220c21e8ae484db203c4f18a190e060d6477182731b9509ae2b6826b1392279c182826c84d705a42b684410aa61c542c0881310d21a1c1bf847108d6203c17f826d139619d4267826b057a09cc6da426d8b021c545c287cb088205a42a9835904da1e94553426d9aaa000c1c841cb8076025c09f847108d615b4076800700c60ab42a7800f0072172c29789cd111227ac51584430cea05a47ca886714460d345168546807f03b401d813f000e018c156854f0072172c01f852f139a22244f58a1d1456110c18281690a222a241a689af08960a341668f03144900fe0df800700c60ab42a7803b007e221c44f8885111a13cc21e87150b022a2488980af1102026443882cd02ca156c2d6403f81da04fc0038063055a00ec01c816904da278c52a89ff0a222a2488980af05f20d344e28099120a112c115828d059a00fc2ad8a7b15ea072a136c1bf0076025c09f8687000e018c156837f001e09b42ad82970cea219c08382d711ce4264479826b20ee08ac47042d7815a02bc4f889b5045609aa14bc9d111c602bc889426d837e160438a813f000e))) (q (ReplayFast.packedGroup 6 0x172c0b9861100ae170c0f140578072006428b80270b260d34225844701ce17cc00380d301da113421980d519ee002401a812b0216000c02b8887111a222444087a909f20d649aa80e880af05a402b861b00f6084c928407b949229ec5088931144a1c542c4843e80af18fc03d893100ae2662076c0390032145c0138593069a112c00380d3001e172c08140278032145c01c8027069a0186076806105ca07ca013c007004e03bc00c85170012003c01c81730896111c226836700420ae4169907f057e01445aa907504020cc417282d50082090433187bd09520a14237810f01bd0b5e4b1896712d608ac62640419102258402089ae85ab003c0b98c4718e62cac616823b13510b4e15c8027089a00842238367089610cc00380ef0006006428b80bf001e00e42e581730be61bec30880e705e6427c32b846b0dde22a401a939f05ee053c2b980df0632020c03d8a5d14f628444988999112e13cc38a858100ae1694814407b8aae18b441487450fba01ec443888d1032222215cc027089a0084223844b0b9605cc02782b90df61844178832a8573001c223844d009e112c1bf800f0072172c0b981e706f207d4378833105ce045408d814d0db641c430f41f582e6079c0fa429b888e1134027844b0032002400381730cae097490486fb05c20de4100811501f2319a013c37f0032145c01c817321c605e40138657015a07cc1a6844b088e113437d874303ce09b61bc81f5840220320f9c1f3000d05e600c90e30a2e001c01c80af02f20d340f9c1510b1a045a0bcc019001e00e40b9844b088e113402780e703ce0de440682010caa1baa07cc14d005a306a073c4470896006400785cb0df619541a340278032438c28b8039017604b4030802706990186003800f02a203b406f8043861a0b22013c0390032438c05d812d001e009c33186f10012172c22584470926184201fc955129a21e44ab895102d22dba013c01921c602ec096846b0a2e001c0078039176e009c06f8281059203b408e87870699009e00c803921c602ec096800f0dde2edc8ac836906fe145c00385cd0b9605cc0a6815101a20434087834d0d0e28dc2258447089a1bec30d85e3057e08040218027007e1d4475a402799b6009c62c404386d2003c4c28a05186900fe0f981f50f560b5200cc0f90032018401181af007e001c030839f0032008c1368179044e02fc00780390086039c0a7814d0c2a09947d5934302622bec926829b01ba1cd428287db0f5e15ac33086d30dd60ae4168c57d028226d215ccc89196207d469a429ba33a1a0411840e782f2001c00c8061004605cc021803f073e000c27780bf001e00e406d80d919ee141426884cb22a64ef482e82f70662045408e854301ce198405c9075008a21141a581b281cf05cc39b825d0c8a02641ed80e70e5a1d6453f89330ee216240a3406182f209b400c800720d6018406c85e5052f0a843e44179807e006400380bf001e00e40b9829719ee142c28284cb003e0a6c1ec87c917060cec540866101721bbc0bc81b317a2050420c813f146621da0d9c9b5135226044b081b302490a6e00c85e4852f09b400c800701f2036c06e86150d0208c42f240f9807e006407c800684db00642ef426b9cea047201fc007003200e401f8151162d081e10b861e807f006401c803f1502081a01fc019007200fc103c0ed162d00fe00c8039007e164c58b41bf866a0cf4164410385ca04441648a010626187a04bc5a9066a0b2201fc0070072037c82e868105b22c9200cc00700721eb42248019164a0d3434081510b3e03b200cc0390f5a001c05f800f09de145428686b7218239dc06d814f037e025c15093bd0032199c34082f50c2a02f401f8a61119a293413585430226043c0278b0d052e24047ce9095138100fe00380390f5a145473b809702063eac05f84ef0a1a036c86082a10032053c9de86670d02185405e81bf040e00fc08983af0a1a14547d981c104da3ddc460856b10a1081e7fb850d0a2a172c086810f077e485414b8a4913e22634460896f040e0bec1678fd6852f0ebc136c6b70a1a145400780391f660e9c19e8f770cc21bbc092857d013e21da081c5b113c902f67fb82f502e6026405b904f021e19141358103118a232c46488c1017a21b2135cff714c2293453a8a6f113202f622284f0812f001c01c87ad0a2a036c0a790c10a1a13bc05f800f02e6025c14f82850cce1a0430a87af04ca097412f81ff013202dc3228cd7021e156483f85f3017a0a6c3468103107e29e446541cb801e027617082c8812f00e43d680072182145473b80db029e06fc04b8a8120ba027434041bf8c363f1c3408284812f1434330800700721eb428a80db2182099c73b800f0bc21854340864f06761bbc00d8097028315f415c86491499025e3408661017204fc0a0803b012e19a44c841418d02198405c89f50ce222dc5178d7e827f05cc6a38e9d0476380204bc1b3012e397c0fa8cec812f003c0b982bd1c7e421c6c0403b801e3c147a982bd1da9006e4dc89a9136a26043ca89c5138615f417d855505a5001e01c801b050e001c3d6850101da1a8c340831905061854567401b8072001c3d6801b0d0e1a142cc86a28037001c01c87ad0036064401d80970a261e9404ec6150bc1025e01d8007089200e43d6800f0b962c941a687a50b1a) (q (ReplayFast.packedGroup 6 0x51e3228007001e1a0457180df0f4a07045558de51b6a370c6d282bd13f622dc4fa89c9152e27bc93a857f04de4adc0a341c18a2a04bc11441398072003c06380b1022a0bcc377907f01ce00642e585b10b1614dc340811915c6037c45c86610a4e02bc90d91130952412400b80d51f8e24da058c00f0161039e0078117023a0bcc16440c78032001c007803906620ccc19a86f101ce04e4063834d03e6070408cc0db0d020a1c08c41f38b1e0c4c08e41c18b16047442f9066833f268c4ce866b130505e613b81698476269208cc377174203a45558aa2818f04e401c800f06621bbc37883350666001c2d880c7091204648a18547023a217c094c313137904660738139018e141406d8039001e0cc4377849d066a0ccc00c800720ea045442f830d062601bc8408aab0f4a024c1388cc0818f04e40738039001e0cc43778645066a0ccc00c81730cc2097404c92fd018e04640498128823304e400389b0818f001c35b85070232036c0b4806f062a0c743438aab0f4a031c2ac416981b6001c1c08335001e024c83c8169063a0c64189827115561a1408e8cc3197a32dc6608cb9197e32ec28d82bd1ed905a606d8681050e2aac3d282b70ab104e601c800f06621bc4003831f0636419a073c039001e0cc437783330032039c0ab834d0a2a04bc3e480c281cf00e400783310dde1bc41998019000e039c097834d02d205e48898139023a162c2c780df062a419a09cc3330072003c19886f1066a001c09c417982d200e400783310de20cd41998007015e045409cc85f027105a601c800f06621bbc3788333000e198412280ad0e0a045409cc31320cd04be288884281cf0cd4199803902e606c40738123869a145406140e7866a0ccc2d88f890216015c33080af022a045c2c5830d01bd015e0568115022e2cec097402782a2003c09c401981ce006432a80270072003c37880570a260d3407485350bae001c09182c90fa240ba091c039001e009c09186f082730b24142811d025f162c06f4123800e406a03dc007033d015e01c800f004e1bc402b807b277d040e27480e902e60c24426890d1c6a3b0c0e28c9481f3003c07c407b8012001c03d40f986261f42074c0070b96504202bc0190caa00e402b8517069a003c1b480270de205cc32b80090b963554871815122b203a47db85d903820cd430882c907fe14ec08e40e98072003c9df86f080af00e400780270de2006432a81730cae02e402b8ab10d3a0d340748047008a1f62076c00706fa0fbc3b58bbe81d3001c01c800f0de2172c0b9801f060e035460385e281cf1a4c00c40d5800e2e1a02bc0070072003c01386f10012015c011807b835a018680d826480af001c01c81730cae006432a856b0d3a0d34097800901720da400780270de2172c02b8fb3044617640e08335009a184416483ff0a76046a02bc5e320d6181c302804f06f203b2013c01900720bcc17381150236164477a4019800e003c01c85cb0dde1bac19882f305ce045408d8591069a144c284850f08d6151c1de86051039001e0078039000e00640048057004e01840f9807b01ce0d3428480d51cee036c06e86ef0dd641c4327867b2485039e0748057004e018400c817300f6195c05a8009001e00e42e5844b088e11340738611003e0de437586f10caa0cf42b581b101db2f2c5c640e980ae009c030807b03e6003c01c860705e21bbc06a834d089a0e6a06ac019000e142434a86b280f701840f98057004e00640048007007201ec07486fb01a903a603081f300ae009c00c8009000e00e40b981e701aa039e030844707d501ee07386fb00f5039e03081f300ae009c00c8009000e00e406ac34d0a12036c06e80978d32193a03dc06100ae009c00c8009000e112c223844d00a2007c1bc8201156a319c36280f91f66036c06c83350cfa4ef2030c019007201842c98509069a025c20b807a812f015c013803900c2164c00c8509069a113400f844b001205cc19e8ab880f700e40308593003214241a6805719ee001c007807b012e02cc073907f01aa127c26c84a681ab125c3de84e2812f01ec02b8027007201842c980190a120d34226801f089600240038173209e178c91c8fb309c60cd42368285021e036203dc057004e00e40308593003214241a6844d003e111c225907500a21a242f1406180ae009c00c8009000e00e42e580db01ba0544087864f00c2481477f40618032002402b8027000e036c06e864f0cf6054473b837f0862112c4104057803200e43d680610d45009e00c8517000e003c01c85cb004e164c069834d0896111c2268057009e045403d86fb0c220b9c04b407b800e009c0698057022e045401c80190a2e164c1a68447089a013c2258009001e04e4206837904022ad403d80ef01aa119c091817881ab02640b980bb0fc2072c3228335036230ea03dc0390b260d34223844d009e112c00c800710de0a6c0fa866324ae127a02bc0390032145c0138593069a1134223844b000e034c2e580ed023a015c098812d05de0bcc175820110de184433182d50482010202bc0390032145c0138593069a1134223800902e6015c03d812b00a21ecc085407b801e015c83f801900122b6c00380270072145c2c9834d0896172c83a80ef015e198c1978b7d040e178a02bc01900122b6c01c8517004e164c1a684470896) (ReplayFast.packedGroup 6 0x3c2e5810d02220b2450080b186261892019c00f007202d4019834d1646072c0e6831302ae162c08c4033816e11c405a809902e616c43ed81dd0a1a1274245849b01621cdc2d18b8302e61cdc119800f0072097c83683310236235428d85470f4a0a6c05e80331bca370c4308ddc8067001c0198ee31e22073c3b54033800e172c1de83c300663bf47828ad51ddd00ce003827300661dac79640bd9b6a3a7c76580331d5902c60b990410a1a16c42388233000e003c01c85cb0cce1a04840831916760a7c08a811b0506097c7cb851b0a8e02fc0a69071077a0f0c92685e5032202c405e900d1d523a9c757833f1d5502f600781731c0237fc702833f1bf902c645388510855006600780390032031c05880c902720d3438980bd022a052407380b520ee02da073c019018e00e40648139069a003c38981432102039c141833b054249b437840e78072031c0648139069a050c286800f0032039c92686f081cf003c00385cb018e032409c80b1017a046c01c8019069a1c4c07381150292050c286814d04d2081c2a383bd223e0f0c32280bf20ee11c41ab866709de1b240b9833d20e21b9431084070c4e179485281910006067c1608d1307c637f2160c361201a1f0498d848c84d3003c01c8268828700640638039019204e41a6800f0e2602c405e81150292046c00385cb028645cc2689055029a151c1de82b90cc21bbc37590710c0a188215cc1730f5e09720a1c019018e00e40648139069a003c05880bd022a001c0af8b0505720cec0a186f10efe235215cc00f027200e4132828305da0b0446a41498a1622b434240bd8072031c0648139069a006400782f30dde02f4288812f0cc22bac0568494817b006401c80c7019204e41a6800f20fe0ae400c8039018e032409c834d001e1c4c17986ef20fe13bc330877f0cce001c2e581730d0a0a7c141825d04ca02fc73b80db0c6e02f431040e7801e032406381390e26199c01c834d09de02c400c80070b9605cc073814902360bcc83f82cd20ee0b4c56d825d04ca2c1431b815f0c4202fc26880bd864a02f2169c2a724d90b3601c800f018e02c40a4811b05e61bbc83f8019019204e41a686610573143492641498572031c0648139001e00e40a485468573006406380c9027200e41a6800f0e261adc10382688293006406380c9027200e41a6800f0e26039c0a4833b05da0ae40a6828311aa4204160c6610efe1baa15cc14905da0cf400780070b960ef488f80c7019204e420f801900720d3438980e7021e199c27780b102e6057c0fe80bf09a2188434286050a061bac05a86450cc21c845ba85e5052e000c0cf8d3d1d463a4c42c8df6833f10b445387b100ee134a0a4c00f018e001c2e583bd003200e437886050c420524003800f018e032401c86f10dde00645828265033e1984390924c833f0a9c2f040e78162001c007803901ce0454179907f0dde081c2a39143033e2ac4582842304a60992103c6b709922a2c2448518833f003c83f80070b960ef43028621029307f410b8728827316742c780e68193006400380390b9604e40cf80c90292165c1a685070a16081c0a686ec840f001c2cb86830b9605cc2fe8a8308da043c05b820705820ae405b800706fa1a0c0b986610ad610e41a589a4858302dc003837d0bca0b042b585d11a590b060b987af054e0972103c207000e0df405b93c9016e05cc2b582b98f5e097415385e4829300640cf868302721e9415b8149033e00643d280c908d6001c1c086830272031c058800f0072172c1a682b905821984169810f07820c2403181d31392278c4e882cd13b1018e0318a6885a700e400787af0de2001c2e5811b0a8e0ef4302902e8583003c01c86ef12360bcc05c87068573003c01c81c10a2a09a692686ea8293067c09c803902a2168c1a640c9833e04e401c814904d2054406480dc84d3067c00c813902921e9400790770d06031c0588173057237946da8dc3057a26a4707826901d20c2215cc19f003204e40a487a5000e0e0400790770d06031c058803902e60adc1a682690a1a144437782f3016a07d4109881b057239846f9823d1d190ae60b9843904e63c141238e12856f03a40aa839d109a00b4761429b800e0e040078037101e398474882bd13e909a6003838100720d34211850d0912144406e81f50426206c1348007070205cc0d0822b04762b044fa42139ba639e41398eee83eb001c1c08173134a1dac6b58eef047638920cfc139018e006401c81470542050c0a48681050e054458a41498b2e248a0a3c2850506035c3404143801e00e419d829f0cc21bba09cc0c7016200640078039022a0bcc3778139069a051c491866102860a7c14284d10505050e01c800f0162045417986ef0cc2051c285850709de191483f80070b9605bc54181f504260a6c0a48143147619ac5204143800e172c0a1805500ba067c96681fc829324cc335893882870be40a492b702850a6e4fd866b13fd050e14d88cd0286000c2fb429b85221a42109c039001e02c408a82f30dde191400389cf116a277c4e489e3122e16141e682131dba443c3ba4213922e001c4e7805500b20b04192888283eb03643418039001e02c408a82f30dde001c322820703ea273c45a89df1392278c93a82ff106e3e8c37f4207806e00c474141f5800e0df453882730ae1))))) (q (q (q (ReplayFast.packedGroup 6 0x7d406289f514c22994031c9b90c9200ea025c039006e006c2c8834d09de043c08980330032001c00785cb02e6098c295864516ea1224238853903ba42042a391fd0f4a0a6c02580630e5e49fc6e540638536003c0e9827313ea299453486ab1e11012e45a89df13c2278c4e488e3079a2bca00dc03700660064007803902e6006c131865d00960d342868ca11706080a025c1570b3a0ddc0e580c8803700dc01980190072197c00d85b10b3a165c1bb846f0f4a032425582ba803700dc00d831b0032172c00383c10066003c01c8173069a02e48fe8139013e0e0423787a5021a018c02583090a1a074c3398e3502d2031a05cc0070d061a1428386171039006e00c865f0b96001c1e08037006600e400d875d069a027c84082d10ad6351c0188d70813f13bc32f8007001e00e48fe8139070211bc3d287071f7e07c402583cd14c2299453488f7137229643249148803700dc086801b0b3a0ddc064401b806e043400c865f0066001c01c834d00361a0c3429081099a13248ec82d1137e01ac058809f0eb62112058c17305de01141bd401b821a172c00383c1001e05cc8fe8139070211bc3d2806300960c2428686731c6a006c11d80c68097001c1c0865f03e22f040fa4037800e003c2e58037022e047450082e501620b2201bc0330032001c00780390b9605cc025858b0a7224440cf834d0cba098c1688037017215ac088814109a2132c2a383bd242a027c18a93bd0bc9027e0b982630366027c09f414182e600cc00c804b0a7219741318039033e162c1a682d1006e02e42b58007001e172c14392690bca132441e82970a8e01bc00f83bd008e024a05cc00706fa1e3201bc04b0a7200640b980330cba098c16880070072067c1be878d003200cc02585390072067c2c5834d0172036432e81731222098c1688007001e172c2b58111029600dc2f284c90a8e1d041de813f242a027c10b831d0c2e07f430783cf00d100de0b98263007605042e98167006d02e606c81730cba098c16884ef0b1610d4003800f0b961a0c0b78a830172031c0a5814302f300dc7478167857a397a0a5ca2f116d050e2e9803a8283003c0b98f071bc605e471f40c78d0605cc32e8263001e031c21c89df13c227244f189a50c921aac6c040c78cba003c01b8d351a5234e415e880a817305cc13181110ad602e401a81c3000e273c4f089e31396238c16f855d0b0a10dc7e940b9817200a40158d40817305cc1318c21184a307c21c89a4809700cc00c80db009602e40638aab0d0a052c342800f237a163c08a88d5066246ca063c501050e045434080c7236502e600c80330096036c05c8501050e49a408a868102620c6439082650542179208cc17304c6001c1c089411ab6084205cc0190066012c06d8007070200e40b98aab0d0a02e408a8a81237a04643d2834d1ba6343c6e18d930a1a08ec242881a81731a1455580190066012c06d80070702003c0b98111026202e42c7872111aa0ccc12e865f01ce2be41f340e7800e05cc3b5881b1a0227f468e81a0817b001c1c08173096102e63428aab01b6001c1c08019001e00e408c87a5069a374c6da8de51b86143415e89c713ce0dbc4fa404b81b6003c01c81730cba11ac13180bd00962aac34280b901ce04643d285471bba383c6f08f7115a226d2073c11102e6098c003800f0b96163c3e88fad077a3dc403780470e8209c46548d00809705cc32e826308d6001c00780390b9614041439269022a1a04098858f0632151c13283bd1ee2012c02380691f8e09c40d981411952333a05ec0db017a140414381150d0247b4063c3190ee502f606d800f15561a1405c91ed02220cc417780e681731a140b98263022a1c1c8de87a480670064007803902e600cc096812b017a031c087814302ce197405c904f20820a7c19981e301b2067c555868501cf039c8d287a4833f162c7b04167828600cc063810f0072143429c872102320d320a1c1430bc9051e0038091226201ba0a1c033018e043c05e812b025a006400381730286088c1bd809300de051c29c865d01720a9c8274147801e036c41e8aab0d0a039c3d2858f1f59050e01980c7021e02f4095812d0132001c0b98069003e0a5c7e287c901b209c41a182a703c602e429c8aab0d0a32ec65a8cb910ee08f40f740c7817a00cc0968019001e00e40b9811d018e47f42ce831f069a050c0af84d119ae037482a8265209e14340a38873052d051e05e811d001e031c8fe831f0b3a050c0af8039069a13440199055025a1ca41324143801e031c05e811d0b3a0c7c01c834d23fa001c019812d160a09940a186852102141c5c180b8828700cc0968007018e02f408e859d063e2c141328039069a0a8414f88ed0171031e05e811d0072031c0b381430d021a0c2cb8147069a0a840cdc5070bc9059e05e8ad3000e05262e586ec828702f408e80c7006604ac0968019000e00e414380c9069a057c09c83810ec21e94031814307ca039c0ff834303a6080c45a89df1392278c4ec89a502ce3df20a1c287001e05cc13281e30d42039c3398e3503a627844e489e30d5600ec76c9057194904e600385050ef1039e00781731bca36d46e18d93186e0af40e2896681930a1c08e85970f4a0ada063c0330256006401c8333066a055c0a98203069a024c05c850d033502f6019812d000e) (q (ReplayFast.packedGroup 6 0xe4041834d02a2055c0aa859d0b2e010c1418381012e175c8358bcb07de278c4ec89c90ed61abc6014097800e38b2041c04b023a046c019801b001200640b985090a1e11bc04180970d3a413a04bc00902e6029c289850f06d2001c1be8509001e05cc331869923fa0a1c5b1809704222f443b580e7070e073c7704097850e0da4003837d136a22cc562881b09b6342a041c509000e16c400785cb15a6037471983708097006c00480390092012c2c8834d0106025c2d140838096043c00d80390b220d340198019010501de05b81730cc615ac03b81191a6a065c6904083800e003c2e580830c4a1a648fe40838a1e02dc2898009000e05cc962805f160a007c0d88bcb00ee1a741314077816e198c2b58bb0809700e400d80490012001c2e5811501b601dc14180830b1e189430e85d90436175c0118265009604c433640838072006c02480db001201dc1418aab0066003c1a685130a1e027c0418713068102ce0078d9f102a366203bc00713620cd401c801b0092036c00385cb00ee163c18c831d069a2aac28986210bb2485c011827114e5020e289850f06d2003c34a8acd1bc636cc15e8dc080ef0cd401c801b0092036c00385cb006e0c54025861c8093162c024404b803617643438aab0bae485c0118bcb01d900de00389bc8067006c0048039006e143c1a686450d4a010c019804b016a04b4003800f00ee04745008129059101de01c801b006e143c1a6864500121a9402180070a72163c06d868705060c544de40438196001c6bd8042809702cc8368b22808705440ab8155050623f201bc0370c8a006c0048019001e05cc827809f04c6020c4e188b3136a13f42aa80b91af234c46a18d530d961b3415e8d75135201dc02188e1207a1d943fd80c500960a3c13986b0818b001c4d9800922ee140482e89b9017e199c2bf84c2808705cc131800f021a0b94021874080ef05cc13189c3136a15541ab807709021fe447040b982e6191413189b50012001c01c84790172353469483690a26423c1a68d7b075102e60b9864504c600644e1809f017226d423c80c70d96001c06281251a8a0dac8a083f91a8200ac61140c782e6098c0078d651a720da42ee8941219e065c5da40c582e6191413189b508f2001c4d980390b960af4117879d1ed200c406283c10a76146c1a684650a260dd41be83691ab9031600480070072357c69783690baa144c8478d671af60d3205cc1730c8a098c4da8007001e344c69283c50d96347c8a080311a35020e00d80090c8a05cc82780370c8a02e411e8d29007205cc2e985d50106356205cc645007205cc68885d31a461754041c53f042100de322801b0032001c00785cb02e6026413180330ad6027c01b8a51136a08fc1238df51c2a3834365824100ee381c93f849080ef172c1b4836b242a175c30740378036191404c8033013e00640b98263006e012c23f847d11de006c04f800900ee020c352409f807211b429b804908d5020e459801b007201dc1a680830b16163c34340838cce001c4d98009001e020c2cb8b7d023a244c4e28a010182310a041c70d0d0d01de00385130a120df41b4881b1e1900de322801b0012001c8bb803701b60534327867b0291012e4d289e10c9a2742019c0090072143c019834d0956135435240378036002400385cb050e0a0c33d83ec806700e4287834d0a6e12aa00dc019007200cc01b801b04ce0c5c0258501050e0a0c19d82a1053e01dc0aa834d010623b4168408389de197c333809f11da020a04fc00f02e6355c6a38d351b02348415e89fb116e25140cb8846810700e42b5814b021e41d423693230336020c063800f0172031404f8c0e8173001c1c08dc11dda3bec5fa84bb01c6231204fc083018e031415e8bee8107003c0b98e111c7e0af47004077850e46748ec86808097006c13380370066006400385cb029a035c1c0804b04fe01dc32e82b905a2027c041856b021e04341e0814b0172031e00781788173020c00380b9018e08ec06289b317522ffc2058c08818f05cc9988cce818b065c56140b98baa3bb2041c0831a8d027e03b801b007200dc0a8834d01ae0ebc28c4083805a32c203bc0370036054406b804b04fe199c01c834d09de001c05f8033003210d40b9850d013e098c10186450bee000c04180c500ee231445f88bb119e02e445040c5886a001c51d890114c2284c53e80b98afe15743da409f8036012c3338039006e05441a684ef000e035c1c0814d062e00cc00c81730cbe07c405c832524c6007c5e58bd1013d02e6003801b006e035c1c080330032197c0f8815100720d34277814d017e172c0b986210172008c08c906b0532083c0758bd10ebe26cc4c088810e56168205cc007003600dc06b83810066006432f81f10096199c01c8151069a13bc0a680bf062e05cc14b8fe7044a000c00f8093006a04c404f8211052a3114075809b0ece34aa04fc007103626cc4e089ab053a10dc801404b806e0534003800f0b96012a00dc037000e003c01c85cb003605440a680dd069a1344025d1fd0dd9006e01b80330032003c01c801b0a36043c2c8834d0096197c04f86852102132425982d10ad6351c6c08f591aae3fa46bb409f809600e401b801b0b220d3408781130066006400791fd013e14e42b580c6813f197c00383810f4a1c1c28681f1017a) (ReplayFast.packedGroup 6 0x9d41e840578b624ddc02b403780f600da00cc0330076006c02190b10d0a006428885150382091416880bd03ea3a341398f0480f700cc01d801b008642c434280150032003c7e38a9d020e444c54c865f0b6214541688fad01860da43d286df053607d42418f048087009c00a801b000e00e42e580fb01fa0d34021907100f6167418d861d0436099203dc015008641c401c8027003603f41a680e9007600cc00c80070b96015c343861d064e2c8c05680af0cc62edc3d282d1109a3d12021c039004e006c07e834d000e172c021807b1522045a03dc039004e006c07e875d0699017e13a82731bb1010e01c8027003603f41a680fb003202b409680af0cc6017c086859d008616445db80c880bf001c2e5862500af003c0f9891e8077005400385cb06e2006c151802700720c6414180f701a20d342c7811d022e01dc2e340278066006c013803b1aaa1a043428319011900ee01380070066005401c85cb20aa00ec02b834d0086037c08e858f06e1015e00d85170a2a0bf201dc01b007205cc03b8fb7024601dc01d8033004e415400d85b10086042c06f80570b8e02ea01dc033004e41540038015003600e42e58511243a0d3405780431646045c06f80770b1e2a12013c033003600e40138511069a00ec0a880df124e0a8c82e80af164500ee28885271f122a0459140278036009c01d8f89021208a201dc0190036009c6aa865d050e00cc0b9833315020aa4156805f05a21e946068e3d0076323c7464027806611ac00d8007001e00e42e580270a2a0d3407481510ae6037c151905d0fa21892013c01b007201ec19a833d0686009c114834c80f700cc00a80070b96209c031c007001e172c0a8814f07d1016e003800f0b96188430e91fd0ae500ce00d8007001e00e42e5850b069a165c2c58595023a280431240158036001c0078039002a142c1a685970b1601bc00bca010239005600d800700720e0400a8515069a055406a806f002e08643368033168a15cc82a89270306015c144812b01760b8c7e1805280673e240828a810511005600d8019000e00e401980150012145c1a685751646055406a811d00de153c2c7805b176e15cc40290b080b7001c03780b100aa199c343831503060a0c16582eb017e016c38b80830122012c48e8a1913ce1aac35f40158066006c0038039002a1a1434082a306320a0c569814d15ba42242c7811503060d3409880f7028d00560038063002a054c037401580c60c5418e801480c700cc00d805f002a0a8c3278ae2802b1e9400a405f801e47f4389858f0239005600c8b4500be00cc00d801513ea29840318a890cba290c323803a80c7298432f8062802b2d1401980070702006c01c817310ce0d340748b2302aa035418480b11172047400a85371636074c41a8e3480bf001c1c08a3d14ca28544f08a7d06de19bc1094033806601dc540801b0032001c00780390b9601ec2808685012618943d2830f0f160b2432f82e505c6025c089815500be0f041a6804d0a2242e416883791945025e00380331502006c034854f0bc9024e003800f23fa46f4500806e80f700cc54080070036053456e857321121a042a786170bc500ce03b8a8100aa006c00c8007001e00e428b834d0aea024c0aa85d900de0c3c50086170f160b2408882cb05c600cc280905d017e199c02d87170106024402589ab123a28644a3807b12d102460038a41124a26cc4a5807b12d9020e4958a69137225cc4a8807b82c6051418582930412432202dc007147a2854532804b89e608e2019c0390036145c1a6853702aa03a4003838100aa00645a28ffb0d0e355404c80bb0d4a42cc23884a507961914203820d05ba157481e87650ed21f7c7cd804b00660c24081890d1f922882019c00707022b1414680330495012e00389cf139605844ea403384ee09d4059401b8032001c01c85cb02e6006c00480330096016c2ec8077036217740f5807b0e3e024c2d4834d0c1e1424287869d1e2a1a6473b809f20da413c203905d040209045628f4e80f7006c02d804b000e17642e586df0c4101de00781be80b7012c019801b0032001c01c808300b60d34284850f012201dc037869900f501de0488023001e0c3c50081cb022201da048c023001e043408981cd00ed01ee00d803900b60d34284804b0012417406e850f013e020c011800706fa339455580ed179610442108091012a203c97e8219033a3ddc5e0405b8106008c003837d0096006c00485cb00f641745d085e3012e0c9c8358bcb07de273c441898300b62e94617876a812f012c00d800900f641745d080e90106008c003837d001e00e40aa806f1402012429b8aab01da0c242088a77084101ee025801b0012001c0078039008601ec03780931402185c02480db046d01ee00d80090086020c011804b0066001c03d832720d62f2c13886931751020e025801b0072144c1a685d70106024e003800f0b960554034806f1402163c8bc40838036012c2eb8007001e172c04188750591020e025800706260c3c4de404b803600e4025811d0106029c1a6859d0126008c2eb80968127006c0258083014e002408e8039069a05540ab811b0bba06b400f82650262024a053c11d000e003c2e5851300461a642ec91fd0c39020e00d8009010617647d98217000e1fda041c04b023a001c00d8009001e))) (q (ReplayFast.packedGroup 6 0x404c25282c30c064f42013c3ab004d01ee11e84791ed501e623d918a80ef08ec1164005800a0932031c00522ad01860028f9280b700148914057800a40da021c0051f0d010600285ce807f0f1c23a847110ca3fd436482330f7900ee39980128073001486c4001800a000201bca9b0fd100ce0ac8066804f42f401180f71161006e0028f8e80330cec7c54017800a1dea00ac2c304ba4e52007c19704e64ae2004c00527ed001e939801e800b172c0038015086616cc2df8017000a000c00c844f08a2114c1be800f0012015400d861d249a13fc01f8f430c52221c44588910972207a004c005002a006422784530042114400385cb0646005400c8009004e00142278453003e0084156800700c10026013800f000a005400c844f08a6007c00b85bf00420ab4083800902e621ac6e4821d03c9003e00280150032113c229802108a200cc00780390be6006c01386f1006e085c10e8ae8806f00e42f9800f0036009c3788005002a00642278453003e008415684510066001c2e5817304ca07948058ae8804f006483880368037001400a8019089e114c00f80170b7e008415681070132001c1be84510012000c2d9800f0072172c02a806b00d2085c18d82650c3a090c165812d1f5a13fc349803f0dd61c6c7a188871116226c43888910aba0594090876f23b9006600d80070032172c310861d063a001440380148037001c00c8005002a0eb422d4009802a006c31c80088037001400a83ad0076000c00b85bf0b6610cc00385cb08a2114c121801b00aa187427f803f1e86221c4458027112100fe0028015075a000c2198007142228e452e802782c21f8c196401b802a1144002801b000e172c0138037800e005422887f6801300dc01a80050066005400385cb02e600244c48f79007e023c0428026807f00d4900817303ce001c007837920fe28a401f8069021a043c4f58a230d5a09e201fd2010066262400b80150b66001c0b992c504f6072201bc035000e172c0b983c3006e0fdc0f340378786002400385cb077a00d40028003002a003c308803708b60de41d2907f1f4e25f44b6887b12f200fc02a806900f20434087873d12ce25dc4018578807f00cc4af80070b960f0c1de8017002a16cc3d592c503d100de2e583c30c22002400383bd000a00cc00a8457011e02141b38fa712be009e80581fc801300d40028017002a16cc007803902e617cc0f382010de241fc173833106f20454042815e800b005431c8017002a16cc2198007001e172c0b986210c3a3eb433380051f8a20f410b803700aa3ecc19d800915020a9c12185df08ae135c17a8027006a014402782bf021e17cc01f80410c524534411886d269a2262020cff7002a10cc00388cb147229d43458a6c807f28948a68888804f00ec00b80150d0a1d542ef83a308ae001c2e58243077a199c219800f007205cc0f18f790de208043de8027008208d416b88bd144a2224513820b0b69009e32c85fe800b00544008037007e010c00385cb0c42005c00a85b3258a187418e800f20e20b2408e9267007205cc5e58005089e0ef401380510c22151c0e486f1066e09ec1008fa710d5010e00385cb0c3a188418e803f24ce41c400a800f0072178c22780510c221bc41008ba7005a2fb201fc015000e172c01f83b5077900fe01f8007002a021c00785b30b96188430e8fad063a00e40b980431796113c91b85e1160e002413292c71216079c375800504021c941bc8fa7025a0bac12089ae808700fc00a85e3089e0054043800f0b66001c2e586210c3a3eb418e803902e648dc2f0800904ca4b1c48581e70dd608045f680290e4900fe00a808700aa001c2e5862112ae21e47a1887912ae00542e581731796113c4a48249000a00fc2f984ed1ef100fe0b98920806707b4019403b802a001c8794037802e00542df8f891aaa196a00bc0150c72005c00a85b3000e003c2e5861d0c423eb418e8037029a07f410b803b01ba19e40de4005915621ec002893a807700542d9800f1c6606f201bc017001e2a3c06d4027800e003c2e5861d0c4241c418e82c924ce047408a805123d9005e00b80198c72005200bc027003200542d98007001e00e42e5861d0c420c7438984d9006e422422983bd0a8e005a01bc0070b9618740078621063a00542d987130cf23f1c16c40278032037c0138007002a18f422c806924c200ce00a800717bd009e00c80df0546005400385b3001e172c30e8e3305b1006605f80150b7e0534068814f01a60064013833d068601dc31e810b00b60054003800f0072172c0b986670eda18847e292671b92178c22786110de208040198cff03921f9c4b340338b96184400383bd1b9200cc1bc8b088067172c3088007077a37241c08015086605cc05680af021e0dac01f872500820b5c0bb8aef1f4e07847154027800e053c0a6801503fa2f7a00cc0d3029e03440a680ef00321a1c0318015000e172c31e861c8037190c00a4019800e0e0400a85b3001e00e42e588d5165a1db4310907103fa499c10b8825089e014430890750de209b200ac039003600cc013803b002a037c07b898a802b00ec013800700660e0400a801b001e00e42e58173008642c4342807b006e476402b834d0e262a2c2888515025e0064198831301f209141b48ac5022a0ef41089075242a011c3b5884504e2) (q (ReplayFast.packedGroup 6 0x490c0f78ff90e1210c422381648223044492140b18e0217b488e80b1031102f608c830f03ba02f447f8184822304640fd81f903ae04420ffc3f1207107560ea8b711652053c14441f587f2267a0e8c1d703a107ce97e877722b107c6319918683df3fe42cc924283d717549f341e98baa003a0f3c5d527c1078e0158eb0801f00c400740278356009a0e6c5d3039a38920f0c5d51e4d048619d8120828f16fc0a341dd82322a4a0d4c355208d04660d4811883a715840e7c0090a8d07260a78264819f033c66281c925b101c62d78070838b0fd4250836a819f073c067841f0389073e01693f2839b1754a0240879f964a8404340198c66179c3ec860f230e461417980188397218c64b41c9883e332a0e2c02f26c5033697e80cd22b1070e2728684838300c475941bd83ca4bb400c41b5868641047c541b38ace0ff20cac5e90329068e8ac8511179d068612c90a8833f00bc66f419d829a0452090c533165204820cdc253172d06563708ec883271e7c133807682ff00c475d40bb8176157c7a8417d82aa151a0bcc561009d05ce16482e1003105be75980311e4505a60188e1e82cf01f4987416583ae18420b1c11d0b8e045a0b0c47d262d057e84b93d105861bc20abc5650a8d052e1f88dea829303dc2688e76828f114c1dd9088828b17ac20a83df0779050e2a385650229021e04387d8828315842b2935c826b4ecc62b80291c91048609a811a823f047c11d8120827f068c0c2413980624d82097cd41047e3b02094c23b1a5d048e11190a4824308fc6f8411f9a2208f469a4119849e061a088d0df0311042618782c882070a447da40fd86661c12071c50d06c5035e2f48d908147119c05140d188921bf205ec2171011027e226852c801b05d400640978b6205ba024c0491ff501c62d992d480c33724987403f835e4a6201dc5d5017900462ea800f80523212006c05b0072002401f800d00c201c400780970baa00c4056400f81ce0024007809f0062065c00d8eb3070e00ac6328011078640441ae82330f7e00ec5e740c98056319204fc031003617540158c610256174c75c8701013e3adc071823d0191027e349938f0d0612cc1338aa11405003e007807b8036035a007c09f0baa006c2e98029190a01ec794812b017e003c38080cb046608f48ac8f27093a218c424938e80f73734642814d02560a2408b82b5058e146c869807b01e23c9c1298bce813f005c068407180e21754018801b17d101c62ea90f910c5018603085d5013d00460cb812b22ba013c0dd80710022432a04fc031013d03a60158c5c81c70edc23c80c780363ada030c5d5001202a2006c03f0012003407180611e2600c475340618baa0024063819701d203f499685d30f0a1e0401887c510223acc765835100c23b1c87f874b024903f600480e90062350a074c0171e45038e00680091de1031e5f580311809003601f800d01d2175406380e7022203f40188ea30476065c3db8ac3001e3ab413380e31b5503f600b8d5c81d300fc0069355018f039c0048bf91abe3b6c063823b032e1edc561800f1e32099c6e280e389c22d12006c5d5001a00c400680e3002e03a469f40e3802e3a52006c03f00121a9c00680fd002e2fec6b38b7f16f6065c23d80e3265903f607380091dce2fcc6a88351032e11ec0308ef3038e4dc480240e180363212006c6a7001903263c2817c807f032401f8031012f006c1c2403f819200c401f409382564d7201fc03f0123006c04b403f8baa038406480e70122000400d802b18c204ac049807d0196372402781bb07862e2408c8eb501de36b4272827320c63adc01f8eb9050e12f44eb40e18036030a064c5d50191032e29e8155022d032604880e7003600240758f0b1dce00a4642812b012601f4027804d078606ec08c80ef1b9a09cc83190610ba63c9c1198f290e021ef407e81090dba0792048c5d5012204a404880310242027c0748122813f006c74a409181ce00242ea86a7001a024406580a90476027c00d8f228153006c773409f815a040c04f847b00362dfc6e68ee716f609cc06490ae813f11ec0a6812f02fe12bc3c283830e9a3da405580a9023e038408b871f0a36027a097c1b500362dfc7738b7b045e03243ce40918d4e00a4006c00d1d4a3a5c75e8b5b01223502096c03118c104a6018801b1d65048e00d8ea28243006c69f411980fa401c38f411180622f9a085c23b1ad504261e5841b085e0d345c490f0820b0e5c7734103a716359a07ec1ad1bb503e62ea8d6681db17549e740eb80363ac2073c0eb0012035606a80310036039a075c0d50baa006c66f40e988f608ec1db87850f3a2e02073c5d519e1038e064878481ab00b401780d4812308ec23d80c90f0a1e74996817f032a064c04840d78baa3c8a06ac00901a503263e28f6906c20d7c23080c908c5005e2f6801681a7006c068c5d51d610246116822f04de0242065c01b1acd03262bb854d09e610f41c740c78baa3c2a062d159179e0fe490840c38baa3a52058c5ed0e024d7c05840bd80623a5205cc447086102d62f687010ffa3f7a059c2811f0502c638085ed1c4602be36185630de502b600d8f0a814f11ec23c8d70813f3dd461540978baa3aca049c3af01fa1c7a048c2cf0a49023e1a88062811b18e421840878c621372042d0ff167e194a041c34f0082) (ReplayFast.packedGroup 6 0x59435a417f88e20604419416b8192391a09cc21f215904be016939d1c9104b674185d11ce1047e15482ad030d041614f872681f312b407440c193ae231c060892c81d313a4419880f1489026e1319323003a033c54a800d106626dc46188f5023e026c69440d580fa053484480850c56106c069c14116e503260028df9001a3aea063c25b2729030e0168b0e81570afc028403b803600ea054c4a725f900ee004803a814f17bc9ea40a39eae024c8ac841b036500ee2ea8428802f05040428546801f005c5b89387027d0016004801b001e001401d80f8810f1a4c1a780a710c61c3c937815f271e1a0c1198471157900ee00d800f000a17549ad400f803600ec00781ea80230c54969400f801e00ec00885d51dce3ac488480a70d260cd438786830d02099c1868281062a12cc6e680871e56218c01c892f02d63c2c791851b014611ec7b281b7131d021e008800f221200ec7738eb1000a3ea4016879719e23e8404393b517f5029e8848b71016206240d288e88077003c01d8011125e00e405380310baa3a8c75a8eb3078e11ec81584b328020ca2053c5ed0db2077c564403b80761754018819e807717540bf8011001e442401d85d5008606a405391f104ae0744119800500623acc751852308f602a47b587e9056a1d1c0a983490155029e0bf80311d6a3acc03c8ea2810f48ec5b881df010e01f4019408580fa10bc5c3402b805604b200bc1a704a100462ea8011005217540f1401183ae3182007c0090022034c0538011001e00142ea80171a7a34fc1a8805b10c6350c6a580c3018d005e0078005002e004402d80a7000a04942ea80c901aa006c2ea83291d6e3ad4759823f2122462c04287c308d23aea06ace951d363a641a8918b10c63a82064cea91d263aac7538ea3047e0d4497288631d5d029e00885d5014e0e8475840a78baa001400880a7074234fa053c01100b6003c0fa85d5014e0d3c1d085d51d6a3adc7598863047e11f49728eba814f0e8474a401181aa003c00880310036001402d84ad0baa07ac7738f271ace3c2c791847f047e029c38088630bda26dc79980c91c461b0c28d86c91205032659d89f91651029e7938f2b01861c647924017a3e249940ef82a704c20bb406185e91591004600781f5069e17540028031020a016c1d085d51e4a3c9c6b38f2310c608fc23e87191e55003e00780110baa005c0478eb0802f004400785d5011e4f7a008c00f0062023c008400f801e175405380c9002e3ac2064c00f01920d4486e40c9814e17549ef40a7801e1a9c01881e906a200a40e5400f801e001402d80a7024a03a4064812f1d8a3b0475e8c631d7e3a9498f83d516850326064802b18d6319c8c58c5e814f001409c8031037200a463c8c2b192e324c64880a7127d06e67898f391e7a3cdc6b6823f08fe1c62007c1b90baa0e8400741d7806232120dcc3a103cd021e0d58167010d063e03e80e183f6009e0a98066804b009c01280e0806f11f401b933c82df0c3c09fc26516e204fa070cb1101c1021e0d5923b222246bc043907305524c120abc067029a4c3a075c94f13a6062c4c740e1835648ec1d591af20e60082056c52326b102a67598d3f1d764f047584087830a46bc839801c800b06a4002407b8642047408a871102ad001642780048033096c9374005800a006412d80870ba601ec7b980e103be49bc0188f3a80f7021c00c825b000a174c2ea807a810f006407085d30baa021c0028f7303be096c93785d50ba600c400d8f28810f00147b981df04b6010c93780871d863ab47688523078e4b5c8c7407b9d9601ec75940918e1e1f42043ced91d7601ee047926e8033021c018807b010e00c405680870122038405480190036078200cd1f10466077c002847901d6175400c8ee681d7059415e816f1ed502a62ea80a900363c9a054c5d5015202b423c8087012203840b2800500860af435a851b1ed60d1411986cb005a06240758cf88123021c01880050baa006c79540878122021c05680e1000a034c06381df23e208cc2ea818f03be006475b418f8a4611e48df87f107861b249e540c78a461754063928d00363ad2043c0e102ca02b40028ecd1d8a3b5c0c78ed303be175475d8019a476021c00c418fa51a05be28d86b482cb09540ed8188815b02b401880430baa2aec75140c383be030c8f840ad8086175405640eba2b22f3c095811922222dc40a98f8b01e6129c2af811681d303a474b40e18baa03ac018802901c103ae075802b00363182061c5e703e1010634a8660800b24bc55d80410baa030c002842881a3099459480bd82a60a22020cabb008102c65b88184815f02bc3634041808202c42ea83290ba60014058885c806707ec01940b1a20e069412d8119272a1a4c24e917d11a61c041328683050211cc912816a808317b40588353008102c62ea80bd022202c205ec0090baa05bc2ea81190086080c0b281ed017a075c80d870906360c547d582010bda1a9c021866710c6388c7c186830d86146c7dc84b301a215243ec8465277e06ec3f587ed03223e643c4878f122a063c11589ed13e606e44f483591d45080e2ea80b181620ca42e9885c84031a94936924d035611241d841d783ae436c0fe40b1823202c405e8fdf0c762ca20eec2c721a5044608c81110e12075c0c28189034a437a0b2c6330bda)))) (q (q (ReplayFast.packedGroup 6 0x1c02882ad043a0722087c065002e046c09981310b92005408e91991fba043443f802f06aa0d3c01a8055083642b40a9834d2666263c419810f00a203a4132821d02ad03a60e5805f00d603a2087c34f06a60ff42f9914d1336147c31b919f04c9005e032810d002a0d541a78353006a044c20d80670282005c08786a711be013402783fd0be6182c09389a082271634032810d002a00bc1aa834f06a20d4c7d58fb90862477c02785bb004204ac9d48547015605fc4c7410d86a20d4c045807d013e03b6076843080cb00bc1a9806500fa06ca032c015021a0d442e4835300ce3eac03281310266044c028815b0c3e0c4c2128021003e0ab45af415ba5e6185492181e482270d441a98067069e111c1fe81ef086101960328116821b0d442e48353006a027c8cc83110226043443f804d009e265c46f82e3088e1544164843100aa049430f899b0d76171416f89a0824b0d3c2e483530c2a147c36040d382560d441a981710b1a0194045902680cb0d4402780671f7100561aa834f06a6019400a8125085e106c0fc812b01260a240b880d307fa074c0e883bb187a3d42092c065002a056c0fe80890249056e1878288824b019400a92671b9101961a883530636027c032859b24ce123c218401586a20d4c00a808b011201f40fe8431061e03b62c6811c802b00bc1aa834f06a600542d785b30b6210bc2c684a9019e41c408e830f059207f49338343042e014412e83fd02fe03b200ac6190c3600bc1aa834f06a217241a981251f56477c83884310042007c00385bb088e0ab410b926301be12a4055826523ca17cc30682f7002a20cc3778929111e292c52b86a70b12169a092c61b005e0d541a9841b03f207ec069862b02ce005c09282650396056a092c1950249056e999810100be07840ad4167a66600bc08e826b03a2075c594810100be056e06c868301d1034e2dc80d2829307ac074412991e2066451f410b8252396207cc355069e0d4407c40e986aa0d3c1a8866101d1026e0118355069e026c256850d2719026e00e808b005e0d541a786611066026c076c9b7129e05dc4b840d581ea0d541a880dd01b231c459e85b90dcd00be07680e7005e052406a40ed81ce01f401780ed01ea03dc085814d02770d541a8806901be164c27140ed80fa4c8c38f80ed23c60374042810b836e0a12076c15b1e7e01a2023c04715bd03861aa834f095a4ea425485670ad2014c904865e810b03d415080dc80f740641188e6a807f01ec042826504fe1a6c129803f06ee03341cc915c810b03bc1a785c906a60cec0d0813705da413c02680530116159c56483fc80f703bc854826504fe1a6c9f540478cc20bb432e402f808e00bc073806b86aa0d4402f81e10d0a0ddc27287e50f99017e15782b1264500be2e983510ae20d54143835109d2011c2ea8eef1c4a09cc4eb802f035e072c99189a701f6042a023c35506a2011c143806b00be174c03d8a4706aa0d441a985d51dde3cd479482730a46005c4ed405f86aa011c143835109d2017c4eb85d3005f0d441aa807b148e0d441a984bb19ea00bc794407b86a215c202fc35300f609d402f407b86a203b202fc05f04e600bc660406b81ce01f407080e7001a01ec1aa807d00aa1a9c1a8804709d2000c0ec808500d6078c10a833903ca236c098812105e204942df844f08a2001c04c8f510c8a227409d88f911e20dbc475408581ce01f404285bf0892111c0498006810b039c006807b03b20214092c34f06a60cf446d812107f90216073800d00f6076403e80550d4e011c143834f0b920d4c001826503f2087411081670c3e026409580a3034a097c35d8645113a04ec46f88d90316239203dc07d00aa0d541a78353006a2b649908dc90ade04c40b3818f04ca479c112808508360d341fe93330be6035c1e2888f229a292a023c35506a2079c02380cf00fa3d5c0338153050601060508701050601f403d8040808f079c1aa8351001a011c03e8f5700ce054c141807b014201060f4841b0c2a01f4141807b069e17241a9826505921ad408d816704ba04cc10e8b2515b24ccc1fe860f00821bba023c00d03ce0d542e48353008e0a0c8758319061a0c5c099811d1d0e151a023c00d06aa0d4447e804701d60994044826b00f701ec099817880f70d541a9807a81d70d541a98131022a045c17180530ac201ee2a38f490b161a1a023c35506a223f400681e7069e17241a9833100f60c4c34186870a121d5498092250d6a045c85884a903d6011c54a81ed004603ac34985d71a160494308803b11f609cc0e3896483db09740068355069e17242ec86930c221bbc0f688fb1a1604940e3803b04e625920f6c9b7143e294c52585f50f9d07ae00385dd261d04260f5810883cf079c0734109a0e20424030c1ed03fa499c044821700c107b61aa8351062a1c3c18d80110d0e0474284922483cf079c0f5c35506a607e40fd801704ca07a60988b412641079e1aa83510e0207e40fd826516520a0c09880a10229078e1a8835306e5075e0eb81e185460a8499141d7861a171c13282e32641074603e82e103961e2c3c8826483970aa4153932283730bac99041b7862a0c5c03341b3825e067a0d4c1a9006239148aa8de6835337b48aa8e64834b0d0c1a7835302364d748708561088e07641fe419f801233620c3c51b0303) (q (ReplayFast.packedGroup 6 0x452003c5c90e02004400a80070d8d0046380800306a217241a98011016a1894711817b08620b9c61780b3027d0056001907102dd001e0018007002241c418d813e800f001c008c3510b920d4c38080b50c4a163421840078b92000c8388701027e1b0c0088281007a158c3988049011619dc828400386aa0d3c2e48353000e000c00a8055003a189430e821b03fa498418d8011061e1a1c04b802109be008c363870b0ac6147c2eb834d011618d400b402386aa0d4c0114021800e0074001801500aa1724312861d043607f4187833300c1007600a805500061c3c380870d003a0224010804704ca00bc1418050805f000c387801d01121c34010804704ca022c00a8007005e03bc07b834d027a00fc08d813d00aa033c1aa834f06a20d4c17182e105ce014c2b3805c807f01540678355069e0d441a985611606158c01f805c80a34764075404786aa0d4407a81010d360a8c0e1402180061c34380870f002a01541aa8353008e0cec164802104fe4764011c1430239008600187010e1e011c19d82c90d360084011801d0112172400380510c421c3434286410c660794099811b0ac2014a023c0210046007404480030e1a1c3c1328047034204dc85480b71f2e0e64029404780061c3c00e808904ca0084011870d008e098c01f83990585011e001870f003a022413280210046172400380510c421c3400a8055019e00bc1aa834f06a20d4c098805f00a60bc42eb83af0f7a0384023405f80aa033c1aa834f06a20d4c28f839900bb198c023c833136e28c4108840b0215008600e80890116172400380510c42000c38687010e1e0d541a783530c6606bc13280210b72151c1fe813100be014a01fd20923550086001870f003a02240d782650b92001c02886210bb2022c3868667005e0d3409e803f00420a0a01fc0030e1e007404481af04ca022c386834d027a172400380510c421764333802f0d0a2124010c0bf004200fc38e8bce80430d541a780e1008e20cc13188f5149e230c78d8850803b172400380510c42008402e801c8043172400380510c42000c387834f06a64d5c087802104ca4b1c31c863307fa04f42b0804d00bf2d7c08d405d8b92001c028862100061c3428a86330c7643dc22a834d164e15bc41c804c80a3000c386870f002a01540fe8217042a01740448021009a014428a844f01490056003802f033e01f484480071eae07ec03e806900060d541a8806b0506028438081088007001c017835506a200d4001801500aa01f47ab805f09d20a1c4078a3513ae224c21d80750e7a3e8c3ef806714d6185c7a18a5e80cf161418286ff0ba2103a02fc007002a01f484440598632019c06f80f72109005602c8015000e0d541a885c900be0cd41a18089035a18ec39482850042188428983ad042a421402680df0266262a02fc015000e172402f8621063a07f202fc059002a0d541a886170c72017c07b80f5210a01cc18f831901bd01ce1aa8351210a1724142826501be46648fe81210699017e3198639002a185c02f8059005e0d541a783510b920d4c001806700e646648fe807b01aa03741329085195a048409884ef0a12011c1fe883304c6287c4db88c311ea156c35e407b802a47f402c806700be033c14282a5053e4674042809a80e7005402c806700be033c06c80db050a0a9414f9153035e026a033c31f0632036202fc059002a001c2e480ef00ba188431d805f063e0c64398405f81de0d541a8805f00460ebc84280dd050a019614f8bce80bf0d541a881af00f6099484281370fb5007600f85db0039017618e81fd0112242202cc015005e0d540cf800706a213a440791d9146a24b402e80591326224c18e808903f9005601780070b92189430e9071043649840fe830f06360a24187833306aa067c067835106a6097400a84e9101e28d44eb89f7137608ac085840b1cad005618d830f06aa0d4401e80df01ee138c2c5811c800f00540178355069e0d442e48353000e022c044807d013e10c47d580d30b5e30bc2c6859909520104199826b00ca017c07a8f3e80cb1a6c340405f8d4e0d541a880f9050e203c34f89d714b629ac5228a6309f6040a020c35506a2058c06f86871b2a041c40780c0800f001c00a802f06aa0d4401a800300ca015403390ad02a6024402f828300820d541a884e9101e224c4eb820500e60c040fb873c80bf0d541a781cb00be01ac07480f926664ca2048c01500ca019c0a98dc90122076407d81cb179d02460328093078637240dd801500ce054c017834f06a6028c119871d21660e0c0d44065802a0d442e4835300ca04ac069804f233202e2032c015005e0d541a9806506620ccc19a825d01560c4c384809081570d441a98fab06aa0d3c2e4861f089610c42d79199185e1634254816301be1a1c0a4406586a20d4c7d5801500ca0d0c19d80ab03ca04340278133021e1094921410f80420ab400f410d8b92111c1fd8609164a187a055c35106a63eac2e4804d00a204cc2238fb9164a10c430f9199024a09aa032c35106a63eac00a85c900ca0764028804d171204c42cc889504c9019600a834f06a217241a98065086216bc8cc858d0b320ff4135811d0c3e4bcc5944065888e112400bc0ab0041001e00a83510b920d4c032810d002e04747ee811b233204c40878fab0862477c2238021003e) (ReplayFast.packedGroup 6 0x55401785b90b7600e400f8019156609941d88b52805f055402d800f025600bc019801f069a07fc04084a7009e094c2238451067217b43104033805e00240108003001e3f6c17485bf0047008c0ec8c3d055623b4066400b80164082011c02125da010c011402f82aa016c00782e9039e1ad2007c003004204ac8ac8bcf0346003c251802f1f1635541a1833b03ca066c1648289007a05540a2402fa2b2003c25181a3179e04ac0ce814d01e20b8c16481171652032c00c81470699003e017814d001d00be001802100b604ac017803300720312019c0430256013c0408bcf000635548ac8f8d0346006c1d885e4804304ac0228021022e054c0198b71049e047c5e7403380423f740958045022e054c001814d02e60b14021805b22ba43847b9803904ca093c0124021808a00cc2c8858d051200840c491b12069008601985910512162c29e85b100120114001800500b604ac0ef81db05920ccc8758b45000e3f3c7c584710466096c00a80311c96008472640338a3600240228003000a04ac024915d03be076c02085b90a66157c97e915906d63f3c154823304b600cc0a682b5206a10240038015008e1f4c3cd884b007d011e01883b909323912020c04922ba0114020807f008e002402d8547069a068c1278b29017a2dc2024c045008201fc004800300b61584589854702ca46c40684041808e0024001812b009a013c0ef856100820ff2023c0450006016c09585bb0b7e07fc040804f028e111c7e78047094e2f3c7c69106808f04ac0268045049e2dc40a980fd00d9011602d812b008a011c026804f03b61ad402485610b660f842a340498256011c0278045009a076c35a856103be010c00483fc808f0024023804503021584229804307fa499400193c2808f011402d915d0032076c35a8003012a16ec2d981ce807f08bc01f40458006010c0958045008e16e42df8fe3009241342a283fd03be49940918dc8808f01140238049809207546e4802727860612024c0f1049e2f3a023c04300b604ac7e7904d0abe129c12d9107179e0ab47c540458086016c09585af0b6214f408b81510b363f3c99784a7278a01c2020c12b00822acc1a692fd01e607ca020c3f1009e115c1b3403f9cba4b84731403d80b63f74144855f02f900e62dc85671f9d00ce00c800300b604ac144819d029e3f8c13285bb0b7e03c412980a8805f06d40de40279b92114c8ae4025a2b248445e7402387fa0062010d2e51ca5007e0018fce803304ac027821f22b9005e09590eb05060a8c03240159c9e004e01880118012001a007c001025602ec0b84007802a001c0218e64800f003c6f68007003e0082003c017000e0082007c135001e004c732400f801e004402d80250296006408c81650566008c23890971e2a0d342e88e83004e02fc0f940279b3a0a0426f815d01bd008e0fa8e7f00b639f40088e8100320d3c72c88631d0a392436582bd030e0d1200cc01103ea39fc02d8e811cfa34bc23e8e491cb224fc9cc80228027016c73e800302ea004c0104011801e3964008805b00723a140138e7f1cfa021c0418e49003237b2013c34f00c5008e01180431cca005c00940238c8a007c02b8e648043006c738401f9d02396402d80231cf90076117822d0ca2039413e4019a64a34ba003c0131cb2001c697810b00424a9a003ce590ba23a0c34981b300262f6c1c38135003211c42518f6f23aa36742598001029a4e3c003917d1e9209aa00cc12b1c9205d4161939504664d3c3e3835d078645740278fdb00fe007c0f240139bda004c00e8bdb0032009c7404019826a4f1400c8010804f0e1c23c91610f861fbc23181870269004e6f6801300b639f401780271a5d00be5ed838700263a042e88e830e0245843e187ef255a367404c90d5096606cc73b90e30d01004e0178013125e39f2017c7c7005d004e39c8bdb070e0074883825b026a06440098bce803b34bc1ab801c805f2f6c4978e7d0ba23a0c1c3835f254e11c40638d2e804f3a042e88e83004e37b400b8bdb255a36740d98001026a04642e481650e0204440ee80ae804f3964011c023002e2f6a011c23d08f24a943e38021a69e392200fc633011e48dc096401d803a2aec738401d9cca11ec04c8bdb070e3dbc98a8d9d03661f0c000814d0fde11842598b011cee2bdc28a8a08802f000c09a401580b639f2008c5d11d05003e1d08e70800f1a4c3428319271d000e00083530006001400381a7023e4c8c0d94007800e003c03e8027001e07ec003400f800600140cf8353025d001e0038003000a0d541a8800f16e204fc00880170312095417580f9050623f408a4007800600740a7800706aa0d4402c801f002a000c1aa800706a2008406f8587012e061427180450f45008619885c90306189200fc0150116001c0108335000600141a883531f5647942188e6b0b1a16640204015800e00841a885c906a6005406f831506320c3400f861f089603b200fc5c90c490056003801501ee141c00f401586aa0d442e484e30b16047400a8c2e804301f40ac81b701be04ec28580d8800f001c03e8033002f000c5b8813f03720622003c003000e005c00ec1ab0161005e1a885c906a60a0438786870c4a187c617808c8023000c5b88405027d001e003800320e2005409f831d06360a0434384df023a0d541a985470266))) (q (q (ReplayFast.packedGroup 5 0x7200fc01f0baa390c01680310052067c003907d18a1007e2ea80011a52016c2ea8e5b0baa007c01093d8803f007c72240238baa004c5ea8023033e0024061402380b617540008d271c96000c09a80430bde109c7fe8e4480431754018802d000e029c0cf40138baa004a000c01b000100160028df9001205a2000c0090042008c01885d50052000464240238baa00247588001005500860108035001204d2010c0130002313a00fc03b1ca9006600480070062394a005c00b1d29005e300815e801f00c4723400b8076395a000c12b00b6003c6e4915d004e002c00c801700060a2408b8543037e0254000830f00dd000600c9159001e45740018dc9003e04ac00b811710b6009c0058289037e025407180550ace0d3429d805b0a8600d404c82c902e60cec17380bf00862d1400083fd094e0a142f986450cce04a4010804b11f220bc533402191d620bc50b4019803e002c007802722ba372402d812b003215842a1834d0b220a2404e833501fa000c0378094803f016c005800f22ba16c40d181d30033002c7ee82e10d69002e010800f004e457400585610a7a0d340d18019000604ac870816d003e0e6428785e4803f0084007802722ba002c2b0853d069a04ac00c90e100064bf428a85171f6e179200cc00b0a8a007a005c01b0256045c00b80430015005e007802722ba37248ac8bcf0346159c001834d02aa054404a83431f11002e0958117001e372400580171716086411380010b92027c31040179fba0b1c162812b022e003c013915d1b9200842b3801704ca097c113849d01ae0d341fe859b265d005e0078343000620ea005c0171fba0b1c162812b022e003c013915d00b600d404c8003019643840a6803900020d341328b8b167613bc3ed850d051603fc1539081101e296c4ba88f912a6231c506855105b6002a00bc12b022e003c013915d0042039c0068003019643840a68039069a2e2c00b90810399003e007833100323f7416386b4803300840078331066a079400c85910b1a163c144830f004618243114023801e00642c88289061e16342d9812b00de008a00cc021001e0cc419a81e5003207142dd85b90666006c00183b103624efa00cc0090042003c198833503ca006416385e905120c7c02191d106660cc4010805b04be0092011c0031fc5003e0078009003f039c0d9401980b6151c35a400f801e0ba400c814d020a099419c81388033010c0958019022e000c14481730a66016c007801f000616fc0408fcf009e129c2238253067201b200fc12b0032045c001828902e614cc06585450042003c7ed82e900460d3200cc003001e3f6c174801b0256) (ReplayFast.packedGroup 3 0x6c9ad8005001e004c3f487f30efa1e7c008932c8027001c00d8013002a148c7ba80ad00863c3a009c0070036004c018816a802b003c00d800700620322009c00f0036004c00080070062148c1948ea31a7e1a4c03c91ff158e3ad2009c00f0036001c000800500620ecc00683291a7e1a4c9f0814b002e11c45ba8fe106ee064c3f94005800e006c002800e8023063403b400f8036001c0078010800f1754009800700863912003c05b0046175400080131a4e0db41c68e4b0012001c1c3847b003a0d7c00a87c30d261fbc7f08461250a006200ec023003e08fc01b847d0ba2175495391950e9e1e7c3e18161102e)) (q (ReplayFast.packedGroup 1 0x6c00180091e55000e008801b0006001c0048eb08007001400880070036003c15e80290f4e065c0048c8500062fea008c05b000e006c0e080070002) (ReplayFast.packedGroup 0 0x6c003800b000e006c0008003002200246b34003800a0044007800d000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44941 : (runProg 6 (evenMask 217) (s44941,get4 s44941 0) p44941).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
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
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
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
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 53] [63] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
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
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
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
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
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
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h50 h51 h57 h66 h67 h73 h77 h83 h85 h89 h114 h116 h119 h121
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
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
  have good : Claims4 f s44941 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),Z3721,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73)⟩,⟨(R u32 Z1203 32),Z4554,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1973,Z6854,Z1973,Z1973⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7509 u85 85),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z383,Z3998,Z383,Z383⟩,⟨Z1405,Z4730,Z1405,Z1405⟩,⟨Z2158,Z6999,Z2158,Z2158⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z7609 u83 83),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z611,Z4178,Z611,Z611⟩,⟨(R u32 Z1577 32),Z6114,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2260 48),Z7174,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u119 Z3248 119),(R Z7724 u89 89),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z920,Z4370,Z920,Z920⟩,⟨(R (R Z1817 u67 67) u115 115),Z6572,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2407 48),Z7291,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3491⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3827,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1242 96),Z4598,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2016,(R Z6904 u83 83),Z2016,Z2016⟩,⟨(R u119 (R Z2836 u115 115) 119),Z7534,(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z478,Z4050,Z478,Z478⟩,⟨(R u96 Z1444 96),Z4985,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2180,Z7030,Z2180,Z2180⟩,⟨Z3094,(R (R Z7642 u85 85) u89 89),Z3094,Z3094⟩⟩,⟨⟨(R Z692 u13 13),Z4218,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨Z1624,(R Z6353 u85 85),Z1624,Z1624⟩,⟨Z2306,Z7212,Z2306,Z2306⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7762,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z1015 u52 52),Z4416,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u116 Z1854 116),(R Z6735 u83 83),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u48 Z2458 48),(R Z7327 u83 83),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3563⟩⟩,⟨⟨⟨Z263,Z3863,Z263,Z263⟩,⟨Z1321,Z4646,Z1321,Z1321⟩,⟨(R u48 Z2045 48),Z6950,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u116 Z2879 116),Z7566,(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨Z518,Z4094,Z518,Z518⟩,⟨(R Z1489 u13 13),Z5235,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨Z2209,Z7066,Z2209,Z2209⟩,⟨(R Z3152 u121 121),(R Z7664 u85 85),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z724,Z4262,Z724,Z724⟩,⟨(R u96 Z1651 96),(R Z6418 u83 83),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u77 Z2339 77),(R Z7230 u85 85),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3394,Z7810,Z3394,Z3394⟩⟩,⟨⟨Z1099,Z4458,Z1099,Z1099⟩,⟨(R Z1923 u69 69),Z6772,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u112 Z2482 112),(R Z7350 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3635⟩⟩,⟨⟨⟨Z335,Z3881,Z335,Z335⟩,⟨(R Z1356 u89 89),Z4682,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6973 u85 85),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R Z7586 u83 83) u89 89),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z565,Z4138,Z565,Z565⟩,⟨(R u96 Z1546 96),Z5809,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2235,(R Z7110 u85 85),Z2235,Z2235⟩,⟨Z3193,(R Z7694 u89 89),Z3193,Z3193⟩⟩,⟨⟨Z777,Z4318,Z777,Z777⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6476 u85 85),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2376 112),Z7252,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3437⟩,⟨⟨Z1141,Z4506,Z1141,Z1141⟩,⟨Z1954,(R Z6816 u83 83),Z1954,Z1954⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),Z7395,(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨Z160,Z3756,Z160,Z160⟩,⟨(R u32 Z1212 32),Z4564,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1977,Z6860,Z1977,Z1977⟩,⟨Z2776,(R Z7513 u89 89),Z2776,Z2776⟩⟩,⟨⟨Z391,Z4014,Z391,Z391⟩,⟨(R (R Z1412 u83 83) u89 89),Z4736,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2165,Z7006,Z2165,Z2165⟩,⟨Z3052,(R Z7616 u83 83),Z3052,Z3052⟩⟩,⟨⟨Z616,Z4192,Z616,Z616⟩,⟨(R u32 Z1581 32),Z6138,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2274 112),Z7179,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u119 Z3252 119),(R Z7732 u89 89),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4386,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨Z1825,Z6641,Z1825,Z1825⟩,⟨(R u48 Z2411 48),(R Z7309 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3500⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z3831,(R u5 (R u1 Z200 1) 5),(R u5 (R u1 Z200 1) 5)⟩,⟨Z1250,Z4614,Z1250,Z1250⟩,⟨(R u119 Z2020 119),Z6908,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R (R Z2861 u52 52) u55 55),Z7539,(R (R Z2861 u52 52) u55 55),(R (R Z2861 u52 52) u55 55)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4058,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1451 96),Z5176,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2184,(R Z7042 u89 89),Z2184,Z2184⟩,⟨Z3108,(R Z7647 u85 85),Z3108,Z3108⟩⟩,⟨⟨Z697,Z4228,Z697,Z697⟩,⟨(R u32 Z1633 32),Z6365,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2326,(R (R Z7216 u83 83) u89 89),Z2326,Z2326⟩,⟨Z3333,Z7774,Z3333,Z3333⟩⟩,⟨⟨(R u116 Z1030 116),Z4426,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1859,Z6745,Z1859,Z1859⟩,⟨(R u48 Z2465 48),(R (R Z7332 u85 85) u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3589⟩⟩,⟨⟨⟨Z289,Z3869,Z289,Z289⟩,⟨Z1329,Z4658,Z1329,Z1329⟩,⟨(R u112 Z2061 112),Z6956,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2959,(R (R Z7570 u83 83) u85 85),Z2959,Z2959⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4102,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5241,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2218,Z7086,Z2218,Z2218⟩,⟨Z3158,(R Z7670 u85 85),Z3158,Z3158⟩⟩,⟨⟨(R Z748 u13 13),Z4278,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u96 Z1655 96),(R (R Z6449 u85 85) u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2348,(R Z7236 u85 85),Z2348,Z2348⟩,⟨Z3413,Z7825,Z3413,Z3413⟩⟩,⟨⟨Z1105,Z4470,Z1105,Z1105⟩,⟨Z1931,(R Z6793 u83 83),Z1931,Z1931⟩,⟨(R u113 Z2516 113),Z7359,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3644⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z3885,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1362,Z4690,Z1362,Z1362⟩,⟨(R Z2131 u73 73),(R Z6979 u85 85),(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z3005,(R Z7592 u83 83),Z3005,Z3005⟩⟩,⟨⟨Z588,Z4150,Z588,Z588⟩,⟨(R u96 Z1556 96),Z6030,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2239,(R Z7119 u89 89),Z2239,Z2239⟩,⟨Z3204,(R Z7698 u89 89),Z3204,Z3204⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4330,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1762 u66 66) u114 114),(R Z6496 u89 89),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u112 Z2386 112),Z7262,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3454⟩,⟨⟨(R Z1145 u85 85),Z4516,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1958,(R Z6820 u85 85),Z1958,Z1958⟩,⟨(R u113 Z2712 113),(R (R Z7490 u83 83) u89 89),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3761,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1219 32),Z4574,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2004,Z6883,Z2004,Z2004⟩,⟨(R Z2783 u114 114),(R Z7519 u89 89),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z401,Z4026,Z401,Z401⟩,⟨(R u32 Z1420 32),Z4904,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2169,Z7011,Z2169,Z2169⟩,⟨(R Z3078 u52 52),(R Z7632 u83 83),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R u77 Z654 77),Z4200,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u96 Z1601 96),Z6193,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2281 112),(R Z7202 u83 83),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3256,Z7739,Z3256,Z3256⟩⟩,⟨⟨Z989,Z4398,Z989,Z989⟩,⟨(R Z1844 u52 52),(R Z6718 u83 83),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2431 112),Z7317,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3531⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z3848,(R u5 (R u1 Z213 1) 5),(R u5 (R u1 Z213 1) 5)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4624,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2025,Z6915,Z2025,Z2025⟩,⟨(R Z2866 u52 52),Z7547,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z501,Z4068,Z501,Z501⟩,⟨(R u96 Z1458 96),Z5200,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2188,Z7050,Z2188,Z2188⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7652 u85 85),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R u77 Z705 77),Z4238,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u96 Z1643 96),Z6389,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u77 Z2330 77),(R Z7220 u83 83),(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3351,Z7794,Z3351,Z3351⟩⟩,⟨⟨(R Z1036 u83 83),Z4436,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z1866,Z6761,Z1866,Z1866⟩,⟨(R u112 Z2473 112),(R Z7338 u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3615⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3873,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1348,Z4666,Z1348,Z1348⟩,⟨(R u112 Z2070 112),(R (R Z6960 u83 83) u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7576 u83 83) u85 85),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z544,Z4118,Z544,Z544⟩,⟨(R u32 Z1522 32),Z5636,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2225,Z7093,Z2225,Z2225⟩,⟨Z3180,(R Z7680 u85 85),Z3180,Z3180⟩⟩,⟨⟨(R u77 Z763 77),Z4290,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6457 u85 85),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2352 48),(R Z7240 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3422,Z7847,Z3422,Z3422⟩⟩,⟨⟨Z1114,Z4486,Z1114,Z1114⟩,⟨Z1937,Z6803,Z1937,Z1937⟩,⟨(R u51 (R u49 Z2589 49) 51),Z7365,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3665⟩⟩,⟨⟨⟨Z353,Z3978,Z353,Z353⟩,⟨Z1373,Z4702,Z1373,Z1373⟩,⟨Z2136,(R Z6985 u89 89),Z2136,Z2136⟩,⟨(R u51 Z3016 51),(R Z7597 u83 83),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z594,Z4160,Z594,Z594⟩,⟨(R u96 Z1560 96),(R Z6053 u85 85),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2243 48),Z7137,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3208,(R Z7705 u89 89),Z3208,Z3208⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4344,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u51 Z1771 51),Z6541,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u112 Z2390 112),Z7269,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3460⟩,⟨⟨Z1151,Z4526,Z1151,Z1151⟩,⟨Z1963,(R Z6827 u85 85),Z1963,Z1963⟩,⟨(R u113 Z2724 113),(R Z7498 u83 83),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨Z186,Z3813,Z186,Z186⟩,⟨(R u96 Z1235 96),Z4586,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2010,Z6894,Z2010,Z2010⟩,⟨(R u119 Z2823 119),Z7524,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z459,Z4038,Z459,Z459⟩,⟨(R u32 Z1430 32),Z4922,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2176,Z7017,Z2176,Z2176⟩,⟨(R u116 Z3086 116),(R (R Z7636 u85 85) u89 89),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z4210,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨(R u96 Z1605 96),(R Z6245 u85 85),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2292,Z7206,Z2292,Z2292⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7746,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z995,Z4406,Z995,Z995⟩,⟨Z1848,Z6726,Z1848,Z1848⟩,⟨(R u112 Z2435 112),(R Z7322 u83 83),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3557⟩⟩,⟨⟨⟨(R u5 Z255 5),Z3859,(R u5 Z255 5),(R u5 Z255 5)⟩,⟨Z1313,Z4634,Z1313,Z1313⟩,⟨(R u48 Z2038 48),(R Z6946 u83 83),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u119 (R u116 Z2872 116) 119),Z7558,(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4080,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1479,Z5215,Z1479,Z1479⟩,⟨Z2203,(R Z7056 u85 85),Z2203,Z2203⟩,⟨Z3134,(R Z7658 u85 85),Z3134,Z3134⟩⟩,⟨⟨Z715,Z4250,Z715,Z715⟩,⟨(R u96 Z1647 96),(R (R Z6402 u83 83) u85 85),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2335,(R Z7226 u83 83),Z2335,Z2335⟩,⟨Z3359,Z7800,Z3359,Z3359⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z4446,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6766 u83 83),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u112 Z2477 112),(R Z7343 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3619⟩⟩,⟨⟨⟨Z309,Z3877,Z309,Z309⟩,⟨Z1352,Z4674,Z1352,Z1352⟩,⟨(R u112 Z2076 112),(R Z6966 u83 83),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2988,(R (R Z7580 u83 83) u89 89),Z2988,Z2988⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4128,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1532 32),Z5700,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2231,(R Z7099 u83 83),Z2231,Z2231⟩,⟨Z3189,(R Z7687 u85 85),Z3189,Z3189⟩⟩,⟨⟨Z767,Z4302,Z767,Z767⟩,⟨Z1723,(R Z6462 u85 85),Z1723,Z1723⟩,⟨(R u48 Z2362 48),(R Z7246 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3432⟩,⟨⟨Z1137,Z4494,Z1137,Z1137⟩,⟨Z1946,(R Z6809 u83 83),Z1946,Z1946⟩,⟨(R u116 Z2672 116),Z7375,(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3674⟩⟩,⟨⟨⟨Z378,Z3986,Z378,Z378⟩,⟨Z1378,Z4716,Z1378,Z1378⟩,⟨Z2144,Z6993,Z2144,Z2144⟩,⟨Z3031,(R Z7603 u83 83),Z3031,Z3031⟩⟩,⟨⟨Z601,Z4168,Z601,Z601⟩,⟨(R u32 Z1573 32),Z6065,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2253 48),Z7147,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3233 u55 55),(R Z7711 u89 89),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4354,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1796,Z6564,Z1796,Z1796⟩,⟨(R u48 Z2403 48),Z7277,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3465⟩,⟨⟨(R u119 Z1184 119),Z4534,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1969,Z6840,Z1969,Z1969⟩,⟨Z2750,(R Z7503 u85 85),Z2750,Z2750⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3733,Z141,Z141⟩,⟨(R u32 Z1206 32),Z4556,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1974,Z6855,Z1974,Z1974⟩,⟨Z2768,(R Z7510 u85 85),Z2768,Z2768⟩⟩,⟨⟨Z385,Z4002,Z385,Z385⟩,⟨(R (R Z1407 u83 83) u89 89),Z4732,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2159,Z7000,Z2159,Z2159⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z7610 u83 83),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z612,Z4182,Z612,Z612⟩,⟨(R u32 Z1578 32),(R Z6118 u83 83),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2261 48),(R Z7175 u83 83),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3249,(R Z7726 u89 89),Z3249,Z3249⟩⟩,⟨⟨(R Z931 u114 114),Z4374,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨Z1818,Z6594,Z1818,Z1818⟩,⟨(R u48 Z2408 48),Z7292,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3493⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3828,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1244 96),Z4602,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u119 Z2017 119),(R Z6905 u85 85),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u119 (R Z2838 u115 115) 119),Z7536,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4052,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1445 96),Z5055,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2181,Z7034,Z2181,Z2181⟩,⟨(R u116 Z3098 116),(R Z7643 u85 85),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨(R Z693 u13 13),Z4220,(R Z693 u13 13),(R Z693 u13 13)⟩,⟨(R u32 Z1629 32),(R Z6354 u85 85),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2312,Z7213,Z2312,Z2312⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7769,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1027,Z4418,Z1027,Z1027⟩,⟨(R u116 Z1856 116),(R Z6737 u89 89),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u48 Z2460 48),(R Z7329 u83 83),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3564⟩⟩,⟨⟨⟨Z267,Z3864,Z267,Z267⟩,⟨Z1322,Z4650,Z1322,Z1322⟩,⟨(R u48 Z2048 48),Z6951,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u116 Z2885 116),(R (R (R Z7567 u83 83) u85 85) u89 89),(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨Z519,Z4096,Z519,Z519⟩,⟨(R Z1490 u13 13),Z5236,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨Z2212,Z7067,Z2212,Z2212⟩,⟨(R Z3153 u121 121),(R Z7665 u85 85),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R Z745 u13 13),Z4266,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨(R u96 Z1652 96),(R Z6420 u83 83),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u77 Z2340 77),(R Z7231 u85 85),(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3395,Z7811,Z3395,Z3395⟩⟩,⟨⟨Z1100,Z4462,Z1100,Z1100⟩,⟨Z1924,Z6774,Z1924,Z1924⟩,⟨(R u112 Z2483 112),(R Z7351 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3637⟩⟩,⟨⟨⟨Z336,Z3882,Z336,Z336⟩,⟨(R Z1357 u89 89),Z4684,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6974 u85 85),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R Z7587 u83 83) u89 89),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z567,Z4142,Z567,Z567⟩,⟨(R u96 Z1547 96),Z5955,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2236,(R Z7113 u85 85),Z2236,Z2236⟩,⟨Z3201,(R Z7695 u89 89),Z3201,Z3201⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4322,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1749,(R Z6481 u85 85),Z1749,Z1749⟩,⟨(R u112 Z2377 112),Z7254,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3439⟩,⟨⟨(R Z1142 u85 85),Z4510,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1955,(R Z6817 u83 83),Z1955,Z1955⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),Z7396,(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨Z161,Z3758,Z161,Z161⟩,⟨(R u32 Z1215 32),Z4566,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1990,Z6876,Z1990,Z1990⟩,⟨Z2780,(R Z7514 u89 89),Z2780,Z2780⟩⟩,⟨⟨Z392,Z4018,Z392,Z392⟩,⟨Z1413,Z4737,Z1413,Z1413⟩,⟨Z2166,Z7007,Z2166,Z2166⟩,⟨(R Z3073 u52 52),(R Z7624 u83 83),(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨Z617,Z4194,Z617,Z617⟩,⟨(R u32 Z1582 32),Z6177,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2275 112),Z7181,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3253,Z7733,Z3253,Z3253⟩⟩,⟨⟨Z941,Z4390,Z941,Z941⟩,⟨Z1831,Z6648,Z1831,Z1831⟩,⟨(R u112 Z2428 112),Z7311,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3510⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z3842,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨Z1255,Z4618,Z1255,Z1255⟩,⟨Z2021,Z6909,Z2021,Z2021⟩,⟨(R (R Z2862 u52 52) u55 55),Z7541,(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4062,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1452 96),Z5194,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2185,Z7043,Z2185,Z2185⟩,⟨Z3109,(R Z7649 u85 85),Z3109,Z3109⟩⟩,⟨⟨(R u77 Z702 77),Z4230,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u32 Z1634 32),Z6366,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2327,(R Z7217 u83 83),Z2327,Z2327⟩,⟨Z3335,Z7775,Z3335,Z3335⟩⟩,⟨⟨(R u116 Z1031 116),Z4430,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u116 Z1860 116),Z6750,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u48 Z2469 48),(R Z7333 u85 85),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3591⟩⟩,⟨⟨⟨Z293,Z3870,Z293,Z293⟩,⟨Z1330,Z4660,Z1330,Z1330⟩,⟨(R u112 Z2064 112),Z6957,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2962,(R (R Z7571 u83 83) u85 85),Z2962,Z2962⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4106,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1519,Z5436,Z1519,Z1519⟩,⟨Z2219,Z7087,Z2219,Z2219⟩,⟨Z3163,(R Z7671 u85 85),Z3163,Z3163⟩⟩,⟨⟨Z749,Z4282,Z749,Z749⟩,⟨(R u96 Z1656 96),(R (R Z6450 u85 85) u89 89),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2349 48),(R Z7237 u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3417,Z7830,Z3417,Z3417⟩⟩,⟨⟨Z1107,Z4474,Z1107,Z1107⟩,⟨Z1933,(R Z6794 u85 85),Z1933,Z1933⟩,⟨(R u113 Z2517 113),Z7360,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3654⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z3886,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1368,Z4692,Z1368,Z1368⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z6981 u85 85),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3006,(R Z7594 u83 83),Z3006,Z3006⟩⟩,⟨⟨Z590,Z4152,Z590,Z590⟩,⟨(R u96 Z1557 96),Z6035,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2240,(R Z7123 u89 89),Z2240,Z2240⟩,⟨Z3205,(R Z7700 u89 89),Z3205,Z3205⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4334,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1763 u66 66) u114 114),(R Z6508 u89 89),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u112 Z2387 112),Z7263,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3455⟩,⟨⟨(R Z1146 u85 85),Z4518,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1959,(R Z6822 u85 85),Z1959,Z1959⟩,⟨(R u113 Z2713 113),(R Z7492 u83 83),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3762,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1221 32),Z4578,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u119 Z2006 119),Z6887,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R Z2785 u114 114),(R Z7520 u89 89),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z403,Z4028,Z403,Z403⟩,⟨(R u32 Z1424 32),Z4915,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2170,Z7013,Z2170,Z2170⟩,⟨(R u116 Z3080 116),(R (R Z7633 u85 85) u89 89),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R u77 Z660 77),Z4202,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u96 Z1602 96),Z6205,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2285 112),(R Z7203 u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3260,Z7741,Z3260,Z3260⟩⟩,⟨⟨Z990,Z4400,Z990,Z990⟩,⟨Z1845,(R Z6719 u85 85),Z1845,Z1845⟩,⟨(R u112 Z2432 112),Z7318,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3536⟩⟩,⟨⟨⟨(R (R u5 Z218 5) u13 13),Z3849,(R (R u5 Z218 5) u13 13),(R (R u5 Z218 5) u13 13)⟩,⟨Z1307,Z4626,Z1307,Z1307⟩,⟨Z2030,Z6923,Z2030,Z2030⟩,⟨(R u119 (R u116 Z2867 116) 119),Z7549,(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩⟩,⟨⟨Z504,Z4070,Z504,Z504⟩,⟨Z1463,Z5202,Z1463,Z1463⟩,⟨Z2189,Z7051,Z2189,Z2189⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7653 u85 85),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u77 Z706 77),Z4242,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u96 Z1644 96),Z6393,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u77 Z2331 77),(R Z7222 u83 83),(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨Z3352,Z7795,Z3352,Z3352⟩⟩,⟨⟨Z1044,Z4438,Z1044,Z1044⟩,⟨Z1871,Z6762,Z1871,Z1871⟩,⟨(R u112 Z2474 112),(R Z7340 u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3616⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3874,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1349,Z4668,Z1349,Z1349⟩,⟨(R u112 Z2071 112),(R Z6961 u83 83),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7577 u83 83) u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z545,Z4122,Z545,Z545⟩,⟨(R u32 Z1523 32),Z5658,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2226,(R (R Z7095 u83 83) u85 85),Z2226,Z2226⟩,⟨Z3181,(R Z7681 u85 85),Z3181,Z3181⟩⟩,⟨⟨(R u77 Z764 77),Z4292,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6458 u85 85),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2359 48),(R Z7241 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3424,Z7852,Z3424,Z3424⟩⟩,⟨⟨Z1121,Z4488,Z1121,Z1121⟩,⟨Z1942,Z6804,Z1942,Z1942⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7368,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3666⟩⟩,⟨⟨⟨Z374,Z3980,Z374,Z374⟩,⟨Z1374,Z4706,Z1374,Z1374⟩,⟨Z2138,(R Z6987 u89 89),Z2138,Z2138⟩,⟨(R u51 Z3017 51),(R Z7598 u83 83),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z595,Z4162,Z595,Z595⟩,⟨(R u96 Z1561 96),(R Z6054 u85 85),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2247 48),Z7142,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3210,(R Z7707 u89 89),Z3210,Z3210⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4346,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u51 Z1773 51),Z6544,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨Z2399,Z7270,Z2399,Z2399⟩,Z3462⟩,⟨⟨Z1159,Z4528,Z1159,Z1159⟩,⟨Z1966,(R Z6831 u89 89),Z1966,Z1966⟩,⟨Z2734,(R Z7499 u83 83),Z2734,Z2734⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨Z187,Z3816,Z187,Z187⟩,⟨(R u96 Z1236 96),Z4590,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u119 Z2013 119),Z6896,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u119 Z2833 119),Z7526,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z471,Z4042,Z471,Z471⟩,⟨(R u32 Z1431 32),Z4924,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2177,Z7020,Z2177,Z2177⟩,⟨(R u116 Z3087 116),(R (R Z7638 u85 85) u89 89),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R u77 (R (R Z669 u69 69) u73 73) 77),Z4212,(R u77 (R (R Z669 u69 69) u73 73) 77),(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,⟨(R u96 Z1606 96),Z6285,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2295,Z7207,Z2295,Z2295⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7747,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z997,Z4408,Z997,Z997⟩,⟨(R u116 Z1850 116),Z6729,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u112 Z2436 112),(R Z7323 u83 83),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3559⟩⟩,⟨⟨⟨(R u5 Z257 5),Z3860,(R u5 Z257 5),(R u5 Z257 5)⟩,⟨Z1315,Z4638,Z1315,Z1315⟩,⟨(R u48 Z2039 48),(R Z6947 u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 (R u116 Z2873 116) 119),Z7560,(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4082,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1481,Z5216,Z1481,Z1481⟩,⟨Z2204,(R Z7057 u89 89),Z2204,Z2204⟩,⟨Z3135,(R Z7659 u85 85),Z3135,Z3135⟩⟩,⟨⟨Z716,Z4254,Z716,Z716⟩,⟨(R u96 Z1648 96),(R (R Z6403 u83 83) u85 85),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u77 Z2336 77),(R (R Z7227 u85 85) u89 89),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3361,Z7801,Z3361,Z3361⟩⟩,⟨⟨Z1095,Z4448,Z1095,Z1095⟩,⟨Z1899,(R Z6767 u85 85),Z1899,Z1899⟩,⟨(R u112 Z2478 112),(R Z7344 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3620⟩⟩,⟨⟨⟨Z310,Z3878,Z310,Z310⟩,⟨Z1353,Z4676,Z1353,Z1353⟩,⟨Z2079,(R Z6969 u83 83),Z2079,Z2079⟩,⟨Z2991,(R (R Z7581 u83 83) u89 89),Z2991,Z2991⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4130,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1533 32),Z5720,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2232,(R Z7102 u83 83),Z2232,Z2232⟩,⟨Z3190,(R Z7689 u89 89),Z3190,Z3190⟩⟩,⟨⟨Z768,Z4306,Z768,Z768⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6463 u85 85),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2363 48),(R Z7247 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3433⟩,⟨⟨Z1138,Z4496,Z1138,Z1138⟩,⟨Z1948,(R Z6810 u83 83),Z1948,Z1948⟩,⟨(R u116 Z2673 116),Z7380,(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3675⟩⟩,⟨⟨⟨Z379,Z3990,Z379,Z379⟩,⟨Z1380,Z4718,Z1380,Z1380⟩,⟨Z2145,Z6994,Z2145,Z2145⟩,⟨Z3032,(R Z7604 u83 83),Z3032,Z3032⟩⟩,⟨⟨Z605,Z4170,Z605,Z605⟩,⟨(R u32 Z1574 32),Z6066,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2254 48),Z7150,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3234,(R Z7715 u89 89),Z3234,Z3234⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4358,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R Z1812 u115 115),Z6569,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2404 48),Z7284,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3467⟩,⟨⟨(R u119 Z1194 119),Z4542,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1970,Z6848,Z1970,Z1970⟩,⟨Z2754,(R Z7504 u85 85),Z2754,Z2754⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z3735,Z158,Z158⟩,⟨(R u32 Z1209 32),Z4558,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1975,Z6856,Z1975,Z1975⟩,⟨Z2774,(R Z7511 u85 85),Z2774,Z2774⟩⟩,⟨⟨Z386,Z4006,Z386,Z386⟩,⟨(R (R Z1408 u83 83) u89 89),Z4733,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2162,Z7001,Z2162,Z2162⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z7611 u83 83),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z613,Z4186,Z613,Z613⟩,⟨(R u32 Z1579 32),(R Z6121 u85 85),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2269 112),(R Z7177 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3250,(R Z7730 u89 89),Z3250,Z3250⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4378,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨Z1820,Z6624,Z1820,Z1820⟩,⟨(R u48 Z2409 48),(R Z7307 u83 83),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3495⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3829,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1245 96),Z4606,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2018,(R Z6906 u89 89),Z2018,Z2018⟩,⟨(R u119 (R Z2839 u115 115) 119),Z7537,(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4054,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1446 96),Z5158,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2182,Z7036,Z2182,Z2182⟩,⟨Z3101,(R Z7644 u85 85),Z3101,Z3101⟩⟩,⟨⟨(R Z694 u13 13),Z4222,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u32 Z1630 32),(R Z6357 u89 89),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R Z2318 u13 13),Z7214,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3326,Z7771,Z3326,Z3326⟩⟩,⟨⟨(R u116 Z1028 116),Z4422,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1857,Z6739,Z1857,Z1857⟩,⟨(R u48 Z2462 48),(R Z7330 u83 83),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3566⟩⟩,⟨⟨⟨Z287,Z3866,Z287,Z287⟩,⟨Z1324,Z4652,Z1324,Z1324⟩,⟨(R u48 Z2050 48),Z6952,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2946,(R (R Z7568 u83 83) u85 85),Z2946,Z2946⟩⟩,⟨⟨Z522,Z4098,Z522,Z522⟩,⟨(R u77 Z1502 77),Z5237,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨Z2214,(R Z7082 u83 83),Z2214,Z2214⟩,⟨(R Z3156 u121 121),(R Z7666 u85 85),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R Z746 u13 13),Z4270,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R u96 Z1653 96),(R Z6424 u83 83),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u77 Z2341 77),(R Z7233 u85 85),(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3397,Z7815,Z3397,Z3397⟩⟩,⟨⟨Z1101,Z4466,Z1101,Z1101⟩,⟨Z1925,Z6776,Z1925,Z1925⟩,⟨(R u112 Z2484 112),Z7354,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3639⟩⟩,⟨⟨⟨Z346,Z3883,Z346,Z346⟩,⟨(R Z1358 u89 89),Z4686,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6975 u85 85),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z2998 u114 114),(R Z7589 u83 83),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z580,Z4144,Z580,Z580⟩,⟨(R u96 Z1548 96),(R Z5981 u85 85),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2237,(R Z7116 u85 85),Z2237,Z2237⟩,⟨Z3202,(R Z7696 u89 89),Z3202,Z3202⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4324,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1759 u114 114),(R Z6485 u85 85),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2378 112),Z7256,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3451⟩,⟨⟨(R Z1143 u85 85),Z4512,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1956,(R (R Z6818 u85 85) u89 89),Z1956,Z1956⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),Z7397,(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3759,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u32 Z1216 32),Z4568,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2001 u55 55),Z6881,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R Z2781 u114 114),(R Z7515 u89 89),(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z395,Z4022,Z395,Z395⟩,⟨(R u32 Z1414 32),Z4740,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2167,Z7008,Z2167,Z2167⟩,⟨Z3075,(R Z7630 u83 83),Z3075,Z3075⟩⟩,⟨⟨(R u77 Z647 77),Z4196,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u96 Z1599 96),(R Z6185 u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2279 112),Z7185,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u119 Z3254 119),Z7734,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R u51 Z945 51),Z4394,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1833,Z6714,Z1833,Z1833⟩,⟨(R u112 Z2429 112),Z7313,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3512⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z3845,(R u5 (R u1 Z206 1) 5),(R u5 (R u1 Z206 1) 5)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4620,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u119 Z2022 119),Z6912,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R Z2864 u55 55),Z7543,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z497,Z4064,Z497,Z497⟩,⟨(R u96 Z1456 96),Z5197,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2186,Z7044,Z2186,Z2186⟩,⟨Z3115,(R Z7650 u85 85),Z3115,Z3115⟩⟩,⟨⟨(R u77 Z703 77),Z4232,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R u32 Z1639 32),Z6368,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u77 Z2328 77),(R Z7218 u83 83),(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3337,Z7780,Z3337,Z3337⟩⟩,⟨⟨(R u116 Z1034 116),Z4432,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u116 Z1863 116),(R Z6751 u83 83),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u48 Z2471 48),(R Z7334 u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3613⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3871,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1333,Z4662,Z1333,Z1333⟩,⟨(R u112 Z2065 112),Z6958,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2965,(R (R Z7573 u83 83) u85 85),Z2965,Z2965⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4110,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1520 32),Z5492,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2223,Z7090,Z2223,Z2223⟩,⟨Z3165,(R Z7672 u85 85),Z3165,Z3165⟩⟩,⟨⟨(R u77 Z761 77),Z4286,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R u96 Z1658 96),(R (R Z6452 u85 85) u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2350 48),(R Z7238 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3418,Z7832,Z3418,Z3418⟩⟩,⟨⟨Z1108,Z4478,Z1108,Z1108⟩,⟨Z1934,(R Z6795 u89 89),Z1934,Z1934⟩,⟨(R u113 Z2520 113),Z7362,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3656⟩⟩,⟨⟨⟨(R Z351 u67 67),Z3974,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1369,Z4694,Z1369,Z1369⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z6982 u89 89),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R u51 Z3007 51),(R Z7595 u83 83),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z591,Z4154,Z591,Z591⟩,⟨(R u96 Z1558 96),Z6039,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2241,(R Z7125 u89 89),Z2241,Z2241⟩,⟨Z3206,(R Z7702 u89 89),Z3206,Z3206⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4338,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1765,(R Z6525 u89 89),Z1765,Z1765⟩,⟨(R u112 Z2388 112),Z7265,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3456⟩,⟨⟨Z1148,Z4520,Z1148,Z1148⟩,⟨Z1960,(R Z6824 u85 85),Z1960,Z1960⟩,⟨(R u119 (R u113 Z2718 113) 119),(R Z7493 u83 83),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨Z184,Z3763,Z184,Z184⟩,⟨(R u96 Z1229 96),Z4582,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2007,(R Z6889 u85 85),Z2007,Z2007⟩,⟨(R u119 Z2821 119),(R Z7521 u89 89),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z404,Z4030,Z404,Z404⟩,⟨(R u32 Z1425 32),Z4916,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2171,Z7014,Z2171,Z2171⟩,⟨Z3081,(R (R Z7634 u85 85) u89 89),Z3081,Z3081⟩⟩,⟨⟨(R u77 (R (R Z665 u69 69) u73 73) 77),Z4204,(R u77 (R (R Z665 u69 69) u73 73) 77),(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,⟨(R u96 Z1603 96),Z6221,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2286 112),(R Z7204 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7743,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z991,Z4402,Z991,Z991⟩,⟨Z1846,(R Z6720 u89 89),Z1846,Z1846⟩,⟨(R u112 Z2433 112),(R (R Z7320 u83 83) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3553⟩⟩,⟨⟨⟨Z247,Z3854,Z247,Z247⟩,⟨Z1309,Z4628,Z1309,Z1309⟩,⟨(R u48 Z2032 48),Z6927,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u119 Z2869 119),Z7550,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4074,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1466,Z5212,Z1466,Z1466⟩,⟨Z2193,Z7054,Z2193,Z2193⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7655 u85 85),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u77 Z707 77),Z4246,(R u77 Z707 77),(R u77 Z707 77)⟩,⟨(R u96 Z1645 96),Z6397,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2333,(R Z7224 u83 83),Z2333,Z2333⟩,⟨Z3355,Z7796,Z3355,Z3355⟩⟩,⟨⟨(R u5 Z1050 5),Z4442,(R u5 Z1050 5),(R u5 Z1050 5)⟩,⟨Z1873,Z6763,Z1873,Z1873⟩,⟨(R u112 Z2475 112),(R Z7341 u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3617⟩⟩,⟨⟨⟨Z300,Z3875,Z300,Z300⟩,⟨Z1350,Z4670,Z1350,Z1350⟩,⟨(R u112 Z2073 112),(R Z6962 u83 83),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2984,(R (R Z7578 u83 83) u89 89),Z2984,Z2984⟩⟩,⟨⟨Z548,Z4124,Z548,Z548⟩,⟨(R u32 Z1530 32),Z5661,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2227,(R (R Z7096 u83 83) u89 89),Z2227,Z2227⟩,⟨Z3182,(R Z7685 u85 85),Z3182,Z3182⟩⟩,⟨⟨(R u77 Z765 77),Z4294,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6460 u85 85),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2360 48),(R Z7243 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3427⟩,⟨⟨Z1133,Z4490,Z1133,Z1133⟩,⟨Z1943,(R (R Z6806 u83 83) u85 85),Z1943,Z1943⟩,⟨(R u51 (R u49 Z2591 49) 51),Z7369,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3668⟩⟩,⟨⟨⟨Z375,Z3982,Z375,Z375⟩,⟨Z1375,Z4710,Z1375,Z1375⟩,⟨Z2141,(R Z6989 u89 89),Z2141,Z2141⟩,⟨Z3018,(R Z7600 u83 83),Z3018,Z3018⟩⟩,⟨⟨Z599,Z4164,Z599,Z599⟩,⟨Z1570,(R Z6059 u89 89),Z1570,Z1570⟩,⟨(R u48 Z2248 48),Z7143,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3211,(R Z7709 u89 89),Z3211,Z3211⟩⟩,⟨⟨Z883,Z4348,Z883,Z883⟩,⟨(R u51 Z1782 51),Z6557,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨Z2401,Z7273,Z2401,Z2401⟩,Z3463⟩,⟨⟨Z1160,Z4530,Z1160,Z1160⟩,⟨Z1967,(R Z6836 u89 89),Z1967,Z1967⟩,⟨Z2748,(R (R Z7501 u85 85) u89 89),Z2748,Z2748⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3823,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1238 96),Z4594,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2014,Z6899,Z2014,Z2014⟩,⟨(R u119 (R Z2834 u115 115) 119),Z7528,(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨Z472,Z4044,Z472,Z472⟩,⟨(R u32 Z1432 32),Z4930,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2178,Z7028,Z2178,Z2178⟩,⟨(R u116 Z3092 116),(R (R Z7640 u85 85) u89 89),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),Z4214,(R u77 (R (R Z670 u69 69) u73 73) 77),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,⟨(R u96 Z1607 96),Z6287,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2301,Z7208,Z2301,Z2301⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7749,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z1011 u52 52),Z4410,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u116 Z1852 116),Z6732,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u112 Z2437 112),(R Z7324 u83 83),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3560⟩⟩,⟨⟨⟨Z261,Z3861,Z261,Z261⟩,⟨Z1316,Z4642,Z1316,Z1316⟩,⟨(R u48 Z2041 48),(R Z6948 u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u119 Z2876 119),Z7564,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R Z511 u66 66),Z4086,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1484,Z5217,Z1484,Z1484⟩,⟨Z2205,Z7059,Z2205,Z2205⟩,⟨Z3141,(R Z7660 u85 85),Z3141,Z3141⟩⟩,⟨⟨Z717,Z4258,Z717,Z717⟩,⟨(R u96 Z1649 96),(R (R Z6404 u83 83) u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u77 Z2337 77),(R Z7228 u85 85),(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3392,Z7802,Z3392,Z3392⟩⟩,⟨⟨Z1096,Z4450,Z1096,Z1096⟩,⟨(R Z1920 u69 69),(R Z6768 u89 89),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u112 Z2479 112),(R Z7345 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3632⟩⟩,⟨⟨⟨Z320,Z3879,Z320,Z320⟩,⟨(R Z1354 u89 89),Z4678,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2083,(R (R Z6971 u85 85) u89 89),Z2083,Z2083⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R Z7583 u83 83) u89 89),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4134,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1534 32),Z5723,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2233,(R Z7105 u83 83),Z2233,Z2233⟩,⟨Z3191,(R Z7690 u89 89),Z3191,Z3191⟩⟩,⟨⟨Z769,Z4310,Z769,Z769⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6465 u85 85),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2364 48),Z7248,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3434⟩,⟨⟨Z1139,Z4498,Z1139,Z1139⟩,⟨Z1950,(R Z6813 u83 83),Z1950,Z1950⟩,⟨(R u116 Z2674 116),Z7381,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3677⟩⟩,⟨⟨⟨Z380,Z3994,Z380,Z380⟩,⟨Z1385,Z4722,Z1385,Z1385⟩,⟨Z2146,Z6996,Z2146,Z2146⟩,⟨Z3035,(R Z7605 u83 83),Z3035,Z3035⟩⟩,⟨⟨Z606,Z4174,Z606,Z606⟩,⟨(R u32 Z1575 32),Z6083,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2255 48),Z7156,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3235 u55 55),(R Z7716 u89 89),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4362,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1814 u67 67) u115 115),Z6570,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2405 48),Z7285,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3488⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z4546,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z1971,Z6851,Z1971,Z1971⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7505 u85 85),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z3737,Z159,Z159⟩,⟨(R u32 Z1210 32),Z4562,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1976,Z6858,Z1976,Z1976⟩,⟨Z2775,(R Z7512 u89 89),Z2775,Z2775⟩⟩,⟨⟨Z389,Z4010,Z389,Z389⟩,⟨(R (R Z1410 u83 83) u89 89),Z4734,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2164,Z7004,Z2164,Z2164⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z7615 u83 83),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z614,Z4190,Z614,Z614⟩,⟨(R u32 Z1580 32),(R Z6122 u85 85),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2273 112),Z7178,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u119 Z3251 119),(R Z7731 u89 89),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4382,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨Z1822,Z6636,Z1822,Z1822⟩,⟨(R u48 Z2410 48),(R Z7308 u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3496⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z3830,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨(R u96 Z1247 96),Z4610,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u119 Z2019 119),Z6907,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2840,Z7538,Z2840,Z2840⟩⟩,⟨⟨(R Z482 u9 9),Z4056,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨(R u96 Z1450 96),Z5163,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2183,(R Z7040 u83 83),Z2183,Z2183⟩,⟨Z3105,(R Z7645 u85 85),Z3105,Z3105⟩⟩,⟨⟨(R Z695 u13 13),Z4226,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u32 Z1631 32),Z6361,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R Z2319 u13 13),(R (R Z7215 u83 83) u85 85),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3328,Z7773,Z3328,Z3328⟩⟩,⟨⟨Z1029,Z4424,Z1029,Z1029⟩,⟨(R u116 Z1858 116),Z6743,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u48 Z2464 48),(R Z7331 u83 83),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3579⟩⟩,⟨⟨⟨Z288,Z3868,Z288,Z288⟩,⟨Z1327,Z4654,Z1327,Z1327⟩,⟨(R u112 Z2058 112),Z6954,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2958,(R (R Z7569 u83 83) u85 85),Z2958,Z2958⟩⟩,⟨⟨Z531,Z4100,Z531,Z531⟩,⟨(R u77 Z1508 77),Z5239,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨Z2217,(R Z7083 u85 85),Z2217,Z2217⟩,⟨(R Z3157 u121 121),(R Z7668 u85 85),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R Z747 u13 13),Z4274,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u96 Z1654 96),(R Z6441 u83 83),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2342,(R Z7235 u85 85),Z2342,Z2342⟩,⟨Z3412,Z7824,Z3412,Z3412⟩⟩,⟨⟨Z1102,Z4468,Z1102,Z1102⟩,⟨Z1930,Z6777,Z1930,Z1930⟩,⟨(R u112 Z2487 112),Z7355,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3641⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z3884,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1360,Z4688,Z1360,Z1360⟩,⟨Z2110,(R Z6977 u85 85),Z2110,Z2110⟩,⟨Z2999,(R Z7590 u83 83),Z2999,Z2999⟩⟩,⟨⟨Z587,Z4146,Z587,Z587⟩,⟨(R u96 Z1549 96),(R Z5982 u85 85),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2238,(R Z7118 u89 89),Z2238,Z2238⟩,⟨Z3203,(R Z7697 u89 89),Z3203,Z3203⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4326,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1761 u66 66) u114 114),(R Z6492 u85 85),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2385 112),Z7257,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3452⟩,⟨⟨(R Z1144 u85 85),Z4514,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1957,(R Z6819 u85 85),Z1957,Z1957⟩,⟨(R u119 (R u113 Z2708 113) 119),(R (R Z7489 u83 83) u85 85),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3760,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u32 Z1218 32),Z4570,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2002 u55 55),Z6882,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R Z2782 u114 114),(R Z7517 u89 89),(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z398,Z4024,Z398,Z398⟩,⟨(R u32 Z1419 32),Z4744,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2168,Z7009,Z2168,Z2168⟩,⟨(R Z3077 u52 52),(R Z7631 u83 83),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R u77 Z648 77),Z4198,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u96 Z1600 96),(R Z6186 u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2280 112),Z7186,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u119 Z3255 119),Z7738,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4396,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R Z1843 u52 52),Z6717,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2430 112),Z7315,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3521⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z3847,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4622,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u119 Z2023 119),Z6914,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R (R Z2865 u52 52) u55 55),Z7544,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z498,Z4066,Z498,Z498⟩,⟨(R u96 Z1457 96),Z5198,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2187,Z7046,Z2187,Z2187⟩,⟨Z3121,(R Z7651 u85 85),Z3121,Z3121⟩⟩,⟨⟨(R u77 Z704 77),Z4234,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R u32 Z1642 32),Z6381,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2329,(R Z7219 u83 83),Z2329,Z2329⟩,⟨Z3339,Z7789,Z3339,Z3339⟩⟩,⟨⟨(R u116 Z1035 116),Z4434,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u116 Z1864 116),(R Z6753 u89 89),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u112 Z2472 112),(R Z7336 u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3614⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3872,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1347,Z4664,Z1347,Z1347⟩,⟨(R u112 Z2067 112),(R (R Z6959 u83 83) u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7575 u83 83) u85 85),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4114,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1521 32),Z5592,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2224,Z7092,Z2224,Z2224⟩,⟨Z3179,(R Z7679 u85 85),Z3179,Z3179⟩⟩,⟨⟨(R u77 Z762 77),Z4288,(R u77 Z762 77),(R u77 Z762 77)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6453 u85 85),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2351 48),(R Z7239 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3420,Z7846,Z3420,Z3420⟩⟩,⟨⟨Z1113,Z4482,Z1113,Z1113⟩,⟨Z1936,Z6797,Z1936,Z1936⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),Z7363,(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121)⟩,Z3660⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z3976,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1371,Z4698,Z1371,Z1371⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z6984 u89 89),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3009,(R Z7596 u83 83),Z3009,Z3009⟩⟩,⟨⟨Z593,Z4158,Z593,Z593⟩,⟨(R u96 Z1559 96),Z6045,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2242,Z7132,Z2242,Z2242⟩,⟨Z3207,(R Z7703 u89 89),Z3207,Z3207⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4342,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1770,Z6536,Z1770,Z1770⟩,⟨(R u112 Z2389 112),Z7267,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3458⟩,⟨⟨Z1149,Z4522,Z1149,Z1149⟩,⟨Z1962,(R Z6826 u85 85),Z1962,Z1962⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z7496 u83 83),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨Z185,Z3764,Z185,Z185⟩,⟨(R u96 Z1232 96),Z4584,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u119 Z2009 119),Z6892,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 Z2822 119),Z7523,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z405,Z4034,Z405,Z405⟩,⟨(R u32 Z1426 32),Z4921,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2172,Z7015,Z2172,Z2172⟩,⟨Z3082,(R (R Z7635 u85 85) u89 89),Z3082,Z3082⟩⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),Z4206,(R u77 (R (R Z666 u69 69) u73 73) 77),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,⟨(R u96 Z1604 96),Z6223,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2287 112),Z7205,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7745,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z992,Z4404,Z992,Z992⟩,⟨(R u116 Z1847 116),Z6723,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u112 Z2434 112),(R (R Z7321 u83 83) u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3555⟩⟩,⟨⟨⟨(R u5 Z249 5),Z3858,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨Z1312,Z4630,Z1312,Z1312⟩,⟨(R u48 Z2035 48),Z6930,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u119 Z2870 119),Z7551,(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4078,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1477,Z5213,Z1477,Z1477⟩,⟨Z2200,(R Z7055 u83 83),Z2200,Z2200⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7657 u85 85),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z714,Z4248,Z714,Z714⟩,⟨(R u96 Z1646 96),(R (R Z6401 u83 83) u85 85),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u77 Z2334 77),(R Z7225 u83 83),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3357,Z7798,Z3357,Z3357⟩⟩,⟨⟨(R u5 Z1056 5),Z4444,(R u5 Z1056 5),(R u5 Z1056 5)⟩,⟨(R u5 Z1880 5),Z6765,(R u5 Z1880 5),(R u5 Z1880 5)⟩,⟨(R u112 Z2476 112),(R Z7342 u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3618⟩⟩,⟨⟨⟨Z308,Z3876,Z308,Z308⟩,⟨Z1351,Z4672,Z1351,Z1351⟩,⟨(R u112 Z2074 112),(R Z6963 u83 83),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2985,(R (R Z7579 u83 83) u89 89),Z2985,Z2985⟩⟩,⟨⟨Z557,Z4126,Z557,Z557⟩,⟨(R u32 Z1531 32),Z5678,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2229,(R Z7098 u83 83),Z2229,Z2229⟩,⟨Z3184,(R Z7686 u85 85),Z3184,Z3184⟩⟩,⟨⟨(R u77 Z766 77),Z4298,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨Z1712,(R Z6461 u85 85),Z1712,Z1712⟩,⟨(R u48 Z2361 48),(R Z7245 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3430⟩,⟨⟨Z1134,Z4492,Z1134,Z1134⟩,⟨Z1945,(R (R Z6807 u83 83) u89 89),Z1945,Z1945⟩,⟨(R u116 Z2671 116),Z7370,(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3672⟩⟩,⟨⟨⟨Z377,Z3984,Z377,Z377⟩,⟨Z1376,Z4714,Z1376,Z1376⟩,⟨Z2143,(R Z6990 u89 89),Z2143,Z2143⟩,⟨(R u51 Z3019 51),(R Z7602 u83 83),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z600,Z4166,Z600,Z600⟩,⟨Z1572,Z6061,Z1572,Z1572⟩,⟨(R u48 Z2249 48),Z7144,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3223,(R Z7710 u89 89),Z3223,Z3223⟩⟩,⟨⟨Z894,Z4350,Z894,Z894⟩,⟨(R (R Z1787 u3 3) u33 33),Z6561,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2402 48),Z7275,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3464⟩,⟨⟨(R Z1173 u55 55),Z4532,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1968,(R Z6837 u89 89),Z1968,Z1968⟩,⟨Z2749,(R Z7502 u85 85),Z2749,Z2749⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3826,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1241 96),Z4596,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u119 Z2015 119),Z6903,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 (R Z2835 u115 115) 119),Z7531,(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨Z475,Z4046,Z475,Z475⟩,⟨(R u96 Z1440 96),Z4979,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2179,Z7029,Z2179,Z2179⟩,⟨(R u116 Z3093 116),(R (R Z7641 u85 85) u89 89),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z671,Z4216,Z671,Z671⟩,⟨(R u96 Z1608 96),(R Z6352 u83 83),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2303,Z7210,Z2303,Z2303⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7760,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z1014 u52 52),Z4414,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1853,Z6734,Z1853,Z1853⟩,⟨(R u48 Z2456 48),(R Z7325 u83 83),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3561⟩⟩,⟨⟨⟨Z262,Z3862,Z262,Z262⟩,⟨Z1317,Z4644,Z1317,Z1317⟩,⟨(R u48 Z2044 48),Z6949,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u116 Z2878 116),Z7565,(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨Z512,Z4090,Z512,Z512⟩,⟨Z1488,Z5222,Z1488,Z1488⟩,⟨Z2206,Z7061,Z2206,Z2206⟩,⟨Z3147,(R Z7662 u85 85),Z3147,Z3147⟩⟩,⟨⟨Z723,Z4260,Z723,Z723⟩,⟨(R u96 Z1650 96),(R Z6412 u83 83),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2338,(R Z7229 u85 85),Z2338,Z2338⟩,⟨Z3393,Z7809,Z3393,Z3393⟩⟩,⟨⟨Z1098,Z4454,Z1098,Z1098⟩,⟨(R Z1922 u69 69),Z6770,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u112 Z2481 112),(R Z7346 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3633⟩⟩,⟨⟨⟨Z334,Z3880,Z334,Z334⟩,⟨(R Z1355 u89 89),Z4680,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2084,(R Z6972 u85 85),Z2084,Z2084⟩,⟨(R (R Z2994 u114 114) u121 121),(R (R Z7585 u83 83) u89 89),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4136,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1535 32),Z5800,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2234,(R Z7109 u85 85),Z2234,Z2234⟩,⟨Z3192,(R Z7692 u89 89),Z3192,Z3192⟩⟩,⟨⟨Z775,Z4314,Z775,Z775⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6473 u85 85),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2375 112),Z7249,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3436⟩,⟨⟨Z1140,Z4502,Z1140,Z1140⟩,⟨Z1953,(R Z6815 u83 83),Z1953,Z1953⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),Z7390,(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,Z3680⟩⟩,⟨⟨⟨Z382,Z3996,Z382,Z382⟩,⟨Z1396,Z4726,Z1396,Z1396⟩,⟨Z2156,Z6998,Z2156,Z2156⟩,⟨Z3044,(R Z7607 u83 83),Z3044,Z3044⟩⟩,⟨⟨Z607,Z4176,Z607,Z607⟩,⟨(R u32 Z1576 32),Z6102,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2259 48),Z7166,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3236 u55 55),(R Z7717 u89 89),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4366,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1815 u67 67) u115 115),Z6571,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2406 48),Z7290,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3489⟩,⟨⟨Z1201,Z4550,Z1201,Z1201⟩,⟨Z1972,Z6853,Z1972,Z1972⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7507 u85 85),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44941 ok44941)
