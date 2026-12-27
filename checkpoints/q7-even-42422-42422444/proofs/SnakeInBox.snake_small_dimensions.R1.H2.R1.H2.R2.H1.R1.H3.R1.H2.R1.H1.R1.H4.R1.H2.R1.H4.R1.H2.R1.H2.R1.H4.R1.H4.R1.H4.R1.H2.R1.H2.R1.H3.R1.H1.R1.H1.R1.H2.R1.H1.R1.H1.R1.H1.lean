import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s42399 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3539291) (lf 1099005860212703252) (lf 1138821)) (node (lf 3288703017) (lf 138549404860488) (lf 3288703017) (lf 3288703017)) (node (lf 131406606491791) (lf 9150548929844295155764) (lf 131406606491791) (lf 131406606491791)) (node (lf 7584211049) (lf 747672307484491784) (lf 7584211049) (lf 7584211049))) (node (node (lf 87420906365067) (lf 734170311808974864) (lf 1099005860212703268) (lf 87420906365067)) (node (lf 12416639157) (lf 9298239956233342550032) (lf 12416639157) (lf 12416639157)) (node (lf 119311441748167) (lf 8855401038958056620110) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528306077785) (lf 9076842994153359736840) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12416393353) (lf 1116982328255512604) (lf 134156391448686) (lf 12416393353)) (node (lf 12819292319) (lf 7600833264370896437278) (lf 12819292319) (lf 12819292319)) (node (lf 6241869909) (lf 882794047180668942) (lf 6241869909) (lf 6241869909)) (node (lf 115457138711704186097745982) (lf 1098956382188765198) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 160531650773029) (lf 819750800632234030) (lf 9076843034835289964626) (lf 160531650773029)) (node (lf 57729796874311) (lf 8043591158634331406380) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 141303216980018) (lf 1908841) (lf 1908841)) (node (lf 3309861) (lf 1125984577425457172) (lf 3309861) (lf 3309861)))) (node (node (node (lf 84122371432581) (lf 3211625) (lf 115459056353306) (lf 84122371432581)) (node (lf 8855234388183685070992) (lf 1080977171206242382) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5436416017) (lf 8855355991966666555450) (lf 5436416017) (lf 5436416017)) (node (lf 8255365235) (lf 891787497707962376) (lf 8255365235) (lf 8255365235))) (node (node (lf 82208726765350394861289480) (lf 927831143100301328) (lf 7748515307749944885286) (lf 82208726765350394861289480)) (node (lf 11585104751533025091634) (lf 8043618169236979400728) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1777753) (lf 9372063002007264231514) (lf 1777753) (lf 1777753)) (node (lf 9445854497302006923448) (lf 891789696731086860) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 120407194837147) (lf 981874339568369694) (lf 1044943972181000242) (lf 120407194837147)) (node (lf 1564861) (lf 9371927861033094037534) (lf 1564861) (lf 1564861)) (node (lf 8523604055) (lf 141300398063636) (lf 8523604055) (lf 8523604055)) (node (lf 2105599) (lf 8781397854696597929998) (lf 2105599) (lf 2105599))) (node (node (lf 26940786647049) (lf 107214463893556) (lf 26940786647049) (lf 26940786647049)) (node (lf 129207314784459) (lf 9297996777246626889772) (lf 129207314784459) (lf 129207314784459)) (node (lf 136355080077480) (lf 1157536168196784198) (lf 136355080077480) (lf 136355080077480)) (node (lf 3522875) (lf 1044926379994693652) (lf 3522875) (lf 3522875)))) (node (node (node (lf 42333143965709) (lf 3178869) (lf 8781695098869074690074) (lf 42333143965709)) (node (lf 93091568025198314593222676) (lf 1117012565295038554) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12470512453668972429395) (lf 9372026955618059157562) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 139104933028069) (lf 9127215112) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7674566190327676371080) (lf 819744752580083736) (lf 15570108466) (lf 7674566190327676371080)) (node (lf 4094074909) (lf 6715398554930970476572) (lf 4094074909) (lf 4094074909)) (node (lf 14564368537) (lf 141296371269640) (lf 14564368537) (lf 14564368537)) (node (lf 140204713140459) (lf 9076545758776975998988) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 103914386186381) (lf 918826693899681832) (lf 1108013059601662002) (lf 103914386186381)) (node (lf 1614019) (lf 1080956277062434856) (lf 1614019) (lf 1614019)) (node (lf 778333) (lf 1157540563290570778) (lf 778333) (lf 778333)) (node (lf 3293453) (lf 1071934784022134798) (lf 3293453) (lf 3293453))) (node (node (lf 8560118009301034123400) (lf 918834390481076278) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912724082829) (lf 9371873825534146887724) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389484589) (lf 1157559258746617938) (lf 8389484589) (lf 8389484589)) (node (lf 3211591) (lf 111055640870932) (lf 3211591) (lf 3211591)))) (node (node (node (lf 95118293049477) (lf 3219847) (lf 108856349179940) (lf 95118293049477)) (node (lf 12819292327) (lf 8043492064049366286352) (lf 12819292327) (lf 12819292327)) (node (lf 134704470319301) (lf 1144052852273938504) (lf 134704470319301) (lf 134704470319301)) (node (lf 69827109511223) (lf 1098953083654127624) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 46732801187861) (lf 734173611149213724) (lf 130855172161606) (lf 46732801187861)) (node (lf 1564735) (lf 8043735265026314502172) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357895706) (lf 17248124940) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615709) (lf 1107962482066341900) (lf 8389615709) (lf 8389615709))) (node (node (lf 105014032031887) (lf 837764099630121004) (lf 9224480030123436720196) (lf 105014032031887)) (node (lf 1026932878448541828) (lf 9298275998224501112872) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2105553) (lf 1056818) (lf 2105553) (lf 2105553)) (node (lf 3375389) (lf 9003056021156922195982) (lf 3375389) (lf 3375389))) (node (node (lf 97318524477583) (lf 981886984287633466) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364644900102929465358) (lf 9150666020136072118318) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13503521126143666798638) (lf 6124949611188743929864) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3359055) (lf 945864778902454292) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597579) (lf 3440993) (lf 1108016358136594452) (lf 1597579)) (node (lf 7583703081) (lf 954875282128011340) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092566125297806) (lf 9372080995515052818484) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192074417) (lf 945830694041583624) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 113810124972175) (lf 878288798419763216) (lf 107763280150566) (lf 113810124972175)) (node (lf 12416622761) (lf 702645109585575960) (lf 12416622761) (lf 12416622761)) (node (lf 14564384967) (lf 9372062995410194464846) (lf 14564384967) (lf 14564384967)) (node (lf 113643749955257345633878072) (lf 5682236762817187397644) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1269787) (lf 774708756708950046) (lf 137455329034356) (lf 1269787)) (node (lf 17114325151) (lf 7600896314765679738910) (lf 17114325151) (lf 17114325151)) (node (lf 6241820749) (lf 1071934785297694734) (lf 6241820749) (lf 6241820749)) (node (lf 140204578824415) (lf 8559982882616152113166) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 30239724216359) (lf 918829992434565166) (lf 9076897078030818508882) (lf 30239724216359)) (node (lf 99135754527527676485877828) (lf 9371756731943835041836) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500509225) (lf 891820483057057825) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227943) (lf 107756703219732) (lf 3227943) (lf 3227943)))) (node (node (node (lf 756688309946753156) (lf 3309933) (lf 135250265948186) (lf 756688309946753156)) (node (lf 7717953587) (lf 963886879429279828) (lf 7717953587) (lf 7717953587)) (node (lf 14027448465) (lf 8855364999165921312826) (lf 14027448465) (lf 14027448465)) (node (lf 8255332403) (lf 1071931485487136776) (lf 8255332403) (lf 8255332403))) (node (node (lf 82209907429036952849055752) (lf 981874338628845584) (lf 9076680881059448520742) (lf 82209907429036952849055752)) (node (lf 138001528610971) (lf 9298077831044803428376) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973401625) (lf 9372081032898448162936) (lf 5973401625) (lf 5973401625)) (node (lf 69827377979483) (lf 693631310845132812) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 981871590655615114) (lf 1144003926154002462) (lf 1044946171204288562) (lf 981871590655615114)) (node (lf 2105535) (lf 9372080983420424912926) (lf 2105535) (lf 2105535)) (node (lf 8523603999) (lf 141302814277652) (lf 8523603999) (lf 8523603999)) (node (lf 3252619) (lf 107761669537806) (lf 3252619) (lf 3252619))) (node (node (lf 89464347826477860678565896) (lf 954862087988478004) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8043708269824413548682) (lf 981879282807144492) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1007723) (lf 1157560357452955718) (lf 1007723) (lf 1007723)) (node (lf 3440961) (lf 409620) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1207006484530167821) (lf 3342709) (lf 1071947978161569828) (lf 1207006484530167821)) (node (lf 16376070325) (lf 1135039058432458864) (lf 16376070325) (lf 16376070325)) (node (lf 119860996235458) (lf 1135019264605519944) (lf 119860996235458) (lf 119860996235458)) (node (lf 136905641074869) (lf 115457848393736) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 221205) (lf 89620398800920) (lf 16778215474) (lf 221205)) (node (lf 8389107741) (lf 8043618171436002656284) (lf 8389107741) (lf 8389107741)) (node (lf 51133398278171) (lf 1157533965012746248) (lf 51133398278171) (lf 51133398278171)) (node (lf 139105067032763) (lf 108861046964236) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 103364831715468) (lf 954870334661230632) (lf 1108019656671526962) (lf 103364831715468)) (node (lf 1613893) (lf 8043699242826365239336) (lf 1613893) (lf 1613893)) (node (lf 778273) (lf 2105380) (lf 778273) (lf 778273)) (node (lf 3408145) (lf 8560172033800502018062) (lf 3408145) (lf 3408145))) (node (node (lf 3020201997) (lf 981884785264377910) (lf 3020201997) (lf 3020201997)) (node (lf 936861435992506508) (lf 9298239971626505338924) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7583932461) (lf 1157559260223012968) (lf 7583932461) (lf 7583932461)) (node (lf 3342663) (lf 134148203626516) (lf 3342663) (lf 3342663)))) (node (node (node (lf 6346382602072256233604) (lf 3416479) (lf 891820483057057828) (lf 6346382602072256233604)) (node (lf 1107989974287311014) (lf 774698305577123856) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 134154915848402) (lf 8855392030659290234956) (lf 134154915848402) (lf 134154915848402)) (node (lf 13798705064518622036022) (lf 7453367386077380771848) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 14429905055) (lf 783715955829489692) (lf 134153975529546) (lf 14429905055)) (node (lf 8523341883) (lf 8855419025868775440412) (lf 8523341883) (lf 8523341883)) (node (lf 138003676356811) (lf 1157533965281181708) (lf 138003676356811) (lf 138003676356811)) (node (lf 139105067245757) (lf 9076842996352382992396) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 8191210140627843104910) (lf 918841537910636588) (lf 9224281872839343685702) (lf 8191210140627843104910)) (node (lf 47834058006599) (lf 783720897994670124) (lf 47834058006599) (lf 47834058006599)) (node (lf 23757471850) (lf 17248632906) (lf 23757471850) (lf 23757471850)) (node (lf 3490077) (lf 9224470993237368012814) (lf 3490077) (lf 3490077))) (node (node (lf 131404458745999) (lf 1135009371618508858) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858300559) (lf 9372062977818008420398) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203907735727) (lf 7305541231908302716936) (lf 140203907735727) (lf 140203907735727)) (node (lf 3293523) (lf 945866977925742612) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 13221601413) (lf 3539297) (lf 84665751076890) (lf 13221601413)) (node (lf 11879702673) (lf 981896882039767116) (lf 11879702673) (lf 11879702673)) (node (lf 5436465229) (lf 9298239977124063477814) (lf 5436465229) (lf 5436465229)) (node (lf 1153054011731804336) (lf 1125974681820758024) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 113811198697611) (lf 783715955024183312) (lf 135251071254566) (lf 113811198697611)) (node (lf 16711622825) (lf 6346436649659320827928) (lf 16711622825) (lf 16711622825)) (node (lf 14967038163) (lf 9298276022413756923988) (lf 14967038163) (lf 14967038163)) (node (lf 136905775456473) (lf 7305550241306580729868) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3959660571) (lf 819744752982736926) (lf 945863679390810162) (lf 3959660571)) (node (lf 516145) (lf 9297996769550045495326) (lf 516145) (lf 516145)) (node (lf 6241755165) (lf 1157562552718147598) (lf 6241755165) (lf 6241755165)) (node (lf 9445881521099733975230) (lf 78068681310222) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 100617059377319) (lf 981880387217866798) (lf 9076870068527682142312) (lf 100617059377319)) (node (lf 1663051) (lf 9371765739143089799212) (lf 1663051) (lf 1663051)) (node (lf 1621361843598065704) (lf 945863679390810145) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3522857) (lf 127550328438804) (lf 3522857) (lf 3522857)))) (node (node (node (lf 9597722763) (lf 3309935) (lf 7453367395972985421850) (lf 9597722763)) (node (lf 1482805) (lf 1135023665269669972) (lf 1482805) (lf 1482805)) (node (lf 1080978823360118928) (lf 8855392020763685584954) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 68727597867093) (lf 91268592222216) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 97316511015049) (lf 1144003925214478352) (lf 9002956955159259398182) (lf 97316511015049)) (node (lf 137451571470490) (lf 6862900449926877265948) (lf 137451571470490) (lf 137451571470490)) (node (lf 8120901705) (lf 141303216980001) (lf 8120901705) (lf 8120901705)) (node (lf 68727731871803) (lf 9395535884) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1286173) (lf 810740302842593320) (lf 1126010965704917042) (lf 1286173)) (node (lf 2105533) (lf 7527046293573482151976) (lf 2105533) (lf 2105533)) (node (lf 14967070879) (lf 141303753916436) (lf 14967070879) (lf 14967070879)) (node (lf 3449251) (lf 127552879132686) (lf 3449251) (lf 3449251))) (node (node (lf 128105521160359) (lf 981891933230809140) (lf 128105521160359) (lf 128105521160359)) (node (lf 1679437) (lf 8043699245025388494892) (lf 1679437) (lf 1679437)) (node (lf 8255266891) (lf 1071967769371164705) (lf 8255266891) (lf 8255266891)) (node (lf 3547567) (lf 14093533204) (lf 3547567) (lf 3547567)))) (node (node (node (lf 112710479093899) (lf 3375481) (lf 13288128548) (lf 112710479093899)) (node (lf 31339772796967) (lf 1135043456478969976) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135158341) (lf 1080983764853276744) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135043461982748884) (lf 135249057988616) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 679963) (lf 954852741401444376) (lf 127556503011396) (lf 679963)) (node (lf 16980091067) (lf 9371783744745506291740) (lf 16980091067) (lf 16980091067)) (node (lf 52232909905995) (lf 1157559253780561928) (lf 52232909905995) (lf 52232909905995)) (node (lf 1144052860663447770) (lf 130851279847436) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 10551816850933027127310) (lf 1116985077504344104) (lf 8560181070686570725444) (lf 10551816850933027127310)) (node (lf 178126521434181) (lf 9150512894450206359592) (lf 178126521434181) (lf 178126521434181)) (node (lf 106390194915959185433296928) (lf 141303619682340) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522833) (lf 8560181040999756775438) (lf 3522833) (lf 3522833))) (node (node (lf 103365905588364) (lf 1135007172595253302) (lf 103365905588364) (lf 103365905588364)) (node (lf 1695823) (lf 7600896323561772761134) (lf 1695823) (lf 1695823)) (node (lf 1639371844128178220) (lf 1157559260625666158) (lf 1639371844128178220) (lf 1639371844128178220)) (node (lf 3539273) (lf 909834881834975252) (lf 3539273) (lf 3539273)))) (node (node (node (lf 7527046286980775231620) (lf 3539325) (lf 1098986069003108388) (lf 7527046286980775231620)) (node (lf 3825655833) (lf 8855211853688846254096) (lf 3825655833) (lf 3825655833)) (node (lf 65426915254343) (lf 8855419052257054507084) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905775308983) (lf 8560181037701221892104) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14362787992) (lf 89620667236380) (lf 130855977467986) (lf 14362787992)) (node (lf 4228243487) (lf 9150666010240467468316) (lf 4228243487) (lf 4228243487)) (node (lf 120410684874907) (lf 1157559254048997388) (lf 120410684874907) (lf 120410684874907)) (node (lf 140754468896956) (lf 693632409685622798) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 270361) (lf 963864889196724268) (lf 9076843028238220197958) (lf 270361)) (node (lf 179226167279687) (lf 9371729710346070769708) (lf 179226167279687) (lf 179226167279687)) (node (lf 1925315) (lf 17248977012) (lf 1925315) (lf 1925315)) (node (lf 3440927) (lf 882790193923571732) (lf 3440927) (lf 3440927))) (node (node (lf 1071961176731410574) (lf 113260637044808) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 122609439695047) (lf 8855274923874838855732) (lf 122609439695047) (lf 122609439695047)) (node (lf 131407411798191) (lf 6124958618387998687240) (lf 131407411798191) (lf 131407411798191)) (node (lf 3424599) (lf 1107996566926999572) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 40133852274697) (lf 3260771) (lf 10335174682) (lf 40133852274697)) (node (lf 16174686381) (lf 1144026466477916236) (lf 16174686381) (lf 16174686381)) (node (lf 5436448841) (lf 981886979388538938) (lf 5436448841) (lf 5436448841)) (node (lf 7986913395) (lf 747672307484622856) (lf 7986913395) (lf 7986913395))) (node (node (lf 927837190414786698) (lf 89619861930000) (lf 1071947978161668134) (lf 927837190414786698)) (node (lf 67624059232283) (lf 7527046284777389129752) (lf 67624059232283) (lf 67624059232283)) (node (lf 14967038151) (lf 9150666044325327929434) (lf 14967038151) (lf 14967038151)) (node (lf 136905641107641) (lf 76968230027276) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 6107160603) (lf 918823944785068062) (lf 1107993268392067122) (lf 6107160603)) (node (lf 466993) (lf 8043708244528061857822) (lf 466993) (lf 466993)) (node (lf 6376087631) (lf 1318932) (lf 6376087631) (lf 6376087631)) (node (lf 1056895) (lf 747675606824828942) (lf 1056895) (lf 1056895))) (node (node (lf 1384489) (lf 1144009973803499566) (lf 1384489) (lf 1384489)) (node (lf 1486246157188956235) (lf 7896044227642150830124) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 136905372803241) (lf 1098986069003108385) (lf 136905372803241) (lf 136905372803241)) (node (lf 3359031) (lf 882796790993436692) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13624270987) (lf 3457393) (lf 7453376403172240179226) (lf 13624270987)) (node (lf 64324987412517) (lf 1117010366271782998) (lf 64324987412517) (lf 64324987412517)) (node (lf 7718215763) (lf 9298140900131284402234) (lf 7718215763) (lf 7718215763)) (node (lf 13724936103172250681428) (lf 7453232278088559411208) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 114908697043081) (lf 878294296514854936) (lf 13153894450) (lf 114908697043081)) (node (lf 4094124077) (lf 6641602571436743295004) (lf 4094124077) (lf 4094124077)) (node (lf 14564384981) (lf 630578723279699976) (lf 14564384981) (lf 14564384981)) (node (lf 114248139091603013227069530) (lf 1107962482066227212) (lf 114248139091603013227069530) (lf 114248139091603013227069530))) (node (node (lf 85837127537679366701088780) (lf 837761900606865448) (lf 1108000964973576242) (lf 85837127537679366701088780)) (node (lf 1450145) (lf 8855274917277769089064) (lf 1450145) (lf 1450145)) (node (lf 17114587343) (lf 141297579343898) (lf 17114587343) (lf 17114587343)) (node (lf 3383707) (lf 137448483930126) (lf 3383707) (lf 3383707))) (node (node (lf 828759099802173576) (lf 1144013272338382900) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 6241755205) (lf 9371864818334892130348) (lf 6241755205) (lf 6241755205)) (node (lf 137454927306954) (lf 1157562556744679498) (lf 137454927306954) (lf 137454927306954)) (node (lf 3260741) (lf 16509747220) (lf 3260741) (lf 3260741)))) (node (node (node (lf 112709673787525) (lf 3473785) (lf 15972810788) (lf 112709673787525)) (node (lf 65424633258023) (lf 6862891436130552741904) (lf 65424633258023) (lf 65424633258023)) (node (lf 102762089264516544363790356) (lf 1135039055815114824) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1135041811574325428) (lf 909801896485994504) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 5704491029) (lf 1080953530968047640) (lf 137452107808836) (lf 5704491029)) (node (lf 12684992669) (lf 8043699236229295472668) (lf 12684992669) (lf 12684992669)) (node (lf 67626072694811) (lf 141296639574028) (lf 67626072694811) (lf 67626072694811)) (node (lf 1144052309766652090) (lf 891789696731332620) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 10551960982613844549646) (lf 783720904101576748) (lf 8781596042767016542276) (lf 10551960982613844549646)) (node (lf 125907840311429) (lf 9150566937645734903848) (lf 125907840311429) (lf 125907840311429)) (node (lf 1826977) (lf 1157552658723962918) (lf 1826977) (lf 1826977)) (node (lf 3424537) (lf 8560199055398266290190) (lf 3424537) (lf 3424537))) (node (node (lf 26941189316623) (lf 918836589504331834) (lf 26941189316623) (lf 26941189316623)) (node (lf 43435743043599) (lf 1135002771931070510) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826572574767) (lf 1157562559563251828) (lf 69826572574767) (lf 69826572574767)) (node (lf 3293515) (lf 1098986069003108372) (lf 3293515) (lf 3293515)))) (node (node (node (lf 43432789811215) (lf 3441023) (lf 1044950569250865188) (lf 43432789811215)) (node (lf 8120639541) (lf 8043618164838932889616) (lf 8120639541) (lf 8120639541)) (node (lf 12617996333166656897094) (lf 9372026965513663807564) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 136356019486902) (lf 8560235080896750436360) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 10330573015638421438472) (lf 954870333855924252) (lf 130857453863016) (lf 10330573015638421438472)) (node (lf 12819325103) (lf 6420241643651337650206) (lf 12819325103) (lf 12819325103)) (node (lf 999919527894007962) (lf 78073982910478) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 69827243663455) (lf 78068681179150) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 1319065) (lf 1135001675037114412) (lf 9224444004624952574026) (lf 1319065)) (node (lf 14362927298) (lf 7527082324569524437036) (lf 14362927298) (lf 14362927298)) (node (lf 16443580645) (lf 141300532297778) (lf 16443580645) (lf 16443580645)) (node (lf 3178789) (lf 1044919782924828692) (lf 3178789) (lf 3178789))) (node (node (lf 3288719405) (lf 117660831105096) (lf 3288719405) (lf 3288719405)) (node (lf 122609439694991) (lf 7822338320538517733428) (lf 122609439694991) (lf 122609439694991)) (node (lf 1080995317913600174) (lf 8559928836122088685576) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3359067) (lf 1098993765584617492) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 1335429) (lf 3318163) (lf 1108013059601661972) (lf 1335429)) (node (lf 3288702993) (lf 139648916504648) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092566125297862) (lf 8855419039062914973748) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584211025) (lf 9126969352) (lf 7584211025) (lf 7584211025))) (node (node (lf 96216999387275) (lf 878285499884830736) (lf 1108013059601661988) (lf 96216999387275)) (node (lf 12416639145) (lf 9298275985030361579536) (lf 12416639145) (lf 12416639145)) (node (lf 135804250415315) (lf 9150666037728258162766) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955258445950943320) (lf 9224416946743304585224) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14563877001) (lf 1134996726765027356) (lf 135255903092846) (lf 14563877001)) (node (lf 17114325175) (lf 8043555122140730982430) (lf 17114325175) (lf 17114325175)) (node (lf 6241869901) (lf 1157532865903755278) (lf 6241869901) (lf 6241869901)) (node (lf 115457138711701987074490430) (lf 84671925010446) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 160532187643941) (lf 837765199141748782) (lf 9224416987425234813010) (lf 160532187643941)) (node (lf 57729259986953) (lf 8855247897879028072492) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642313) (lf 141303619682354) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326245) (lf 91262015537172) (lf 3326245) (lf 3326245)))) (node (node (node (lf 92918464454789) (lf 3309929) (lf 127553684439066) (lf 92918464454789)) (node (lf 32439284441139) (lf 1117005968225271886) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965201) (lf 9150503897146556252218) (lf 7583965201) (lf 7583965201)) (node (lf 7986896979) (lf 909801896485879816) (lf 7986896979) (lf 7986896979))) (node (node (lf 82209907356971112272592904) (lf 954852740864573456) (lf 8560172046994641551398) (lf 82209907356971112272592904)) (node (lf 94905178124558541550665754) (lf 8855274908481676066840) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973401685) (lf 9298276037806919712880) (lf 5973401685) (lf 5973401685)) (node (lf 9445854496202495295672) (lf 945832893064839180) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 120409073885339) (lf 1080953531370700830) (lf 1071965570347876402) (lf 120409073885339)) (node (lf 1564857) (lf 9150666011339979096094) (lf 1564857) (lf 1564857)) (node (lf 6376054815) (lf 141300800765972) (lf 6376054815) (lf 6376054815)) (node (lf 2105597) (lf 9076545759876487626766) (lf 2105597) (lf 2105597))) (node (node (lf 57727112224777) (lf 918833290969448500) (lf 57727112224777) (lf 57727112224777)) (node (lf 129207314800843) (lf 9371783753541599313964) (lf 129207314800843) (lf 129207314800843)) (node (lf 136355549880488) (lf 1157552660871446598) (lf 136355549880488) (lf 136355549880488)) (node (lf 3350935) (lf 1071947978161569812) (lf 3350935) (lf 3350935)))) (node (node (node (lf 42334217707533) (lf 3195253) (lf 11140382756) (lf 42334217707533)) (node (lf 12617973941) (lf 1135026963804553306) (lf 12617973941) (lf 12617973941)) (node (lf 120410953392339) (lf 9298276008120105762874) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028053) (lf 107761266884616) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7674638256168252850316) (lf 878301993096364056) (lf 15972810802) (lf 7674638256168252850316)) (node (lf 8389107765) (lf 6862972507520915324956) (lf 8389107765) (lf 8389107765)) (node (lf 16711884953) (lf 1157516372826439688) (lf 16711884953) (lf 16711884953)) (node (lf 140204713140443) (lf 9224119711366920847372) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 87971467575436) (lf 918841537642201128) (lf 1099009158747635762) (lf 87971467575436)) (node (lf 1630403) (lf 1134999473396187176) (lf 1630403) (lf 1630403)) (node (lf 778329) (lf 1157552657918656538) (lf 778329) (lf 778329)) (node (lf 3326221) (lf 1098956382189010958) (lf 3326221) (lf 3326221))) (node (node (lf 1044936280432255112) (lf 927841589735833654) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 112713566560397) (lf 9298113870836938735660) (lf 112713566560397) (lf 112713566560397)) (node (lf 7181279277) (lf 1157560358258262098) (lf 7181279277) (lf 7181279277)) (node (lf 3227975) (lf 115454224252948) (lf 3227975) (lf 3227975)))) (node (node (node (lf 112710479093893) (lf 3244411) (lf 115454224252964) (lf 112710479093893)) (node (lf 135802505322663) (lf 8855193839290336739344) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704738771141) (lf 8855365009061525962828) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528440148023) (lf 1107960283043086344) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12282224793) (lf 756694358065217564) (lf 115462277578826) (lf 12282224793)) (node (lf 4228341815) (lf 9298113862040845713436) (lf 4228341815) (lf 4228341815)) (node (lf 122610245066955) (lf 882794047046451212) (lf 122610245066955) (lf 122610245066955)) (node (lf 8389615677) (lf 9076680866765797359628) (lf 8389615677) (lf 8389615677))) (node (node (lf 122606218076303) (lf 94568939323436) (lf 7748542346939895201862) (lf 122606218076303)) (node (lf 1026937276495052932) (lf 9372062974519473537064) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1712289) (lf 2105394) (lf 1712289) (lf 1712289)) (node (lf 3391773) (lf 9003083042754686468110) (lf 3391773) (lf 3391773))) (node (node (lf 131403519221903) (lf 981891933633462330) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364644900102929432590) (lf 9298239972726016966702) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13503584176538449985582) (lf 76974940848136) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3408207) (lf 1071965570347876372) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 106663500660868) (lf 3473761) (lf 1108019656671526932) (lf 106663500660868)) (node (lf 7583703057) (lf 954875284275494988) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092566125265038) (lf 8043618185729653817398) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507191877809) (lf 1044909887320129544) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 113811198713999) (lf 756694357259911184) (lf 111061815083046) (lf 113811198713999)) (node (lf 12416622745) (lf 8043483061248158040088) (lf 12416622745) (lf 12416622745)) (node (lf 16577667287) (lf 9372081009808703979598) (lf 16577667287) (lf 16577667287)) (node (lf 136905775554793) (lf 6124958620587021942796) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 2080612379) (lf 783715955963707422) (lf 137455463252086) (lf 2080612379)) (node (lf 9371806279240076607646) (lf 8043618172535514284062) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8389369941) (lf 1157555955648282638) (lf 8389369941) (lf 8389369941)) (node (lf 140204578824383) (lf 8781343811501069385742) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 161631296618535) (lf 927837191689322542) (lf 9224471030620763357266) (lf 161631296618535)) (node (lf 99135164195684672269221896) (lf 6863008545114027376684) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1621361844068098120) (lf 891820487016497220) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3309863) (lf 108856349065236) (lf 3309863) (lf 3309863)))) (node (node (node (lf 83572548509828) (lf 3211631) (lf 137449289236506) (lf 83572548509828)) (node (lf 3959873587) (lf 981901277938794580) (lf 3959873587) (lf 3959873587)) (node (lf 16174948557) (lf 9298086856935755857978) (lf 16174948557) (lf 16174948557)) (node (lf 7718199347) (lf 1098953083654012936) (lf 7718199347) (lf 7718199347))) (node (node (lf 79724190736521) (lf 1080953530431176720) (lf 8560181054193896308774) (lf 79724190736521)) (node (lf 104466222637210) (lf 9372026936926361485336) (lf 104466222637210) (lf 104466222637210)) (node (lf 5973385289) (lf 141300398063649) (lf 5973385289) (lf 5973385289)) (node (lf 69827377979451) (lf 6125012663782550487052) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 981886983952629915) (lf 774711505823563816) (lf 1071967769371164722) (lf 981886983952629915)) (node (lf 1548473) (lf 6641602578033813061672) (lf 1548473) (lf 1548473)) (node (lf 14967070935) (lf 141303216979988) (lf 14967070935) (lf 14967070935)) (node (lf 3318163) (lf 108861181181966) (lf 3318163) (lf 3318163))) (node (node (lf 97318121824393) (lf 954870335466537012) (lf 97318121824393) (lf 97318121824393)) (node (lf 8634004080183119200394) (lf 1080958476085690412) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 876619) (lf 1157562556476244038) (lf 876619) (lf 876619)) (node (lf 3473729) (lf 13153894420) (lf 3473729) (lf 3473729)))) (node (node (node (lf 95117487743115) (lf 3211639) (lf 1125991174495322148) (lf 95117487743115)) (node (lf 16376103093) (lf 1135039060579942512) (lf 16376103093) (lf 16376103093)) (node (lf 119861130453186) (lf 1080977167783411784) (lf 119861130453186) (lf 119861130453186)) (node (lf 139104664461525) (lf 127552476479496) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 417813) (lf 107212584845336) (lf 108864805060676) (lf 417813)) (node (lf 12685107381) (lf 8855274910680699322396) (lf 12685107381) (lf 12685107381)) (node (lf 67626206978123) (lf 1157536164036034568) (lf 67626206978123) (lf 67626206978123)) (node (lf 140204578791643) (lf 111060070252556) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 34636696870927) (lf 963862690173468712) (lf 1126034055449444402) (lf 34636696870927)) (node (lf 46734412161093) (lf 8855355982071061905448) (lf 46734412161093) (lf 46734412161093)) (node (lf 761945) (lf 141300800765988) (lf 761945) (lf 761945)) (node (lf 3440913) (lf 8781532962685419290638) (lf 3440913) (lf 3440913))) (node (node (lf 103365905588364) (lf 981891933365026870) (lf 103365905588364) (lf 103365905588364)) (node (lf 114362968260748) (lf 9372026947921477763116) (lf 114362968260748) (lf 114362968260748)) (node (lf 8389238829) (lf 1108013059601661985) (lf 8389238829) (lf 8389238829)) (node (lf 3424585) (lf 135247849472020) (lf 3424585) (lf 3424585)))) (node (node (node (lf 7526974222789667537028) (lf 3441021) (lf 945863679390810148) (lf 7526974222789667537028)) (node (lf 1515577) (lf 7527046280379342618640) (lf 1515577) (lf 1515577)) (node (lf 134154714497220) (lf 9150539935839179931724) (lf 134154714497220) (lf 134154714497220)) (node (lf 13798732086116386258998) (lf 7748515291257270468616) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 12215107736) (lf 810737553593761820) (lf 135253487173706) (lf 12215107736)) (node (lf 4228309039) (lf 9150566931048665137180) (lf 4228309039) (lf 4228309039)) (node (lf 122610245001371) (lf 945844441829752844) (lf 122610245001371) (lf 122610245001371)) (node (lf 140754468946164) (lf 9076870017950147264524) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 1318945) (lf 927836092177694764) (lf 8781596043866528170054) (lf 1318945)) (node (lf 1468220762757857351) (lf 7600842279266732589100) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1925349) (lf 17248698450) (lf 1925349) (lf 1925349)) (node (lf 3522845) (lf 84664811470868) (lf 3522845) (lf 3522845))) (node (node (lf 855780697969049742) (lf 1144016570873266234) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 131405666967751) (lf 9372080992216517935150) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507191861423) (lf 8559919828922833928200) (lf 132507191861423) (lf 132507191861423)) (node (lf 3391829) (lf 1044946171204288532) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 107761535877253) (lf 3162467) (lf 91269800181786) (lf 107761535877253)) (node (lf 16174686383) (lf 1080976071694614604) (lf 16174686383) (lf 16174686383)) (node (lf 5436465225) (lf 9372026953419035902006) (lf 5436465225) (lf 5436465225)) (node (lf 1153054011731607728) (lf 84671522357256) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 113811198828687) (lf 810737552788455440) (lf 882796790993535014) (lf 113811198828687)) (node (lf 16711622809) (lf 7822176175558769311768) (lf 16711622809) (lf 16711622809)) (node (lf 135804116164807) (lf 9372081013107238862932) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775456441) (lf 8781289767206029213708) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6107144219) (lf 837759151492251678) (lf 1044942872669356082) (lf 6107144219)) (node (lf 1056831) (lf 9371783745845017919518) (lf 1056831) (lf 1056831)) (node (lf 8389369885) (lf 84671052595220) (lf 8389369885) (lf 8389369885)) (node (lf 9445881521099197104318) (lf 909805195020763150) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 95668787273890) (lf 1080959579020197934) (lf 9224480049914646020200) (lf 95668787273890)) (node (lf 50033081294923) (lf 837764093523214380) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905372803301) (lf 1157540566109143108) (lf 136905372803301) (lf 136905372803301)) (node (lf 3457327) (lf 130849265975316) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10403029131) (lf 3375473) (lf 7748515301152875118618) (lf 10403029131)) (node (lf 31339638579237) (lf 1144030864524427348) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728595) (lf 8855401027962940342330) (lf 1728595) (lf 1728595)) (node (lf 68727597867061) (lf 747672308289945608) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 114908697059465) (lf 734172511369134104) (lf 8781695105466144456742) (lf 114908697059465)) (node (lf 137451705688218) (lf 8043492070646436053020) (lf 137451705688218) (lf 137451705688218)) (node (lf 5973286937) (lf 141303753916449) (lf 5973286937) (lf 5973286937)) (node (lf 69827243696219) (lf 76969169682444) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 15944730714125) (lf 878300894658461736) (lf 1044950569250865202) (lf 15944730714125)) (node (lf 1515697) (lf 8855211866882985787432) (lf 1515697) (lf 1515697)) (node (lf 14967038159) (lf 141304022384660) (lf 14967038159) (lf 14967038159)) (node (lf 3482023) (lf 130851414065166) (lf 3482023) (lf 3482023))) (node (node (lf 128104447402121) (lf 1080962877555081268) (lf 128104447402121) (lf 128104447402121)) (node (lf 5167996997) (lf 8855355984270085161004) (lf 5167996997) (lf 5167996997)) (node (lf 16846282987) (lf 1157555959674814538) (lf 16846282987) (lf 16846282987)) (node (lf 3178821) (lf 15570108436) (lf 3178821) (lf 3178821)))) (node (node (node (lf 112711552835723) (lf 3408249) (lf 13556596772) (lf 112711552835723)) (node (lf 65424767508519) (lf 1144050655733727352) (lf 65424767508519) (lf 65424767508519)) (node (lf 46734814781461) (lf 1117012562409111624) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135043461982748852) (lf 137448081276936) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 679987) (lf 954870333587488792) (lf 130855037943876) (lf 679987)) (node (lf 12685058221) (lf 954848888547246108) (lf 12685058221) (lf 12685058221)) (node (lf 67626341195803) (lf 1157560353292206088) (lf 67626341195803) (lf 67626341195803)) (node (lf 1144052860663447738) (lf 134149814779916) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 10551960966121102983182) (lf 1134999476013858856) (lf 7748542345840383574084) (lf 10551960966121102983182)) (node (lf 178126521466949) (lf 8043735271623384268840) (lf 178126521466949) (lf 178126521466949)) (node (lf 1827033) (lf 141304022384676) (lf 1827033) (lf 1827033)) (node (lf 3358995) (lf 8781541969884674048014) (lf 3358995) (lf 3358995))) (node (node (lf 12617883788) (lf 1144014371850010678) (lf 12617883788) (lf 12617883788)) (node (lf 44535523139655) (lf 8043618181331607306286) (lf 44535523139655) (lf 44535523139655)) (node (lf 1639378441197944876) (lf 1157560360137310318) (lf 1639378441197944876) (lf 1639378441197944876)) (node (lf 3162443) (lf 945863679390810132) (lf 3162443) (lf 3162443)))) (node (node (node (lf 7527046286980976582788) (lf 3359103) (lf 1044943972181000228) (lf 7527046286980976582788)) (node (lf 8120639543) (lf 9150359758868735950864) (lf 8120639543) (lf 8120639543)) (node (lf 65426781003847) (lf 9298140910026889052236) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204310192311) (lf 8781541966586139164680) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14362787998) (lf 918823944650850332) (lf 134154512400466) (lf 14362787998)) (node (lf 8523341871) (lf 9298239962830412316700) (lf 8523341871) (lf 8523341871)) (node (lf 138003407855771) (lf 1157560353560641548) (lf 138003407855771) (lf 138003407855771)) (node (lf 2089087) (lf 78067741655054) (lf 2089087) (lf 2089087))) (node (node (lf 270353) (lf 981879287706239020) (lf 9224480031222948347974) (lf 270353)) (node (lf 179226167328839) (lf 6715425585324827770924) (lf 179226167328839) (lf 179226167328839)) (node (lf 1925283) (lf 17248993398) (lf 1925283) (lf 1925283)) (node (lf 3473695) (lf 891797393312530452) (lf 3473695) (lf 3473695))) (node (node (lf 8781505959783715618958) (lf 116559171977288) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405532717255) (lf 9297996781644673400884) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203773255855) (lf 78074452492296) (lf 140203773255855) (lf 140203773255855)) (node (lf 3473751) (lf 1126010965704917012) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 40134926016521) (lf 3309923) (lf 107762474844186) (lf 40134926016521)) (node (lf 11879653521) (lf 954876381639639118) (lf 11879653521) (lf 11879653521)) (node (lf 7583965261) (lf 1080966172667084858) (lf 7583965261) (lf 7583965261)) (node (lf 8255348851) (lf 9127100424) (lf 8255348851) (lf 8255348851))) (node (node (lf 927837191354310794) (lf 107212047974416) (lf 1098969576328544294) (lf 927837191354310794)) (node (lf 34638576115739) (lf 7822194189957278826520) (lf 34638576115739) (lf 34638576115739)) (node (lf 16577716439) (lf 9298239996915272777818) (lf 16577716439) (lf 16577716439)) (node (lf 9445854497302812360920) (lf 747674506507747340) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 50031738740763) (lf 927831144039825438) (lf 1126007667169984562) (lf 50031738740763)) (node (lf 1056825) (lf 8855419026968287068190) (lf 1056825) (lf 1056825)) (node (lf 8523604059) (lf 2105364) (lf 8523604059) (lf 8523604059)) (node (lf 1056893) (lf 7305658328797149446158) (lf 1056893) (lf 1056893))) (node (node (lf 22542605918217) (lf 819754099167117364) (lf 22542605918217) (lf 22542605918217)) (node (lf 1486246157188972619) (lf 8043618180232095678508) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 136355549880548) (lf 1157559257807093828) (lf 136355549880548) (lf 136355549880548)) (node (lf 3359035) (lf 891803990382395412) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13624369291) (lf 3482023) (lf 7748524308352129875994) (lf 13624369291)) (node (lf 64324987412501) (lf 1135024764781297750) (lf 64324987412501) (lf 64324987412501)) (node (lf 6107619411) (lf 9371927876426256826426) (lf 6107619411) (lf 6107619411)) (node (lf 13724936103172250681396) (lf 7748380183268449107976) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 114910844559501) (lf 774708756306296856) (lf 13288128562) (lf 114910844559501)) (node (lf 4094124061) (lf 6862963500321660567580) (lf 4094124061) (lf 4094124061)) (node (lf 16711885015) (lf 1157502079175065608) (lf 16711885015) (lf 16711885015)) (node (lf 114248139091603013227069498) (lf 91268860657676) (lf 114248139091603013227069498) (lf 114248139091603013227069498))) (node (node (lf 85837127663781805736280084) (lf 878304193193394216) (lf 1126015363751493682) (lf 85837127663781805736280084)) (node (lf 2105521) (lf 9150422822457658785832) (lf 2105521) (lf 2105521)) (node (lf 14966972575) (lf 1157532866709061658) (lf 14966972575) (lf 14966972575)) (node (lf 3178761) (lf 891790796242960398) (lf 3178761) (lf 3178761))) (node (node (lf 1044936280432255142) (lf 1144021519816441908) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 5167947789) (lf 8043708252224643252268) (lf 5167947789) (lf 5167947789)) (node (lf 8389533803) (lf 1157552661676752978) (lf 8389533803) (lf 8389533803)) (node (lf 3293509) (lf 16778215444) (lf 3293509) (lf 3293509)))) (node (node (node (lf 95118293082253) (lf 3506553) (lf 16375513124) (lf 95118293082253)) (node (lf 11437512784544570728498) (lf 8043483056850111528976) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 102762974726248130400518164) (lf 1144046255204073544) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023543) (lf 945830694041829384) (lf 2023543) (lf 2023543))) (node (node (lf 29139004497941) (lf 1116982327987077144) (lf 111063962566726) (lf 29139004497941)) (node (lf 16980091053) (lf 8855355975473992138780) (lf 16980091053) (lf 16980091053)) (node (lf 67626072629275) (lf 1157509776025010188) (lf 67626072629275) (lf 67626072629275)) (node (lf 2072701) (lf 945832893065084940) (lf 2072701) (lf 2072701))) (node (node (lf 10671579279) (lf 810742501865848876) (lf 9224317900536851087428) (lf 10671579279)) (node (lf 125908377182341) (lf 9150666016837537234984) (lf 125908377182341) (lf 125908377182341)) (node (lf 1777873) (lf 1157562554328760358) (lf 1777873) (lf 1777873)) (node (lf 3473689) (lf 8781559984283183562766) (lf 3473689) (lf 3473689))) (node (node (lf 34637770711055) (lf 927843788759089210) (lf 34637770711055) (lf 34637770711055)) (node (lf 61028197556239) (lf 8855355985369596788782) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129856700463) (lf 1157562559697469558) (lf 62129856700463) (lf 62129856700463)) (node (lf 3342667) (lf 1107993268392067092) (lf 3342667) (lf 3342667)))) (node (node (node (lf 43433863553039) (lf 3473791) (lf 1071972167417741348) (lf 43433863553039)) (node (lf 3825541145) (lf 1116971880478736400) (lf 3825541145) (lf 3825541145)) (node (lf 12618104422856315822162) (lf 9298276018015710412876) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 139654554370230) (lf 9076743914961557405704) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 10330573028833030774804) (lf 963859940924637212) (lf 134155988795496) (lf 10330573028833030774804)) (node (lf 12819325087) (lf 6641602572536254922782) (lf 12819325087) (lf 12819325087)) (node (lf 1126021967331868826) (lf 9530515470) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 115457138711704186634747998) (lf 882783596853755918) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1319057) (lf 1144008874291871788) (lf 9224480033421971603530) (lf 1319057)) (node (lf 48933166964805) (lf 7600869300864496861228) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241477) (lf 141300800766002) (lf 15638241477) (lf 15638241477)) (node (lf 3195173) (lf 1071941381091704852) (lf 3195173) (lf 3195173))) (node (node (lf 3288719401) (lf 119857706909768) (lf 3288719401) (lf 3288719401)) (node (lf 131405532717199) (lf 8855355988668131672116) (lf 131405532717199) (lf 131405532717199)) (node (lf 1144046262788145326) (lf 8781289765007005958152) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3391835) (lf 1108000964973576212) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 1597573) (lf 3375457) (lf 1126027458379579412) (lf 1597573)) (node (lf 7583703085) (lf 139651063988296) (lf 7583703085) (lf 7583703085)) (node (lf 8191291231262545068174) (lf 9298239976024551850036) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 111225898279995991730552880) (lf 74770146295816) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 113809185431691) (lf 734172510832263184) (lf 1099009158747635748) (lf 113809185431691)) (node (lf 12416639129) (lf 9372080975723843518480) (lf 12416639129) (lf 12416639129)) (node (lf 14564384979) (lf 9298239990318203011150) (lf 14564384979) (lf 14564384979)) (node (lf 113643749955258445950812216) (lf 9003083039456151584776) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14564139161) (lf 1144003926019784732) (lf 137454926381166) (lf 14564139161)) (node (lf 12819226783) (lf 8043564129339985739806) (lf 12819226783) (lf 12819226783)) (node (lf 8389369947) (lf 1157533965415399438) (lf 8389369947) (lf 8389369947)) (node (lf 140204578889967) (lf 7305604285601620901902) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 160532187676709) (lf 95668450951214) (lf 9003083080138081812562) (lf 160532187676709)) (node (lf 57729259970569) (lf 9150395803058917769260) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642281) (lf 141303753916466) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162407) (lf 294932) (lf 3162407) (lf 3162407)))) (node (node (node (lf 92919001325701) (lf 3178861) (lf 130852219371546) (lf 92919001325701)) (node (lf 3691421747) (lf 1135020366734786638) (lf 3691421747) (lf 3691421747)) (node (lf 14027448525) (lf 9298077849736501100602) (lf 14027448525) (lf 14027448525)) (node (lf 7986896947) (lf 945830694041714696) (lf 7986896947) (lf 7986896947))) (node (node (lf 82209907429036952849072140) (lf 954870333050617872) (lf 8781532975879558823974) (lf 82209907429036952849072140)) (node (lf 11585104751533025091610) (lf 954846689523990552) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 5973401673) (lf 9372063014101892137072) (lf 5973401673) (lf 5973401673)) (node (lf 2056315) (lf 1071933684510261260) (lf 2056315) (lf 2056315))) (node (node (lf 120409073901723) (lf 1116982328389730334) (lf 1098987168514752562) (lf 120409073901723)) (node (lf 1564849) (lf 9298239963929923944478) (lf 1564849) (lf 1564849)) (node (lf 8523604047) (lf 115454224113684) (lf 8523604047) (lf 8523604047)) (node (lf 2105593) (lf 9224119712466432475150) (lf 2105593) (lf 2105593))) (node (node (lf 89462576903014139050622984) (lf 918841538447507508) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 120410416439435) (lf 918828887084433452) (lf 120410416439435) (lf 120410416439435)) (node (lf 1925227) (lf 1157555959406379078) (lf 1925227) (lf 1925227)) (node (lf 3375425) (lf 1098969576328445972) (lf 3375425) (lf 3375425)))) (node (node (node (lf 42334217805837) (lf 3277173) (lf 91262820859940) (lf 42334217805837)) (node (lf 134153036562613) (lf 1144034163059310682) (lf 134153036562613) (lf 134153036562613)) (node (lf 981902380739748034) (lf 9372062984415078187066) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 139104933028021) (lf 108860778528776) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7674638256168252850312) (lf 837759151089598488) (lf 16375513138) (lf 7674638256168252850312)) (node (lf 4094009373) (lf 9371765730346996776988) (lf 4094009373) (lf 4094009373)) (node (lf 1117012018962530456) (lf 17248092168) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 140204713140411) (lf 9395650572) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 103364831715482) (lf 927833893154439208) (lf 1108016358136594482) (lf 103364831715482)) (node (lf 1663171) (lf 1144006672785145896) (lf 1663171) (lf 1663171)) (node (lf 778321) (lf 1157555956453589018) (lf 778321) (lf 778321)) (node (lf 3211535) (lf 7305793436785970806798) (lf 3211535) (lf 3211535))) (node (node (lf 1417261) (lf 954863187500105782) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 8855419034664868462636) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389533773) (lf 1157562557281550418) (lf 8389533773) (lf 8389533773)) (node (lf 3260743) (lf 127550328553492) (lf 3260743) (lf 3260743)))) (node (node (node (lf 112711552835717) (lf 3375485) (lf 127550328553508) (lf 112711552835717)) (node (lf 16577454263) (lf 6641602564839673528336) (lf 16577454263) (lf 16577454263)) (node (lf 1098997070630109380) (lf 9298086866831360507980) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 69826975031351) (lf 1125974681821003784) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14429708441) (lf 878294296783290396) (lf 127556905664586) (lf 14429708441)) (node (lf 4228341807) (lf 8043744272225569259548) (lf 4228341807) (lf 4228341807)) (node (lf 138003676356819) (lf 882782501436162060) (lf 138003676356819) (lf 138003676356819)) (node (lf 8389566557) (lf 9076689873965052117004) (lf 8389566557) (lf 8389566557))) (node (node (lf 12819095695) (lf 107213927022636) (lf 8560199086184591867974) (lf 12819095695)) (node (lf 8412670172895966150788) (lf 9372080988917983051816) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1153043564894748832) (lf 17248583748) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3440925) (lf 9076870019049658892302) (lf 3440925) (lf 3440925))) (node (node (lf 105015105872015) (lf 1080966176089964602) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858300615) (lf 9372026949020989390894) (lf 114912858300615) (lf 114912858300615)) (node (lf 140203907735787) (lf 630578717978099720) (lf 140203907735787) (lf 140203907735787)) (node (lf 3457359) (lf 1098987168514752532) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 9463472261) (lf 3490145) (lf 1126034055449444372) (lf 9463472261)) (node (lf 11879702701) (lf 963882481382768716) (lf 11879702701) (lf 11879702701)) (node (lf 8781650092016033906830) (lf 1144014369366540342) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132506789224625) (lf 1098953083653881864) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 96217938911371) (lf 878294295977984016) (lf 115459861659686) (lf 96217938911371)) (node (lf 16711622837) (lf 6862900447727854010392) (lf 16711622837) (lf 16711622837)) (node (lf 122609976631495) (lf 9298239993616737894484) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905775554777) (lf 78074720927756) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 32437673631771) (lf 810737553727979550) (lf 891820483057057842) (lf 32437673631771)) (node (lf 516157) (lf 8855274911780210950174) (lf 516157) (lf 516157)) (node (lf 6241820701) (lf 1098956383061966862) (lf 6241820701) (lf 6241820701)) (node (lf 140204310388959) (lf 747675606019506190) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 161631833489447) (lf 954858789453594670) (lf 9224480037820018114642) (lf 161631833489447)) (node (lf 99135754527527676485877768) (lf 7600878308063751618604) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1621361844068098088) (lf 1157533969039278148) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3326247) (lf 111055640756244) (lf 3326247) (lf 3326247)))) (node (node (node (lf 92368641532036) (lf 3244399) (lf 909811792090644506) (lf 92368641532036)) (node (lf 7717969971) (lf 1080980469741125716) (lf 7717969971) (lf 7717969971)) (node (lf 14027432081) (lf 9371873833230728282170) (lf 14027432081) (lf 14027432081)) (node (lf 2007157) (lf 1107960283042971656) (lf 2007157) (lf 2007157))) (node (node (lf 97316511015053) (lf 1116982327450206224) (lf 9076689888258703278118) (lf 97316511015053)) (node (lf 137451705696443) (lf 9372080980121890029592) (lf 137451705696443) (lf 137451705696443)) (node (lf 8120901717) (lf 141300800765985) (lf 8120901717) (lf 8120901717)) (node (lf 68727732068443) (lf 84671790792716) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 981886983818403978) (lf 783718705078321192) (lf 1098989367538040882) (lf 981886983818403978)) (node (lf 1548465) (lf 6862963506918730334248) (lf 1548465) (lf 1548465)) (node (lf 14967070927) (lf 134148203487252) (lf 14967070927) (lf 14967070927)) (node (lf 3350935) (lf 111060204470286) (lf 3350935) (lf 3350935))) (node (node (lf 128104984289447) (lf 963869287243235380) (lf 128104984289447) (lf 128104984289447)) (node (lf 8634058123378647646346) (lf 1116987273641525292) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8255299691) (lf 1157540566511796298) (lf 8255299691) (lf 8255299691)) (node (lf 3506497) (lf 13288128532) (lf 3506497) (lf 3506497)))) (node (node (node (lf 112709673787531) (lf 3252619) (lf 409636) (lf 112709673787531)) (node (lf 134153036562613) (lf 1144046257687216240) (lf 134153036562613) (lf 134153036562613)) (node (lf 1744981) (lf 1117005965339246664) (lf 1744981) (lf 1744981)) (node (lf 139104664330421) (lf 130851011411976) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 679957) (lf 918823944382414872) (lf 111063828348996) (lf 679957)) (node (lf 12685107373) (lf 9150422815860589019164) (lf 12685107373) (lf 12685107373)) (node (lf 51133398212635) (lf 1157552656710696968) (lf 51133398212635) (lf 51133398212635)) (node (lf 140204578660539) (lf 115458116829196) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 52228882915343) (lf 981877088682983464) (lf 1126035154961088562) (lf 52228882915343)) (node (lf 1459212463857270853) (lf 9298077839840896450600) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 761937) (lf 141302814277668) (lf 761937) (lf 761937)) (node (lf 3457297) (lf 9076680867865308987406) (lf 3457297) (lf 3457297))) (node (node (lf 12617908397) (lf 1080963977066709046) (lf 12617908397) (lf 12617908397)) (node (lf 112713499443340) (lf 9298276000423524368428) (lf 112713499443340) (lf 112713499443340)) (node (lf 1639378441600843852) (lf 1157560359734657128) (lf 1639378441600843852) (lf 1639378441600843852)) (node (lf 3457353) (lf 137447141163028) (lf 3457353) (lf 3457353)))) (node (node (node (lf 7527046280383705464964) (lf 3473789) (lf 1044942872669356068) (lf 7527046280383705464964)) (node (lf 3825655861) (lf 7895981161854204739600) (lf 3825655861) (lf 3825655861)) (node (lf 134154915848388) (lf 9298113888429124780108) (lf 134154915848388) (lf 134154915848388)) (node (lf 140204444672215) (lf 8560172030501967134728) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14362591384) (lf 819744752848519196) (lf 137452510462026) (lf 14362591384)) (node (lf 4228309023) (lf 9298140883638609985564) (lf 4228309023) (lf 4228309023)) (node (lf 138003676356763) (lf 1157540562351046668) (lf 138003676356763) (lf 138003676356763)) (node (lf 1153060609606975676) (lf 9076897039547911536652) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 270367) (lf 954857689941966892) (lf 9224317901636362715206) (lf 270367)) (node (lf 1468220762757857351) (lf 8855220876281263800364) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1876163) (lf 17248878696) (lf 1876163) (lf 1876163)) (node (lf 3359007) (lf 747682203089190932) (lf 3359007) (lf 3359007))) (node (node (lf 1071961176731410598) (lf 112161125400648) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 114912858267791) (lf 9371765743541136310324) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203773485263) (lf 9076428662987640897544) (lf 140203773485263) (lf 140203773485263)) (node (lf 3424597) (lf 1071967769371164692) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1122313) (lf 3195235) (lf 9076545766473557393434) (lf 1122313)) (node (lf 11879686313) (lf 1117004868713644108) (lf 11879686313) (lf 11879686313)) (node (lf 7583965263) (lf 9372062982216054931510) (lf 7583965263) (lf 7583965263)) (node (lf 9445818464106941382832) (lf 7305604282303086018568) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 783713206245908618) (lf 819744752043212816) (lf 909818389160411174) (lf 783713206245908618)) (node (lf 9150418326558640242840) (lf 6641602569237720039448) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14430134471) (lf 8855419057754612645974) (lf 14430134471) (lf 14430134471)) (node (lf 136905641238745) (lf 9076437672385918910476) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 50031738724379) (lf 878304192522305566) (lf 1071964470836232242) (lf 50031738724379)) (node (lf 499761) (lf 8855355976573503766558) (lf 499761) (lf 499761)) (node (lf 1826911) (lf 141297579147284) (lf 1826911) (lf 1826911)) (node (lf 9445881518900173848766) (lf 1044913185855143950) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 100066833784994) (lf 1116988376039227438) (lf 9224480053213180903534) (lf 100066833784994)) (node (lf 12175328519692063703115) (lf 7527109346167288709164) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 132506789388457) (lf 1157552660737228868) (lf 132506789388457) (lf 132506789388457)) (node (lf 3326259) (lf 134148203511828) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13624254603) (lf 3408241) (lf 8781532969282489057306) (lf 13624254603)) (node (lf 33538661834789) (lf 981902377450422358) (lf 33538661834789) (lf 33538661834789)) (node (lf 50033618231379) (lf 8855419042361449857082) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528305913909) (lf 7231871349203642138632) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 114910844559503) (lf 734173610880778264) (lf 9076843010646034153510) (lf 114910844559503)) (node (lf 1548349) (lf 9297870667660967264284) (lf 1548349) (lf 1548349)) (node (lf 8120901657) (lf 141304022384673) (lf 8120901657) (lf 8120901657)) (node (lf 69827243696187) (lf 1044912086343516172) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 51129237069845) (lf 819747502097350696) (lf 1071972167417741362) (lf 51129237069845)) (node (lf 1515681) (lf 837761894499958824) (lf 1515681) (lf 1515681)) (node (lf 17114587351) (lf 10805788698) (lf 17114587351) (lf 17114587351)) (node (lf 3514795) (lf 134149948997646) (lf 3514795) (lf 3514795))) (node (node (lf 128104984289417) (lf 1116991674574110772) (lf 128104984289417) (lf 128104984289417)) (node (lf 42336231399437) (lf 9150503889449974857772) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943819) (lf 1157559258209747018) (lf 16040943819) (lf 16040943819)) (node (lf 3195205) (lf 15972810772) (lf 3195205) (lf 3195205)))) (node (node (node (lf 86321394720901) (lf 3424633) (lf 14093533220) (lf 86321394720901)) (node (lf 34638307680295) (lf 1144052854756982908) (lf 34638307680295) (lf 34638307680295)) (node (lf 64327135158293) (lf 1135026961187029064) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135043461982617780) (lf 882780298319118344) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1234031381231910932) (lf 963859940656201752) (lf 134153572876356) (lf 1234031381231910932)) (node (lf 12685058205) (lf 1116978477548503068) (lf 12685058205) (lf 12685058205)) (node (lf 67626072694859) (lf 1157562552315494408) (lf 67626072694859) (lf 67626072694859)) (node (lf 1144052860663316666) (lf 135249326424076) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 10551960982613844549658) (lf 1144006675268616232) (lf 9224281871739832057924) (lf 10551960982613844549658)) (node (lf 125908377247941) (lf 8855392010868080934952) (lf 125908377247941) (lf 125908377247941)) (node (lf 1827025) (lf 11141390374) (lf 1827025) (lf 1827025)) (node (lf 3375385) (lf 9076689875064563744782) (lf 3375385) (lf 3375385))) (node (node (lf 103365905588364) (lf 1144021519950659638) (lf 103365905588364) (lf 103365905588364)) (node (lf 52232104534087) (lf 8855274920576303972398) (lf 52232104534087) (lf 52232104534087)) (node (lf 1957999) (lf 1157562559160598638) (lf 1957999) (lf 1957999)) (node (lf 3195211) (lf 1044942872669356052) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1171471) (lf 3383707) (lf 1071965570347876388) (lf 1171471)) (node (lf 3825639465) (lf 9297933711458680799248) (lf 3825639465) (lf 3825639465)) (node (lf 65427317907527) (lf 9150666036628746534988) (lf 65427317907527) (lf 65427317907527)) (node (lf 139654621749462) (lf 8560199052099731406856) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 1253401) (lf 927831143905607708) (lf 135254024044626) (lf 1253401)) (node (lf 8523341855) (lf 9372026939125384740892) (lf 8523341855) (lf 8523341855)) (node (lf 138003407790235) (lf 1157562552583929868) (lf 138003407790235) (lf 138003407790235)) (node (lf 69827243729007) (lf 747675606019375118) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1319071) (lf 1080958479508570156) (lf 8781596046065551425610) (lf 1319071)) (node (lf 117661570228418) (lf 6862999537914772619308) (lf 117661570228418) (lf 117661570228418)) (node (lf 1597603) (lf 17249026170) (lf 1597603) (lf 1597603)) (node (lf 3490079) (lf 909811792090447892) (lf 3490079) (lf 3490079))) (node (node (lf 1071961176664227982) (lf 116561319460936) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 113813078204559) (lf 1080962874132201524) (lf 113813078204559) (lf 113813078204559)) (node (lf 1144046262788374734) (lf 7231763262812585050120) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3539287) (lf 1044950569250865172) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 40134926082057) (lf 3342691) (lf 108861986488346) (lf 40134926082057)) (node (lf 16174686377) (lf 963883580894396494) (lf 16174686377) (lf 16174686377)) (node (lf 5436448785) (lf 1135009369000837178) (lf 5436448785) (lf 5436448785)) (node (lf 7852679251) (lf 74770146426888) (lf 7852679251) (lf 7852679251))) (node (node (lf 1187857) (lf 918823943845543952) (lf 1107976775717503014) (lf 1187857)) (node (lf 67624193450011) (lf 8855211858086892765208) (lf 67624193450011) (lf 67624193450011)) (node (lf 16577650887) (lf 9372026973210245202010) (lf 16577650887) (lf 16577650887)) (node (lf 9445854497302812360888) (lf 9395404812) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6107389979) (lf 954852741804097566) (lf 909835981346619442) (lf 6107389979)) (node (lf 1056817) (lf 9150566932148176764958) (lf 1056817) (lf 1056817)) (node (lf 6376087583) (lf 17247387668) (lf 6376087583) (lf 6376087583)) (node (lf 1056889) (lf 7453232281387094294542) (lf 1056889) (lf 1056889))) (node (node (lf 57727112241189) (lf 837768497676632116) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410416455883) (lf 8855274919476792344620) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117024664621449384) (lf 1157560357318737988) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3391803) (lf 909818389160312852) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1155085) (lf 3506545) (lf 8560181047596826542106) (lf 1155085)) (node (lf 64325524299813) (lf 1144031964036055126) (lf 64325524299813) (lf 64325524299813)) (node (lf 7718232147) (lf 9150666026733141884986) (lf 7718232147) (lf 7718232147)) (node (lf 13724918087124272185396) (lf 8560036922513145774088) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 114910844559497) (lf 783715955561054232) (lf 13556596786) (lf 114910844559497)) (node (lf 8389107771) (lf 7527046286976412385308) (lf 8389107771) (lf 8389107771)) (node (lf 14564384921) (lf 74775447896072) (lf 14564384921) (lf 14564384921)) (node (lf 114248065300118170422165562) (lf 747674507313201164) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 85837127663781805736280076) (lf 92369916067880) (lf 1071984262045827122) (lf 85837127663781805736280076)) (node (lf 2105505) (lf 927833887450136616) (lf 2105505) (lf 2105505)) (node (lf 17114587295) (lf 891797397272313882) (lf 17114587295) (lf 17114587295)) (node (lf 3178765) (lf 909805195020877838) (lf 3178765) (lf 3178765))) (node (node (lf 1044931881915957384) (lf 837769597188259894) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 100344237589254090412032012) (lf 8855364991469339918380) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584178253) (lf 1157555960211685458) (lf 7584178253) (lf 7584178253)) (node (lf 3342661) (lf 107756703334420) (lf 3342661) (lf 3342661)))) (node (node (node (lf 112710479126669) (lf 3539321) (lf 16509747236) (lf 112710479126669)) (node (lf 12416639143) (lf 6198817656675055681552) (lf 12416639143) (lf 12416639143)) (node (lf 119311307530437) (lf 1135043453861691464) (lf 119311307530437) (lf 119311307530437)) (node (lf 69827109511283) (lf 1044909887320375304) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 46731190542357) (lf 1134996726496591896) (lf 115462009143366) (lf 46731190542357)) (node (lf 16980091037) (lf 9298077833243826683932) (lf 16980091037) (lf 16980091037)) (node (lf 104575551798932480008470554) (lf 88520081571852) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8389615733) (lf 1044912086343630860) (lf 8389615733) (lf 8389615733))) (node (node (lf 12819095707) (lf 878300894926897196) (lf 8781695121958818873412) (lf 12819095707)) (node (lf 1026937276964839618) (lf 9298239969427482083368) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 2105561) (lf 409633) (lf 2105561) (lf 2105561)) (node (lf 3490073) (lf 8781596013080202592270) (lf 3490073) (lf 3490073))) (node (node (lf 61026049777679) (lf 954865386523361338) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197523471) (lf 9298077843139431333934) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826438094895) (lf 630578715964833800) (lf 69826438094895) (lf 69826438094895)) (node (lf 3457357) (lf 1126007667169984532) (lf 3457357) (lf 3457357)))) (node (node (node (lf 43433863667727) (lf 3506559) (lf 1098993765584617508) (lf 43433863667727)) (node (lf 8120639529) (lf 8855355968876922372112) (lf 8120639529) (lf 8120639529)) (node (lf 12618104419557713788998) (lf 9372081008709192351820) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2039929) (lf 8781695088973470040072) (lf 2039929) (lf 2039929))) (node (node (lf 10330573028833030774792) (lf 981874339434151964) (lf 135255500439656) (lf 10330573028833030774792)) (node (lf 17114325179) (lf 6862963501421172195358) (lf 17114325179) (lf 17114325179)) (node (lf 1126021967331803290) (lf 17248141326) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 115457138711704186634747966) (lf 891790796242714638) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1368227) (lf 1144021519279570988) (lf 8781695129655400267858) (lf 1368227)) (node (lf 57729259987013) (lf 7822230229749414133804) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547845) (lf 141301337702450) (lf 16443547845) (lf 16443547845)) (node (lf 3227941) (lf 1098962979258581012) (lf 3227941) (lf 3227941))) (node (node (lf 3288719377) (lf 131952334995528) (lf 3288719377) (lf 3288719377)) (node (lf 122609439662223) (lf 8855392017465150701620) (lf 122609439662223) (lf 122609439662223)) (node (lf 1144045712696787118) (lf 693629111150739464) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 3440987) (lf 1126015363751493652) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 1335435) (lf 3408225) (lf 1099009158747635732) (lf 1335435)) (node (lf 3288670225) (lf 927853684363739212) (lf 3288670225) (lf 3288670225)) (node (lf 8781587041621250719886) (lf 9372026952319524274228) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507192074449) (lf 882780298318872584) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 96217938927759) (lf 734173610343907344) (lf 11140481062) (lf 96217938927759)) (node (lf 16711622839) (lf 6862891440528599253016) (lf 16711622839) (lf 16711622839)) (node (lf 135804250415303) (lf 9298276019115222040654) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643749955258445145505848) (lf 9224479997138087886856) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 972878685320454280) (lf 756694358199435294) (lf 135256305746036) (lf 972878685320454280)) (node (lf 17114325167) (lf 9371765731446508404766) (lf 17114325167) (lf 17114325167)) (node (lf 6241869853) (lf 1157552657113350158) (lf 6241869853) (lf 6241869853)) (node (lf 140204578889951) (lf 7453178238191565750286) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 1368103) (lf 107214061240366) (lf 9076870056433054236754) (lf 1368103)) (node (lf 57729796874249) (lf 9297969755648862617644) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129453998121) (lf 141304022384690) (lf 62129453998121) (lf 62129453998121)) (node (lf 3211559) (lf 3355738132) (lf 3211559) (lf 3211559)))) (node (node (node (lf 92919001391241) (lf 3244397) (lf 134150754304026) (lf 92919001391241)) (node (lf 3959857203) (lf 1144027565989544014) (lf 3959857203) (lf 3959857203)) (node (lf 16174948559) (lf 8043708259921224646714) (lf 16174948559) (lf 16174948559)) (node (lf 8255332435) (lf 1044909887320260616) (lf 8255332435) (lf 8255332435))) (node (node (lf 82209907429036952849072136) (lf 963859940119330832) (lf 9002893904764476096550) (lf 82209907429036952849072136)) (node (lf 138001394393243) (lf 8855355973274968883224) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901719) (lf 9372081028500401651824) (lf 8120901719) (lf 8120901719)) (node (lf 69827377979507) (lf 1098955282677137420) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 837756402579759242) (lf 1134996726899245086) (lf 945866977925742642) (lf 837756402579759242)) (node (lf 1564833) (lf 9372026940224896368670) (lf 1564833) (lf 1564833)) (node (lf 6375989279) (lf 141301337702420) (lf 6375989279) (lf 6375989279)) (node (lf 2105585) (lf 9529868302) (lf 2105585) (lf 2105585))) (node (node (lf 89464347826477860678582280) (lf 927840490224205876) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8634058124478226456770) (lf 963864884029227052) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 909419) (lf 1157559257941311558) (lf 909419) (lf 909419)) (node (lf 3408193) (lf 1125991174495322132) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1207006484530069517) (lf 3309941) (lf 882796790993436708) (lf 1207006484530069517)) (node (lf 134153036562613) (lf 1117024659922944112) (lf 134153036562613) (lf 134153036562613)) (node (lf 117661972979906) (lf 1080976068271767624) (lf 117661972979906) (lf 117661972979906)) (node (lf 136905641205973) (lf 111059801817096) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 7674638256168252833928) (lf 878304192119652376) (lf 16509747250) (lf 7674638256168252833928)) (node (lf 8389107757) (lf 7600896313666168111132) (lf 8389107757) (lf 8389107757)) (node (lf 1794139) (lf 1157532865501102088) (lf 1794139) (lf 1794139)) (node (lf 139105067163867) (lf 107761535320076) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 846764701413228684) (lf 954855490918711336) (lf 1126030756914511922) (lf 846764701413228684)) (node (lf 1728707) (lf 7822338313941447966760) (lf 1728707) (lf 1728707)) (node (lf 1056863) (lf 141298384551972) (lf 1056863) (lf 1056863)) (node (lf 3375377) (lf 7453367389375915655182) (lf 3375377) (lf 3375377))) (node (node (lf 33538124849165) (lf 963870386754863158) (lf 33538124849165) (lf 33538124849165)) (node (lf 114362968260804) (lf 9298140892434703007788) (lf 114362968260804) (lf 114362968260804)) (node (lf 8389533741) (lf 1157555961688080488) (lf 8389533741) (lf 8389533741)) (node (lf 3293511) (lf 130849266090004) (lf 3293511) (lf 3293511)))) (node (node (node (lf 112711552966797) (lf 3391869) (lf 135247849472036) (lf 112711552966797)) (node (lf 16577388711) (lf 6862963493724590800912) (lf 16577388711) (lf 16577388711)) (node (lf 118761551708356) (lf 8043735291414593568844) (lf 118761551708356) (lf 118761551708356)) (node (lf 13798732086666477846614) (lf 7305793433487435923464) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 14429905049) (lf 774708756574732316) (lf 130855440597066) (lf 14429905049)) (node (lf 4228341791) (lf 8855401011470265925660) (lf 4228341791) (lf 4228341791)) (node (lf 122610245066907) (lf 1157532865769537548) (lf 122610245066907) (lf 122610245066907)) (node (lf 114852675792889672658288700) (lf 9076743917160580661260) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14966579343) (lf 918828892922937388) (lf 9076707920249398837318) (lf 14966579343)) (node (lf 1630279) (lf 6641611587432091074604) (lf 1630279) (lf 1630279)) (node (lf 942187) (lf 17248600134) (lf 942187) (lf 942187)) (node (lf 3473693) (lf 9076897040647423164430) (lf 3473693) (lf 3473693))) (node (node (lf 131403384938639) (lf 1116994973108994106) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405666967755) (lf 9298276001523035996206) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203907735759) (lf 7231754255613330292744) (lf 140203907735759) (lf 140203907735759)) (node (lf 3277139) (lf 1107994367903711252) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 13221568645) (lf 3514795) (lf 10335059994) (lf 13221568645)) (node (lf 11879702697) (lf 981896879892283468) (lf 11879702697) (lf 11879702697)) (node (lf 1712209) (lf 9371864823832450269238) (lf 1712209) (lf 1712209)) (node (lf 1153054011731804368) (lf 1107960283042840584) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 113810124955787) (lf 774708755769425936) (lf 130853024677926) (lf 113810124955787)) (node (lf 12416524441) (lf 8043492068447412797464) (lf 12416524441) (lf 12416524441)) (node (lf 135804653068499) (lf 9372026969911710318676) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905775554745) (lf 639588116256112652) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 50029859676187) (lf 878300893987373086) (lf 909834881834975282) (lf 50029859676187)) (node (lf 516153) (lf 9150422816960100646942) (lf 516153) (lf 516153)) (node (lf 8389369933) (lf 1157559254183215118) (lf 8389369933) (lf 8389369933)) (node (lf 9445881521099734106334) (lf 9529753614) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 161631833538599) (lf 963865988708352046) (lf 9003083092232709718120) (lf 161631833538599)) (node (lf 99135754527527676485861384) (lf 8855256905078282829868) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1621357445551554600) (lf 1157536168062566468) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3424553) (lf 115454224138260) (lf 3424553) (lf 3424553)))) (node (node (node (lf 92369178402948) (lf 3285391) (lf 1125984577425653786) (lf 92369178402948)) (node (lf 11289920815357227335731) (lf 1117009266760155220) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 16174948497) (lf 8043735281518988918842) (lf 16174948497) (lf 16174948497)) (node (lf 68727597867123) (lf 1125974681820889096) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 114908697059469) (lf 1134996725959720976) (lf 9224263840848648126502) (lf 114908697059469)) (node (lf 1126004373065261210) (lf 6346391615862070296604) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973385241) (lf 141302814277665) (lf 5973385241) (lf 5973385241)) (node (lf 68727732068411) (lf 7305604284502109274124) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 981886983952621706) (lf 878297596123529256) (lf 1107996566926999602) (lf 981886983952621706)) (node (lf 1548449) (lf 774711499716657192) (lf 1548449) (lf 1548449)) (node (lf 17114587355) (lf 141303619682324) (lf 17114587355) (lf 17114587355)) (node (lf 3416479) (lf 115458251046926) (lf 3416479) (lf 3416479))) (node (node (lf 101716168335497) (lf 981883685752750132) (lf 101716168335497) (lf 101716168335497)) (node (lf 8634058124478159274122) (lf 7600977387255553949740) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960523) (lf 1157552661139882058) (lf 7449960523) (lf 7449960523)) (node (lf 3522881) (lf 13556596756) (lf 3522881) (lf 3522881)))) (node (node (node (lf 95118293049483) (lf 3277175) (lf 13153894436) (lf 95118293049483)) (node (lf 1499191) (lf 1144046259834699888) (lf 1499191) (lf 1499191)) (node (lf 51132995625029) (lf 1135020364117164104) (lf 51132995625029) (lf 51132995625029)) (node (lf 134705544077493) (lf 134149546344456) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 417819) (lf 927831143637172248) (lf 115461874925636) (lf 417819)) (node (lf 12685107357) (lf 9297996768450533867548) (lf 12685107357) (lf 12685107357)) (node (lf 67626206978075) (lf 1157555955245629448) (lf 67626206978075) (lf 67626206978075)) (node (lf 138004481663163) (lf 127552744914956) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 52231030431771) (lf 1080956280485314600) (lf 7748524331441874059332) (lf 52231030431771)) (node (lf 178125984563269) (lf 8855364989270316662824) (lf 178125984563269) (lf 178125984563269)) (node (lf 1056861) (lf 141303216980004) (lf 1056861) (lf 1056861)) (node (lf 3490065) (lf 7748524301755060109326) (lf 3490065) (lf 3490065))) (node (node (lf 11812577420) (lf 1116992774085738550) (lf 11812577420) (lf 11812577420)) (node (lf 114362968211596) (lf 9372080991117006307372) (lf 114362968211596) (lf 114362968211596)) (node (lf 1639378441600843820) (lf 1157562558757945448) (lf 1639378441600843820) (lf 1639378441600843820)) (node (lf 3490121) (lf 891820483057057812) (lf 3490121) (lf 3490121)))) (node (node (node (lf 7527046286980976582794) (lf 3506557) (lf 1071964470836232228) (lf 7527046286980976582794)) (node (lf 3825655849) (lf 8043555114444149587984) (lf 3825655849) (lf 3825655849)) (node (lf 1761367) (lf 8855401037858544992332) (lf 1761367) (lf 1761367)) (node (lf 140204444672183) (lf 8781532959386884407304) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 117659959279768) (lf 837759151358033948) (lf 127557442535506) (lf 117659959279768)) (node (lf 8523341879) (lf 9371927859933582409756) (lf 8523341879) (lf 8523341879)) (node (lf 138003407855819) (lf 1157552656979132428) (lf 138003407855819) (lf 138003407855819)) (node (lf 140754468946108) (lf 9224479999337111142412) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 270365) (lf 954870334929666092) (lf 8781695123058330501190) (lf 270365)) (node (lf 179225630408775) (lf 9297942734051098345516) (lf 179225630408775) (lf 179225630408775)) (node (lf 1876131) (lf 17248927854) (lf 1876131) (lf 1876131)) (node (lf 3408159) (lf 10334978068) (lf 3408159) (lf 3408159))) (node (node (lf 1071953480082833550) (lf 112163272884296) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 131405666967695) (lf 8043618184630142189620) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203773485231) (lf 639585916293333000) (lf 140203773485231) (lf 140203773485231)) (node (lf 3359063) (lf 1098989367538040852) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 22541666230281) (lf 3228003) (lf 9224119719063502241818) (lf 22541666230281)) (node (lf 11879686289) (lf 1135019267223158860) (lf 11879686289) (lf 11879686289)) (node (lf 5436465169) (lf 9372080996614564446262) (lf 5436465169) (lf 5436465169)) (node (lf 1153054011328954544) (lf 8559982879317617229832) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 927828394321764490) (lf 837759150552727568) (lf 1044926379994791974) (lf 927828394321764490)) (node (lf 1531963) (lf 6862963498122637312024) (lf 1531963) (lf 1531963)) (node (lf 16577650899) (lf 9372026971011221946454) (lf 16577650899) (lf 16577650899)) (node (lf 136905641238713) (lf 693631310173995020) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3959676955) (lf 89620801454110) (lf 1098986069003108402) (lf 3959676955)) (node (lf 499745) (lf 9298077834343338311710) (lf 499745) (lf 499745)) (node (lf 6376087639) (lf 270356) (lf 6376087639) (lf 6376087639)) (node (lf 2105473) (lf 1071934784022020110) (lf 2105473) (lf 2105473))) (node (node (lf 100067236438178) (lf 1135002774548742190) (lf 9224480056511715786868) (lf 100067236438178)) (node (lf 1486246156383649867) (lf 7600896322462261133356) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 136904835899561) (lf 1157555959272161348) (lf 136904835899561) (lf 136904835899561)) (node (lf 3391797) (lf 11140382740) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10403045515) (lf 3441009) (lf 9224254827052323602458) (lf 10403045515)) (node (lf 29140480991253) (lf 1080981569252753494) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839167571) (lf 9150566947541339553850) (lf 5839167571) (lf 5839167571)) (node (lf 68727329169461) (lf 7305658325498614562824) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 97316510998665) (lf 756694357796782104) (lf 9224443984833743274022) (lf 97316510998665)) (node (lf 4094124085) (lf 9371657643955939688476) (lf 4094124085) (lf 4094124085)) (node (lf 103972048106303450790821912) (lf 137449759055994) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 69827243499579) (lf 1098955282677268492) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 85835946946058649289785356) (lf 878301994170105896) (lf 1098993765584617522) (lf 85835946946058649289785356)) (node (lf 2105529) (lf 8043618178033072422952) (lf 2105529) (lf 2105529)) (node (lf 14967038111) (lf 17248239642) (lf 14967038111) (lf 14967038111)) (node (lf 3547567) (lf 135249460641806) (lf 3547567) (lf 3547567))) (node (node (lf 128105521160329) (lf 1135006073083625524) (lf 128105521160329) (lf 128105521160329)) (node (lf 5167996941) (lf 9298077842039919706156) (lf 5167996941) (lf 5167996941)) (node (lf 16846250187) (lf 1157560357721391178) (lf 16846250187) (lf 16846250187)) (node (lf 3227973) (lf 16375513108) (lf 3227973) (lf 3227973)))) (node (node (node (lf 95117487743109) (lf 3449251) (lf 15570108452) (lf 95117487743109)) (node (lf 65425170161715) (lf 1144052856904466556) (lf 65425170161715) (lf 65425170161715)) (node (lf 64327135043605) (lf 1117024657037197384) (lf 64327135043605) (lf 64327135043605)) (node (lf 1117027413064843444) (lf 891787497708077064) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 3556974613) (lf 981874339165716504) (lf 135253084520516) (lf 3556974613)) (node (lf 16980091061) (lf 7822338307344378200092) (lf 16980091061) (lf 16980091061)) (node (lf 50033349713947) (lf 76974471151628) (lf 50033349713947) (lf 50033349713947)) (node (lf 1135045110511911098) (lf 137448349712396) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 86441664369572614550798350) (lf 1144021519011135528) (lf 8560235113882099269700) (lf 86441664369572614550798350)) (node (lf 117111747289221) (lf 8855419032465845207080) (lf 117111747289221) (lf 117111747289221)) (node (lf 2105567) (lf 17248337958) (lf 2105567) (lf 2105567)) (node (lf 3408153) (lf 7748542316153569624078) (lf 3408153) (lf 3408153))) (node (node (lf 1433647) (lf 102265520717882) (lf 1433647) (lf 1433647)) (node (lf 61028197556295) (lf 9371783754641110941742) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826572574799) (lf 1157560360539963508) (lf 69826572574799) (lf 69826572574799)) (node (lf 3244363) (lf 1071964470836232212) (lf 3244363) (lf 3244363)))) (node (node (node (lf 25840603766799) (lf 3408255) (lf 1098987168514752548) (lf 25840603766799)) (node (lf 3825639449) (lf 9371765723749927010320) (lf 3825639449) (lf 3825639449)) (node (lf 103367511432038939215151174) (lf 9298239989218691383372) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139654621749430) (lf 8781559980984648679432) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 48929945329673) (lf 954852741669879836) (lf 137453047332946) (lf 48929945329673)) (node (lf 12819325111) (lf 9372080982320913285148) (lf 12819325111) (lf 12819325111)) (node (lf 1126021967331868874) (lf 141296773791758) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 69827243728991) (lf 9529622542) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 1319069) (lf 1116987276527599660) (lf 8781695125257353756746) (lf 1319069)) (node (lf 13826056386) (lf 810742495758942252) (lf 13826056386) (lf 13826056386)) (node (lf 128658162860194) (lf 141300398063666) (lf 128658162860194) (lf 128658162860194)) (node (lf 3522847) (lf 945840589646282772) (lf 3522847) (lf 3522847))) (node (node (lf 1450033) (lf 117658683621448) (lf 1450033) (lf 1450033)) (node (lf 131406606491851) (lf 1116991671688036404) (lf 131406606491851) (lf 131406606491851)) (node (lf 1144046262788374702) (lf 7305550239107557474312) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3211609) (lf 1071972167417741332) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1188989886728962057) (lf 3178857) (lf 111061009776666) (lf 1188989886728962057)) (node (lf 16174686353) (lf 981897979403911246) (lf 16174686353) (lf 16174686353)) (node (lf 7583965257) (lf 8043699252721969889338) (lf 7583965257) (lf 7583965257)) (node (lf 7852679219) (lf 882780298319003656) (lf 7852679219) (lf 7852679219))) (node (node (lf 9346855575561) (lf 918841536031588368) (lf 1125991174495420454) (lf 9346855575561)) (node (lf 67623924949019) (lf 9371765728147973521432) (lf 67623924949019) (lf 67623924949019)) (node (lf 9076798002144061571270) (lf 9298276025712291807322) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302812229816) (lf 882782497342128140) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 102815008792731) (lf 963859941058854942) (lf 945864778902454322) (lf 102815008792731)) (node (lf 96718788214909369626001440) (lf 9298140884738121613342) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376054863) (lf 107756703195156) (lf 6376054863) (lf 6376054863)) (node (lf 1056881) (lf 8560036925811680657422) (lf 1056881) (lf 1056881))) (node (node (lf 57727112241161) (lf 98966985834548) (lf 57727112241161) (lf 57727112241161)) (node (lf 113813212455051) (lf 9150422824656682041388) (lf 113813212455051) (lf 113813212455051)) (node (lf 131957033566376) (lf 1157562556342026308) (lf 131957033566376) (lf 131957033566376)) (node (lf 3506491) (lf 945847186716147732) (lf 3506491) (lf 3506491)))) (node (node (node (lf 24740957921293) (lf 3539313) (lf 9224263834251578359834) (lf 24740957921293)) (node (lf 64324987297813) (lf 1080983768276009050) (lf 64324987297813) (lf 64324987297813)) (node (lf 7718264915) (lf 9298239979323086733370) (lf 7718264915) (lf 7718264915)) (node (lf 13724936101522781667380) (lf 8781397851398063046664) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 6493974569610265067656) (lf 810737553325326360) (lf 14093533234) (lf 6493974569610265067656)) (node (lf 4094074925) (lf 8855211860285916020764) (lf 4094074925) (lf 4094074925)) (node (lf 16711885013) (lf 141296371138568) (lf 16711885013) (lf 16711885013)) (node (lf 114248139087094465260372026) (lf 8560036924712169029644) (lf 114248139087094465260372026) (lf 114248139087094465260372026))) (node (node (lf 85837127663781805736230924) (lf 107213658587176) (lf 1099005860212703282) (lf 85837127663781805736230924)) (node (lf 9445588753034933305504) (lf 981877083783888936) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 9371950412022486253726) (lf 1157536165243994138) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3244301) (lf 1044913185855258638) (lf 3244301) (lf 3244301))) (node (node (lf 1044936279962468488) (lf 100066497462326) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 114912724082885) (lf 9298086849239174463532) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389484621) (lf 1098993765584617505) (lf 8389484621) (lf 8389484621)) (node (lf 3162439) (lf 108856349179924) (lf 3162439) (lf 3162439)))) (node (node (node (lf 112711552868493) (lf 3187075) (lf 16778215460) (lf 112711552868493)) (node (lf 16577405111) (lf 6862900443329807499280) (lf 16577405111) (lf 16577405111)) (node (lf 134704738771155) (lf 1144050653250650184) (lf 134704738771155) (lf 134704738771155)) (node (lf 69827109511255) (lf 1071931485487251464) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 46732801155093) (lf 1144003925751349272) (lf 127556637229126) (lf 46732801155093)) (node (lf 9298010295745849426076) (lf 8043708243428550230044) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 104576584825608357357961242) (lf 141296639705100) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732084797) (lf 1098955282677383180) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 14966579355) (lf 819749701120606252) (lf 9076843027138708570180) (lf 14966579355)) (node (lf 954875284410613892) (lf 9372026945722454507560) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1777825) (lf 1318962) (lf 1777825) (lf 1777825)) (node (lf 3522841) (lf 8781695092272004923406) (lf 3522841) (lf 3522841))) (node (node (lf 11142328850567662002190) (lf 963872585778118714) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 100949364644900102929465414) (lf 9150512897748741242926) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13503584177088541573198) (lf 630578717038575624) (lf 13503584177088541573198) (lf 13503584177088541573198)) (node (lf 3539277) (lf 909835981346619412) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1216014783430656015) (lf 3539327) (lf 1071984262045827108) (lf 1216014783430656015)) (node (lf 8120639513) (lf 9298077826646756917264) (lf 8120639513) (lf 8120639513)) (node (lf 12618104422856315822150) (lf 8855392031758801862734) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 66528440393833) (lf 9003056017858387312648) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 84628054252200188107194376) (lf 1080953531236483100) (lf 137454523727976) (lf 84628054252200188107194376)) (node (lf 12819292335) (lf 7527046288075924013086) (lf 12819292335) (lf 12819292335)) (node (lf 1126020317460381850) (lf 78073983025166) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 115457138711704186634616894) (lf 1071934784021889038) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 29140078370853) (lf 810743601377476654) (lf 9003056058540317540434) (lf 29140078370853)) (node (lf 40136939708425) (lf 7896017206044386557996) (lf 40136939708425) (lf 40136939708425)) (node (lf 134155989721284) (lf 141302814277682) (lf 134155989721284) (lf 134155989721284)) (node (lf 3260709) (lf 1107970178647539732) (lf 3260709) (lf 3260709))) (node (node (lf 7583703087) (lf 136350381572168) (lf 7583703087) (lf 7583703087)) (node (lf 131405532684431) (lf 9298113875234985246772) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974385) (lf 74769206771720) (lf 1974385) (lf 1974385)) (node (lf 3490139) (lf 1071984262045827092) (lf 3490139) (lf 3490139)))))))
set_option maxRecDepth 524288 in
private def p42399 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c843938723194e1c946528337066218b43198247180d4af62ae833d066e00340834797867a0cc43cb52bba46204f295cc27f0d0a03fc95bc85b256b203c3ae52b399a20dfc6cd52b18072002a94ac58725294abe393872103ce17da948c2670ced316e164813e96bf09e434449d5a52227546c683831b292d163938721168a160c5af4b458e4e1c845a28c5aa55b0cec19b81c2a5574a9c402474d8eb2215c40447338e661d32400c73710014aa641992a790ea1db2952c08500154a8e2a888050e721db40aa52a181fe1d8c09f484b90c2212a94fc7250e42127433a529d8e4a1c8c2b78652a527166c0dd404b8096002a948c9d5070a4a42939c7270e461c849399293194d4a6e01a800aa533034c6c94b5f8b122d7a94bcd9d076636da5a2c58516894a5600d8ccca52717245e752738e4e1c84939529186fe368a947c7270e4a168c3908ca515562d7c62d8589003a3332939c5c50b962f2a8f3c75d01f5476631991e699930cdc1988242998f1eec0c14c798e6e1d425dcca771771305e19b81c3182b00340054c13a35e15a2607c7250e46194a3cbc0330289090612087970ead2ee6390872718f21c8c5dc8c7c981b21643444bb98b8e2ee25f6c255241d2e466dd80d31afd2c1e2b491d9072d2b161a787bb03011d8e3b188690ead2a7e399883894ef0cec19881cc93ab3324663837d1999215642c87cd90761f323c8c00f03851cbe39b879080a7014c5f6927280a71c843938c130e46305c3928c15181a160c2e28c0f0b8e2e4431684b113a627542ae833d066e2a7c01e805f00ce014c53b8ac50e5e09fc42a4a9f8e421c9c6098723182e171c5c8833b0662074242aca9f1676041a398c7250e4615f4328472f8e461c8460b82c90a261c9c6098423041605cc3928c150e2e0cf4344885310aa1cbc39887630e96202409e80a50aa204240a6807524b22c1a946c03b00154a2e1b8928986a24a1e8e287bea50b136c6d6528390a6219e434886697db1c8c3908725182a305c19b83310c5a18cc5f6528186a61ef493fd1f1030949f6902818c8f771e043c1c8030f751cb63c1872d06a549ee2ea81f0a4f31cdc3af527788a634ba6c1c6331aa2360c69747b38ad21ecc93ac85f10252fb61238beca4e71c8419b83311a5e35441268bed1b0708dc6c15271806e04ba937c15b025147ee019800a8e77217c39d478d8f1a47ec1b8526d892a0dd2935c037001549a611f8184a4cf1c8429c8564a4cb166435152638a0e145c92d5261894e1c7413982eb0cc6497e18f868724bb48cc3d4525ba46204fa91fc5570e4248fa92cc3290aae05a292bc03300d948b62a8922d08b549462a892510dfd49562eb92538aa2484c928c8731009339e0bb8ce6a49f05dc16782f7067d493622384f8a3370ccc191919aa49708340e84ce78a5a1592671cce319ce0cfa30bc7270c2d49261ce84048f4f1e9c18f52478c021782922c39d07950d8e1a08362a44f489c18f524382fa06e2920c343001548fe202840b0b6a17da91ec5b90aed48ee0198068a473129c91852378e6e204291ac7190e3a2d8a919c73110a948c62a8876310d2201a90ed21d026d48be0bb8067028d48b640387eb90d21faa406c735101a1542915c553080948a618f9213244f1e94439c87510e548961ce84f88f2f21a43cb52238af60d8a66eccdf19ba0cfa910c2d30489487e1698215067d48763b4831f0e6a1eb26abcd631abe0cfa6aacd551aae0cfa90dc2f70555346668c8d1b067d1e1e2b4878703154866382867a8f3721d43cd52178b6615da90ac39307790dd61a183748e071c642928702a4271c64381521190d21d8a907c71f0c0a483618f883910761eaa905c84d10c51fbe43a87eea41320cc3f0c8750fc1209642f882496df1c8c5b78bdc96771584005800f001a0f3a59cc33b066200440ea4b358e4e1c9459d8b350b062ce23e3c8030f8d481e0c58183240b478c3c24d39806234e2901c5ab07351cb639687bca40347341b751ff8e5a1e328fec78d06e647ee39687c88e8b21843a251f587b247d28fcc7270e4a166a669c37d0706367466991f7801e0d828fac5ab237f46fc2b447d7909a1f5a8f9c5a70ad147c63968782a3df0cc419482ab0da547b619d8331006a00441e181cd00e11fa640187e8a3d715a440c87e7905e1f9a8f4c5690f0f1e1c4308814a37b374c1eb8da89a7300440054d1d8e4a1c848de4d159a2a34e40648d1ca3cf037c69751e588c219428f1c85f0ef14786392872323bf0cdc19891bb8486194a6a2d1bb1a891cf642f873ca3bb16ac8edc72b073147668d287d6a3af00c404c51bf90361f641cd4b6f8e4e1c8c8df8b6ea3ab471c1a747d990061f62395c7d90ad21cac40d51d387ae47461cd91cf86e647363e087d4a3970ecc8e4c39906a6471e3e991c590be1eca8e1c7250e42124c33a51c1806202ac04c51bf8e4e1c8c2e485cb17c546f624b867496df2dbc2e28b6ca377032469551b983920edc0998048a36b00342b98571236946de00691b58062002a8d9c3b306a546c62b48373235f20543e0c8610f811ca639491ad902e15a28d5c5712353125422551a78b92172c64d51a5909a205a8d1c8610f0d46868d0862b0c3a360a8d0cdc10c3e35f28cfcd6d033a352268ac0cb019e34528cec33b0652466e0be81eaa333107c10485870c09) (q (ReplayFast.packedGroup 6 0x1c9c39287230b961724612cca316ba162462c46b58d6e1ac402746af8d6a1abc0274c1f8e462ee461286a9183d34ee1d98d3aa3db2db42eb8b6a984330848f0c5c7184946be1be834e9b472e6c3558bc699eb0edc67a4d2f8bba176c0294d1b9626343e6b580cd1a3533de6398c710b8e2ec2668c569235e0dba5d7cbb90e4e1c8c63185d7175e171c6324cbf98922e942e38c4699530064101803f0ed9327632585769927157c16a81489917085c06148318b5e17841cb87d9106131f6297871498c314d424f4c41885e087c0624c0d85ba1bba604c4252491181638f860497d705dc0a44bcf842e07425b2c00f0af60d825afc55507952ca62cc802c95ef15449558158955b12ac1a5838a900305bc15d811502751dde0aa84df10021dda555c4a901f52a160b980410a2204fa52bc16f058a00fc09f4839865e0cb4216805d018d1e3611c823f1f7d1d7613f84b50e9b15443a680fa80a300d41d4404f9072014402780310eb901463c6800d00a120e619d83311072074452748398ac20f3c3c6c04f0f1a1d7401880390ac20cec1988aaa8f1b47843918721067a15842ae833b066e0cc400780110292031c126810715ee2a146048aad01b632fc00c8c608ebb1c8c3908a5514ae002a0f9c78d031903f61e5835e809f1c8c39087251952014c02780fd035247dc68341a98e4e1c9462040fd809e47849598d0e80a347843918721067a157419b8331049a041c959846d18122ab469780df1925013e39187210e4a32a40298c610b06014402791e11b9235343918721066e0cc40f9404f80a61c8c3908c61083e1c9465484b1009e0d9c2c1838d0f9e203c42d91e10e4e1c5c19b83310b3615ec12692b316be3022028c7230e42318419e8561067600540628a85013e0142030c27d035101463908723067a0cdc2ae8107155a47843928ca900a600645e78cd10eba32fa027c7230e420cf42b0855d06760cdc07e80c5150a013c0838aad16ca336465f809f19ed013e07e87230e42295452b833d0aae0ca40278b2902d201448fd404f8e461c840278af70ac20cec19e80fd018a2a142ae8557066e041c5568061107233dc03c8c8b23da10125e7c4b50846082c0b98583003202a41c787518ea21ec43e840618e421c8c19e83370aba041c55691e108da3184649801901ba32fa028d1e10e461c8400892b3193a3182027c7230e42295452b804f0016018c0309273179d013e390872300a6013c0288c7d179d03f639187210e4a32a402991f701f920e68f087230e420cdc198883896cb47843918721067a0cdc19881491073093457b80db18111d7e06e850d24b107ce694824d047e302207ec01523c21c8c39087251952014c38b8c61083e12c407e8aad03e637246838da31a521d741c787cf101e20f43af86052332082c5b2802715091d7e39187210ac2155c2ea83dd0816322a3aed1e10e461c842ae834908ae2faa0f9c7210e4603f45568725195231842588053083e47843938717066e0cc42d181b3004e09345428c09041609e40f985d50c0a166c41c857b10764acc60641f38ac2155c19d832903e503f639187210e4a32a463084b100a6107c00a871702e209fc07e875d0ebe203c3d8885b0fa21a241c783492567478439187210e4a32a42ae8337066209342368c090c6a324a5f5c46d192507ce20581f30e461c84645805317d6176c391872119161c9c5f585fb00f6342a950c83d0e9f203c3a7529d8416108c052528f90b6203c3ae925d82e203f28f0d25d23c10136026800aa42b140c90a52738e461c840298c7d8b9231f292ec7230e4a15e43908ca900a631842c18d6ca3ef160c63051e58af215da61dc3370662090c94e4b21868647da589c57d23c92bbe0b8827f096a03ec95b86888ed321bc407876895a30d5c1e74ab796262bbc568811b156d2c4e5908b13021e30ea6a1ccef1a8604cc69451a9868646a26b1cd371aea0a7c6b147378e6e1dda590c115021a2c8266dc57d0aed329e39387210be932966ac8dcd04b235fa647cd3f076e336a5e5c16f1795301e256816f04fe03745e5c0ff0ec604ea57ac2c90a261b9c941868480a7014c67087210e4e014c198833b03aa2f2c0e48d48955707441e58a4fa4e62ee2029c7230e421c9c6538725194a00f40298aab02e212d413f8cc9180e2bd419e8331028a1c843938c8f149a293c8fd525982e24a828f3c7250e4219da8f2c7250e4647923d4c31f01fa1ea43acc8570eb147662b0833d0676022c0624c8f8e421c9c0298aab06760cdc198800d0022323c8ec81c30af2090c6074c8f8e461c843938ca70e4a32942ae83370662323a8ecc00d00a64a3a64ed2b31b4d2bd657a851301b6316c3b180fa992f1ea418f4c8f88da093464791d9180d31062bd859a964f497418f47978e4e1c842b0923f0bf51db60b880ff01521ce63ac88570e951cd60b8885b0e6a479a029d2bd007a1c9c3908a4d149e0cf41988329001600c401980350f2e496457a8b27257e327402980e7192e148c96087230e421c9c65382c90a2605bc38b8331065204f43b087690e721cd43b6886f02aa1b9c17386a5055e310264ec7230e421c9c65382c90a2605bc38b855705da4b0c09e87610ed21ce439a876d10de0554373851d0d4a13f464e52c38e421c9c198832925811e6643a8798a58304341558c40a57f) (ReplayFast.packedGroup 6 0x4d2610881eca68f09fc3d75345806e4634938815b09da02542148402a687066c0c0534198264cf299fc00f24454cf61eb8372a6771dd418f5339898e0e6a99bd23310f14cd60aa93338eea1e7a998c7e510094cbe6098370a65b0ecc5834dd58f663752995c4bb0d3d4ca61a0857b0aed471e8e38396a64f09a4992c28501d94c8e0cd8786a6430df41b8531f95de1c0298ec38306e14c6e0699319819a3f1a98bc3851c294c562b691fa8c7b19fc31e531385524c328e7c3d9239e0e5a988c15b01294c3e54f860485530a9c154530d8b661b6436b870b0dd20cfa985c3d1160d4c261db8b06a60f10b406242a985520cfa982c2dd17d54c0e42988670dcd4c061db92ff813e011a97ec0cd1f254bee1bf8370a5f303347c352d1843a185a95cc3b308a60d4a932c1a30301498e0cc8180a4b706640c9521f83ce064a90ec2db0de147561e8837699b70ecc654d1d5072d316e01980110682002a603c34119b52bd633f8815109619a2577c80d10f92ab636d85ff0b992aae1cb83b106c121d61a191fa90d30edc1cb486187b20dca3bbc16d0eed217e0b7925a90af05bc90e484d82de498a422c421195103f61a080fc90831c6c57a475d82e21d7241dc71d25711d7e257875e905f1434603482780764b42410c71d15dd207e20c8aac901f05c4555480382de316a3ffc72524c91ec6144921e8d131c7434446878e3a1a1a341c71d0d0504f60b7813c827705bc09d413782de04da09cc16f027104fe0b7813e8dff1c6437f47018e321c0237dc7190df51bf638c86fc814305cc05040a382e6028a342c71d0d0902a60b980a8814b05cc05240ff82e203fa07cc17101f103ee0b880fa8dcf1c6c37347a18f621e823b5c7b10ed51f3e40787fe8f47203c3e74775901e1dd23cac7a30f291d0e3d187428e83200c3a047e590761f923eec83b0fb91e4e41d87928fe3215c3f847ed90ae1fb23e5c8570f951fee43487fa8f3b21a43ce40d590ea03523fcc8750ff1206e417884490232134413473f909a1cfa25bc861096d202e43088209013217c420480790be207a2b4c81b0ad115464088550900b202c2a847f7901215423d6c8070aa11eae4028550896f1fdc25b431f8f5a0c7a3a9c7ab063d03563a980d4a53b1bd42d685e29a730d0469c415382da054a0aac16d02a9055e0b6815682a305b40a840a782e6029a0acc16d02b130262968c0898fb1c8463e4c0d8e463032645c17b191501461a28050a46f05cc94e48018a0e2002911c3412445031e0bd80c6818305ec06040bf82f602fa062c17b018905160bb814486c30d041b040c382f6030a0a1c1770285051e0bb814687570d141d546158e4e1852309c7270c25184639386108c1f1c9c307435f86820d7a1b2c34106c9111e1a38446888b0d1c22251998e3e46621aec34106b90de61a1837886ef0d0c1bb4449868e11221d3c345074d0ebe1a283ae820f05e4083419382fa064a1d4c34507510eb61a283ac8de31c8c37846a38e4a1a8a0cac17d0329065e0be81968e2b1c8438a46a18e4a1a8234fc7250d3d1a76392869c8d371c9434d416982ea05a2389c7210e251c4639087108e1f1c8438746ef8e461bba376c7230dd91bae39186ea988305ec6204b6586822d92917c2d9245d1e3e42b878e8f5f0c7c2a892370f5d1e963d2831ea5ef0c7c3d887aea5eb056c04b52ab898e49c28e8c031015601b28d2c19d0319463601b92aa881b10348d2914d0c5646328d2c6270c5244e2416c5b108e613548e8440d8c461894310913a880f15a48d2882c83eb10342aa840683df07bc19281f49bab0ecc1a74d2b8e4637546a78d971ba234ac36e8457047e2ffa979c36f25e31f043bd4813902615a2974c72b0736131c974844aa5df16bc8df52ed8da24bae26391bea5d311bc8d852e7898e112e1a3844aa5cb4a1c1b852e3804602528e6d1cd07354a26944836ea5c34a1c1a752df9b5a034c6bd52dd88861942938c15b24e14b6e00691faa5b30df41a652d78e4a1c8433b8675049e11bc0c752d58e4e1c942d14149829203aa969cd671ada0df46b2433d867a158419d80c5001a030a626c6011b492d0e2c28b428fe71f9441d87f2969f1c9c5a78c4d0b1216146254c4d8e4e1c94641858718994b4627883aea59f1c8c39084ef0da1213e417884ea59b034c6c24d1589ea34525a7c7270e4a2d3a965d2cb1ae52d663928b57167f2d642c18b3ea59735ac2398d66a5930ecc8ee52c7804a03c293ac1850ef315a493a8778a50b0cec19b81ba9a834b1c9428d40a58f136426a8d3ea3e71c9c391805319361aac61a48178b4e206235ec61b0b5a1b748f986bd2416205a962c02b13a94b0e426882c8e5316b431086f50e512b462b08ad090c71ecc1a947298d7e1ca443152b78b5a46c2644d2bd067a158419d92b682934af419e833102912d5e393872518a232642c48b5697bf32245ef85d919054b062338650984b1c9c392872318492d8e3e38372968b1c943908053168a2d8c2c38c5e985b056c0794c299a5e1c9c3908c290bb230b295fc053009e17145dc4819903215a295bc021018d4ace6c380d31b892d463008d6c969f2d3c5a8858316792d8e3928721168a2d8a955c15b013520ae430882a831f47f40c74dd79bae370c5898d9ca4e747a40c7481d903a15a240ac8150ad149262378372a3ef))) (q (ReplayFast.packedGroup 6 0x3f62d4863900a61a9439387250e461c5c2ab8ca3096203f427b8c9b0d5a1ad428d8d41102630fc08488250b9a173c20c850314962bcc08f87971649292e0b782c5008a4aea3cbc16d05ea4a8a357d2a702a903f639187270c72292c52485770b02309407e86a50ac20cec19883290b721abc61f82af26e64ab464681d107962f243cb8c768d5f1c8c3938639149629242bb86a50b72160461280fd0b52155c35786b51026326c41284fd0b9a173c9b98c250b020cec19b81c30f2f1c9c3918a49191a1e5c88f800f1ab20edc67447978e461c943938ca300a6158419d83290f2e030c0f58a810322010c608866119e5323600693ac81fb1c8c3938a4b149216a435287250e4215842ae8557238619d42bb8c23187e1abc35a881319362094a0685cd01fa32341a58d5913aa36341db91f519d246d46804c2386620ca41564639984618e2622c00f06c1308e2c186dd0b8a311435586a91ae21a941988329055a1a9439285610aae308ca0283c7162613da622c6a50ac2155c198832917720f1c6b88b13055a13dc62246399922160c35285810e4a1c8c2b08557282e4f4c2e48c7b078e03f431c84f7193e310e26a8d6a8c7311342b087230e4a31ec1e383490b622c4c6218ca11026202431c8d7098871a9439287230e420cc41948c430ce9507e3c88360a813202440953d38e461c9453b8bcc9923160c35285810e4a1c8c2b0833106524f4c6ac8d8f078e0de4a048c7b06963244621d40d193e1ad41568c42a8131c942e385c514ee2ed29e9d41f281216a42c18581282e206440d80fd089a18e496f479186760cdc3c840fda7a603f2a04c6270c365022a0fc6dd25bf36d458992dea83b09640c7541b9ad6034c6ab5419833a062aa0bc7250e4630942c3858316c150560dd802ca82708fc0c15411a4d234a26ddc6190c3a37348e18dbaa81f18642b44d27958a35225eacd271b362f546c984551a4150362ab940b888613da1a6c7b3069948160ce8181240a062aa04cdad162636d2a03c67f1b694676393872106760ca42b9817d233a07b41ff85f4a80b1c943918c9f0d5630da650c61b28093116392872119421ad462253e5a7ca35baa02c6210c4e375a6e3cdc706fa3692a01c7270e420cec19481ed03d60fec2fa5401a6fa19d268ac7230e423452668c37d19a14ffe2ae93fd88da111a9fdc7c706dd4fe694f8d729a2b34543684dc1a38637029fbc44308c94fd60ee818aa7e718742288440a7e3187c40953ef929e25542ec892ca7db26642eb89929b8b186430e8ddb238637129f5d3eb1bb6470c6e2862b1b0d4fae3128d86a7d3219c3d64c8982b600dc93580eb191202529f3c037024e015404a52998b3635b293bc7b306a12f860698d6a97bf2f8439387250e422f7a07ec56106760cdc3c880fc9b834a646bb4d2797aa49dc6e04bd588a2115c6934bd197aa2f425ebc49d06e92f56393872117aa2f5a9f2cd750dea35ca5eac5d717a934c669986f51a614f8e6e786f51b994b868d1818ca40348041cb4b718e4e1c845b851ed953e21ea5f4c6a70d5246fa5f0cd2f0e4e1c943908be10bae2fa26accdaf1b420df46c74d479b56367c1be8dce8d671f5c35391ac8d5b1ab4359804e9783187c6c04b71978247b45b84ce986760cdc198832919de33a41be8ce2978334bc3938721177a17645e04cc386fa330a666d28706dd330e970836e998302ac0c98cc31982351c0cf8d4c99873564666819d198535660cd81a31ab14f863198dd0982f0cec60b53df8be61c529eec173100a1fdc3998759014e0c6407f53db8aa6130425e924c811b4f54049808d07554f6604993d4a7af084c3094b17962e043456e53d5860a05a29e9c01106c5340e300936d0ba134066808d030ac94f4633f858ca79f0bfc9e6c28504d14f2e04d80972793084406353c788e60dca9e2c3d7072d1d0e29c84028bbf1d0c3ed458b8c02162c32f85dea78701ec05353c181923bfa9dfc2fb05554ef6237913d889a111a820d041019e44f29ddc0cf20814ee6226863e888b11bc2268444a76f13cc22553b58bfa109c30b53b385960aaa9bdc3b326f54ec630b832d0de14ebe27991a8a75b0d1c8fd511f868e49aa676cfe10196447a675cced19d60cfa904c3e3241218129d5c67f0c754ea621586169f7f034c0668fbea74f11447d25385a35a1f5c9c253a581d612f424f53a3870a163a9d0c3d9072d4e7e1bf8e16a73b109c1bb539b9a721022913d2270e0140d60689034a73317e410f8098a72f1f4c8e291b2a72b34e41e5539382fa34e2039c44d089101be039800100dd4e4622484470902139263ec6d70da60c0c63e538f8db21b449c6c2d10de14e2e006802ea7130b5c3785387850e1a7a9c1d38300d54e161ec8aaaa7070b640e653818922112a9bfc3b3235a15a43eb878326f70e64263937aa6fb11bc1b8537b889211341a9537988c20d8a9bbc4f308914dd61cb83d124d94dce24a8378a6e311bc22552e788de4b9a9b7c59f0b360a4434f536d904a204a9b5c19d1bd513962728564a6d315ec9b3c01106c14d9636b86f106421c529b1c57d06c14d862308446a6bf02b403441b18362064a9aec56907b22d8a9adc141024d4d661eb8b06a6af10ac3095355884e184a9a9c00f24d54d462d98c06a69f18042c741ad835a064a9a6c12902ee15929a5c0cd1f79) (q (ReplayFast.packedGroup 6 0x36e42d587970dc6470c6ed8d870c4a46b43eb93748f2f36e41d88a8126ce33d2371c0fd25661636123858d1add19a63158d808b1b4dcc117858d0cd235f4312929f1b8519a6117858d0dc618ac94f8d848b1b19a42c693f88dc719a4311858c8cd316ac2d38db28b1b0cec19b8331065218048ea91ad102a4b0c405884b06f2491c2c6846f03ae0664334819303123552123c3430b66091c2f8c17d0aed091e39387210b66298c2fa422f8be208bc2c18053048e146c2c480fd0b021c5c19d83370dc61e5c65a93eb1ab62bcc0e08cd5282e141455f4af39b722bcc98583768f2f131c39187210daa4a7c2c0833106520aac3cb8337065209a41a185610aae0cec194837714c610240f68c8895e70ec45908a80957f20748ff84b10b120e1c4068787031a21f41798b5894c71c9c390833b06520ffc2d981eb0bed17c6117858300a6091c28d84b10b1203f42c087270e2e15842ab833b066e0cc41bb85f103860734a0b81931666141416391d917d2298c01e81730842080c3d68551101a219c63c887d0dce029433f80750df617542044a9d81d202522f8caf30b02160c2c48797045e0d0c1bb824701fa1c9c39085610aae17c40c98a9d00562afc05584090bee16cc6ba4abf8676158495280c2953b0cc419d81cd00a6146c25887270e461c5c006802317d62fa45388bc916da2a7455f8173084207f428282f304fe0b243d745f18b061624198833b039a2bcc02982470a3612c407e87270e461c5c2b085f1001a0f2c5f48bc916662a745d98505032205c420c880d171e21f41778b598cc21bfa2f8caf30b02160c2c48797045e0d0c1bb85610aae00ac04584090be215da579c5810b0616243cb822f06860ddc5ac8195032e00940058af30aed2fa66a481c919c12d6611780e706f12cd61988031006e051a579c5610aae17c40488408845f1c9439191df0b02157411792d308d22bc2117cd1d045d2b9e69c8d0a8f2b1c9c3918c850c5e2c1a117c0fd0b0208bc6a38ddb0cfe37641c0cb13256508be3918247098e1c8436a82970b06014c39286d10b4a15c42d983810cfe198432e8ae71b4e194c118881d0f2a08bc6bc4ae78b06014c2b885b30702197c33f85610aae100c2c087270aba4b4c6b48d6f1ae20f5c589849f190117366ac8c4519950e062b085570806160c02982470a3612c407e87270e461c5c6598db71b52374c8de838119a632141d8850510622034179887d0dfd091e2c180530b9a19746b98ae70b9a159c2c085830b121e5c07e87250e42158433a846f048e2bcc6a38dab15e250345ac941f07620f2c8e78d391a212bce68e8af29647214443986fe95e7173439087250cea19dc57385810b0616243cb87230aba468413380e701d2194431c8af316460d042334b238aba0cec19485770b661b3c0f693451646316c2334b238ac20cec19883cb01862c8c0008b2597d6049a591c36125892bce2c0928516b118e639187210aae0cc431c42478e421c9433a8d5915e2091c6d6862b1af5091e39387231626110c1238db50c66326a573c5cd0b06014c32e8d7323860cec19b8331065235ac3158d568f2f1c9c19d833702fa06ec4a7463989f2486c36a45cd8b0616043718639184a204c41285cd0762507c3cb46398dc616242c185810c720ec42e58ae70f2d2a066dc83b31b3d1e5e6b486f787663592371c5ab1ad118e68ed85830ac218e41e38af125be113439287210c5a19fc3198db70cea11bc1238dad23d61102123c727066e0cc42218247180518e62c485830b021c9c392872318e22d2c40c941f0fce35646c7837908de18e46d691c308861944a038db68c731c94391844127e6113459140fd8e4a1c8c352863900a616a407e86ab0d521a9c37086e30dba1bdc3cb8a8115e6476c591c6511b692bce3938561078e204c8e28c7100a61c94390844d281a19d4637865f06a63672540caf115e62a0440c87e7089a0d245898b2308de11048ed8dac9647014c39387250e42325432f8675259a375a579c6a50aae13dc5898a8095e315841b1835d00220f2a540d1db1b691e5e02987270e4a15842ab8c99187a31d427e8123024a0f2c0848af1164600f417a8529027a1abe35787608def03f431c80530d561a9439387250dee308c61e46f781fa18e402986a90d4a155c19883290dee042427e82af23e51bde2c08639076203f42e5858915ce16a402987970a4a1bdc0298be91b1d1bde2c08639076203f42e5858915ce014c3cb86f7252e1b7439287230aba0ecc6ac8db523864b023cbc5810c720ec407e85cb0b122b9c5798b250962106437087170f5a1e5c9088a80964b32ac1d98cac95e734ec69f4ae78e4e0d8459c941f16652a06352863900a603f435486e10dc6162454086dd0b021c943918ae7076635646da8651281a0de2573c0530e4e1c9439187211b1e366c1db8651027a503433a8ae70cbe4a5a540c3b10b021c9c5ac8ae9283e04f41dd83b71b1d1e5e07e86e109621c5c20c87ab254e203436e863900a61aa4355879701fa18e402986a90e4e2a0408f812316360bd40aa4a818b120ec407e86dd0c72014c35486ab0d4a160439387250e462cd48f9941f252e197c619940d0ca230c41a58d9a8f2f216c43e80530d4a1c9c2ab865b0d0a0c3c13c92130baa1e5c27b8123068e279491e47978e4e0cdc19882431805) (ReplayFast.packedGroup 6 0x1c943918c77169a161463d435780ca36cc2b08bc11ba215f46cb83c707660d5c25b86251b0112de33484b686af365c19d83311b8e0d5a413c3b3069e1e0c2d58568900715bc98a4777a6da174a372c587030101960328d0e874b014c2e2804e873f066c0f9433d807613c41d6408d8af22d42032c56b259e15b419d833106520234653882724da0abc19e80651ac60e7c0f88d4518522f421cfc56b194e15bc2b687250e461c842b0855d06760cdc198832900720eac0058b3b079e4af402c824323ae07b41cf857925aa11b40c88d2b0cee298c2e3804f0bae30aa1cfc7270e46275460d85c71839019619e856b259e15b4046882724da0e9401a83ab0ade15b459d832906620abc2b58ca71ac6002c032839f172615e44ea43a5867a15ac96783290ada02344138331055e1c9c391856106760f3c0e88d6310750cf62b592cf0ada02344138ca70afa0cf45f4839f86620cec0e68329055e1c9c39287230e420cdc6b18245172e2e8c5ce8b9f17422dd42eb93e0867b00d41e183aa811b15ac96784330ade15b439387230ac2155c1988329011a1254156833d001600ec01c8035073e0e946b1923f02d2492c0a38a4f17d22e545d08abb17362bf4287851b0d52043c17a8776867b023424a8331065215ac9678497055a15bc2b687270e46157400086e5067a110c1d68ad116760194031812d08da358c2bc89d5183630742e38b92867b1b9419883290ad64b3c15687270e460cec19b844909e20e746b188030af209140e6833d10772e745ca85c517410cf6198833b039a1c8c5f492bd028a01bc19e83fb1a5620ec531c72700a630c45518bf101be34c241dc5c923c1200e3928723066e0cc412186550afd1b9619883290ad64b3c15687270ac20cec2bd835b00221e4459c800f0892031c5f484f11ac62e4c5ce8a67252a2cb2046c56f0ada112c22383a500160d6c9ff8379088e193c2bc862d0ade15b422583a50e421c9433a800b073a13c42b592cf0e4e0cec19b833106520abc0e68d63011a06ec13480f1257a2fa45c58b9d17262cb42c38ca4811b0cc419d81cd0ade15b400581450e4e15842ab8329011a48fc0b4833d10050236198833b039a05142b7856d001615ac39385570dca0234045880381e601bc0c88be9165a2aec5ce8b930b0e350a372c331067607342b7856d0e4a0cdc0c981c3182e00540128be9149e2dd455d8b99152e2e7c5c9816f01b6129432f883a8dc700643b640f78f2e17541c880f70ac2155c20186010b02169c31687270e4a1c8c19d8331190a320c318862f18fe46b4961924703ae07342bf8b7106aa172c63146818ac20f1c1d885ab0aae102437286010dc635c42be86808dcb15841e386e50f2b15ec6b646e58e4e1c9494c46818ac2155c2048377045d17362b0833b066207441e58ce1076e2ebc6b744b79ba6470c6de43d387b635ba1c0d1c308d108be07e8d69070208bc07b83d31ace12dc2e683b126cd17362d585cd19fa17ee1ec92008b9b1c8439385f50b6617ec0eb85ab0b02079c19d833706620ca46ba8d550c36467c3c344b79ace0f4c1c08d690b5603f41e89367076248021e9c0f7045e35a407e856107960f4c1e88d670b5611c490043d38e4e1c842fa85b307a611c61db8ce087a70dac36e8d7486d70cec19881d10e462fa45db40f79ad215842ab840301ee0f2c6b3833b066207446b783d7157e2eba07bc5610aae100c11783811ad216ac07e87270e4a1c8c3908717007a00443ca8af106c211341d88d670b9a333c658836b07a60f641ea868114c6317c62e86dd0b8e1b945d6806700be2b5453d92370e8e1d2439988732422201437d880301ee186423884b71029298e2d5801106c20ec41b583d91a161c8c33f8dd314c6280469c4a638b561c94390862f102a1f04a0046818e4e1c94391871700a6316462b86dd0dca19fc3408aef0df51e563ca8d6700220cec1948abf14c61c8c19d8331155617242e281cd177d2aae2d587270e4a1c8c6418c850c5e46b43eb8aaa957f1c9c391833b066218041eb8c850b9607345de47958b560cec1948795189a369437183db1a0a47049c981ec8dc71c9c39286e28f2b16ac19d83290f2a0dac531c3d91a1647040f6817d15cd0dae3928721160e0e5c30c87d51ba61f0433a846f06d51e562d587270e4a18041eb86e38f2a320a31cc1cd00d908be1178d708b9b18041eb8c4a870303f42b083c71ad21bdc19d833106af16341c0422f9ad203f42b0833b066208bc68d83c71aca0ecc1c0422f9ad216ac07e87250e4215842e68af1162635ac61d863907960d5c371819914c6163c40588150c46189c6b9822f0ce9298e2e683410b8e47ec6b587230aae13e469b84d718a91b8e39287230dc6171c5a18c5c8dc73524393833706622d040bf824317e918e62c0858d283e47da2e6c561078e35941d9858d8e4e1c8c62385c718910e060e68ba4845f2c4c1a0855d0aae127c1c091e723f618e207ec7270e4215842ab822f0b1a03f42e685b30bee17d40eb83d1080a4abc2c08d670e4a1c8c390855d0aae0cec19b833106521b4436982ab25a63554279834125ae127c9658a390aed17362c6833b065208bc2b08557080635bc5ef81ed03e205f42c086e31ab236841c193950b991b8e371879787ae359a371c7270e4a180464140fd81fa35d22c6c0fd0b1a)))) (q (q (ReplayFast.packedGroup 6 0xf1c1d2856b0e4e1c8404685f70bea132c00692bd23b233142d1862f0b8e2a9c2c68a7c8c5f1c842b58727011a17d42fb91d90ac201941e38723155229fc2c6c0190b19168e6628331067607345358a990032005c69344cb8292200c157424d866e0cc419d83290ade346439387230afa00442d18d49039a35c412693ad06aa08fc6b5845517fa2ffc2e38b7c855f0e9403285610aae0cc41948abf1a6e35d427e82af09b6132c1e3857d1ae2186c8ee44cb8e462ee463986ab183d0e960a480650e4e1c8c2ab833b06620ca41d883b3074a35942be8011039a35c42658d750dba168c27e82af1a6e136c64d85c91b45168e008857d0ade15749d6846906bd132e2b587230e421b443698abf0066048c0384149865215ac390814906620cdc19d872315a10dae393872319ed05260a48cf506ae15f41b583b719e10dae1ab857d0dba0edc1948331066e0cec66e81d50e4e1c8c1268cd9047e2e1c2e48c04829301942b083cb06d635d42d880650ac20f2c5dc86a702910e0641287d286af0cec19b833106520edc1d98ce282931c842b58727011a4c2c2fa408d80ca02346b440f7879634e41e3408d9ade03dc198833b039a1584032857b078e15e426583b30b460ddc6b883b306620cec0e6856100ca15ec1e385ab06ae15840328557081215ec1e38bb906620cec0e6808d06522fa401883810bb2171c5b781ed0126022c0c8806f029201b22d1c5610aae100c3cb8bae899703dc2bd8d64872b1d441c643818ac201942bd83c70af20cdc198824d07010d5e5dc87270e4a1c8c5db8bb5176618bc2eb8b0681ef03dc2be83951a9e0d5c6cb4395899618041ca44cb81ee15f46a683571b290e5607b856100ca15f41e38a770dee168a1abc0f70ac201942be83c707661c9439184cb0caa08c41ab8bb90b5602340cc856b0e42060c3c0877d23c61f64408864f0c02175c4098395098e1ab43688dce8c9f168c0e285d086af16ac046819906ae353c301c7790305132e6b780f70afa29dc22683b30ac201941e384cb0b47023419d83370386019439385610aae0ca45d98be9001a474420481f1175e34bc5ed44cb8ac2019407b857d078e0ecc5dc85ab0bae471c8d94389876a2c1a1c0c7270e4a1c8c63b8c750c662fea07bc38101ee372430f8d7e81ef35c41c083570c3e18648d08d85238603da1c0c08d00ca16ac2b085570702353c6a88d4d01ee0ddc1e884090ade15b419d833706620ca458383b719ba00c460b43819ade02340cc85ab1026478c1c08d7128262fa42bf838901ee34a21c4c0650ade15842ab939b06ed0e062d5881323c6498c046c0650e4e1c946b785a70f2a0e04300808d0b92168c6a68daf076636542be8dc91b7620748f89410811b35bc1c0860100ca1c9c392808d0b4636ba046c08d009e35bc1c085d9149e019439387250e4615842ab85a30712321c63d8b6117ce317420483c706b2022c016929515050e2639387250b4602340278d6f0702176452780650ade15b439185610aae0e246248c4f17b20f1c1ac883b08110e266b783810c0232bc046804f0bb2180c527879506ce01942d3871709620e243d187cd10b6193c2be8dc91b7646b439587d71b9e0e5437c84cb1009193e03287230ac20f1c2bf8b4d0c5a09f434443898e4615842ab8389071a0d241e38c6517ba2d34204808b003629fa1c0c56100ca155c3918727011a293c6428409070215f42bc83c718ee2aec1d98c251b290e0603a80650e4e1c8c19d8331070231dc32e864f007a0edc0ea8d4b03922f2232ec7250e4e298a327c57b0ade309454b438180ca15bc2b083cb078e00f42bd8c251545023639387250702298c6b7808d0af22aec2b0806507020f1c3ca87270e4a0cec198864f0cba470c6e083b3039a2e4463a8b4b176616242c6465d8e421c8c2b586d1098e2aec2b0806507020f1c5278d6f0b4e19741d992970cd218946bb46698e421c8c2b592ec8cbb014c393872518ea2d2c1ca87d30fae47148d6865d1b9a2b546ce464f80a615e455d856100ca0e041e38a4f0f2a35bc2d387270e4a2a049f1864f00ca169c37a86a70d524a5c3344a8180a615e42b08065078e1c9c2ab91c309ee2a046ca8dcf07661aa46384a8180ca155c8e184f70e4a014c2b083c70b4e1c9c5ab86a90c9f367c5408d5318ea2d2c3278ad58b120d3a55dc0651ad10e062be8d711ade1e54527857b0afa2aec6b685a70dba2b546e28d53235a204c9618807248e075c39387250aba064c6ad819d16b64f443188ddb07022d5256ac56b0e461c8419d833706620ca4568c6d1157e13cca0d4abf8e421c8c2b591ee957715f42bd8a4f0f2a01946b785a70ad61c8c39086010b8a36bc6e486dd1b76373c36884c70cd12aae66f81a319752a8e6838a979a7233ba327c27d0c5a1edc3c188110ad21744353865d058e05fc5fd864f18d2142c25686e725061a1253dd2330fed298e2d1857e949f0f441bb879580ca35bc3ca87978f2e35a23cac3310676073403285610aae100c6b787270e46293c5df8c850c0217243ca8c64949f0cc419d81cd00ca15842ab84031ade293c2e58baf078e15ec5a78d6c949f0cc419d81cd00ca15842ab84031ade1c9c5de86010b8a2ebc3cac795078d275694e8621080d20ee048800a8e571c84391856b0da2131c2d385d70cd31cac1ca44b78e4e) (q (ReplayFast.packedGroup 6 0x7240c04b4d8b5a1e1a5a5c7050be92d1636e861b08ae08fc31f4b438dba186c3bb46af8d5e04ea5a0c759192d2cfe29482f502ad2cee16486e6967315e434585a0955f10a455746f98a561be20e9c03702b62c920e7c1cf065a074a59ac5af27892cbe10584230c092cb6182853d0bd21c52590c27f096a1ce692e8739014d2c5e03b82f102b12c5620e85090fed0706141820f03220702589c27f0d092bfe17d8169092214c42254afd89720de2579c3030a6a19cc38a4af18c2a2b9e217802c95b716d41fd83aa95ab09840cb4abb95762b4656883db07ba4472568d12b07b2448a567c3090a7a05a255fc429018d2af6377865895773d0479d83d71e792abe108808b01852aae29786cd0e21298e1838a6295530c0c3884aa78bea17f4551c2130c2d2a6630085d0952f14dc9ea4a83a7d21b9a540c1e7032d29fe890837f222529f6212840894ef009c08345398a721c4a535c37f069d298e29c93de949f0a3c07548758a5a14cc225484789de112a41dc4fd0895203e0d9819287370f6c1cd47b1859e048c0a247a78a7614f42fe4795842a0b34124479188ae0d42395c4270bd6084c30a472786fa163c1b787c710451c9625c87238a66092a390c7050ce91bde27783ac872f0ecc1cb46d585b20512367c5f5011617da35ec0390b6e0eb235ac671270d1ace25d86a08d0316cc8f2462f892e111a2d1c0db101d1636171826d0f4d159613c86330d09158629a83030ce61c422aec4c30526041a2abc21f018d13968f286f088e3041c5b2846c87a71d8c07d436b89861a8a1abc56f0b390cfe2778448867701c403582170189013e0279312866f013c9864331809e4d32194c04f27210ace02784e48553013c15442b1809e339a157c04f0f610936027924e8497013c2b24249809e0cfa123c2b106420aca047c24b06560922027c08f009e16dc68a422f876206a61e883aa8293023458f40fd821e2b3a032c783108d014e31f927f1091013e02780fd011e0d1403287270e4215dc0be94030bee35ba027c24d0292013c354822f00a5013e12681490d6a1c9c39183310652013c12385d500ca1c9c392872306760ca415781ed03522f8a157c7250e421754027929127c9091e2ec82ad187d0526126833b066e0cc419482ad0292355c35e8d63049a023c11791f309e22f82117c0650e4e1c940d4c6012531052619880650e4a1c8c19b91bb1ae103f604785b51add03de6638350811f023c0a48d74811f023c07e822f01ee12543ca40fd8ac20f2c00883c681ef023c07b80110aba119c15780650e4e1c8c6648c0f17aa03f41d98d211b3635dc11d8bfd0b8a2ffa07ec7250e4631b46358d8317f103de19d833103a2023c07b8be91ad61c9c5d992bf055e16ac2d18d730c462c1c1e885d70c5e35ba07bc22f055e01943938723076e0d5c0d48b2116721e446778aab01fa2cbc2e585c916b9023e157833b066203dc04780070dee0734359807117d211c44b3408f81ee08bc1a182af00ca155c19d833706620ca40058247006200dc0e883d3076e323c1ab8b21011e13e467584d706d5023e117855d066e1254936808f020e03b21e9c065045e0d0c0058247006e15dc19d83310062074459a80f707a649b48d5808f0d9e1cac69b43d3845e0d0c0058247006e0cec198803103a203dc157855709f20dac6b584d71a6d091e1178065048e1634117887507a5163611785610aae102493683290e461c8419884f905561b5207bc22f0ac20f1c0d483cb0e4e1c8c19d83370b1a1a0407b8a77006205f48ce86f703761acc0348cc11007254c4a785c712551a0667e82af0d0235ba3d1c52905ea49423cbc2f50e011a061ed86808f2306a43c8479586f208ba3a8c81510164d3a398c8730e011736279812887a715842ab840919fa0abc1e985cc8e571c9c391872b18421c9c3918b170b8e2c540868ada8e572e5455e810d15fd1c5e5578b03022a2bf22c6c58d045d1be622184f88def1c8c39085730da11ace391872106620ca42b986d302460aaa356c5730da2049436946a7815600aa07bc56101ed19a691b865d8e661d9a2d1d29f045d0dae393872306d62ec45e385c517890dae0e287270e46469c1b541498b4605222c8c27f096a1a1c25bc605069b2a7c42c4149845e05248e18d73096e05246b6806501fa0abc2d887250e4618846b88b130ca2359422683b3069912de1178149238635b403280fd055e16c430d86dd1ae619fc40a88191016206c2c893ab0e4a1c8c19d8331039a35240bf8bcc82932e440a482af0b6235ac31384d5045e0abc032865d089a476c1d883b306ca35920a4c06501fa1a9c352855709ee0abc2b0833b066e0044006866902920f1c0e184d50d521ab425b46a78d4a155c27b82af0ac20f2c35986a70c4e0abc2d8822f0dee0d5c1db865d089a1cc4678845519b11bde2d891da8d4f16c4391833b066e0cc41948ceb076e1a9a359cc43055d1ab61d98d928d4f0e645dc86b318e519a6393872506760cdc0068c5318a2070c2c28b3e8cbb47ac220846f06ea0f448df464f8c0a4a84053422f8b4608ba317c5b3194d08be032822f1ad9168e03291f88b1b019412344cb806e4bd21d2c6210ad1023661c810d15d90196032808d055f35ec0658d22849b34cc0658d8682930cec19b800d03862d12046c149055e09346b2856100ca) (ReplayFast.packedGroup 6 0x2aae25a8b128def16dc37b47ff85221ffa550c2d917312a3e1848b6c86d70a4c1b546b589761ad22abc42f0aad2a3617e8aaa951710a40614a87868617c2541c55b06c20d7c2be8468831f0f740ee818e82eb18840ba4a79a5861e22530c267032d297e25885830d0d296e10681ea94b307fc30249d5856e09b43a947eb8bb618123d4cf511ebe0f5c7ac4799841e0bfc0c881ea8f2f0ccc19682428dc314bc38946df84fe1a1a32ec2b904064bda322c0dd01fe116c3f587568ac712d413f87a88abf06440f644e5806a0eb2269d3350549133e3ba8154853b1e8443841c18b5a27520bdc497089505e61fd8b5882ef12d49a341758dea19aa0b5c461089102360ba81770256023469a414f8cba02a209ac3452561045e00c8b92822709ec08b41118af21a2c2cd410b84ee1d7a07ec5a9168503be13f84b524bd0236077811d011903be046817502ee03bc0898ab081df0464046c17502ee03f4585810b186a023417a82f1156e133c5e9408d82ee03f456481751616278c4f085630672042c61a86130c2e04d404682c90a2617540bc8aa1022230dc25a827f09ca05ec53c80ef02d6053c55b85290e0221f443f880d25ee105c0fe8c270bd62f4a0a7c5630672184c0bd8a7902ea2c2c0b584cf0bce2f4c61381fd0a4e105c3d7414d8a521e5a0a5d3030d1104d619786ef0d021bc2085c17901fa2a840888c37096a09fc2728177159205ec53c8175161605ac19783390416108c0a7808d0dde1bc40858135058a07345cd410b93c2278c0bc8aa102f629e40ba8b0b02ee0bd40a582f105da2adc5908bd31816042c00a801703822cda09ac14d0846082c3d7831f026a4ad407d414d841605320a7c20b096a09fc16484d3029b053c0a6831f0e9e4ad414e44d38592144c211820b096a09fc3d78551029631e491b81330eb9044627280fd13c2278c0bc8aa102ee2b240bd8a7902ea2c2c077855f066a05ac19786e1022209ec1388277166e302c5f78bb909a630d455b84230a521914378869f011a196c60c851309661e8a322c179154205dc5648175161605ac31686490c8a30bc046850d095e2a0a272c0fd13c2278c0ba8b0b01de05dc197856306721c7c38c871b196e30d455b808d0d82139430b411181fa1e6437086df02f22a840bb8ac902f629e40b5831f022230620eac03d03a91e664f089e302ea2c2c0bb82f505da2adc2698c0a8dc305dc07e8ac902ea2c2c19782c105922fbc2ac808c82234ad43a784b302211b7e0bd8a79040e082c59b8bb918691ac65d1869e8ab3191437844d38abe156419a83270cde1a845d19386899f158c19c85e90c25044600c842101fe04cc05440fd822203f208bc017040e2d0407f410b8d82479207ec17502ee045c55940ef8ab205d419381790d4a042c38880fd0cde19b407742998fee096e3f8847a81fb042c19786a50dde05d40bb825b01fa046c08a86b1156903f63528559064e1c4432d871302f605dc530829901fa1e640878a590846105c56585e7158d03f637084b504fe0cbc35286ef01fa1c6c26984cf02f605ac0bb8563067229ec406858110b6185c34286df0f5e296c0878a5904162b2a52dc17b02ea297c1058b0c85330cbc35286ef01fa1b842ac83270e261c4432d8a5b053129860ba8177161e043c56640fd82ea05dc07e4a5b82f605dc3cc810f05e2296456184230bd22b2a3ccc17b02ea297c2118417161a179c58446e182ea05dc0bc8a87021e2a3214cc30f0626134c267816b096a203442d86e084b71a942ac832702161c4432d832f0dde05ec0ba816b0ac60ce40bc825b0c2e296c14c8b0b14f230e45508c37186a1c6c164827f096a082c3cc8c7924f24bdc0a5829da46e04cc07d429982f605d40b58299053a2a3c0868b1d163e29845608b1a94b705ec0b5817702f22b245768aeb14b62a2c5748299053a2b0638d827f096a082c97b879990ba1b8636e868484b71a942ac832702161c4432d8713065e1bbc0ba81770b022ef414f8299053a1b8412d8aeb021a2c7212dca8f0cb605ec0b581770e3a09fc25a868710a2216442e8799153e4bdc58c8a7b160a0434293852314b62b7c572825b03fa17cc3398ac0960b17540bd817514c22cbc0fe8b1b0bd22c1258cc5d502f605d45df810d14c22cbc20b8b1b0bce2c625dfc5d502f605dc52d8b2f082e2ba42f38ade8dc30cbc35286ef02ea05dc5df86e115d92efe0868513163d2a3e0ba817702f22a3c0868a8a94f71c7413f84b514f61a1a5dec5d502f605d40b5817702f22c2c53c8c3915922a8461b871b0a2609fc25a868710b2216c54f8b2f186a179c6138527082e20325dcc56306721aa62cc8616821705d40bb810b156d0526399875282170cbc35286ef02921aa40ba8b0b02ee042c5644bb784e22c4699d8158829305d40bb86b70d560522354c17502ee1aa407ec0fd16212ed65d98f9508a641c25d9c45108aa3e225d8c37d265d2ebe1458ba58982041a5d1c7110d021c525d0c4a50a3e15425cfc0c3271603125ccc06717d52e5e10b80c688c7118c1254b9584ce2a022e0c5c10c7d2e461698242971f0eb421283ae9717003c1af4b71839e259a5b7c00124dd2db629e871096c313c42254b5d8b6e4e3a392c42508961c942244b5b8b4e204a5acc5b5075d2d5e29683ac96ab0b9c152933302ad2d462bd859e969f))) (q (ReplayFast.packedGroup 6 0x1e926acc21f0185355e17f8213049135562448d53820e03aa6a8c721242e4864143857b0d45353e25c872296db16cc5b64d4d897214ac1254d4b8ca20b5c1214d49942e2dc46a3c5c71425346e68d90869a8b05f46a1c4bb0d1a34ea1ccc3b5073135062d08d3f8b3608749214d3b8d32130c07880ed1a6f0c041344c1d8ca619e416a8c1c9a6b091c15682fb025134ce29a86d89a6315bc144828d0b4134be4cf89a706d226b2695c17d1a42421a694c3631a4f12e41254d238ade4dba690c0cb1f2d347609385310259346e069908c9a2b0f0c1b04d11a1a607748444d0f932625642e389969a1705f40054c8188a23202683c1c9030934160ee90c29a0700ec807439f86fe0e7a563c2ed158d0fc601983f08c8b143432247a38e321e8a647cca1191d1bde2db86f699bb15e466e4c238c56308a646c17d19191fae20a87ea98e7003c0154c21807631ca5f1c03b18412c2e2da8b0a87e32f8c27583f09a030a2c1224cfd89d60eba67bc21505b6074267ac2cd055533ce1a2817d0b6e4792678c1b303290fd61fa8376999705f409a4cc19982468c665818a98e716dc6394c218b6e3082677c79b0549090612080fe83e70df40ce81f299d712e433c426384c607940cb4ce98856338a673c5a119c708743094ce18b6a15da66fd2a702b13376345865099b316d43094cd589b245a2669c6f50d71333e29a870e999b16bc8614ccb8332167a664c28304d1331e1848714998b00bc015821b037532c62d68cb0998317fc2f04cbb8fde11fa65bc21705a51df63be8180964f2c9c3424cb58b4e45e2631cc630ce932ce34581110b4208749aa4cb19032213c0ba4cafa42632b60ac8cab8e6e21fa653c68b0cad329634586749947119c32b4ca18c4a18a48ca4c9fa18e18848644c9b85fa1c5264cc28d0d6532567d486251f71324689c8619226d323e8a28621228d322611d9076990f16ac8e54b4b84ba2d2a372c3bb03921b92642c68710ab21541c64a798b4e29e21cbd397072d320e2d7881c9903115c7d84c538b56314a63fc1a3183d31ee624818487fb0ff41f6824a98ef0c940e64c758b5e15a2639c4f5075931c67a986011ea131be2d58fae90630f6c4184c6b8b4e3ed21f8c3af07e20eb2634c1eb0bf1319617f81ea87bf4cc41ef4c638cf20c0c29c4487890e0de262fc21f043a00b262ec3b72372177c1cc4c59850e1a8a62bd0c50af2430262ac3d9239a218253cc60114f1314e2d390e698a31bc43694c4f8a3e0a62626d28f0dbd312e91986de98931d043c04c47839249fa622cc3f1f511e163c291e3183d01261dd81c90091310e38286d8987f07249344c299852204a61ec21b151530ae2298c2a9877114c22890008f9f1f3c4374c398432185a61bc2371d4d30d68cc81a70e5e20fa619c3bb235d30c611c82371f6d30be0e48eba985711447db4c29a38a46ba613d2e10f69309622b823f00a518fe22b823f0c3618fa611c61f0c52462a610c4f5075d307e11b8182983b0a041214c0b86fe302a60dc5a9205506a61d881a906dd30662d390d2982f065c1418192982b09640f94c1189161c82607c5a72185302e6668a6a980b0df471341c38326065c14181c2980741940cf904497fb0dfc1b746e58ad246b440987831022478c372834e8efb1df42e8479186fe1e425fdd1f1282529e62f08a7928312fe610882488dcb1b942e84bf588a2114c7f2458f86fa478c8e28807030246bc2e4858e97e312e42334bef828a01a25f4c3b110c52f9e29684fc97c700d45e4824b07ca0eaa5f0c219043e01b21f8c3f117912f7e034930700e10b4e16981cc968b16bc9a0406580ca2d125eec4b908d9170e0c285c314d52f6e165824497b3034c7ae4bd58b563cb25e9c1850ba61df6408877c81ef0dfc07b463b82fe18ea5e8c2d105552f3617b824897930f04125433197260cc25d0c2f717412f1e1678144978347c40eb925b03052efe2d5837f1ba92ef67968bb98b5e3cca5dbc5a707664d62391c3af171e1c8a5d1c25d149e06525d0c2f9032d2e66019812c9727156c2364b6d8e0a1b425a5c1af03292d0e7838f0b07ae3c1231fc5a90c7d2d0603582d900d92cee2d38568966f099c0ca4b1f84220312574cae91e0208dc7a14b1d859a01ba58dc6f124361b4a58cc7050ced2c562d587b325710fce1f983769627099c3829219032a19dc245859705221a8a587c37f06a12c362448378961700d41f383c107552c263df8370960b12142234aed86fe4a2a575c56f0ada3052574c239047e3be237bc4ef0dee1c941d747b9897e111a2e0c5ab26f516fe11c80538c7e014c1a987bd0f7247c440d85c10309014e2e185bf00a518fe40c881d10c6206c8f8863f0b960612572c5ab26fd2b7e2d583b310c52b361be927695974df42234ac9842607aa0bbc17102ed2b1e0b88bb68c8b12bc322456382e2158a077c17101dd044e0b981129587169c6814471898211c23d1c16d0f451d462d38750949714445254ac18b564cb2198c0330661275617189d48cbb05cc32e4a7b82e229ea55bc41317412ad60b98b148b1b0adc2c6463d8c324eaa19bc6190c7902360468336908b12cc422475d8e3a1d72541c42515051fae0ff87ea8b4709dc2d143978b560e5a353c00d0d4d2ace20892148dbf12d436f41bf8a262cea0dec1bf066606f2558c5b31695) (q (ReplayFast.packedGroup 6 0x6328e0c37909120ff28dec79702fa365c0f651bb82fa15cc076918b01e617f48dac28523570c0c13451a7938e0da44df51a19a56001c4c5809b03ba3cda8cfc20f03d546761bc83770a660fac1255195a18e032c7dc518b82fa03b49e780f2a2f3111c2958448a2db05f40de8003000e009c14781030376092c10a842500d945a60de8930a2c7038406f88b2a2b7000c003857307820eac8aac42900d540ce819895aa2a729445188635136d352e2b7808f0516352a087c003000e27840878914a27f15bc215859a9a7f05f40de856f051e34fa890c17d1f063e246ff8f91070a067c49e50b1a14e448470f8e2106fa42c2890c17d214e067c8238385216327fc2c289fca14f253c4a8858312794286001802b11b6232445b85891c4e006c4405077842a490a838ca2306d227fa6c9cd9302d141ae16882aca0bf27ac2ee8982a08b4be48314bb5976a41ac83e84571f1d40fe2e5895aa077034c879503981a63ec229cc5e70a712dc60e483b716e140de0669136a06725b407088e6a06303447b7500f9902433c22a8faa985730ac86a500181a63f227acc0cb02753cf61478003000e01c40358215004e490a79dcf3b046e08fc89f4f3ba00208e47e24f0785b63c1610c81cc9df3000c00382cd039e01ac10b81cc87c310441c983e09d5326dc0708a309cff05f410681ec9a6b034c7204d1381a641525b5cb6b201d1da63b481be978b001c5e24cb78596090a5e2c2cb1a692eee76383b31d952eb65b58ea89757276450c86ab1dae072482f4ba98baa1c025d3c9e90b9627625cec15b024d2e6e4f489e70c6227725ccc8f7069623ca5b5c1c91d592cce4b6804514112c0e50480dd11992c0601f804112cd2be610c81ca94e714642088d8294e3000c003806b196e01c2537c6a5055929b648185cb11e5299e17d93b2909b05f40de892b117625dc4b6856f12b6195c31a80df1baa3e540d190008ebb38f474082591cb91c5e13e85850d0d0c6e062831b0112022c57c431b9602021c5b541178942156c0b8846f022e036c06e8b8116ea2df45c18517022a12fc38f8551170a1dac93c827f027a00f43ae925c822f12842ad831b002a045c5e28ba70e3e0314063803d10be148c28f8b0301122eea08bc0150942156c0b885170e2e21342a8803d0ed6031c400811714cd1c5e00a855b0e3e2e745d58115003a00645998a711a262e646ce431b894205c438b851714da154438f831b173a04545e54a6d8ed649e440080ff04ee2dd238bc4a10aa605c45cd8b8117522f1413b871f179603fc084810d0eb649e438b8733156e05a45dd8075011229bc534c20b014d1d7600a80c714da29a45d385070a2e29cc3ae80db16ee00645324a73975a00645394ba7975200645374a69974e2eac2118a68974f006420f8a7094db2e9c00c8a6c9c5714b41ba4d5f81da03cc2608d5e9bb7056c0764dd982520b3c15641af8c32218a0d5c1ab035e09226ebc2dd028937566e98e1d1c5608ec6ff4dd39ba6398411f8e049ba708e411b8e0c9ba339fc71382391cb9310e2d98c429b9f37cc0188de29b9b10941b04dc98a660d842128d2897cf2f9c2254dc78972127a6e2c5a90b5643b25fcc0d32179062e8fe818a93df27b44f78576864f0c9c5fc4d29864e34a2693c3271a4d355e1938d569a9f0c9c6a74723864e1c8a6b5c3271ad535361938d4c979b0c9c5e643f1864e0fc21fec32707f91bde19386f697930c9c5e44463864e118a392c3270e491e561938794809f0c9c0274329864e0ca2159c32705650aa619382a89b870c9c93342af864e0aba125c3270495092619382489b83191c25f836b0d46097c0784dbf84ce065433c85970522191c25f86a282f300e40bc4b9780be2e5a6dec03702c64f2a6ddc15b185a36e60768d5f850a041a624cc4925fd34662d48568826b003c09a4adb80722b6a552c2970e5121a606d8aa4867316ac4344335a3c6504a197c19b03050c9e6af8335064e0cbc19c80cb1a3136de0be932881ef114407b4db588c218ba6d9c1b90b3d36be133849e8e5b49a422b872c9b5b0f741b94dab82520aaa6d4c37d2515369e01c809a9b4b1a8435987b89b47065410781969b4306ac0f081929b3f12f426084469b3b086c0634d9b9e3a3c841eb8f1a9b3305a41908144806700cc01a84fc9b2f0c8c6cac3210485364e18080f09b23149438c820b0bae48a26c7c6790e2136363628a8e9b0f119c9b18468872b12c400d8589072a029a66acd87207233548b14d879b0e45b426d903a9b0f135c26a903e9b0b0d149464d838726140c3d684e18ff613826c0c36907190f8e1b483e29aff175c30291ed0e0135f62bc859e834f069c397c72f10b935ee46288c7001535e616c81ca97f30bfc5fc4d77885a0f226bac42d079d1f3e3e786e69ae710d426f4915922624540054d59859e0aaa645c05b191534b6216805d079534962178d589a3f347c6c88d2508ae36fa68fcd2d1a3e11546cc4d2d88a2114c6964d7185aa090a68bcd5d0196345a6b7c497276d1c9e0ce8cc30b921c9a6b6c2f102ad2f361408bcc982b11cc60a4d6b8a5e092a6b4c19b240d13666b48d6b09ae13648aa4d6ba2b6136c8a94d69a06e40cc26a90309acf0efc5c94d659aca428485384551f3135966b293a71f3d359622b84532161356e15b8d5a9ac710bc30a4d5b84ea) (ReplayFast.packedGroup 6 0x193a94cc69305220a1c1498e851a56066c112904ca52b15bc303859ea3ef00748bc8985085e176c4fe51ed919e00744f851df917a005c4485097a166068c8244e85a47a2302716c5730c0e17e2601c5730c0e17d234dce290d36397a349c29100060a4c0178693051a0a444988a8d8342375234dc2391d091a4e1488293051a24c4143832b06461d7434d8693116e1a5c4a28171126a000c2b78377127a12cc00c888b085e10b44a7894106c21c7c53f822312720aac15681090d4a29cc4a6812501d51a6e1488293116e1d7434c81a10ade1a6c2cf893d085e4a523aec293050e03c434c8293050e477a34cc293050e12ec07846978852222c0eac0191279068614981a10d320a1c546824b03aa0a440d0832b0666109c21281cd0d1f250415dc94f0b9224aa0eac1a123da1a3c34b8699051a0a1c149826b06560ccc3ae8c03081e10a421382bb22f24a648bc9207112a26fc4e682070966161c713817f046e257c0ea876c9af708dc713475d933622fc6018429084e45e44cf875d1365300e1258a8d8a7603aa3aec5870eb91f3e0be8e2d1c32301412c89be857706842128429052647dc46641a18d1e1a642b78291051a0c8c15d851503422514292851f0a3225544a587cf1299068634c82bb0a2a1a3c2b7828d064606844d385250a3e14644dc89ad135e1f3e38886c30cb2110c1bb849e83430c8c1358293050e0a34148862d0d2e1a3c8f682bb03421f3c60185251519300e94c89c2951b0aec28c851f050e0a4434b868f0d321454191826b05260a3431691ed03421f3c1bb92990ade27244e989c70e22127c3618871888619623e7c17d003a15244f885250a3248f450189fb04462a344eb45499806066c0d19096834315242a385410a2a000c0be8007118222fc45b88cf0a4a146446f88d70e222a3436186a51af6237411182e3056e481c3738c0310e2068497b42bb85220a4c3e788b7051a22fc15d8881050e23048f6868f0d2e4a5c94cce0f240d4a5e00d88c8a5233e0c0cf8f90a3ef0a4c14888b7051a22fc001800706560ccc1d892910c8623448fb81cd117601b40bf8beb22c63a62948c32b066623742e581cd11754a162e488aa9757259c5d58a169c6727244d7822313c1388e0ce8e229c3b254c4a085c5129d383e70e82591c1e38b270ec17d1c3208dc70047cf857647b4347869705220a3414387cf24964a444df893d22f238cc3ae9285033a3872948d291003a4a5600c888aa52338cc942928d9c0a033472d5285a4be4a147078237126a067470552859bfe49fe0668e24a4bf266c498875d04b206747164e3382fa38cc0658e008f9f0ddc15d91ed0d1e1a5c0be8291051a0a1c3e7925f24fe24d44458019180a1d7472b82371c1e380272bce5506fa395a707c23704b2383a3aec17d0eb9497e0be899b126245e49288c052506497c71e5283833a38d41be8e36a4ff05f48bc9251180a08dc7059267833a3802602ce21180a387a3e7d1ed0d2e0a441468287137e24f44cf91790f9e275c1119207a48e38723e7c28d133e0a4449e91ed0d2e1a64195833306460aac15687cf0c8627cc0e692068f9f1a94084899f0c5a15bc32c8a0108ce0b0c21984f313f614143e784dea453251449e8369129545e600b801d11310aee8f686970d32000c003857305220a34143829306560c8c914837724960aec46488c1117e22dc8bc864324ce092c92882231af60aac15693b709ce49be29a86d0a4a3494453f9246a4cf2374217842d11b217144665179919205f48bc88d1049610bc21688d9119a161c1a590a31cda066c83642bb86560ccc0e682baa4c70b0409b524f895e12cc4f942bba4521a6434b91ed24960ddc347857305220a34143829306560c8c92782bb05564edc27993770c861b4429a824b0e2a10bc075815b233617e215dc32306560a1c14682910d2e1a3c8f6922906ee492c9278573057613cc9bb86430dad493e156924f133624c44cf801d1c36491c695819d24bf0964740524782fa491a927d24f126a24f449c822324b729fc72a8e5706fa397253fca7f221b0e0c1c2910ca4a33874830838320c9493e0be924f12c226f44eb817f003a387471682591c31493e0be924f247a0074111896302fe300a927c17d1c3605fc4af8223248f38cc0ce8e5c857747b4148828d050e0cac0a282bb11e223ac47188ed11de239c00e822302fe387215dc1710d2e47b49148291051a0a1c149826b0576491c06d80dd133624c44d3899d133e256c4d4820105c612cc2098643136e1c6c28987aea48f492c89092471262267c00e8e02a497000c2b79378a48f491c91f919b010e03aa923c17d248e05fc4af896112c60624111801d1c65491e49a893904463ea291fc92d02fe256291ec935003a26fa8efd1df049548a63478699050e0a4c1bb80eb01e2486e29b849ea42b25ac1b48970a40f258c06f817f2241480647888fb06d223d28fcc0df01b623da8fbc03d03962fac45d8045116547ce045919aa3df22dc0c488bca3db0a4c14891eb800600ba8f3d1e104950aee15d82c505822dd28f0c0f123bf14dc07551ab82fa0a0c8d551d9843a05f425e828f0496181c0dd4cc982fa3322655c15519561bfa8eac71f04121e928e8c5230a5228f28e6c63504f21a128e3c0f301da0bdc9e64247800e091c17c8dd8a3872b242fa47858f0a))))) (q (q (q (ReplayFast.packedGroup 6 0xb445ba82e902262e1425887a105ba2ae40b787ab10e63d642ea92130cbe19845bf8b731a4e4bb40748afa8b2704ac12586f3022604ac16b85931eb2312c2bc8ca71a4e19d27acc32d0c25312e2c0865b05b60b4416b8b7505d21bcc5c285d50dd61a9433a86fd097a21e46258a948d53122c5bf4113865a185c09587a105b60b5c5bb895b12ba166459586a917123d64089869504953d660958ba98d22092a089c2db05a20b5c5ba82e905ba2ae40b7832b056a4cac34f92c516fe128425f8a95153614845be801d04f6044c3af80ff14ca00f43ac855725aa1fda354c32d063a0c84354824a8f430b5c16d895b12ba0cb4190871f0e321c745c18b89170a092c18e85930d531a4438886c10aed164e1968616863b164c30b412b85ae0b6c1688b7505ba2ae497c85530a2a2ddc0b782b5065a0c7453286a915f60b9c3d0887f1eb204ac2a88413083e2dec5c18dc30a5a2e245c086130d6e2ea2095c2d705b60b445ba82dd15724be42a98b770e322e246e1852f0a6a2dec0958b7f06d20dd469e4f598aa6145416d82d105ae2dd419584ab096212945be8b8516fe4b8429585350cb62e045c486b70dfd1e8615a832d0ed61cdc09e854b007a01d406146a9a5f205bc298853d0a7614dc5c08b8916f62dfc35b871905d22adc3d0876b1eb20a8a18ec2d705b60b445ba82dd15724be45bb816f06560ad421093130d522a54259831d15f614c429e853b0a6e2e045c48b7b16fe1adc38c82e9156e1e84152431d8aa61454173831d00f22dec6e18b890e324a8a18ec1570ee64a9c39987ab063a029a354c2dd05b60b5c55c82d116ea2ddc1959313084214540b7832d265a2bec63393150ee6133c3998b8514d2029c5c182070d522caa996c5150a6214f429b80e317022e245bf8b730d6e1c6417484a515de4afa98ac4210aa614540b7807918ce2dec9538dc30a662e245bf8719094a1eaa989c553261b005400c810715290f4e1e9813aa5af042496b530b95f62d9c0498b7aa5f3043408a8afb0a622e023b7c7f909bd152e1738156899f0b6c16b8b77056a013416d82d105ae2dd416e8ab9021a1dbc908813d007a1cdc97a84cf16f61c740b7832d096215442108419083e29945bc8b830186184c1fd83ca809b0b6c16b92f5099e2dec1688b7505ce0b7455c810d12b62574196854b0a1a14442838b7d16f22e04296824b09822a545bb827f02aa1dc43ac925d002a006453280c700b2013297ac2db05a20b5c5ba82e705ba2ae408683210aaa4bd4288850716f22e04216842b084a2ddc5328b8316f6160c03c81570ee62a7c59785d50bae2e243618712a5eb103c16d82d105ae0b7455c871d02de319c95392f4a5db1c740b78b7d095a4c2a267d2ed05ae0b6c97c8b7f05ba2ae428684cf09722df2976c2d705b60b445ba82e705ba2ae408692eca5f30b6c16882d716ea0b9c16e8ab9021a1c740b781550e6e4be455b8b76a5f30b5c16d82dd15720b445ba810d05ce05543b887f1094e0c842838b81099e154c5bb836908fe196c32f8b890d861c42267c2db05ae0b7455c85071702092c16d82d105ae2dd417382dd15720434295852f16fe2e2432f92f90e06133c43e52f985b60b5c19692f8a6171eac9538c66a60f197c37f52f98baa175c3098b82a5db0554953871d02de4bb497ac7ab09622dda976c41316ed4b86321869ea5bf125c23452d7821a045457d8b810a6205a296ac2db05ae0cb42078419083e2de45c193a9267e0f3a633cb7505ce04340aa4ae188321eb4908813d007a01040618a6495372a6c54a80dd16f92a6e07080db15352b666338ae115ae140456c4ae18a0614245704c678a1a14442838c66a39b12b48e652cf82da105c03c92cea5a710d428b8298a59f149c57b4f4f97d60cb40634f45821a148c5254655846219f422686350caa0d2c0708fd8956b2ad43e5881e9dfb3bf47a28453088e3d3a5b7cb6f24d54b362168b96963b0b3c58e52cb86c200b468a8d2ca58b130c149869ea57f199437f43e38a3e0f8a95ec171096a203295dc36908fd4ae6336932a8d6319b425d85350d6129a62118a68a56741440e48ec8a56312f41255245884a491291ec42104ee1b8a358c6b10d653e1e34f848f891e112a158c42505611df60ee8f388e730b2c17c82488d3316bc0e483b70c021df2349c4291b39193e06780c91f0d0686143829323c20682146c665131d068614882870526193c460923d051a0a1c327899b052606840018291005e3752327c7390d2606842b78291051a0a4c34c824b081e10a421391eb0b3e4a5c6ea88931366193c2c3899e8c9f081c0be8e3d0c9e4abe0c4897ea52f45e494b88808e1b15cc38685f4a55b08241008974a553262c51085d9144d417e55d822320bd4a962b98007075e287c7198abaa53f270c0c4898a8ebb47bc46047398e721d7294ec2b7058627a259fc87d0eea2cfa94cc5e903d92a3695481588e731a4c14682930e724a6445f801d133d1ce6149829123d6156c34981a1000615bc0038573051a2a344d38377133e1ce4217842d1366167c1d583611346161c7368e711cea0d2c697839313524fdc4d7473985260a3414891eb151a22fc4cf84b3050e266c207869304d6224c94e8207233601d439c529d9126269c0be800712fe02640c4807b1be1193e0be83330646466c0f680750baa) (q (ReplayFast.packedGroup 6 0xb6c16b82dd157203fc2838b810a222de42868b7d12b6257419683210a5e35ac36184bf09821c4c5bb8b85152a044c5c193a90bca1c0a089c32105b60b5c16e8ab90a0e2e0429786c30e261c4432d85d50a1a2df42a6895b12ba160c2c881ff16ce17bc64e86ea81ff04ac12582db05ae03fc5c48b7702262e0c20f812b05ba2ae416882b5065a0c8414f84bb09862dfc54a81170d861c4434686ea853f0b6c16b84cf16fa128407f8b89090e2ddc0898b83083e04ac3d082dd157205bc1908b850b060c6c40685510f56216c41e876b0ff20a7c5bf85950e261c442ea865b0c0a0c64343459585ba0b6c16b8ab905a22dd435286c3170204546b9429f85ba0b6c16b8ab905a22dd415a8321097a2a5454d8801053e1b0c5c0431b85b60b5c07f8b8902560c8418d85d50e261c5436186a886370b6c16b8b7702262e0c5c28583099e03fc5c4848702561e8416e8ab905a22dd415a832d064216545bf84bd152a2a6c14f86c31702146418d429f8e22401432d86df10a63f14908829f0275165616d82d716ee2e142c182dd157205bc15a832108de145c28f8523098a2e045bd8afb0d861c4c2f98b6703fe49840718b72899f0b6c16b80ff17122ddc0898b83083e04ac1908d27097e16542608b7f170a1b0c54a85830e261c442ea865b0b2229ec0ff851f16ce17cc5bd40ff85b60b5c0898b8302562ddc12580ff097e2e142c1876e81ff04ac12582db05ae2ddc0898b83083e1e8416e8ab9056a0cb42678b850b0603fa267c4a102de12ec2618b7f152a2a6c29087f710be1d6401e80f9002a00640638a64890f133c16d82d716ee044c5c1841f02561e8416e8ab902de0b445ba82b50642121c5c286bd17120ba412584a10d2a12ec26184bf0dd62dfc54d86a50a4220342a8887d0ed61c0409d85d70bb2043498592d68d7b0c845d48714890f133c2c082db05ae2ddc0898b83083e04ac3d082dd157205bc4ad82d116ea0ad419084b101fe2e242c987130e2a2e04360865b022a092c9948487079e00f409e8765242248cc3d686df0a2e2a5425e8b7e890f2dd45c0811506421c4c3528715096205bc15a832d16f229cc5bd86a915c21af424387428d532e0428b86a881ff04ac12582db05ae1dbc1688b7505d22ddc25881131706107c09587a105ba2ae40b782b5065a0c846258b7f097a2a5454d80ff0a4a14a45bd8afb01d22dcc33080ef0dbe082c0ff885314ca2d9c908808b25ae04ea07fc27f02de1fdc0bb885f0eb2082c01e80ff14ca00540634c4b8a42197c406887d10b61bfc34186a514b318b4375476f85b60b5c5bb81131706107c0958d2704962dfc26085210cbe29ec54a44cf8b020b6c16b8b7702262e0c20f812b0f420c843b7824b14b22a542c984cf17122df469384bf16fe2e14290865f14f5133e16b82db02561e84089876f0496296454a84a1099e17545bb8b83083e0b7455c816f05a22dd415a832d0642164c5c482e918961a5425d86eb16fe1a94290931e98972e2417485d50b022ddc5c1841f02de2e142cd827f0ad6483c2fb820b14ca022c06292d7002a20ba52cc4a10baa0b6c16b8b771706107c16e8ab902de0b445ba8321098612f45c28b7f0b262e2417485210cbe494a3b7c76f0256092a3b7c2db05a20b5c5ba82dd15722e0408a84cf07a217542c08b7702262e0c20f812b0f4205bc15a832d064212842ca8b7d0636130c25e859b16fe15e421a85170dd61eac352876e86372df42508b7515722e0408a8b771706107c0b78a951536045c4008b7f0ece484425d8a9f0f5a2e145978a590a3a20bc53280150635165616d82d716ee044c5c1841f02560b7455c82d1056a0cb41908d271895133e2ea858105b60b5c5bb81131706107c09587a105ba2ae41688b75056a0cb41908b7b0b2a2e042678d270496312e5bf84c1022e2a522cac24b0b2617d42b585b30b361a5437545938d861c4408886ea899f2df4255841f02de045428c880d0aa220f43b59199165e200409e8b2b14ca2a6c01e80271b39044e09587a105b60b5c5bb82dd157205bc4ad82d116ea25741968113170a12c42678b891eb217542f285e90bce2d9c5bd84130b26185c2c0859516fe1c0c5c0851925da154457d876b1002039454d47038d864794375459588260da428f87f70f561f2c3f0838d07c6005403a807b1895164e16d82d716ee133c5c4812b1eb2044c5c287a1065a349c1258b7f09822a5413f861705ba0b6c16b8ab902de256c1688b7512ba0ad42f285e90bce2d9c5bd82e5156e4bdc2bb81fb0b2a2caa267c2db05ae044c5c2812b05a22dd419682e90496185c30985810baa133c69384c116fe2a54290865f24264cdc36f44cf865a0b6c16b859316f2184c2ea86170b0204ac12582d116ea0ba45bb8113170a12c43d082dd157205bc4ad895d099e2dfc26285210cbe494c9098413084221e45bd8a6524661a1c13e8b2b004e1a4c062803100b2002a267c2db05ae2df41688b7505d20b7455c82b5097a2a5454d87030cc22dcc0748afb021a14a4267882f02ae005400c807518973104532470385d21b7c428885310e648443818801027e2dec5c0803d2489164e095824b0b260b6c16b8113170a2ddc16e8ab9065a0ec462585290a422bec5bf8d27097a2df454d834b01d22dcc3308fdb06ba15ec30b4c4b85b60b5c5bb84190256) (ReplayFast.packedGroup 6 0x4ec3b287ed065601bc08b842708562dec5bc85250a320d2c5c48b8108b61b0c52c40ef86420ad419582dd05ae0b6c1688b75009a00cc07f806f0a8e15542078ab902de256c4ae807501de2dec292851f0a322e245bf8b810d861ac42b08713170a2dcc2ea827305c604ac5c1842b0bd22de456d8b67008213f40fe810910ad04ae1058583241d03be212842716f22e0c0208669150901be55c811716fa14342ad806f020e2a540778cbd00322dda077c55b081e05bc2a8876b02764b5c5bb8075261a4f72037cab916fa1434207816f002a01bc5c1871f100a1544399876b14d203bc09d406f813a2df455c842b16ee2e2c5bc806f0696010474f40ff813a0c8415a832b16ea2ae408b8b7d0a1a156c207816f1536041c00a812b1706109c2158b7717162dec5bc806f069605dc0208ce501fe1542095ca9b0656156c083801506420ad45ba811716fa1434207816f0e3e04ac0208b79084a2ddc5bd81770f56201495387ef0f9a319c57d80e516fe0da41c5845308f105de28f852706362dfa095c20b0e3e2df42868555081e05bc4ae80ff015215443a49211027a0424086811525ae2bec5c080e516fe493428f83e916f5045e5be84ab16ed00ce02682db05ae0cac0198b8308562ddc08b84b109662e1454a864308e20daa08bc2dd05b60b5c55c804d00662e0c2158b790a2210bc5328041084e2dec0378b770ab6103c0b782d116ea0cac15a8321261a03fc3ef81170fa20d241c58ab3077a0da45c083d516fe15442218cb9001e361a08bc321056a0b5c16d82d116ea0b7455c804d081e00cc5c1842f14ca10ac5bc80410a220cac2ad8b77261a03fc2138b7b02de2e4c2338643170a1c742a88ab70a322dfc2218b8081ff1dac63c813d014603be03a92d6806701342ad840f05ba0b6c16b8ab902de0cac38f80331702141c077842d084a29945bb8b7b0a3203fc5bf84a506d21fdc3e5930d07160e341a485831726190c5c240ff85b60b5c0198b81009a03bc2128b7b0a322ddc2168a6505a22dd416e8ab9022a141c38f855b0aaa103c0b78321022e2e142588583101a1eac41e87f9165e17542eb8b890e261a9437480fe822f01342ad832b0c864b7c97040ef85b60b4416b8b7505ba2ae40198b81022a141c026840f056a2de407785170a3214745bf8b7b15f610a45328b770082082c09e87670e6603940548019152903be16d82d716f20b445ba82dd157200cc5c081150a0e1c7c026840f02de0ad408b8b8525ea2bec0778a65008204ac09e923916fd03be19082d705b60b445ba82dd1572013420785550ab61c7c0198b8101de2e2408a850702de256c4ae842916ee2dec2588583072620343d58a73107a1fe435287eb09ba1c4c5b384330bde3274234412b8e3e05bc020813d24221eb407284b51529045e16d82d701de2e24019804d12b6257419583210c861ac42ad8113889611a2077c2db05a20b5c5ba82dd157200cc5c081150a0e01342ad832b05d21adc28d80ef170a190c970865b0dfe21dc3fd80ff89be10cc23440ef8a360b6c16882d716ea1adc17482dd1572141c38f804d081e05bc97a8afb01de21f440692bd094e2a540728b7e81df1bfc32f866102262dfa019c04d0ab60b7416d82d715720b445ba80ff170a00cc35286e90d862e2417480ef16f2144408b8b7f088611a2089c0e916e503be207842d084a29945bb8b7b0416160c2928d7e80671bac16d82d7009a0c642128b7b16ee10b407f8b850e3e156c2aa82d105ba0cac15a832d0642192c09584f709fa118422183cd16fe05dc019923b001a147c0938107152a044c0778b888257192c16d82d701fe2e14026831916ee160c2168a65041610945bd8555081e0b7455c816f12b60b445ba895d056a0c8414f8b8905d214942eb92f5241e2bec139827f02562dca18cc2db05ae03fc5c2804d0aaa256c16e8ab912ba0c845bc85110dd6192c0bb844309ee0a7c5c483190a8612d497a8a950637039457d43198722110c16e82db05ae2ae45bc85110e3e01342ad8555081e05bc18c849f06ce0f945bd85250bae0f7a18cc2db05a20b5c5ba82e905ba2ae45bc85110e3e0134207816f0cb60c641d18b7b0a4a495218cc2db05ae25744ad8c9c853f3384389417785b60b5c5c2871f009a1554207895b05a22dd44ae82b506422dfc08b8b890e26363c2bb85ed0bde2dec5b3851f05ca07fc97a817715f604ae0718a94822f129c38f804d081e0b7416d82d7157205bc1688b7505d2312c2c18b7681ff1c7c32186eb065601342ad92e10cb6190c351840f05ba0b6c16b8ab902de256c1688b750d4a1b0c3638b8926520ba42328b770866110c5bf84a50a421bfc43c887d0fe2203423b851106d22de42128b7a809b0b5c16d895b05ba2ae41688b7512ba0cac19680ff0a821534286850716fa2e0408b8b8905d201345c284bf0c86092c97086a30a5a196c2c08b7b02562e0c2eb921310f62a7c30282090dd62cac36385970aed04ae18e8613242e1baa026c2db05a20b5c5ba811717120ba416e8ab901fe141c5c0850d16fa35345bf851116f2153c2a0895b12ba0ad41968321009a197c57d85310496130454a80ef17064ea409585810d4a2c8c36f40ef84fe2ddc5bf865f16ea0ba42c18a5f01de214410581ff10e629945b39213010e49ea095c6eb193a118c66c83c6822f))) (q (ReplayFast.packedGroup 6 0x2d6c40985a91efe125c317845d1ef635447c040838332068c0ce8f6d1bfa1ac42c0819504ba36940c981d726e615b40078d0b1ee6023c7bf867f0fa2111c600844d066e2fdc016884306d20274041874500fe3bc23e8c0e7005d16ee0c1877b0efe478c405881b10264f442dd863c8f43067412c876e8a9f112c22384c7089a321a029c0cb0a9e014c3548fae8e931d242b445c386fe4bec3a487bf0f0215a48e285c28f0b0f64974476b8c52187c8cb454f80a6153c1f880cb15ca1dac312861f201517be3c185ee8ed716ac24b876b0c5d1dbe93e81828edb08e47f2476b87661d36226844b098e47223a4c7c70f060dc43a1c46f227a0d42381c32d06660912360c3d915811af62d583b3185117ee1d985fa8b2f0f5c9fd8c7480a7034c06583f10a9e3fe430f8f8f04723204029422f8f8e1e0c1b7822f069d06a640a8c290f8206a22a7c54f0196034c7c7854f0196034c7e985970a9e0fc42b780cb01a63fe430f82391b0a316c1ac8ea3184207247fe85a924e9165e2a785970196034c7f4454f81961aa463786a90b2e0fc40658fd11fde187c7c6823924ea07242a746a989e2151c22545978d52165c8f185ab0d7a0fc406580d327e23fe235ec3f10196204c31486250c3e402c6b7900c8d63125c6df862e8d531aa40658f888d5315ec2d583f10ade15b406580d31f223e3c7ca861f26e63e2c2b487c70d5211bc1b8886107063bcc9a98dfe8d534dcc7c5856f0ada112c22384c706b647d49358ef28b2f165c11c83f10ccf032c7db4597819606140e485970af63eaa2cbc3f1019615fc2a7c56f18b63a721f8c66707e2153c2be80cb092a3f3c1f8854f092e1ac42d586a90cce165c237857d0ade15b40658fdb1f1218942b487c706e24cf41b9886107063f5c1e88efb1c0e46dc8c68e9f03ae079c0e492051f311ade314862522c11ac62a783f10d52151c333857d01963f42354c6670afa19a606580cf1ee1199e2cb83f10a9e11bc06580cf0cd21aa41d98667092a3dca354c6a907e2153c24a86690196033c7b9854f07e219a42cb846f0196033c1be86b106e21efc8e28351089a0cfc7c046a98cd2033c80f46698b2e0fc42a7846f0196151c33486a906fa0dc43df91c506a211349bb8ff30d6318a42d48bb08d5319a42a783f10a8e032c24a8fde8cd3165c1f8854f08de032c1d98ae50c4a199c24b84951fcd199e1be92e5235d17be3ec85c08b2f15e42be80cb0b2e3f522f6c3b723b5165e2bc80cb019e3de41f8854f0af2032c2a38feb07e2153c2bc80cb0b56165c22691b30f06125c2f790028b2f0fc42a7857908924ddc26392c90c52189424b91928a8f15ac278803b0a8d0fc62a7846f0afa15bc2b6856b0196034c06785ed1f1e3ddc7e985971d464b6c70483850c963f84244849d07e23fec3338fe88b2f034c0658f8f08de07241dd86691fc212747fd86250dca2b0c2cb83f31fed19a61be92e51865199e31288268c970e140d1858f161117be31285688bdb15e406580d31fe9165e2d590e28a9f153c2cac0cb2071153e2be80cb019e112c22384c7089a16542a78f711f02211c6438f748b2b032c0678629088e112c263845f0afa16a42ca84e709e2092c2cb8fd106f23f3c8fa91bf1df60f4401b815b1b7616f605980968b2f111c226844b098e15e48e583791fd62b347ef4595888e11342bc857d1ee23de456683791ee5153e26393b709e23f746438ff28a9b112c2a3cd4f0891150e1db80fc8a37148498344fb8a424afa26ec21d050609221e9c0dd0a1a0f4a0a7ca57007e053a268c7050b6617da267c6250cce213c40b43e388260f8a243c1710a1a03743a644798c6a01ba0d3c585034e1c5a23bc52900fa1774657445b851e06e222cc7eb00fa0bc4546441b882a48221efc51b05de198437f93370d0d04f628982c902790f56176852702b10ef6190832d03e10e3618387108717066c18dc2590f090c662bd859b16a20a449958378853f0bdc3ca4177868e0d1429784f682571084259801904ee036c3b640418082036c6ee4117965e4a8453440ff8e32176420d925281df12ac1a5922c8103160c42a8a5e80df09e4344404d8c861a8a019c2db05ae0b741958ab902de0134207855b00662df4286811700de29942178429085a2e0c5bb8b7b16f21c7c1a580811536041c0bb8015004e201459587cd0b0e0e3a040c2db05ae01340378a6516ee00cc5be842d16f20d2c2178b830e3e10a419082b505a22dd416e8ab9022e14342aa840f02de03bc2a887f70ed61fb409d880108b2042408692d7170210cc57d808109f213ec36383aa81df0b6c16b804d00de29942148b7b16ee10bc5c182dd157200cc5be850d0aaa103c0b7895b05a22dd44ae832b056a0c84292851f0a32149c5c48b7f17022bec36186b10ac21c4c3888b8516e6175432d82730b060b8c52f920f10a607fc9088b670276021c96b406f85ae0b6c5bb8321056a0cac16e82d705b60b445ba804d006603fc0378ab9022e2df4286840f01de4b5c09d87650ece48cc3f687dd02562e0c14f8b7b084a2de4020834b08b2116c1de85bd0c3a13448df429f809a155416b82db12b6257419583210a4a147c28c852717122dfc5c08afb0d861ac40748711170a2dcc32d827314bd04ae15a82dd05b60b5c55c803316fa1434168804d01fe0c845ba80ef25ae) (q (ReplayFast.packedGroup 6 0xd8c2238641128d386633880f50ae6092c30b82131d3d373e0be91791c0d19c674b84bb0ce2092c29b878e94df036c06e89a88f1f03d407540a1863a3a5c3c784c306d6092c24d80a08f1f0c7474b817d034211dc7838003117e22ec45b817f0c2e084c10f80290f1e19c4050887fa52e37523c7c003005222dc0be875d252e386223bc21d0375028674b867b0cb606843468643049614541328617043e084c0508893135a26a44dc88bf12fe128c07182f3121a2c5c23b8771134e1fc4296847b086a26ba050c6170426087410f81f7049614547838007014225ec4aa89991162237c15f817f04ea05cc071809512520bc458b8077254e33e43d240a18c2e087410f8003014222f40d2c02d020d028638c8617043e0cb40fb824b0a2a3c1c00382f31d46038c08380151a2e0254050827514de3adc15f817f1b9e4bdc3c7887f034a484c0ee8f0e9d6f242458b888e94df09d438c92a70eea356c43e831f0dfe29bc4b040a1843a087c19681f712563adc44589070ee601dc39980a1007a00fc5f588e29d6f087c10e888b162e241a751c24b0ae63a7e07687a70c1d3a5e0d0817d0d661a8470fcd3b0d39384e2b98aa70c1d382e5448c05070a0dfc8394b69840207ec5b44ad383f6005c9e14a899c3e41b40cf904690d305fc6ff886915a6037c544486981c221a2703ce0b24ce37fa6fec32d17d52a1e6ef8deb1bce06741be8de1150e37a2077c4190a1203ba6e7c71905e6325a6e6c719244d2a4e25584b315250a4e26182930d4136fe14881ba9aff1c6417985210f5d35ce17984769ad7066c0ce8e4a9aa3319c84b8e3e98cf066c0ce8e7c967b2aec53f8549167930ae8c78fff08aa45f2320d00f185643ca18ec31d065a1bc46338641242e183a18ecc67063a485c30a4d359f863f242288fbc97670d2c7de8fd91fa608e45d94d19976a3cec0ce81951ac9342e21a8ceb9f1e3fe411c8fc2993b05fc5da4c379d6e30dc76f4c678c2e0cb43774b5384463b125a4c3330c2d1cc638c82e90e62356a5a3cb470a0614245a94b47969214045a34c4b8d921bba5fdc2f50dfd1da63b4813c970b14ac00883c51a512126215824a8a8f151c72184c709de391c2d583b30c5e39445c291da8a8f33ac63384431896151c72385b71a9e00041b04337847e0cdc0ce8bfb1091319e633844a9897380c625845d193a391c2a38e1a99cb1f545d4c7c12679151e67584611c9e2ea42a38ce4975318645d445478a8e380c2308e4f0b5634641b080111a1534662d583c51a17378c3bc8c3e99d7319c2244c4b89e6312a672c45d04960acc9c04c9d993a32f61df824a995f299469a8e489953391470d8d2b02fa392c0de819d06fa24f264ec4e32701162e2d3858a980f00e437b477f9abe111a2a3c44b1c061dfc723854718951dfe3bf8e1a9717112c246c48d04951dfe5c5857b1c9615bc2b58c071c9e16ac2258449089a380c11f877f1c8a124c7288b898c32502419b477f8ade15ac5c58c071c9e380c11f844906b611342bd8e4b08962e243bf881b066e2ea60bd8e50971311bc2d5856d187e504c0ce8b890ad21f1c4308dcf19392e2e2d58e43089611242378b8b0f6a1e0c3e091a91c8a2ea49908e4a975315bc2b6856b23ca2ea20a7c203029d3276695800a990300d41a2800b18f215cc21483aa98f301ac36a806c98cf13cc6334c758d9221c2637c7971565319e7018c4b8192384a600c0cb1c052fde2b58656979b126c1254b6396760f745b14ba9892e393ca078e50971715ac226844306a646cc1d883bb1c8e13946f14b89892e39445c2c6251c811d0e3a1932097070fa41d54b818af60de41bb8dcd0af62a125bfd3bd06e12dee242810301e1209e5b7882724e1123e273848e96f303c45bbc55d0cf1205e21488168e5f16cc55885fd04263192030c589096201bc397806096e7186c68c4ad583ca2b525b3c52b09f92d6e0698e5c8bf716ac2fd4b2b80624d7a591c0eb0916041a58fc347242d2c261db91ce95f7156c915439b8b5e0e6a575c20d03992b8629893d4959b0924154935a957308dc89b8453222d0a8e15b82230b1a1e741514ab79aca066c5da431f84020afc18f4ab385962f3254dc0db0582168c3b1813a952b1b0c33a4a8d8a5a10941254a858a6634a253dc57b001e0de499f8377097214cc6e6824a94d7124c1bc4a65806a1bda52fc4bf19d52966190832d03d525761ec836e90c7111c241824a90bf13c41e183bf0076117412588550a6e2d8242ac12f108704a4413c2cf17d5205e0458b1e9003083c0dc832303d51fee1408269064209123fcc7050b662ac4553860b27511fb6312861f23111f7e1c192f324c91dbe11682290edd19fe40a88132346478c33f818c8bdf068412f86788b870ed465445bf819e034c1f8c0cb1eed020e24b884680a7033c02980cb01060fc47be80d31eee3dac11c85ef1d2e4dcc7b9861f15ca16fc7ba844d006a111c575846f0b8637f22f7c3bb039206143c087830bde0d4c7ba844d067e03f47c047dd95aa098418280ea8fa31f441be939e8fa34c5c81e467f844a060a334d2fb250e29aa2ddc259073d15fe1dd88628107014c06580cf010615fc2bd8f788aff014c334408380a6032c0678f6b019e0fc402980cb1efa16041f8857f019e034c029856f0ada032c30f82391eee020c0c185bb23c6) (ReplayFast.packedGroup 6 0xa1e255828696b71c142b9824905fe4ed426847318e0a1c8432d86a503ee05dc26883b9041e13fa0bbc60b02ed13fe48c8a0d143227644a089a302da148c398444f8cb603cc12780030ade0d942238b5b089e19bc32b865105021ba4121410f821e04540868920889f0de420e8b75089e0ee4504444f869612ac2278919141a227450c816d09fd2dd68be837d22d50ee620c834b1452228c51984a502e60ee41434b5b82fa30648ac911522ba41bc852862b23d2469220ec9ed13e6226448b89f7140614240b9841d0a46128c74f4b579156160c4564b138e3e1c745234ae382fa382c57181a30336428a571c17d155a39b256ec0070ae6102c5ab81f495af350c1254ac3860e0be43694aada506301254cc52708b12a5e29882fb024a05a252ec2eb05de2f92508c5351935282e2ed807b1dfd28160c485db1e4127e60b6817314b927d617b826893c700742c389cb96b639e24ddc2f1259d26ae6f581331c2d269628f88670c8921a670388692521268647f920111e223a447a85db0b0e45ba4c3c0771ebd25f625587a292df24144748d7311e925a610c861492cb14a465686fc8c8b05cc252864492af14ac12549498a5603ca4a1c52d244924fe00e893b951239b40ce8e348dbf1b7c25a8734926f0f7495b493399ba2ab4088490f9716139c12548f98b4e2a62472ceaf019e3b62469c62119a5232e61b823b04723a62463c66f1551230e1db8ac283530df40d448b98b0e30d2452c37d269d1eee3c887bb2825157e10782ff0abd227e0698f2e8f130f749fa81dd0f124b0c2f0489b800222362be937891132c4c90b488383924c02434c19b03463e823d6d07d0476418a3d3c1a31e751d5643c87f108fd1c263f787548df71bec5c382b917e51bee16382c3057a2dd234ec69d17860afc5ff469d858e0b0c5be464588421eb22b8c197037515b60698d3489ff1084143c5211d3d03be07782870a16143456e428781de2b5c2898c6c81df1424287851115c5010615386d28013021c54b400581de0b440028291043a36fc5d08248800b3a5c0028177098612ec1a28341078e30e4004802f0082087c5cf80c700e2376c6eb404182ee130c74b8005005e387c25f80ef05a20d141a083c71872002403684ff260a01042b68571114a0a1a2b8c005005e0d1c1a081950df624ec2b8862d1266250c5da823717650a1e1438d570d3a064c31685711266223445c88e504ee191237dc1950ae224cc4468937117223941368645803219122b8c3410686382c2b892831cd915c600d801d110513fe002800900da00b41a08343260a01042b684ff12d20d2c602801b113d15b6002802d1342259449f889b10d2005c465417781de0b44377824b0a2a3a5c1a0834713624b440778345078e001470f8c390ae21a9438486c91546185c3078aa703261e9c0fb8333043e175429986a1005a196c0bb856d11a627d22b6c005005a064c2b6857111861bec4b289ef127e261c44d8a0513f20afc13a8173083a128c6bf46fb8956222437d84190842227a461c5090a022842444c3410686255c70c897c8df71c6437d87a310fa222426cc173101905de4d089ab134a26ec48784ab083214243d140ef918e092c74b92d1000a282c46381770c5a3a5c1a28341078e0d1c4d8896f25a223e470f83431276230c07784d9180903be28a8347068203bc0698e6a81df0d041a181a30706252449989431b12362c11b80ee9187034c8ab41779d2e0d141a083c7068e231c4d8896f25a2387c002836b0d4600bc14388c3032a05dc4d58933156e39b24d8c64308c925be96888f91d2e0d0c1a080051c3e30e427f89690c2e084c10f8193005a382a4b4c4ff12d205fc4d5834b134925a64b7834b12d113fe4a4834b128513661a0834307060e148344177918e346412588f91c3e3a5c00485711546335426c8177025e14f429b87a713c505de74b88c71a32092c70f88f9154633540bb852b1396278a26cc347068a136427f89b099ab15c438486d90a5a14ac2fe89e38cf6278a384c7070e12278e35083330c2913661a3834106860d1426c49cb93960a4c8f049cb868e0d041a18009068a19ec29b852b188604bc4d884d989b20df466a49b19362278c11189ca9a333a5c00288f91276282e016821f0c2d24ee1a0834324b523e674b8e1f13420014968893f0c2e0864109821f12ca064c016817f20ae410c0cf8e1a91a70d041a1896f1c322522463c8c7114a4b444698aa30325234e25d8d3a918f229426184bb0d3a0a1c07848c3800a00bc1a083431baa23e453f88d31186088c46348f9868e0d044fa8d19127d234e1a0834314fe007449d8223126d229634693b08083001401788f913ea234c50589ab1292229400e80409d472adc6ea4e9f8e32494a74bc0a11c3f0b5c2ac4c3b82da03ba18ec9b9134e24346b9897e81eb48fc0bf890912f635cc4b540a1863a05f40d084771e0e000c2b780a101ea30ec25d84bf098622fc45d88b706f20d8c464802f1c3130ee0d086a1049619b4337853d01e503d60d080f518761a84125866f23c138660bf8e0a987712ec0d0817d1c3e03d425d86718cde03c2050c31d02fa068423b80030ade3a5c05080f50ce2386425f868d088e0de41b1802f1d3e3a8c6ea89a9133e2ed49418e6d187639e2751c0030ade0d8c0be801d156e27ca74fc0030ade)))) (q (q (ReplayFast.packedGroup 6 0xee6003809b0ae617f417b8249075e0dd4490891f1252246c486851712160ee455d82f30bba241c14f84dd043624244918887057e05cc03d8d9104663c5a43bc17d000e0c9c6ab8097156207ba1dcc91b1252103c0fb817d000e15cc2fe809b12160bcc2ee86ff10f61ccc54f83b9110e01ec0538f1703363c821dcc21f0772466449141598cf609940ac4755834205f40dd85810b321fac491472f84661e92276c97f125a2f94104820113263c1c4ac4159850e1b2433a8e1f034219ec32d817d0d4a13b43aa816d23a221dc5ba871905ea2fec43e88730eea056403a872f03de25bc18e82dd049207dc5f28d7313b6356c4a24be59306356c4964b758cb6001c4f58a27137224144aa82e7056e0b7413a8a551e0e355c4cc809b01ea01f47874a55944e05b40be8ab1149a4754953815900ea01f40f7899890ef1d541438675034219ec00386a510ee289c48282dd049213741078ab11766266404d807d1e6521de8e8867b0cb60e3c17a8bfb021221f43ba815900ea1e646eb896e8eab19d41438e1f034219ec32d8003000e1a9448a891f1252238448d890d05d2148416e86ff049221cc3aa890709ba083c10d8ab101362ecc485888700f63cca3aac1f70e320ba468b8d5a89db0a1c364865b0d4a13b22a2c0d308f513b62768a3d125227ac5138a030a460b9c0868369094a055423f87f10ee113b62a2887709da275c3aa891690ef247c4ef8755821a0e3a276c003000e1294276891512360ba41b487550dfd13b6252838f17f6043443c89db0fe24aea143c6750cf6196c2b986a50da61b4417b80ed09860a1c54684ed0246151452a8877140228ec4938a25094a0da43aa8bfa94ab238447d8545240223c45fd84a50ea9048e0918d588a8b15042a2487789da15cc368867501da130c1438a8d0cb61a9428988770a8b1514290852516ea27da43bc6750ae61b4c368867b05ee068407684c3050e2a34289816f09da1c6432d817d0d4a27e41c782f517f621dc43e88670eea06fc0ac862d00ea1a8c3978109055633d419680750ade05f463293571a1e167c6b980770372009c45049f9923e246c398891689db15cc36886750cf61b4c17b80ed09860a1c546865b147a24a452a8a270a4605b438d84ed05560b3c482851314061cc6252836908261cc2276c71b151a289c276812304962414501840f0a2612941b4873199761eaa143c67b0ae61b4c17b86d10cb61a945a38287065a0aac0848b8b13f20e3c3984b8b923228641c7d1d105ea32aa143c38f0baa15bc2b9867503421b4c368867b05ee2d1c07684c30cb6000c0be86a5049a2acc0f68b8b08322ecc296824b081e0de4214836117e61a2c23280ef17ca306414389ee9833343c5ff85d912e92ffe2e485cb14912fce001856f06c205f40dd802d17861ffc2ec8be58e6228623ffc7ff13112f0e0be894f13fa25d470c89b2971719ec2b986d305ee0e3c2ea817d03da19d40d086d101da130c00182b3171606ec308855d176610a40164bb3a5524fb42ee85db14992dd650e891b16ea289a5c5c62f01da0684345847096eb12943d1497d8c0e2dd23ffc9590b96265a304ce9307763d2a1dcc42913e2245c5018d7313090e3e2b986d30cf60bdc1c783b90ae61b4c3688b4712c615662e58a00889f000c2b78360883b25e42e48a48877315bc2b989ee871f25f4001856f06c219d407684c308da19d433d81a10ae61b4c17b80ed09861a8c1c780030ade0d84368865b0d4a111c20e859f0abe113c154824d248603bc01385590772284c20f82868ab340d48ac43b986960ee451982f31319113e26181a10d4606d42ae441d88320cb430682ab09da092a20cc0070ae60aa430993550aaa0eac27c438f800615bc1b085730cea068436986d10cf60bdc5a380ed0986196c00386a5071e10743458609049209345598b75056a01c43ff86070ab2113c1598419069613fc232891d0f4628ca1c7c0030ade0d8433a81a10ae61b4c368867b05ee2d1c07684c30d4a25f4351860904922acc15a8b750ffe181c227824b056614542328b7d049a130c232841903421a8c2c084ff0aba005468b838f0f9a2e2c38c880497172554519897b193a26e25bec4ab094a28a25bac17d09a22ac40f5852d16b70fbc12546098ade18242cf820f09a125f62b986d30da219ec17b8b470cb625f25a3ccf502463be24bec62d0ae61b4436986a5168e47445ad897d094a28ec2e5897096b7286450b82f5029a21dc43e88670eea06fc0aa88f3021235624bec97d0f6213fa5a3c909124e172c48c441d8cea19ec0d085730da60bdc32d800302fa001c352841d049206ec1268ab3056a0b34038844f09fe15644be89f99212172c493497d88321e8c398c97b0b9629522acc37906f61294959897089ff143c2888902889f246450c89411346259c0b691d105ea09d41008dcc883b19d433d85730da60bdc07684c300061b4419682ab09da092c30584d10422083c016855c86cb0eec5dd4287941224644be8a1882ef196c2278705083a1c8434681a101e60de4001856f06ca1a94374855916b605dc268820f005a13fc364828715c60ee45048919113a286450784ab084214043d142879282251c4fc8b471296255420c828689ff1c840bb84d1041e07dc382865b000615bc1b286a50e6213fc5718419128e27e44a589550a12) (q (ReplayFast.packedGroup 6 0x1e940ee8cde89db4144239905489bf47444f5897b13720afc2698109021a0514482443586f2474427684df048610d415b84d30212051226fc4ed000e049c26f810d120a197c48044ed93d6197c4f344dfa03a11cc810438f82fa001407980ed050a09a4192832105c215cc0ac86d32316044c07a816d0d4a4edc2238d9f25c2137c38e865f13d626641c7864d086a07340a282b704f225ec48281f9021a33bc3d244df800a111c079817d01da0a142b981590da6367c97082690642044c08c862501ea279c3788447089a211c9db9361028a2404086901f15be406a1c7c00501da03cc0be838e89b3136411b876c89b332247c5447199d61eb411b8cea886b26e432f89b482330014079817d023203b41c7c28504d20c842b9815918a10466002811302320e3c07680f3050a05642b986d9098e11cc85f8847088e4d8485e844d190e42e21dcc65f0cc6274a1ceca530cca273a08cc119071f0de485d4119800a15cc08c884701e603b414281590db213d418fd0bf01a24062174c0030ade05f417480ec8233000c2b7817d023203b46cf82e98982040c2618d4b14520d8c69f89ad0cae3a8c4a54119800a462c07a82e9131e0d9c51e82f523a21a94793807d00ee287445381f508521754125814d0a5a21f451a877502320552174c005000e15cc8c580f301da026c04a828508520564397824a853f10bc2fa4113800a431c0898447000a032c0698ffa822703cc2b981130da603d4002817d0d4a03b414284c104d24b8417080cf23a20e3c0aa8a3d14a61dc425387f10a89044e0028112850f0acc2254235846608d46e640f581ea2474494891f0a4200142b986a5231603cc076890b050a130417981590da64b84492865f094e146c43c87f108f6096e06990c682ef3c1c2fb40f5800a15cc0bb80f502261b620bbc0050ae6044c369415982fa27d2089c17d238d03d648f89290006001c35286c9122a0ba407a89250cbe146c43c9233239a2434076844d1a9503d62268447123e001470f890d01ea03b4149855d022642fc82a82371f61044e239844d06f24cfc86584531f5903d607986a51252247c290800700061b2448a82e90dfe21ec54f887d1c3e24340d084a30e3200140be8269231603b419083251216130c12d81cd2376246c3aa85dd120e03d482c40058006001c352865b0cf619d41438159000a247c49485210e32044c48e84a302ee1b2448a82e90dfe21f41dc825b8a5a2a341258919081e10a428484d9110d05de25189290a4215cc35286d912420b4417b82ab0a0210d408484df04b61ff2089c159050e19d432184bf022612fc32180030ade14b4546824b06c22e4a002c159050e19d40d0867b0cb615d4352800501da130c14f8177063e14b4546824b01fe0e74519924d02120e3a1cec0ed09860684321847100990c7e32d867b0cea06841438159000a0bfc07684c3053e05dc2b986a50db2112c16882ab02120e3c1ce429f85fe15cc352840f049614b436c82d105560c9c6ab8109071e293421188b082ef19ec33a81a1000a0bfc0b682870cb615cc35281770db20b441558d5702120e3c51e8a45149a128c280871f25a505de22684470cea001407684c323a205b40ac82870cb61a94364852d151a092c21380ff09f204241c78b8b147a27ac526850909460b9c38f92a281ff05f41f383e903dd00168e881590cea0a1c70f865b0006001c2b986a5000a0c8419682b50dd20b7416886d901da14b4261836b04962a341bc840f085225f404a81f5108e361c0bb89eb1372241451982e7021a143407086ae800b47441438675034219ec32d80070d4a001407f86c905ee0aac1248109025207dc1c7899912aa0bc426e821b02aa2934458877300ee108c39980a5007a4c1207fc0050cea0a1c0ac831d0cb6000c2b780070ae61b6429683790772092c546842708520d8404a81f5108e13d44d880ff053e05642b986d90a5a092c213840f151a19d40d0867b0cb61a940768265049208548b6814702ee28f44f58a4d12f62864519890509461c7c7a24177871e05dc4ee810d11ed05de0bb87a309462df44fb41778a1a142447940ffa3a205b449c8955129624b449e8947129e250417384a50a1203fa002c675050e056418e8e1f034219ec32d80070ae61a941bc817700ea025421484ed194a1a34002824b063e1cbe29686d889db1bc414343b9898603b218fd1d102da0bdc15582490212085c1c7815313722664526897b0eea09d4178871f063d0c7618e84d0873b28cc321846882ef19d41438159063a06648e8816d1c3e068432d80030ade001c2b986a503ea0e741d68add0d92156c214859f005a1a8c02683b90e320bd45fd817710fa21cc3ba84ed162e176445543b9800615bc1b08a19140628cc1a58ae2873b47440b681590cea0a1c70f867b0cb6001c2b986a5073a1b6417b82ab021204a41c789b91332293413a82f10e3e05543ba831f154225ea18ec427000a0a7e34586f082b319d41438e1f034219ec32d80070ae61a941ba81590db214fc1d782d105ee0aac08480ed0986092c43b85fd01360ee418e816d23a20e3c513899915760bc403e8155254e1dd414f895504ea1cbc783897b01ea33e418f472f84ea289c4cc807d05e215cc2fe8bb314aa08d478b429f8ae617f417b824903ee0a7c26e897b17660afc684872f1e2d) (ReplayFast.packedGroup 6 0x9a4382866f0262112c08986d702aa32dc38d865305ce248452089af02da148c253856510b62034285846914550b9e2ad840f0a0a0b9c18784a709460c32187c16d0a0a145c38d87f725a648cc186856508d226a2186c469145d0b9e492890d094e0b0c2b286332605044e2b98007171e0c0c20780030ade05f435286c5025e13241868427085207d458983610b361b2403a80950abe39fc0f6811300da0cb437881470c5a0c5c28b830f05ce246448b88871212241c2a8c04308b3006c543430f8a0e140c47942e782da1fdc57b9233061e0b9c34289e6862f24844f08a0f12e63d1447e430d8992001c0978573171e103c001843501360c5c2178f0700da0c344908a1f13f622a4507897306d201e40218e90861b001c04d830d08b2249448c89171236221c38e850302e61cc222cc6c908b21c744f39071023634f218bc0070ae62e3c2078316899b176c03d8f5a862f2c4c003809b061a04bc36484cd062e116448c89171236248c48585030726176c6d8873088b305b422c89db140e046c1738503254511660b684591306262408d8d82899b001c04d8a41124a265422c8a22899315cc0038b8f081e1094215842d227e10d43648b13000e026c186812f099a290449284c914451336003809b061a04bc18b84cd122e246c49188871216160c1b4807b1ea1133626489db1142262c51089f1023601dc2c18f08899311644c18891023601e45a1445982da0bc403e8af7168613342648f56862f248450f89fb147e0c5c4c842999342238a0aac55b081e15bc2b986d71486294465b85170e3a129c3298155084a10ac21a86ae82ab249c0b68a170a064b4c2348a3082630014079817d060603b414282690cde1c1428d82e90aaa103c11380070ae61a9436186cd05321bfc397845902aa04c409384f9075603fc8ad84270852073c5898551124e27a450b8f4512f1154609880ef0aa2148c48c85cb121115460b785510e6e343c75b85cb1a8d1166397840f084a10ac2168435061a2c4c357877102da1db422c8a2f0e0e288a3b8c91d110e142c0b989f888b305b43b68459145a1c1c510476d93e626144f888990a1626ea22cc16d0b0611644c6898b0e0f142c398445982da0bc422c8a1b1142142c03b8af68d5f249c5288a01144a29244cb83178b0611620aac72f01e603b4142840f02aa249c518890314a2285c0b685230a1235c438e87f7136e48cc8e641558e5e055429186af0619055607980ed050a155420780070ae6055408484f90756109c38383168eab1c6c4da89a9121a267c3188c3a8e0f000c6408142862f23cc2e288fe82ab15bc3288003000e05546b89221024e01c45b588e682ab1c1c0aa816d062e249448e890d0aca18c4981472f894e128c517430d8a46147c48d41558e361c1c2a887f7101a1cdc919886f02aa24942b2890c82ab055418682e717361b9a383c50b0a1e282237fc55b0aaa15bc003854509f2049c60e84688a8b156c00180070ae6119c54183bf07550a6600286cd0d8603cc0be830301da0a14134866f0a360ba41138433276e18bc14c86c90a8a2384481816d0a46240438e840f000605f423d87ef10a215943d588eb0a1e2ebc3cb88f3085a44fca0a4545800615bc0038c1d1abe050c5c980b9078a31e214cc40f0a8a0a64291810d05ce05543b887f108f61b2625384a513fd0a660b7840f124a249c38e84a70a260a6428f891b084a1abe21389190b8a248a2a2c16f1226279c4f485230e3a129c28982988a3700140be865b01e646d407644ed842207aa174c2e901e5137e1bf893c89a718c40a5443582fa001c0f681ef0422025a1c7c00302fa3312174d325000a0c0c001856f02fa09a407687070cde092c6cf84c102060de46a583631a7e195c170c5a1054a25444988947127a37545da86351e762ae41c28fd8854b15bc32b800306c605f41528bb51c1627ca152c17d10d215bc32b800306c60a944cf87a71ba90a962b7865724a22b8c11b89a9136a115c229858922fd08ce001856f06c605f432089f31352251c7058c3124a1089e002817d01e603b4181828504d21c1c113824b1b3e0ba2113c00501e605f418180ed050a09a43378227054a0a741199242854b34ac0be81bd129635ac70d819f20ad0a762b785a0846b05f411a819f03463c3211ac17d1e2a066c78f4233865a05f426e8215037a28dc4b8913f0b922832113c00502fa03cc18180ed050a09a43828113131e08cc1138119823234aa113c007044d08ce00280f3060605f4076828504d21c14089898f0cde28e448f856f0d4a08d44ef829d0212043447d8dd7147635c460e8232853b34ac17882e1135a090c16a808f056a0b5c47d862d054a28ec14e81be85c30bc438e816d04f20adc152879f0f361dd43d281d902a108d651c856f0d8a31bc51d8653046726b43198c3120b5044e0be811303d9089e0598094823334147934113817a000c107802c81eb05f40fd8209131e4a6451b400581ea044c08c80051a5609644e380ed050a05644ef8233044e26b2119c17d050a365413440f58226046407a91d1000a05f42b986a501e6462c076828502b209a436982e106420c941bc838f086a387c0e684df09da08cc4c1897f056e134c084810d028a23a2119c233133a256c15c80cf09a508ce6958233044e2582119c2330e3205b415f81f9046a))) (q (ReplayFast.packedGroup 6 0x485403d8f2a8543000c2b783610ae6001c1d592b3051627bc1b48a068517010c5dd4241914e223c450889901eb0da4959406f8c5a013c0d0826b06560ccc2aa8005198e175420781cd00de229c45588ad111e129c10280a30b0a222c1418522814712dc344406f809e03d436180051b1a0684316856f0b36013c2aa8005198e0c2405186a50baa0cac19981cd051605cc22581a1162609ac03784a9094e090415089cd13ca25d44d98663056e0b8c1018b2685430a2c13581a10952129c589840f04161634331868510b2217454f86050b060a844ad865d13390a8610581730542258415b82e325ed0a8615089d68b1b24d4291c28f01e112a658989cf148e279c4bb82a1136909061a689cd13ca25d44d982230cc605fc833406f86560ccc0e68283050a47ac037894f12ea26cc46c817f002e386a037c28505060cac19981cd034209ac2ea820b04820d344da89e712ee0adc0bf806e869b129c2c2834d0d1109060d08333081e05f42b98951116e07543478b21084a01d4634406f85060a148f581a104d6175403788b703aa386a037c06f11b612a400b927f048101be253858500de0d361a68b2e851705cc0d08b13081e28e451b89df12e2082c15c828b135a0a844e38283050a252c8f588d50b0a05fc00b8e2685430ae4105817305c6088c2c6879d05410a2e0d08a3904d60a0414489c712960b8c2c2920e81eb013c0d0856f0ca6028e140828b01e1013e2aa8005198e175418486a501ea181c3cf851b0c5a013c567807507de157c12486e908621604207856f02fa167c0dc80150a4648bc0a1803d0f36045c0518a37144227f43a387e107c51e6e45588af0b8e223a291c5230f3622ac44288af1142226438f816f0a2606fc28f84a527d11e6e08b88ff149228844fe8513037e1c6c4d24311910a1da4457404f8aaa001466380f50612181c0be856f0ae6013c21285f90b3e083c0ad81ea809f15540028cc701ea0c24303879f0006001c027831104921cde16c806b039d0c4610a9294809f15540028cc701ea146c18486070f3e000c92b8311024237f402746ff9382284c4ec86ff13450c462aa8005198e03d428d862d06121e6c188451b8c0e156c69143118c0e0424002879f0b02175420786a50eda0c4418a8a6d11cd0c563b481bf160221b498788aa862304242ad86a503ee0c4418a82490552146c16f87370d3e192407786e719de21923cfc5730852142404385f88f37001c6c686c302591db65248a170b9225e239bc9e913b2172c4b0472f936e40fc4d14717938628844ed89a70dff1c7c23ac2e3054503d60be8005061209a42ad800301e203d42178477034908464fb86c913e227b447889630a3e292a07ac17d000a0c2413480f501e22b3c9db855b0d4215546638379081e08442848475139a291c45582730cc61bfc53181eb1442083c4a789fd094e0da400d858919091bfe2ad86a1148e05f42b985f9132627f437f894f0312162485a46ff884a284c001856f06c2291c2ad855502fa06ec8b682150f2e361c6518975136628b40218635186d11d6284855b0d4205f413485d50ae611d44e788ad0dfe17e44ca84250d5e27fc12b8951042a06ea12bc20b031209bc12b46ff915a000c0be8a6303d6083c4a889ff20e200b42c3801b1ce11abe4bb85c9142914260be8573085213b42fc44758ab61a840be857308ea16142c190a70376085410789630bf210942e489ec88eb156c3508b1302fa09a42ea840f000615bc2b986af112a05cc5978837153e48cc37f85f9084a0d844e089bf08ea09e413e899b126a1e5c0dd4475894e1a24343862d08ca2714284834b100a11d48a846ff894e05f40f58a5914b6083c4af893504fa1c5c344862d048a266c0bf907908e641ca357c66321f9084658980f10baa05f44e38a39146e09cc108894b037a06ec10a802703ee083c4b8879713ee229c4c789ad0b0605cc59782eb057e4832108c273146e175420785730b0a082430282110bf2263c214818913ee229c12bc01b1171084641f8005061205f40f58a5b042225c4453825713be1976171865c84af1b142e38a3a81eb156c350817d000a0c241348555198e17541bc840f00ea0fbc2af81bb04920ad42de8b2d010e1abc37f89c71472252c51b88a704e603d42c2873702e6095a37fcb13081e05f437f876d139e291c456826f041205cc397878f04af483c08b82570a911e3e2c389fe8e5f05f4397878f213a033c80a478f82e60824137819d033e419c534877184aa0522397c17d0e5d1db6207878f0eda270c3b88a208f1f09f40be88951156198c2c282091b9642d45f691408edb103c3b689bf13fa1dc633187368edb081c1b483948e6f05f42c2872fa16a420c0cd81168dff24d44a889450cc61bfa383c3e10a064cc237fc93d214e0da48b846af82b600122dec3ef000e15cc04c842f0bf1157e1f7800703c602d404c4523946e229c51d8b2f11f620d443381be8a37181c2b7859a8a2f05f4003820f037216f40f544c9841e07b218bc317121601ec443431780fa01e4448430f8f1e22da174c1a102fa0ba2186c42f0342000c0be8227165211da174c59908ed0b9e0c48d2a844f000c573415586d23212098c0030e16092405e802c8227001c04a84290135001628d82e906f2156c2078227000a15bc0be85730d4a03cc0768303050a) (q (ReplayFast.packedGroup 6 0x190c37842c986fe066c8554137809e1c140028309026e06fc56782c90d0a02bc0a146858006001c322806d028519160be8007084a154604c84ff83da0c4619681448593001436a81bf8ae604843424137809e19e40d081cb0e0a196c002830906f2156c001856f000e1a9409b8199037e0b2473f81cf007a01ac214859f13421a8c0b7862d062228ec5248a17144a280438f84ff0ff90b263528005009e1c140e58679026e06fc0cc80030ade001c03882c90852167c2a884591602172e022889c88b30664001802d0ade167c1b08573096e32fc22c889c8aa30664001802d0ade0d8400380710ae6221447388f30aa223c220ec0070fc2000c038841c808b2c04022888e8593000c3528005009e1c140e58679026e06fc0038071033206841bc855b0ade10c42cf858d0f3e1a8c16485130c5a1b9c43587cb06221db400a80b3159e4edc2ac8d871666172c50985c712cd172e2e59215103d0c462ad876902122b3c07882578166041a0dfc19903420de42ad840f000615bc0038425085a167c01686a30c5a095c956806904821e7c2c6871b0a2606fc43688670e660c4401f80a9020e4a5a188c9710c8a25aa12bc1990ade167c18480071cfe073c04c89a1007a2b3c0848769062229245128a0113a2265c2ed8256826f15cc00381370d9a2e3c02786790342072c382865b000a0c241bc855b00061fdc212842d0f3a026456780f102120aa40fb876700d2201610a81a48ecf0de420781cf0f3e09040b7858d0e36144c3b3897112d6258c3fec51f0e611d9e959803f0ece3b2a2c6c1cf0b1a28923b3c03f027a1d9c39980a507b2171c51047f78006001c77c80710fe3352425bcbff096d1f86001800700d6352209bc1cb0006001c09b8425085201ac6a487ab8006001c035841d839e10740e78bff0b8a25d23d1c88f003222ea09bc04f0cf206840e5865b026e10b4078879b129e252c4a08945127a238c38f851f09fe05bc398479b82fa086c01381b885bf0de405a80b3015e490c0e78394826f0de40028309009e1c143ce800701322b3c0848005000e0de4184804f0e0a072c3ce8099159e4edc33c81a10ab6103c001817d0d4a1db400a802d0f3609240dd82b50b021a2c047846905be1e8c0e7803d026e1d943b387cb0e661eac45388a1113212946c047ab8152082c0fe8992826f04dc09e8ea88f47221447a88ff11d201ec2ed81168f37000c01681a106f2156c00381f7036a08543cb86a300d21e6c31681730e2e163438d879f0ed2144c0df803f10ce25c4322c9630a3e19123cfc8e724024aca3cec00302fa07b40f78e7f041e2cac1ca476d809e19e40d0855b020e03c22c6ca3b12f203d450041cb809e00142ad85230bde072c33c80f1061a041a0e5c7050cde038c0e545598ade15cc4b1855913dd148e003842f084e000c215856f06c215cc1d5837917c2086410e860d0482089c1ca84ad12c60a2c4f744ad803632a457144a98b12392a1cac94b1256251407a893c839710bc001802b24860a74308406f82fa084c0f6404f800a0c241bc85550006001c663804f0656068415b806f084e10ac3038b2d1e0a198c04c806d044e09041508a39141a27dc4a589710f3e16240218dea80df013c0d0806f06560ccc0e581cd12ed072e02781a100de291c25480050612155466382b70baa172450a8523227e2cbc4ff86632332429a037c4a902e6013c0d08b13000a0c242aa8cc7056e0cac199840f0006001c1ca883d153e1d3c3ce83b10f4601d41f787ab00de129c9db844b0d860734036814709fe1f82037c04f09520e5441e874f0f3a1e8c03a87ab0aaa001466383ef07622a7c0d08b1306120adc037832b0666156c2078003000e12b40e5803d00da48dc0e2858c83970ec40b981cb0de21db428787e1900a147c4b58a21008648da3d5c32b066628dc91b803d0086072c4b844ad894e12b42348a288f471e741d88395106e48cc00283090aaa331c15b806f009e06841bc855b000615bc56793b70b360d843318465005a023c3d182a5094e252a3d1c56f0b36023c1528931214e11e44a3479d872a12a402780050612155466382b706560ccc291879d039a259a3cec83d0e9e20cc3f081a10baa103c2b98425227e17e48cd80750f46198c3ce894a8cc7000c0be86628f470cac1998207014a029c01e801b0396258a291c83d0e9e12a400283090aaa331c15b806f009e0684195840f02fa15cc1018523084a44fc2fc919b00ea0294053803d007e00540de815b028e238c00d88f08f3f27dc00d894a8f3b25141f1893c8d0b047c36b452394261bc42e38a16872b12a40028555198e17541ca8a37165e160c4fb4395895200141848555198e0adc037804f06560ccc2ea8523072a07344ba8b2f0b06258a1cac32b0baa080c1ca8b2f0b8e160c3788a00872b0684207800302fa15cc5098425227e17e451089fd23360da403a8395129e198e147865d805606f2291c04f000a0c242aa8cc7056e01bc195852306560ccc2c685c5039a1bc44bc458d86560ccc0e689748a471bc45ff44b792ea17144bc44a9809e00141848555198e0adc037832b066612a40e6888e895322ac19585c70de222ba15bc42f0f3d01be027832b000a0de4001856f000e15cc037842708562cb478283ab00da0d8404c8241054225c41458a0c85430a844b1896b12b2) (ReplayFast.packedGroup 6 0x25623a5d2f103010ee60be830127990e761dc839d14711b7e11b8d2e8dab28e451189b520e2136455d46c9885215445d986c9051e1e6a364c56f0b36113c0d390f8889f15bc2cd86750d910456027867506f20014001856f0ae6045421684290b360d842fa844f23d615445d984c90d9325544a8894b214e197c8c8455182fa0c149a444c982fa3544858907e822b013c33a8005022a113e10380f087730ee451e8661138d081e1808cc8839705f418284c8822b47ac02780a7022a069e09b878f148d04de2c2858913f9045602791eb014e4a5c1ab8e4a814f0d5c33a895512a2222c4a588b7214e24f432f80191d01013e002817d000e0c24027865b0e0a072c08a866f026e113c56780e30bde069c05383d1040e154234bc27f0dbd19760be9297041216441eb8e371ce20674710459182fa39d47118e38841305f47148c671c7d081e1e891eb06ae0de420780030ade10b405780b5010e0d840a38d7905aa2f0c16f80f5041216441e886d5240d069e2b7817d034e086c94941a7800615bc0be859b0cb9029e0d38075081e001c1ab91eb0eda081c04c80a712a2222c4a7869704162c82103c17d09fd029e03a8379081e000c2b7817d000e0264212836122f2029c44c8e0b00ea103c0be9179014e22645ab8d6b1c79029e13d8207014e2c843a58a390eb21b2492e41a7800615bc0be88d511b6236446784a70852166c0158881037a082c45b90a1252e09f46b581a6889f00140ad844e8f3b1094347476d86ae10a44f88a23128a172e00e84a88b2300748fb89ff0b0a164207ac8d5119203d445d444f826e00140df82dd0ae6001c0908b8f0396013c382830906f207d42f78249089e085c55084308b1b05f40f788691116253c4968a0b1289113e09b8005037e0b74184804f0bde09249db81150cde156c001856f089e02ec92b83c50de2090c651444f826e0014108d305037d04de02781150cde072c2b7859b026d05be003858c826f05bc0e7821102de04dc08a81cb000a0de4001817d089e10941df80e3005606f41ca92ad252e481c2e586d5819e1b523b3c0cb10d11b565b58e15242a258a2e5c04f026e05bc0e5865b000e04243b3858d8d861b1409642e382fa06f402282bb10d20b8c251c8e712b6036c45d42e38ae6001c1d586ff1d9617241c98a2084af1e5c6514045899a0114473421182de04dc02781150cde072c32d8005000605f43528211108e112c07186c3005606f412b862d079a1eac50a894111e627b450b827d0962210212bc55b27f9084609b804f022a19bc00283790ab60844232808f000605f4071802b037a0a94445893d126222dc00c8dd48423013c08a866f0ab615bc651804f022a19bc2ad8281048615bc37492c082df04dc02781150cde072c382800506120de42ad800302fa001c352806900d639fc212913f078a475c12f8acf01c64edc01581bd053205bc5c8856f194505be0be81bd021200f4910921d08ca0a944a88953126218cc3b44137809e045433781cb0e0a196c002830906f2156c001856f02fa001c216842906c2166c12b86c302de194c09b8071015e02e473f8acf037a0a649db8465054a254449e8931128e19544a041378ade013c08a866f04ae1b0c002865b039605bc329842d0b36000c1b084290ab6073c9fe813682df15cc003842d08520eac2b7837900060d842cd8b130aaa103c0be828114e216340e780e30f3e0e3c0b78513037a0e5417184f90866084425189f713fe27c42538c4e8947033c9284211800615bc1b08379081e08443e88ae285c7056c3cb80be84af072c2b7804f022a19bc2cd8003085a0d842148005000e15cc22582570dae3be40388c6f026f0de42ad856f0ca61194071813723d60a0c1c7413782fa06f409b42578896072c2b7804f022a19bc2cd8003085a0d84214800506120de42ad817d000e1b140968acf0bde02bc05a80b3049206ec37482db05ae119409bc2a50729045602780050ab6001c33c81a1026e1b0c36284a3025a2b3c0788257000a0c2409b86c30d8a128c078844b009e19e470f81a10396156c00186a50b96045416d8805049104562b98007171e0a8c36a842511ea228451089db1386287c4d3816f04061c7c08a8474854725d44af88e712c2223c4ad89730e3e082c171816f022a0a8a36ac007000601a40968b6b099a1b5237fca0f0b9228fa36acecb1d8a3b3426b8e328b9700141848007026e1b0c36284a3025a03c4567804f0cf20684382855b000605f41e8809903da083c0d244cd899a00fc2e544cd910a010c47944a38ae6001c09b86c3171e013c33c8e1f0d8a06840e58705000a0c241bc817d0d4a0b7412481f70daa07bc56781f502124a943ce871f0eda085c342871715762a843e587e102e61bfc5398393099a263c251898c8fc3225411188968f9726b444989a31352128c0b98a728edb0de40278705039604dc36286791c3e15cc00386c3171e1b543ce81f5000a2b3c084830902fa07bc0d082dd049207dc352876d04361a1438b86f10d161f2c4498d2f12fe01ec6384717914205cc38b47cb800615bc1b1817d03de2aec3f08223138e22544df89810f9627123f0c0030ade0d8c44b89df1306275c4ee87cb80f60da477e479d83ea28844e689e51366088c55d476d83420c2416e8249044202ec5f546d5800a04dc0ad8dd68d0b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10bc00181cb0056148c2158007084e013c1bc800524860a841b58f0700da03d4402839522f201146f1436b822a148c2178003039600ac921842b0ae6001c213804f06f2001436986d105f6048c5a3806b008a03d41ca91791bc50a8608a8523085e000c0e5802b248610ac2b783610ae6001c21383ab009e156c2aa857505421b4c36882a908da4932150c42f000600ac215856f06c2109c1bc80071e0e1bc49c4806d056a0b7407a8395008a1e7c13d91790ebe2e4c6ea89a8839704542918003085615bc1b0842f084e013c1bc855b0aaa00140be800708b216340e58f070de201b419082dd048201141b5860703da026407181690cf64edc34f846505420e744fb8a0d14520d2c771436b800610ac003842f00da109c1bc817d08ee0dac11383950cea0ee41ce8ee91bda068c75c41cb8b1a116408a8523085e10ac213804f06f2001400180070ae61b4c36881cb05f60aa45ed8123168e300c035804501c60dac472867b073a34bc7708eb904723bb22c6c459022a148c2b980070856109c1d5842f009e1554002857502fa163436986d103960aa4601924d08ee089c5d2458d88b20454291842f0856013c0028003000e3c1c374858d00da20122c6c42b085e3c140228003000e01b42b98427075617fc1bc817d04920c04182867b0bfa026462986110b1a06642cc839d22063b0477287891d2916362ad8227020d116608a842f0856109c0278379000a000c0be800706660cac0d08285051e073433a839d053a01b41ca841b0de220140228eb91d820674774441b86560c8c2b986d30da2049415542df850203c20e5c5730da60bec20d4115809e0de42ad8555000a000c2b7817d022a068432281cb085a10a42a8836117660b7c70f84590b3e1e6c10d81b9016602e46c993b70f3a26c42b98007075633dc3cf84cd01ea29bc7f68b711d4903d607a88ce899b4bf483d445985be013c00281150c8a072c2a88429176606841bc855b02fa1a84351867b0dd20c040718249071e085c05d821b04420e5216fc04f000a045432281cb0aa210a45d981a10ade05f42b986d30da22a5c16f80b30332167c110cd51041241240cf907e8397001402781150342156c001817d000e15cc0e585810d4219ec18080e30442133436986d102462d1c0358045071e11640de868e899b0884002804f0ab604540d081cb0b021a8c350867b060219141bc804d0dd213340ad8c2103ea10c2266c04f0aaa00142ba80070ae605a49df86d917064932110c005009e156c08a81a10396160435186a10cf60c04071864506f2000c2b7817d000e10941c781bd0836387c02686e906c60924110820d1542026414c858d14de232444088b700362ab2110c0030ade0d8c0be8581037a001c5e1822103de056c5f78dd7072a1e7c434858714de232220dc17d000e15cc36986d1024a2a5c9df8099065a07b20e5c4cd084a001402781150c8a0684001856f000e072c20d806909fe148473f859f176643e2290c5730f2a085436982db049113fe1908c76883710940278555000a001c3ce841b0132366220dc005009e1e7408a864502fa0c1427f41cb899a1094002804f022a19140d083790ab6000c2b781cf04821abc20d81cb0b3e00b41ca86a10d4619ec402879f01c600fc94b897b12ea25ac2eb8e7c883700141bc804f022a191426684250d5e073c1208555000e026420d803f0f3e1e740a3832102d1106e5d9897b12e225d44b5896312b21484105921500f6106a357c6af03962ecc76846af839e000c2b7817d0b3e00b41ca8eb51bd6066c75f44cd800a013c08a86450342156c35286af0cf61a8434f87fd039e20140228ed106f2073c02284cd2566103c3c78835149a28dc45589fd1426273452e88ff0e3214840b984a509f6144457748358b9228642ec89888f1f001c2b9878f07563b2c1eb88339442207e2e48a06899b19ec4bd897112ea257c3328eeb0eb2175c3c7896a808b13340228966900b15cc3ce81470dd20b3c36947fd800615bc003806d00d60b643fbc1cd042a167a357c04f000a000c00386af039e01ac16c87d1828a1e762b98121023e1b62357c431000a0c0402781150c8a0de42aa86af03ea30840b446af8006001408a81a10602038c015856f0ae605f4134804f07d2056c3578ca50b3e06e41968b1a8d5f000c015800700da05f40de879d252e1abc2c8478f82fa1f42322c1a106f2156c001856f02fa001c2b985f70bea0fbc1f38305084a10a40f58a5b00da083c2cf802d0d4219ec071879d252e164432286af9c4e2dc46f54645a52e15bc001836102fa191455689fc8c8b15bc2b9858713de17244b14115809e00142b7817d0ae619d408a83b9073a19142fb85f507de0c1421281eb14b6166c10790fd214e04dc3578a468d93288c2c28a208c8b00140278675022a0ee41ce86c922061e3c5d981cb06ae0c140be8e7f03de10c461686450fee43f4853813714a6175c52347f7800e000c03488f5114227c45118a2112d600fc2c18ee88f1f19d41dc839d0d92440c1bc817d07a210943c787d1812607ba3c7c56f0b36000c1b0839d0cea05f43c790b5215242b41be87cb940627f43d5c5d913091e3e1ce86750f561e3c82e47ab8ade166c1ce867521f91e3e2b7859b00060d84003819d214e0a3c2b8821500da1d64959872721ad1d664bd89750bb2) (q (ReplayFast.packedGroup 6 0x1bc20b9c1730a0111c6002811f024204541bc815b08e114060b8888088e31664014804f000a102c62184598f1e03c208ac00502b6045220ec2dd037d0a660038217041a0262020c5730dd201020f1c0070ae6078c9cc411586ea4edc084804f0b32092c0148005000615bc35287cd0612045426184c10206038c1b18d3f1a961e7c2d08657023e06fc15282dd126a254449889471272092438e8d1f03ee11d208ac0050f9a0c24027802902fa03c41348705022a0a643cb86128793013c3cb8614869b07746954299822a023c00287cd01e205f4014830904d219bc08a8be3009e16642b782990ca205bc16e8242853305f418482690cde000c2b780070c9a118c2cd8d710f2e2e441c780c517be0f2420e411582fa1f340148005061203c4134870503de19bc5f18375276e013c2cc80030ade001c08a862d0cae118c32986e9078e05bc982824917c2166c1c781bd05320d34238823708b111c60be81bd15762cf49238944869b05f40de90b1019a41e214cc17d0ade166c0de8869116e25448538820827b04f451188cf0c6a037c7db413d957611c426c813d069a115411c8f92827b0f741eb8ae91e2504de28092d2822b00143e680f102fa00a418482690cde1c145f183750ade1b54402859b071e06f409e80a7252e04dc08a413d82fa00143e680f100520c24134866f0ade20142cd838f037a000c9db804f0b32092c262846b06c20dd45f187050daa07bc32d810909422e7c060821700ba00f40b78299100609f409b8687022a214c42c91ed24222a7c09e8a490fd6265a402c0050f9a03c40be8029061209a4027870519c615bc00287cd01e205f4014830904d219bc02787050b42183a3e6c375276e013c2cc824b005205f43e686750d1a130c34884bf071e06f404782328ffb163453788be8f9b00143ce93b7009e166412580290f1e1e7a3d3c36108d51e7e1ba80030ade03c426184c102060d8c69f8d4b0b42195c152894b126224f44a288e3128e0da407084d91a691e3e0be8d368773196c26183b90739166600285730a6214f42cc86d105f60b440af82aa8df705f42b985f503de2ecc7da40298df600a40278005020a1d7e0af824a8df700a4195804f000a4efc2cc810504951abe25481d5a52e222c0ea88b68c2305f400e8e0b0f4e22fa254c56f0b4237544da89310952267a2e3c17d14fe152449e44a781a639e2227c9a911a223dc2c682c11666496220dc8d1128e005c451439582fa26d445f893112b626a44758ab7058a20ba1b5c17d0b1a21a44a889471116238c31a803f1d4d0d368039143046e421216fc641135109061ab8641128e28bc51685851e76415a0e5c8b7129624c454d88e2822b0de47388dd11a5d029e2b785a1000600bc45b8931127a429c44580191ba100a608a802880c3273c4e489c10e3a29cc4e14029809e06842b7833306d600a4195800500c21bc40df814480c3045416f81a106ae18b41958333039a000c053802f01ea069c95681a104d6072c12080610d1228dc4fe8a2111b2216400e84130f9a3602120c4a7096227da0e5c375147227fc46d9071003a39c2030c1cb13e2269c4b591ed02fe01820e5c26b0d12216454f87cd06660c8c0be84150fd6028c2ea81ed130a263c45e801d1b0103d60d0826b116e25144958951129e429c20a8205096a028c199832302fa17542ed81ed1259029e2b781a10cae0d5c014832b0666073402780050006001c29d824b08c6128457e8beb005e072c01e806d17860f1c05388b7125624c4853893d1116081400c923d180a08dc72e40a7800600bc94b8cae80530cac19981cd0342013c00280030ade05f40038573022a03c4140802907a214ec12580f508361bc432b846315fa00bc2d081cb0c2e01a40539297079e01145438de71bd237846ef8deb0e4e258a07ac02901e20a0408a804f000a03d412042e391b222ec2e388dc84830cac3788003066607340d0856f005e168430b8803039621fc23241cb81122e7a07ac04f000a00a429d80f1050204541958333039a068419180030ade001c329816f02d200bc2d085ef0112185c03480f5008a378c94b868e8053000c0788281022a0cac19981cd034209ac191804f000a15bc003857306ea072c9df80290c5a194c32b859902d2118c2f7802f0b42185c5e1844f0d861c541d785d50bf20f1c043806d05c609041ca8a15069a2832227c333034215bc2d0861706ea0c8c0be8573154e07b45d984c9089d16662b985310a7a1b62014c0050656072c9df80f10502045419981cd0342013c2b785730de2106c56785ef18fa0dac01444d38b3226d447589b70df626a428684d28b330cac378929d0c82052e0d0826b11ee28c451785130c66052a014c0030ae617e4043802908ca375494b88028b1b458c8fc88d088cb256c4d985c7136d072e078825f039511660be89a712fe24c44d985db1aa1072e02780050342057c08a8333064615bc0be857302b607ac0e587150bf20dae2d086168397013c0d093b700060454199817d0ae617f43098357176613340178d51089d045614180f081eb0684191856f248a0f3c1e581790e2a2d742318656809f00140018007009e0454213842b085e072c07a83230656068420d8f050de201b4402804506d61374078436b800600ac1bc817d053a0e5494b82a19bc24dac6ef40f5822a) (ReplayFast.packedGroup 6 0xa8428785a304d60a240be81bd0b02087419581d10a921a0c0b9871d0962166434b88810daa22fc1018475118a049446b83df11be05bc18e863311b91a5e00c88851126036c7d48d2b0d0f096434b468391822254476899b01b621122cccd2b1c8212c438e81730b1a220445984210589163612c8c4c8a93000c015897712c6128c4ad88bb0f4637fc70282391041143e001802b02e6254449a893d116e222c471871d04fe006421082c5039e24aa162c17d058a080c01f80a91bc21dc46f242a1800600ac2b78199252e1684150850f0a8216244788899007e073c4b14541915a240401f81cf12ed143e001802b0ade06642d092971c9513ee0be8003005615bc2cd81bd039e13ec49e88b71256222c85388e3003200fc6f544fb8ade166c001802b252e069c72542a182fa0a82108c211028511f64b589750bae25ea23dc3230485106e2c687fd11d50fb63368714863b23743b488b2839705f418281ec82ab03a400240e18006001c2168069079902861f68376809f195c014c2a505c224c2002c0030ade05f4002804f0052166412580e10142130c25f80f106f20d8c18082690d221a3418e40a18142001401481550e421e3c0278599049615bc20d86e90486072c32b441b8ade072c32840a1800a00a40aa87210f1e0384050804f0b32092c20d879f028a375c167841b011e0de4002802902aa1c843c780e10142013c2cc824b0ade15cc36986d7159e13e407881030f3e078c56d84c11a7e050c03385a1054a185c401441b81c205540508599000a15cc20d847b0da61b5c56783fb09f111ee20d808f06f2001401481550e421e3c07080a1009e166412585750ade15cc17d8cf502d203c408183fb098234fc9ed85a10da20a942f3880288370284002841b05f62f4220dc08f06f2001401481550e421e3c070804f0b32092c001856f083613141b181031a7e168425482a50b8e24d449c82231261106e0278599057b092c0e5c4c101e103860aa804f0b32092c0148005088e367c25f80e082ab013c2cc824b094200a400286a50396196c0aa8433108e112c2238d9f08be117425f8afd011e19d454a84030d9a0b9415e8a39136a41c41dcc4d90836449215ec08f077228ec4d689df0aca0af4319885310ce1b9c28783c714190ee613f808f077211ec4cf83c91a5e4974384847c88f718cc5008a2506d2136420dc78d20c10ee6555885110a61fbc433847d08f634bc2a0851f253a1b9c51242e5811e235446d88bf11922374467863306d21364892415586f2055213cc27f0e6a2aaa0aac0050772028435280290b32013c12581cb083619e40718acf0cb612842b7817d05ca13ec46a88db04f2131446481550b46168445b88690b1219c42a482370476382c23190808ce335ec90341559192000c00a802b071e02242c088cf0826055227dc00501421a940148599009e092c0e5841b0cf2038c27d84c48c2328bc48088ad12ee143452b44fb8496072c20d867901c62b3c250856f09f6168c1c781b508e1168e2b7817d248606f410e859a89f7196c001856f02fa00bc2d085a313fe24f427d8869252e036c47881451bae20e460e87a68b4708c42b7817d0b4600744348dd509f6036c3298dd71201168e4a8894b09f600644458089128a0da428f847f0fea1fbc93c88510b4615944718dd712a513ee13b8dd524ba18b495a885b15550b9600283b90d4a00a42cc804f0496072c20d867901c6196c250817d05ca26d445f899f04fe0f2492e92b510b61a1c2c08589071e45a21e4c015003a006449888930436490a172c04f0b32092c00286a50052072c20d867901c6196c25080030ade2e441218c6f011e1e5c8de82b505ae18b427d802f0b420f2458982e305ca27fc4a889e3148d0b960b88aab04fe216c42e92b524ba200c687801d16d2275c17292f689f715bc0be81bb08e3184c2cd44598d0609fc947441b898619c21dcc6a5000a00a42cc804f0496072c001856f02fa19ec33a80e3097e1a443468363063b0e3c04781bd05c2267c4d48931117e35945da8869127e0674229845722fd0b860be81bd011e000c2b783631baa171c26c82e113e618444a342e182fa2ed455b8f3b070624f20e5c56f0f1e331c07883790986367c26081031a960ee469f85a1054a251c4a88935129624c44aa91cd05de4cdc27d4137938626042ee89d2822b1c1413440e18e421162050c0a1009e1664125837901c212fc08a85990052013c002817d02ba056c078840b0e4209a2070c379014204540278599049600a4002817d098a05740ad80f10816101413484f50e0a1a345ae40a1814200a45c8804f0b32092c1bc93b7098215bc261865700060d8c0818d3f05c1028608a93b7009e166412580050ade11c40ad8379080a13d405084c30982040c69f8d4b0b42195c15289471296238c498894d01c2342a050c00708e21664002815b009e04541bc840509ea04b4153840b02ba042412584a1005215d4001856f02fa03c4134865b0e422db418e84bf0d221a3470f80a10f320c9c0158363178605cc38f81cb135a267c4d489af1126108409b41cb82fa16346ea88690836238c28681ca8f9b15bc04782430dd219420a7c8ed12be26fc4e28895084203742868019029d1b5645988bb007e2202238c04f0b32092c01480050ade06fc20e84710986130412185018cae))) (q (ReplayFast.packedGroup 6 0x35020e8c0f7029e0b540aa81d104850a660be81bd116e24d44a890a704fe0a620e8c17d000600ac0de84a10ab60ccc135861703a222dc49a8951214e0a662c68e3c83a305f443481a7019a39e20b9c17d1d163a3c12c8e94829f03dc002856f029e0b740e8879d02e64ddc2808219861214dc25d83ed0cda467490d417381ee053c16e86f1000a001c2b980f703a204846a78537029e349c3ce8309023e0b740aa864317d6042416e8003005605cc0be80070d4a0a64036842b084a44fc5898377037a0a5412481f70e2e086494b8869240e19740d387050ce2497c71e4299800600ac0b9856f02fa3c1c0e6820d1626166c0fb821504324a5c43481a70ce238f4957899a843324d449884751271074607b8dd7029f03dc001802b000a14dc2b7817d0ae606fc0a784b90496074432981a1178e1b4c1848acf07da19b42af86a103724a520e8c1bf000a12e4001856f0ae6050c5e3846d0dae2e141b0414f800600ac002856f02fa15cc32c8145178e0cb419586d303724ae435740f7800600ac0aa80050a6e15bc00380f7007a01ac03481d105320b0432c814f043210ac0e693a904960cac25d90770b41053e20d814f03ee085415042c1800a15bc2b984b904960f142158b9317e2194c22181a10da241dc336859f0d410a660e88007000603dc034806b007a00ac0aa80050a6e15bc2b98f0705b613fc90e81cd03ee0854106859f0542349c32183c5084a0ddc14c85f902d205bc5d984c9214e43e2150c56f0b3e000c015817d083621a445b8935129e24f44458a9304e2107c37141d1800e000c07b80690f2e0b4a095c56f0ca2023a07bc0f7011e03dc001802b058207440e2856f000e15cc0958e1f0c9a13ec2d083630f2e4ea430b8045084e3a741d58bbb160623ca095c0050a6e04ac07b8a67000600ac160856f000e15cc36986d706122b3c15083150ca2353437c831d884e10ac1d5431589760fb412585e90b790a862b7859f09f619b464c40f783a203dc20d8e9d03923e120a7c003005615bc0be813b0b3609bc0de8294827715bc0be81a10976053a07bc0f70542000c01580050ade05f425c813b09f606840a7cdb30d4504ee00285370972092c07b82a1000604ac015856f02fa15cc27d81a10c8606e42cf86b30cda1b4c3688c750a8a1be207bc0030256001429b856f000e15cc07b84b90496109c21583ab06c2361c37c846d0276194c37493bf0db22b3c24b8b2d013104ee0028573000e14dc25c824b0856109c1d586f90c861b5c36882fb15fe0fb42f4809881ef07440e280050a6e15bc20d80f70cae3a7425d8849008903de20d81d1038a001429b80f7049610ac07dc0451d3903de00281d1038a04ec0aa814f0836000c015856f0976121424480f7033216846e740f7883609c492780fb0eae48440e2861100063ea42b78363005605f418a81bd0b021a1c4108e011f063e6c7cc8f9f047203da18ac003005615bc2d082c586d624c2150c003025600ac00285370ade001c1928169054208741098099084e470412584b909761214027c5a1009d0a86095832d277e001429b832502d207442b98b6b09f612ec125855f07da1b4c37886430836033c7d4426f800600ac2b7817d0b46168443480a683a3073c09d812b000600ac4b188e70f460744160892b12c615bc0478e0301ba25b432485a112ee16244d541d18946380a09dc12b02aa001429b88c10542232444084211166000c0158173007e04ec16088b7252e09bc0e842c182fa0a243cb81b882772204459803f040623242108003005605cc45f831d252e22dc09d924306460cac0d08169277e236c03a88c50e3a029439989d482770cb49df8b53118904ae001802b02aa05f4084812b0342095409d88c1110222cc45f826d05820b140e28203007e0c7494b88b705d206e410788d9065a22f438f82eb10ae106c34282e2858b04ec150c1cf117504ee001812b04aa001425d802b02aa04ec15086ad058a0f24321841b06290f260d08003005615bc35183c91e0e41dc2cf43c9800600ac4b1895b0f46375218ac17d0d16073c0de8dcf12550b1600284bb034204240aa92e1249e073c4af895b11ce25b413882c107a50a8600285370976092c20781a1021215bc0be80070d4a19b418492b907da05bc350862d0baa467432c8581252a181c90d907703721bdc23088e712f207dc1e6831484ab001425d81a10a6e023c70f82430c921ab419093770cda0fb48ce849e827714dc25d824b081e0684001802b02e604ec4cf899b11d6224c1e48271007e074665c82c48277068408480030056074409d88f1007e226209dc5370976092c0e28045084a10ac15f8277081e05cc34184b30276006401f8e411a56383c47a88ff04aa09643368d91120904ee15f8109110a22ac45080db0e3e3ea43f081251152141c28c92310275074615f8277000600ac0be82a10d060c7400e8019111622140dc80db03ee074218ece411bbe08dc6ee42a1857e09dc0be89bf11e2226406d820303a3335c7d48e9b04aa215a095c003005605540be84fb0542143c2d181bd043a0cac144858103a2152409589ff119226fc4788899133e00fc06d8fa90d0e3a6a095c15509f60a8428780030056168c144817d037a160410e832b03a2152418e88db115a24042a089b5040604aa18ec155000600ac352810909f6) (q (ReplayFast.packedGroup 6 0x1a9435686d7037e194418482a90256122c2448715080a179c1d6805f0c8227cc516869d135228bc2c1814a8163092c25e821080c3021c020806f000a14dc001856f000e15cc1d78061037e1ab436b830901ca07cc058824b085a10bc15b8377198e0fb477c849701ef166c2ac814f005e0e3c14486530e5e361c09e84b7141102c60378041010e0184356830903e6001429b80e50ae61b5c001855b09161c542fc8c41043e00bc07a82a880c315cc00383af010e01bc0028537000615bc030816f016210b402e8d2706c635da058c04100c201bc184800501ca021c00180b1085e310410f802f01ee03d60db86168163021c030816f083a000c2b7836117d6001429b8061061201bc02081f30ae617e41f6856f198e122c125859b092e1274043816f083a03940aa817d017602e402d80f7037a1bc4058862d0eda03d418a91f7099101862b98007075e021c020806f02aa001429b80030ade1b6417d81f300c2092c216842f06c2082405d80b90552068405a420980de010417d81f3085e2ecc001856f085a0d841bb85730bfa001407282d10f3a055423782090de23b4416082a9017e0684017859b051243e432b844d0df6128c9598da921a50b062b7842f085a15cc5d9800306c217f405e821b016a167c70f86430836448414acb711fd9018603780410ae61b6417d81f3000a0394001855b00c2084606180c1043600ba0f9c17d09d90186043879d0006010400285730db20bec07284b90a6e15bc2ad8d29091612ec2508007075e04240aa817d0d4a17f4056833b00e201840178f07055e2ecc20d8fc7201209647d140ad8ab60f1a043c041000a14dc2b98169159e0bec36c404180de001429b80030ade001c2b980890082156c69481f3015a1b0c1d783c7000a010404384bd0d4e02b4001856f0976001c14a859b0b423c1c2d180710656084214ac06f011215cc00381f3015a1b0c1d78005008212f404386a70a6e000c2b7855b1a5212e40be81bd052a24f44a28947128225341a5839321990a560028041097a021c353806f011202b42428377097612e415282d714e208460ad814481631d7469540ad800a010425c84bb0ade194425e80870d4e1214037808906ee023c05685a30b4200a2056c005008212e425d856f0ca2023c05684bd010e1a9c29b81f306121214001855b1a5212840aa817d0d4a0cac1358295037a16040ad81450556134a056c06f010e02b40e68005008212f4043806f0ae6001c04486a70ab62e5c1d58537090a0b3436b815b09f1021e0028041097212ec2b780870ca214dc24280030ab634a425e808f042202c420d82999f0a190461889a8816304ac1604087800a14dc02081f3061201bc0448377000615bc2ad8d29097a12ec25c8299010e0b4c124821b016216842e38e4085a70b7416b82c188363ea2104c2db179d021e14c8005008212ec25c87cd010d0186460817100c1021e14c806f011215cc00381f30d860ebc36280050a6e01041848485097a12ec25c808702aa0844719841b02de122c38a85f90aae0e3c6958581041209644e788c11336271431a8820853301bc00280410a6e000c2b7855b1a5202242b9800703e61b0c1d78d77090a12f425d84b909420ccc195826b018e2f3c00a802f0512195c1088ad90c82113a104cf7f1fe2135c7fd41f380de0224002804106ee14dc001856f0ab634a425e84bb0972021c0aa846f02fa15cc2fe8677041200bc05582990b362ecc1c7832b05122fac20d8fff20123f1c7d18f931fc63f5c12c81f2853301bc10480b1008202242b980870bfa156c309425581a63ea2104c06f011215cc04385fd000a010429b80030ade156c69484bb02aa02d40b2c21f0c2502d633b85730bfa0ddc2b7817d0b362ecc12a404180de021c0448155000a14dc001856f000e15cc125842d085e02d405980a10b7a0d841d5820917660a640d0813b008205941244041800a15bc2b986e900821b4c36882cb18ea13e214cc56f02fa166c33b8255837a13244aa893512a2429c33090fc841315cc003806f0112001429b824b085a0eac001856f06c2021c2de80a1016602bc05a842f02aa05f418483ed198e166c0de80e5092e056c27c81d114ce1b5c16b8249179e1bc431680f5062a13248f68e8523ee47bc69541d182fa06f4001856f06c2328c6c38028829f05f42b7842f0b3606f421682e3100612dc687876d003a08242ed8a1281ef001c12482a9083a04b2037c00501ca001429b857301ee053c16a81d100de068425d82551c3e092c53386d306120fb4567855f0491074616a8145011e19340df406f829e03dc16a847b029e03dc16a87d1000615bc1b1817d0056053c15081bd03aa0554002853700de1214224824b05a60b0431785470f9d01be001856f06c605f4015814f054206f40ea80050a6e001c2b981d104960a64169849f0e0a0c54215842700de0eac32e89f0862b092c16081a7094d0b4e29b919d093a331a037c0050a6e092c0be8003005606f40ea8155000e15cc215842707560ddc24f8aad0e0a38f432e806f253d0a66001856f06c6001429b824b058205f40de8155000e15cc49e894715260a642158427075625041bb89450696127c7348e670e0a0f5c73742c182fa06f49038e5d127a429c9ce8e5683a3000c0be802b029e0a840de81d503a23902150c56f1a62) (ReplayFast.packedGroup 6 0x12ec25e894702aa22dc06e834b1fa9082e0e7801b00ce205c09880af042e185a0bbc01b102e04c40e780af042e185c0e7801b015e016c02f800502fa15cc3678535049612e425e820a826305f409881ee80cf000c0e7801b00be15bc1b0821700120014237817d0ae6019c62080c502ee07442cf842906ee17e41068985132624b4705858715c60b24725420d869a021c104c94500fa241a033c1cf0036016c02f8009000a15bc0be80070226026c299824b097212ec25e80670b420824105c86914e2106a104c0030ade0d844718947116e24f44a080dd06963eaa0cfc479142905de001805f0ade0d8402d8217038a05f42b98c41018a10a48ad83770bf205dc0df89851316366c0e8892d0b3e01bc0cf8aac83a315bc0be81bd20ee06842cd41bf86ee37cc0c08f2b06fe3ca20c0c9fd0bb627c20bbcdfb1e2e3c847a58f530336060497892fa82df0a0c075401b800a006c00184bd005615bc2ad84bb00ce16840ea8e4b187205520b4c4ff1cfd05560d390a6826305f42b98a5b15861c2c78385f4810326144ca85891259019e25d856f02fa06f483b859b009b0cac782401b80ce3c1c2b7801b05b61fda00dc00902fa006c10a81bb0506293a00dc4ff02aa04c40338f070012000c73f801b005a02b200dc009000e025400280030a6600b41258087084a02040268235069a224400d8984809b000c2b7836102fa392c0d381a1009a04e449188ab142627f45268a2d0a522ab438c84ab06ce2ad209cc5870f56280a040c0050a66092c20780870012001c04a85730d861c541f687230cb604e40fa834d06ce264c4488985132a006c13e84b10101055603382db1e0e073c004800302fa001c2b984ff029e296c2fc85f70082370c212814500d5053e04b840116b505260a686fd124a1984488413180ce0b6c78381cf007a222c575894f0846082c00489070d4a24b403b80a50e8e21cc95381310d8a1b0c49c894d0a3a046c6b64131a7de05344aa4067839e000c00380f90496019c2158be1270502b60be8007012e07bc04380ad046a01bc6f7819d1be1019e07c824b039e00f40048005000615bc0be80070ae61a9427f813100ce109404b8a5b0bf205240d083ed0da614845d98cf5005a167c08480870d46254c471862d0ed1052621285730bf205f489f814b042a198c0dd4131839e03e427f824b081e00f400480050006001c03582d9039a07dc1998215041a04c409183ed1ae20522091c5730da2048c36941499c3a001c04a856f06ae194c0aa814f029205bc50a89a30b0a05a20a4cb131246291c45589b3149205b4178827d014a0b0c0a4416f8ade194c0b785c5136d05be0b485850b8a29420b4cf3f1e2a08e47b0415580c20d340a7c993132e17144c441318012001c0e780f9000601ac16c81cd041a085419984ff049605f42b985f709a204c41348d528297018409ec003005a0d5c0038095015a04e4496894f0bb6251209cc1a700dd03e600285730a5649ba07bc333020d029e2b7817d0b3606f405381d510d2032c90340b1862e246c4508077131502b618b834d1315021e0be822080df08d46fc40618ade167c001802d02fa01840d38d5120fd01862b7859f000e0254483888b125a429c4c340418012001c36286c3025d002605681cf0ae6001c043806f0006001429b8041015a02c421683ab06ee156c69280610ade00242798121093e03940ae8ab103e603e40b7821901ed03e60378041000a018404380ad0012000c29b80b10ab60ddc279815d03e6349424f8ab101ca04842b98007085a0eac2b7836102aa1ab45d986771da2387c4d8841b052a1332004c573000e000c29b80b1085a0eac692800902d22b3c37c80e50bf20c841918bb30286090c05dc41b1f6902b6020806100de001429b8003000e02b4125842d017601c40908d988177001429b8041017613fc0b440bb80de016c04380050a6e02b41258377017601840aa84f3093e057407c86c305b619dc0d0824881f300140568537010e01bc125837700c213cc07280b9085e10b42b786ad043229c42cd81d0815b00f40438061008201bc0028537000615bc00385730ab6128425c84bb097a0d8c1bb813d021204840ae848b03e602b4038833b042e005401782af0836052c0b7871501de17e430b8581027203e446688db116622fc4688655119104e63ab92b52422216c09c88eb120211e447b414b833201bc02081f300c213cc043817d0ae61ab42fe85211e0e06dc5d98fa320123ffc7eb8fe31f8e3fdc1be8c14815b04f400284b9000615bc1b1808717c602b209ec005097a12ec2ad8087008201bc29b856f0ae600240b48acf0bfa0c8c19280c508e20e3a043c04100c22a5c03780050a6e000c00385730852092c0588087001205a4567848509120c8436981451286102c0bb8070810f001429b806f008210a4125806109ea052a030c04100de001429b80030ade001c043810900c210a41258a85097212ec25e84490162053c09e8489018a310419d92cd04361e5c2cd865705c20e520a7c003000a14dc037804100c210a4058824b0ae60174272814b89122bea09ec003000a14dc037804100c210a405880b7027a092c25e802f097612e4043856f000e04b416882a90512140209ec003000a14dc037804100c210a4058824b0972021c22484bb094215bc54280070ae6)))) (q (q (ReplayFast.packedGroup 6 0x4ec15380eb1a02269c486899b12b6224c0b682ed0a4e07e420b8d6d0ee64a9c39980a5038e34ac67d82510f4904ee003809b1e1e05240848127027605a4075413b933a269c486813b12b505a616a8d00821b03bc02f8be30212001c004809b00361a94086812f098e0ddc06e81a702d23c3a0d3c9810422260a0b4c377177a05f479a81490c3e05a40d38d9b237e3c720d3cbbd0312180a0b4c91112be270c4de813b8a4e0ae45aa410d8012017c0778109054e043413581a102d2069c09d4169800e002404d80ef1e1e04340d080ef00be001c004809b003605244ac890b1316260410c8995247e0afc293871d051e2b1c45e4149823208e479a413b8012006c4bf89a7121a266c4ad89b502da0bb429381f90e3a35b43b992a70f261e9416389b703be1b142ee89b8821b03bc02f8109000e002404d801b02fa2f6c154821b043e043409d8f351e1e08e44d989a713362814498413b92b2242c4c5898112fe24b44c9816d05da149c13682bf23aa4a9c0ab410d9e22046491f897e81df017c5f180070012026c077837701b903be004804d01de088c09d40ef80120134058805f000e026c00d80ef1216262c4c182ed02d208640a4810d04d609b45ed80aa8433006c4ac81f704020814154892d132631040db8d6282d3262c5f183dd07b60ddc86d414992b20afc09dc08f01550436004890b0a4e05b400286a51b9a266450886c50d9a19b44cb8991132a261438d8505082612c43d740ef8012013402f801b069a0bac077810d121207e409d82e7120d04ee00d8009121202c400286a504360aa413581a1051e0a2449288b501561c740b884b5057e1e9464b8873246605244948a110d8a196c2b28926821b0d34004804d0162017c003809b003615bc0be807d12d6043409d82a9034205a4105859b037905a62b7817d128a16740c486c9216504ee1a680b102fa086c3818945015606240bf9048821b15bc2178c41043e185415481a1036e1682077c10d1225017e004805f01de02c42178164821b01f44ed40ef800e002404d8f27000e002404d8067819e3c0a02fc05f000e002404d801b01de04ec110810d00ce05a410c898b1386088c69589a703120a244a24221800e002404d8f26821b017c077813b000e002404d801b00ce05a410c891b1386088c78189a7021a091416a88f484332c4c10c8923148e25d44e6899302da149c1768273057207e458842198bb62604108c223011e25fa0b4c9e51306176c4ed413b800e002404d800503424ae45d9816881df017c00480050ade02c409d80ef034212ec95c86a30616167c10d824881df002400d805f016204ec077856f0b3605f410581bc81df15bc2cd804d02aa03bc05581a79a0203aa09dc00500be067c00480b106ee001c04d801b0ade15cc190832d065604ec16b82d50dae1b4c1f6859b0ae205540d3842d12ae12f45cf41a78006001c2b983ab00e203749dd834d12b2262c1ee92b282770cac196800500be0024058804d003615bc05581a7097604ec351859f0417009c07541a786560cb42b7859b0ae20554077419f800a15cc2958d3281df03bc09ec34d21f103be4c1923f0446419202fc0070012026c00d80050ade017c077813d033e2ecc17e86c507da0aac196832b0b3615c40aa8f31069a343a0bbc003000e01c404d8176833f001c04d8003178e01c469281778162011474780cf1d1104f6077805f0012006c00285530a6a03e416882ab064604f424d869e827b2ecc09b8677178e001c04d800300e23494058804502e503be077938d01f103be02f8009000a04c4216842b17660bf41f682ab227e04f4196832b0ae1017e0038009013600142b9805f01de0ebc0858957085a02c40b4d3c11e1503be02f8377000e002404d800501ba019c02680b1085a03bc09fc0f90263092c085c4bd01d503be003809b06ee037403382d105560c8c5ed8225015725fc4d3807d1219019e0678f0a80bf0ddc0038009013615cc1d580dd00be1bc40038009013615cc1d5837701ba017c155832305fa006c00280f90da213e45e380030ade001c0388ed101d6125c022879b265634942cf815521f1017e00d8009000615bc003832d06560b4416780711da201140618d25017e156c07580270b3e200c35181a72775013648889c300fa260200dc0090036000c026802f00ce05bc1c7401b839e006c02d805f009a02e403380ef0156002400280070ae612f479e824b0a6614ac29a80f9026204a478385f91766055482040ef800a068425d8bcd0d65019e0e7801b009a02e402f856f00b600142b980670b3612ec125852b0a6a3be436c4067839e006c02680b9042e019c30940dd957604644c54067839e006c02680ab00ce15bc00280b91e0e03e412584bb0b4206dc25e805b097204ac20d865700be03bc2508581002a00f400484ff1e0a3be429082b50bce03744d3890d134626dc293875481bb000c2b78361021603747c48fbd04723f62085c8c911e2042c4f940dd973204fc3b08765254e48cc06e891d131a286c4ee807d0a4e04342a540dd8696067a033c17d03de17ac098404d80ce41dc02681d080cf073c00d8067102e04c405780050ade03742cf85a11e0e12ec07c824a81bb019c0b481cf0036019c40b8131015e000c02f856f06c2016c002857302ee238c49e894104161b3c29a824b0972) (q (ReplayFast.packedGroup 6 0x1c148d580ea8263002401480fb02de00fc0028009005204c407d80ef042212ec0758c1102b10846003857304960a7c10882af82fa0aba14fc3ef053e053a07dc131005200fc004800502fa001c2b984bd051e03ec53b814f01de47642fb82af85f2467a077c0050ae614cc05380ef024503ee014803f0036002400285350e161c1407d824a826300140988219097a15cc369800900520a7407582a799920c84378429d800a12ec608803e843315cc36c819f005200fc004817d04960864190832d06560a6c4be81ba826300240cf8029007e006c002870b0e0a332407d81308533023c14c8fa881f7000c00385730536182c107821b0bf201a421280fa85373324527829582fa146c0dd4029811e00a213ec71b0e3a2942139c6c5127109ae09f82519232286459f814c827f094409f81570ee61dd43f2887d0e02289c1f08a4484a3246c490850307c20e4c27087e2827f05b418982f505da289c5298a4513a610443838285096a237a06fc63722a500a600480050052037c19682510de204fa12ac5330a6a17d2128c0df06660c94014803f0012156c08ac1771aa5037e01f800501be12f408a83210656029c125810702ef000c01682270166142208ac00501be12f401f857302ee09243858251049614cc08a4251807e1c2c2b9821905f208462fb84270bf905de01480df007e001425e919d0012000c2b780070ae61a94191826b0342040458c82110496127c0bb846d0de2110c1b086d7078a21541554177800e1bdc01f85d5003600242249377028a0aac10c86c304a20954217842b0bd205da12ac0030ade0d8c2d084a90b8e103c0be8007162605545e180e1100601c443492ad2066181468b8ba716d620fc15c829b25ed09462b785a10006001c213842508520554232804500e23cec75a42118ade16848ce85d502fa15cc2998535092217f423482a503d624d4483895112aa01d4177866112c9048e0048005000e14ac12a4115833e03be17c85fc81bf00a410840a781f20b440cf405f85ba048a014c03f0baa002400280030ade15cc35286b50b4203bc05383210e160bfc17b85f70bfa1b642138d4d01ce017c017814526ee00a2053c0050d6a000c2b780e7005e037c25c846d08d20d84248824b085a10ac05340df80060014073802f007e03bc2b786b50b42093c237817d06c604544988951116e251c6ea80df0c6a44847d28fe5073e3f6208ac00501ce03bc0be8869054a106c9bb8dd7028a048c195811481df12248ce405f800615bc1b1802f0b4205f420d8869224224c449e890712aa48d44a388e31ba63cec1c38a9302da14a40a6850d15dd00fe00d8005000615bc0be8573007e1ad402f8af301de0c8c1998283050a094413981230da200bc6a6841b0b4221a430a880284e703bc19586f084df269c2ee897e84ab36ac0cf425181de0cac378800901de0ccc0be832303da044c002803f0d6a0a0c14e828523d6156c1958af300be006c00180070ae6048c3698bdf055602fc2e684690836213443482c481df001401f8af300be05f40778325065a09a4073848b092e1bc409184690836088612a8fb0843315cc62840ef81de15cc01f824905ee3142077c03f00be001435a800902fa001c2b9832104d2126c073848b092e092c07782d105ba1b6409384f908d2106c10c83ab0852109c13740ef82fa00fc1908269000a126c245824b092e039c02f86b50ae6048c36886d3054e11a427c841b01de0866216842b04dd03be0be803f04d2001424d848b0496125c073805f0d6a001c2b983ab083210a4137405f800a05f42b9870305021fec55982450ce60b5c369403f80be001401f85330006006c00380ef00da10a412584bd0423002407541a7803a272a07fc23f1571017e002801b007e03bc02f81a7155e0114001856f06c214cc04780fb17ba106c25e824b03be03fc101cbbb1345077e4658c37047e3aca0d3c05f000a00fc0778533003600240988429084e044c0228ed100c205a64ac8147932604ee2e4898880c30d34746405f81de001401f800902fa001c030805f0d2606f408680950276168c92192b9064a0cb4378812282770014299856f065606840a3859b1842109c204410d82fa083c0dc832303d9017e030817d0ae604ec0da805f000a0184001803f0ade03bc0868429084e04ec2ad8d230012001c04a8005093a07d461081428293242403b888e827701840018005007e15bc086842900560a3c0be8dfd03750436299824b097612f4015821b155e11c42b8832b17d50186002803f0a66000c030802d005e10a49584061800a00fc299856f0276018425d86a30496109c2cf4061807e0524077801b001215bc00385a11bfa05a404a810d05ba1ffc9aa815500c20d34798410d81de001401f8533003600240a38c21021905a60be857300bf017c0f6414988523d3a09dc0ef000a00fc299801b001205f41918333065606840f6814718422afc086c56f0b42001c04a8409084e055403086f11e620d343ff40ef8012001401f8533084a04c201fc0090ae600fc21a805f86421bc4561403f80360024003809b00be0424077810d02762564485898b130222440b682ed0a4e105c10181570ee64a9c39980a5007e23a4075816912fe0afc13687a51a1a33fc11c8cf882770434077805f0212001c004809b00361a9408c8f0f0292) (ReplayFast.packedGroup 6 0x1b40a485f709a20d8495986f31a560dcc3e2884f027e050e6548e42827f000c2b7836103aa171c149815521fa0964312866a827715cc2fc842f0161017e29985350bf90136087834d007e006c0048003000e0134125805f08521094036814901c30724768405f9a56043c1a681d70ade02c4104842f033a167c87c404d9a56043c1a681d7003600240028533033e08240c4819b009a393402f890900fa25aa02fc0b103923b440bf80ab016e2aca01fc01b0012001423780070ae600fc02f81d701c21554299852b0a6a026c3918c5319c62ecc799837721ce43841ec8a2112d617248e740e180be075c01f8009000e092c089811901c21bdc44f80070dee04641a680d321e1043e1a6905881c3002402f81d70496044c00d803f000615bc00380e108521094036836101f605241a68ed10392416207dcf0f01f601840e48967076e0eec7a340fb9eb62dc476840e181f6002402f81d70496044c014801b007e0ddc08780e10b9204340eb80b100fa10b448c40e18012006c014803f00be092c07d810f03ae038409d80b081c3002400d8029007e017c12580fb021e038409dc42d103d038601f800900be075c125811312360bc41bb80050052006c07d846f021e04ec0ff85ff0232103c21888a101c20f3401e80a50e8e1d3c953883d027e050c0ff85ff03ae15bc2c0859b0222181433e85d9099e46820a1c9f10cc63cc42c18a23092e369209fc17d093e0444331815103760424188413b86ee07fc38f85ff03ae092c08980030ade05f41b08363249610b46e380b10222345c0de8663021a005401581bb1236228453480e70f2e0bc439989c3134e09b415f8752821f0ddc0eb81131212258c4b5807d0bb63d6c7a9810f085a223c0988f4b24963d740668a0a82630dfc1be8116821f000c2b7836112ce0ecc7a540fb8012017c0eb824b0226006c01f80030ade001c07d8131021e109c217836106ee02c40368f0f0276259c304806116e23cb209dc10d140e0a2c450410f83ae044c001856f000e248c4ba8a13021e10a41b0806d051622aa087ca2100fa043a098c1d7022629f4215842d0262288207dc0290036092c02f803f001200142b7817d000e15cc37b872300ee10ac546842d077e248c5108377093e196c0888d730cc629340dd866d04ad01de0eb8113000615bc0038573075610a4213836100da248c4ba88ab142601dc02180610c11017e014801b00120014003857300be03ec37b872309d2092c09d831d132504ee00385730e46256409f898b151a04ea09fc5ff0496242c001817d000e15cc1e883ab085a0ddc44880b1093e04440de8015005629a4073874713024a9c1ea40fb8012017c485801b12b200fc00286a501f6155428a85330a6a262c4cc82f519c6264c5d98205082a1c0443d8733153e18142c0813b02fa06f400a80a70aaa0f2c01e80a91122086c02e81bb0646048a07dc01b00be256401f8009049603ec216842f028d03ee08980fb14fa262c098c0b1021f0ddc086cf2b1e660f5c79640fb91222564001856f000e01b44c483610515017e01f81990052006c004800508de000c2b7817d000e15cc0f7820f021a07b41908323060e0be456181bb033e1b6412580a10166025c1e8935519662a342cd806d25c2387c5f5804501f6062c695403f83320024002817d000e15cc01f805f07a214cc108824b0da60a7c2148427084a17dc0eb820f233606ec001801b000e01b401486e9000a11bc2b7817d233a166c08892e11c3e127c9bb8beb008a03ec0c58e9b01923aaa07dd2b320663a8202fc03f0baa002400280070ae61a942fe85f5041e0ba402f824b0a2a14ac0cf80a701de0abc17c82ab04922a9c03a814f021206dc09f8d9d00ba094202fc5730bea17f40be8007053e300c8cd8476807f002400285350e161c148d5824b007e298c5278516807f001429a824b02fa15cc01f85f91c5a10bc3318476807f002400285350496044c00d870523561c2c00180070bce10a421283eb00da3184075828f007e092402f80450b9a03ec74e80c9175903ee4af8959029205ca02fc029059e050c279808c807f000c00d800700da0cb45f5832d001246ac075801b000e001401486a50b9a0aac022832d051e000c003806d0ade090c08381b50d66195c22182a3175a043c37f88e1023623ba014c01b000a000c2b780070ae600fc01480fb011e05bc02f82190a6a1c140a2824b0666086c10e813100d217e421283e7008a0d840ef82028433017c0b78029007e00240028573043217f4299821080bf05bc014803f0012083c02f8145043203bc108414582de00a401f8009000a14d438587050535017e014820f02de00fc004800500be051414a82a70a6a1c2c14dc29b04950a9e014805f02de00fc00482c2852b05bc014803f0e0a086415481a105062c6202fc16f005200fc00d832b014e017c382813082df00a401f8009000a12f40b78294853b05b40b888b4852b001425e800901d60a7401485730506056415386d281f703ec14a805f05810b0e10c82110de203e202fc32100bd0b06378829501f615cc36887b10da50a56014803f00121c148d58a4f000a00fc3828029235614d407d801b0012042c09840df81be454c31889b48263000c003857304960a54305832d041e086c2fc842500da2faa07dc029007e002407d813102df))) (q (ReplayFast.packedGroup 6 0x12e4328801b0942156c316860f162605540468907125624f44a888b7129e0bc40fc827f0d12107c42e80a325ee4fbc15c8272811b001c01f855b0aa6017c20186f7000a12ec2b785a10036183c0aa8003097a00bc69484c9011a258c0d388ba811b07ec002803f0976055400184bd0aa600bc2b785a10ab634a40468ae300f232a2046c005007e12ec5898009097a0a74014856f09721944250862d122e27f44ff88c905e2176413f86891406217436292f70572275a03cc17d15c60b24705405f8052001401f84bb0ade12e432886e90cae000c25e80090ae6017c03c8075011a029c2d0802f188203bc2fc820c81df15bc2d08995117a26142e5892c814f02340028009007e00a425d856f0972195c32886e900be156c0be85730512086c0dd82490b36338c38585fc811b001401f8009005212ec2b784b90cae1944374805f00f201d48cd8327021501e60028009007e00a425d856f0972195c32886e900be156c25e857300f2166c2d08d31043a338c124870b0bfa355c08540798462000c03c802f05120e3a03cc17d000e06f403c809b03ae2a8c0aa90571a5635a4725407982fa06f4620811280bf000c25e84bb02fa001c04b802b054206f40ea8041009b02c46f94041a336090a01fc01b0012001423780030ade001c020808d009a00fc02f842f00da0ddc1b0806f80f24acc2b980070756029c0e4806f20a501e6484896b00f2223a053c573000e0eac9598bbb1d960f64503405f809a02340208075001200142b9824b033e029402f8165016102960be8138807f0134046804100ea00fc0148009000a15bc0be80070ae610ac4ab824b0e4614d407c819f078e384c0528c41027202c2052d33f0c861682026c08d008201d4026803f001200140be85730d4a0294125853504aa07bc496890b13262ecc4cc814d10f62a7c8cc8984814b05f40468555014e2ac40208075001204ec8cd85730bea1c2c134803f022902360208075009a00fc00d800508de05f4299824b084e109405280030ade10941b084270b3e10a4016800700da0fac1f3808d1256258c4b3836515c502362b7859f000600b4003806d25661a3c6958d6b20a63ac4037c5ab16110106026803f003600140018007008214cc1258429084a01b403783e707de04fa037c56f084e167c0018429005a05f404681ef125a264c4c2858700dd0236001856f084a0d84213859f085200b41f483fd011a24ac4b184ad111d0236001856f06c2167c016800700da1a3c046828b25090236001856f06c215cc4f784ad113901060048005000e010404680a70a6a067c077809b05f210d2077c17d03de0512053c04d007e006c00480030ade05f4003824b014e10b4016859f012e02b40f7892c814f15bc00380a70136025c0508435016602bc2cf830701de24ac23e808681df15cc00383ab106615bc2cf800306c203bc4a08a131432175c04340ef8ade167c15d85c9177627f41dd8ae2814f05f4052c1ef02d10236020804d00360024001856f02fa001c2b9808d049610bc215809706c20eac0f78076811b01040268009000a001c2b985550a2a14ac29a819f014e1c8c9eb86131216026c4c58999064a07dc10f82f505562244084841702ae1dcc39980a5007a0f2c09f4041801200140be80070ae60104046842b0496255c29a819f01de017c39182f91a5a084c0a781ea811b01041d8803f00520024002846f0ade001c2b98255156217d4125870b085a0ddc0bb859f029e127c0a8924b02aa37e47a886691e9101062ea803f0036002400280030ade001c2b9812303c6053c0a38255156217d4125840f014202cc05783610b3e127c0a4815102de1b0c020808d12ce246450789d902362daa0b7c029000a15bc2b992dd0dad05460d086b2811b15bc2cf85d50052006c0048573011a1b5c22481a10c9a2c4c5e185c9121225ac4b1897312ee05b429384b10e0d052600d80090d8a1b3425b856f0b3e000c1b0857312ce25045038a13123227bc5078a172566345c38f91990a4e2b8c282883d06f620320a3c0070012048c04d81e9029e078c2ea80050d4a10bc2f4824b0a2a14ac0cf80a70556092408481a104d5048e002817d0ae6048c125819f04aa017c09cc2f91591048e00d8573000e0eac00181390bea17e438581f3024504e62b980070756000c217812380da04fa086c17d1256258c0378235155901de001800700da25644c4828b1121013600d8009000a000c003857303ae013403b809b021a017c2fc824b085e10ac03683ab027d0436003800903ae01dc04d804d007e00142b9810d049614ac29a80f90e4604e4091814597663cca091c0a70006001c309832517c22fac09141398052001c00481d701360f1c001856f06c6190c2d08e1302270554798410d800e00240eb807701360134787803f0036000c2b78555022610ac216859f06ee00b4056892b128a253c0e4810d0bb62f247494113800615bc0038573075604fc03680b9085e0d840df8f3280ef01340eb803f0036002400280030ade001c299824b022610a4213842500da167c1b0814502323cc407d81550dee01dc1f2849f0cda2f6409c93ee828b000c21284290036001c036800902260f9c09fcf0f1e5a2dc4746404d83ae00fc00d8009000a11bc001856f000e15cc026805f049604ec1e883eb0852109c212802d252a) (q (ReplayFast.packedGroup 6 0x130422783630cae0a941208930814f154c23c8005000e02246ed83fb1b3e13dc6ec812e81170694232821502aa15bc2cd81a508f200140018573051e0224367808b238212a40178ddb01d611bc6e4824f09624fbc3e580791d06029c74044b1810e39f48ae84df22dd12a60aa856f0b36040c6cf84c1089e0a9432b894727de30aa147c1a50aa6156c2b9828f097a040c1bc88170bee102a147c1a5042a04142b7859b0aa6156c0be8573071e2e7c40b83250bee09a4205848901e104162ad8333020a2e7a10ac56f0b3606942a9855b08f20014001817d0ae606f40818b0d00560e3c8f9828301d603c40ad848b08162a3c2fb41a588f20014001856f034a05740af824b084e109421483610562039407183791b1e19e41ce84af051e15bc23c81a502be092c213859b08520ac4001842506c203941bc80e30cf205740028d8f073a12bc8b6817d095206ec10a80451da912be2b7859b000605f40aa802d210642d48af91711d02066c26f42b18ade166c001802b0626055425541a588f2000c00381a506660cac191847d024e04bc12582b1085218e45f541a588f2000c2b78007034a11f4093824b084e10a42cd84a9005a041c001802d02aa15bc2cd84ab83aa392a254c17d0b4606ec1c7832d22da2faa0d2c0050ade05f425485330496109c21284290b3612ac07581a5037612b6192832d0559069600181a4895715bc2cd80050006039c17b802b055a0c4c16782cd163a05540ea80451bd512a60028003000e03cc17b8159055a19d416782cd05a2370c29c8425085201ac3f844a3850212660958242891b0014243c2cb0559120606f91530c6628ba23fcfb7218a08dc82d43ed90ea0fb223ec479000e14b429d812e8033261445e8019112111ee2f3870e87fb12041fe4323800a0c8c19582ac88f30f7c23ac0cf08e30f7c235c0cb1edd1196245867487c7081c07881050f3504ae16b812a84df09bc4dc43698a3e0da41f187f308fd113e2608d4a884705f4993441f800e026c17f8434883b0554725418da3fa063220cc48b04d101060be8a590081105e11b8f6e87d70fac2ee83e6872b05f41ca8f5a801305f42b981ef0012470a20ac0ed0ac203aa208c17d0ae607bc52c919b1aae17d2204cbb3016237ea200c0cb07bd0ffe8d389c287ef15bc2cd800302fa00ac0de815503aa39721f6c7b904950fae51e836914050d2e4c4898d069626121f3c98b131e0da44c243e593b6289c3558a2487c3001437543dfa0320f560648fa887a715cc2fe80dc879b40bc0648fcc879719d462c867a879338ec73c819d1c490e9e24e80f2873f218c271844885fb0bf438942038b6a0e9c1f38202840b0fa410243959e5a07748454393a11a077479743878922059c6af437b8aa611a21b5c5b507560eb41f382be86cb001458f4287891a0a1c4878be706e90d5e6dc80f2839b1cdc0e6433b843610b402c8023018d0c7637a860123050c5e8f18b4e862b072411f8bd2862705f40de431186ba10941bb430ba71e28449b242f1a30e18048c042ef8af607b2176ccbd06c10bae01c8b8285cf158454780ea85c718bc24b874c85b7339459a42138fb6084a169cb3b07ba4fea155c93b15120aac0d190a283ff18ac0ff42c983923b32162d0f70dba43ca161c5a921ed0b0638881eb0bf90afe271824a85773f4c0659110857308fc3d642af819a40c2155c19b15110aa615190be854f3a340e48f0e8547033c810429f9ffa032c89d4117822e174214ed0011ff10a6e13f925c853311cc43042958b5616a465a428b893238aa139c17325e24c72138c46f108d09b639387de84d711349454257800200ba12ac44b068e15e48f28ca503be1a2c2f2859a84a300ec37b4235a6c205ac23784c718a908660029216841b003410642138f7a170202bc92f125a002a025c8b71522015c0254211806e026a106c345253508262b5938e840b0fe4125403380661bb2101c3f7049507fe30e8627229507ee046802c83f31de460f41f78b4233a42cd41ed99ce166a0f4cd111e51078e1d991b3089a24ca0efc68b194a19e418186e0836f08e40b941a783ba20c20cfcd5501e5062613380f282ff0df45bf92d882e7068c0c1416f895e121a0b4c52f0b25059600892ca82af186457a415188d60a6206ec1f501b9053617a8964829316bc8e94147a21a395a09fc5551b79037e22680de827716b44694139882e2b4a091c34519c1046e312876a822b18ac3f641138022345207cc3ff06ed03be1688c4a814f188465840a38d1615e432882d7194d02360e782152705020625d824a80bf08dc78b403f83924d0a014c42d07960f1c02c836280130c1417f80ea800b05f42b78003000a11bc014803f097212ec25e865700be0f4400481d7237a1e5c6cb87cd0be617ac0f5828923e634c4140867702aa0ffc01781d51d0238f472e941d1ce100260148005007e12ec2b784b90ca21ba432b84bd0012090c4c288bd00060a24698802f125a020400e8e4a801300a4002803f097615bc25c86510dd2195c00482890485006e138827f139d0026002803f0912001401f84bb0ade168425e855b0012006c046861701d60ccc1928005007e12ec0be8c1104d10236002803f097615bc01484b90cae12f4004817d0ae617dc268870b01d60a04134401b800a00fc25d856f0b42002425e829d0052) (ReplayFast.packedGroup 6 0xeac1d88a5f049e11342b7817d065a29642fc86170b4206640d241fda09a071e0658f84834b34ac613835282df01140b4801b014e092c00287110ade122c2f784990cae1baa095c4bd01c619e208cc00502d207ec23c8007023230340964119825605a400d80a7000a046427b412b808a05a400d80a704960014388810b0dd5046609582d7000a00740b4801b014e1c4c1f9804504961c442b7848b0dd6195c2318fab219642e436f904e8217120c6cf845f098904160028c0c814f14f429781c680370114053867703fa042c29b8105003a092c23c84bd02b600248ca801d0ae617f40d2811900360964695401b803a00144e188c1139e274c4e289bf0826006c38e852502de303447641fd820a111c053810b008a007423c80050ade057c078824b089e1e7c32b82dd0dd90416053810b08f2085c0af82bc814f042c0b4804508f20014001821506560a0c142828103fa1bb410b815f02b6092c250845f005e04140ea80a6842f14dc693421582fa09a4074867483fb00142b7832b0502195c376410b82d207ec0228479000a15bc0be8007024e0b743768215049607f4693865702160a0420c410b821607f210ac169038e011429581fd8cea108c07941fb800a41aa0e3c479000a001c094812f05ba0ab20d2c999132a19844c04169800a0c84377415188f2057c002817d000e0ab41348949025d04ae00286ee808b001402286ee81eb0224045c0cb1dfd022600e80ab20b208dc7da405f80be3bfa036c01d08f2001c2b98cfc80d716ec7a5405d883e03aa027c01d08f2001c0b18096808b0f8423c817d000e0b741688127025a14c456b401d800a01ac044801d008a092c07a86ea808b022c02e800300d6013c00e8e1f034200140be8425085201b401580450dd61bbc321832d083606e40ea8ddc81eb3514027401d803a022e035808900ba013c0d0847902fa15cc0e784ff00da092c25d83791bb603b4078840b14b61e3c3378691187217da036c06b0006001c2129154803b01b4035808900ba013c0d084790212092c25084bb097e0de407680f107da1e3c348868d071e0c4c170808f133e22fc4ad89b711d626a4498841b04f60074163850b179501b623c8003084e109421480f480d701b40358533009e12ec1258425084e04ac23c406d80ba000c0358533009e12ec125842900561094213856f1b920684002800717d6090c03681d10b3e1a84351849708ce2af2035c05d009e068423c80070ae60de407680f102be04843c7844b00d62e3c1258691097e1a34045838f048a0c4c119408b800615bc027847900ba03b40af8121000e15cc0358b8f049612fc1b181a101e21e3c34686910896376c1bc832d02820b54545802b05c20b7a035c04f0342017423c80ed01e21e3c337815f1bb60de420281f5084e191202ec00700ba039423c808b0252049c02784c301de000c003853304961094214806b084e02a2045c04f09860174299824b084a109c23c808b0257050416c82dd0fe1022e02784c300ba14cc1258429084a0684001800717d601b40fd810680f315cc2fb838506fe45bc03c93ee80c315cc2fb856f0b3e24f43e5808680bb013c2618061049611f402e82cf011101860458479000a000c0038427084a10a40168061181a023407ad2570fe1010e449895b0086268a030c08b0006001c212842900d600b4213804f08f200140be8573039e011405486ef06420cb41688dbf024e04b40ad816914b217dc76880610eb220d44c940a9839e1fc2045c55d009d022623c800702be14b4094405d88f200140af847d01e60bdc156404f834a013c25e83790115013e02e80a9043e06942ad8003009e00bc07a81a5009e2c34001802f00ba02a410f8479000a15bc044815d02b614e41248afb187a050408981c701e22dec25c812b0836195c0a840df81be12044d441c781d219d410340898006013c0178199034a2c341e8856f01da03ac2378dc90972122c242824f19920c8412186571a560b7c0c683b8809f02a402e81a508f2310404491c11bb603ac25c848501fe128c02740ff8506168a054c1a5000a000c2b7817d01fe372425e84b9090a00ac05481bd0b4634c419586570dda0b7c240847e8153069407f848b000a121402e855308f6000c25e802b091212e42b78dc9094205f42d081d50e56013c09580a90792034c90340a983aa15bc2d08003005624f44a888b7111624b44aa9235180a0a6c21081fd05e61d6c2b18733015200f40e38af91255013e2b7804e81ff01740d285530ab611e42b783790116376c07680f10816179c33a82070f1e16845a440a78ade16844e58e411c36029c0ce8d2a814f252c4a888b71262255406582390cbe09e2045c1a507a2000c2b7817d0206367c260844f1a7e0d8c32b85a1054a25444a38931176a35941dc86351baa03fc79d826d1fb101760d280030ade166c10a815500ba00b40458379014e367c260844f06c6195c152894712623cec5da40a780ba0ac2045c003042a017401681550ade166c0d284bd090a0fdc0ea84a680bb0694002808b00ba12f424582e680bb022c0d28553000a01745548a8f01e501761bc8005042a06942ad84790006001c33c8c6304ca029c57d8241005e2e7c07680c1065a085c156828f18120174096428f88f2000c0038573075a048403842418ade166c00181031b3e))))) (q (q (q (ReplayFast.packedGroup 6 0x1b4017852b0a6e001423c8007025e091c00e85730a6a17f41bb80dd064604a41678243009a15bc06280c30f36059424d84910c262fc45d980891e2e11e401484bd049614dc003852b025e0c8c09482cf048600742b98535000a091c2fe802f003615bc32c92c515d2037c1378f62805f00a400e8479000a001c01784bd049614dc29582110083091c097402f8052006c00e8479000e020401781a10986092c28a804502c6013c09782110f3614bc8c5801d08f2084402d80750cb619ec20f83270baa0ad416a80690e3602940538041122e280c4eb86ab029900be0408029003a11e4003802f0cf219d4142927102b64634265852f024e0c9c125814102060302017c01d08f2001c06d802f02c2026a017c0db05fe00ba06dc029005e0a143c784228103020406d80ec81030204014801d08f20014003809b02c6092c07f812b151d03fe19184790cea056461640ed809a007417c81cb0869036e040804d064600741ba8029003611e4002856f185a056c8c6918b09962acc12386750f36194c29785e90b3e092c6cf84c1020602b615281048103013419180750052006c00e847902120014261824b0a2a04840b182e904220be421a85e90e720ab42ea82b5059a00bc0ac865b00d21c6c05280a70082267c48b8a03127a02044b140a7803a11e40848a271236269c4a2808112d5029623c8109123e28f44d68971129602060b6815305ea09d4100933a80d300745128a01147601062528368805f30b423c402988f20104085802f05d200a4090824b0976376a014c0410342042c0268479000e00a425d8081049614dc094824d23c100a6014810b05f603b2014c10b009a000c0be8041034200bc0dc802b018600742b98479000a15bc00382ad0f2a0b3c03880ed024a0ebc1e38029014e057c231404d800a12b2017c10b01b6010400d804d049612ec25f80ed000600bc23c8005023e04945e28168809b042c02081a10232042c020801d08f20014096804d042204e4123404d825a000c017810b003a01a40528c4103aa0132034c041034204b407f806d0aa6000c017810b00360074002856f000e167c38686a3015a0ab4246832d059e0b3432c80c500d22d7c6c340ad800600bc085801d064a0bdc06280ad061d048600e8479000a001c2b98163012e084417c8247086a14bc367411982b24782085c11908f2001c085812f00820684001815f049612ec015838f005e1a441f1411988f2001c085812f01b60104001817d024206f40af824b097612fc34a922308960462090c479000e042c097875f0216010425d844b003a0ddc25f855308f2001c09781a1000a15cc93880f1118e1e3c208868d0d2217f4047810505c209bc043410b81b601040d0801b003a11e40408143024214c412584bf02161e7c3c7868d0d22023c1c7831302d315bc0be8659083605a40828fa503363e520b4c56f0cb2106c7064143808204e607680818a56020206dc04101b618b4053412d82be11e207fc48f08f1036e06d8041021603fc7d8862d011e006c4db89a908a21b7400280030ade0d8c7ee40ff81b63e1411c8fa881b718b4020808f014e036c46880d71351036e020862d014e042c04780db08ae115415c804101fe042e23c844909ce020422340ff8082479c00e80030ade12ec1bb83631a5e453a06dc62d011e0104053841b0342007423c80030ade05f400385730d6a0dd422380ed02b61e3c090815f0cde0ebc125800907a61a442fe823b06c634bc1c7831304de26a449882ab17ea45aa053c1a1097e029c1258f8708d1029e23c84bf0496139c23440418216029c00d856f01d204b412f80410ca2111c24c80df053a40ec81b4041800a029c085830108f2057c074812d0cea1c4c12f865b0496128400e837502b6006c13e857301b6023c0208d710c5a118c2fc80ff002a345c1c785810286116446a88cf1192237409c88b2828709f400e8a23120228e44ff8a510273147c289873081ff03fc1508c4103aa050a06dc10b025a097c32d8479014e057c12584a1003a03a41ba815b0602006c001856f02fa194c17280db14b207cc6ab8799005607540aa8dd502d1036e00e810b014e03a41ba801b0ade194c1728005060211e40af812d0cea1c4c12584a102b6000c2b985f901b600bc0828c4104f64a5c92e8dd50eb6269c4bf88930e6604e206dc01d0216029c0748375003615bc32982e5025a097c32d847902be092c250815b06020424001817d01fe137410e8477002a00ac2c080c3007a05040b483b904ee480492e80db0ec6498a0b4c01d1a5e269c4da899f04fe104c642412d88f2029c08580e902b6006c00e8005000615bc2b98a8f040e1e3c0048333050217f432985a1005e041430a8bb3010d042e053801b003a11e4002856f000e15cc0af815b01e2092c25c848b09121944547808f0012037c0968121075e0f4c0859106825b15bc328808f01be106c7db405b85b2016c5e740a788f20014003812d025204bc16780a6825b006c001856f01da14ac6a683630496194404780df090a0466047847f05bd042e695808f04b211fc4cd4105811e00741ba893124520ee2060c01d08f203049e48210814f0ab417b80ea808b11e40038d1c803700143778005000e00742b981690036029c0fd8479020a04b4022824b0e221c4c08c812702de056c1f0810b09ee) (q (ReplayFast.packedGroup 6 0x1c387871305fa099409780f3092e13da027c007003a15cc1d5801b086202cc013804f0bea17e41838176809f15bc2cf801d02fa017c0f4804f144227c44a28587027a3cc2027c05f0ade167c00e8377009e01a449e890706fa01f4795406982fa00741bb8069122e060403e8f21033a3c3a034c37d0b0e3cac03e892280bf05f40f7856f0b3e00741bb898b132626144968587009f1ea4027917707b245ba027c3dd07b64592022c007003a15cc1d5801b08f2000c2b7817d044e10bc1b08477012e181c0f7808d0162495c0404041805e006c2ad8555003a11e400280070ae6017c020842b0756011424b84f700e90116003801d0ae6006c21583ab00d210bc04b856f00060d841bb80e708de155423c800502fa013c303860b23b20b0427f925700de00741bb8044809f001c00e85730756025c2b7800306c20ddc237800502fa07bc06e8ccf01623c3c0358007003a15cc1d5837702fa07bc06e856f00060d8409b804f13160d2c6cd82591e99013e00e837702fa0e547958df3009e07a2034c01b0aaa0014a05801b0ab611e40038074808300bc00d8479000e022402083bf078a01b442a4041808205f403481ef005e007400d8089085a02c42ad83770aaa11e40038079025e01b45e481cf054e25644b1888f12ea06fc795813103d101e60be81ef0036155400e80050ade013417e845b1766167c0308dfb00f23d2a044c02f0036156c00e8479000e15cc1d5806d00eb04bc191810680db01040be806903de006c02f80e708de00bc2aa801d000a000c2b784f724da110c24b80dd06c6333c5d9806d01623c3c035cf211bf63d4c0358f6480db00742b780b503420a4c3cd859e80d300bc00d801d08f24634265843501da02bc19081d28083017c017801b0aaa007423c8005000e15cc2fa85f9060e1c4424b8069099610b41d584f7008101a600e85730bf2006c2ad919b020d017e017801b0ab60d5a027c3d706fe27c2022c2a7021900be00d855b005e03dc01780e501c62ddc23c815d02b605f40f5802f08b60074072837501c600145478069008a013c7918f211e4a3c6c37a83eb144d013e23c815b01c60394017817d08b605740f58005151e01a4022804f00bd0116022804f220601b4682810f04b239340cd893480db26641468980809f00741ba801b000e15cc5d98137069a10ac4cc898b131e0f9c1d583db0cca459a022c01d06ea006c0038573008a2ecc09b842b07560f4c12c8f36808b37ec7b28f171e82066c12c8934805f0074072837508f20574071815b003615bc0be8101005e19ec02281eb00d20924027839d05260c345d9859f0332017c0368f531e8209641ff406d803a0dd403690751fc60c6c891406d803a0ffc1f382591a09017e0be909901963e8a027c01d06ea006c002800302fa001c2b9804f176617fc113842f0856066423b83ab16822d946e2806d069a017c1f390ac80db073c003801d0ae60eac1ba8f5501f60f9a02fc1cf069a1e249598958808b19ec00d801d02fa15cc29185f503de2ecc0228293073a013e80480cb2289011600d80bd000606d4016402f803a006c2aa800502fa15cc6c78713061a17e40f5820f02ed00a692b86ef0151006e23c8029008a013c00d80f302061d7a00dc01d0ae601d401784110bfa006c192805f0c262eca02fc02901c6006c142804f0642090c00e802f00ea104402283750206092c03683d30ae617f404480a4803700740178075082201141ba804f0052040c125806d07a611e4071853f09ce15cc2fe8285003615bc0be800704d202ac093805f1ae219641e5933f05be02b405340a5805e007402283750ae601d420885fd009e00a4081824b00da022c1e9405f800e00a407184790156049c022807502fa0a141348675003a00bc208804f0206092c29f84e70ae617f41bd868b00be322c4b480a480bf013c0148479003a01d407180070156049c01784110ae617f4001805f065a2fac05b80b118be051202fc04500ea05f4014828504d219d423c804f0206092c00e80e30a7e139c1bd86490d16001c0558127005e10441ba806d07a615cc2fe8003049206ec57881411766030c7688b5f0112017c02140ab808a01d40be8029050a09a433a801d005e10441ba804f0206092c03683d308f2038c29f84e70ae617f4001804d156602ac1bd868b03762bc45d980f48157011403a801d005e10441ba804f0052040c125806d07a6038c2b985fd003615bc32c80a7015602b604484d9069a0f9a053c01d0ae601d401784110bfa01141ba8f0f15d234bc1378f52814b2ecc0588f3280eb00a4142804f08f2001c08180e3049614bc0978129009a0932027c04f008a00a42f78075020d020615380fb12b101d60228081088e00741ba8029003615bc03a4081808a013c2f78ba50051013e022802908f2013c260824b02be0d5a027c045088e00741ba8029003615bc0278325065a0ccc0a8824b00eb130c2278d3f0b421944056404f800615bc1b1802f005205f422d80c500ea15740274075808a00bc00e857300d2462c07985fd0606108a034c01d08f200140be857302be0574160404f8ade168400e804506ea00bc014800502fa07bc30a814b095e2a3c071839c808b00bc00e8573005212f412585350a5614dc0028479000e04bc12385fd008a02c402686130289011601484bd0496) (ReplayFast.packedGroup 6 0x13d45f18c210e4a42fa09ac345184213d4031c08700c602d2098c4f5025b00e40ad88548257034c092c0cd1f51048e1bf822e82430f440eb818a823f39040cd87ba823303247e2410d877e13bc0b58847021a349a087c1c91d39043629a8b5c8217033c1ea41058b4e1b92080c355040503fe1eb92ee81f70e0c2cb40f783461a62030c46100c103a607481671075000e1a080b7000503d6530826717ae0e9c29d93d881e72ea43bd40f183c206b2027c497009d03b61eb802a81cb0dbc94487c3089a1f5c99c844881c715f403b40df8ef206da06ed1f11905036e44d80d58682031600780048013002422340c3a04e187c80c40c1886e0dc205ed02b0c52406205dc43906a1000e00188888173000c41340b780064d4205ac00316dd02c60018122815b000c09a40ab80063612054c003236d029e0018680814b000c96d408d8006447a045c003265102260018c5a810f000c93540818006479203ec00323f501ee001924080f3000c69c4077800615da03ac2390c0501c624b8045808a112a037c82b198101b60b58b6726c101ae06a87a480d30f5c41640618892111c263846f0291017e188832880bb0ecc9d0402f805e0de2020d02720320104811405b88a2187456f405787ba07740c5404f80060d1c13386b1089619ec2bb852f0d9613f2026c7b30f21012e0cd81f8808b000c1a3825523ca1b2c6524043a5f64bc4197404184721e82014c029205900be1fe8376805716b40e08bc1103900a60658f74803b117c1cf401b86fa17ea00cc3db1581005e001820c802b07745a6400ba022032c7b540098e0a1c8425f83ca800f110c5f840058016000e00d801d08f2000c2b7817d005e0054217842b06ee0d8401584cb000a181c0de81d50012005c00c8007127a222c4a2807b1bee0df46fa40078032006c00a842f005e000c015801d000e15cc21583ab02fa001430381bd03aa391c2b7836106ee0aac55683b313d9006600d8015085e00bc0be80030056001430381bd09550026002801d08f2006c00a842f099600bc2f48008802f006c00a842f005e05f4001802b000a181c0de81d5000e00742b9842b075615bc1b088bd125a26244c2893f07661642002c007003a15cc00d801508560eac23c842f099600bc001802b0ade0d841bb817d03de001400b81d50032262c496865d0c1a073403b4019869a37ca00bc005003a11e400d8015085e132c003857308560eac1bb817d03de037400c802f000600ac10e924305060a24191813704de088c82f89da800b007423c801b002a10bc26580070ae610ac1d5837702fa07bc06e8019005e000c015856f06c200140149257002e0ba410e924305060a2419583231da21bbc5d580430ca618243f0809f0d35005e00e84790036005421784cb02fa07bc003857308560eac017800300560ddc0ea8dfb1ce639dc00b83d9114100a600d8015085e001c21580030e6e3c1400ac02f0036156c207801d08f215d4001856f02fa001c2b9802900320054216837706c20eac020804d231a2ecc02281c500b6073c05c81bd010e12c4030805f0096238c4a0894f128a25540aa84b302e2144438f852505e60684350865b24a5011600e8029003201345d9802f002a0104003801b085a0014001817d008a01c405c8c0d037a021c401404d802a00a4017801d02fa07bc2a8805c808b006c00a802f00520064020842d008a47ac043868e808b006c00a802f00520064020842d000a05f410d81bb0656013a020c01d003610b42b7817d0b3e166c10d81a1037202cc05c81ef1766073c00287f11c3e30343758643017500560148019005e007423c817d099607bc5d98015008a010200bc01d002e262c49691df1ce60f6473b4017803a01ec4678945002e3932022c0030ade00ac0e8859e808305f40f7801d0006001c01581bd010e0754445894500ae01ec6fd4015803a00a40be8479099607bc00c8bb3005e0054001802b1c99006600d8555000a1c4c1848040802b05f4014801d08f2132c0f78bb31e660074014817d08f2132c0f78bb3008a00540de802f003600140348377227e06840dc832d009a00641e086ef220a438487383d907c9006600c810f1da2072404f888e80d3006c00e8430803305f40f78018808b00bc0ea802f23d600a40be801d08f2132c0f7804502ba0104204404582fa07bc00d8555003a00143898bb31c9900a600d801d08f20014001817d0ae617d42fc8307008201140ad82b714b2296c014404f8dde1fc2022c01d000a006c2aa85730bea17e40178479000615bc0be842d099600ac400859f03aa011407888c70839011600d842d005e007423c84cb0ae617e40be8003005620040ea856f0b3e17d40028555071a19b424b8155094e0fda020c02f000a1052017c01b003a000c2b9802f00820404022842b085a00b402785f50bf20c1c28b404f809e0074003802f0036011421680970ab60ddc215855502fa07bc05880691792073c153896b121225644b18975153207a41be8f2a80d3006c022842d005e0074003809702fa07bc0588377085601a406e404f803601140018041085a00b400e8007005e025c2aa8479000a15bc1b183bf078a073c42a84f70886492c079808f0f3202c478782a715d2256a022c0030ade0d84017804102020114027406980d22ecc0454069805e006c2aa8479000a))) (q (ReplayFast.packedGroup 6 0x10b454684ca83df099c24b8b7883db099c61641eb8d2a07b2083c15b020e0d5c0f583f9093d07ae0ad8dbb027e36bc07541e989e205aa002c039000900762da80351616153400e82be83b30df40ec417f8ad21f1c3c1817e83b307645d841dd845e15a207ec3b101f9076e9e484ca83ab13c4224844b097200ec42f81d483b34ef493b41d5840a0ea20e9d271051613da0e8c0d3012100060008b80805700ac73d40dd8ef22d3a062c0dd18fd02469b98138810b003c1a1837906ee00140488085032e039c639405780ae03120e6c4fd02b6357a099c1330091072e0648f96838b1b7411d863c838316ac82941bf80a60d920ddc0cb1f7506e67d580cb217106de3128619218906d63108625226106be84a80cb1f3906b60658ff0834f13c401d854c834b032c7c641a1a18a186c864418f8c52187c7b44121823604820c6c5b11f75062e78c80cb1de9061e312861f1ecd058e2d890c88287189431491928243048430d8619229904868a486212295040622e810080871a9402140578c56050a021c629193d00be0e485428033015c01780cf08e2010c00c818702c60d1c27993b708de02e409080a50ecd058e11080cb00ad046676380a91c85015e0be816300ae06741a3801907aa11c427993b708de048202bc16300860064020912902323b7403c91131f8a015c2004119868e006401e811908e2060e27980b883031e0c3a1417d82c605de9b990ba82e303247e341198086046205dc7b5017620520b7c03701a903ce2d586e480d701e405c4057a6ee11342798347006e056c04380b50172015404b83d1072d010e23c8151276e11bc2798347003200dc020802f00ae0d242bd80d502d60d9402180f302e201ac72785af267a187c60940f39f52390486290c3033603cca0940438af60d1c85e80430c3e43a202bc02f08f205449db937708de13cc1a3801900ae05bc60081718336048601b815b010e02d405c8055012a048404b416f803211e40a8816d868e13cc05480b880af113485c80b901522bb4720402f82a210cc00c8057005e42ea0b4c19b02cf1dbc33f404b81963fa2021cfaf1c8e010c0254165819638220b1c12b217d058614b92aa82bb20548df87c108760dca0abc0cb217d0546095814482973f44065910e8217503c3e38bfc818b0454648406b9c9a04f472140438b4a01da00cc01902aa01ac00c8041021611c402180c50116032c0a8822501963ecc0ce81830ef61f040a5886082a3010404583d91f6606740c6814b88de4edc7d8404380d6010c00c810b08e2034c065814b1f7235bc7d8414b8af609647d893b706ca11bc0c78fb480d700640858471018a032c03540578196015a088c0cb1f59010e021815500310316069801880870064021805f81963eaa021c05f0032042c23880c501a6032c02b83d9008608a456040439f620d1c9db80a508de010c70140c580820064045c0cb1f5d017e00c80cb00bd01be31290f480bf3a74020805f1f5d01ae7d693af1f61017e00c810b08e2034c02980571f563ec41da93b706ca11bc16d8fb480af3eb49b98fb080333c9c020810b08e2006485e8125217e017c1a384f3276e4ddc2378057218a01ac863870504120862035c44d0b5635746b090bf00de076c0ec815717120cdc129823d00d5015e9bb93b708c2125402b406f8b560674a0c878723fe186410990c508c242e202fcd0521860f6c53c40198032430202bd0b902a242ea00cc01902ba042c23880571e4e017c2d585b3217e4edc045846f21720ecc8e7405f8b66017c04590b880bf16ac1ec83b3158210f48e7405780320574020810b08e2049485d8343014e16ac86290bf276e4ddc02f8493089a42e486383b3035d00660ae8041021611c400c836715763c9c0378ccd218642fc9db805708de066c8e78e4107620ecc5b290b880df341466690c3018a42e42bd806f0faa205421f839a818b2edc1d9843d05b50066793815d003242ec9b990be8033006485d80c50bfe430c0d383b107660edc85c93691d8903168618111218a187402d80c5217229ec7204019803217fc6828ccd2186431c1ed85e10c46101a00cd0c3218e188c0a5801903322d4485c415f8532188c609415d808242f20acc46f227a2c3a072c3d70b5e03920aac0cb1ded054e2d5854f076611bc8e74057a7ea015c3c5846f0fb2112c263839a80bf022c2bd8a6b0b66017c230845d06320a1c306935506ed05460ce83d906fa1c9c3a5895c829b11bc2a7414b83ba16bc3c341438c4618748a4413d8b66022a02ec5ab00b903160ee85af2645010609e80c50082340c37b413d8082193a096c57b0225031609680c4826f003c055412d8082344a062d045008301040628135018a13d40968040818b010460385bf025604dc0208c07063d01060208a65025601041548c210786433c0958041055242fc61083b117c60f442db8345018a437460580a51c9103161a2818707e6005c8788e49072629e46b490ef047202048794041825604f402084f517c6308439283b100760d147978ecd219e00fc0628e48807f0724624803e8083042c09e83df0b7e13bc22584490dee406c24284970922118400082ed205215ec020413d825604f40a14145827242fa0a1c10b02560f7c1f884ef08921134756841716d60eec940413d826e13d45f18c210e4a04e60658fb0826f) (q (ReplayFast.packedGroup 6 0x4dda042c0f9010a03d485e40f9810a03d407c8625035903e60428001037e021407a8c53010a03d407c800126e6436c0008063103a47c42b48783235a20441a38e4701523b2c1dd8c3303922d3c2e890e5033217fc6be40f981f202dc86640f998a620748f890cd1f5e4e4c11b8d071d9503d66038000810b021401590bd010a00ac04540a1836a03d48974085810a028407c8001052a4dcc1a385b900ee014c88e912f22520df40da874881f302840fe8085000201649b980f72176327c86190c1020a018c76280171c8101662d3805881ef11d40288000814300041a3857900ee02842dc40f5836a18a48bd40a1800207f404283470af201dc2d2937300a211d486490bb193e431c80c83a500c61d0472080171f5204cc7624085810a052c049c001068e15f4048c5b900ed021600081b900f70d1c2be80770afa11840b5802187420d72000c021000203d424e81ec8003000403d802080030084000808503a2431c85c8623162a3ea2042c02107ea2fe2000c02101f204ac000809303fa008407c8091010a4e4c89a8e5b1db603dc8994093825600841fa90e2800302149c980a101e20ddc177857b26aa167c14880010322024c0cf40018142064c6ce819706f2000454e41318b56169c8ba4129a19a4e4c7654021804242fc0108138812f23e41c08b34812b0f5c19c405b87a24bac126402181a602540108097217642f482685ab0252431430e80dd00b642e206ed21f03324e4c06e8ec48253487c05b8b952172431c1d9862308e61af433490c10366390204bc2af01a642ec0698021012a42f404b80eba63210f421f8148812f42f486183d716761f1c3ec83391d8a4e4c04b90b917fa390206ac4531f81034695988c31d91025e6d0803702b62d2c56a8acc812b025c85f8097012a0d1401080d1015204c415140d19996008400981350545025601080950545025e06880d30042025c09a9018812f04c41574095807203549c980eb004901ee04890be805700ac665406982c642f2012c15b0049009e296813e804b00dc10880950d26064a010c021004a009c0488fc2804f055c012c2af004203e401b807b004a0334010802701f2034c7e38fcb1f823f3426a8aa503a5009e1fa8021804233b47df8021804e00841544027855e00860108027172a025a013c1290042009c0a2806917f1009e0f3880f004d01a60668fb51f7601a47dc409784c600dc0ad824304ce2cdc01281890356082c24d80970806109427b8b4104a504a60ad803700420954938825302520504132402783ce305c90f8a81025e368401b815b049a025411980271bb504be90f81e7006e070c10d9310824f3eb406590ba804300840a241078c56189c8a341038c56189c86440999f76032c8644021855e332c0158020804b009412140598b524412010c021263643c2015c03907f6079c04c8ada80430d1401080a9048600aa026c00703bd00ae0109393068a02a466581f109d607ec015834501524e4c02683d1020610342d388151056202c3e08059020e44cc8888e5b22720df42c5931c820f032c1238fd280b320543e080d3278e398c5fe9118809b4e4c1a28ccb03e2131c0ad80a90072132c0fc8055024e0a5c08185a7081a05d415d829f0e5239ec7fd804d231100ae1a281f109d6131c083823d049601641e88103081a07f42ea85a7102a1f04097817505760a7c5fe8dd3005505d620688190fce09a4239825a825f15e40f540598072132c02c83aa820f15ac1d1918d099607840c880af19b2167a010c02102073efc86e40c7984644ec30d9136804706cc59c402183fa175466580210046009420680ad0b4e031c1e88205102a040c3e092491bb5031e01c84cb1aea0eaa011c1fd004200e40ad812f09d617546658013048610340fd825d04c2041c12f83d107d20cb4063809503ae36dc2d38023102a20ac2f085e3063a0bc2011c8150f820334069837308e63f2a010c03902b604bc27584c70baa332c2d2856b07462e8c8c684cb03ca078408380ad0166008c0108cd90496167c01281951bb6091425c84bb081a20542b4824f08de2fdc42587e904d20aec14f81751dce1b948c04269888203342b641078486076c2ad81068133026419d8192825f04bc09482cf04cb2e84156424d825e0934094425f855a2c9212ac23309ee154c6dd425382b600dc4219270848f33447fa80d31f8909166498487024d090e0ad826703122e8c59141db83b64632120c4bf0ce908f61e082ea800b0d1c00241dd86fe077211dc473126d08ce29584f680c70dfc3a4405180a2018a117c49704ce2cdc96381ee844f117c582420d892e298459b8189060a0832072c37f01c908961a380a90449088e1a38223010d08960c18474844707c410b422183ee0ea210fc35306e60ec41e883a8843b0f448d84217868e02e20c1c3470305085624b8a6102f62b840c4420f88de09aa0f8c15b006249c405a82cf00aa0ab417c80948017193c0054051868e13c40284063868e13c405c405180c62d840288485040903ae5f18093041d00961338a61166e03ac6d180250fba056c0f840eb84ce2cdc01280ea841f00ec27a8854841b0ef40d5420787a208061d88c0a83f7056c9d28c2c83f30d14043815b00762f8c6d384cb03ca0164057805500a20eac09384eb0ad60ab4077824b0596194c25f865883e7) (ReplayFast.packedGroup 6 0x189c732409f881a396c7328e5f0476398a03ec3d117c62b4200fc105003e027c00f80d1006604140b187850109007e0688105006611e40429377276e11bc1ec83411c8202fc1b2813d06b601f4430810b0f7e0e0c0d187df04e61cec00f80d7021d02fe9db80bf036e07bc86340bf999a02fa088c1ef1cc5034623c8033020a044408a90c9218a42f436e803b09e203442da85a9075a3ea476283b10629045608881a1181e022440e91f1022743146228ec48223094485e40dd806611e41ec8e4101120374762410b81ba3b72082c033217e0494019c03302a903ee3148f38806700cc042859501f604041a380cb00a601dc2d28fab01ee380a080c5ab046903ee019859508f202140658053020203ec080834700ee3eec7d58e030b4a18a4031410183d23eba051c68b0ca2028c37740ff86fe1f1c3c1815906d903ee12890cd01ea391a070c68b0af20dcc23781df18c60882019c03302a9037e0658f00817f11bc9ae409f83de0482019c08500660f6423c85950cce187c0658053013e07bc05f818d1c063eac0858fb8817f00cc06580851c0611e404483d901ba3a7204fd3b706ca11bc5a28fb4811f18a480640338066022a032c0650f2100ce23c8085006616540478251031e00ec6f98f2900e61e0c59d80e11e65023e06586670c3e3eac7018073011e1e0c5b9407389e201cc587408f86fe13c4128803b05a644142da8b59040e0cf2019c479013e023c333823901a2073c12880cb021e3eec01986dd170d027e44f847901f603fc069903b0472308c16182c501be43bc09681cf1d9a0b2404f803314ea2e1c38180be81ff227c61083c30762034c76690f305924bfc11c8c7a81f7034c0b240f9991e018a07bc3d906fe336a079c6191f9503c62d2806281df16d403b40ed8c56187c611811500064612074c1231675039e1c181a30ea1038627880e081cb13c401d80e18b6a153206ec3390bbe220a068c6a90225011e0e483bb008d03169a591108023004444640b58dee211c073825681230d942778101067d0216042817c811b44a4895910f1cb218040d193a2810b0744088406f8c5601ba034cc470425016e85e81e9203101663e08aca80030004002c025045e0014027822f01190156225820f089100ae5ca8025804a00049b980552175009602a8025005600041a3806900b602a482690c71d8a06dc30c80db21720ed4042921f06ca066402c8c56810b0154000834700b602a4762802b00d2431c0db80db21720ed4826802502da430c2388b350fa61cf48dc8fa880b701a402a8001004a00ac82690c71c8206dc30c805b21860d9405b8c5721720534325405b80aa3904000802b00b6039485c406b94fe0dba034c055000200ac1a3806901524134762808503ce01ac40790b901e64302042c02b00aa00041a3806901523b1466690c307ae4c22034c05500564134720806900d62efc85c406b8b560372034c0551c8200040158ccd2186016c03190b880b70154012802b000201847d4806b0801015602a8099000101661be81c91589015602a8025000208943128475000213cc035816b1ca203d486b4055800200940df8025005611d41c88001068e4edc279808d08de314c0c180b500aa08742654025804a327c012800126e642ec015805b010a0164238802500d2430435e90b880d30e4403493930122432202dc02500024dcc85d802b072200940348001010a079c540805b08e2432426d8091006246fc1e880e90135024626d85ed1d89016e0428a8103ce06c4078802b07220094034805a810b00ac0128085012211c426d80ff02e102460008223098e009401580ff21850216000802500560e44034914707ae46fc26382230799009601280758c4a18a48854025810a01d423a8085243e06640fe802b072237140128c310c05016e01b815b00b6026a042c02b000216ac0428091028600ac00093730c4a18a48b98ca107ae046c1a380610d6e0df407285c30189024608d8391068e15e404840c59dde02a47434099a6e60442042c08508e9024e1a38080810b00ac0fe800126e60d1c042809321c2437c06880a91f5a03147224093805616ac0428813238a20748f88819103600040fe8347012630c40c280e1000230c40c283470392026407680a901de1af40b9811881df3ecc8688e4b0f2243ea076c1c9021e3b4c76781c51da902669c9816f021e026476780c51bc5038687f9105039203ec76b80a91ca5024e042802b012606e406586bd1f65024e015839101250216000802b03fa4dcc0128085022102668808ed101c2150a042c0cb013230c47da80ed1f7101d623a8059a43e079c0008037011a04bc0ad92e2804b00ac1c88001068e15e403b85b903ce06c44078a8101e200dc046802502b64f9c12680ef05ee09240008347015200c40ad822302822e743bf82cb10e100ae042802b217a016400081bf010a00ac0fe90bd0c3e01d4629881c80eb47c430f8faf187e3094094406b868e4edc9bb84f302b6060c248848500d60cc202cc0850c5a04840158059243e066485e8dc500ea069202cc085005618b409090bd052a439c8d6920b21da43ac06786dd0dea00a409d81610d7500ae0008c07000200ac07b80590c5a04848d6920b2192431c86186dd0dea04ec35d8051023a4062042c0850cce4312042c08503f903d61bf93b7041e)))) (q (q (ReplayFast.packedGroup 6 0x11a041c0df1e85014e2778083067e211c086845d0406014a033c003013501962d9806700c9026e020818a812700340ec4041803207f2015c02b0005006e84f80cb1f4d0036049800d008200640e0400d9b8a169400d800d034e306a006c0c90019006e00d82c2812700040498d1b0b4a072c0d39012812716ac84540778126165403b809b0f0a032c23a816f1ded026e0e38093019605a47014077812e01da049c093012f00640e340938b6206ea048c19d03363a0a047c5ab18b902160e48084808f0eec08b804681170d14045403788961124237844d043d004e01b8012811b0d1c054803102b61dfc2488485049602bc0a74037806e085c0ad84e7044e092c059814e804f05bc01b821702b6009c3bf8443090a092c0a783ef0092155c04d835d071a15ac2fa408b8af203ba044c62f092e05ec1c381cc810b0edc04b407f9dae186c7694007800e0904236407da6e6049a03bc629037501ce73280cb1c21017e02f856880df076c21684ca80d3436430d90d480cb0d1c03b405f81e2048a02ec4970cf5015e22693770185014e2db8b5d0a6a0c2a027c48305660fbc3fc835e80970684314861f221101262ad81f2806701d464f40018002000a012c025000500b61a385b500ee00b41cf855b077e0daa016c45d06aa0daa011c34701c5007e2d8878480370334006c5a91f75000e0fe80031e4e0554001c0030066007c0428023217242f41ec801b00ba43043ea87d30366203c3a2873d238a075c8d9807f013a00b40068fa900923b12011c00300660544042801f004642e42da80171d8a0eec02580d1009e431404980e5218230a410a8c9e809f005c76283bb03921cb47d4404b84a20f7a011c017181e42e4025801721863b141ee83bb1986430402781a10046327a027ccf1036602d2025d0c31d8a2d8c9de857e809303640244033809600cc3148151003e013c06780cb00a608a42388c8d00ae43b40348ed680af0d941068c94809f00cc314862502a2007c02980b1009e0834885404f868e16dc2f8404b8006017a019c151010a000c00f804b0066032c3608fae806700cc0678471191a43341ec93091d8d012e02980b1003e032c06780850006054402f801718d63ed47b78e9d16c613c4222857e806716ac8664003800600cc79340038096013c019801f010a019409b806f000602dc02b40658096013c019801f010a04dc032806f991a036c85e81a1276e11bc43087bf23c6044a032c137217e03ac85e4057820642fa025c471009e00cc00f804b0192036c7e4821501e5000e063800300ad013e0278033010a01bc03980650f0a42f2039c08900ca42f41ec815d160e0edc76d406f803e04dc02740658b5642f2027c03307bd012e18f8033803e003c019806500de012c446818f030e013c035c36509e6019e3828208809f063c0c38091009d012e00f80650066019c0258c8d07222f54035406f80ca00cc00f806f0c3e036c79a406f8096019400f803300ce32345dc806b81b60a9c40991e300d5019e032806680d72ba40c24065810a012c019801f00ca189430f80cf08e2036c065808f276e125c80540658b56003c02993848097007c00784750156022a019c89f0066007c007808501a6012c2d585d50196014c9c2862901da02dc7fe404b810a007c01980d307220d9c0fa85bf07b20e44007813100a602249c2822d0592073c5c6826700dd00ce2df801f01a604dc025401f8066007c793405ba6fa112a00fc479003e00cc042805b0b5601ac0328e55076616ac9d087d30fb247148d9844d26ee39941d2811080d701ac2d5806480d7395472d801b076616ac0af8e5d2742398c3e991c5104a46cc0f184511cc1019607b90b880b700cc23c805b00d600cc85e806500b6007c019808508f200ec03990b901a2432485f85b5068a18b431381a918ae01da039c345014e2f8c61083d1076242e466190c080cb016c019847900ca01ae07290bc80cb021423c8033003e016c035807300fa44b4887913100ca3f0203ec5b5018a00ec06380d103b901ce85e808517c630841e883b1181642e2035ce5901ca4a3202dc01f0066021423c836700b601ac06e8e4100fa01cc8878ad101420dfc07f9289104611340468579014501ce278844b08de01cc1b9837107ba0dfc88a40738f7e471403990b880fb390407480d707ba44540f780f880d7016c00f803308f20214035807d013e02fc05d83dd020e44d205dc37f17fa1f0485f8567017502fe88d86272221027e03e80e9013e0f7489a911506fe15a493b87c70181027e06b807d86ce396472f809f017e00ec59d82d307ba1f1c0a380e11cb901ae02d801f006611e4042836700fa3904035912b222a0804610406b810a0d9c03e806b221e449c1bf80d5251101ae1b3807d19e629fc03590c10f7e068c403934e80b7007c0198479010a016c07a81050342035c1ee90c2820b398472c8e5f1cca13c430d937116c503d607a80c783fe031a07ac0f5020a0f7488a9143228e01947e3410581ae03d2074c5a5052a00ec07485ad218503a688d80e9228d03d672a8e611cca18fc702405b80b603761288e5901ea443a02dc36700fa016c85f80d70c3a431206bcc0f0ad21f1c5fe90b880b739547308e5b1cb2397c228861d1842169c5f4401f810a037400f803308f2042402d810481a316a486440bf9cb6) (q (ReplayFast.packedGroup 6 0x54006801d006200b40538035806e00d2010c61b0f6e482c36e80aa802b01e400a4009802200340328021001100d60bb904d218a3ea408f90b8802b00340538089092e18bc1b292190e42191c01e8dc0801b0034000c0370002421a006c01500fa00dc023803b2172413402290bd006a006486485811f5218fc8628c5700923904006805f00da010a024c037008e00ec85c8045002e42f2023c015006e413400c90c90022431402580731f521b7405a933f047e20249dc4045869201f401b803b21860ecc0a983d71e4e302c0538e40807b1ad434893fc807701f4015c037004b42e4011c0291d89005603e81fd007600ac0008015000a00440464015808a00f400a90890316180401180250036186c36e80b505a6209440485890c7602c2012c025035e036430f9086804b18b402940238046006c7cb94130ef647c43e0804f1b5a09c40d7402380463e5a00ac19d002a010479c802507ba29e200ac61b002a01ba022d08f033a00647da8023220900f63168347007a42240ce801900d202d407391e3169e046201ec079008a011c04281af00ba02b430d803c808f067400c80471f761a6487680c903aa40aa023c61b062e02d2022cebb033a006474e80231dad00f60738e30805700ac01dc037218100ae00081fd006e421c03090c2805300a431680750056131c01d807b009207f201dc3bb23ba321c02b804a805700ac01cc075006e4062015c449077611341a9802b00521e0c05f80d1006e431a015c029077611341a98783017e05ec875825116e6442a014c3bb00ea00f41a48059089a0d4c3da87b70f821f5c0149027012200ac874803b089611bc1b983d10752359c1e7402b8776016422683530f6e1f5c0148075204e024401e8347019a02e404140298776016422683530f6e20443eb873f00ea00f402d85810052031c0668095098e112c01c84710056004c0fe8497010e3cdc77b8f270716011a01cc075007a3ccc10b90248053016c02c83bb089a0d4c3c18075069200e4221802909de022c278804d2056030c8144029805201c4061804521d500e602d8059077611341a987b50f821e0c01c8037217900e604580372186022c225846f0af2117c59d8dad00ce081401c8c07075207dc345803280b701641dd844d06a61e0c03a805b06fa408c040807721ca112c12890ff0186125c87e408180ea016c1be90230776016422683530f6e1f5c01e80c7019a131c10b8f3080b70eec02c844d06a61edc3eb87b50f82020406384c700b5021e8098217031502061dd8059089a0d4c3da87c100ea020403b805a81030eec06b807500ab015403dc07b00e213c431490bc80f700a427780bc80b30eec03d834f00b21ed203dc3bb00f61b6c0408087015e072482d408180f60df41dd86db010202bc0e481fc810311242638075068e20a440887d9018e01dc2bc808f01461b1c040408f811e112203dc37d00ea01ec41488110fb2021c22484c7018e01dc66e808f811e02ca043c8290fb201d4049407b80ea021c3ec807b0127409c2248091898e13c406390e880f70df41dd80750892131c06380770af2030432c8231011e02dc8f8807a811f023c81480290c4213bc815408fa6ee13c40504087810e023601b90c4810f0df403a844908e213cc04390ff018618bc87e40878f0215e432c823100f7341c0fe407189e601c203bd0e509e2408a03ac03707a901ce8648fa91c8243140cd8022800b00dc85c4003800a000a038c4f121d901be0118ef680bb06bc603801a806f033c235809903fa01bc06580d3033600dc7018fab026e01dc7d7403780de025c02e803b09e205ec03a809b0f8e1e0c01b405d80de034c0cd809700ba075c0658e031f763ebc04f86291d3a02cc1da80c50fae03341e8918d1ded017603780cb00ba00440fe80191f763eac3148093013a3ecc12c80711f71017603780cb012e3eec025809d0166093c115825924163ee40bd805d098e1bcc054406f80023482009c011068e021c046801280db01340514061833a0df42c788a50f7e0604411404f87b21f243ed886125ce480a011c61b0045012605a91e303920eec06a81850c6e02ea01fc08f10d1009e06e9268804b01043be4023866a02d2010c443009d0046008807b217a01ec01086a500da00949b0816b090a255c024801126e642ec0808f268023036c0088023004a0ec403d936100421a94248848502d62a3427e806f03fa032c7cb8ef71c0600fc74e402588c215f41ae40218042008e230862f00490086048807308c24dcc8578fa70c5e05ac00884c71d86412c01081af020201840c590b7004e023c80b40218afa11840108022812301cc23093770c5e00940e5847080e7118403993770032002a039cdb501c2037c03980db1c220244743831b1cc901ce06f8461267e01ca070c0df01b638ba06fc1fd2192066c06940dda3c602d202fc37f00a90036006805e81b300343c240d7801a05fa06ac00d0afd034e006816681a3003417140cd801a4e82063c00d073103160068388818700341d240c1801a24ca05fc00d281d02ee0068776816f003440e40b5801a204a059c00d235902c600685ce815f00342e940ab801a1ae2054c00d0d7d029684d80cb1f49027e04f80a480c7003403140a78152027e1a38150813b0034939409b801a15a2033c06701f63c9a023c00d0392) (ReplayFast.packedGroup 3 0xc03e8019000a00a4765807f15c9001e03e8011006e00140124003800a000c0068007002202948218c2f0016000c82180051d7630bc0038011014a00242a1801a801300140019043185e001c00880a50012424430c80271f2d0026003800d027a00140018ebb076e410c6178011039e0d1c10c800900ca01ac238800f06b2131c01f81bd1661002e0d7805d01fa2b6a003c005006e000c84980031d7a00a40bb4005800201e4002807d000e029c00680350026002c00c803300c600dc72040078062000c0068015072205e456d802d1616007426383b1073e113400386f30076029402e8003004200dc1a990928077))) (q (ReplayFast.packedGroup 2 0x1e01b80010082012c008800300fa42f40a990b8800b00dc1ef81fd039200dc002809f1d8900160848037000201040fe8e4100e6000c03e80112172018c0a9837f00a9000e00180371e4d000e0fe8039000e000c00c800502de00dc039400580a2001c0018019000a002476390d521b200bc8664009800e) (q (ReplayFast.packedGroup 1 0x16002807d03fa00dc00380232172004486280271f51001e00081fd000a02dc8f89343006e390400b80038006000403e8041000e00dc864801f2179) (ReplayFast.packedGroup 0 0x54403e80010082003400180050066012c008801d0055)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42399 : (runProg 6 (evenMask 217) (s42399,get4 s42399 0) p42399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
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
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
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
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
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
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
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
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h54 h67 h74 h75 h82 h85 h89 h100 h110 h115 h118 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s42399 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3741,(R Z7280 u74 74),(R u65 Z20 65)⟩,⟨(R u32 Z1212 32),(R Z4582 u100 100),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2023,Z5640,Z2023,Z2023⟩,⟨(R u54 Z2841 54),(R Z6751 u74 74),(R u54 Z2841 54),(R u54 Z2841 54)⟩⟩,⟨⟨Z328,Z3974,(R Z7554 u82 82),Z328⟩,⟨(R u96 Z1440 96),Z4899,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2217,Z5824,Z2217,Z2217⟩,⟨Z3066,Z6872,Z3066,Z3066⟩⟩,⟨⟨(R u75 Z599 75),Z4178,(R (R Z7682 u21 21) u85 85),(R u75 Z599 75)⟩,⟨(R u96 Z1604 96),Z5214,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2349 48),Z6130,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3235,(R Z7050 u74 74),Z3235,Z3235⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4374,Z7821,(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1824,Z5438,Z1824,Z1824⟩,⟨Z2628,(R Z6520 u89 89),Z2628,Z2628⟩,⟨Z3495,(R Z7201 u74 74),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z178,Z3794,(R (R Z7427 u21 21) u85 85),Z178⟩,⟨Z1250,Z4634,Z1250,Z1250⟩,⟨(R u48 Z2048 48),Z5721,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u49 Z2904 49),(R Z6797 u82 82),(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨Z374,Z4018,Z7590,Z374⟩,⟨(R Z1488 u21 21),Z5007,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2242,Z5867,Z2242,Z2242⟩,⟨Z3103,(R Z6908 u74 74),Z3103,Z3103⟩⟩,⟨⟨Z648,Z4234,(R Z7699 u89 89),Z648⟩,⟨(R u96 Z1643 96),Z5306,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2407 48),(R Z6196 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7103,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1001,(R Z4432 u100 100),Z1001,Z1001⟩,⟨Z1905,Z5462,Z1905,Z1905⟩,⟨(R (R Z2678 u100 100) u115 115),Z6572,(R (R Z2678 u100 100) u115 115),(R (R Z2678 u100 100) u115 115)⟩,⟨Z3596,(R Z7221 u74 74),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z262,Z3842,Z7475,Z262⟩,⟨Z1333,Z4698,Z1333,Z1333⟩,⟨(R Z2104 u33 33),Z5749,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2983,(R (R (R Z6818 u21 21) u85 85) u89 89),Z2983,Z2983⟩⟩,⟨⟨Z401,Z4074,(R (R (R Z7637 u21 21) u85 85) u89 89),Z401⟩,⟨(R u32 Z1531 32),Z5103,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2281 112),(R Z5976 u82 82),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3133,Z6969,Z3133,Z3133⟩⟩,⟨⟨Z705,Z4278,(R Z7721 u89 89),Z705⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5378 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2456 48),Z6324,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3378,(R Z7124 u89 89),Z3378,Z3378⟩⟩,⟨⟨Z1040,Z4478,Z1040,Z1040⟩,⟨Z1954,Z5487,Z1954,Z1954⟩,⟨(R u54 Z2743 54),Z6644,(R u54 Z2743 54),(R u54 Z2743 54)⟩,⟨Z3644,(R (R Z7240 u74 74) u89 89),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z290,Z3868,(R (R Z7513 u82 82) u89 89),Z290⟩,⟨(R u75 Z1403 75),Z4779,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2170,(R Z5788 u100 100),Z2170,Z2170⟩,⟨Z3006,(R Z6836 u89 89),Z3006,Z3006⟩⟩,⟨⟨Z478,Z4122,(R (R Z7656 u21 21) u85 85),Z478⟩,⟨Z1572,Z5173,Z1572,Z1572⟩,⟨Z2319,(R (R Z6056 u21 21) u85 85),Z2319,Z2319⟩,⟨(R u54 Z3166 54),(R Z6990 u89 89),(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z764,Z4326,Z7768,Z764⟩,⟨(R Z1761 u100 100),Z5415,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u112 Z2484 112),(R (R (R Z6451 u21 21) u85 85) u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3451,Z7160,Z3451,Z3451⟩⟩,⟨⟨Z1180,Z4534,Z1180,Z1180⟩,⟨Z2001,Z5581,Z2001,Z2001⟩,⟨(R Z2810 u51 51),Z6718,(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3680,(R Z7258 u74 74),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3760,(R Z7288 u74 74),(R u65 Z30 65)⟩,⟨(R u32 Z1219 32),Z4594,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2027,Z5652,Z2027,Z2027⟩,⟨Z2873,(R Z6757 u74 74),Z2873,Z2873⟩⟩,⟨⟨Z335,Z3984,(R (R Z7568 u21 21) u85 85),Z335⟩,⟨(R u96 Z1450 96),(R Z4911 u100 100),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u75 Z2224 75),Z5836,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3078,Z6886,Z3078,Z3078⟩⟩,⟨⟨Z618,Z4194,(R (R Z7686 u21 21) u85 85),Z618⟩,⟨(R u96 Z1608 96),Z5260,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2359 48),Z6155,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3251,Z7076,Z3251,Z3251⟩⟩,⟨⟨Z941,Z4386,Z7830,Z941⟩,⟨Z1839,Z5442,Z1839,Z1839⟩,⟨Z2648,Z6533,Z2648,Z2648⟩,⟨Z3501,(R (R Z7205 u74 74) u82 82),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3816,(R (R Z7432 u21 21) u85 85),(R Z188 u67 67)⟩,⟨(R u9 Z1264 9),Z4650,(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨(R u112 Z2065 112),Z5728,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u49 Z2911 49),(R Z6802 u82 82),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z379,Z4030,Z7595,Z379⟩,⟨Z1508,Z5027,Z1508,Z1508⟩,⟨(R u48 Z2249 48),Z5872,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3108,(R Z6932 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R Z666 u73 73),Z4250,(R Z7706 u89 89),(R Z666 u73 73)⟩,⟨(R u96 Z1647 96),Z5312,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2411 48),(R Z6212 u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3322,(R (R Z7108 u21 21) u85 85),Z3322,Z3322⟩⟩,⟨⟨Z1015,Z4442,Z1015,Z1015⟩,⟨Z1919,(R Z5468 u100 100),Z1919,Z1919⟩,⟨(R u54 (R u49 Z2686 49) 54),Z6596,(R u54 (R u49 Z2686 49) 54),(R u54 (R u49 Z2686 49) 54)⟩,⟨Z3616,(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3849,(R Z7497 u82 82),(R (R Z272 u2 2) u5 5)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z4714,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z5759 u100 100),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z2988,(R (R Z6822 u21 21) u85 85),Z2988,Z2988⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),(R Z4082 u100 100),(R (R (R Z7642 u21 21) u85 85) u89 89),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u32 Z1535 32),Z5143,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2302,Z5996,Z2302,Z2302⟩,⟨Z3141,(R (R Z6973 u21 21) u85 85),Z3141,Z3141⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4288,(R Z7730 u89 89),(R (R Z723 u74 74) u110 110)⟩,⟨Z1712,Z5385,Z1712,Z1712⟩,⟨(R u48 Z2460 48),(R (R (R Z6356 u21 21) u82 82) u85 85),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3393,Z7131,Z3393,Z3393⟩⟩,⟨⟨(R u54 Z1114 54),Z4494,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R Z1972 u110 110),Z5504,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u54 Z2750 54),Z6664,(R u54 Z2750 54),(R u54 Z2750 54)⟩,⟨Z3651,(R (R Z7245 u74 74) u89 89),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z294,Z3875,(R Z7522 u82 82),Z294⟩,⟨(R Z1408 u89 89),(R Z4803 u100 100),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R (R Z2185 u74 74) u110 110),Z5798,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨(R Z3023 u51 51),Z6840,(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨(R u75 Z557 75),Z4134,(R (R Z7664 u21 21) u85 85),(R u75 Z557 75)⟩,⟨(R u32 Z1576 32),Z5183,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2335,Z6068,Z2335,Z2335⟩,⟨Z3191,Z7025,Z3191,Z3191⟩⟩,⟨⟨Z774,Z4336,Z7775,Z774⟩,⟨Z1770,(R Z5421 u100 100),Z1770,Z1770⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R Z6464 u21 21) u85 85),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,⟨Z3456,Z7171,Z3456,Z3456⟩⟩,⟨⟨Z1194,Z4546,Z1194,Z1194⟩,⟨Z2007,Z5585,Z2007,Z2007⟩,⟨Z2822,Z6722,Z2822,Z2822⟩,⟨Z3704,(R Z7265 u74 74),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3764,(R (R Z7400 u82 82) u89 89),(R u65 Z68 65)⟩,⟨(R u96 Z1235 96),Z4604,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2032 48),Z5703,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2888 u118 118),(R Z6763 u74 74),(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨Z342,Z3994,(R (R Z7576 u21 21) u85 85),Z342⟩,⟨(R u96 Z1457 96),Z4937,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u75 Z2228 75),Z5850,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3086,Z6892,Z3086,Z3086⟩⟩,⟨⟨(R u9 Z624 9),Z4206,(R Z7690 u89 89),(R u9 Z624 9)⟩,⟨(R u32 Z1629 32),Z5266,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2363 48),Z6168,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3260,(R (R Z7084 u82 82) u89 89),Z3260,Z3260⟩⟩,⟨⟨Z967,Z4402,Z7838,Z967⟩,⟨Z1871,Z5453,Z1871,Z1871⟩,⟨(R (R Z2652 u50 50) u51 51),Z6541,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3515,(R (R Z7209 u74 74) u82 82),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3824,Z7445,(R u65 Z221 65)⟩,⟨Z1307,Z4666,Z1307,Z1307⟩,⟨(R Z2079 u100 100),Z5734,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2958,(R (R Z6806 u21 21) u85 85),Z2958,Z2958⟩⟩,⟨⟨Z385,Z4046,Z7615,Z385⟩,⟨(R (R Z1517 u85 85) u89 89),Z5062,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2259 48),Z5938,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3115,(R (R (R Z6947 u21 21) u82 82) u85 85),Z3115,Z3115⟩⟩,⟨⟨Z671,Z4262,(R Z7711 u89 89),Z671⟩,⟨(R u96 Z1651 96),Z5318,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2431 112),(R Z6228 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3333,(R (R Z7112 u21 21) u85 85),Z3333,Z3333⟩⟩,⟨⟨Z1024,Z4452,Z1024,Z1024⟩,⟨Z1924,Z5476,Z1924,Z1924⟩,⟨(R u49 Z2698 49),Z6613,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3620,(R (R (R Z7231 u21 21) u74 74) u85 85),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z282,Z3858,(R (R (R Z7503 u21 21) u82 82) u85 85),Z282⟩,⟨Z1362,Z4722,Z1362,Z1362⟩,⟨Z2144,(R Z5779 u100 100),Z2144,Z2144⟩,⟨(R Z2993 u121 121),(R (R Z6827 u21 21) u85 85),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4094,(R (R Z7646 u21 21) u85 85),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1549 96),Z5147,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2306,Z6020,Z2306,Z2306⟩,⟨(R Z3152 u121 121),(R (R Z6978 u21 21) u85 85),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R Z745 u11 11),Z4302,Z7735,(R Z745 u11 11)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5394,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2471 48),(R Z6392 u82 82),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3399,Z7139,Z3399,Z3399⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z4506,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1977,Z5534,Z1977,Z1977⟩,⟨(R u54 (R Z2757 u50 50) 54),Z6692,(R u54 (R Z2757 u50 50) 54),(R u54 (R Z2757 u50 50) 54)⟩,⟨Z3660,(R Z7249 u74 74),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z298,Z3879,(R Z7528 u82 82),Z298⟩,⟨(R u32 Z1419 32),Z4809,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2197,Z5807,Z2197,Z2197⟩,⟨Z3035,Z6850,Z3035,Z3035⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),(R Z4150 u100 100),(R (R Z7669 u21 21) u85 85),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u32 Z1580 32),Z5187,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2339,Z6092,Z2339,Z2339⟩,⟨(R (R Z3210 u110 110) u118 118),(R Z7038 u74 74),(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4346,Z7785,(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5430,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2516 113),(R (R Z6484 u21 21) u85 85),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3463,(R Z7192 u74 74),Z3463,Z3463⟩⟩,⟨⟨(R Z1198 u85 85),(R Z4558 u100 100),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2014,Z5604,Z2014,Z2014⟩,⟨Z2829,Z6735,Z2829,Z2829⟩,⟨Z3719,(R Z7270 u74 74),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3771,(R (R (R Z7423 u21 21) u85 85) u89 89),Z159⟩,⟨(R u96 Z1242 96),Z4618,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2041 48),(R Z5712 u100 100),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u49 Z2895 49),(R Z6793 u82 82),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z349 u67 67),(R Z4010 u100 100),(R Z7584 u89 89),(R Z349 u67 67)⟩,⟨Z1476,Z4957,Z1476,Z1476⟩,⟨(R u75 Z2233 75),Z5863,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3094,(R (R Z6903 u74 74) u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u9 Z631 9),Z4218,(R Z7695 u89 89),(R u9 Z631 9)⟩,⟨(R u32 Z1636 32),Z5287,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2403 48),(R (R (R Z6186 u21 21) u74 74) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7096 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z989,Z4418,Z989,Z989⟩,⟨(R (R Z1896 u5 5) u33 33),Z5458,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2672,Z6557,Z2672,Z2672⟩,⟨Z3572,(R Z7217 u74 74),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3829,Z7453,(R u65 Z233 65)⟩,⟨Z1316,Z4682,Z1316,Z1316⟩,⟨(R u9 Z2093 9),Z5745,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨(R Z2967 u50 50),Z6810,(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨Z392,Z4060,(R (R (R Z7633 u21 21) u85 85) u89 89),Z392⟩,⟨(R u32 Z1521 32),Z5089,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2269 112),Z5955,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3126,(R Z6957 u82 82),Z3126,Z3126⟩⟩,⟨⟨Z693,Z4270,(R Z7716 u89 89),Z693⟩,⟨(R u96 Z1655 96),Z5369,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2435 112),(R Z6308 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3341,(R (R Z7117 u21 21) u85 85),Z3341,Z3341⟩⟩,⟨⟨(R Z1036 u82 82),Z4466,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u54 Z1941 54),Z5480,(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R (R Z2731 u85 85) u118 118),Z6628,(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,⟨Z3637,(R (R (R Z7236 u21 21) u74 74) u85 85),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z286,Z3862,(R (R (R Z7508 u21 21) u82 82) u85 85),Z286⟩,⟨Z1375,Z4757,Z1375,Z1375⟩,⟨Z2158,(R Z5784 u100 100),Z2158,Z2158⟩,⟨(R Z2997 u121 121),(R Z6831 u89 89),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R u9 Z466 9),Z4106,(R (R Z7651 u21 21) u85 85),(R u9 Z466 9)⟩,⟨(R u96 Z1559 96),Z5160,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2314,(R Z6036 u74 74),Z2314,Z2314⟩,⟨(R Z3157 u121 121),(R Z6983 u89 89),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R Z749 u11 11),Z4314,Z7750,(R Z749 u11 11)⟩,⟨Z1757,Z5409,Z1757,Z1757⟩,⟨(R u112 Z2476 112),Z6428,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3434,Z7146,Z3434,Z3434⟩⟩,⟨⟨Z1154,Z4518,Z1154,Z1154⟩,⟨Z1990,(R Z5549 u100 100),Z1990,Z1990⟩,⟨Z2796,Z6708,Z2796,Z2796⟩,⟨Z3668,(R Z7254 u74 74),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z309,Z3883,(R Z7546 u82 82),Z309⟩,⟨(R u32 Z1426 32),Z4854,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2211 u11 11),Z5813,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨(R (R Z3049 u115 115) u121 121),Z6863,(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨(R Z587 u11 11),Z4164,(R (R Z7674 u21 21) u85 85),(R Z587 u11 11)⟩,⟨(R u96 Z1600 96),Z5208,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2343 u110 110),(R Z6115 u82 82),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3225,(R (R Z7042 u74 74) u89 89),Z3225,Z3225⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4362,Z7814,(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1815 u67 67) u100 100) u115 115),Z5434,(R (R (R Z1815 u67 67) u100 100) u115 115),(R (R (R Z1815 u67 67) u100 100) u115 115)⟩,⟨(R u113 Z2550 113),(R Z6500 u89 89),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3488,(R Z7196 u74 74),Z3488,Z3488⟩⟩,⟨⟨(R u32 Z1203 32),(R Z4568 u100 100),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2018,Z5618,Z2018,Z2018⟩,⟨(R Z2836 u115 115),Z6742,(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z3733,(R Z7275 u74 74),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R Z7281 u74 74),(R u65 Z22 65)⟩,⟨(R u32 Z1215 32),(R Z4586 u100 100),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2024,Z5643,Z2024,Z2024⟩,⟨(R u54 Z2843 54),(R (R (R Z6752 u21 21) u74 74) u85 85),(R u54 Z2843 54),(R u54 Z2843 54)⟩⟩,⟨⟨Z329,Z3976,(R Z7555 u82 82),Z329⟩,⟨(R u96 Z1444 96),Z4901,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2218,Z5832,Z2218,Z2218⟩,⟨Z3073,Z6873,Z3073,Z3073⟩⟩,⟨⟨(R u75 Z600 75),Z4182,(R (R Z7683 u21 21) u85 85),(R u75 Z600 75)⟩,⟨(R u96 Z1605 96),Z5217,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2350 48),Z6132,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3236,(R (R Z7070 u21 21) u85 85),Z3236,Z3236⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4378,Z7822,(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1828,Z5439,Z1828,Z1828⟩,⟨Z2645,(R Z6524 u89 89),Z2645,Z2645⟩,⟨Z3496,(R (R Z7202 u74 74) u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z179,Z3799,(R (R Z7428 u21 21) u85 85),Z179⟩,⟨Z1255,Z4638,Z1255,Z1255⟩,⟨(R u48 Z2050 48),Z5722,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u49 Z2907 49),(R Z6798 u82 82),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z375,Z4022,Z7591,Z375⟩,⟨Z1489,Z5008,Z1489,Z1489⟩,⟨(R u48 Z2243 48),Z5869,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3104,(R Z6910 u74 74),Z3104,Z3104⟩⟩,⟨⟨Z654,Z4238,(R Z7701 u89 89),Z654⟩,⟨(R u96 Z1644 96),Z5307,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2408 48),(R Z6204 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7105,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1005,Z4434,Z1005,Z1005⟩,⟨Z1911,Z5463,Z1911,Z1911⟩,⟨(R (R Z2679 u100 100) u115 115),Z6580,(R (R Z2679 u100 100) u115 115),(R (R Z2679 u100 100) u115 115)⟩,⟨Z3613,(R Z7223 u74 74),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z263,Z3843,(R (R (R Z7489 u21 21) u82 82) u85 85),Z263⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z4702,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨Z2110,Z5750,Z2110,Z2110⟩,⟨Z2984,(R (R Z6819 u21 21) u85 85),Z2984,Z2984⟩⟩,⟨⟨Z403,Z4076,(R (R (R Z7639 u21 21) u85 85) u89 89),Z403⟩,⟨(R u32 Z1532 32),Z5104,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2287 112),Z5980,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3134,Z6970,Z3134,Z3134⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4280,(R Z7727 u89 89),(R (R Z719 u74 74) u110 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5380 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2457 48),Z6328,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3380,(R Z7125 u89 89),Z3380,Z3380⟩⟩,⟨⟨(R Z1041 u82 82),Z4482,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1957,Z5492,Z1957,Z1957⟩,⟨(R u54 Z2744 54),Z6648,(R u54 Z2744 54),(R u54 Z2744 54)⟩,⟨Z3645,(R (R Z7241 u74 74) u89 89),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z291,Z3869,(R (R Z7515 u82 82) u89 89),Z291⟩,⟨Z1404,Z4795,Z1404,Z1404⟩,⟨Z2176,Z5792,Z2176,Z2176⟩,⟨Z3009,(R Z6837 u89 89),Z3009,Z3009⟩⟩,⟨⟨(R u75 Z544 75),Z4126,(R (R Z7660 u21 21) u85 85),(R u75 Z544 75)⟩,⟨(R u32 Z1573 32),Z5176,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2332,Z6062,Z2332,Z2332⟩,⟨(R u54 Z3167 54),Z6999,(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨Z765,(R Z4330 u100 100),Z7769,Z765⟩,⟨(R Z1762 u100 100),Z5416,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u112 Z2485 112),(R (R (R Z6452 u21 21) u85 85) u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3452,Z7167,Z3452,Z3452⟩⟩,⟨⟨Z1184,Z4536,Z1184,Z1184⟩,⟨Z2002,Z5582,Z2002,Z2002⟩,⟨(R Z2813 u51 51),(R (R Z6719 u21 21) u85 85),(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3682,(R Z7261 u74 74),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z3761,(R Z7290 u74 74),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨(R u32 Z1221 32),Z4596,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2028,Z5658,Z2028,Z2028⟩,⟨Z2876,(R Z6758 u74 74),Z2876,Z2876⟩⟩,⟨⟨Z336,Z3986,(R (R Z7570 u21 21) u85 85),Z336⟩,⟨(R u96 Z1451 96),Z4916,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u75 Z2225 75),Z5837,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3080,Z6888,Z3080,Z3080⟩⟩,⟨⟨(R u9 Z619 9),Z4198,(R (R Z7687 u21 21) u85 85),(R u9 Z619 9)⟩,⟨Z1624,Z5263,Z1624,Z1624⟩,⟨(R u48 Z2360 48),Z6156,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3252,Z7078,Z3252,Z3252⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4390,Z7831,(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1840,Z5443,Z1840,Z1840⟩,⟨(R (R Z2649 u50 50) u51 51),Z6535,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3505,(R (R Z7206 u74 74) u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z3820,(R (R Z7433 u21 21) u85 85),(R (R Z189 u67 67) u100 100)⟩,⟨(R u9 Z1266 9),Z4654,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨(R u112 Z2070 112),Z5730,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u49 Z2913 49),(R Z6803 u82 82),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨Z380,Z4034,Z7599,Z380⟩,⟨(R (R Z1513 u85 85) u89 89),Z5053,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2253 48),Z5914,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3109,Z6933,Z3109,Z3109⟩⟩,⟨⟨(R Z667 u73 73),Z4254,(R Z7708 u89 89),(R Z667 u73 73)⟩,⟨(R u96 Z1648 96),Z5314,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2428 112),(R Z6220 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3326,(R (R Z7109 u21 21) u85 85),Z3326,Z3326⟩⟩,⟨⟨Z1021,Z4444,Z1021,Z1021⟩,⟨Z1920,(R Z5469 u100 100),Z1920,Z1920⟩,⟨(R u54 (R u49 Z2687 49) 54),Z6600,(R u54 (R u49 Z2687 49) 54),(R u54 (R u49 Z2687 49) 54)⟩,⟨Z3617,(R (R (R Z7228 u21 21) u74 74) u85 85),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z276,Z3852,(R Z7500 u82 82),Z276⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z4716,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z5764 u100 100),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z2989,(R (R Z6823 u21 21) u85 85),Z2989,Z2989⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),(R Z4084 u100 100),(R (R Z7643 u21 21) u85 85),(R u9 (R u1 Z414 1) 9)⟩,⟨(R u96 Z1546 96),Z5144,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2303,Z6000,Z2303,Z2303⟩,⟨Z3145,(R (R Z6974 u21 21) u85 85),Z3145,Z3145⟩⟩,⟨⟨Z738,Z4290,(R Z7731 u89 89),Z738⟩,⟨Z1723,Z5386,Z1723,Z1723⟩,⟨(R u48 Z2461 48),(R Z6372 u82 82),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3394,Z7133,Z3394,Z3394⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4496,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5505,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u54 Z2754 54),Z6665,(R u54 Z2754 54),(R u54 Z2754 54)⟩,⟨Z3654,(R (R Z7246 u74 74) u89 89),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z295,Z3876,(R Z7524 u82 82),Z295⟩,⟨Z1413,Z4804,Z1413,Z1413⟩,⟨(R (R Z2187 u74 74) u110 110),Z5799,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨(R Z3025 u51 51),Z6841,(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4138,(R (R Z7665 u21 21) u85 85),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u32 Z1577 32),Z5184,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2336,Z6074,Z2336,Z2336⟩,⟨(R (R Z3205 u110 110) u118 118),Z7032,(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨Z777,Z4338,Z7778,Z777⟩,⟨(R (R Z1786 u33 33) u51 51),Z5423,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2507 113),(R (R Z6468 u21 21) u85 85),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3458,(R (R Z7188 u74 74) u82 82),Z3458,Z3458⟩⟩,⟨⟨(R Z1195 u85 85),Z4550,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2009,Z5586,Z2009,Z2009⟩,⟨Z2823,Z6725,Z2823,Z2823⟩,⟨Z3708,(R Z7266 u74 74),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3765,(R (R Z7411 u21 21) u85 85),(R (R Z87 u74 74) u82 82)⟩,⟨(R u96 Z1236 96),Z4606,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2035 48),Z5704,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2890 u118 118),(R (R Z6781 u21 21) u85 85),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z346,Z3998,(R Z7578 u89 89),Z346⟩,⟨(R u96 Z1458 96),Z4945,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2229,Z5852,Z2229,Z2229⟩,⟨Z3087,Z6897,Z3087,Z3087⟩⟩,⟨⟨(R u9 Z625 9),Z4210,(R Z7691 u89 89),(R u9 Z625 9)⟩,⟨(R u32 Z1631 32),Z5267,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2364 48),(R Z6175 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3261,(R Z7087 u82 82),Z3261,Z3261⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4406,Z7842,(R (R Z985 u67 67) u115 115)⟩,⟨Z1873,(R Z5454 u100 100),Z1873,Z1873⟩,⟨Z2665,Z6544,Z2665,Z2665⟩,⟨Z3540,(R (R Z7211 u74 74) u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3826,Z7446,(R u65 Z225 65)⟩,⟨Z1309,Z4670,Z1309,Z1309⟩,⟨Z2083,Z5739,Z2083,Z2083⟩,⟨Z2959,(R Z6807 u89 89),Z2959,Z2959⟩⟩,⟨⟨Z386,Z4050,Z7619,Z386⟩,⟨(R (R Z1518 u85 85) u89 89),Z5068,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2260 48),Z5946,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3117,(R (R Z6948 u82 82) u89 89),Z3117,Z3117⟩⟩,⟨⟨Z676,Z4264,(R Z7712 u89 89),Z676⟩,⟨(R u96 Z1652 96),Z5323,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2432 112),(R Z6232 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3335,(R (R Z7114 u21 21) u85 85),Z3335,Z3335⟩⟩,⟨⟨Z1025,Z4454,Z1025,Z1025⟩,⟨(R u54 Z1930 54),Z5477,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u113 Z2718 113),Z6616,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3632,(R (R (R Z7232 u21 21) u74 74) u85 85),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z283,Z3859,(R (R (R Z7504 u21 21) u82 82) u85 85),Z283⟩,⟨Z1369,Z4726,Z1369,Z1369⟩,⟨Z2145,(R Z5780 u100 100),Z2145,Z2145⟩,⟨(R Z2994 u121 121),(R (R Z6828 u21 21) u85 85),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z4096,(R (R Z7648 u21 21) u85 85),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u96 Z1556 96),(R Z5150 u100 100),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2311,Z6024,Z2311,Z2311⟩,⟨(R Z3153 u121 121),(R (R Z6979 u21 21) u85 85),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R Z746 u11 11),Z4306,Z7741,(R Z746 u11 11)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5398,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2473 112),(R Z6400 u82 82),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3401,Z7141,Z3401,Z3401⟩⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z4510,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z1978,Z5537,Z1978,Z1978⟩,⟨(R u54 (R Z2759 u50 50) 54),Z6696,(R u54 (R Z2759 u50 50) 54),(R u54 (R Z2759 u50 50) 54)⟩,⟨Z3661,(R Z7250 u74 74),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z299,Z3880,(R Z7533 u82 82),Z299⟩,⟨(R u32 Z1420 32),Z4810,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2203,Z5809,Z2203,Z2203⟩,⟨Z3044,Z6852,Z3044,Z3044⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4154,(R (R Z7670 u21 21) u85 85),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u32 Z1581 32),Z5188,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2340,Z6096,Z2340,Z2340⟩,⟨Z3211,(R (R Z7039 u74 74) u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4350,Z7796,(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5431,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2517 113),(R (R Z6488 u21 21) u85 85),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3464,(R Z7193 u74 74),Z3464,Z3464⟩⟩,⟨⟨Z1199,(R Z4562 u100 100),Z1199,Z1199⟩,⟨Z2015,Z5606,Z2015,Z2015⟩,⟨Z2833,(R (R Z6736 u21 21) u85 85),Z2833,Z2833⟩,⟨Z3721,(R Z7271 u74 74),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3773,(R (R Z7424 u21 21) u85 85),Z160⟩,⟨(R u96 Z1244 96),Z4622,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2044 48),(R Z5713 u100 100),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u49 Z2898 49),(R (R (R Z6794 u21 21) u82 82) u85 85),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R Z352 u67 67),(R Z4012 u100 100),(R Z7585 u89 89),(R Z352 u67 67)⟩,⟨Z1478,Z4959,Z1478,Z1478⟩,⟨(R u75 Z2234 75),Z5864,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3099,(R Z6904 u74 74),Z3099,Z3099⟩⟩,⟨⟨Z634,Z4222,(R Z7696 u89 89),Z634⟩,⟨(R u32 Z1638 32),Z5303,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2404 48),(R (R (R Z6188 u21 21) u74 74) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7098,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z992,Z4422,Z992,Z992⟩,⟨(R (R Z1897 u5 5) u33 33),Z5459,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R (R Z2675 u100 100) u115 115),Z6560,(R (R Z2675 u100 100) u115 115),(R (R Z2675 u100 100) u115 115)⟩,⟨Z3589,(R Z7218 u74 74),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3830,Z7454,(R u65 Z238 65)⟩,⟨Z1317,Z4686,Z1317,Z1317⟩,⟨(R u9 Z2096 9),Z5746,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R Z2968 u50 50),Z6811,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨Z395,Z4062,(R (R (R Z7634 u21 21) u85 85) u89 89),Z395⟩,⟨(R u32 Z1522 32),Z5091,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2274 112),Z5956,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3127,(R (R Z6959 u21 21) u85 85),Z3127,Z3127⟩⟩,⟨⟨Z694,Z4272,(R Z7717 u89 89),Z694⟩,⟨(R u96 Z1656 96),Z5370,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2436 112),Z6312,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3351,(R Z7119 u89 89),Z3351,Z3351⟩⟩,⟨⟨(R Z1037 u82 82),Z4468,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u54 Z1943 54),Z5483,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u54 Z2736 54),Z6632,(R u54 Z2736 54),(R u54 Z2736 54)⟩,⟨Z3639,(R (R (R Z7237 u21 21) u74 74) u85 85),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z287,Z3863,(R (R (R Z7509 u21 21) u82 82) u85 85),Z287⟩,⟨(R Z1383 u11 11),Z4763,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨Z2162,(R Z5785 u100 100),Z2162,Z2162⟩,⟨Z2999,(R Z6832 u89 89),Z2999,Z2999⟩⟩,⟨⟨Z471,Z4110,(R (R Z7652 u21 21) u85 85),Z471⟩,⟨(R u96 Z1560 96),Z5161,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2315,Z6044,Z2315,Z2315⟩,⟨Z3158,(R Z6985 u89 89),Z3158,Z3158⟩⟩,⟨⟨(R u75 Z761 75),Z4318,Z7753,(R u75 Z761 75)⟩,⟨Z1758,Z5412,Z1758,Z1758⟩,⟨(R u112 Z2481 112),Z6448,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3436,Z7148,Z3436,Z3436⟩⟩,⟨⟨Z1165,Z4522,Z1165,Z1165⟩,⟨Z1993,Z5555,Z1993,Z1993⟩,⟨Z2797,Z6712,Z2797,Z2797⟩,⟨Z3670,(R Z7255 u74 74),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z310,Z3884,(R Z7548 u82 82),Z310⟩,⟨(R u32 Z1430 32),(R Z4865 u100 100),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2212 u11 11),Z5814,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R (R Z3051 u115 115) u121 121),Z6867,(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨(R Z588 u11 11),Z4166,(R (R Z7675 u21 21) u85 85),(R Z588 u11 11)⟩,⟨(R u96 Z1601 96),Z5209,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2344 u110 110),(R (R Z6123 u21 21) u85 85),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3232,(R Z7043 u74 74),Z3232,Z3232⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4366,Z7817,(R u112 (R u96 Z823 96) 112)⟩,⟨Z1820,Z5435,Z1820,Z1820⟩,⟨(R u113 Z2551 113),(R Z6504 u89 89),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3489,(R Z7198 u74 74),Z3489,Z3489⟩⟩,⟨⟨(R u32 Z1206 32),(R Z4570 u100 100),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2019,Z5621,Z2019,Z2019⟩,⟨(R Z2838 u115 115),Z6744,(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3735,(R Z7276 u74 74),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R Z7282 u74 74),(R u65 Z23 65)⟩,⟨(R u32 Z1216 32),(R Z4588 u100 100),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2025,Z5648,Z2025,Z2025⟩,⟨Z2865,(R (R Z6753 u74 74) u89 89),Z2865,Z2865⟩⟩,⟨⟨Z330,Z3978,(R Z7561 u82 82),Z330⟩,⟨(R u96 Z1445 96),Z4903,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u75 Z2219 75),Z5833,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3075,Z6878,Z3075,Z3075⟩⟩,⟨⟨(R u75 Z601 75),Z4186,(R (R Z7684 u21 21) u85 85),(R u75 Z601 75)⟩,⟨(R u96 Z1606 96),Z5230,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2351 48),Z6136,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3248,Z7073,Z3248,Z3248⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z4382 u100 100),Z7827,(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1834,Z5440,Z1834,Z1834⟩,⟨Z2646,(R Z6528 u89 89),Z2646,Z2646⟩,⟨Z3498,(R (R (R (R Z7203 u21 21) u74 74) u82 82) u85 85),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z181,Z3810,(R (R Z7430 u21 21) u85 85),Z181⟩,⟨(R u9 Z1257 9),Z4642,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R u112 Z2058 112),Z5723,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u49 Z2908 49),(R Z6799 u82 82),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z377,Z4024,Z7593,Z377⟩,⟨(R Z1490 u21 21),(R Z5014 u100 100),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2247 48),Z5870,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3105,(R Z6913 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z660,Z4242,(R Z7702 u89 89),Z660⟩,⟨(R u96 Z1645 96),Z5308,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2409 48),(R Z6205 u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7106,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1010,Z4436,Z1010,Z1010⟩,⟨Z1912,(R Z5464 u100 100),Z1912,Z1912⟩,⟨Z2681,Z6588,Z2681,Z2681⟩,⟨Z3614,(R Z7224 u74 74),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z267,Z3847,(R (R Z7490 u82 82) u89 89),Z267⟩,⟨(R (R Z1355 u82 82) u89 89),Z4706,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R Z2130 u121 121),Z5751,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z2985,(R (R Z6820 u21 21) u85 85),Z2985,Z2985⟩⟩,⟨⟨Z404,Z4078,(R (R (R Z7640 u21 21) u85 85) u89 89),Z404⟩,⟨(R u32 Z1533 32),Z5137,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2292 u100 100),(R (R Z5984 u21 21) u85 85),(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3135,(R (R (R Z6971 u21 21) u85 85) u89 89),Z3135,Z3135⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4282,(R Z7728 u89 89),(R (R Z720 u74 74) u110 110)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5381 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2458 48),Z6336,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3384,Z7128,Z3384,Z3384⟩⟩,⟨⟨Z1095,Z4486,Z1095,Z1095⟩,⟨Z1963,Z5499,Z1963,Z1963⟩,⟨(R u54 Z2748 54),Z6652,(R u54 Z2748 54),(R u54 Z2748 54)⟩,⟨Z3647,(R (R Z7242 u74 74) u89 89),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z292,Z3873,(R (R Z7516 u82 82) u89 89),Z292⟩,⟨(R u75 Z1405 75),Z4800,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R Z2183 u110 110),Z5794,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3018,(R Z6838 u89 89),Z3018,Z3018⟩⟩,⟨⟨(R u75 Z545 75),Z4128,(R (R Z7661 u21 21) u85 85),(R u75 Z545 75)⟩,⟨(R u32 Z1574 32),Z5178,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2333,Z6063,Z2333,Z2333⟩,⟨(R u54 Z3175 54),Z7007,(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨(R u75 Z767 75),(R Z4332 u100 100),Z7770,(R u75 Z767 75)⟩,⟨Z1763,Z5417,Z1763,Z1763⟩,⟨(R u112 (R Z2487 u110 110) 112),(R (R Z6456 u21 21) u85 85),(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,⟨Z3454,Z7168,Z3454,Z3454⟩⟩,⟨⟨Z1191,Z4538,Z1191,Z1191⟩,⟨Z2004,Z5583,Z2004,Z2004⟩,⟨Z2815,(R Z6720 u89 89),Z2815,Z2815⟩,⟨Z3684,(R Z7262 u74 74),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3762,(R Z7291 u74 74),(R u65 Z62 65)⟩,⟨(R u96 Z1229 96),Z4598,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2029,(R Z5671 u100 100),Z2029,Z2029⟩,⟨Z2885,(R Z6761 u74 74),Z2885,Z2885⟩⟩,⟨⟨Z340,Z3988,(R (R Z7571 u21 21) u85 85),Z340⟩,⟨(R u96 Z1452 96),Z4926,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2226,Z5848,Z2226,Z2226⟩,⟨Z3081,(R (R Z6889 u21 21) u85 85),Z3081,Z3081⟩⟩,⟨⟨Z621,Z4202,(R Z7688 u89 89),Z621⟩,⟨(R u32 Z1627 32),Z5264,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2361 48),Z6159,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3254,(R Z7082 u82 82),Z3254,Z3254⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4394,Z7832,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1843,Z5446,Z1843,Z1843⟩,⟨(R (R Z2650 u50 50) u51 51),Z6536,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3506,(R (R Z7207 u74 74) u82 82),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z3821,(R Z7436 u89 89),(R (R Z190 u67 67) u100 100)⟩,⟨(R u9 Z1270 9),Z4658,(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨(R u112 Z2071 112),Z5731,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2946,(R Z6804 u82 82),Z2946,Z2946⟩⟩,⟨⟨Z382,Z4038,Z7603,Z382⟩,⟨(R (R Z1514 u85 85) u89 89),Z5056,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2254 48),Z5922,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3111,(R (R Z6934 u21 21) u85 85),Z3111,Z3111⟩⟩,⟨⟨(R Z669 u73 73),Z4258,(R Z7709 u89 89),(R Z669 u73 73)⟩,⟨(R u96 Z1649 96),Z5316,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2429 112),(R Z6221 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3328,(R (R Z7110 u21 21) u85 85),Z3328,Z3328⟩⟩,⟨⟨Z1022,Z4446,Z1022,Z1022⟩,⟨Z1922,(R Z5470 u100 100),Z1922,Z1922⟩,⟨(R u49 Z2692 49),Z6604,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3618,(R (R (R Z7229 u21 21) u74 74) u85 85),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z277,Z3854,(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),Z277⟩,⟨(R (R Z1359 u74 74) u82 82),Z4718,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2136,(R Z5765 u100 100),Z2136,Z2136⟩,⟨Z2991,(R (R Z6825 u21 21) u85 85),Z2991,Z2991⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z4086,(R (R Z7644 u21 21) u85 85),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u96 Z1547 96),Z5145,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2304,Z6008,Z2304,Z2304⟩,⟨Z3147,(R (R Z6975 u21 21) u85 85),Z3147,Z3147⟩⟩,⟨⟨Z739,Z4294,(R Z7732 u89 89),Z739⟩,⟨(R (R Z1733 u33 33) u50 50),Z5388,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2462 48),(R Z6380 u82 82),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3395,Z7135,Z3395,Z3395⟩⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z4498,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5506,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u54 (R Z2755 u50 50) 54),Z6668,(R u54 (R Z2755 u50 50) 54),(R u54 (R Z2755 u50 50) 54)⟩,⟨Z3656,(R (R Z7247 u74 74) u89 89),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z296,Z3877,(R Z7525 u82 82),Z296⟩,⟨(R u32 Z1414 32),Z4807,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R (R Z2188 u74 74) u110 110),Z5800,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3031,Z6842,Z3031,Z3031⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4142,(R (R Z7666 u21 21) u85 85),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u32 Z1578 32),Z5185,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2337,Z6076,Z2337,Z2337⟩,⟨(R Z3206 u118 118),Z7034,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4342,Z7781,(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5427,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u113 Z2509 113),(R (R Z6472 u21 21) u85 85),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3460,(R Z7189 u74 74),Z3460,Z3460⟩⟩,⟨⟨(R Z1196 u85 85),(R Z4554 u100 100),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2010,Z5597,Z2010,Z2010⟩,⟨Z2827,Z6729,Z2827,Z2827⟩,⟨Z3710,(R Z7268 u74 74),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3767,Z7421,Z141⟩,⟨(R u96 Z1238 96),Z4610,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2038 48),Z5706,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2891,Z6784,Z2891,Z2891⟩⟩,⟨⟨(R Z347 u67 67),Z4002,(R Z7580 u89 89),(R Z347 u67 67)⟩,⟨Z1463,Z4953,Z1463,Z1463⟩,⟨(R u75 Z2230 75),Z5853,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3092,Z6899,Z3092,Z3092⟩⟩,⟨⟨Z628,Z4212,(R Z7693 u89 89),Z628⟩,⟨(R u32 Z1633 32),Z5281,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2401,(R Z6176 u74 74),Z2401,Z2401⟩,⟨Z3262,(R Z7089 u82 82),Z3262,Z3262⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4410,Z7851,(R (R Z986 u67 67) u115 115)⟩,⟨(R Z1892 u33 33),Z5455,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2667,Z6548,Z2667,Z2667⟩,⟨Z3561,(R (R Z7212 u74 74) u82 82),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3827,Z7449,(R u65 Z227 65)⟩,⟨Z1312,Z4674,Z1312,Z1312⟩,⟨Z2084,Z5743,Z2084,Z2084⟩,⟨Z2962,Z6808,Z2962,Z2962⟩⟩,⟨⟨Z389,Z4054,Z7621,Z389⟩,⟨Z1519,Z5071,Z1519,Z1519⟩,⟨(R u48 Z2261 48),Z5950,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3118,(R Z6953 u82 82),Z3118,Z3118⟩⟩,⟨⟨Z678,Z4266,(R Z7714 u89 89),Z678⟩,⟨(R u96 Z1653 96),(R Z5363 u100 100),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2433 112),(R (R Z6302 u21 21) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3337,(R (R Z7115 u21 21) u85 85),Z3337,Z3337⟩⟩,⟨⟨Z1034,Z4458,Z1034,Z1034⟩,⟨Z1931,Z5478,Z1931,Z1931⟩,⟨(R u113 Z2719 113),Z6620,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3633,(R (R (R Z7234 u21 21) u74 74) u85 85),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z284,Z3860,(R (R (R Z7505 u21 21) u82 82) u85 85),Z284⟩,⟨Z1371,Z4730,Z1371,Z1371⟩,⟨Z2146,(R Z5781 u100 100),Z2146,Z2146⟩,⟨(R Z2995 u121 121),(R Z6829 u89 89),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R (R u9 Z429 9) u11 11),Z4098,(R (R Z7649 u21 21) u85 85),(R (R u9 Z429 9) u11 11)⟩,⟨(R u96 Z1557 96),(R Z5154 u100 100),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2312,Z6028,Z2312,Z2312⟩,⟨(R Z3154 u121 121),(R (R Z6980 u21 21) u85 85),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R Z747 u11 11),Z4310,Z7747,(R Z747 u11 11)⟩,⟨Z1755,Z5399,Z1755,Z1755⟩,⟨(R u112 Z2474 112),(R (R Z6402 u21 21) u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3432,Z7143,Z3432,Z3432⟩⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z4512,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z1988,Z5538,Z1988,Z1988⟩,⟨Z2787,Z6700,Z2787,Z2787⟩,⟨Z3663,(R Z7251 u74 74),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z300,Z3881,(R Z7535 u82 82),Z300⟩,⟨(R u32 Z1424 32),Z4811,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2206,Z5811,Z2206,Z2206⟩,⟨(R (R Z3046 u115 115) u121 121),Z6857,(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z565,Z4158,(R (R Z7671 u21 21) u85 85),Z565⟩,⟨(R u32 Z1582 32),Z5189,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2341,Z6100,Z2341,Z2341⟩,⟨Z3222,(R Z7040 u74 74),Z3222,Z3222⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4354,Z7799,(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1812 u100 100) u115 115),Z5432,(R (R Z1812 u100 100) u115 115),(R (R Z1812 u100 100) u115 115)⟩,⟨(R u113 Z2520 113),(R (R Z6492 u21 21) u85 85),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3465,(R Z7194 u74 74),Z3465,Z3465⟩⟩,⟨⟨(R Z1200 u85 85),(R Z4564 u100 100),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2016,(R Z5613 u100 100),Z2016,Z2016⟩,⟨(R Z2834 u115 115),Z6738,(R Z2834 u115 115),(R Z2834 u115 115)⟩,⟨Z3724,(R Z7272 u74 74),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3774,(R (R Z7425 u21 21) u85 85),Z161⟩,⟨(R u96 Z1245 96),Z4626,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2045 48),(R Z5715 u100 100),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u49 Z2901 49),(R (R Z6795 u82 82) u89 89),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z353,Z4014,(R Z7586 u89 89),Z353⟩,⟨Z1482,Z4962,Z1482,Z1482⟩,⟨(R u75 Z2235 75),Z5865,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3100,(R (R (R Z6905 u21 21) u74 74) u85 85),Z3100,Z3100⟩⟩,⟨⟨(R u9 Z637 9),Z4226,(R Z7697 u89 89),(R u9 Z637 9)⟩,⟨(R u32 Z1640 32),Z5304,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2405 48),(R (R Z6192 u74 74) u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7099,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z993,Z4426,Z993,Z993⟩,⟨Z1899,Z5460,Z1899,Z1899⟩,⟨(R Z2676 u115 115),Z6564,(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3591,(R Z7219 u74 74),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z247,Z3831,Z7455,Z247⟩,⟨Z1325,Z4690,Z1325,Z1325⟩,⟨(R u9 Z2099 9),Z5747,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨(R Z2970 u50 50),Z6812,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z398,Z4066,(R (R (R Z7635 u21 21) u85 85) u89 89),Z398⟩,⟨(R u32 Z1523 32),Z5093,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2275 112),(R Z5963 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3130,(R Z6960 u89 89),Z3130,Z3130⟩⟩,⟨⟨Z695,(R Z4274 u100 100),(R Z7719 u89 89),Z695⟩,⟨(R u96 Z1657 96),(R Z5374 u100 100),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2437 112),Z6315,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3372,(R Z7120 u89 89),Z3372,Z3372⟩⟩,⟨⟨(R Z1038 u82 82),Z4470,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1946,Z5484,Z1946,Z1946⟩,⟨(R u54 Z2737 54),Z6640,(R u54 Z2737 54),(R u54 Z2737 54)⟩,⟨Z3641,(R (R Z7238 u74 74) u89 89),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z288,Z3864,(R (R (R Z7510 u21 21) u82 82) u85 85),Z288⟩,⟨(R u75 Z1394 75),Z4768,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2164,(R Z5786 u100 100),Z2164,Z2164⟩,⟨Z3000,(R Z6833 u89 89),Z3000,Z3000⟩⟩,⟨⟨Z472,Z4114,(R (R Z7653 u21 21) u85 85),Z472⟩,⟨(R u96 Z1561 96),Z5163,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2317,(R Z6046 u82 82),Z2317,Z2317⟩,⟨(R u54 Z3163 54),(R Z6986 u89 89),(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨(R u75 Z762 75),Z4320,Z7755,(R u75 Z762 75)⟩,⟨(R Z1759 u100 100),Z5413,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u112 Z2482 112),(R (R (R Z6449 u21 21) u85 85) u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3437,Z7154,Z3437,Z3437⟩⟩,⟨⟨Z1167,Z4526,Z1167,Z1167⟩,⟨Z1996,Z5557,Z1996,Z1996⟩,⟨Z2807,(R Z6714 u74 74),Z2807,Z2807⟩,⟨Z3675,(R Z7256 u74 74),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z320,Z3885,(R Z7549 u82 82),Z320⟩,⟨(R u32 Z1431 32),Z4872,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2213 u11 11),Z5816,(R Z2213 u11 11),(R Z2213 u11 11)⟩,⟨Z3052,Z6870,Z3052,Z3052⟩⟩,⟨⟨(R Z590 u11 11),Z4170,(R (R Z7676 u21 21) u85 85),(R Z590 u11 11)⟩,⟨(R u96 Z1602 96),Z5211,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2345 u110 110),(R (R Z6124 u21 21) u85 85),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3233,(R Z7044 u74 74),Z3233,Z3233⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4368,Z7819,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1821,Z5436,Z1821,Z1821⟩,⟨(R u113 Z2556 113),(R Z6508 u89 89),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3491,(R Z7199 u74 74),Z3491,Z3491⟩⟩,⟨⟨(R u32 Z1209 32),(R Z4574 u100 100),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2021,Z5634,Z2021,Z2021⟩,⟨(R Z2839 u115 115),(R Z6749 u74 74),(R Z2839 u115 115),(R Z2839 u115 115)⟩,⟨Z3737,(R Z7277 u74 74),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3759,(R Z7287 u74 74),(R u65 Z29 65)⟩,⟨(R u32 Z1218 32),Z4590,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2026,Z5649,Z2026,Z2026⟩,⟨Z2872,(R Z6754 u74 74),Z2872,Z2872⟩⟩,⟨⟨Z334,Z3982,(R (R (R Z7567 u21 21) u85 85) u89 89),Z334⟩,⟨(R u96 Z1446 96),Z4910,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2223,Z5835,Z2223,Z2223⟩,⟨Z3077,Z6883,Z3077,Z3077⟩⟩,⟨⟨(R Z617 u74 74),Z4190,(R (R Z7685 u21 21) u85 85),(R Z617 u74 74)⟩,⟨(R u96 Z1607 96),Z5257,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2352 48),Z6148,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3249,Z7074,Z3249,Z3249⟩⟩,⟨⟨Z936,(R Z4384 u100 100),Z7828,Z936⟩,⟨Z1837,Z5441,Z1837,Z1837⟩,⟨Z2647,(R Z6532 u89 89),Z2647,Z2647⟩,⟨Z3500,(R (R (R Z7204 u74 74) u82 82) u89 89),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z184,Z3813,(R (R Z7431 u21 21) u85 85),Z184⟩,⟨(R u9 Z1260 9),Z4646,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R u112 Z2064 112),Z5727,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u49 Z2910 49),(R Z6800 u82 82),(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩,⟨⟨Z378,Z4026,Z7594,Z378⟩,⟨Z1502,Z5025,Z1502,Z1502⟩,⟨(R u48 Z2248 48),Z5871,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3106,(R Z6914 u74 74),Z3106,Z3106⟩⟩,⟨⟨(R Z665 u73 73),Z4246,(R Z7705 u89 89),(R Z665 u73 73)⟩,⟨(R u96 Z1646 96),Z5309,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2410 48),(R Z6208 u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7107 u21 21) u85 85) u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1014,Z4438,Z1014,Z1014⟩,⟨Z1918,(R Z5467 u100 100),Z1918,Z1918⟩,⟨(R u54 (R u49 Z2682 49) 54),Z6592,(R u54 (R u49 Z2682 49) 54),(R u54 (R u49 Z2682 49) 54)⟩,⟨Z3615,(R Z7226 u74 74),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3848,(R Z7491 u82 82),(R (R Z270 u2 2) u5 5)⟩,⟨(R (R Z1356 u74 74) u89 89),Z4710,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z5757 u100 100),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z2986,(R (R Z6821 u21 21) u85 85),Z2986,Z2986⟩⟩,⟨⟨Z405,Z4080,(R (R (R Z7641 u21 21) u85 85) u89 89),Z405⟩,⟨(R u32 Z1534 32),Z5140,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2295,Z5992,Z2295,Z2295⟩,⟨Z3139,(R (R Z6972 u21 21) u85 85),Z3139,Z3139⟩⟩,⟨⟨(R Z721 u110 110),Z4286,(R Z7729 u89 89),(R Z721 u110 110)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5383,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2459 48),(R Z6352 u82 82),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3392,Z7129,Z3392,Z3392⟩⟩,⟨⟨Z1112,Z4490,Z1112,Z1112⟩,⟨(R (R Z1971 u110 110) u118 118),Z5501,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u54 Z2749 54),Z6660,(R u54 Z2749 54),(R u54 Z2749 54)⟩,⟨Z3649,(R (R Z7244 u74 74) u89 89),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z293,Z3874,(R (R Z7520 u82 82) u89 89),Z293⟩,⟨(R u75 Z1406 75),Z4802,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R (R Z2184 u74 74) u110 110),Z5797,(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨(R Z3020 u51 51),Z6839,(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨(R u75 Z548 75),Z4130,(R (R Z7663 u21 21) u85 85),(R u75 Z548 75)⟩,⟨(R u32 Z1575 32),Z5179,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2334,Z6064,Z2334,Z2334⟩,⟨Z3181,Z7020,Z3181,Z3181⟩⟩,⟨⟨(R u75 Z768 75),Z4334,Z7774,(R u75 Z768 75)⟩,⟨Z1765,Z5418,Z1765,Z1765⟩,⟨(R u49 Z2499 49),(R (R Z6460 u21 21) u85 85),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3455,Z7170,Z3455,Z3455⟩⟩,⟨⟨Z1193,Z4542,Z1193,Z1193⟩,⟨Z2006,Z5584,Z2006,Z2006⟩,⟨Z2821,Z6721,Z2821,Z2821⟩,⟨Z3703,(R Z7263 u74 74),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3763,(R (R (R Z7399 u21 21) u82 82) u85 85),(R u65 Z65 65)⟩,⟨(R u96 Z1232 96),Z4602,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2030,Z5679,Z2030,Z2030⟩,⟨(R Z2887 u118 118),(R Z6762 u74 74),(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨Z341,Z3990,(R (R Z7574 u21 21) u85 85),Z341⟩,⟨(R u96 Z1456 96),Z4932,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2227,Z5849,Z2227,Z2227⟩,⟨Z3082,(R Z6890 u89 89),Z3082,Z3082⟩⟩,⟨⟨Z622,Z4204,(R Z7689 u89 89),Z622⟩,⟨(R u32 Z1628 32),Z5265,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2362 48),Z6160,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3258,(R (R (R Z7083 u21 21) u82 82) u85 85),Z3258,Z3258⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4398,Z7837,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1844,Z5450,Z1844,Z1844⟩,⟨(R (R Z2651 u50 50) u51 51),Z6540,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3510,(R (R Z7208 u74 74) u82 82),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),Z3823,(R Z7443 u89 89),(R (R Z191 u67 67) u100 100)⟩,⟨(R Z1276 u17 17),Z4662,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨(R u112 Z2076 112),Z5733,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2947,(R Z6805 u82 82),Z2947,Z2947⟩⟩,⟨⟨Z383,Z4042,Z7604,Z383⟩,⟨(R Z1516 u85 85),Z5058,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2255 48),Z5930,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3112,Z6937,Z3112,Z3112⟩⟩,⟨⟨(R Z670 u73 73),Z4260,(R Z7710 u89 89),(R Z670 u73 73)⟩,⟨(R u96 Z1650 96),(R Z5317 u100 100),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2430 112),(R Z6224 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3331,(R (R Z7111 u21 21) u85 85),Z3331,Z3331⟩⟩,⟨⟨Z1023,Z4450,Z1023,Z1023⟩,⟨Z1923,Z5473,Z1923,Z1923⟩,⟨(R u49 Z2693 49),Z6608,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3619,(R (R (R Z7230 u21 21) u74 74) u85 85),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z281,Z3855,(R (R (R Z7502 u21 21) u82 82) u85 85),Z281⟩,⟨Z1360,Z4720,Z1360,Z1360⟩,⟨Z2141,(R Z5766 u100 100),Z2141,Z2141⟩,⟨Z2992,(R (R Z6826 u21 21) u85 85),Z2992,Z2992⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z4090,(R (R Z7645 u21 21) u85 85),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u96 Z1548 96),Z5146,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2305,Z6016,Z2305,Z2305⟩,⟨Z3151,(R (R Z6976 u21 21) u85 85),Z3151,Z3151⟩⟩,⟨⟨Z740,Z4298,Z7734,Z740⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5393,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2463 48),(R Z6388 u82 82),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3397,Z7138,Z3397,Z3397⟩⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z4502,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5508,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u54 (R Z2756 u50 50) 54),Z6672,(R u54 (R Z2756 u50 50) 54),(R u54 (R Z2756 u50 50) 54)⟩,⟨Z3658,(R Z7248 u74 74),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z297,Z3878,(R Z7527 u82 82),Z297⟩,⟨(R u32 Z1418 32),Z4808,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2189,Z5803,Z2189,Z2189⟩,⟨Z3032,Z6844,Z3032,Z3032⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4146,(R (R Z7667 u21 21) u85 85),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u32 Z1579 32),Z5186,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2338,Z6080,Z2338,Z2338⟩,⟨(R (R Z3208 u110 110) u118 118),Z7036,(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4344,Z7783,(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5429,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2510 113),(R (R Z6480 u21 21) u85 85),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3462,(R (R (R Z7190 u21 21) u74 74) u85 85),Z3462,Z3462⟩⟩,⟨⟨(R Z1197 u85 85),(R Z4556 u100 100),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2013,Z5603,Z2013,Z2013⟩,⟨Z2828,(R Z6734 u82 82),Z2828,Z2828⟩,⟨Z3716,(R Z7269 u74 74),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3769,Z7422,Z158⟩,⟨(R u96 Z1241 96),Z4614,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2039 48),Z5707,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2892 u118 118),Z6787,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R Z348 u67 67),Z4006,(R Z7582 u89 89),(R Z348 u67 67)⟩,⟨Z1466,Z4955,Z1466,Z1466⟩,⟨(R u75 Z2231 75),Z5859,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3093,(R Z6902 u74 74),Z3093,Z3093⟩⟩,⟨⟨(R u9 Z630 9),(R Z4214 u100 100),(R Z7694 u89 89),(R u9 Z630 9)⟩,⟨(R u32 Z1634 32),Z5283,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2402 48),(R (R (R Z6185 u21 21) u74 74) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3264,(R Z7091 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4414,Z7852,(R (R Z988 u67 67) u115 115)⟩,⟨(R (R Z1894 u5 5) u33 33),Z5456,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2669,Z6556,Z2669,Z2669⟩,⟨Z3564,(R (R (R Z7215 u21 21) u74 74) u85 85),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3828,Z7452,(R u65 Z231 65)⟩,⟨Z1315,Z4678,Z1315,Z1315⟩,⟨(R u9 Z2087 9),Z5744,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨Z2965,Z6809,Z2965,Z2965⟩⟩,⟨⟨Z391,Z4058,Z7629,Z391⟩,⟨(R u32 Z1520 32),Z5072,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2266,Z5951,Z2266,Z2266⟩,⟨Z3121,(R Z6956 u82 82),Z3121,Z3121⟩⟩,⟨⟨Z692,Z4268,(R Z7715 u89 89),Z692⟩,⟨(R u96 Z1654 96),Z5368,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2434 112),(R (R Z6304 u21 21) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3339,(R (R Z7116 u21 21) u85 85),Z3339,Z3339⟩⟩,⟨⟨Z1035,Z4462,Z1035,Z1035⟩,⟨(R u54 Z1934 54),Z5479,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u113 Z2724 113),Z6624,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3635,(R (R (R Z7235 u21 21) u74 74) u85 85),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z285,Z3861,(R (R (R Z7506 u21 21) u82 82) u85 85),Z285⟩,⟨Z1373,Z4732,Z1373,Z1373⟩,⟨Z2156,(R Z5783 u100 100),Z2156,Z2156⟩,⟨(R Z2996 u121 121),(R Z6830 u89 89),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨(R u9 Z462 9),Z4102,(R (R Z7650 u21 21) u85 85),(R u9 Z462 9)⟩,⟨(R u96 Z1558 96),Z5158,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2313,(R Z6035 u74 74),Z2313,Z2313⟩,⟨(R Z3156 u121 121),(R (R Z6981 u21 21) u85 85),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z748,Z4312,Z7748,Z748⟩,⟨Z1756,Z5408,Z1756,Z1756⟩,⟨(R u112 Z2475 112),(R (R Z6404 u21 21) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3433,Z7145,Z3433,Z3433⟩⟩,⟨⟨Z1148,(R Z4514 u100 100),Z1148,Z1148⟩,⟨Z1989,Z5541,Z1989,Z1989⟩,⟨Z2795,Z6704,Z2795,Z2795⟩,⟨Z3665,(R Z7253 u74 74),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z308,Z3882,(R Z7536 u82 82),Z308⟩,⟨(R u32 Z1425 32),Z4848,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2210,Z5812,Z2210,Z2210⟩,⟨(R (R Z3047 u115 115) u121 121),Z6859,(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z580,Z4162,(R (R Z7672 u21 21) u85 85),Z580⟩,⟨(R u96 Z1599 96),Z5192,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2342 u110 110),(R Z6104 u74 74),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3223,(R (R (R Z7041 u21 21) u74 74) u85 85),Z3223,Z3223⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4358,Z7804,(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u115 115),(R Z5433 u100 100),(R (R (R Z1814 u67 67) u100 100) u115 115),(R (R (R Z1814 u67 67) u100 100) u115 115)⟩,⟨(R (R (R u113 Z2521 113) u115 115) u121 121),(R Z6496 u89 89),(R (R (R u113 Z2521 113) u115 115) u121 121),(R (R (R u113 Z2521 113) u115 115) u121 121)⟩,⟨Z3467,(R Z7195 u74 74),Z3467,Z3467⟩⟩,⟨⟨Z1201,(R Z4566 u100 100),Z1201,Z1201⟩,⟨Z2017,(R Z5614 u100 100),Z2017,Z2017⟩,⟨(R Z2835 u115 115),Z6739,(R Z2835 u115 115),(R Z2835 u115 115)⟩,⟨Z3726,(R Z7274 u74 74),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3793,(R (R Z7426 u21 21) u85 85),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1247 96),Z4630,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2047 48),Z5720,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u49 Z2902 49),(R Z6796 u82 82),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z354,Z4016,(R Z7587 u89 89),Z354⟩,⟨Z1485,Z5001,Z1485,Z1485⟩,⟨Z2236,Z5866,Z2236,Z2236⟩,⟨Z3101,(R Z6907 u74 74),Z3101,Z3101⟩⟩,⟨⟨Z647,Z4230,(R Z7698 u89 89),Z647⟩,⟨(R u32 Z1642 32),Z5305,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2406 48),(R Z6193 u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7101,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z999,(R Z4430 u100 100),Z999,Z999⟩,⟨Z1901,Z5461,Z1901,Z1901⟩,⟨(R (R Z2677 u100 100) u115 115),Z6568,(R (R Z2677 u100 100) u115 115),(R (R Z2677 u100 100) u115 115)⟩,⟨Z3595,(R Z7220 u74 74),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z261,Z3832,Z7460,Z261⟩,⟨Z1327,Z4694,Z1327,Z1327⟩,⟨(R u9 Z2102 9),Z5748,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨(R Z2971 u50 50),Z6814,(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z400,Z4070,(R (R (R Z7636 u21 21) u85 85) u89 89),Z400⟩,⟨(R u32 Z1530 32),Z5098,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2280 112),(R Z5964 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3131,Z6965,Z3131,Z3131⟩⟩,⟨⟨Z697,(R Z4276 u100 100),(R Z7720 u89 89),Z697⟩,⟨(R u96 Z1658 96),(R Z5377 u100 100),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2453,Z6320,Z2453,Z2453⟩,⟨Z3375,(R Z7122 u89 89),Z3375,Z3375⟩⟩,⟨⟨(R Z1039 u82 82),(R Z4474 u100 100),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1951,Z5486,Z1951,Z1951⟩,⟨(R u54 Z2742 54),Z6641,(R u54 Z2742 54),(R u54 Z2742 54)⟩,⟨Z3642,(R (R Z7239 u74 74) u89 89),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z289,Z3866,(R (R (R Z7511 u21 21) u82 82) u85 85),Z289⟩,⟨(R u75 Z1396 75),Z4773,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2165,(R Z5787 u100 100),Z2165,Z2165⟩,⟨Z3005,(R Z6835 u89 89),Z3005,Z3005⟩⟩,⟨⟨Z475,Z4118,(R (R Z7654 u21 21) u85 85),Z475⟩,⟨Z1570,Z5167,Z1570,Z1570⟩,⟨Z2318,(R Z6048 u82 82),Z2318,Z2318⟩,⟨Z3165,(R Z6989 u89 89),Z3165,Z3165⟩⟩,⟨⟨(R u75 Z763 75),Z4322,Z7757,(R u75 Z763 75)⟩,⟨(R Z1760 u100 100),Z5414,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u112 Z2483 112),(R (R (R Z6450 u21 21) u85 85) u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3439,Z7159,Z3439,Z3439⟩⟩,⟨⟨(R Z1172 u21 21),Z4530,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1998,Z5563,Z1998,Z1998⟩,⟨(R Z2808 u51 51),(R Z6717 u82 82),(R Z2808 u51 51),(R Z2808 u51 51)⟩,⟨Z3679,(R Z7257 u74 74),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3886,(R Z7553 u82 82),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1432 32),Z4874,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2214 u11 11),Z5819,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3054,Z6871,Z3054,Z3054⟩⟩,⟨⟨Z591,Z4174,(R (R Z7677 u21 21) u85 85),Z591⟩,⟨(R u96 Z1603 96),Z5213,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z2346 u110 110),(R Z6127 u89 89),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3234,(R Z7049 u74 74),Z3234,Z3234⟩⟩,⟨⟨Z894,Z4370,Z7820,Z894⟩,⟨Z1822,Z5437,Z1822,Z1822⟩,⟨(R (R Z2574 u82 82) u118 118),(R Z6512 u89 89),(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,⟨Z3493,(R Z7200 u74 74),Z3493,Z3493⟩⟩,⟨⟨(R u32 Z1210 32),(R Z4578 u100 100),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2022,Z5636,Z2022,Z2022⟩,⟨Z2840,(R (R Z6750 u74 74) u82 82),Z2840,Z2840⟩,⟨Z3739,(R Z7279 u74 74),Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42399 ok42399)
