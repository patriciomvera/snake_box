import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s17212 : Store4 := (node (node (node (node (node (lf 17314627594) (lf 16711622825) (lf 122060556402896) (lf 3309935)) (node (lf 9961593097067841052682) (lf 12101532530700077023240) (lf 1144046262788374734) (lf 1080976068271767619)) (node (lf 10404369013426501148682) (lf 14027448521) (lf 1121531563521933496) (lf 130851414065166)) (node (lf 12684992653) (lf 16711885001) (lf 3293463) (lf 1900648))) (node (node (lf 1188989886728962057) (lf 12685058221) (lf 62129453998121) (lf 3277179)) (node (lf 79724190736521) (lf 99740291233317385788735498) (lf 16443662547) (lf 7822230222052832739358)) (node (lf 87421577519247) (lf 133605092909203) (lf 9372081034555501002938) (lf 135249997512726)) (node (lf 1071961176664227982) (lf 122610245066907) (lf 3162419) (lf 137454523727976))) (node (node (lf 5033271307) (lf 12819226783) (lf 1117024664621220008) (lf 837756396606275614)) (node (lf 47830836387863) (lf 120960239378634) (lf 136905641074869) (lf 84671522357256)) (node (lf 125356406571140) (lf 1761367) (lf 140204578889919) (lf 134150754304026)) (node (lf 7852204085) (lf 16980353243) (lf 3195211) (lf 137454523727976))) (node (node (lf 112709673787525) (lf 1663171) (lf 8389238829) (lf 1080959575597277230)) (node (lf 963870386419851410) (lf 131405532717255) (lf 140204444672183) (lf 137448349712396)) (node (lf 11879653543) (lf 135804116164759) (lf 3326211) (lf 135251071254566)) (node (lf 135802505322647) (lf 14967070927) (lf 3514795) (lf 135802505322647)))) (node (node (node (lf 1204363) (lf 138001394393243) (lf 1990885) (lf 3309941)) (node (lf 113809185431691) (lf 119310502125705) (lf 1144045712696787118) (lf 1144030862041055299)) (node (lf 8043492070650799079562) (lf 16174948557) (lf 2056315) (lf 8560181040999756775438)) (node (lf 11142328850567662002190) (lf 67626072694859) (lf 3277083) (lf 2048122))) (node (node (lf 110512261111941) (lf 16980091053) (lf 1621361843598065704) (lf 3383707)) (node (lf 936845489248256136) (lf 129207314784459) (lf 2007157) (lf 6863008546213539004462)) (node (lf 855771350710796430) (lf 8929188018558074372242) (lf 2072701) (lf 115458787917846)) (node (lf 11879702673) (lf 138003407855771) (lf 3326259) (lf 137455329034356))) (node (node (lf 9597722763) (lf 1564861) (lf 876619) (lf 1134993975838007326)) (node (lf 1252047979033067543) (lf 1695823) (lf 9298276040563618513076) (lf 130851011411976)) (node (lf 161631833489447) (lf 65426780905495) (lf 1148555360443547838) (lf 111061009776666)) (node (lf 16443220149) (lf 14832803997) (lf 3162451) (lf 137455329034356))) (node (node (lf 6346382602072256233604) (lf 1468216364308684866) (lf 69826572574799) (lf 837769590745808950)) (node (lf 119307280507017) (lf 131406606491847) (lf 1144050661371822294) (lf 84671925010446)) (node (lf 97318121824393) (lf 9076770979996205891734) (lf 3293449) (lf 115459861659686)) (node (lf 1107989974287310998) (lf 17114587351) (lf 3260771) (lf 1107989974287310998)))) (node (node (node (lf 9463472261) (lf 137451571470490) (lf 1990851) (lf 3277175)) (node (lf 113811198828687) (lf 1044949476249747592) (lf 132507191877809) (lf 1144046255204073539)) (node (lf 10478164998020038606860) (lf 16174948497) (lf 13946306041455445885018) (lf 84672461881366)) (node (lf 105015105872015) (lf 104576584825608357357895706) (lf 3162407) (lf 127556905664586))) (node (node (lf 756688309946753156) (lf 4228243487) (lf 136905372803273) (lf 1143993478645571600)) (node (lf 14161240211) (lf 8043708269824413548682) (lf 139104933028083) (lf 9150512902146787754038)) (node (lf 999903581552427150) (lf 7852433491) (lf 139105000128700) (lf 135249997512726)) (node (lf 11879653521) (lf 9224371956933029675162) (lf 3162439) (lf 134153707094086))) (node (node (lf 13624270987) (lf 1548465) (lf 16846282987) (lf 783720897659125804)) (node (lf 118209782161559) (lf 61028197523471) (lf 9298276040562678857908) (lf 137448081276936)) (node (lf 11678318759) (lf 119311441748119) (lf 3195139) (lf 134150754304026)) (node (lf 7986405415) (lf 9298154428528259072156) (lf 3293523) (lf 8781695125257353756746))) (node (node (lf 1171471) (lf 963883583378350274) (lf 13503584177088541573198) (lf 954865381221621818)) (node (lf 118759605084296) (lf 8781587041621250719886) (lf 1144050111280234678) (lf 111060204470286)) (node (lf 128104447402121) (lf 5973385289) (lf 3293455) (lf 135251071254566)) (node (lf 12416639157) (lf 17114587295) (lf 3211625) (lf 12416639157)))) (node (node (node (lf 40134926082057) (lf 12685107381) (lf 2007269) (lf 3187075)) (node (lf 927837191354318991) (lf 50033081278475) (lf 1085498367650955440) (lf 8855392002071987912728)) (node (lf 120958896808076) (lf 1522266157846519874) (lf 140204578857179) (lf 111060741341206)) (node (lf 855780697969049742) (lf 138003542139083) (lf 3309863) (lf 137452510462026))) (node (node (lf 900812294652559497) (lf 17114325179) (lf 1117024664621449416) (lf 1144021517937393688)) (node (lf 151738242203672) (lf 1679437) (lf 139104933028053) (lf 8855392028460266979400)) (node (lf 98967590600836) (lf 120960776315090) (lf 2089087) (lf 1261594)) (node (lf 20535754804) (lf 8389369947) (lf 3342663) (lf 135253487173706))) (node (node (lf 9887797121271134789642) (lf 581699) (lf 7584178253) (lf 1144008871808360492)) (node (lf 819742003801809042) (lf 131405666967751) (lf 1684415537923154006) (lf 108861046964236)) (node (lf 26940786663433) (lf 122609976631495) (lf 3260675) (lf 111061815083046)) (node (lf 135802102669479) (lf 8523604055) (lf 3359067) (lf 135802102669479))) (node (node (lf 43432789794827) (lf 1646665) (lf 132507192090799) (lf 1116994970222878778)) (node (lf 50031738724379) (lf 7583965261) (lf 136905775554777) (lf 135249460641806)) (node (lf 15637881001) (lf 14564384921) (lf 3293461) (lf 9224443984833743274022)) (node (lf 12416622761) (lf 1827025) (lf 3162479) (lf 12416622761))))) (node (node (node (node (lf 1138821) (lf 16711622809) (lf 876611) (lf 3482023)) (node (lf 9961593105863934074890) (lf 128107132035271) (lf 1144046262788374702) (lf 1135019264605519939)) (node (lf 87421711769747) (lf 16174948559) (lf 1121531563521802424) (lf 134149948997646)) (node (lf 103365905588364) (lf 14564270233) (lf 3326231) (lf 1949806))) (node (node (lf 84122371432581) (lf 12685058205) (lf 66527500509225) (lf 3309947)) (node (lf 97316511015053) (lf 120410416455883) (lf 16846348531) (lf 8855247890182446678046)) (node (lf 105014032031887) (lf 133605361344659) (lf 9372081034554964132026) (lf 137449020801046)) (node (lf 3288719401) (lf 138003676356811) (lf 3195187) (lf 135255903092846))) (node (node (lf 1812062219) (lf 17114325167) (lf 1925227) (lf 927828389891956766)) (node (lf 47832447000599) (lf 114362968260748) (lf 139104664461525) (lf 91268592222216)) (node (lf 1368103) (lf 65426781003847) (lf 140204578824383) (lf 135250265948186)) (node (lf 7852236853) (lf 14832853149) (lf 3244363) (lf 134156391448686))) (node (node (lf 112711552868493) (lf 1728707) (lf 1639378441600843852) (lf 1135002771931029550)) (node (lf 1253401) (lf 113813078204559) (lf 136905775308983) (lf 137448349712396)) (node (lf 12416524455) (lf 135804653068487) (lf 3350935) (lf 137450094542886)) (node (lf 135801968320663) (lf 17114587355) (lf 3162467) (lf 135801968320663)))) (node (node (node (lf 1597579) (lf 138001528610971) (lf 1876163) (lf 3162487)) (node (lf 113811198713999) (lf 128106595147913) (lf 1974385) (lf 1080983764853276739)) (node (lf 8043618171440365453450) (lf 14027432081) (lf 69827377979483) (lf 8560199055398266290190)) (node (lf 97318524477583) (lf 50033349713947) (lf 3293467) (lf 111063962566726))) (node (node (lf 110511187435657) (lf 16980091037) (lf 136905372803301) (lf 711647910458277904)) (node (lf 936845489248239752) (lf 129206375243915) (lf 68727597867093) (lf 8855364992568851546158)) (node (lf 999886538786652302) (lf 8929206032956583854226) (lf 8389615733) (lf 127553416003606)) (node (lf 16174686383) (lf 138003407790235) (lf 3350935) (lf 137455463252086))) (node (node (lf 10403029131) (lf 1564857) (lf 8255299691) (lf 1144001175226966046)) (node (lf 1252047979033116695) (lf 61028197556295) (lf 9298276040563618382004) (lf 111059801817096)) (node (lf 161631833538599) (lf 103367511432038939215151126) (lf 1148555359906676926) (lf 115459056353306)) (node (lf 134153036562613) (lf 16980353229) (lf 3195219) (lf 137455463252086))) (node (node (lf 7526974222789667537028) (lf 1468220762355195970) (lf 69826572574767) (lf 1135007169977540662)) (node (lf 101165338640520) (lf 122609439662223) (lf 1144050661371822262) (lf 91268994875406)) (node (lf 128104984289447) (lf 9076798002144061472918) (lf 3326221) (lf 127554489745446)) (node (lf 1107986675685179542) (lf 14967038111) (lf 3309923) (lf 1107986675685179542)))) (node (node (node (lf 1122437) (lf 137451705688218) (lf 133056612303042) (lf 3309943)) (node (lf 783713206245908618) (lf 1044953874296258696) (lf 132507124957392) (lf 1144050653250650179)) (node (lf 121506572230797) (lf 1728595) (lf 13946297033705294348346) (lf 91269531746326)) (node (lf 131404458746023) (lf 121510733439179) (lf 3211559) (lf 130855440597066))) (node (node (lf 900803498022609028) (lf 12819325111) (lf 136905372803241) (lf 837753098071392280)) (node (lf 115459056910483) (lf 8634004080183119200394) (lf 139104664576213) (lf 9371909862027747311674)) (node (lf 12148121769) (lf 12544308438262711230546) (lf 1139548161054572732) (lf 137449020801046)) (node (lf 16174686377) (lf 9224371956933029609626) (lf 3211591) (lf 135253218738246))) (node (node (lf 13624369291) (lf 1515697) (lf 16040943819) (lf 918828887084392492)) (node (lf 100615985488019) (lf 114912858300615) (lf 2023543) (lf 78074720927756)) (node (lf 12215189671) (lf 135804250415303) (lf 3219847) (lf 135250265948186)) (node (lf 7986405399) (lf 6376087631) (lf 3342675) (lf 9224471026222716846154))) (node (node (lf 43432789811215) (lf 113263121064130) (lf 13503584177088541573166) (lf 963872580610580538)) (node (lf 1269787) (lf 8781650092566125265038) (lf 2039929) (lf 115458251046926)) (node (lf 11879653513) (lf 14564384981) (lf 3178773) (lf 137450094542886)) (node (lf 12416639145) (lf 1585318752055656528) (lf 3309929) (lf 12416639145)))) (node (node (node (lf 1188972293469110281) (lf 12685107373) (lf 1908841) (lf 3195259)) (node (lf 927837191354310794) (lf 58829174300683) (lf 132506722107568) (lf 7822131141761518780444)) (node (lf 1302559) (lf 120410953392339) (lf 140204578791643) (lf 127553416003606)) (node (lf 1071961176731410598) (lf 121510733373595) (lf 3326247) (lf 130855977467986))) (node (node (lf 1138699) (lf 12819292335) (lf 1117024664621449384) (lf 711654507528044572)) (node (lf 151738242203676) (lf 5167996941) (lf 139104933028021) (lf 76974940848136)) (node (lf 125356406571176) (lf 134154915848402) (lf 69827243729007) (lf 111061009776666)) (node (lf 20535787572) (lf 6241820749) (lf 3408201) (lf 137452510462026))) (node (node (lf 95117487743115) (lf 614467) (lf 8389533773) (lf 837765192699297838)) (node (lf 963857191877664914) (lf 114912858267791) (lf 1684415537923153974) (lf 111060070252556)) (node (lf 57727649128487) (lf 135804653068499) (lf 3285391) (lf 127554489745446)) (node (lf 135802102669463) (lf 6376054815) (lf 3318163) (lf 135802102669463))) (node (node (lf 43433863536651) (lf 57729259986953) (lf 132507191861423) (lf 1135009369000796218)) (node (lf 50031738740763) (lf 5436448785) (lf 136905775456441) (lf 137448483930126)) (node (lf 15637749897) (lf 14564368585) (lf 3326229) (lf 1622086)) (node (lf 12416622745) (lf 1810649) (lf 3211631) (lf 12416622745))))) (node (node (node (node (lf 1204357) (lf 1531963) (lf 23757406274) (lf 3178869)) (node (lf 9961593105864873598986) (lf 114912455614601) (lf 1080995317913600174) (lf 1080977167783411779)) (node (lf 120407194820755) (lf 14027448465) (lf 1121531562716496056) (lf 135249460641806)) (node (lf 1433647) (lf 16711884953) (lf 3195163) (lf 1998964))) (node (node (lf 92918464454789) (lf 16980091061) (lf 1621361844068098120) (lf 3416479)) (node (lf 114908697059469) (lf 129206509478091) (lf 16577880275) (lf 9297996769550045495326)) (node (lf 105014031999119) (lf 8929206034056162730178) (lf 9298289549712696230074) (lf 108861718052886)) (node (lf 11879702701) (lf 138003407855819) (lf 3277107) (lf 137454926381166))) (node (node (lf 5033287691) (lf 17114325151) (lf 909419) (lf 954849988058832926)) (node (lf 1252030385236410391) (lf 120960038027404) (lf 139104664461493) (lf 1114120)) (node (lf 30239724216359) (lf 47834326425623) (lf 140204310388927) (lf 137449289236506)) (node (lf 958517) (lf 14832804045) (lf 3293515) (lf 135255903092846))) (node (node (lf 112710479093893) (lf 1630279) (lf 1639371844128178220) (lf 1144009971319988270)) (node (lf 1677910025) (lf 122609439694991) (lf 140204310421687) (lf 82472901722126)) (node (lf 11342766217) (lf 135804116066455) (lf 3178761) (lf 108862791794726)) (node (lf 855785096552431766) (lf 14967070879) (lf 3195235) (lf 855785096552431766)))) (node (node (node (lf 1597587) (lf 104466222637210) (lf 1990891) (lf 3211639)) (node (lf 113810124955787) (lf 1044953874766045382) (lf 7584211049) (lf 1144034160575987779)) (node (lf 8043618172539877081226) (lf 16174948553) (lf 68727731871803) (lf 8781695092272004923406)) (node (lf 131403519221927) (lf 67626072694811) (lf 3375389) (lf 130855172161606))) (node (node (lf 110512261177481) (lf 4228341791) (lf 132506789388457) (lf 783705504496336912)) (node (lf 10403111059) (lf 129207314800843) (lf 1675405039931916340) (lf 8043735278220454035508)) (node (lf 999903581552459926) (lf 8929206034056095482002) (lf 139105067245757) (lf 130851950936086)) (node (lf 11879686289) (lf 9224371956933029675210) (lf 3375425) (lf 115462009143366))) (node (node (lf 13624254603) (lf 1564849) (lf 7449960523) (lf 837761894164414504)) (node (lf 118207768879251) (lf 43435743043599) (lf 9150688575524852891828) (lf 127552476479496)) (node (lf 100617059377319) (lf 119311441748167) (lf 1148553160883421374) (lf 127553684439066)) (node (lf 1499191) (lf 14832738461) (lf 3227987) (lf 8560199086184591867974))) (node (node (lf 7527046280383705464964) (lf 1468220762757849154) (lf 62129856700463) (lf 900822184887869498)) (node (lf 118759605084310) (lf 131405532684431) (lf 1117028513516011702) (lf 1163278)) (node (lf 101716168335497) (lf 9076798001593970114710) (lf 3211535) (lf 130853024677926)) (node (lf 1107989974220062870) (lf 17114587343) (lf 3342691) (lf 1107989974220062870)))) (node (node (node (lf 1155205) (lf 4094124085) (lf 16443580645) (lf 3342711)) (node (lf 927828394321764490) (lf 1044953874766045320) (lf 132507124957360) (lf 1144052852273938499)) (node (lf 121508719730829) (lf 1522263958689046594) (lf 13946306040904549089338) (lf 91269531746326)) (node (lf 131403384938639) (lf 138003542139091) (lf 3227943) (lf 134153975529546))) (node (node (lf 900812294115631236) (lf 12819325103) (lf 132506789159081) (lf 1116976278525206552)) (node (lf 5704687641) (lf 8634058123378647646346) (lf 139104664576181) (lf 9298140900131284402234)) (node (lf 12148088965) (lf 134704738771155) (lf 139104999932092) (lf 91269800181786)) (node (lf 16174686353) (lf 9224362949183415074970) (lf 3260743) (lf 137452242026566))) (node (node (lf 909811796654784651) (lf 104466222612656) (lf 16846250187) (lf 1080958476085649452)) (node (lf 118209782145171) (lf 131405666967755) (lf 69827109511255) (lf 84671790792716)) (node (lf 12215238823) (lf 119311441649815) (lf 3227907) (lf 137449289236506)) (node (lf 65424633159703) (lf 8523604059) (lf 3391829) (lf 65424633159703))) (node (node (lf 43433863553039) (lf 117661167575234) (lf 13503521126143666798638) (lf 981886979388497978)) (node (lf 50029859676187) (lf 8781650092016033906830) (lf 66528440393833) (lf 130851414065166)) (node (lf 15637815465) (lf 14564384969) (lf 3195157) (lf 8781559997477323096102)) (node (lf 12416639129) (lf 1827037) (lf 3342697) (lf 12416639129)))) (node (node (node (lf 1188989885655154697) (lf 12685107357) (lf 66528037642313) (lf 3219847)) (node (lf 1187857) (lf 99740291179273090748661770) (lf 16577896691) (lf 9297996768450533867548)) (node (lf 17044242358287) (lf 118211795902611) (lf 9372081034555501134042) (lf 130851950936086)) (node (lf 1071953480082833550) (lf 122610245066955) (lf 3457327) (lf 134154512400466))) (node (node (lf 1006739467) (lf 12819292319) (lf 1080992018976014504) (lf 1144000075715338268)) (node (lf 1237015) (lf 114912724082829) (lf 136905641205973) (lf 78074452492296)) (node (lf 125355869667460) (lf 134155184283858) (lf 14093884496544365527102) (lf 127553684439066)) (node (lf 20535787574) (lf 14832853205) (lf 3424585) (lf 130857453863016))) (node (node (lf 112709673787531) (lf 680003) (lf 8389533741) (lf 918829986596020270)) (node (lf 963870386017198226) (lf 131405666967695) (lf 1684412239320891446) (lf 130851279847436)) (node (lf 31338833174537) (lf 135804116164807) (lf 3293443) (lf 130853024677926)) (node (lf 105015642742935) (lf 8523603999) (lf 3440993) (lf 105015642742935))) (node (node (lf 43433863667727) (lf 12101532535098593321030) (lf 140203773485263) (lf 1144016568389754938)) (node (lf 10404368998033204142090) (lf 7583965201) (lf 136905641238745) (lf 108861181181966)) (node (lf 1417261) (lf 16711885013) (lf 3211543) (lf 1654858)) (node (lf 16711622837) (lf 1810641) (lf 3244399) (lf 16711622837))))) (node (node (node (node (lf 1597573) (lf 8254873627) (lf 1925349) (lf 3277173)) (node (lf 96216999387275) (lf 128107668906183) (lf 1144046262788145326) (lf 1144027563506122819)) (node (lf 6862900449933387776138) (lf 14027432137) (lf 1121530463204868280) (lf 137448483930126)) (node (lf 61026049777679) (lf 1794139) (lf 3244315) (lf 2015350))) (node (node (lf 110511187370117) (lf 12684992669) (lf 1621357445551554600) (lf 3359103)) (node (lf 936845489248256140) (lf 113813212455051) (lf 16846315731) (lf 9150666011339979096094)) (node (lf 122606218043535) (lf 8043744303020015894674) (lf 9372076526007534436538) (lf 111060741341206)) (node (lf 11879702697) (lf 120410684874907) (lf 3309875) (lf 135256305746036))) (node (node (lf 5033385995) (lf 1441185969646010416) (lf 1007723) (lf 1116979577060089886)) (node (lf 1252047977422454807) (lf 120960239378572) (lf 9298276040563618513108) (lf 111059801817096)) (node (lf 161631296618535) (lf 65426781003799) (lf 1148555360443678942) (lf 108861986488346)) (node (lf 16443187381) (lf 16980353237) (lf 3342667) (lf 135256305746036))) (node (node (lf 112711552966797) (lf 47834058006599) (lf 1957999) (lf 1080962874132160564)) (node (lf 101715094462601) (lf 131405532717199) (lf 140204310192311) (lf 84671925010446)) (node (lf 15637749927) (lf 9076798002144061571222) (lf 3211529) (lf 111061815083046)) (node (lf 1107989974287311014) (lf 14967038159) (lf 3228003) (lf 1107989974287311014)))) (node (node (node (lf 106662426919044) (lf 137451705696443) (lf 1925315) (lf 3252619)) (node (lf 113811198697611) (lf 972891882211819656) (lf 132507192074449) (lf 1135039055815114819)) (node (lf 1946378253) (lf 14027399313) (lf 69827243499579) (lf 84672461881366)) (node (lf 131403519221903) (lf 67626072629275) (lf 3490079) (lf 137452242026566))) (node (node (lf 110512261243017) (lf 8523341883) (lf 136904835899561) (lf 837748700024881168)) (node (lf 14161207443) (lf 8634058124478226456770) (lf 1675407238955171892) (lf 9150503894947532996662)) (node (lf 999903581552459918) (lf 1744981) (lf 139105000128732) (lf 134150485868566)) (node (lf 16174686381) (lf 8191345281055680184474) (lf 3473729) (lf 130855172161606))) (node (node (lf 10403045515) (lf 1548473) (lf 8255266891) (lf 1144006672785104936)) (node (lf 118208171548823) (lf 61028197556239) (lf 9298262528114529304756) (lf 130851011411976)) (node (lf 100067236446375) (lf 135804250415315) (lf 3162371) (lf 130852219371546)) (node (lf 3691307031) (lf 16980353181) (lf 3277139) (lf 8781695123058330501190))) (node (node (lf 7527046286980775231620) (lf 118211393167559) (lf 69826438094895) (lf 918836583665786938)) (node (lf 972878684850667656) (lf 8191291231262545068174) (lf 1144050661371592886) (lf 108861181181966)) (node (lf 128105521160359) (lf 1777753) (lf 3244303) (lf 134151559610406)) (node (lf 3825639465) (lf 14966972575) (lf 3178857) (lf 3825639465)))) (node (node (node (lf 40134926016521) (lf 8389107741) (lf 1908965) (lf 3449251)) (node (lf 927837190414786698) (lf 1663051) (lf 132507124760752) (lf 7822230218754297856024)) (node (lf 120958896808090) (lf 1522266157712302146) (lf 139105067032763) (lf 1228822)) (node (lf 131404458745999) (lf 121510733439131) (lf 3260711) (lf 135253487173706))) (node (node (lf 900812294652502148) (lf 12819325087) (lf 136904835670185) (lf 1143997876692082712)) (node (lf 151736094523416) (lf 8634058124478159274122) (lf 139104933028069) (lf 9372062984415078187066)) (node (lf 15369412777) (lf 134705007206611) (lf 139104597278908) (lf 91269800181786)) (node (lf 3959873589) (lf 9224371956382669815962) (lf 3293511) (lf 115462277578826))) (node (node (lf 1155085) (lf 1597507) (lf 137454927306954) (lf 1135001672419401772)) (node (lf 118209782210711) (lf 114912858300559) (lf 66528440148023) (lf 1146892)) (node (lf 1384489) (lf 135804250415255) (lf 3252619) (lf 1359910)) (node (lf 101717107859607) (lf 6376087583) (lf 3424599) (lf 101717107859607))) (node (node (lf 25840603750411) (lf 117661570228418) (lf 13503584176538449985582) (lf 1080966172667043898)) (node (lf 32437539397643) (lf 5436448841) (lf 136905775554793) (lf 134149948997646)) (node (lf 12416524425) (lf 16711885015) (lf 3277077) (lf 9224281855247157641254)) (node (lf 16711622839) (lf 1827033) (lf 3178861) (lf 16711622839)))) (node (node (node (lf 1188989886728896521) (lf 16980091067) (lf 66528037642281) (lf 3244411)) (node (lf 9346855575561) (lf 99740291233316286277107722) (lf 16846332147) (lf 6862972508620426952734)) (node (lf 10551960982613777399822) (lf 133605361377491) (lf 9372081034555501134010) (lf 134150485868566)) (node (lf 1071961176731410574) (lf 138003676356819) (lf 3506479) (lf 137453047332946))) (node (node (lf 1812045835) (lf 17114325175) (lf 1117020815994978472) (lf 783713201077731358)) (node (lf 30238650343447) (lf 121509793849485) (lf 136905641205941) (lf 82472499068936)) (node (lf 125356406538372) (lf 134155184308437) (lf 140204578889967) (lf 130852219371546)) (node (lf 1482805) (lf 14832853197) (lf 3457353) (lf 135255500439656))) (node (node (lf 86321394720901) (lf 1630403) (lf 7583932461) (lf 927837185984978990)) (node (lf 963870386419859607) (lf 122609439695047) (lf 1684415537855774774) (lf 134149814779916)) (node (lf 57727112241161) (lf 118211661586583) (lf 3318163) (lf 134151559610406)) (node (lf 135802505322663) (lf 14967070935) (lf 3473761) (lf 135802505322663))) (node (node (lf 9961448981879765196810) (lf 12101460473106039095304) (lf 140203773255855) (lf 1144024264971190339)) (node (lf 10404369013426366930954) (lf 14027448525) (lf 1121531563521933528) (lf 127552879132686)) (node (lf 11879686285) (lf 14564368537) (lf 3277079) (lf 1720402)) (node (lf 12416524441) (lf 1777873) (lf 3285391) (lf 12416524441))))))
set_option maxRecDepth 524288 in
private def p17212 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14da474c1f70a05239e16c81ed850609ca0f5c1ed049607aa44fc185113d0e7e26883f2872b0e541cf840091cb149429b82490a99238e2fb85e291c30f1c29248df894e0cb246ec2cd0b6e09b246dc16f03ae054a259c1bf03710a7614e85c30965236618184968b9b0a842e68316831b055c46b414f849a094c0c6816b03d2053a46bc48d084d2356198831491a7127c43848d18b9a0a82467c32f062d148e0ea80ca8a4314e4291840d0a412336165826c919707540a548c9907e032a463c3870bd91fbe3f782a0918b0e1c18c442389ba108c0a448c384f609aa460c1cd02ae054a45fc165027122f627a84ac8c33186420248bb81ca22e6064857f102d22de2ae85a7037122d60f981e88417082410548b3838e058c42e48b1837202d418a48af838a06e2456c30b0151082e105825491570f3c115811891530634453c16102a122960dc84ad0bba1682451c1bf0271228616687e6913b0c0c44e489f8a72122244ec1b30935226e0e6815491330d041648276912f06540a8489586620714449c315101e06e2442c279059209ca436c18509161212411c1570c5306140a846278bca183426e461d88a2167612f8616848f167412345ff84be17fa30cc5d10629185e24f88228c0f06e42be80c88c0b097c436460385760a722ffc01510d917c61c583188bdf0b3413645db89be0c6429c83870a4d107e12d841e8b57098c31342f780a6221213fc2f704fd09ae12c826a853b096c14e429f84b60a7a150c25b054100062d580008b5316ac2d445838b56160a2bdc5ab0af515ae2d5856a8b17176c2c545818bb616022bcc5db0af115a62ed85688b3b180c2ce45d78c2e175a2dec6170b79176631485d88bd717fc30345898bfe16222bbc5ff0aed177e30e85f08acf18742b345dd8c3218122d7c6190bdd10162f5840487e7177c1f945618bba0fca123c5af048d00062b08000862b097418a431984ba0c62136c25904d921fe1f5887e90ef098443b48918436210a159c26105650ca61318328864f098c193432584c60c9213ac25f04e909ce12f82728657098c195432d84c60cb2157c261055d0ade13082b68563098415842b584c20ad23edc0af0fb5223e2948524909f048404a47d785da09da2fec049014201b22f6c0ad0242213a17ac04f0bd90bc620287d70bf9068617a83f905e106760ce824d034111de22584768b3709642cd482d815e07a22e2c515105a1712446c01110d909a63f28268911707341a0861e8ae3176c2b84889869209b2443c4f509b922161d382b6903713742da86118bfe1842310c5ff0c411f7e12c82688c3f096440d814a8c1f183c2fe45e18a7614522cfc7df0c3d163e0c4858f0bc2167a3f6c0ad024203823f3c2590fcd17ee2c9814888ef14ec23b45ed8242026a2f3c61d0bf5130e2f684048967179c3f644738966130c20941ad835a029a20fc44d08ea0a743f98600852711cc20f84da85230a441ff8292910708ac29a4881860e0efc200487f819e04c243ec30f014d21ee0d6818290eb03440fa887490f30c04200427f86e209fa033c067044e210a43bc04d056121d61bc80ec8b37166c0a445bf809616fa439c49d10e31054209486f893a104a3ecc25f015e12843ec4855809e2152436c0ad10d7012c007486980a2003a433c4df10cb168c306c61d0c19218e10387f690c31064264485f80b6003a42ec419027d178e2f184048b7f02c400744d18c0616fa265c4d10812132a42dc015001d2166008800e90af004c0074855815a003a429c053001d21462508412805300a4007484f809e04322e7c3190ab300042e785ff0ab116ce09081088acb18642b2459b8b3616cc135484d86be09da425c0b11093013c007484787da100213bc25f04ed211624f8412908706940c14841861a126a405c48d08e9189e1938329094e0eca2d6c5ad048d189612f800e8afb202c2be45d58c4a17522d6c5ad0c52189a41fc61d0af920f61c085048b0f183c2c3483b87f60a5241cc4370a0d20de2518412906b0f2c29b420d84660832409c8130af920ce1e2833e90630e0c07745cd8b861732417c58b105b176c311482b810a16542b7c60f0add20a629f84f0904f1144209427184be09c2412c60f0c3d208e20c84129043002c13b45f78c3217da40fc593028d17962f28404903b165c2bfc5ff0afd16de2ed85b68ac7158c2cd481b8b3609b42d9c5630b71154e2a982590b6609b22c2c11d020202142c2856d8c3a15b240cc35f01c1201e403814a8b4b16dc2ed85988ab716942ad88178ab2000240ac5b3102718742e545c38c1e170a2a7c54f00010c5e12e83168ae718642b940ff807e043c07f45d18bb617422f4c405062e17a4408c5ff0b9d164e20285930c3a1792407c5d10bb6169a406c1870295202e30e85a2901307443fbc4050fee06f2403c5930aa6168c0de4805821e02ea401c7d50b4520060dc85a30aa6164c0a447ff83a206f23fec5e908091fee0e287f9880a06ec3fbc5e90feb17fc2d247f18fe20a823f9c5db0b89155e14f85c30aae15562aa80008fe31f7c2e147ef8fc217023f6c25b08091fae0a587e38fc6164a2afc4050bd615762af855d00011fa6024800e8fcf09b43f2c5b30fc7154c2a8c55100011f8630e85b28fbf155c3eec5e708091f6e207840d0fb30d7c19647d78c1e179a3eac61d0b25) (ReplayFast.packedGroup 6 0x11544ba4829894620a24cac4a313290bde13182f6931f091450f4839870220e24bdc20312f5261e1bb898e93070c444c1498184062602441c3cb130d0f3e1e78882948f0e1c1a0832c948b07fc0764a43845229061e38534947f10640e4813a8c3f0b440c3861e876f093412981e4876b0edc1fa83b4947b0cc42f44a3b869209aa51cc60f0b291c360f181548a6708940fe853307f6141a385c1a503311c26384870d05961c2a51bc3e30a9528d61b28274946705340cd4a31894e104a517c04d0569230627a88c0945b0b243f84a15894a0d74196499185ce28522ecc53b09bd16362ec858c87230ee428683908baf05ec09e4561882a13dc21c44c5882a13dc21d44b5898a12d21a5c5610bae0d2a219c433093517161a188d4871f11340238207071e264429d85c49457002422a83a513260c941e28a2993fa1002513ca2313c528960218000944709d4180827690ff0ad417f82b6819f21fc1bc80cf049603b2510c8170aee1fd405d80f9037516ce00280030b65287e1f88548943b098405882f7074e286e206832c9333115447648df85fe129c10984a711be26641954a1986ba09da50bc4450bc5285622982b6942700443f44a11879614ba507c7dd141b183c40545e984ba17a22a9c5530b95282e29f848088cb11142324a09868a073c44a4a0784f2055c21f4a0585c602524f5c41509ee10fa045c305011507e60fc89ea94070e3418c43c3809e04842f680ad020e0f0c08c4a01851609ca1b6c253049e07c40c1813886d30db41fb836893ff1044003840b03921324114814085f70bec1dd856093fb0dec1b9827493f705fc0c0825493f3014417182b2931309dc242848708a2262247fc9bb11fe12624fbc84111fe126a4fac1ab134226ec13949f3831624ca4f8c45305ce0aca4f7c565003d27b61a2831493d707c40a949e98606124a4f3c1650026105c2d6813f129218060a9823b03e2243a2b8c5710c012536009894d13cb07d40a9494d806221f44a649e3852a09d24f0c24507e204ba4efc3c10a69277611f854a93b704d40a8483b860e20ec163496b917e07c44b549d982ce07dc0a949d7883221ba045c1a90116029a4eac23f0a91274e24089d1891206ac24d49cf84e609dc440c3df11010fae1f5892c939b14ac25745cd871217324e5c389062d27261e68118938f004c0bb813c938b004c0bb813e938709cc4dfc277060e26fa4e0c27304ee26fe1ba8294937b0c3c14a49bb861a12624dcc01302ca26ca4dbc3810a0d26d60ca81548b6316c42d788d6936704f4110813e93630d9406e42c582ce054a161c2c507fa0b0a45fc013117d26be27584f106ee141a4d6c3ed0a9526ae13d89a981ca00822f9c4f50be610a2495c3831255269e1d288de91030dd444049a587de0fc42444515871e14524d1c167087d2686181847b035612622f9c5b70be5267e1868492933b0fac095499b819609b42c185b893330dcc4cbc3e70801265629f84e8913b120c244889d02a1264e1d282b49323113c1c782a08fe3096c3f84935839e24d22fec049014200442fe806b044e045a4c7c4e311d126361bb850491a71144469498b815e0d8425283289073080441c498987d208fc2738548930f08a429a4985870a080c0784983836a02aa2fac15f085217d40a44981870a03b24bfc479092d25f61b2827692f70e142834979882e04ea25ac4b5044a104c4bbc4510a6925d61d284a7056a00241954213877e0f1419540858ada20fc042889901950846108824904251ade26b86b692e70e1c16482b692e300f42ae496f895e0c5c4b6c5d10c1125ae0b2815292d3055c09f496785c60ada4b2c5e50bbe235a4b1c0b1075204224b0c0a1006523062ef860d0852230426e45bf802a16fa4afc15f028d252e15082c9129609da427c04f109d25761af832c810715b404145fd802217f24adc04705410bc6178847689b324ec26c49598ffa1fd40dc49578236061404d495580a2026a4a9c5931019254612c855e8ae315c40424585808616124a7c053074e0ad2313c1d30c4d25360098165006d2526009894892970d0418c44d98a7613624a4c165027924de49b81ba8beb158c2fa494784b6155a482c1571209251627a84d8928716dc3ef494183d2054a49fc25f0825034e069812c80bf013c083805f012524f61c48318927718443fe4939839e1fda49bc80f062d24d63f18148926705940a8493183ee14121d9c3bd076505be0b78152925f06ac24b492d848204ba495c02f03fe03c2471c37b06e609c2232c48d11c61192494c4a7075202c41954927835202aa492c5d10631226e0c2889a92470a541fc8366924308ec0f4456b84f209d202cc0590ad6171a48fc1d1029124760ea814892370ea405888de92330fbc0974917859209b248ac25104a6072a489c1d3037916fe13185be9097098c4254911825a026a487c221034a0952486c4f50851242e0e881b892130c2424d4907835e125a482c1bf027d240e0e884b38292055c25945978c22165a259c4b3027d148e1a3852292030d0c13548ff860609ca2d6c16702a114f62d6853c91fb22642f848fb82f2071e0e3885c835b0c2c0d648f785da23da47cc0150fd123de1398841090923d620b817b051610f2479c34104e923c61a0826c91df129c1958329069a0e52476c5270a3a087c29b48eb844a)) (q (ReplayFast.packedGroup 6 0xd8c1758276878309dc511840905be28aa1d7c3c1075d162e2c581bc95970d8c1748276959311342024ac787560ad2178c44b05e12b162cc81489587101c0048a52883f0b3c20f4571888a15c2560c0a100d515c62b8880a82e305c419e4abf856e2a6c15a4abd86a62a3255dc23b0331189e27a83470c4d2ae60e7880c956f13b453dc23f1359273e15189ce94eb074c2ec4a5986a609d2529c9f905c609cc5298276804309ec072815f00410b061fd83ff058217f23f7c331062d171624a899f036a06cc01a41f783ee141a07ec2cd0fde17ba05fc259017e1df42248a7501fa17143bf49739416274424888408b8b29644b984491572171252cc97308920d1412c84050b6e174455183190532157a2e2c44904b2102420287fd0ba217ac55b8331038a28f453d85c5149612b44ac838914b21f2a55bc419156e293a53dc1c50662102420387fd147a29ec3fd4729816202b43944ab9808e254255bc0ad0ea11e7638f80af0f392ad638b80af0efd1d2e3a580af0e212ace0238ab181fa1dfa54ac4450f2525ce05f877c81ef03dc0dd47e584b21f9455045e988321e5207dc4f314f902fe05f80fb0bd200fc36b45e98bd203f60588738817f030c2f482590aba169c0e281b90a9e15cc05780b101f6101c36b8739021e02dc05f8716818710643c240bf84b2205c2c48009018602fc3f3897301f917a62f4877e9037206c51d48f1859223c2539c03f0e7129be0588734949f10643974a4d8a7e149a402c579100925ee2b985a08bd3105c2f44961832a22722cfc38d040e111c2cf8a948ff31774537461989e225ec4f080de8bd31e0420c8a4d04b21e1419881c50bd2282438b80ad12c21ce22f4c785038a0cc452682590eae1fe438b80ad0e7220142f485770af21e243fe8609155622f430c47f98662101c1a287f9112a292c01e81cd155626d43764a4d81f61b5a510c0431441258601f8a20900706bc24d47f9868a2ac22b6c803037102062b680808b1704042c585a688e30dec1bf896081f724dc20c80fb04b2102420380090f0a1dfc05880af0e721c5c0e287f90f12293c1d28539056e0b2452686ed05ce2aac3c185e5091a179c2384a4d8812293c1328071008629cc3f3853f06921e1a4a0c5a7037524de20b878090c707f40e54835888a157a356c3ab056d1a6e021855e8b93111c43140fb883203ec12c8aab0bc6177420285d10812101c3c28331038a28f42e287fb1496256425784ad070e08141a081cd0a5214ac2a9c4f30457149427687ca81f7154c18984190676105c05687850662071439c85e901f624dc0dd83870b4e1e2453c85d10b8a1e1a07dc409080e002410287810f1203ec1c3831712de172429485dd0a3e22f429f878681f708142048407056e0ad44a08a4d0a4a0b9c35689e1106a08ac07d80f90d3529ee2f58205070e223e44784ae8c331e1c53d87568aa710642a98717155609641a28785066218622a9c717080e0b5420c841704b22acc3098405068a111c3c087850f120cc42a9841b155e274429c89450f0d07ce0aa81f302a12ace1a280090b6e17444628aa2919323242d14069814201a22a9c2c90aa5247e0ab891e8bd30e3422385e89563096400487e712e6173a531c5b90ba6298a557c40713a520561a2881515412ab607180b88b6316c43ef4aab888a1e0a433c1d310cd2aa60f181528ff3081c22387f8902b205418c4aa7838a02e2510c0011442174c18b4a45948a00d2552c0eb00611e36222878c93a3101c29f89d114152a8e1a2826c93db111438e4553868a154c4f6412d848204b2550c34504d503ae07580ed070600d254fc06900da0f3408b498787c20eca220c0470dcd05c6500817102a2054c4c38440953b0d7c13a4a9b85be0af2456c069115a01ba54cc005051600da54bc1fd0a0d0de60fd837901dd0cfe1b9833e952b14ac2894a93868213b253ec40914f9203e4078314928301342048407056a149415f88ea82d70934129816b12812a4612184ea94ab08cc12a42bd857a295245ac155116a0542544c23315112a2e2048a8a951f13d43134a8d851209d2545c34d13fa0ca24cbc2b710fe265a544c23502a92a1e29f851c94ff05b40a946a183ea03b234bc69701821a82220c26f14fe09bc220830308f6125a542c34d15070a1c13a4a818486152a53fc1ab088129f629f84ea94f710240f1853f1052054c2758357085e08042834a798a7e293253bc28504e529d6023855e94e701342048407149e0e9415b887f07da0bca538c34314950d56143835504e929be27984ac94db0ef41e282b494d7011c0004a6985c209da533c2e1056e273c15942d5809a0b5415e82b294cb038c0104a6384da231616488c5056d2166205885891bf0e944c988df056d29861de840094bf13cc4ca433d851609d219dc33d07f60cea52ec1cd068220a252dc389089e17a252cc341039a295e27984ec949b01342048407149a0ad252ac2bf080125b64b684ac94a7220415b4a4f809a293a528c4470df5293e1d28993149b0afc4cc4a0f888a283a525c25d0c31136622584d89143011445044b5896a23aa4b2c44512c925360b2894c94930964000436d83e60db250fc451106d25860088960911309644444533897614ca505c451141528160288a0492bb02bc4ae497f834a25fa4c9c4551325268e20b89a292eb) (ReplayFast.packedGroup 6 0x16f61248251033d152642181a50492067a121c2430a910f8e023803f0db5002e0058a66875b098c13083e30759152e0d98435137510ae2a5886f0a910bee215849a84ff0bec2de827e846f08dc0984b738b6621525b8c3c5060e1002101c3850406140a1adc4a506b60cb25b7c359015e1f641f280da96db086411a8254968708ec487490184b22d0c4804b3983aa0d240644305860a2ce2536c87f06be299c17182df064e29b4590486790ce244a43cc38110f10b6616c8400966b096c2af412f966a04ba5b5cb650f092da61cc82b496cf1e24103873896cb0cc43bf4b63834a066a5acc3e104ed016e02d80308017002c413482b91960474415437f81b603841bf8b5896c3048406d4b5f817e104a107c109043a083a526c1cf12a7052c40e80ca9163112c4a9416d8b46172c458416982d205b412a498789461144526485f8652261c196428b84be00442eb841702f6033442f8035851600d256bc3890fe12a2e2238ad694c311545294957828e16962d2826c897b0c041868a0a85ab0b541cc8400885f09dc1f08a2306522a2c530420183c6054c276842f040212f41be85068a47148c4ab88ca932301444c8486b802221aa5aec1210fda2d6e06d8b5983ea03c25abc44d0fe1026611d809896ab15742d3891296a7129c1924b5196862a8a2ebc0130bad2d3e2228404969b073c28f4b4b888e10122abc3890aad27c602889f09693047429d864a968f128c2764603808211243014b45807e15724adc44d12b5173e12e85ce96871f842f2458781fe161c2aa4aef882e2bba2adc55b115d17d627a85f4968324ec4434a8789462a1a4a5c5d10fe6252a585c41716150d9e13a827307ce0d9a59fcb3f02aa090412a4b3f82a6069c0aa4b3d8a62277c598853496770ddc54b4b39836202aa2ebc4170bad2cde1b983c708012cd611e80dd0255214e130885296670134007482d864e0c94252882c814f0c440534ac592e22b12598c337164d047e118811e94ab07c452a4b2f84ba1572453c18b114d108e30687d50fc20d0c0e8842312012cb61248015030522960e788a4964328a4179492f94da2c8223dc30308f624ba586c347161a032a595c76906621dba594c36906ce0dd413941178792045a053c1b5014d2c9e250832a964b08ec0d5825492ff059c20b813b12fe16b2591c38109fd2c861b98996950f11445434b1f84f609a258ec3bd06e60f7c2004b1b8f06061c3ab47e3807a1f8a58cc2e30d592c5e43f83cd058d2b3e2538ace8b3f09742cf4b01802a2c021d8c30107612b4612d8ad081fb011407e4ac984b62b221e0c3c1134d2afe0268abe94d709642ae4a3184b629aa02fc00500bd1d2e1308a308e531ca43a548df88aa237a4a6c25312992c2620b8b088c4310543104441808a1102407c053101d1ab602986ac85ab114c16a47e984be1fa2400c04d14cd147e0a0880102790ebe1d7851e93ef06cc4fb4b15858e0ac2589c30d120d2c4616482ae961f0c341ba828e82e310540b84601882e1802586c83f0b960c62585c17b002604fa584c0070c012c1e22a8261106d2c16130886896070b8c13b4a5380a2294a563c0e301bd16d62da85b90fea21962b18902836f0d0c0db480f88aa2b1a356c4550d59137626784c7037e13cc0dc886509b906de40783150b96174c3ea85a9036e242a4b4c4dd04f213cc21f41b7837e06dc4b4480f8686203c3ff44b3839e12ca580c13f0282058c4fd4aff83be06440aa4ad586122b5257ec43f15ab06cc24b486f88a621ba310c49d09ee131a289c7f50c4206ec56a851295f7114c24b45fd87fa17f24adc38b12b52be602086d495ef165c2ec40a9836202a257ac3e90a8d23f624e84f714f5171e1c585d30b8e23f44ad4af3889e1c8a400c1bf02ae20022f0c44b0bc12116006884495d7112c5754a9983a220323f1c7e31019260622a8616810b0474042433d81ca0322066c981067a05ec0668a98945b10142e88a2c95e3174449e4aef82ce04f2516c5f10716011c5164ae38ec6112c3ae49418aba25023ccc49d15c515f62be81b88f271e642258792945b0d04516827695db0fa42a54ae389ee2b8c26483c706712ade55b84e88ac313dc2b0843f03662362575c7fd0c221762574c455056d0ec61fe83f9060e0ec4158484588a22112573c49d15c52b9622387a495c713dc2664ae186320e1c1584adf859225f256ec4f709d126060bd828b13022a62521c4f70282133452184c895b70a0c24b4981930210fa4dcc9b9126605944a48153027e069411d81f904a90c86190841294ff04fc4d981ca8c0316b40b3813f0c0204f24e6c1c5139925a64b48148921f07e44874a7b89da13a453d82768b27164c53f454d8472153256cc0450de526261768195131226d253fc1cf12b224140a4492b899e131c0fe898c8e1b24ac3868a7f12fa0fbc4964a6788a6299a56bc4490f312b562948ad4946311545184ad5837e133a557c5a10bba22f253fc97d1256024438649ad88120d94276447f848611fc4d641d783ae29fa495c1e306ca28d40a9892b01bd28360e788b68b2b2ae40c38445141a165241cc275107213b24e8caaf13a20fa41b34ad3838a256247bc417080e22a40ca88f6901711144054ad1889a130a05cc0e501712a562248a94959f10041ca833706492b361ae882894570bac16d840086c7))) (q (q (ReplayFast.packedGroup 6 0x1d243938557023a254a042c0bf0ef6143439c822b015e14342a98085126e0b240e284a9083617ac3be82df0256119c1698493126e119c2a9848d026e283c330866703f216f40e541378aa61bb40c281510e2e04dc08e86a28bd7096c2268959039a05540c28a0e810b08ac49b841b038a02bc28684a908ce154c376827304ee2b5450c8279133e0d044ce8b230bd6096c22689590bca073446081550e621d4c0c280848bd71c9c3a487b9023a123427a86a68a1b0634058877e895f096c5cf422b8efe063649b80c3176a08ac1988822810b177c507808505920734139815304f20632115c22b0eae11145da825d0aa61bb40c384c30ac62ae454c8a17149e28b420b8781141e0b2456a897d0f7108ae2a986ed045622bc2d187d5101a1d5a115c409080e11140e68331038a097451e84c30ffa292c1c385a90bd60d040dd84af095a0814294850d09e6135c11545e7871628f22a9cbb50bce23dc3c188d704b6154c5598ac88aa7106449b84070812235c3c2844d04b61ff42f58ad10b5207145698331147a06ec45e81cd1496296c25784ad070e08141a085290aa52b0e20c87c28bcf179c3ab4ab39566235a2f3c0c311ae096c2f381cf08922b4a2f3cab511ae096c22485e7142e106446b825b14af073c5698784942f24dc204841909861ff42d485eb0e8e285c527833115a607144e98a4b039a12b4398834114ad285e0568751038a274c4578331095a1d4c0e684f313591d1e05f8725015a1d1a2f3c8d70892106450b44758bce11d250bc8d7071628f412d80bf145a1ec246bcbb515861df2468c33114951fbe46887ee904709742228a17149616bc1a0827504ee09e4164882311ad2ef60238b34977711242e34bb984b62b262ae8ac8875f102420383ae976f096c22484c2976b02fc3bd4557839e155a518c4491459171e51885c68173205c2bb80b8875f2b2c29f83af130d16161c58584976701142ae4ad584e6101c0048277056e22041594439887e2b5421c4afd95fa10e251bcb1b0dd924c61c98400899313dc56e84ed047e28da1bec4c9099e0df4498441f808a061c20f40d3847a034a48cc08d12312ec636a82070dc12cee27b8415098a10fc186828e897f12fc59d442b84c210aa536c0af14d909a612c82688f3310543cc462784ba189a24cc0b1093126ee1c089ba93a70cc44e9482b808620aa5aec0ad16b9158620a85608b9b113c2e64baf84b21ff25cdc259169d0b561d182d490df098443749858816261256ec49d15b92dde2538b7696c302b45b04b5f801a2d7a4dcc0131371033620b80cc972b0bb41394517843e145a5bfc4a517350efe1df8b9496f302c45bc4b71815e2dfa573c37b16e10c3e27b849d082a131c1128ae681530c3c01680a893eb27d40a84b8984ba2e222abc1d30ee10e7e12e8447057601042ab427d87760e7c13e4bad87ce0fa42444bab8606122258fc375061e100213fc37104fd0bce17f82f306a61002519c1e509d925de17386ac8a9b0fa42a644dd83a61372475c1c904a921e61ae82708c3f077c0ec82548a6f00443f4453388aa0e94157408580860212298c35d05be21e413a45078612241a282c05114cd1406252832c896f069c11d8a32896307a412a81af098912661d38053129e0ac420682df05a60cac1968b8506e60f2420042518692075430f41fd84b22c7a096c095025a025a003c251000e102c0fe8803028107f60fe84bb0a0e0fec4754433947616dc57642fb922a04ea128c2fb04a2094c219850707f614da219c433096212dc50f849285f710cc25882fb143e1262219c4330936094429844338a6612dc24d8433035e04ea258cbab175a141428083fb0962104c24d849304a225da5d6c25309352eae25b82fb04a6140228bc51713bd251e02089469753061c5074b1d855e2c7413b4b5184ba2d4258ac053073a0fe41fa8b1495db096420248239046283a11cc4ed09d608e45764b7b96f622f22c3c03f0b0d2e962958ba48603101c20684cc843b0c04187809482332dcc2f6821d02310d6e05883a106b5261605f800e8aeb159c2ba42e981ba261427642d985d20b6256bc3c508012aee22782cd15ad282e2288a0b091206ac55d46c788921b1a5d3c4091687054c09f8151168604f25d2c11d0d4922760c9889d047e055240dc4f50692074c40d4ba385ea23c43f64ba183a2187a413c4a704c6209a5cfc2cf141d2e760228a6a961b074c5864081807a027c040855092cf01444b34b9b800a2e661ae8a29865a0ef6194827714460f841de8a28972f112c2024a55843229525cac3e105fe10025c9c3810a052b6e21f8adb08752e4627b8415093a2adc1378560971f105c5848412971b013446f4b8b800a1802259c5990b4e12ca5c4c55906292abe1c58317008e09742ac49d3838a2abc485497b837225ec05c49c9849209440cc4109821a042410e89c8921307640ef89fa892314fc2288a0b13a612444844b8787321464200830d09010c16049830501352e16084823702152e0e2428243090117d60e885f49703113c3d44b7988120e9c5bc832c840310241b0820113152dfe1af842e96fb12b45bdc5dd0bc52de62048407074e014c497832a885f1024217832c96ef0e941954b75815a214a219c1b30865120e29f845109052da622a8b688a1f0854287853c93770ffc1bb827505e5) (ReplayFast.packedGroup 6 0x129c1ac835d074a26642f7c54d11c90e6612e8399094e1dfa290c2050a410e662828455073217bc28e825d0a4a154c3bf45ef84ba0f2c1e385ee8c77043c31d45eb8b0a10642f5455381ea154a2f5c455093e17aa313c2590c33002c3bd4609825a02ac493824d122117be4ba877e8bd7095c20945cd823a1c022c5c53b0b16165c39745a18f961f24399870709ea0474323459f86ba1dfa2cbc7510f861f245a487028b2b084432d458b883613d427f86928b0b096c3be455386ba1532299cb7704222d9c320451984ba1dfa282c2590ef513962248b3489172e6c1688942890b0cf440988d4850f288c14382748737014c1cd82b68017141407a800b0f12121439c838d14ce013453483410dda1b5c01e85ce890b014c53344818632204c19e443589ca2752213c43513ed0ce6471833885c3111c3cf424392be21b421340f589161dfc28c82e101ea09cc1fc800b05c2114c183830d05661214240882106ba090a07ac53305c2213422982f70e22002c39985a10a0a0c9c1578b2706b20d344ce821116ce1cbc200852b079a0f2c352869d01ea1ad22a1c39d126114ce170839d072610041a682768a330b84229827314d20d6418d8ae7055d122e3bf800b05c2114c24582b3055e01341ce839304e629a41ba835d08b20c345c1448b94d20b841398359069a0af405e850508a60b8417b899d00161684183888115ce0b1c59383cb16ce1e2437682110f0a2e9439c40d583aa232c2cb84de8017098400584530c2d002e28282e10b421ab4400800b0b2a2ddc5b587850efe1ce406a86ec88b3100416383df055d002e170827314d20dd42d0800b16ee20cc299400b85c209cc005897314d20d0422987870efe09cc13c878511aa172c3c084258c1a177c27a8945084a14e4245848083331164212400b85c2114c005851903320aba28cc2e104e629a41ba845307462e1a0ccc2e104e620042298505060e20ec0cc88030b0a26e42a941998332162c0a0419980160b84139858b08a6141448a8841090a12042a185190b3e0664157813d02ca26fa2d0c00914cd167e487870a884f057c213459585c2114c47381ad1639162e0018a66850f0a1c20045859086060c0d784848aff05840b182548ae305840b1841911d62c022b6c9a901ca09e447980c88ab7004c09e4559868617ba2abc76d0f8a1cb4415874e885f0214217455393921212286c25b176508ae042840b10ad06a6042822a810f000c01b8031010e06a443e44db867e0f2408544bf86821fb225ec34315da174450144ad86860cc45c4449380a602c446f43b78686298a1a7c345019508ae1ae842e8413004403c41ad878a0b1a031c063035901ee20c885080f30984599407784b201dc4a980cb133615fc03d881680ef096403b85b904da01f403c87ea80ef158c5248077029507fe204840711d907e627a893b09b5072e29f8829143e12fc275418d85ca100209bc335069e0c9207dca750c2618342c0816d0191030e19880c28173054c0aa8157030a02e206ac1c50187097451040bf83fe279205cca0f110a2592042c0c3017202bc38b80b901621ce4042800901aa096c05f8bb481ab154c3768043038a25045da80b9040e03ec06a818c81f7154c37680430ab503560e981cd0f122b343c340b9817224da05fc77d14ce1e0a05cc0d508321dfc12e8137010a154c37680bf00121d943b7876d14ce1d9c022844903961cdc056871506762cac31381c501721dc43618acb157a03ec1c383890ee608ac4c381cd076e1a8411b889514aa1a5a07dc1c5017e1d9400480850eda299c3b384490aa61bb4022894b12de169c304852b115e12b43b981cd01f5072e09b80bf0eca0024042876d14ce1d9c5dd877e81ab1dfc06a841904ba02fc52b877b001209740e781cb14ce11240e785e9066207144e98895088e22943dc834114be1eea0e5c08515862aac56940d58efe0974042800901aa1d1c50b81cb052e299c0fc80ad0e9d072e0e580ad08921d220e5c4490e4d035620c877f010a02fc0e581f904121ebc3d8859f066207144e987b50f6608ac0e680d5115e26543fc85a084570cc44148a7d068213cc4b688d48413154c376804301e6106412e841b010a10241048ac313a61f141b2822b039a18644d6422b810a08ac45b42098832106c0048a670bd2167c4e987bb0f720d9451a8829132a076c4db41f9810a02fc00487250e5a299c39341cb8efe02fc1c5841917761ec42248a3c826f154c37681f9176a04dc0e5818d05c21dfc3be825d008a124c20c88a908921e145b586270fde071405c85cd0f0e0e1c362878902ca261c104861f02a5124e2a986ed0efa01143bf8739023a0e2c58687870926161444d858a8927081410383af0f1108ae0e28ac283f32ed409b80850e2e02b439c8ab50f0609741708a310ef9072e164813788361dfc09b818d0aa61bb45da8ad50efa011413b8273017a09742ac837506820c641c4878913a20fe425e8b28831b02143c141378efe2ed456a877d176a097438b80ad14621ce2042c0c3031a154c37680bf010a04dc3d68765015e1c940e28ab9039e15b209bc085026e06342a986ed03961ca449b859514de1da20e5c08508ce154c3768b1b031a2ad42a986ed0086021409b8937023a15c209bc18d0aa61bb416482cf04ee2b541a087670f6e061c05880af06ba)) (q (ReplayFast.packedGroup 6 0x6c42338185007208fc51b805113f20b8c581840704e6025c016899f036a10c456d423f842e06c4233818502a200b42a58274846b014c1d3894f05621f6c2e642178b0a06c423381850072085c235846f0d0a14141718a370a320544016842f0e9603e41d3894f0fb6126210bc23f0a0a10342c281b108ce061401c89f9042e28dc28c82df02aa129c4a7843516ce08d211fc5850362119c0c2823f146e141410b815102aa0b7c0168519085e28a43a580b116ce08444ee867c847f161401c8259047e095c2c2825908aa1dec0d8846705c62c0c57a869c84af161412e85050b3e2c0a11fc9f90ef508d6108867c8363096c0d8877c844302bc40c42178c4e061451b8151005a09da0f9c2e3160621340d341b18c4e1e0a0d7c9930012269a070cb5b01c1066e1ca8b5280c31294195403984b600e43be402583620c2c03080250155019e12e82590dfa1c1c07a88790e02151c382853b0cc900e6033803904ee141207ccb67042219da067c9150442060a03ac3f10855019e28282a505460a9c28c8a6d0072019c28482df04ba03d403a80cf07f6044407c8a830e5504462528531156d03e61fd82870a12151c54687bd0d9a1efc29d8275070610b2067c2a505460a9c28c80670a120b7c12e80f505fe00e420083c5064e0c9405884a50a8e12da03ac2ff0072106c03a89e300ea0a9415182a70a3229b403382df04ba03d417f8039019e03e40cd872d0836142419284a5094209d42a3873116461cbc29d811081f3106c12e80f501f21b3c0cd8325094a128413a87c516461f0c072838309ea18d20cdc37b04e903e61fd850905c60b7c12e80f513762c84193832501621294250812b0a8e14bc07c853b0b2e044627a869281f31f1c3a9811d0955033e17186ec80eb106c15185190072019c17182df04ba03d417f89e900ea1c0424680cf151a1002067c3cb078a1a3c192852b09421c0a03ac51900ce142416f82a5054e0a8c17f803900ea0614067827502aa07cc5738289105a0c9c200823f016212da067c07505c6097407a8a3680eb00e428c82a505460a9c536806705be097407a80cf151a0bfc16482b908020f1419383250162129403a8556819f0a8c28c803905be09d45738327010a26e203ac5090592100c20d880b091a27a42fc868b0cc217dc54084630a161a42033c2e305be097407a82a5054e0a8c01c80670a3229b403a8a85137627f43e08327064a02c425284a10eaa04ac2d0407587821d2a033ca9b00720a8c15382a505be0bfc20083cd078a146417182df064e29b45a980b10e661c1c3718755025618ea01cc25d0a0a03d43c180390c56019c29d878880cf141412e877f06ba1e1a031c307051900e612c80390ef618ac12e80f50b3e2bd201cc3790c56095c12e82590cb2220c34a80390d220c2440181af0a0e2bec07a87b50f5a14ac3d884a110e100e612c877b139e019c31583790cb2220c34a802d0c9e097412c89670d1a018c1dc863105fa01d413782a70cfe24bc00b84210d120a041b885bb09a217541f9833307ae14ac32586d1019e00e203ac96704ba03d415b804d0a92054451b866480cf097407a802d0c560de432c8407054a0aa415586870d1a0f4c03380750f05019e34688830d2a096c03381a50c7a11a402b80f90cfa08d40cd890f160103e610b83b901f20e442c6811088d3210c44889b30cfa00140858b6686f3097428280f508d20aa4203817d005a18ac12e87890f061dfc3ed835d0276156c38b8af50f0e1b141bc853b085911a612e850501ea18ac12b87890f061dfc1ae8af50f0e14ec03d87850a56284434a40d58a76035222cc40d065510b6072863680eb11a403a43f988b61952016c25d0efe00b4282835f0e2d0da6028854308020ac415e82130162182203cc01500f100b6282825d0b3e1e1c3158789017a161401681b308da0da41b583f507f20f7c1f38afb132e013422c4369817a00b423683690366161431583fb07fe0dd41bb8afb093610b44d180bd04ae09643b281d508260964250852f0f6207ac295866a88db06cc2c2825d01ea152c46c8272805b00b428c40a987ea0fe41fb83df07ce2afc22c407588da1992016c5050c56191457a80bd0b0a0d64054802d074e0ab41c98074805b10341ac80bd0b0a00b4058832b0b160a942e6c2e30931162e02982b106432b9c139402d86b202f42c2862b005a0ff4169807580ea069e028812d163e09ca016c359069a02f42c281a700a20b8c09682b104e606c401682bd0155069e05e862b133a2d9c10886410b9a19f2054c6450a0a0d641a6862b15ea02f42c2825714a602a416984010a860c8432481a70b1519260298667129d162e2c2854308022cc43158af5017a26742cb86490a76162c332878102ce28da324c0bd133a1d3c380852b023a14cc59b8648896f0ad41e58b67042219f433d850b0ce902a62c28a53017a18ac17b8075933a069c03a80a904e5069e0d384b7033e06745448b6703a619a203ac69700ea14ec34ec69108da1a1a03ac74f00ea1c022e6c53b0b9a1d3a34bc65f0c5a199431f853b00e61c02190c0850641199e1e68b848c8b189c2c244ab8956191231dc11d0c75191e30986438b020cf2315c3990b0917be18682728957191c255864880eb0474321862b00ea18fa2f5c5ef11d90e6628285eb04ba115407a83990a32) (ReplayFast.packedGroup 6 0x28455242478686152a0c4c2470311165653585a68b2727ac58984c485070d641414507889a141a08ccb73079204622a6c51d0a9a1492142c53f09ee0a1212cc49f04b11636022877c853300f436d40f9829203e42cc82991249162e2ee83ba8b0f0b2c5ab4585808e2ee2244c2cb12b50f86228853f1756120a181c4f715ba222c2754007839a052c0c2848309120c0c00382ef07c22a1a142c99509d60d04142456b868215ac486456d810a02a21d1c27b0745157e04f827b02be27bc1ee406590aa01945b943a382be100a16ac1cd05a90b961a08b6085ab013422a8261143e20a453e837705aa28bc15f8996856f013422a82e505660adc1d182bc85cb0134172818d057a2da2214ca5f0851157641b878681bf046c06f455783a211aa248c9f105ce12422a9c185012d13460a38786896f0b4425b43e987d2266222dc03f00861b4a18bc4d1062d0fce0e8845a81532ddc4d384a7074a11540548a150bd60f1c29285530a390ae60be82b907e511de0c384768aab0b340fe4551810a2162289c5130171153e0e983788a972494576454991ba2bb22a3c347127914ce253831a841f083c3f84427972a262421388968a630c742d345078a0e2332297c449008a01ca295c5b71111146e25082588a332e74576428388020a0c137451786ba23f2289c1cd0545051e3ea87e10a7e11440a48147039a061441488f10911142e01d80728a0f1f841cc450584f60b2c2d8447d89ee1274282849d04b225f41b2847d15b914164be8365156d13660228aba89ab2044467851289a320441e944c3863a166200bc01716f507e600b81f8896f005c5d440b9802e02e2255c017151d126600b8b4088ff005c2c3447b802e2e5a23cc017169d020600b808088df005c5aa446d802e22c2235c017116d11a600b8b4a88cb005c5a24463802e2b12230c01712e1117e00b8a0c88bb005c49c445b802e1f8a22cc01715d510d600b85928863005c34d442f802e20d2216c01715a510ae00b85c88843005c5124405802e24d2201c01712c90fe600b84d887e7005c23243f1802e22e21f6c01711750fae00b855087bb005c2a743d7802e15521e9c017102d0f1600b84c2877b005c3fe43bb802e178a1dcc0170fb90e7600b84048733005c2f24001802e00021c8c0170ff50de600b87f686e3005c4044285839a0a121b7c1d10697057c1564333808229aa18ec0170ab909f61af827c84df09bc13a431b86be257405783bc862303740ab8a6485fb059c17e4309868e0bfe32385d885fb054424e84c509ee105412c81ab08f22b6a178c01702a2054c0c281cd05e22264575429382ae05440a98185039a0a4a17cc345039e224a16cc34304f617cc46142af868e075419e881d12390a2e168818712ad029e00b841913ae110c2c94089802e074445b855d037e166448f885c806b004c0bd8a01051623d401a8089014d0ab600b85fa855710644dc816716750aa60b3843b161e268a151c01712b10a163f087d504d6281c0a44281802e2df213fc0e5167109f625080af077a1f62137c12b04e5097628d84e884b712945cc4259882a24fa121c40105b229da10bc2c90485083e44c85ce83ef05242cc85690b0215b20f9c2ff15ad00ce5228032836b1c240da87d1059a1f3a0dac2d1059e1f320d8c4470f1d06be107810c825f005c40f412b869a28aa088c3ed0a8d03e62d2814881eb081c37340c1825e036a045c4a5065624bc2804073802e157a033c2850801005e12d80170ef900e627481f709e100b61af80af01c1005e12e877f0072141400b8067005a0e640d7406796060b8c028831b056100b600b825d0a0a03d401683c700ce16f429a40678072141411a8066805b00e42828235005a019e0d88b670b2900b6016847b036a069400b850504ba03d40ce80f9033e08ec4fe801500f218040a9831d02ca289a016c0170072141412e80f5033a09dc016831b02a621dc11d8549033e06ac0da40178072141411a825d01ea25d400b839d072607cc04582ad0182019c0ce827704e600b41a68153080208ec186819f034a06d2033c25d0a0a03d401c823512ea005c1c9839d03e6022c06082ad109a04ac0d8865d0cbe18fc331846108b61944330890706220c34316807300cd03060d8851713be16f45b3865a811700e400b83930a0a08d41ce81f312ea097407a81b101160acc02680c101f2277c2de82290cba194422f866081f306c401c81b50a92085a060c5050072005c1c9839d01160acc410834d0bde1002045c0390a0a08d44ba8b67007225d400b839d04ba141407a839305a6150c1a681110a8e08d40f9834d06de06c401c825d042219c432d866f0ce619f41dd892d07b2190454289bb04ea268433c838301f2135431982f901820d2a00bc03912ea141411a81b104b22d9c10886710cb619bc13e89f9055e0ad451782df08fe0024045892d0cfa0c9c317853307ba00b4137864d0cda005c13f427d8072141411a897516ce084433781b10cb619c412c840d05020c94171847f08f600b413783eb0cfa03e4326866d0c820f7417c8371084209f2144c459129d0a0619580090561095e0588a1b129d087e10f8a40836b00e40da825708ba1184340425780721a0c22f868e847f081c0dd42178cba198c22d8660831b0b5c0c641b58072195c1fc8652836309643bd82170b0a)))) (q (q (q (ReplayFast.packedGroup 6 0x1e0c3c3816f00ce03d40e987810f1211b43c240f5923605cc1a080f482df02a40d381870ec21d0c3d5844b02dd061e03381a703a611140c3873d0e8214f43a241a782e61df42c2873882e7030402882e3074a2ba20b5c53b0a2904ae0b9855a80cf02a40b580c1051a02c402784a100ce069c0608a2904de0d041a6835902562c7c14a821d012e046c0c28a4d0ec20e5c3b141a781820a34027891b069a0d64095840104de0d0458f821d012e046c0c28a4d0ead019e14680b10942019a0b5c1a7152a05aa0d3c4a1018201441718a531606101c1ac81a707260cdc15883cb125505ae3be80a902d61e1c0e98bbd0e7a1cd41a586c082df073c2f2416b815201cc01d80470a1e1cd42a88011086902a6060842701521e0a080c1650026016c499815306da06440f440f3950a03041718a5316060b4c500840d06b20da2054c101015205ac079410d824604320b5c72102d61c8a079c101015203cc060870f0e421c8c38d844b077a0bc41cc861102ae177c149871f051a09bc13c840282d7059c178411d816211ec06041018202080c054846708ae070c28d8a8502d605bc08e420381620304529840d0549070e054846708ae01ec3c38445077a0e6430885df0f121e04149878480cf019c514410181521114079874316ce153a054c0a90e2d019e1ac834d0182019c13740a98f0e040423380a9152904060e980f306f20ef410287f50c22030439c804f0162246c1d485bf02160d044558100823b105c0b38ada81e7047407980c105c6294c5818407081a0d341ac81a707fa26e41b4418783a6153c1de82070fea22bc3d44129837e0a8a08ec467152a2ef43be4111802624cc0b28087001d04060e989130a42137a07ac5eb089a1df2060c513018203d40c386e70a26002c06086f50a26030407a80af06be269c03c818716e2116c37d844b040e0de41de81cd0b121fd411081bb023606fc0808387109a044448c8003049209340c1814081eb144c060800b0dea030408e823502521b9428983c10df603d4375411d823a030411a86e6823b030408e851300161bd2094c0c1046a1b9c0608513001602a41fb86f5023b030408e86e5040e112c060854f0df104761908512818304740608129094a0c6c1534129818204a408e856d054e144c0c3800b0e6a1d143a1845d0e7d061e1d3805302231f6c12240c1823a15b406084a50636144c00584308183144c021856d001603043d181c30f5503060c38513015e01e42b680f30422010c094800b064e0bdc289800b0eba1d8c29d8ae3015e0d7c13b827d05be044406086b304061adc1bc432781e6081c5d8876307e61e920c3c56d01e60844289800b025204740f5819d0e261c8438e872303a2061c10386a882530474289846f054e0d7c0578128854f08d4387412996e20a9c1938a23109a2a744dc8257025111be2b6811d0a26002c23780af086111be079856d023a144c005846f08631c74218872288df0d7c5b883271446213454e89b90253180414a82df0abd047605e82350e7202f411a846f06ba12940948513001615b41fb811d033a084451b8b670d3d04a64f08129047a13c21fbcb7f094a0d74289800b0c02286413a81a914f6288c4dc83f7052911be3c380bd046a15b4237459d807a1b5211ac513001602c4029823488df2d9c39c804308dd03be05f80ee87830d741e08b068adb144c2ce874b0a26002c189856c8b3b144c22a859c8a871e4c2a145fb838a1e522a1c3c50b5222bc3ca4531885a1f4a289c3f90ef911b629d844b03f10f360e284450a250a9e0578277064e0a9c3124321801602a437d42d385a607b217bc5310ffd08d61d38235054a103417b887f05be0c82193c00500060d7c18d8a23153a213420682df048a0e9c2af854286432e141e68b2108020d3419342a596f208d41d38a29127e0cac1ac82a5064111760e8846c81eb112c07a845c8bf3129420945f7972610ea218c44b0861153638b827d0f0911ce0e7846c81530e9422a84a70626097c49f81a9010a0f045bb854d08e602a22f9c581042917be22484348bd71e043c284ab0f0d179610383788bc707442eac2ad120a0a8a234c05b08d1173e0e8851e80b726e40b289330aa2054c11d81e912d602fc02d446982ca2534499892102a510161038370842b11a43c441ef880a055c09f81bf08bd062610a81ef0311173622787888b93113422787a48b7721ac2d8c0730b4b010402286d28ad70114376455f870603021fcc52f0dd90a4e1dc860f09ea14ec1fc82930ad514f629d81f889ff113c3d040cd889e1d8a01ac0cd04be004c01a800e8153002c05442a993ce0aa21eac53f141508be11783d4860f127429e42fd807a157a155c2fd055506b618381ac8397128c0e542f387ce0bca122ca6d109905be0b784fe80eb091403a43f787ee26ea1efc3df16b1143e0238af884af0e9c12b407b84c601ea09bc4a5026d0f561ea850e8a7b105c521447b89420a345148283869a0a0a22cc1c508d50fc6227844d0ef10f660e9842a82df140c474816e851b02c4146439783a61162146c3971661070e18e847a83830e0c5ae415b83a20a8c1bc849903f20ab40e181c1045e0f640ad853c816b0d1c0e7845f07e202d45c4406380c617f414640dd86c2262c06e832f15591686072801a8b3f0ea408c89288b2f0214422454b8022) (ReplayFast.packedGroup 6 0x203c1d5810881cf078c1888aa881b70c2c1df884e81a30d2407940cf86c21402065c4a50fe2291c3f340c1894a078c1b082e88107027c04183ea80df081c03740b583a60bfa055c4fd15f902a61a185d881470cc44e6409989ee08e2048c2d108ed023e0af82d8811b00fc1e9406f871a11fa035c27b073a0eec1e285b70b5e158c10b87de80cf249c427405f859202742a9405d84f6122a02ac1d3061101062e9893c805f010435d402d809e0484182402b80561df200bc331002d00ae015802d005e173402a802900ba1e2202ac25f0096154402a405d8712019a015c02d005e00ac014801304be015436b80f500ba287c555843505761c5c56f829c80bb097c02a80f500261e1c02e800f015a02d438b405d8f0e074412f805501ea1b5c009804f00de1bb202ac013111a17bc38b402b805e00b401580350f0100ae12f808510d6142420d80130832003c01d804f0dda1b5c3c2844905760a7401582c902b61e0c13989730f0d00b60168738805f1d5c4dc80550eae2af4042802f00ba14dc4f98aff02d2093c12f80ed022101760168085005e2af412f805d10d6023202ec1710dd21d34115893300ba0614257874e80ab01543ab80850a6e097c115893302ca0404088808f00be054a02ac4490eae01ac02a4017838a005a035c25f010a16ea02ac01308d2075c499816502a608ec0e6822b00d60152046c111129a03b2017ca351552078c01789b080df118c482846a805b00b43be406b93f604a445f405f81a209da02ecabd1596090c0098023137224cc0b2870d115210640a9861f00aa07644848115117e2db411283af06762a941da805d07a100e62d48864805b2eec014402b891a107a014c77f004700e41af80c11606008c02f80290e75008e011803906be03045b081c104e900a60608039015e096c1af87d700be008c016806b0146023402f87668047017c0608039015e096c1af825f0052008c037873b018200e4057825b00d600ac014805f06be1f5c0378759011b1e4c3cb81d101520dc2015c06f04be030401c835f015e096c0148023005501be01c835f1606030202fc06f0286024404680c1007202bc12d835f04be0484027885516c21fb40fa81e7049a08ec119809b0126017c16d80aa805701ac25087d90652217c1d98271024e2dbc11080e7005602640f3409184be030401c835f015e096c0378143011a008e090804f10aa2d843f680e70046079c11d8092811b030401c835f0fae02bc12d806f00d617245b383710f0d00a601c835f04ea09dc05780c104be02340078029004e054404880da811b00e41af827504ee02bc060808d011e036c017815080df01bc14b806b018200e4057825b06be1f5c01680cb0ee61db43b880a30ede033c3b58355109a0b245ae838f0e6d033e29d83b903f220940e687ed0e6e081c0b540a380d600e4057835f018212843ec832907be0ecc090837e805b00e41af80c104ee028c1aa85ad012200b2051c039015e0d7c060827704ea289c17583fb13fa0e0c5b085aa80df00e45b889b90ead01ae299803880cf1b5c15d894680730304033835d04ea1f5c0d48b7f1432129401c806b156e145c27d843714fd01ae033835d01820d8c01c8287150a096c0048a230fae06a45bf8a19094a066c56783c903e62e2c0b7813f00d6033c09e406b827e01ac03780a30302218c56d416f84ea20e40bc843703ca150427440398182019c1ae82750fae2864252803902de2adc1c08a2682df129412f81a908260d7413a8a2713fa0e0412e83248073019c252825f018206a4209835d16061f5c22b806702de030450c8abd145612940d4825b00122dfc1ae8a2306c6066c56783c903e600e4560854102e6033c54b89c7146505ce4e2813f03ca20e20b7c1a9137105a630f816902a504761d3877c81eb010436b40f383aa0bfa066c15f025d032e1f8877508961dda054c2070a61019e3c387170152033403380f301ea2a2c06087d70682119c03880ca81eb03043eb82830682239c1768a85094e209c2288395010a068c477820511c103363c387170152074403380f301ea04740668543019a04742e48073008216fc21686de819b0474060804f019903d654a877d177a1ce2066c91b125203d41a08283079208144b1891302362322054c0a90ead019e06080670fae0d0400580a903d605cc0b781a7019a061c0e78b951646002c0c487a70f561e5c227842c83130bb43eb8341172a09e4005846700e2032c0cc800b0312110c0e784f5084a1ac42d183eb03720a6c2fd41a78182013c17687d706b20d045ca84a9051a2c7c04a8097023606143ab8a4d0a9905be060804f0fae0d0417684510c3a03d40b782050e2e1e1c0d1c1cf10ce227c40341878e321c7c390871b15e6074424c41738152019c0f58173030d066627f879083132e043ca40cd8eb21d7c389875b0ec20334255418781821f5c1a0800b08ce01c4545818703121c3c39084050e4506260e780cb0e8610ac3d540cb839e0dc4156839d05460e642c087d50196052c11681a30311061e3b187130e6a0f643b0417381821f5c1a0861d02de1c5c3c08787039e03045ca8b23104e02143eb834104f2002c12f88f9058617ac0b9888709ea182c35785af033105ce224879482df002c3ac875f0e261d6c3b08449095503d6058891b0752136c49440678e2e)) (q (ReplayFast.packedGroup 6 0x23600d805500461df43c2808b16d61dfc0e283dd155e117c23585570ae61ce438b81cd0f0e2a9c05680e31361006e02a80c50036098422a808d04b60c742d38785115e07442ae408d8f0a1dec36b81c501a21ce401f810f011a117c2ab85770e2e1e1c05d828716d503463c281c509262dac3bf82f90e2e02b4078401b81a2096c18e85a70efa1e143bd86d70dda071445788a108be006c38b40d18efa1e143bd86d701160ccc0e283dd0b4e117c23585570ae61c5c0e6878700fe2dac3bf8aaf0e7202b406c40c580aa036c08f803d825200f2051ca5100c210b437981d1074e033c37c4061888e162c051403d84c21e143bd87890dae096c01e803f038a1ce442a8717039e2824062897b0efe034419783a701620182094c0050f0a1dec3c486d704b600f401f81c50e7203c438b81cf141203144bd877f01a20cbc1d3806180c21e1a078c785038a01945b5877f01b2169c2bc85d1154e0c5407182e481b304840dc81bb1216073410287870fda03641e18357049e03c208fc08b01b503160e788af01ca168c41f87d5067a03140a5814907b608c40ac858f023d022e07a877c80ab022c02a86d70252096c07a803f0efa2c6439c41298dae187418e85990106298430e823280ab0154045406780160b8c502809704822d8a02ac0230efe1b5c3c4806f0e7207fc1cf877d00161e0c10e825b05c604a43c381d100aa0d2c38b878103da019a094c2e3004625f4581827302521c5c1a08375039e1e6419e81bf0af9020e3c181430dda28dc0418a9915720b240bcc78712fa1c5a0b7c1cf034d022e04580ab021309844c040ab8efa02a607a84e4811707fc04584a10dae036c01d825b01ea00fc3be873901620a341d38065065626440948109066a13dc0c682b1035a10e203dc45300f5022e0ff86d70f121dec3bf839f00de1df439c8261011601cc12d8855052a1c5a045c6d70efe1e241cf877d00de1ce4029877b01b6096c045878307461e04055878703a20d0c02a80a902de1c5c30981850b6e245c17a408b80a6114c4378293132227c417387870b06158c0bc852301161c5a06dc1ff00e502ae24e84f7052e0fec1ff80ab06ea0b1c06d8ab705610a5e3cc813516750a4e229886f05250a560e783450c8612ca149c3b70f0d0a26001800511bd0a1e1d280ce84ef110c13b42838942036c1964031827a26cc43d803084fb0b2450e427784c617e208ec0230ef6129406780fb023909c607e807284df0b3416787ae808b1e1c38b8789008a1e0a133c7830dda2e843c342658efa0b2c3c141cb85aa072a12ec1250ef5096622a825882531b143c081290e2d096e36b803d0dd9094e4fd813c843b1df4005842f0f05072e0a4859b0b220d042d784288333120c1f08802832f1e1c3bf84230f01060e3c1877f03321c5a0a3c6d908c21bba09cc53f0816128c01e846107d616642d38139028d05163c086ed0dae0bf4362413982ae05140a581cd039626bc09c8253049e060a0a2c157030a051424183e10372200c45141258f021bb425b87828127065c0928092803b114424f81430a7e13dc00e8add09d606145d683d507c20bba0c7c039076d05c6224878a825f0f8c287873a81fb169414c86f081bf06140cb818f04aa26cc0ab812e81570ffc05540dd882e0aa206dc49d0991035601183668087010c10e40d3883205c204fc0ad01a5022e1ff80da80cb02b4032408180a6022a021c0430b3901fe05780dc808b0d1c06a4007800e0e1c4c382050a9229741bc40078a7e114402282cd052e099415080fd0b820d043ea899510522b74003401d893e14fc27b830309d60b241ea401b868207341ee856507ae15bc04f801b04ce007c00e814501c6037c03f401b839a00f41ee8565013e020c040814502362b1c00d425784f617d2065c2cd008a032a03bc1d1069201da122c0230ef5090e021873882e705cc39f4239888e1c8a11ac4450f4504c61f2813084672a5403941f58a7e129c0fa832a81870714061422d8b7a2c940c3422588921df2110c0b110a5087622d86e681f70b3407d42178a0e291c2c3421189ee1284263830f167907ae5bc81ea8407111c3d541ff888e1e220fcc6e108961b720faca87078e07fa0f9c085104d07ae130845308250666222819883cf0b3406541e588aa0eac4078053162e042a0f1c8cd0f05034e0908106804b034c01241d7888a2b920eac2cb0c05070e222879a83830d0c2ed4105888a1b22069c195136a2644173845312aa04144d280d2836716540de4025804a2c120d4c77d07121e22008c0a1002200c20d3c3450901068e23a839883330d141de8b51102223120c4c34912d228ea0c3c5f70879009602882e7032a00944f840ab882a02aa0bcc39b058e0aca0b9c44b0e8905c60e484ce804b025c012815082df2bdc0a540278706009c07840ff871a03fa067c0af019d030605780c082d727d40d988fe82d30cc4553415b84e60ec44e040ff81fe20bc2f04129839e0d2a08cc34709b9019e03382f4822b057c282411184c602bc43440fb808a228452387f0811702c41d3808a816b0d2405a40f383a603ea041c03d0105024654c8a3901210196131886900ca03ca084c3a706560cb41b9836b07ce2c52080c2630b3d03ce0288263074e048408481190511019613183a70b660194089825710ee0d440c640ed80a6) (ReplayFast.packedGroup 6 0x262003c77d007e005400f8061000e00740108041152a018402fc419002a178c3c3404180c2127c27b8541008213ac1a081cd0092055c0a485990b6e078c3bd40498832164c09e40418a822b72010c01511f610644fd80d9028205d4475401d8ef6018401f801f000e1064413801511f6008402f801d00c210643bf86ed0f0e16d42ac402180c2106401f801f000e209c3bf80610832127c228801511f61b1402080470e7200843c381d10072173c2e9861502fe082c0e0402180c2234c233849f09ee14fc0108add09d6168c2e58341039a21d40de80f9063206e40b6815d02b208bc31c404180c20fac04480210f0d00ce0f089fb0a3d001e3bd803f003e005401980070f022a5403084190f0609943bf848d16a2068c38b812508f217540c285b70fe607345d184890e71001e03080150082012411280070dd9010600a806300c2023c20c82250732037c0cb83e10081018e3c086c5044a1dfc13d815f120213441cc4033807e0054031806b006606843c08143033a28dc3c18265091a1714355406b8f021b1408a878280c7018400f8419104d012603084190f0e074411285d48083120c0cc812b09350086030849f08320a1200fc77b00820084020801f007e098c5458519002a018420c8bb7149210d4220888d0dc90106030803f003e01043c48015089e1dfc4a880470092113c0308419077a175440881cd127a1c5c25f87388093018420c807e80830054047806302f600ca00fc093003e00863c4844f00421364376402195b201ca00fca8b0f12024c01f801f0d8a0054030877f07122544023873902de1c5c02080210f0d01060308419068600e40204021802a2154208804909ee0c1c4ff81bf0042174c2d481bb037208140e685ed013e13ac08983ac804324f44e58341065e2d7431083fb0a69007e051803f0d8a012400a85cd00421e0400f80470e7221542078781074601ac3c1401f87d61f5400f4093807e033c04940ed886a1afa067c01500c2173406780cb015e15ac04486ed03ce1e1a067c01500c223ec20c86c50e2e073c28f81ef096627ec02385810e7209fc19e80b10f0e0d04141854515b9024e01f80930196028e2b586c50f0215543764093802a008603084190d8a1e0438b80210ad212ca031c0cb0a9500ce00a80cb1096028416080630065017e2eb89fb009200c40508092803f0fac2b3827b02be07f44af805f003d023e0bb81c6810311241b7407f868a2bc425940618f0a01fc040802316d6002c0e2802300c22aac3bf8281085a234427984d7039a0d045a38786810301fc040808f01462dac3c28455038a2aac3bf877b14e228f41c883bb0f0e0e1c10285dd0946223a051c08f00fe00fc040804d0626237c042803f002a2aac21a8ab4811f01fc01f808101462dac026801504c21dfc3bd80cf082e1e042a8877b01461b14047827b02be072a067ca1f036e1e1a051c04d03e6237a040c06100fe00fc04081d7002a0f142d4831304c21e243c281c5085a0e4411f81cf03a22d9c39487170f0e047442a80a281030204030c7890f0a01843bf408180fe114c3c281ff085a0e440e88b6701021e1a03fc07f0ef9032e13180ec80ff08941ce807f0a1a1bb203fc03f044a03c403f803f002a10d43c283bd0fea07140dd82050e2e1dfc51e88c7019d01fe03f80f3044a071415181cf019503ce29786f68197074401183130f0e1dec55a80cb0dd901fe01f80f100fe2a2c4138a9480ff098c189803f002a10d403f879d11f101fe1e2857b038a10b40e681d10f0e01fc38b40f18816021447c40ed815e23e2034c04900d102ee05d877a811f1dfc3c286c50f021e1c047877a81d7171c39c40d9802a094a018c17b082e152c01840cf8f0a179c39c40c58efe1b1415787868177096c3c284ad0f0d020e21d843f091e0a3a03bc26d036a230c35e826f0d9501be12a89fb025500fe00d803f080e01bc041802a80df00fc20c80850812101c00d801301562c140378b79008601dc3bd81ff074a2ddc4d38341067e1f9c1098b1080ef02ec1ce406f80260214582825b00ee03143bd83eb00de1b5c20c84170dda049409c8196818b2c145ba81ff0d5a03b40f283ef046d00fe01f801b0056002c555801b007e00ac06280d100e502360098b750e2d014e1c684d4807f0234029801b00260364075803f01a20e940f7831d0b32169c4818717019e1e1a01fc44304c2004c0788043160a00fc4c88323082500fe0b9803f03f103c6009831d0b32169c48182770f0d03ae130801b0026034418e85990b4e240c0378787143e2aaa06cc05301b21dea018c01302f6175c58589b3006221ec0fd80ea81b705ec2c985d681b32544068ca730dad02361128053025e01de4a8877a80df1b5c3bf873900de1e22029c01b002603445ba808d0886014c2498081109606c411c8a5100ee080a029c01316ea1dec0ff805304b60c74259871680a72dd402989770886060a068c225011b006c04680c580262dd421a8716817725440a3408d8ef6022c4a8401b80361b1201ec34701e5006e00d8407007a02ac041c00b14a62aac02ac25b00e500f600d8417083202ac3c0877b0f0a095c1d181450f0e1e0c2488215007a0c7200dc08d0036015400587850dae02ec12d84c3010502ee0e280230efe1b5c17180bb007e1ce458c80610f1102ee22f855702f1))) (q (q (ReplayFast.packedGroup 6 0x1df205fc56700a102ee59780488167058417d40b1849208f459f40a793b210ea014c7e100a100460088028802f004400b40a5802203aa051c01101f5028600881a2813300441234097802210ca04ac011041d024e00882808123004425e408f80222eba046c01112010226008842c810f004451e408180220a8a03fc011077901ee00883b880eb00441c8407380220a7a037c0110a2101b600883c480d7042c098810680d302fc077883114b10156008805480cf0ffc28189a280c7289c49180d480c3263441e827480bf059c01f815111b608b41624053802a00441384041868e0102022c0450d7901460088398809b00441dd404b8022142a024c0110739011e00885b0808b09ec37f404183a6181a01fc2011372030201cc01112a100d60088bbc80670044039402b8096216a008c0310022110c5c7802b094e07fa015c77f15560044112802508862e3c0ff84a3005612a40058601002a02ea015c011044a2aac0ff826111a61e1200ec4a7171d004655582250c3207fc3c0802b002200c400e827b044a0984221877f1556009430b878500661ab405682c900f2096c1344033844a2aac01286ed01861ce2018c0070ead00ae0088225003a0a240578111134e0d043c088c30b720894249873908421bb2008c02b044a0e94253826108862aac4138b5f0c2e07d4008402b8f021dfc5558717003a09ec3f28225003a09ec40a83871322110c130861704b61e1440d878714f22c1a010c015083222cc2b880d8803b001c0ff86c5088600741308757004200ac30b800b002605944f389b9126622a45d38153113a021411581cd00f200ec4a6808704aa21d44d38031117e08a410d8525070e2dac18b877e806306fc0dc85950ef500ae3ab8021003a09842218105002605945d3802b0456104a015c1650076013449981530b7a210c0e688bf037e11aa010c01d0eae00940828051003f08ac4dc401d88921d5c363802b02e2004c0b289b90bd226140a9803b039a116200dc04f012d00461d284a700460cb45bb837306d60fd41f4400780c2001c01f80110036005400f8023003a096400581430f0e1dfc51b86ed011201142ff8242803f018400380110036096401f801d0016005420c8b030f0e1e0c3c4834103a2176401c8614803b00d400580230042093402680150832127427b8049003e2c1c5c8830708fa04cc00e88ad079e18841e48338803b008c3f4809b024602ca00dc01100c2001c01f804d002a098420c801b088600740188033031e1e3422388d30f1d00ce0e188d305c100c622188730406234c11a401d8022001c13080610036110c439803f009a005420c807b046a075c3c68b8d074a02bc57489ed059214ac259401b803a00c40308007007e006c20c8011002a098424e886f10e613dc024845502ae0c1c099851f0ef61bb43c181cd15260a2a00ec01b00c2001c01f8011003a01ec189877b0f0e099c376878304a202441a08ab5134e1e2200ec07b00420934124804d002a036c024803304420c1c09988ad079e045c310401b80360074018c061000e00fc026801508321dfc3bd878703a2063c1a1803908aa114c30a87890bb21e0a00ec061000e00fc20c80110042013400a8261093a21bc43980db09ee012400f8455060e04cc023851f039a13b427580750e2e026c1ab80408037018401f8011000e032c00d8061007e106400a85e300c200fc20c8015086a1c8200dc01511f6032c018807b0042093420c804900660c1c00e81330035011e01f801500c210645a6401b84c221cc22a84f710de09240268047153e029457e828f07f614d400d4047874e02c408640418ac20b5c147401180220184003803f009a005420c804108861e1c555800b0ef6063c03d877e8083018401f805f00230184003803f002a098420c8143093a21bc023801113ae2c1c104844300821bb43c4878308e60ef404680288083082402682e301420d8c4be809500ce04b40818068806700cc0204011800e018420c886f04ba001c030841910de00fc00a8047011e127402682611426028403182b709f211c4029801080c70184003803f08320984509801503ae10d41de8717111a00a639c8ab500521e22008c4cd039201bc126854100c602cc54f80e902660042031c4550756082c29340478f02018420c8007007e0054023814300d609844eb844310de018c362406b809a0b8c1b18b0304e60d4c4de82bd00ce01b2020c455093a013424983a51326014c43f8ae9057e0bcc0cd88470a4e010428e4063946e0332029c3a5026d011e3c08061000e106443786c50ef60e8c3c140418a5a12e410684ee80670e9409b82b68053081c029401b893a13e419a84c6800f1df400d8033000e00ac03084e50082127c30e86c5002a00a402380610042093420c87390c0a1c5c0e7851f03ee055c09f859315b61e1c26084bb0231010636280150052011c03084190ad61e2439c86050e2e073c0fb8157027e06fc0dc85a30b4e20fc2e8833d0a8e0d043c387d7009100ce3c084e5008e00fc00a80070056018420c80410bfe11241e2803300721d0a020c0150082018c03580810e4101ae0af80230189018e00a871700c2097c053404180c2106422480ec806701840158015083201040e681db0065010624e836509da13e4513401b800e00ac00d401f84762a4200ec49d14aa) (ReplayFast.packedGroup 6 0xc0b3815111b6007430080150dae0b140e68979147e06fc10c822316d606e400585a7100a1ce2006c2c5039a059c0a8823b0c02005412d819f08d6069401440058006059c3c38aa90e2e00143c289e7058a07345b5800c80230064162400d838a25ec362400582ce2c2455484c502a627ac439830d03b2077c4bf81c909622c9401740038062000c01f80048007000c20b8167001a0054008400d800600340b3889700a9000e001802d006600ec02c808a8023005c09f40038042004c0018015001a009402a4003802a000c0068053112e26d40ca8305131e00444b088b5081a009c06b8127009e0ecc01b4017802e054c09a8020802f073400b400d80460034122402f93b62bba00cc167082e0064059897903e2061c0178093092d00be0c38067087d008e12280070f021e0c3ab848d005e1bb4168802301420594314402f8f06012413180630dae16dc3f981d50efa018400986c5118609ec23283410fbe09f439c402d802a0082014c1bf12f1009e44b819500590086131804b001d003600387570c02005416281cd00421bb40138029094e03443c18091001900a60688b670365009e00282c503ba180400a800313ce236c03281210202021c0148b6100f6009c1c289a280530c7c22b8b8e8043001416281dd039a180400a8167082e16b4038819f00be06ac0d284a1087625e426081bf008211ac07e83a7008500160188021002a180400240238f060174362400584c6008403186ed000a16340194005800a129413182450042018c03e86c50dda1e0413d80330916090c0f58782800b001438b8031048a008400a8787005e00d41318063008a025a002c02100f200c41228021006a1e1c38b834911420054017826300c6008c01c8005005201da01cc1d30bf6020201ac01500b500be0e9841702ce04fc0df81b90b461f8430681d303110036006877c80430084068808b0076016401882450e2e007c3c4825b0d8a00943c1802f016a1e1a017c0310076007c362871701ca01641d3807515fe0d04043811b0be6031a010c039048900760c5819104a9006e0098060800b1c5c20c8005104e1e22002c245000e1d5c3be803500d200144da83f8800b077c010804703be00841ad841913720a342508263000a225c0ca8157026a007420082dd003602744c184870a72139c270807510c20e1c294806f0c36188c2b38a6b0b4200ba034c0350a12020c20c877d0942098c0478033007601a403586ed000a26d444b813506f901ae03983cf043e0924127806b03d226d2034c28d0942008c1318069009e0e84495836b096a0072041c4a1004602240418069009e0e8406e84fd06d5020e0a78167083226e401183350106276426082c510ba04ec59681e88113059c20c82ab01120dec4f540358efa00d439c4067861a125a00cc019082e059c0c38b1300ce241a049c3ff0a05006620b801913b22c4c4d14005800a2122015c005005501ae002806a8123001410b408f800a028a044c0050421021e00281ae810b0014073407d800a082203cc00500f101ee00280e080eb00142804073800a2cf2034c005164d018e00288f880c300145824059800a237a027c00506510106002832a806f0014196400f800a003a00ec00509420cd42668377065100660b180a68023092c058400d88aa0072005c04f013d002602c8072800b001c3ab801900f6002c004800502aa0734006831300ea058c0308011017a22d412480851372018c1fd89fd006e005c18084cb0c2e14d201bc00502aa07340448784800b00140df8011010a01ec4dc800b0d8a1e1c0728040800b01d4002857f0326053401b808700110016042807b062600140a081810012006400589b9002202f403183ff138200cc07a825b05c61df2005c08500f6002401b800d000a01f403481410122060405c87830016287c3be808f01160252048c00900fa055403a8091006d01a6004807d02aa01a403a8037039202462bf8193010f02e43c1407d80d201d40b0861f03920214002814100d21274004807502c226e400c861f0452034c43089fd09c6289a034c0190012021c005816b00f60c4c19d8011017a02144dc806900ea055c01b86c50f0a2dac072807d038a1a6420e8092810f002401b8085001a021c50f8785079a1e0a043c08f00f6021c3c2408f835201ea03ec07b002203944d4857502d100263bd807d00121d5a03ec085137201ec00880490b6e2a84362827b006f1e0400ccb8b0061002600881cf011e052c0a4804902ae0614008807b068a073c00280090b6e16041358aa3069e032413c82c9023601f40718019013600dc35e408f8faa014203dc0070efe09143ab8ab100f60014300878080f701ec04289b90d8901ee03d81bf011d01ee0088085000a04fc0ab807a811f0044072803900da15ec2d480f7016d01ee05f89aa80eb02140028b42802f06fc0404011800e1d5c38b80af0efe1c5c056801700221dec052877c802f00443bd80090e2e02bc05680050c0202144dc8075002e1bb203ac2e314c2056a00bc0490e2e02b41218b2f1569004638b80ad010a2ad439c808f002e2d9c3c4807501221e143c3849d0021005e00286010f0201443f0807b0b86023c4088085001203043c383430132005c2f888c3070e1e143be86c50b2e11544a4878305720ad2060c085001a287c58387830912)) (q (ReplayFast.packedGroup 3 0xd040428716800300040038757000a106c4dc80090efa01e403f8811006600ec12d8b0305c60d044e18ae08013097c0548bbb00561ce2000c00900da102c000803b001d0026004800308321e1420380070eae001420d88a70016009400d8a530f061254362877b05220cec5b2848d04f61ae2005c40b00c602aa002c781006200143c18167112e1804004c01500a9001600280090dae0054300400980121c5c4f386c500ae074c1a383ed090a00f4045878502121e22004c4d308ce059c30088db02a2005436b800d003a004c0be821b044e0044005873901a2043c004877d02121e245b380fe80130e2c15d80088027) (ReplayFast.packedGroup 1 0x30efe02ec00387570076007c36280010ef6001413d80070eae0134028808d0aca1f843c3826b1542)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17212 : (runProg 6 (evenMask 217) (s17212,get4 s17212 0) p17212).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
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
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h34 h50 h51 h57 h67 h74 h82 h85 h89 h98 h115 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u16 := (R (R (R (R Z6453 u21 21) u34 34) u85 85) u98 98)
  have u80 := (R (R (R (R Z6454 u21 21) u34 34) u85 85) u98 98)
  have u64 := (R (R (R (R Z6455 u21 21) u34 34) u85 85) u98 98)
  have u128 := (R (R (R (R Z6456 u21 21) u34 34) u85 85) u98 98)
  have u10 := (R (R (R (R (R Z7228 u21 21) u34 34) u74 74) u85 85) u98 98)
  have u25 := (R (R (R (R (R Z7633 u21 21) u34 34) u85 85) u89 89) u98 98)
  have u54 := (R (R (R (R (R Z7647 u21 21) u34 34) u85 85) u98 98) u118 118)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s17212 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R u96 Z1457 96),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3824⟩,⟨(R Z322 u3 3),(R Z1841 u34 34),(R Z2834 u115 115),Z4607⟩,⟨(R Z644 u9 9),(R u112 Z2061 112),(R Z3100 u128 128),(R (R Z7133 u34 34) u98 98)⟩,⟨(R u82 Z1138 82),(R u112 Z2285 112),Z3428,(R (R (R (R Z7646 u21 21) u34 34) u85 85) u98 98)⟩⟩,⟨⟨(R (R Z165 u2 2) u3 3),(R u96 Z1556 96),Z2647,Z3870⟩,⟨Z380,Z1897,(R u113 Z2927 113),Z5240⟩,⟨Z761,Z2125,Z3154,(R (R Z7341 u21 21) u85 85)⟩,⟨(R Z1200 u85 85),Z2334,Z3553,(R (R Z7677 u21 21) u85 85)⟩⟩,⟨⟨(R u1 Z201 1),(R u96 Z1606 96),(R Z2679 u115 115),Z4211⟩,⟨Z519,(R (R Z1971 u98 98) u118 118),Z2988,(R (R Z6781 u21 21) u85 85)⟩,⟨(R u82 (R Z934 u81 81) 82),Z2189,Z3250,(R (R Z7431 u21 21) u85 85)⟩,⟨(R u25 Z1311 25),(R u112 Z2377 112),Z3663,(R (R Z7758 u34 34) u98 98)⟩⟩,⟨⟨Z286,(R u113 (R u65 Z1704 65) 113),(R u54 Z2754 54),Z4407⟩,⟨(R Z564 u67 67),Z2015,Z3032,(R (R Z6981 u21 21) u85 85)⟩,⟨(R u82 Z1016 82),Z2231,Z3327,(R (R Z7576 u21 21) u85 85)⟩,⟨Z1405,(R u112 Z2429 112),Z3763,Z1405⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1502,(R u113 Z2508 113),Z3848⟩,⟨Z330,Z1853,(R Z2839 u115 115),Z4671⟩,⟨Z666,(R u112 Z2070 112),Z3105,Z7139⟩,⟨(R Z1172 u21 21),Z2312,Z3446,(R (R (R (R Z7651 u21 21) u34 34) u85 85) u98 98)⟩⟩,⟨⟨Z183,(R u96 Z1560 96),(R (R Z2652 u50 50) u51 51),Z3881⟩,⟨(R Z404 u80 80),Z1905,Z2946,Z5521⟩,⟨(R Z771 u80 80),Z2133,Z3158,(R (R Z7355 u34 34) u98 98)⟩,⟨(R u96 Z1235 96),Z2340,Z3561,(R (R Z7686 u21 21) u85 85)⟩⟩,⟨⟨(R u65 Z221 65),(R u96 Z1643 96),(R u54 (R u49 Z2687 49) 54),Z4247⟩,⟨(R (R Z536 u3 3) u9 9),Z1977,Z2994,(R (R Z6825 u21 21) u85 85)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z2209,(R Z3260 u128 128),(R (R Z7445 u34 34) u98 98)⟩,⟨(R u82 Z1351 82),(R u112 Z2387 112),Z3697,(R (R Z7767 u34 34) u98 98)⟩⟩,⟨⟨Z294,(R (R Z1788 u3 3) u51 51),Z2795,Z4471⟩,⟨Z600,Z2020,(R Z3046 u115 115),(R (R Z7072 u34 34) u98 98)⟩,⟨Z1021,Z2239,Z3357,(R (R Z7590 u34 34) u98 98)⟩,⟨(R Z1409 u89 89),(R u112 Z2433 112),Z3771,(R Z1409 u89 89)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z1517 u85 85) u89 89),(R u113 Z2518 113),Z3855⟩,⟨Z346,(R Z1867 u98 98),Z2876,Z4719⟩,⟨(R Z695 u16 16),(R u112 Z2076 112),(R Z3126 u57 57),(R (R Z7297 u34 34) u98 98)⟩,⟨Z1191,Z2319,Z3498,(R (R Z7661 u21 21) u85 85)⟩⟩,⟨⟨(R Z188 u67 67),(R u32 Z1580 32),Z2671,Z4047⟩,⟨(R u65 Z450 65),Z1919,Z2973,Z5684⟩,⟨(R Z775 u80 80),(R u10 Z2146 10),(R (R Z3206 u118 118) u128 128),(R (R Z7360 u34 34) u98 98)⟩,⟨(R u96 Z1244 96),Z2344,Z3642,(R (R Z7738 u34 34) u98 98)⟩⟩,⟨⟨(R u65 Z233 65),(R u96 Z1649 96),(R u113 Z2718 113),Z4315⟩,⟨Z548,Z1996,Z2998,(R (R Z6847 u34 34) u98 98)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z2219,Z3319,(R (R Z7450 u34 34) u98 98)⟩,⟨(R u25 Z1375 25),Z2399,Z3704,Z7804⟩⟩,⟨⟨Z300,(R Z1812 u115 115),(R Z2808 u51 51),Z4527⟩,⟨(R (R Z617 u74 74) u80 80),Z2026,(R Z3051 u115 115),(R (R Z7110 u21 21) u85 85)⟩,⟨Z1025,(R u48 Z2253 48),Z3388,(R (R Z7595 u34 34) u98 98)⟩,⟨(R u96 Z1440 96),(R u112 Z2437 112),Z3794,(R u96 Z1440 96)⟩⟩⟩,⟨⟨⟨Z161,(R u96 Z1546 96),(R u113 (R u82 Z2557 82) 113),Z3866⟩,⟨(R Z351 u67 67),Z1886,(R Z2891 u128 128),Z5038⟩,⟨(R (R Z723 u74 74) u80 80),(R (R Z2109 u9 9) u57 57),Z3143,(R (R Z7335 u21 21) u85 85)⟩,⟨(R Z1195 u85 85),Z2329,Z3505,(R (R Z7666 u21 21) u85 85)⟩⟩,⟨⟨(R Z192 u67 67),(R u96 Z1602 96),(R Z2675 u115 115),Z4120⟩,⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z1924,Z2984,Z5770⟩,⟨(R u82 (R Z930 u81 81) 82),(R (R Z2184 u74 74) u98 98),Z3211,(R (R (R (R Z7424 u21 21) u34 34) u85 85) u98 98)⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R u48 Z2351 48),Z3651,(R (R Z7746 u34 34) u98 98)⟩⟩,⟨⟨(R Z272 u2 2),(R u49 (R u1 Z1675 1) 49),(R u54 Z2737 54),Z4367⟩,⟨(R Z559 u67 67),Z2009,(R (R Z3020 u51 51) u57 57),(R (R Z6973 u21 21) u85 85)⟩,⟨Z995,Z2226,Z3323,(R (R Z7570 u21 21) u85 85)⟩,⟨Z1395,(R u48 Z2407 48),Z3733,Z1395⟩⟩,⟨⟨Z315,Z1818,Z2817,Z4543⟩,⟨Z628,(R u48 Z2044 48),Z3081,(R (R Z7116 u21 21) u85 85)⟩,⟨(R u82 Z1030 82),(R u112 Z2275 112),Z3418,Z7629⟩,⟨(R u96 Z1450 96),(R u112 Z2474 112),Z3818,(R u96 Z1450 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u96 Z1458 96),(R u49 Z2500 49),Z3830⟩,⟨(R Z323 u3 3),Z1850,(R Z2835 u115 115),Z4615⟩,⟨Z645,(R u112 Z2064 112),(R Z3101 u128 128),(R (R Z7134 u34 34) u98 98)⟩,⟨(R (R Z1145 u85 85) u118 118),(R u112 Z2286 112),Z3430,(R (R (R (R Z7648 u21 21) u34 34) u85 85) u98 98)⟩⟩,⟨⟨Z178,(R u96 Z1557 96),Z2648,Z3871⟩,⟨Z382,Z1899,(R u113 Z2930 113),Z5243⟩,⟨Z764,Z2128,Z3155,(R (R Z7342 u21 21) u85 85)⟩,⟨(R u32 Z1206 32),Z2335,Z3555,(R (R Z7683 u21 21) u85 85)⟩⟩,⟨⟨(R u1 Z205 1),(R u96 Z1607 96),Z2681,Z4223⟩,⟨Z522,(R (R Z1973 u98 98) u118 118),Z2989,(R (R Z6808 u34 34) u98 98)⟩,⟨Z936,Z2203,Z3252,(R (R Z7432 u21 21) u85 85)⟩,⟨(R u25 Z1314 25),(R u112 Z2378 112),Z3665,(R (R Z7763 u34 34) u98 98)⟩⟩,⟨⟨Z289,(R u113 (R u65 Z1705 65) 113),(R u54 (R Z2755 u50 50) 54),Z4415⟩,⟨Z565,Z2016,Z3035,(R (R Z7000 u34 34) u98 98)⟩,⟨(R u82 Z1017 82),Z2232,Z3328,(R (R Z7577 u21 21) u85 85)⟩,⟨Z1406,(R u112 Z2430 112),Z3765,Z1406⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1508,(R u113 Z2509 113),Z3850⟩,⟨Z336,Z1854,Z2840,Z4695⟩,⟨Z669,(R u112 Z2071 112),Z3108,Z7146⟩,⟨Z1180,Z2313,Z3447,(R (R Z7652 u21 21) u85 85)⟩⟩,⟨⟨Z185,(R u96 Z1561 96),Z2665,Z3983⟩,⟨(R Z405 u80 80),Z1907,Z2958,Z5562⟩,⟨(R Z772 u80 80),Z2134,(R u54 Z3163 54),(R (R Z7356 u34 34) u98 98)⟩,⟨(R u96 Z1236 96),Z2341,Z3613,(R (R Z7687 u21 21) u85 85)⟩⟩,⟨⟨(R u65 Z225 65),(R u96 Z1644 96),(R u49 Z2692 49),Z4251⟩,⟨(R (R Z538 u3 3) u9 9),Z1989,Z2995,(R (R Z6840 u34 34) u98 98)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z2212,(R Z3261 u128 128),(R (R Z7446 u34 34) u98 98)⟩,⟨(R (R Z1356 u74 74) u89 89),(R u112 Z2388 112),Z3699,(R (R Z7768 u34 34) u98 98)⟩⟩,⟨⟨Z295,(R (R Z1789 u3 3) u51 51),Z2796,Z4507⟩,⟨(R (R Z612 u74 74) u80 80),Z2021,(R Z3047 u115 115),(R (R Z7095 u21 21) u85 85)⟩,⟨Z1022,Z2240,Z3380,(R (R Z7591 u34 34) u98 98)⟩,⟨(R Z1410 u89 89),(R u112 Z2434 112),Z3773,(R Z1410 u89 89)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z1518 u85 85) u89 89),(R (R u113 (R Z2521 u81 81) 113) u115 115),Z3856⟩,⟨(R Z347 u67 67),(R Z1868 u98 98),(R (R Z2887 u118 118) u128 128),Z4727⟩,⟨Z706,Z2083,(R Z3130 u57 57),(R (R Z7320 u21 21) u85 85)⟩,⟨Z1192,Z2326,Z3500,(R (R Z7663 u21 21) u85 85)⟩⟩,⟨⟨(R Z189 u67 67),(R u96 Z1599 96),Z2672,Z4079⟩,⟨(R (R Z455 u74 74) u89 89),Z1920,Z2978,Z5742⟩,⟨(R u82 Z920 82),(R Z2157 u34 34),(R Z3207 u128 128),(R (R Z7361 u34 34) u98 98)⟩,⟨(R u96 Z1245 96),Z2345,Z3644,(R (R Z7739 u34 34) u98 98)⟩⟩,⟨⟨(R u65 Z238 65),(R u96 Z1652 96),(R u113 Z2719 113),Z4335⟩,⟨Z550,Z2004,Z2999,(R (R Z6889 u21 21) u85 85)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z2223,Z3320,(R (R Z7451 u34 34) u98 98)⟩,⟨(R u25 Z1376 25),(R u48 Z2403 48),Z3706,Z7816⟩⟩,⟨⟨Z309,(R (R Z1814 u67 67) u115 115),(R Z2809 u51 51),Z4531⟩,⟨Z618,Z2028,Z3052,(R (R Z7111 u21 21) u85 85)⟩,⟨(R u82 Z1027 82),(R u112 Z2269 112),Z3412,(R (R Z7596 u34 34) u98 98)⟩,⟨(R u96 Z1444 96),(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3799,(R u96 Z1444 96)⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),(R u96 Z1547 96),Z2628,Z3867⟩,⟨(R Z352 u67 67),Z1887,(R (R Z2892 u118 118) u128 128),Z5066⟩,⟨Z724,Z2110,Z3145,(R (R Z7337 u21 21) u85 85)⟩,⟨(R Z1196 u85 85),Z2330,Z3506,(R (R Z7669 u21 21) u85 85)⟩⟩,⟨⟨Z194,(R u96 Z1603 96),(R Z2676 u115 115),Z4123⟩,⟨(R u10 (R (R Z484 u2 2) u9 9) 10),(R u54 Z1934 54),Z2985,(R (R Z6719 u21 21) u85 85)⟩,⟨(R u82 (R Z931 u81 81) 82),(R (R Z2186 u74 74) u98 98),Z3222,(R (R Z7426 u21 21) u85 85)⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R u48 Z2359 48),Z3653,(R (R Z7747 u34 34) u98 98)⟩⟩,⟨⟨Z276,(R u49 (R u1 Z1678 1) 49),(R u54 Z2748 54),Z4379⟩,⟨(R Z560 u67 67),Z2010,(R (R Z3021 u51 51) u57 57),(R (R Z6974 u21 21) u85 85)⟩,⟨Z996,Z2227,Z3324,(R (R Z7572 u21 21) u85 85)⟩,⟨Z1396,(R u48 Z2408 48),Z3756,Z1396⟩⟩,⟨⟨Z316,Z1828,Z2823,Z4547⟩,⟨Z634,(R u48 Z2045 48),Z3087,(R (R Z7117 u21 21) u85 85)⟩,⟨(R u82 Z1031 82),(R u112 Z2279 112),Z3420,(R (R (R (R Z7643 u21 21) u34 34) u85 85) u98 98)⟩,⟨(R u96 Z1451 96),(R u112 Z2477 112),Z3820,(R u96 Z1451 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1466,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z3842⟩,⟨(R Z326 u3 3),Z1851,(R Z2836 u115 115),Z4635⟩,⟨Z657,(R u112 Z2065 112),(R Z3103 u128 128),(R (R Z7135 u34 34) u98 98)⟩,⟨Z1148,(R u112 Z2287 112),Z3443,(R (R (R (R Z7649 u21 21) u34 34) u85 85) u98 98)⟩⟩,⟨⟨Z179,(R u96 Z1558 96),(R (R Z2649 u50 50) u51 51),Z3875⟩,⟨Z383,Z1900,(R u113 Z2933 113),Z5266⟩,⟨Z767,Z2130,Z3156,(R (R Z7353 u34 34) u98 98)⟩,⟨(R u96 Z1229 96),Z2338,Z3559,(R (R Z7684 u21 21) u85 85)⟩⟩,⟨⟨(R u1 Z207 1),(R u96 Z1608 96),(R u54 (R u49 Z2682 49) 54),Z4227⟩,⟨(R (R Z533 u3 3) u9 9),(R (R Z1975 u98 98) u118 118),Z2990,(R (R (R (R Z6819 u21 21) u34 34) u85 85) u98 98)⟩,⟨Z941,Z2204,Z3255,(R (R Z7433 u21 21) u85 85)⟩,⟨(R u25 (R u10 Z1317 10) 25),(R u112 Z2385 112),Z3668,(R (R Z7764 u34 34) u98 98)⟩⟩,⟨⟨Z291,Z1765,(R u54 (R Z2757 u50 50) 54),Z4419⟩,⟨(R u10 Z567 10),Z2018,Z3038,(R (R Z7056 u21 21) u85 85)⟩,⟨(R u82 Z1018 82),Z2235,Z3351,(R (R Z7588 u34 34) u98 98)⟩,⟨(R Z1407 u89 89),(R u112 Z2431 112),Z3767,(R Z1407 u89 89)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1513 u85 85) u89 89),(R u113 Z2515 113),Z3852⟩,⟨Z341,(R Z1865 u98 98),(R u54 Z2841 54),Z4707⟩,⟨Z670,(R u112 Z2073 112),Z3115,Z7159⟩,⟨Z1181,Z2314,Z3451,(R (R Z7656 u21 21) u85 85)⟩⟩,⟨⟨Z186,(R u32 Z1575 32),Z2667,Z3995⟩,⟨(R u65 Z443 65),Z1911,(R (R Z2970 u50 50) u57 57),Z5633⟩,⟨(R Z773 u80 80),Z2135,Z3191,(R (R Z7358 u34 34) u98 98)⟩,⟨(R u96 Z1241 96),Z2342,Z3614,(R (R Z7734 u34 34) u98 98)⟩⟩,⟨⟨(R u65 Z227 65),(R u96 Z1645 96),(R u49 Z2693 49),Z4271⟩,⟨Z542,Z1990,Z2996,(R (R Z6842 u34 34) u98 98)⟩,⟨Z967,Z2217,(R Z3262 u128 128),(R (R Z7447 u34 34) u98 98)⟩,⟨Z1360,(R u112 Z2389 112),Z3701,Z7770⟩⟩,⟨⟨Z296,(R (R Z1791 u3 3) u51 51),Z2797,Z4515⟩,⟨(R (R Z614 u74 74) u80 80),Z2022,(R Z3049 u115 115),(R (R (R (R Z7108 u21 21) u34 34) u85 85) u98 98)⟩,⟨Z1023,Z2241,Z3384,(R (R Z7593 u34 34) u98 98)⟩,⟨(R Z1412 u89 89),(R u112 Z2435 112),Z3774,(R Z1412 u89 89)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R u32 Z1520 32),(R u113 Z2550 113),Z3857⟩,⟨(R Z348 u67 67),(R Z1870 u98 98),(R (R Z2888 u118 118) u128 128),Z4731⟩,⟨Z717,(R (R Z2107 u9 9) u57 57),(R Z3131 u57 57),(R (R Z7322 u34 34) u98 98)⟩,⟨Z1193,Z2327,Z3501,(R (R Z7664 u21 21) u85 85)⟩⟩,⟨⟨(R Z190 u67 67),(R u96 Z1600 96),Z2673,Z4111⟩,⟨(R u10 Z475 10),Z1922,Z2979,Z5745⟩,⟨(R u82 Z923 82),Z2165,(R (R Z3208 u118 118) u128 128),(R (R Z7411 u21 21) u85 85)⟩,⟨(R u96 Z1247 96),Z2346,Z3647,(R (R Z7740 u34 34) u98 98)⟩⟩,⟨⟨(R Z244 u85 85),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R u113 Z2724 113),Z4355⟩,⟨Z554,Z2006,Z3005,(R (R Z6934 u21 21) u85 85)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z2224,Z3321,(R (R Z7452 u34 34) u98 98)⟩,⟨Z1380,(R u48 Z2404 48),Z3708,Z1380⟩⟩,⟨⟨Z310,(R (R Z1815 u67 67) u115 115),(R Z2810 u51 51),Z4535⟩,⟨Z622,Z2029,Z3054,(R (R Z7114 u21 21) u85 85)⟩,⟨(R u82 Z1028 82),(R u112 Z2273 112),Z3413,Z7608⟩,⟨(R u96 Z1445 96),(R u112 Z2472 112),Z3800,(R u96 Z1445 96)⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),(R u96 Z1548 96),Z2645,Z3868⟩,⟨Z353,Z1894,(R u113 Z2921 113),Z5146⟩,⟨Z735,Z2113,Z3152,(R (R Z7339 u21 21) u85 85)⟩,⟨(R Z1197 u85 85),Z2332,Z3540,(R (R Z7670 u21 21) u85 85)⟩⟩,⟨⟨(R u1 Z195 1),(R u96 Z1604 96),(R Z2677 u115 115),Z4187⟩,⟨Z512,Z1954,Z2986,(R (R Z6738 u34 34) u98 98)⟩,⟨(R u82 (R Z932 u81 81) 82),(R (R Z2187 u74 74) u98 98),(R Z3235 u64 64),(R (R Z7428 u21 21) u85 85)⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R u112 Z2375 112),Z3654,(R (R Z7755 u34 34) u98 98)⟩⟩,⟨⟨Z277,(R u49 (R u1 Z1679 1) 49),(R u54 Z2749 54),Z4387⟩,⟨(R Z562 u67 67),Z2013,(R (R Z3023 u51 51) u57 57),(R (R Z6978 u21 21) u85 85)⟩,⟨Z997,Z2229,Z3325,(R (R Z7574 u21 21) u85 85)⟩,⟨Z1403,(R u48 Z2411 48),Z3760,Z1403⟩⟩,⟨⟨Z320,(R Z1839 u34 34),Z2827,Z4551⟩,⟨(R Z640 u9 9),(R u48 Z2050 48),Z3092,(R (R Z7128 u34 34) u98 98)⟩,⟨Z1095,(R u112 Z2280 112),Z3424,(R (R (R (R Z7644 u21 21) u34 34) u85 85) u98 98)⟩,⟨(R u96 Z1452 96),(R u112 Z2478 112),Z3821,(R u96 Z1452 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u25 Z1485 25),(R u113 Z2507 113),Z3847⟩,⟨Z329,Z1852,(R Z2838 u115 115),Z4647⟩,⟨Z665,(R u112 Z2067 112),(R Z3104 u128 128),(R (R Z7136 u34 34) u98 98)⟩,⟨Z1167,Z2295,Z3445,(R (R (R (R Z7650 u21 21) u34 34) u85 85) u98 98)⟩⟩,⟨⟨Z182,(R u96 Z1559 96),(R (R Z2651 u50 50) u51 51),Z3880⟩,⟨(R Z403 u80 80),Z1901,(R u113 Z2936 113),Z5307⟩,⟨Z768,Z2131,Z3157,(R (R Z7354 u34 34) u98 98)⟩,⟨(R u96 Z1232 96),Z2339,Z3560,(R (R Z7685 u21 21) u85 85)⟩⟩,⟨⟨(R u1 Z212 1),(R (R u32 (R Z1642 u16 16) 32) u64 64),(R u54 (R u49 Z2686 49) 54),Z4243⟩,⟨(R (R Z534 u3 3) u9 9),(R (R Z1976 u98 98) u118 118),Z2993,(R (R Z6821 u21 21) u85 85)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z2205,(R Z3258 u128 128),(R (R Z7444 u34 34) u98 98)⟩,⟨(R u82 Z1348 82),(R u112 Z2386 112),Z3670,(R (R Z7766 u34 34) u98 98)⟩⟩,⟨⟨Z293,Z1770,Z2787,Z4455⟩,⟨Z599,Z2019,Z3044,(R (R Z7070 u21 21) u85 85)⟩,⟨(R u82 Z1019 82),Z2238,Z3352,(R (R Z7589 u34 34) u98 98)⟩,⟨(R Z1408 u89 89),(R u112 Z2432 112),Z3769,(R Z1408 u89 89)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),(R (R Z1514 u85 85) u89 89),(R u113 Z2516 113),Z3854⟩,⟨Z342,(R Z1866 u98 98),Z2872,Z4715⟩,⟨(R u10 Z676 10),(R u112 Z2074 112),Z3121,(R (R Z7295 u21 21) u85 85)⟩,⟨Z1184,Z2315,Z3465,(R (R Z7659 u21 21) u85 85)⟩⟩,⟨⟨Z187,(R u32 Z1576 32),Z2669,Z4007⟩,⟨(R u65 Z447 65),Z1918,(R (R Z2971 u50 50) u57 57),Z5677⟩,⟨(R Z774 u80 80),Z2136,(R (R Z3205 u118 118) u128 128),(R (R Z7359 u34 34) u98 98)⟩,⟨(R u96 Z1242 96),Z2343,Z3617,(R (R Z7737 u34 34) u98 98)⟩⟩,⟨⟨(R u65 Z231 65),(R u96 Z1648 96),(R u49 Z2698 49),Z4311⟩,⟨Z545,Z1993,Z2997,(R (R Z6844 u34 34) u98 98)⟩,⟨(R (R Z984 u81 81) u115 115),Z2218,Z3317,(R (R Z7449 u34 34) u98 98)⟩,⟨(R u25 Z1374 25),(R u112 Z2390 112),Z3703,Z7783⟩⟩,⟨⟨Z298,Z1796,Z2807,Z4519⟩,⟨(R Z616 u80 80),Z2025,(R Z3050 u115 115),(R (R Z7109 u21 21) u85 85)⟩,⟨Z1024,Z2242,Z3385,(R (R Z7594 u34 34) u98 98)⟩,⟨(R u32 Z1424 32),(R u112 Z2436 112),Z3793,(R u32 Z1424 32)⟩⟩⟩,⟨⟨⟨Z160,(R u32 Z1535 32),(R u113 (R u82 Z2552 82) 113),Z3861⟩,⟨(R Z349 u67 67),Z1871,(R (R Z2890 u118 118) u128 128),Z4984⟩,⟨(R (R Z720 u74 74) u80 80),(R (R Z2108 u9 9) u57 57),Z3141,(R (R (R (R Z7333 u21 21) u34 34) u85 85) u98 98)⟩,⟨Z1194,Z2328,Z3503,(R (R Z7665 u21 21) u85 85)⟩⟩,⟨⟨(R Z191 u67 67),(R u96 Z1601 96),Z2674,Z4119⟩,⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z1923,Z2983,Z5751⟩,⟨(R u82 Z924 82),Z2168,(R (R Z3210 u118 118) u128 128),(R (R Z7413 u34 34) u98 98)⟩,⟨(R u25 Z1255 25),Z2347,Z3649,(R (R Z7741 u34 34) u98 98)⟩⟩,⟨⟨Z247,Z1659,(R (R Z2731 u85 85) u118 118),Z4363⟩,⟨Z557,Z2007,Z3009,(R (R (R (R Z6972 u21 21) u34 34) u85 85) u98 98)⟩,⟨Z989,Z2225,Z3322,(R (R (R (R Z7568 u21 21) u34 34) u85 85) u98 98)⟩,⟨Z1394,(R u48 Z2405 48),Z3719,Z1394⟩⟩,⟨⟨Z314,(R (R Z1817 u67 67) u115 115),(R Z2813 u51 51),Z4539⟩,⟨Z626,(R u48 Z2041 48),Z3080,(R (R Z7115 u21 21) u85 85)⟩,⟨(R u82 Z1029 82),(R u112 Z2274 112),Z3417,Z7611⟩,⟨(R u96 Z1446 96),(R u112 Z2473 112),Z3810,(R u96 Z1446 96)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R u96 Z1549 96),Z2646,Z3869⟩,⟨Z354,Z1896,(R u113 Z2924 113),Z5224⟩,⟨(R Z748 u16 16),Z2121,Z3153,(R (R Z7340 u21 21) u85 85)⟩,⟨(R Z1198 u85 85),Z2333,Z3542,(R (R Z7672 u21 21) u85 85)⟩⟩,⟨⟨(R u1 Z199 1),(R u96 Z1605 96),(R Z2678 u115 115),Z4199⟩,⟨Z518,Z1959,Z2987,(R (R Z6767 u21 21) u85 85)⟩,⟨(R u82 (R Z933 u81 81) 82),(R (R Z2188 u74 74) u98 98),Z3248,(R (R Z7430 u21 21) u85 85)⟩,⟨Z1307,(R u112 Z2376 112),Z3656,(R (R Z7757 u34 34) u98 98)⟩⟩,⟨⟨Z284,(R u113 (R u65 Z1701 65) 113),(R u54 Z2750 54),Z4391⟩,⟨(R Z563 u67 67),Z2014,(R (R Z3025 u51 51) u57 57),(R (R Z6979 u21 21) u85 85)⟩,⟨Z999,Z2230,Z3326,(R (R Z7575 u21 21) u85 85)⟩,⟨Z1404,(R u112 Z2428 112),Z3761,Z1404⟩⟩,⟨⟨(R Z321 u3 3),(R Z1840 u34 34),Z2833,Z4587⟩,⟨(R Z643 u9 9),(R u112 Z2058 112),(R Z3099 u128 128),(R (R Z7131 u34 34) u98 98)⟩,⟨(R u82 Z1133 82),(R u112 Z2281 112),Z3427,(R (R (R (R Z7645 u21 21) u34 34) u85 85) u98 98)⟩,⟨(R u96 Z1456 96),(R u112 Z2481 112),Z3823,(R u96 Z1456 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17212 ok17212)
