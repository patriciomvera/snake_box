import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s42502 : Store4 := (node (node (node (node (node (node (lf 2113546) (lf 3326217) (lf 9002704744784033169430) (lf 2113546)) (node (lf 1315079681447624741) (lf 7896161310237346398232) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1548449) (lf 9372063014101892137072) (lf 1548449) (lf 1548449)) (node (lf 761937) (lf 1125974681820758024) (lf 761937) (lf 761937))) (node (node (lf 112710479126669) (lf 3424567) (lf 9224317877447106904090) (lf 112710479126669)) (node (lf 1342130966160048138) (lf 8043708243428550230044) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 44535523106831) (lf 1107962482066202636) (lf 44535523106831) (lf 44535523106831)) (node (lf 138554573095084) (lf 675616911396077580) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 29139004497941) (lf 3408241) (lf 9003056051943247773766) (lf 29139004497941)) (node (lf 133053390700690) (lf 7379517376979811090472) (lf 133053390700690) (lf 133053390700690)) (node (lf 102762974726248130400632852) (lf 1157533965952270358) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 134705544077493) (lf 9224470992137856385036) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 102814874558603) (lf 6862972500923845558288) (lf 102814874558603) (lf 102814874558603)) (node (lf 11585104751533025091610) (lf 7822338320538517733428) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 51133398278171) (lf 1157559257941311558) (lf 51133398278171) (lf 51133398278171)) (node (lf 1144052860663513306) (lf 9076897040647423164430) (lf 1144052860663513306) (lf 1144052860663513306)))) (node (node (node (lf 1188989886728896521) (lf 3326229) (lf 9076545764274534137878) (lf 1188989886728896521)) (node (lf 161631296618535) (lf 8855148809891132719132) (lf 161631296618535) (lf 161631296618535)) (node (lf 179225630408775) (lf 725162012505718792) (lf 179225630408775) (lf 179225630408775)) (node (lf 1777825) (lf 9002704737087451774984) (lf 1777825) (lf 1777825))) (node (node (lf 43432789811215) (lf 3342661) (lf 9076545771971115532324) (lf 43432789811215)) (node (lf 7449485359) (lf 8043555122140730982430) (lf 7449485359) (lf 7449485359)) (node (lf 16040714383) (lf 1157515273717448718) (lf 16040714383) (lf 16040714383)) (node (lf 140203907735759) (lf 8559964867118130970636) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1252047979033116695) (lf 3375481) (lf 9076897078030818508882) (lf 1252047979033116695)) (node (lf 1098981675520925860) (lf 8043735271623384268840) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 47834326425623) (lf 1044923634571608090) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204444672243) (lf 7748308128972945932302) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 33537051025421) (lf 7896107262643771342864) (lf 33537051025421) (lf 33537051025421)) (node (lf 4094009373) (lf 8043699252721969889338) (lf 4094009373) (lf 4094009373)) (node (lf 138003407855771) (lf 1099005863232700520) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980549821) (lf 945840589646282772) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 900812294652559497) (lf 3391773) (lf 9224416954439885979670) (lf 900812294652559497)) (node (lf 57727112224777) (lf 7379481341585722294300) (lf 57727112224777) (lf 57727112224777)) (node (lf 7047028745) (lf 1157559253780561928) (lf 7047028745) (lf 7047028745)) (node (lf 62129453998121) (lf 9076545756577952743432) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 783713206245908618) (lf 3227987) (lf 9224416962136467374116) (lf 783713206245908618)) (node (lf 1071953480082833550) (lf 7822257243650597011486) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14027448465) (lf 1125988427059118094) (lf 14027448465) (lf 14027448465)) (node (lf 16175194289) (lf 7748371178268217606156) (lf 16175194289) (lf 16175194289))) (node (node (lf 13745439023113) (lf 3441021) (lf 13745439023113) (lf 13745439023113)) (node (lf 12282290327) (lf 7822338316140471222316) (lf 12282290327) (lf 12282290327)) (node (lf 135804116164759) (lf 1044925284308811812) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528440393833) (lf 7305649321597894688782) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 52228882915351) (lf 7379400274593406222360) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228309039) (lf 8855365006862502707272) (lf 4228309039) (lf 4228309039)) (node (lf 14832853149) (lf 630578715964833800) (lf 14832853149) (lf 14832853149)) (node (lf 9445881521099733975230) (lf 1044926379994693652) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 42332338626571) (lf 3227943) (lf 7748380193164053757978) (lf 42332338626571)) (node (lf 128104447385737) (lf 7379535384781250838556) (lf 128104447385737) (lf 128104447385737)) (node (lf 14698537099) (lf 891789696731193356) (lf 14698537099) (lf 14698537099)) (node (lf 1117020815994978472) (lf 9076870015751124008968) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 82209907429036952849072136) (lf 3162467) (lf 9076743931454231822374) (lf 82209907429036952849072136)) (node (lf 11879686289) (lf 9150566932148176764958) (lf 11879686289) (lf 11879686289)) (node (lf 981902380739747986) (lf 141301337702420) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 66528305913909) (lf 9002902897670079692812) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 32437673631771) (lf 6862891436130552741904) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416639129) (lf 7822347324439237607470) (lf 12416639129) (lf 12416639129)) (node (lf 8120901705) (lf 1157552658723962918) (lf 8120901705) (lf 8120901705)) (node (lf 69827377979451) (lf 8781541969884674048014) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 7010483411371519295630) (lf 7822230218754297856024) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 516157) (lf 9150666037728258162766) (lf 516157) (lf 516157)) (node (lf 6375989279) (lf 7305550239107557474312) (lf 6375989279) (lf 6375989279)) (node (lf 3227907) (lf 1071984262045827092) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 9799024772) (lf 3211535) (lf 7305649325995941199894) (lf 9799024772)) (node (lf 99517413531813) (lf 9372080980121890029592) (lf 99517413531813) (lf 99517413531813)) (node (lf 2105529) (lf 88520082333708) (lf 2105529) (lf 2105529)) (node (lf 106390194915959185433296928) (lf 7305586267904576503816) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 112711552835717) (lf 3375425) (lf 9224416956638909235226) (lf 112711552835717)) (node (lf 4094009381) (lf 8855419025868775440412) (lf 4094009381) (lf 4094009381)) (node (lf 12322848423588720590862) (lf 1125976880844120076) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1957999) (lf 891789696731086860) (lf 1957999) (lf 1957999))) (node (node (lf 1243022086335823893) (lf 3506545) (lf 9076870049835984470086) (lf 1243022086335823893)) (node (lf 33538661720085) (lf 9297996775047603634216) (lf 33538661720085) (lf 33538661720085)) (node (lf 120960776315090) (lf 1157552657650221078) (lf 120960776315090) (lf 120960776315090)) (node (lf 9150688575524852891828) (lf 747675606019375118) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 120407194820747) (lf 9297942718657935556624) (lf 120407194820747) (lf 120407194820747)) (node (lf 12819325083) (lf 9372080995515052818484) (lf 12819325083) (lf 12819325083)) (node (lf 67626072694811) (lf 1157562556476244038) (lf 67626072694811) (lf 67626072694811)) (node (lf 1144052310303523002) (lf 738672804676943892) (lf 1144052310303523002) (lf 1144052310303523002)))) (node (node (node (lf 110510650499205) (lf 3326231) (lf 8781541974282720559126) (lf 110510650499205)) (node (lf 100067236446375) (lf 6420223628153316507676) (lf 100067236446375) (lf 100067236446375)) (node (lf 117661570236615) (lf 1157515273314795528) (lf 117661570236615) (lf 117661570236615)) (node (lf 2900074) (lf 7305649318299359805448) (lf 2900074) (lf 2900074))) (node (node (lf 43433863667727) (lf 3260743) (lf 8781541981979301953572) (lf 43433863667727)) (node (lf 7449600047) (lf 8043564129339985739806) (lf 7449600047) (lf 7449600047)) (node (lf 5436465229) (lf 1157533965415399438) (lf 5436465229) (lf 5436465229)) (node (lf 139654084813006) (lf 9224047653772882788364) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 100615985504407) (lf 3473785) (lf 9224444021117626990696) (lf 100615985504407)) (node (lf 65424633159703) (lf 9150566937645734903848) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 1107974029354909722) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204444672183) (lf 9076473702282449567758) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 85837127663781805736280084) (lf 9371846788543219826704) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685107373) (lf 9371873833230728282170) (lf 12685107373) (lf 12685107373)) (node (lf 6241869901) (lf 1157562558757945448) (lf 6241869901) (lf 6241869901)) (node (lf 69827243663455) (lf 1107970178647539732) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 106507) (lf 3359007) (lf 9076897045045469675542) (lf 106507)) (node (lf 101716168335525) (lf 8043564128240474112028) (lf 101716168335525) (lf 101716168335525)) (node (lf 119310502125705) (lf 88520081440780) (lf 119310502125705) (lf 119310502125705)) (node (lf 1621357445551554600) (lf 9076689871766028861448) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 927837191354310794) (lf 3391829) (lf 9076897052742051069988) (lf 927837191354310794)) (node (lf 3288719405) (lf 9150422816960100646942) (lf 3288719405) (lf 3288719405)) (node (lf 14027399313) (lf 141297310679060) (lf 14027399313) (lf 14027399313)) (node (lf 16846332147) (lf 9076536751577721241612) (lf 16846332147) (lf 16846332147))) (node (node (lf 84628054252200188107210772) (lf 3359103) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 135801968320663) (lf 9372080991117006307372) (lf 135801968320663) (lf 135801968320663)) (node (lf 8191327264458147414166) (lf 1157555957124677668) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113643749955257345633878072) (lf 9002749776382260445198) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 34636696838159) (lf 7379409281792660979736) (lf 34636696838159) (lf 34636696838159)) (node (lf 8523341871) (lf 8855392028460266979400) (lf 8523341871) (lf 8523341871)) (node (lf 16980353229) (lf 7305541231908302716936) (lf 16980353229) (lf 16980353229)) (node (lf 1056895) (lf 1125991174495322132) (lf 1056895) (lf 1056895)))) (node (node (node (lf 42333143965709) (lf 3506473) (lf 9076545766473557393434) (lf 42333143965709)) (node (lf 8560118005452542083208) (lf 8043618171436002656284) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14631403658) (lf 945832893064945676) (lf 14631403658) (lf 14631403658)) (node (lf 1007723) (lf 639588114242846732) (lf 1007723) (lf 1007723))) (node (node (lf 97316510998665) (lf 3309923) (lf 9224416963235979001894) (lf 97316510998665)) (node (lf 16174686353) (lf 9372080983420424912926) (lf 16174686353) (lf 16174686353)) (node (lf 1744981) (lf 134151224066068) (lf 1744981) (lf 1744981)) (node (lf 1675405039931916340) (lf 8781596011980690964492) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 32437673615371) (lf 8043483056850111528976) (lf 32437673615371) (lf 32437673615371)) (node (lf 16711622837) (lf 9298113871936450363438) (lf 16711622837) (lf 16711622837)) (node (lf 14564384969) (lf 1157559255793827878) (lf 14564384969) (lf 14564384969)) (node (lf 69827243499579) (lf 8560235084195285319694) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 8191210140627843072142) (lf 8043618169236979400728) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 499761) (lf 9150548947436481200212) (lf 499761) (lf 499761)) (node (lf 17114587355) (lf 9002650693891923230728) (lf 17114587355) (lf 17114587355)) (node (lf 3318163) (lf 1099009158747635732) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 90169349832837) (lf 3408145) (lf 9002749780780306956310) (lf 90169349832837)) (node (lf 810742502202318980) (lf 6641539521041959993372) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 9445588753034933305504) (lf 141303619682337) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105567) (lf 9002686722688942260232) (lf 2105567) (lf 2105567))) (node (node (lf 7527046280383705464964) (lf 3506497) (lf 9076897047244492931098) (lf 7527046280383705464964)) (node (lf 11068316686594672459788) (lf 9372026939125384740892) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 16040730831) (lf 141296773791758) (lf 16040730831) (lf 16040730831)) (node (lf 69826572574799) (lf 1098955282677137420) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1237015) (lf 3309941) (lf 9224480031222948347974) (lf 1237015)) (node (lf 11363716799950966136852) (lf 8855337967672552390696) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 134155184308437) (lf 1157560354231730198) (lf 134155184308437) (lf 134155184308437)) (node (lf 69827109511255) (lf 1071934784021889038) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 8043618172539944263826) (lf 7379517363785671557136) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 1126004373065261210) (lf 9150539923744552026166) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16846135515) (lf 1157555960211685458) (lf 16846135515) (lf 16846135515)) (node (lf 14020102025499227619420) (lf 1044917583901540372) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 92919001391241) (lf 3473689) (lf 8560235088593331830806) (lf 92919001391241)) (node (lf 1384489) (lf 7822176177757792567324) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 1157533965012746248) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 9002749773083725561864) (lf 16443580645) (lf 16443580645))) (node (node (lf 9961593105864873598986) (lf 3539273) (lf 8560235096289913225252) (lf 9961593105864873598986)) (node (lf 131403519221927) (lf 7822230222052832739358) (lf 131403519221927) (lf 131403519221927)) (node (lf 7583965261) (lf 1044913187533422606) (lf 7583965261) (lf 7583965261)) (node (lf 139654017433774) (lf 7748326142271943819276) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 118209782145171) (lf 3219847) (lf 9224471046013926146158) (lf 118209782145171)) (node (lf 12416639143) (lf 9372080988917983051816) (lf 12416639143) (lf 12416639143)) (node (lf 135804250415303) (lf 747687708901818404) (lf 135804250415303) (lf 135804250415303)) (node (lf 135805995245751) (lf 7305604285601620901902) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 846764701413228684) (lf 7896161305839299887120) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12685058205) (lf 9298140900131284402234) (lf 12685058205) (lf 12685058205)) (node (lf 8389369941) (lf 1126030759531855982) (lf 8389369941) (lf 8389369941)) (node (lf 115457138711704186634616894) (lf 945846087204503572) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 9597722763) (lf 3178789) (lf 7305649328194964455450) (lf 9597722763)) (node (lf 128104984289447) (lf 7379508363183486566428) (lf 128104984289447) (lf 128104984289447)) (node (lf 972891882211819656) (lf 725164211797442572) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 128108474212521) (lf 9002956938666584981512) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 44531361898509) (lf 3318163) (lf 8560181054193896308774) (lf 44531361898509)) (node (lf 3288670225) (lf 7896107270340352737310) (lf 3288670225) (lf 3288670225)) (node (lf 1522266157846528083) (lf 141297579147284) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16577880275) (lf 8560036924712169029644) (lf 16577880275) (lf 16577880275))) (node (node (lf 119309428007063) (lf 3506559) (lf 119309428007063) (lf 119309428007063)) (node (lf 8120639543) (lf 8043618181331607306286) (lf 8120639543) (lf 8120639543)) (node (lf 9076798001593970114710) (lf 1157560355171254308) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854497302812360920) (lf 7748380186566983991310) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 86441664369572614550798358) (lf 7379454317788934766616) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819325087) (lf 9372026963314640552008) (lf 12819325087) (lf 12819325087)) (node (lf 6376087639) (lf 9002641686692668473352) (lf 6376087639) (lf 6376087639)) (node (lf 2105599) (lf 1098987168514752532) (lf 2105599) (lf 2105599)))) (node (node (node (lf 9887797121270329483274) (lf 3244331) (lf 8781541976481743814682) (lf 9887797121270329483274)) (node (lf 3154485259) (lf 9371783744745506291740) (lf 3154485259) (lf 3154485259)) (node (lf 6241755149) (lf 1044912086343491596) (lf 6241755149) (lf 6241755149)) (node (lf 16980517069) (lf 6124958620587021942796) (lf 16980517069) (lf 16980517069))) (node (node (lf 7674638256168252850312) (lf 3260777) (lf 9224471006431507546150) (lf 7674638256168252850312)) (node (lf 16308986037) (lf 7822203205952626606120) (lf 16308986037) (lf 16308986037)) (node (lf 5704933397) (lf 725164212468531222) (lf 5704933397) (lf 5704933397)) (node (lf 139104664576181) (lf 8781695091172493295628) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10404224882845128286218) (lf 7526983229984559317008) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1531963) (lf 9371927869829187059758) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 945864778902454305) (lf 16711885013) (lf 16711885013)) (node (lf 140204713140467) (lf 9224317870850037137422) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 270361) (lf 7822320290746845429784) (lf 270361) (lf 270361)) (node (lf 96718788214909369626001440) (lf 9372081013107238862932) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967038111) (lf 693629111150739464) (lf 14967038111) (lf 14967038111)) (node (lf 3449251) (lf 1126034055449444372) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 40134926016521) (lf 3522833) (lf 7748380190965030502422) (lf 40134926016521)) (node (lf 1026919682631049348) (lf 7600770212876601507868) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 21743960140) (lf 1157502079175065608) (lf 21743960140) (lf 21743960140)) (node (lf 2105565) (lf 7305604282303086018568) (lf 2105565) (lf 2105565))) (node (node (lf 1171471) (lf 3195205) (lf 7748380198661611896868) (lf 1171471)) (node (lf 11611185293) (lf 7822176178857304195102) (lf 11611185293) (lf 11611185293)) (node (lf 16040714439) (lf 1157509776159227918) (lf 16040714439) (lf 16040714439)) (node (lf 69826438094895) (lf 6051207673089068548108) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 47832447049751) (lf 3252619) (lf 9224416987425234813010) (lf 47832447049751)) (node (lf 16443220149) (lf 9371864816135868874792) (lf 16443220149) (lf 16443220149)) (node (lf 48934106488855) (lf 747686059164614682) (lf 48934106488855) (lf 48934106488855)) (node (lf 1684415537923154006) (lf 5682272792713718054926) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1286173) (lf 9371783738148436525072) (lf 1286173) (lf 1286173)) (node (lf 8389107771) (lf 9372026953419035902006) (lf 8389107771) (lf 8389107771)) (node (lf 16846151899) (lf 1126015366369067090) (lf 16846151899) (lf 16846151899)) (node (lf 14020102025498824769596) (lf 1125982378402168852) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 756688309946753156) (lf 3244315) (lf 9224317875248083648534) (lf 756688309946753156)) (node (lf 57727112241189) (lf 7822194192156302082076) (lf 57727112241189) (lf 57727112241189)) (node (lf 4899528713) (lf 1157552656710696968) (lf 4899528713) (lf 4899528713)) (node (lf 16443547813) (lf 7748380183268449107976) (lf 16443547813) (lf 16443547813))) (node (node (lf 113811198713999) (lf 3359055) (lf 9224317882944665042980) (lf 113811198713999)) (node (lf 131403384938639) (lf 8043600158137004769310) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583965201) (lf 1098966829294845966) (lf 7583965201) (lf 7583965201)) (node (lf 111225898279995991730552880) (lf 9076491715581447454732) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 963870386017198226) (lf 3342715) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 135802102669463) (lf 8855220876281263800364) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068499) (lf 945846087204503585) (lf 135804653068499) (lf 135804653068499)) (node (lf 1117028513516011702) (lf 9002704740385986658318) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 990895282853224588) (lf 9372026932528314974224) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4228341815) (lf 9298276008120105762874) (lf 4228341815) (lf 4228341815)) (node (lf 8389369885) (lf 1157562559563251828) (lf 8389369885) (lf 8389369885)) (node (lf 140204578824415) (lf 1107975676205760532) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1171595) (lf 3309861) (lf 9002749782979330211866) (lf 1171595)) (node (lf 97318121808009) (lf 7379517370382741323804) (lf 97318121808009) (lf 97318121808009)) (node (lf 1044953874766045320) (lf 747674506507853836) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 136904835670185) (lf 9003056017858387312648) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 44531361882121) (lf 3473761) (lf 9224263840848648126502) (lf 44531361882121)) (node (lf 11879702697) (lf 8043708244528061857822) (lf 11879702697) (lf 11879702697)) (node (lf 120410953392339) (lf 141298384551956) (lf 120410953392339) (lf 120410953392339)) (node (lf 1990867) (lf 9224119711366920847372) (lf 1990867) (lf 1990867))) (node (node (lf 7969822190145161576584) (lf 7822104113566684741648) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8120639529) (lf 7600959373956556062766) (lf 8120639529) (lf 8120639529)) (node (lf 5973401625) (lf 1157533967026012198) (lf 5973401625) (lf 5973401625)) (node (lf 9445854496202495295672) (lf 9076545759876487626766) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 105014032031895) (lf 7379481339386699038744) (lf 105014032031895) (lf 105014032031895)) (node (lf 17114325175) (lf 9372062994310682837068) (lf 17114325175) (lf 17114325175)) (node (lf 6376054863) (lf 5534662808028219293704) (lf 6376054863) (lf 6376054863)) (node (lf 3162371) (lf 1071972167417741332) (lf 3162371) (lf 3162371)))) (node (node (node (lf 86321394720901) (lf 3457325) (lf 8560235090792355086362) (lf 86321394720901)) (node (lf 7181131823) (lf 8043681221830785957916) (lf 7181131823) (lf 7181131823)) (node (lf 1810637) (lf 1071945231396356108) (lf 1810637) (lf 1810637)) (node (lf 16980418733) (lf 8781289767206029213708) (lf 16980418733) (lf 16980418733))) (node (node (lf 14161207443) (lf 3244399) (lf 9002956972751445442630) (lf 14161207443)) (node (lf 102266796671122) (lf 9297942731852075089960) (lf 102266796671122) (lf 102266796671122)) (node (lf 7852499029) (lf 1157516373765963798) (lf 7852499029) (lf 7852499029)) (node (lf 136905641205973) (lf 9003083041655174840332) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 87421711769747) (lf 6420241635954756255760) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228341787) (lf 9372062977818008420398) (lf 4228341787) (lf 4228341787)) (node (lf 16711884953) (lf 1044943976006484038) (lf 16711884953) (lf 16711884953)) (node (lf 139105067229371) (lf 9224416950041839468558) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 1319065) (lf 9298059816646293913624) (lf 1319065) (lf 1319065)) (node (lf 1564833) (lf 9372026973210245202010) (lf 1564833) (lf 1564833)) (node (lf 778333) (lf 945830694041583624) (lf 778333) (lf 778333)) (node (lf 3383707) (lf 7305604289999667413014) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 1138821) (lf 3178765) (lf 9076491721079005593622) (lf 1138821)) (node (lf 160531650773029) (lf 9298140881439586730008) (lf 160531650773029) (lf 160531650773029)) (node (lf 2105533) (lf 9372081028500401651824) (lf 2105533) (lf 2105533)) (node (lf 729169) (lf 5682272789415183171592) (lf 729169) (lf 729169))) (node (node (lf 112711552868493) (lf 3506487) (lf 8781695098869074690074) (lf 112711552868493)) (node (lf 1342130966965354506) (lf 7896161312436369653788) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 52232104501263) (lf 1107974028415385612) (lf 52232104501263) (lf 52232104501263)) (node (lf 131956697825452) (lf 693631310173995020) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 46731190542357) (lf 3441009) (lf 9076843028238220197958) (lf 46731190542357)) (node (lf 1482805) (lf 9371765736944066543656) (lf 1482805) (lf 1482805)) (node (lf 134704738771155) (lf 945844442500841494) (lf 134704738771155) (lf 134704738771155)) (node (lf 9298276040563618513108) (lf 675618010907705358) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 120409073885339) (lf 7379481334988652527632) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107355) (lf 9371864822732938641460) (lf 12685107355) (lf 12685107355)) (node (lf 67626341195859) (lf 1107994370789785670) (lf 67626341195859) (lf 67626341195859)) (node (lf 1144052860663513274) (lf 9224470993237368012814) (lf 1144052860663513274) (lf 1144052860663513274)))) (node (node (node (lf 1188989886728962057) (lf 3211543) (lf 9224119716864478986262) (lf 1188989886728962057)) (node (lf 161631833489447) (lf 9150296715071022415900) (lf 161631833489447) (lf 161631833489447)) (node (lf 179226167279687) (lf 1157507576733286408) (lf 179226167279687) (lf 179226167279687)) (node (lf 2105553) (lf 9076491713382424199176) (lf 2105553) (lf 2105553))) (node (node (lf 43433863553039) (lf 3162439) (lf 9224119724561060380708) (lf 43433863553039)) (node (lf 4228243495) (lf 6862972508620426952734) (lf 4228243495) (lf 4228243495)) (node (lf 131406606491847) (lf 747686058359308302) (lf 131406606491847) (lf 131406606491847)) (node (lf 140203907735727) (lf 8781325796003048243212) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 87421443301523) (lf 3408249) (lf 9224471030620763357266) (lf 87421443301523)) (node (lf 1499191) (lf 8855392010868080934952) (lf 1499191) (lf 1499191)) (node (lf 65426781003799) (lf 1071945232335880218) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775538391) (lf 8559964868217642598414) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 51129237069837) (lf 8043681215233716191248) (lf 51129237069837) (lf 51129237069837)) (node (lf 8389107757) (lf 9371864826031473524794) (lf 8389107757) (lf 8389107757)) (node (lf 16846119067) (lf 1157559260223012968) (lf 16846119067) (lf 16846119067)) (node (lf 9445872513900345000124) (lf 1044919782924828692) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1138699) (lf 3440925) (lf 9003083047152732979222) (lf 1138699)) (node (lf 89464347826477860678582280) (lf 7527055294175667142684) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 99135754527527676485877768) (lf 1107974028146950152) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66527500509225) (lf 9224119709167897591816) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 927828394321764490) (lf 3277139) (lf 9003083054849314373668) (lf 927828394321764490)) (node (lf 1071961176731410574) (lf 7896044219945569435678) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027432137) (lf 1157562552718147598) (lf 14027432137) (lf 14027432137)) (node (lf 16175145137) (lf 8560027917512914272268) (lf 16175145137) (lf 16175145137))) (node (node (lf 48929945346069) (lf 3473789) (lf 48929945346069) (lf 48929945346069)) (node (lf 16577388711) (lf 8855364991469339918380) (lf 16577388711) (lf 16577388711)) (node (lf 122609976533143) (lf 1044925282161328164) (lf 122609976533143) (lf 122609976533143)) (node (lf 66528306077753) (lf 7748371179367729233934) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 34636696870927) (lf 7822122132363240767512) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228309023) (lf 9150512912042392404040) (lf 4228309023) (lf 4228309023)) (node (lf 14832804045) (lf 5534653800828964536328) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099197104318) (lf 1071947978161569812) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 24740957888523) (lf 3260711) (lf 8560036932408750424090) (lf 24740957888523)) (node (lf 6789194545579406164104) (lf 7527109337371195686940) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14631420108) (lf 891801246301208588) (lf 14631420108) (lf 14631420108)) (node (lf 1117024664621220008) (lf 9224443968341068857352) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 82209907429036952849055752) (lf 3195235) (lf 9224317884044176670758) (lf 82209907429036952849055752)) (node (lf 16174686381) (lf 9298140884738121613342) (lf 16174686381) (lf 16174686381)) (node (lf 1089988771796639890) (lf 127554154201108) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 68727329169461) (lf 9076689873965052117004) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 50029859676187) (lf 7379400270195359711248) (lf 50029859676187) (lf 50029859676187)) (node (lf 16711622839) (lf 9150512897748741242926) (lf 16711622839) (lf 16711622839)) (node (lf 5973286937) (lf 1071947978161569825) (lf 5973286937) (lf 5973286937)) (node (lf 68727732002907) (lf 9002902898769591320590) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 8191075032088930599054) (lf 7379517368183718068248) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 516153) (lf 9372026966613175435342) (lf 516153) (lf 516153)) (node (lf 8523603999) (lf 7748272096877392019464) (lf 8523603999) (lf 8523603999)) (node (lf 3252619) (lf 1099005860212703252) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 9463472261) (lf 3244303) (lf 7748371183765775745046) (lf 9463472261)) (node (lf 95119098552453) (lf 6198817663272125448220) (lf 95119098552453) (lf 95119098552453)) (node (lf 1450145) (lf 88520216551438) (lf 1450145) (lf 1450145)) (node (lf 1827037) (lf 7748308125674411048968) (lf 1827037) (lf 1827037))) (node (node (lf 112711552966797) (lf 3408193) (lf 9003083049351756234778) (lf 112711552966797)) (node (lf 3020201997) (lf 9150566931048665137180) (lf 3020201997) (lf 3020201997)) (node (lf 12322920488879407095822) (lf 1125988426924900364) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 69826572574827) (lf 945832893064839180) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1243039678521868309) (lf 3539313) (lf 9224444002425929318470) (lf 1243039678521868309)) (node (lf 64325524299813) (lf 7600959370658021179432) (lf 64325524299813) (lf 64325524299813)) (node (lf 1098999269854716114) (lf 1071945232067444758) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9298262528114529304756) (lf 891790796242714638) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 120409073901723) (lf 7379508356586416799760) (lf 120409073901723) (lf 120409073901723)) (node (lf 16845889723) (lf 8043618185729653817398) (lf 16845889723) (lf 16845889723)) (node (lf 12765696389844770185298) (lf 1044950573076250706) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 2072701) (lf 747680004065902612) (lf 2072701) (lf 2072701)))) (node (node (node (lf 92919001325701) (lf 3375385) (lf 9002902903167637831702) (lf 92919001325701)) (node (lf 11678318759) (lf 6641584557038233780252) (lf 11678318759) (lf 11678318759)) (node (lf 13826064583) (lf 747686057956655112) (lf 13826064583) (lf 13826064583)) (node (lf 1990885) (lf 7748371176069194350600) (lf 1990885) (lf 1990885))) (node (node (lf 9961448981879765196810) (lf 3293511) (lf 9002902910864219226148) (lf 9961448981879765196810)) (node (lf 7449468943) (lf 9371729702649489375262) (lf 7449468943) (lf 7449468943)) (node (lf 5436465225) (lf 945844441963970574) (lf 5436465225) (lf 5436465225)) (node (lf 139654084812974) (lf 6051225687487578062860) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 118208171548823) (lf 3506553) (lf 9224471042715391262824) (lf 118208171548823)) (node (lf 11437260579666835849238) (lf 9371927866530652176424) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 119311441748167) (lf 1157560354500165658) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775308983) (lf 9224047654872394416142) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 85837127663781805736280076) (lf 7600977371862391160848) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685107357) (lf 8043735281518988918842) (lf 12685107357) (lf 12685107357)) (node (lf 8389369947) (lf 1157559260625666158) (lf 8389369947) (lf 8389369947)) (node (lf 69827243663423) (lf 1125984577425457172) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 1812062219) (lf 3408159) (lf 9224470997635414523926) (lf 1812062219)) (node (lf 92919941079177) (lf 8855220867485170778140) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147913) (lf 141296639574028) (lf 128106595147913) (lf 128106595147913)) (node (lf 1621361843598065704) (lf 9224263824355973709832) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 1187857) (lf 3539285) (lf 9224471005331995918372) (lf 1187857)) (node (lf 3288719377) (lf 9297996769550045495326) (lf 3288719377) (lf 3288719377)) (node (lf 16174948497) (lf 84664610144276) (lf 16174948497) (lf 16174948497)) (node (lf 16443662547) (lf 9224110704167666089996) (lf 16443662547) (lf 16443662547))) (node (node (lf 84628054252200188107210760) (lf 3383707) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 9076653869361651826838) (lf 7379508373079091216430) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571222) (lf 1098968479837356068) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775554793) (lf 9076536752677232869390) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 52228882882575) (lf 8043492068447412797464) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523341855) (lf 9150539933640156676168) (lf 8523341855) (lf 8523341855)) (node (lf 14832738461) (lf 7748263089678137262088) (lf 14832738461) (lf 14832738461)) (node (lf 1056893) (lf 945864778902454292) (lf 1056893) (lf 1056893)))) (node (node (node (lf 42334217707533) (lf 3522857) (lf 9224119719063502241818) (lf 42334217707533)) (node (lf 8560118009301034123400) (lf 8855274910680699322396) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14631420042) (lf 945844441829752844) (lf 14631420042) (lf 14631420042)) (node (lf 16980517093) (lf 5534662810227242549260) (lf 16980517093) (lf 16980517093))) (node (node (lf 6493974569610265067656) (lf 3342691) (lf 9003083055948826001446) (lf 6493974569610265067656)) (node (lf 12550856885) (lf 8043555127638289121320) (lf 12550856885) (lf 12550856885)) (node (lf 5973385299) (lf 141303619682324) (lf 5973385299) (lf 5973385299)) (node (lf 1675407238955171892) (lf 9002956940865608237068) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 50029859659787) (lf 6346391609265000529936) (lf 50029859659787) (lf 50029859659787)) (node (lf 12416524441) (lf 9371900848231422787630) (lf 12416524441) (lf 12416524441)) (node (lf 16711885015) (lf 1107976778603741222) (lf 16711885015) (lf 16711885015)) (node (lf 13946306041455445884986) (lf 8781596013080202592270) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 1318945) (lf 9297996766251510611992) (lf 1318945) (lf 1318945)) (node (lf 466993) (lf 9150666041026793046100) (lf 466993) (lf 466993)) (node (lf 14967070879) (lf 9076437670186895654920) (lf 14967070879) (lf 14967070879)) (node (lf 3326211) (lf 1108016358136594452) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1122313) (lf 3440913) (lf 9076536757075279380502) (lf 1122313)) (node (lf 1026919682631073957) (lf 6862900449926877265948) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 178126521466952) (lf 134151224172660) (lf 178126521466952) (lf 178126521466952)) (node (lf 1826977) (lf 9224047651573859532808) (lf 1826977) (lf 1826977))) (node (node (lf 7527046286980976582794) (lf 3522881) (lf 9224470999834437779482) (lf 7527046286980976582794)) (node (lf 11879686309) (lf 9372080982320913285148) (lf 11879686309) (lf 11879686309)) (node (lf 14027448463) (lf 725162012908371982) (lf 14027448463) (lf 14027448463)) (node (lf 69826572574767) (lf 1107962482066096140) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 30238650343447) (lf 3342709) (lf 8781695129655400267858) (lf 30238650343447)) (node (lf 12416622757) (lf 9150485872852442087464) (lf 12416622757) (lf 12416622757)) (node (lf 1761367) (lf 1125988427595989014) (lf 1761367) (lf 1761367)) (node (lf 69827109511223) (lf 1098956382188765198) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 8043618172539944263818) (lf 7379535378184181071888) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4094124085) (lf 9371900852629469298742) (lf 4094124085) (lf 4094124085)) (node (lf 14832853147) (lf 1157559258746617938) (lf 14832853147) (lf 14832853147)) (node (lf 14020102025499227619388) (lf 1071939182068416532) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 110511187435657) (lf 3490073) (lf 8781596017478249103382) (lf 110511187435657)) (node (lf 26940786663461) (lf 8043537106642709839900) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436416071) (lf 945830694041690120) (lf 5436416071) (lf 5436416071)) (node (lf 15638241445) (lf 9076536749378697986056) (lf 15638241445) (lf 15638241445))) (node (node (lf 96216999387275) (lf 3391821) (lf 8781596025174830497828) (lf 96216999387275)) (node (lf 131403519221903) (lf 8043591150937750011934) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436448785) (lf 1157552657113350158) (lf 5436448785) (lf 5436448785)) (node (lf 1974385) (lf 8559982881516640485388) (lf 1974385) (lf 1974385))) (node (node (lf 118209782210711) (lf 3244411) (lf 9224480053213180903534) (lf 118209782210711)) (node (lf 12416639127) (lf 7527055302971760164908) (lf 12416639127) (lf 12416639127)) (node (lf 119311441649815) (lf 1157516374705487908) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310192311) (lf 7748326143371455447054) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 990879889489084556) (lf 8043735258429244735504) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 16980091061) (lf 9371927876426256826426) (lf 16980091061) (lf 16980091061)) (node (lf 6241820701) (lf 1126030757384372334) (lf 6241820701) (lf 6241820701)) (node (lf 115457138711704186097745982) (lf 1044925280483049492) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 10403029131) (lf 3195173) (lf 7748371185964799000602) (lf 10403029131)) (node (lf 101716168335497) (lf 7822230220953321111580) (lf 101716168335497) (lf 101716168335497)) (node (lf 1044949476249747592) (lf 1157509776025010188) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136905372803273) (lf 9076743914961557405704) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 26939175854089) (lf 3375457) (lf 8781541983078813581350) (lf 26939175854089)) (node (lf 7583703081) (lf 8043681222930297585694) (lf 7583703081) (lf 7583703081)) (node (lf 185823237144659) (lf 90170758299668) (lf 185823237144659) (lf 185823237144659)) (node (lf 2023667) (lf 8781397853597086302220) (lf 2023667) (lf 2023667))) (node (node (lf 828750302635278472) (lf 3539327) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3825639449) (lf 8855274920576303972398) (lf 3825639449) (lf 3825639449)) (node (lf 5973401685) (lf 1125990077601628196) (lf 5973401685) (lf 5973401685)) (node (lf 9445854497302812360888) (lf 8560036925811680657422) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 86441664369572614550798350) (lf 7822176175558769311768) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 17114325179) (lf 9372062992111659581512) (lf 17114325179) (lf 17114325179)) (node (lf 6376087631) (lf 9076428662987640897544) (lf 6376087631) (lf 6376087631)) (node (lf 2105597) (lf 1107994367903711252) (lf 2105597) (lf 2105597)))) (node (node (node (lf 9887797121271134789642) (lf 3260715) (lf 9002902905366661087258) (lf 9887797121271134789642)) (node (lf 7181033517) (lf 7527172387765978988572) (lf 7181033517) (lf 7181033517)) (node (lf 1495245659191222284) (lf 1044923633632083980) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 16980517037) (lf 7305550241306580729868) (lf 16980517037) (lf 16980517037))) (node (node (lf 7674638256168252833928) (lf 3309929) (lf 9224480013630762303526) (lf 7674638256168252833928)) (node (lf 16308936851) (lf 8043564134837543878696) (lf 16308936851) (lf 16308936851)) (node (lf 64327135158293) (lf 738678859641421846) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028069) (lf 9003056020057410568204) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10404368998033204142090) (lf 8043492064049366286352) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4094124059) (lf 9150666020136072118318) (lf 4094124059) (lf 4094124059)) (node (lf 14564368537) (lf 945864784204152902) (lf 14564368537) (lf 14564368537)) (node (lf 140204713140443) (lf 8781695092272004923406) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 270353) (lf 7896107267041817853976) (lf 270353) (lf 270353)) (node (lf 1564861) (lf 9372026971011221946454) (lf 1564861) (lf 1564861)) (node (lf 17114587343) (lf 738665108095533064) (lf 17114587343) (lf 17114587343)) (node (lf 3482023) (lf 1126035154961088532) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 40134926082057) (lf 3178773) (lf 8560036930209727168534) (lf 40134926082057)) (node (lf 1368103) (lf 7822131141761518780444) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 725157614459142152) (lf 1630279) (lf 1630279)) (node (lf 1810593) (lf 7748326140072920563720) (lf 1810593) (lf 1810593))) (node (node (lf 17043571204107) (lf 3227973) (lf 8560036937906308562980) (lf 17043571204107)) (node (lf 12684992653) (lf 8043537107742221467678) (lf 12684992653) (lf 12684992653)) (node (lf 13893165199) (lf 738668406630522894) (lf 13893165199) (lf 13893165199)) (node (lf 13503584177088541573166) (lf 6124994649384040972300) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 1252030385236410391) (lf 3277175) (lf 9003083080138081812562) (lf 1252030385236410391)) (node (lf 16443154597) (lf 8855364989270316662824) (lf 16443154597) (lf 16443154597)) (node (lf 65426915254295) (lf 891801247240732698) (lf 65426915254295) (lf 65426915254295)) (node (lf 1684415537923153974) (lf 6051207674188580175886) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 15944730714125) (lf 7527172381168909221904) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094074925) (lf 9372062982216054931510) (lf 4094074925) (lf 4094074925)) (node (lf 14967070875) (lf 1157562557281550418) (lf 14967070875) (lf 14967070875)) (node (lf 16980599029) (lf 738675003700232212) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 900803498022609028) (lf 3277083) (lf 8781695096670051434518) (lf 900803498022609028)) (node (lf 57727649128487) (lf 8043555121041219354652) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729259986953) (lf 1071945231127920648) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 8560036922513145774088) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911371) (lf 3457359) (lf 8781695104366632828964) (lf 96217938911371)) (node (lf 131404458745999) (lf 7379535385880762466334) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027448525) (lf 1157559254183215118) (lf 14027448525) (lf 14027448525)) (node (lf 13577380161131920359472) (lf 9224065668171392303116) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 963870386419859607) (lf 3375485) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12819292327) (lf 9371729710346070769708) (lf 12819292327) (lf 12819292327)) (node (lf 122609976631447) (lf 945846092506480676) (lf 122609976631447) (lf 122609976631447)) (node (lf 1144050661371592886) (lf 9076491716680959082510) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1302559) (lf 9372080975723843518480) (lf 1302559) (lf 1302559)) (node (lf 4228341807) (lf 9372062984415078187066) (lf 4228341807) (lf 4228341807)) (node (lf 14832853205) (lf 1126035157578367094) (lf 14832853205) (lf 14832853205)) (node (lf 140203773386943) (lf 1125990074983677972) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1269899) (lf 3326245) (lf 9076536759274302636058) (lf 1269899)) (node (lf 128104984289445) (lf 7822239228152575868956) (lf 128104984289445) (lf 128104984289445)) (node (lf 14698537165) (lf 747686058225090572) (lf 14698537165) (lf 14698537165)) (node (lf 1117024664621449416) (lf 9076842994153359736840) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 44533509398537) (lf 3490145) (lf 8560235097389424853030) (lf 44533509398537)) (node (lf 11879702673) (lf 8043735266125826129950) (lf 11879702673) (lf 11879702673)) (node (lf 133605361377491) (lf 108862456250388) (lf 133605361377491) (lf 133605361377491)) (node (lf 2007157) (lf 7748524300655548481548) (lf 2007157) (lf 2007157))) (node (node (lf 972878685320454280) (lf 8043465042451602014224) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8120639513) (lf 8855337970971087274030) (lf 8120639513) (lf 8120639513)) (node (lf 5973385289) (lf 945847192018108454) (lf 5973385289) (lf 5973385289)) (node (lf 2056315) (lf 9224119712466432475150) (lf 2056315) (lf 2056315))) (node (node (lf 122606218076311) (lf 7822203197156533583896) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819226783) (lf 9372081008709192351820) (lf 12819226783) (lf 12819226783)) (node (lf 8523604055) (lf 5682236760618164142088) (lf 8523604055) (lf 8523604055)) (node (lf 3187075) (lf 1098993765584617492) (lf 3187075) (lf 3187075)))) (node (node (node (lf 95117487743109) (lf 3506477) (lf 8781596019677272358938) (lf 95117487743109)) (node (lf 7181033483) (lf 7822338307344378200092) (lf 7181033483) (lf 7181033483)) (node (lf 14832738445) (lf 1157555955514064908) (lf 14832738445) (lf 14832738445)) (node (lf 15369609389) (lf 9002650696090946486284) (lf 15369609389) (lf 15369609389))) (node (node (lf 1269907) (lf 3285391) (lf 9076743949046417866822) (lf 1269907)) (node (lf 133053390700724) (lf 9371729708147047514152) (lf 133053390700724) (lf 133053390700724)) (node (lf 6241820693) (lf 891795194289332246) (lf 6241820693) (lf 6241820693)) (node (lf 136905641205941) (lf 9076870017950147264524) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 102815008792731) (lf 6862963493724590800912) (lf 102815008792731) (lf 102815008792731)) (node (lf 8254906427) (lf 9372080992216517935150) (lf 8254906427) (lf 8254906427)) (node (lf 9150562459341049888920) (lf 1157552660871446598) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 139105067032763) (lf 9003083042754686468110) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1319057) (lf 9371846792941266337816) (lf 1319057) (lf 1319057)) (node (lf 2105535) (lf 9298276025712291807322) (lf 2105535) (lf 2105535)) (node (lf 778329) (lf 1044909887320129544) (lf 778329) (lf 778329)) (node (lf 3178761) (lf 7748326147769501958166) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 1204357) (lf 3244301) (lf 9224065673668950442006) (lf 1204357)) (node (lf 160532187643941) (lf 9371927857734559154200) (lf 160532187643941) (lf 160532187643941)) (node (lf 1515697) (lf 9372081032898448162936) (lf 1515697) (lf 1515697)) (node (lf 1056857) (lf 6051207670890045292552) (lf 1056857) (lf 1056857))) (node (node (lf 95118293049477) (lf 3359035) (lf 9003056027753991962650) (lf 95118293049477)) (node (lf 1342130966965370890) (lf 8043735265026314502172) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 61028197523471) (lf 1107962482805096460) (lf 61028197523471) (lf 61028197523471)) (node (lf 138554572898476) (lf 738667307118788620) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 46732801155093) (lf 3457393) (lf 9224416980828165046342) (lf 46732801155093)) (node (lf 31339638464533) (lf 7379535391378320605224) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007206611) (lf 1157540563022135318) (lf 134705007206611) (lf 134705007206611)) (node (lf 9298276040563618513076) (lf 693632409685622798) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 120407194820755) (lf 7527055287578597376016) (lf 120407194820755) (lf 120407194820755)) (node (lf 16845873339) (lf 9150539922645040398388) (lf 16845873339) (lf 16845873339)) (node (lf 52232909905947) (lf 1157560357452955718) (lf 52232909905947) (lf 52232909905947)) (node (lf 1144052860663316666) (lf 9224480000436622770190) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 84122371432581) (lf 3277079) (lf 7748524306153106620438) (lf 84122371432581)) (node (lf 161631833538599) (lf 9297870667660967264284) (lf 161631833538599) (lf 161631833538599)) (node (lf 179226167328839) (lf 725164211529007112) (lf 179226167328839) (lf 179226167328839)) (node (lf 1712289) (lf 9224065665972369047560) (lf 1712289) (lf 1712289))) (node (node (lf 25840603750411) (lf 3211591) (lf 7748524313849688014884) (lf 25840603750411)) (node (lf 3154436111) (lf 7379481342685233922078) (lf 3154436111) (lf 3154436111)) (node (lf 131405532684431) (lf 1157516373229092878) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507191861423) (lf 9002686724887965515788) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 100615582834835) (lf 3424633) (lf 9224480037820018114642) (lf 100615582834835)) (node (lf 65424767508519) (lf 9150539916047970631720) (lf 65424767508519) (lf 65424767508519)) (node (lf 52232641372183) (lf 1098966830100152346) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905775538359) (lf 8781325797102559870990) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 85835946946058649289785356) (lf 9150485859658302554128) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8389107741) (lf 8043708259921224646714) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956933029675162) (lf 1157560359734657128) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2089087) (lf 1071941381091704852) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1006739467) (lf 3473693) (lf 9076870023447705403414) (lf 1006739467)) (node (lf 89464347826477860678565896) (lf 7600842270470639566876) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 114912455614601) (lf 1125988426656464904) (lf 114912455614601) (lf 114912455614601)) (node (lf 1621361844068098120) (lf 7748524298456525225992) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 927837190414786698) (lf 3293523) (lf 9076870031144286797860) (lf 927837190414786698)) (node (lf 8781505959783715618958) (lf 8043618172535514284062) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027432081) (lf 88520752545812) (lf 14027432081) (lf 14027432081)) (node (lf 9445818464106941382832) (lf 8781388846397831544844) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 31337759301641) (lf 3506557) (lf 31337759301641) (lf 31337759301641)) (node (lf 16577388695) (lf 9371873825534146887724) (lf 16577388695) (lf 16577388695)) (node (lf 135804116066455) (lf 1157552658589745188) (lf 135804116066455) (lf 135804116066455)) (node (lf 113643749955258445950812216) (lf 8560027918612425900046) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 52228882915343) (lf 8043483061248158040088) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341879) (lf 9371873840927309676616) (lf 8523341879) (lf 8523341879)) (node (lf 16980353237) (lf 6051162634893771505672) (lf 16980353237) (lf 16980353237)) (node (lf 9445881518900173848766) (lf 1098969576328445972) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 42333143932939) (lf 3309863) (lf 8781397861293667696666) (lf 42333143932939)) (node (lf 8560118009301034123428) (lf 7600896313666168111132) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 119860593524874) (lf 891789700690919436) (lf 119860593524874) (lf 119860593524874)) (node (lf 8255299691) (lf 9224470989938833129480) (lf 8255299691) (lf 8255299691))) (node (node (lf 79724190736521) (lf 3228003) (lf 8781695105466144456742) (lf 79724190736521)) (node (lf 11879653521) (lf 9371927861033094037534) (lf 11879653521) (lf 11879653521)) (node (lf 1089990970819895442) (lf 141302814277652) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 1675407239156768852) (lf 9224263826554996965388) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 50029725442059) (lf 7600761199080276983824) (lf 50029725442059) (lf 50029725442059)) (node (lf 12416622761) (lf 8855392014166615818286) (lf 12416622761) (lf 12416622761)) (node (lf 8120901657) (lf 1071947979437228070) (lf 8120901657) (lf 8120901657)) (node (lf 68727731871803) (lf 9076689875064563744782) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 8191210140627843104918) (lf 9371765728147973521432) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 516145) (lf 9372062995410194464846) (lf 516145) (lf 516145)) (node (lf 14967070935) (lf 8559928836122088685576) (lf 14967070935) (lf 14967070935)) (node (lf 3260675) (lf 1108013059601661972) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 11074084997) (lf 3293455) (lf 8560027923010472411158) (lf 11074084997)) (node (lf 99517145063557) (lf 6346391615862070296604) (lf 99517145063557) (lf 99517145063557)) (node (lf 2105521) (lf 10805583892) (lf 2105521) (lf 2105521)) (node (lf 1827033) (lf 8559964864919107715080) (lf 1827033) (lf 1827033))) (node (node (lf 6346382602072256233604) (lf 3440961) (lf 9076870025646728658970) (lf 6346382602072256233604)) (node (lf 4094009357) (lf 9298140883638609985564) (lf 4094009357) (lf 4094009357)) (node (lf 100949364644900102929432590) (lf 1157562552583929868) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856929871) (lf 1044912086343385100) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1243039680132481045) (lf 3178869) (lf 9076897071433748742214) (lf 1243039680132481045)) (node (lf 64325524299797) (lf 7822320299542938452008) (lf 64325524299797) (lf 64325524299797)) (node (lf 134154915848402) (lf 1157555956185153558) (lf 134154915848402) (lf 134154915848402)) (node (lf 9298276040562678857908) (lf 945833992576466958) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 6862900449933387776138) (lf 7822230214356251344912) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 138001528610971) (lf 7822320307239519846454) (lf 138001528610971) (lf 138001528610971)) (node (lf 12765696389844770185242) (lf 1157552661676752978) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 68727732084829) (lf 891795194289242132) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 110511187370117) (lf 3408153) (lf 9076689879462610255894) (lf 110511187370117)) (node (lf 12215189671) (lf 6862945485923151052828) (lf 12215189671) (lf 12215189671)) (node (lf 14362935495) (lf 1157516372826439688) (lf 14362935495) (lf 14362935495)) (node (lf 1982692) (lf 8560027915313891016712) (lf 1982692) (lf 1982692))) (node (node (lf 9961593097067841052682) (lf 3342663) (lf 9076689887159191650340) (lf 9961593097067841052682)) (node (lf 61026049777679) (lf 6862999530218191224862) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465169) (lf 1044913185855119374) (lf 5436465169) (lf 5436465169)) (node (lf 131957436039342) (lf 6125012663782550487052) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 118209782161559) (lf 3539321) (lf 9224480049914646020200) (lf 118209782161559)) (node (lf 11437512784544570728486) (lf 9372026945722454507560) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 135804250415315) (lf 1125988427864424474) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204310421719) (lf 6051225688587089690638) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 85837127663781805736230924) (lf 7822338300747308433424) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16980091067) (lf 8855419042361449857082) (lf 16980091067) (lf 16980091067)) (node (lf 6241869853) (lf 1157560360137310318) (lf 6241869853) (lf 6241869853)) (node (lf 69826975227999) (lf 747687700647411732) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 122891) (lf 3440927) (lf 9224480004834669281302) (lf 122891)) (node (lf 128104447402149) (lf 9371729701549977747484) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668906121) (lf 725162012774154252) (lf 128107668906121) (lf 128107668906121)) (node (lf 136904835899593) (lf 8560235080896750436360) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9346855575561) (lf 3359067) (lf 9224480012531250675748) (lf 9346855575561)) (node (lf 3288703017) (lf 9371783745845017919518) (lf 3288703017) (lf 3288703017)) (node (lf 1728595) (lf 88521021014036) (lf 1728595) (lf 1728595)) (node (lf 2007283) (lf 7305658327697637818380) (lf 2007283) (lf 2007283))) (node (node (lf 84628054252200188107194376) (lf 3441023) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 3825655849) (lf 7822230230848925761582) (lf 3825655849) (lf 3825655849)) (node (lf 9076770979996205891734) (lf 1157559255659610148) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905775456473) (lf 9224110705267177717774) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 86440483642843358226989070) (lf 6420223625954293252120) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 12819325111) (lf 9371900862525073948744) (lf 12819325111) (lf 12819325111)) (node (lf 16980353181) (lf 8559919828922833928200) (lf 16980353181) (lf 16980353181)) (node (lf 1056889) (lf 1044943972181000212) (lf 1056889) (lf 1056889)))) (node (node (node (lf 42334217805837) (lf 3162411) (lf 7748524308352129875994) (lf 42334217805837)) (node (lf 8560118009301034107016) (lf 9150422815860589019164) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1679437) (lf 945832896219463692) (lf 1679437) (lf 1679437)) (node (lf 16175112397) (lf 5682236762817187397644) (lf 16175112397) (lf 16175112397))) (node (node (lf 7674566190327676371080) (lf 3178857) (lf 9076870032243798425638) (lf 7674566190327676371080)) (node (lf 12282405011) (lf 7379481348182792060968) (lf 12282405011) (lf 12282405011)) (node (lf 6241820755) (lf 141303753916436) (lf 6241820755) (lf 6241820755)) (node (lf 139104933028083) (lf 9076743917160580661260) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 50031738740763) (lf 6862900443329807499280) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622825) (lf 8855419035764380090414) (lf 16711622825) (lf 16711622825)) (node (lf 14564384921) (lf 1157560355305472038) (lf 14564384921) (lf 14564384921)) (node (lf 13946297033705294348346) (lf 9002956941965119864846) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 270367) (lf 9371783742546483036184) (lf 270367) (lf 270367)) (node (lf 1056825) (lf 9372026969911710318676) (lf 1056825) (lf 1056825)) (node (lf 14967038159) (lf 9224011622776840503304) (lf 14967038159) (lf 14967038159)) (node (lf 3350935) (lf 1126030756914511892) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 22541666230281) (lf 3457297) (lf 9224110709665224228886) (lf 22541666230281)) (node (lf 1026915284316102788) (lf 7379409283991684235292) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 21743894600) (lf 137449759055994) (lf 21743894600) (lf 21743894600)) (node (lf 1810649) (lf 6051225685288554807304) (lf 1810649) (lf 1810649))) (node (node (lf 7527046286980775231620) (lf 3547567) (lf 9224480007033692536858) (lf 7527046286980775231620)) (node (lf 11879686285) (lf 6862945487022662680606) (lf 11879686285) (lf 11879686285)) (node (lf 131405666967751) (lf 1157507577135939598) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129856700463) (lf 1125976880844013580) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 47830836387863) (lf 3162487) (lf 9003056058540317540434) (lf 47830836387863)) (node (lf 16443187381) (lf 9298059825442386935848) (lf 16443187381) (lf 16443187381)) (node (lf 48934106587207) (lf 738678859909857306) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528440148023) (lf 1107963581577723918) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 8043618171440365453450) (lf 8043618164838932889616) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4094124077) (lf 9298140897932261146678) (lf 4094124077) (lf 4094124077)) (node (lf 14967070931) (lf 1108000967859552338) (lf 14967070931) (lf 14967070931)) (node (lf 114852675792889672658288700) (lf 1098960780235292692) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 110512261177481) (lf 3522841) (lf 9002956946363166375958) (lf 110512261177481)) (node (lf 31338833174565) (lf 6420241642551826022428) (lf 31338833174565) (lf 31338833174565)) (node (lf 5973286983) (lf 945844441561317384) (lf 5973286983) (lf 5973286983)) (node (lf 2007269) (lf 9224110701968642834440) (lf 2007269) (lf 2007269))) (node (node (lf 113809185431691) (lf 3457357) (lf 9002956954059747770404) (lf 113809185431691)) (node (lf 105015105872015) (lf 6863008537417445982238) (lf 105015105872015) (lf 105015105872015)) (node (lf 7583965257) (lf 1071945231530573838) (lf 7583965257) (lf 7583965257)) (node (lf 13577380161132323209296) (lf 8781343810401557757964) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 819742003801809042) (lf 3277179) (lf 9224480056511715786868) (lf 819742003801809042)) (node (lf 16577405111) (lf 7600842279266732589100) (lf 16577405111) (lf 16577405111)) (node (lf 135804250415255) (lf 891802896977936420) (lf 135804250415255) (lf 135804250415255)) (node (lf 1144050661371822294) (lf 8559982882616152113166) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 990895282853224602) (lf 9298140877041540218896) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12684992669) (lf 9298239979323086733370) (lf 12684992669) (lf 12684992669)) (node (lf 8389369933) (lf 1157562559160598638) (lf 8389369933) (lf 8389369933)) (node (lf 115457138711701987074490430) (lf 1071946878649925652) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1155211) (lf 3227941) (lf 8560027925209495666714) (lf 1155211)) (node (lf 128105521160359) (lf 8043591149838238384156) (lf 128105521160359) (lf 128105521160359)) (node (lf 1044953874296258696) (lf 738678858970333196) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 136905372803241) (lf 9224317867551502254088) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 44531361898505) (lf 3408225) (lf 9002902911963730853926) (lf 44531361898505)) (node (lf 7583703057) (lf 7600977379558972555294) (lf 7583703057) (lf 7583703057)) (node (lf 185823505580115) (lf 141298250317844) (lf 185823505580115) (lf 185823505580115)) (node (lf 16846315731) (lf 9002758782482003574796) (lf 16846315731) (lf 16846315731))) (node (node (lf 972865490711134344) (lf 5756068777307456864272) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8120639541) (lf 9297996778346138517550) (lf 8120639541) (lf 8120639541)) (node (lf 5973401673) (lf 1157562554194542628) (lf 5973401673) (lf 5973401673)) (node (lf 9445854497302812229816) (lf 8781397854696597929998) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 86441664369572614550765582) (lf 6420241640352802766872) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819292335) (lf 9372081006510169096264) (lf 12819292335) (lf 12819292335)) (node (lf 8523604059) (lf 9224002615577585745928) (lf 8523604059) (lf 8523604059)) (node (lf 2105593) (lf 1126008766681628692) (lf 2105593) (lf 2105593)))) (node (node (node (lf 95117487743115) (lf 3309867) (lf 9076689881661633511450) (lf 95117487743115)) (node (lf 7181131821) (lf 7822320292945868685340) (lf 7181131821) (lf 7181131821)) (node (lf 1712333) (lf 1044912088021794828) (lf 1712333) (lf 1712333)) (node (lf 16174915757) (lf 7748272099076415275020) (lf 16174915757) (lf 16174915757))) (node (node (lf 10403111059) (lf 3342697) (lf 8560235114981610897478) (lf 10403111059)) (node (lf 16308986039) (lf 8855220874082240544808) (lf 16308986039) (lf 16308986039)) (node (lf 7852466261) (lf 1157515274254319638) (lf 7852466261) (lf 7852466261)) (node (lf 139104933028053) (lf 9076842996352382992396) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10404369013426366930954) (lf 7379454313390888255504) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 8254890043) (lf 9372026949020989390894) (lf 8254890043) (lf 8254890043)) (node (lf 16711885001) (lf 945864782056669254) (lf 16711885001) (lf 16711885001)) (node (lf 140204713140411) (lf 9003056021156922195982) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1319071) (lf 8043681219631762702360) (lf 1319071) (lf 1319071)) (node (lf 1564857) (lf 9372081014206750490710) (lf 1564857) (lf 1564857)) (node (lf 14966972575) (lf 747672307484491784) (lf 14966972575) (lf 14966972575)) (node (lf 3514795) (lf 6051225692985136201750) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1188972293469110281) (lf 3277077) (lf 8781397859094644441110) (lf 1188972293469110281)) (node (lf 30239724216359) (lf 7895918118056491204636) (lf 30239724216359) (lf 30239724216359)) (node (lf 47834058006599) (lf 88519813005320) (lf 47834058006599) (lf 47834058006599)) (node (lf 1777873) (lf 8559982879317617229832) (lf 1777873) (lf 1777873))) (node (node (lf 25839664226315) (lf 3260741) (lf 8781397866791225835556) (lf 25839664226315)) (node (lf 846773498580074636) (lf 6862963501421172195358) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040845519) (lf 738678859104550926) (lf 16040845519) (lf 16040845519)) (node (lf 13503521126143666798638) (lf 7305586270103599759372) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1252047977422454807) (lf 3309943) (lf 9076870056433054236754) (lf 1252047977422454807)) (node (lf 134702591025317) (lf 9150512894450206359592) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232641470535) (lf 945844442769276954) (lf 52232641470535) (lf 52232641470535)) (node (lf 1684412239320891446) (lf 6124994650483552600078) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 33537051025429) (lf 7600959357463881646096) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094074909) (lf 9372080996614564446262) (lf 4094074909) (lf 4094074909)) (node (lf 16846119123) (lf 1071984265468428392) (lf 16846119123) (lf 16846119123)) (node (lf 16980599005) (lf 747682203089190932) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 900812294115631236) (lf 3293467) (lf 9003056025554968707094) (lf 900812294115631236)) (node (lf 57727112241161) (lf 9297933718055750565916) (lf 57727112241161) (lf 57727112241161)) (node (lf 7047094345) (lf 1157555955245629448) (lf 7047094345) (lf 7047094345)) (node (lf 66528037642313) (lf 8781397851398063046664) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113810124955787) (lf 3162451) (lf 9003056033251550101540) (lf 113810124955787)) (node (lf 855780697969049742) (lf 7527109338470707314718) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448521) (lf 1107974028549603342) (lf 14027448521) (lf 14027448521)) (node (lf 16175194345) (lf 6125057699778824273932) (lf 16175194345) (lf 16175194345))) (node (node (lf 963870386419851410) (lf 3391869) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12819292311) (lf 7527109346167288709164) (lf 12819292311) (lf 12819292311)) (node (lf 135804116164807) (lf 945846090358997028) (lf 135804116164807) (lf 135804116164807)) (node (lf 1144050111280234678) (lf 9224065669270903930894) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 17044242358287) (lf 5829873772398985314328) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228341791) (lf 9372080998813587701818) (lf 4228341791) (lf 4228341791)) (node (lf 14832853197) (lf 1157562559697469558) (lf 14832853197) (lf 14832853197)) (node (lf 9445881521099734106334) (lf 891803990382395412) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1155085) (lf 3162407) (lf 9224110711864247484442) (lf 1155085)) (node (lf 101716168319113) (lf 8043600157037493141532) (lf 101716168319113) (lf 101716168319113)) (node (lf 13893214347) (lf 747674512614801420) (lf 13893214347) (lf 13893214347)) (node (lf 1117024664621449384) (lf 9224416946743304585224) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 82209907356971112272592904) (lf 3514795) (lf 8781596026274342125606) (lf 82209907356971112272592904)) (node (lf 16174686383) (lf 8043744273325080887326) (lf 16174686383) (lf 16174686383)) (node (lf 120410953375891) (lf 141300532297748) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727597867093) (lf 8560181039900245147660) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1269787) (lf 5829873768000938803216) (lf 1269787) (lf 1269787)) (node (lf 12416639157) (lf 9150485876150976970798) (lf 12416639157) (lf 12416639157)) (node (lf 8120901717) (lf 1157540564095877158) (lf 8120901717) (lf 8120901717)) (node (lf 69827377979499) (lf 7748524301755060109326) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 105014031999119) (lf 9371729699350954491928) (lf 105014031999119) (lf 105014031999119)) (node (lf 17114325167) (lf 9298140911126400680014) (lf 17114325167) (lf 17114325167)) (node (lf 6376054815) (lf 6051171642093026263048) (lf 6376054815) (lf 6376054815)) (node (lf 3195139) (lf 1108000964973576212) (lf 3195139) (lf 3195139)))) (node (node (node (lf 112709673787525) (lf 3391797) (lf 9002956948562189631514) (lf 112709673787525)) (node (lf 1342104577880981514) (lf 8043699236229295472668) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 1679501) (lf 1098966829160628236) (lf 1679501) (lf 1679501)) (node (lf 16980222125) (lf 9076437672385918910476) (lf 16980222125) (lf 16980222125))) (node (node (lf 14161240211) (lf 3342703) (lf 9224317901636362715206) (lf 14161240211)) (node (lf 133053122248850) (lf 7379508369780556333096) (lf 133053122248850) (lf 133053122248850)) (node (lf 64327672045589) (lf 891801246972297238) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905641074869) (lf 9224443970540092112908) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 102814874558611) (lf 7600833256674315042832) (lf 102814874558611) (lf 102814874558611)) (node (lf 67624193450011) (lf 8043618184630142189620) (lf 67624193450011) (lf 67624193450011)) (node (lf 1794139) (lf 1071965573770756166) (lf 1794139) (lf 1794139)) (node (lf 140204578857179) (lf 9076870019049658892302) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 1351717) (lf 7822338305145354944536) (lf 1351717) (lf 1351717)) (node (lf 1548473) (lf 9372063002007264231514) (lf 1548473) (lf 1548473)) (node (lf 778321) (lf 1071931485487005704) (lf 778321) (lf 778321)) (node (lf 3211529) (lf 8559982887014198624278) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 1204363) (lf 3293453) (lf 6125057705276382412822) (lf 1204363)) (node (lf 160532187676709) (lf 9372026936926361485336) (lf 160532187676709) (lf 160532187676709)) (node (lf 1515681) (lf 88519813898248) (lf 1515681) (lf 1515681)) (node (lf 1056849) (lf 6124994647185017716744) (lf 1056849) (lf 1056849))) (node (node (lf 112710479093893) (lf 3350935) (lf 9076843004048964386842) (lf 112710479093893)) (node (lf 1417261) (lf 8043744272225569259548) (lf 1417261) (lf 1417261)) (node (lf 61029271330831) (lf 1157560353560641548) (lf 61029271330831) (lf 61029271330831)) (node (lf 138553767592108) (lf 747674506507747340) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 46732801187861) (lf 3482023) (lf 9003083073541012045894) (lf 46732801187861)) (node (lf 64325255864357) (lf 8043618178033072422952) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269854716114) (lf 1044923634303172630) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9298276040563618382004) (lf 738668406630416398) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 102815008776331) (lf 7822203192758487072784) (lf 102815008776331) (lf 102815008776331)) (node (lf 138001394393243) (lf 9372026952319524274228) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626341195803) (lf 1126008769299300422) (lf 67626341195803) (lf 67626341195803)) (node (lf 1135045111048782010) (lf 693636807732150292) (lf 1135045111048782010) (lf 1135045111048782010)))) (node (node (node (lf 92918464454789) (lf 3293463) (lf 8560181045397803286550) (lf 92918464454789)) (node (lf 100617059377319) (lf 9371657643955939688476) (lf 100617059377319) (lf 100617059377319)) (node (lf 118211393167559) (lf 738678858701897736) (lf 118211393167559) (lf 118211393167559)) (node (lf 9445732885817342951584) (lf 6125057697579801018376) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 43433863536651) (lf 3227975) (lf 8560181053094384680996) (lf 43433863536651)) (node (lf 7449468967) (lf 7822203200455068467230) (lf 7449468967) (lf 7449468967)) (node (lf 8781650092566125265038) (lf 891801246435426318) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773255855) (lf 9076473701182937939980) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 118207768879251) (lf 3449251) (lf 9076870068527682142312) (lf 118207768879251)) (node (lf 65425170161703) (lf 9298113868637915480104) (lf 65425170161703) (lf 65425170161703)) (node (lf 65427317907479) (lf 1157559254988521498) (lf 65427317907479) (lf 65427317907479)) (node (lf 140204444672215) (lf 9002686725987477143566) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 85837127537679366701088780) (lf 9298059812248247402512) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12685107381) (lf 9298086856935755857978) (lf 12685107381) (lf 12685107381)) (node (lf 6241869909) (lf 1126027460996972648) (lf 6241869909) (lf 6241869909)) (node (lf 69827243729007) (lf 1098962979258581012) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 1812045835) (lf 3490077) (lf 9224443976037650251798) (lf 1812045835)) (node (lf 97318121824421) (lf 7822203199355556839452) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107668906183) (lf 725157614727577612) (lf 128107668906183) (lf 128107668906183)) (node (lf 1621361844068098088) (lf 9002902895471056437256) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 927837191354318991) (lf 3342675) (lf 9224443983734231646244) (lf 927837191354318991)) (node (lf 1071961176664227982) (lf 8855274911780210950174) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16174948553) (lf 82472029306900) (lf 16174948553) (lf 16174948553)) (node (lf 16577896691) (lf 9002749775282748817420) (lf 16577896691) (lf 16577896691))) (node (node (lf 84626873552489231146975240) (lf 3539325) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 105015642742935) (lf 9372026947921477763116) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571270) (lf 1071946882073083940) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643749955258445145505848) (lf 8781388847497343172622) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 52231030431771) (lf 6862900447727854010392) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228243487) (lf 7896161336625625464904) (lf 4228243487) (lf 4228243487)) (node (lf 14832803997) (lf 6124949611188743929864) (lf 14832803997) (lf 14832803997)) (node (lf 2105473) (lf 1107976775717404692) (lf 2105473) (lf 2105473)))) (node (node (node (lf 24740957921293) (lf 3326247) (lf 9002758790178584969242) (lf 24740957921293)) (node (lf 8560081976655523119240) (lf 7822257242551085383708) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13826097290) (lf 1157533965281181708) (lf 13826097290) (lf 13826097290)) (node (lf 909419) (lf 9224479997138087886856) (lf 909419) (lf 909419))) (node (node (lf 97316511015053) (lf 3260771) (lf 9003056034351061729318) (lf 97316511015053)) (node (lf 16174686377) (lf 9372026940224896368670) (lf 16174686377) (lf 16174686377)) (node (lf 1089990970954113170) (lf 130852689133588) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 1675407239156768820) (lf 8560235083095773691916) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 50031738724379) (lf 7822122127965194256400) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416622745) (lf 9150539919346505515054) (lf 12416622745) (lf 12416622745)) (node (lf 14564384981) (lf 1157555957258895398) (lf 14564384981) (lf 14564384981)) (node (lf 69827243630651) (lf 9224263827654508593166) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 8191210140627843104910) (lf 7379535382582227583000) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 499769) (lf 9372081009808703979598) (lf 499769) (lf 499769)) (node (lf 14967070927) (lf 8781289765007005958152) (lf 14967070927) (lf 14967070927)) (node (lf 3293443) (lf 1126027458379579412) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 11074117765) (lf 3375377) (lf 8781388851895389683734) (lf 11074117765)) (node (lf 99517413499013) (lf 6420178592157042720796) (lf 99517413499013) (lf 99517413499013)) (node (lf 2105505) (lf 88521021857818) (lf 2105505) (lf 2105505)) (node (lf 1827025) (lf 8781325793804024987656) (lf 1827025) (lf 1827025))) (node (node (lf 7526974222789667537028) (lf 3473729) (lf 9224443978236673507354) (lf 7526974222789667537028)) (node (lf 26941055082509) (lf 9371927859933582409756) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448519) (lf 88520215658510) (lf 14027448519) (lf 14027448519)) (node (lf 62129856929839) (lf 1071933684510261260) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1243039680132513813) (lf 3277173) (lf 9224471024023693590598) (lf 1243039680132513813)) (node (lf 64324987297813) (lf 8043681228427855724584) (lf 64324987297813) (lf 64324987297813)) (node (lf 134155184283858) (lf 1098966829831716886) (lf 134155184283858) (lf 134155184283858)) (node (lf 2023543) (lf 1044913185855012878) (lf 2023543) (lf 2023543))) (node (node (lf 8043492070650799079562) (lf 8043591143241168617488) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16845856923) (lf 9371846809433940754486) (lf 16845856923) (lf 16845856923)) (node (lf 14832853203) (lf 1071972170840522834) (lf 14832853203) (lf 14832853203)) (node (lf 68727732084797) (lf 945838390622994452) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 110512261111941) (lf 3424537) (lf 9224263832052555104278) (lf 110512261111941)) (node (lf 12215238823) (lf 7379454319987958022172) (lf 12215238823) (lf 12215238823)) (node (lf 14362984647) (lf 891801246032773128) (lf 14362984647) (lf 14362984647)) (node (lf 1908965) (lf 8781388844198808289288) (lf 1908965) (lf 1908965))) (node (node (lf 9961593105863934074890) (lf 3490121) (lf 9224263839749136498724) (lf 9961593105863934074890)) (node (lf 97318524477583) (lf 7379508364282998194206) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436448841) (lf 1044923633766301710) (lf 5436448841) (lf 5436448841)) (node (lf 1144046262788145326) (lf 7305604284502109274124) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 100615985488019) (lf 3187075) (lf 9076897093423981297774) (lf 100615985488019)) (node (lf 93696104730989123407757334) (lf 9372062974519473537064) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748119) (lf 1157562553523453978) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204310421687) (lf 6125012664882062114830) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 121506572230797) (lf 9371864802941729341456) (lf 121506572230797) (lf 121506572230797)) (node (lf 12685058221) (lf 9150566947541339553850) (lf 12685058221) (lf 12685058221)) (node (lf 6241820749) (lf 1126030756914511905) (lf 6241820749) (lf 6241820749)) (node (lf 115457138711704186634747998) (lf 891802890870751252) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 221195) (lf 3490079) (lf 6125057707475405668378) (lf 221195)) (node (lf 97318121824393) (lf 6862999529118679597084) (lf 97318121824393) (lf 97318121824393)) (node (lf 1044953874766045382) (lf 1157507577001721868) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 136904835899561) (lf 8781596009781667708936) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 26939175854093) (lf 3391835) (lf 7748524314949199642662) (lf 26939175854093)) (node (lf 3288702993) (lf 7600959365160463040542) (lf 3288702993) (lf 3288702993)) (node (lf 50033618231379) (lf 84671052595220) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846348531) (lf 7748380185467472363532) (lf 16846348531) (lf 16846348531))) (node (node (lf 119307280507017) (lf 3473791) (lf 119307280507017) (lf 119307280507017)) (node (lf 3825655833) (lf 7822257252446690033710) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061472918) (lf 1107975679092113444) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775456441) (lf 7305658328797149446158) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 86441664234464075638292494) (lf 6641584554839210524696) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12819325103) (lf 9150666034429723279432) (lf 12819325103) (lf 12819325103)) (node (lf 9298154428528259072156) (lf 8781280757807751200776) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 1056881) (lf 1071965570347876372) (lf 1056881) (lf 1056881)))) (node (node (node (lf 9887652997286160605194) (lf 3195179) (lf 8560181047596826542106) (lf 9887652997286160605194)) (node (lf 3959808045) (lf 9297996768450533867548) (lf 3959808045) (lf 3959808045)) (node (lf 5436448781) (lf 1157540562351046668) (lf 5436448781) (lf 5436448781)) (node (lf 16175112365) (lf 6051171644292049518604) (lf 16175112365) (lf 16175112365))) (node (node (lf 7674638256168252850316) (lf 3211625) (lf 9224443984833743274022) (lf 7674638256168252850316)) (node (lf 16308953269) (lf 7527055300772736909352) (lf 16308953269) (lf 16308953269)) (node (lf 7852433491) (lf 137449758998548) (lf 7852433491) (lf 7852433491)) (node (lf 136905641320661) (lf 9224317869750525509644) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 50031738707979) (lf 7379409277394614468624) (lf 50031738707979) (lf 50031738707979)) (node (lf 16711622809) (lf 9298140893534214635566) (lf 16711622809) (lf 16711622809)) (node (lf 14564368585) (lf 1125991177113255974) (lf 14564368585) (lf 14564368585)) (node (lf 13946306040904549089338) (lf 9076743918260092289038) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 270365) (lf 7527172385566955733016) (lf 270365) (lf 270365)) (node (lf 1056817) (lf 9372062998708729348180) (lf 1056817) (lf 1056817)) (node (lf 17114587351) (lf 675614712372822024) (lf 17114587351) (lf 17114587351)) (node (lf 3416479) (lf 1108019656671526932) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 40133852274697) (lf 3490065) (lf 7305658333195195957270) (lf 40133852274697)) (node (lf 1026919682362613892) (lf 7526983236581629083676) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 21743960136) (lf 725156514947497992) (lf 21743960136) (lf 21743960136)) (node (lf 1810641) (lf 6125012661583527231496) (lf 1810641) (lf 1810641))) (node (node (lf 7527046286980976582788) (lf 3178821) (lf 7305658340891777351716) (lf 7527046286980976582788)) (node (lf 12684992677) (lf 7379454321087469649950) (lf 12684992677) (lf 12684992677)) (node (lf 14966972615) (lf 725164211931660302) (lf 14966972615) (lf 14966972615)) (node (lf 69826438324303) (lf 5682272791614206427148) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 47832447000599) (lf 3211639) (lf 9076843034835289964626) (lf 47832447000599)) (node (lf 12685058213) (lf 9371846801737359360040) (lf 12685058213) (lf 12685058213)) (node (lf 65426915254343) (lf 747682203089248282) (lf 65426915254343) (lf 65426915254343)) (node (lf 69826975031351) (lf 1125977980355641358) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8043618172539877081226) (lf 9297996761853464100880) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4094124061) (lf 9371927874227233570870) (lf 4094124061) (lf 4094124061)) (node (lf 122610245066907) (lf 1157560358258262098) (lf 122610245066907) (lf 122610245066907)) (node (lf 14020102025499227422780) (lf 1107967979624251412) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 110512261243017) (lf 3195163) (lf 9076743922658138800150) (lf 110512261243017)) (node (lf 22542605918217) (lf 6862963500321660567580) (lf 22542605918217) (lf 22542605918217)) (node (lf 7047028807) (lf 1044923633363648520) (lf 7047028807) (lf 7047028807)) (node (lf 1876133) (lf 7305658325498614562824) (lf 1876133) (lf 1876133))) (node (node (lf 113810124972175) (lf 3539277) (lf 9076743930354720194596) (lf 113810124972175)) (node (lf 131404458746023) (lf 7379517371482252951582) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436416017) (lf 1157555955648282638) (lf 5436416017) (lf 5436416017)) (node (lf 13577380161132323012656) (lf 9002704739286475030540) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 963857191877664914) (lf 3309947) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 101717107859607) (lf 7822203208151649861676) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976631495) (lf 1157533966891794468) (lf 122609976631495) (lf 122609976631495)) (node (lf 1144050661371822262) (lf 8781343811501069385742) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 8117414157133615939724) (lf 9371927853336512643088) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16980091037) (lf 9372026955618059157562) (lf 16980091037) (lf 16980091037)) (node (lf 6241755165) (lf 1157560360539963508) (lf 6241755165) (lf 6241755165)) (node (lf 140204578889967) (lf 1098968476816801812) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 10403045515) (lf 3260709) (lf 8781388854094412939290) (lf 10403045515)) (node (lf 128104447402121) (lf 6863008536317934354460) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443769480) (lf 1157515273583230988) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789159081) (lf 8781695088973470040072) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 26939175837705) (lf 3440993) (lf 9076689888258703278118) (lf 26939175837705)) (node (lf 11879702701) (lf 8043699237328807100446) (lf 11879702701) (lf 11879702701)) (node (lf 185823505596499) (lf 91270269943828) (lf 185823505596499) (lf 185823505596499)) (node (lf 2056435) (lf 9076545758776975998988) (lf 2056435) (lf 2056435))) (node (node (lf 972878685320454294) (lf 7379382255796850196496) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 3825541145) (lf 9371783754641110941742) (lf 3825541145) (lf 3825541145)) (node (lf 8120901719) (lf 891803996489564198) (lf 8120901719) (lf 8120901719)) (node (lf 9445854497302006923448) (lf 9002758783581515202574) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 87421577519247) (lf 7379472332187444281368) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819292319) (lf 9372026965513663807564) (lf 12819292319) (lf 12819292319)) (node (lf 6376087583) (lf 639585915219591176) (lf 6376087583) (lf 6376087583)) (node (lf 2105585) (lf 1044950569250865172) (lf 2105585) (lf 2105585)))) (node (node (node (lf 112711552835723) (lf 3326251) (lf 9224263834251578359834) (lf 112711552835723)) (node (lf 7181017099) (lf 7896107269240841109532) (lf 7181017099) (lf 7181017099)) (node (lf 14027432077) (lf 1157552656979132428) (lf 14027432077) (lf 14027432077)) (node (lf 16980418765) (lf 8559928838321111941132) (lf 16980418765) (lf 16980418765))) (node (node (lf 1237139) (lf 3211631) (lf 8781596043866528170054) (lf 1237139)) (node (lf 16308953235) (lf 9150368779262130241576) (lf 16308953235) (lf 16308953235)) (node (lf 5973385237) (lf 747686058896179222) (lf 5973385237) (lf 5973385237)) (node (lf 139104933028021) (lf 9224416948942327840780) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10404369013426501148682) (lf 7822176171160722800656) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 67624059232283) (lf 9298276001523035996206) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564270233) (lf 1157540566243360838) (lf 14564270233) (lf 14564270233)) (node (lf 139105067229403) (lf 9076842997451894620174) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 1319069) (lf 8855337958876459368472) (lf 1319069) (lf 1319069)) (node (lf 1564849) (lf 9298239996915272777818) (lf 1564849) (lf 1564849)) (node (lf 17114587295) (lf 891787497707831304) (lf 17114587295) (lf 17114587295)) (node (lf 3547567) (lf 6125012669280108625942) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1188989885655154697) (lf 3293461) (lf 9002758787979561713686) (lf 1188989885655154697)) (node (lf 1324087980348211239) (lf 8043492070646436053020) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1468220762757857351) (lf 141296371138568) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2105561) (lf 8781343808202534502408) (lf 2105561) (lf 2105561))) (node (node (lf 25840603766799) (lf 3293509) (lf 9002758795676143108132) (lf 25840603766799)) (node (lf 1433647) (lf 7527046288075924013086) (lf 1433647) (lf 1433647)) (node (lf 14966972559) (lf 738668412871671822) (lf 14966972559) (lf 14966972559)) (node (lf 13503584176538449985582) (lf 7748308127873434304524) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1252047979033067543) (lf 3342711) (lf 9224444009022999085138) (lf 1252047979033067543)) (node (lf 134702859460773) (lf 7896161319033439420456) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426781003847) (lf 1157540563290570778) (lf 65426781003847) (lf 65426781003847)) (node (lf 1684415537855774774) (lf 7305586271203111387150) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 51129237069845) (lf 7822320286348798918672) (lf 51129237069845) (lf 51129237069845)) (node (lf 8389107765) (lf 8043681238323460374586) (lf 8389107765) (lf 8389107765)) (node (lf 14698569883) (lf 1157555961688080488) (lf 14698569883) (lf 14698569883)) (node (lf 16980598973) (lf 891797393312530452) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 900812294652502148) (lf 3375389) (lf 9076843001849941131286) (lf 900812294652502148)) (node (lf 26940786647049) (lf 6862972507520915324956) (lf 26940786647049) (lf 26940786647049)) (node (lf 7047159881) (lf 1098966828892192776) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642281) (lf 9002758780282980319240) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 113811198828687) (lf 3195219) (lf 9076843009546522525732) (lf 113811198828687)) (node (lf 1071961176731410598) (lf 7600896314765679738910) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16174948559) (lf 1157560353694859278) (lf 16174948559) (lf 16174948559)) (node (lf 16175194321) (lf 7305649320498383061004) (lf 16175194321) (lf 16175194321))) (node (node (lf 1253401) (lf 3416479) (lf 1253401) (lf 1253401)) (node (lf 16577454263) (lf 8043618180232095678508) (lf 16577454263) (lf 16577454263)) (node (lf 118211661586583) (lf 1157540563961659428) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 6125057700878335901710) (lf 2039929) (lf 2039929))) (node (node (lf 34636696870935) (lf 6862891440528599253016) (lf 34636696870935) (lf 34636696870935)) (node (lf 8523341883) (lf 9371864833728054919240) (lf 8523341883) (lf 8523341883)) (node (lf 16980353243) (lf 5239505895649074839560) (lf 16980353243) (lf 16980353243)) (node (lf 9445881521099734106302) (lf 945847186716147732) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 15944059559947) (lf 3211559) (lf 7305658335394219212826) (lf 15944059559947)) (node (lf 128105521160357) (lf 9371765730346996776988) (lf 128105521160357) (lf 128105521160357)) (node (lf 14698520715) (lf 1157516373094875148) (lf 14698520715) (lf 14698520715)) (node (lf 1080992018976014504) (lf 9003083039456151584776) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 82209907429036952849072140) (lf 3539297) (lf 9002956955159259398182) (lf 82209907429036952849072140)) (node (lf 11879686313) (lf 8855419026968287068190) (lf 11879686313) (lf 11879686313)) (node (lf 1089990970954121427) (lf 115459526115348) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 68727597867061) (lf 8781541968785162420236) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 17044376608779) (lf 6420169578360718196752) (lf 17044376608779) (lf 17044376608779)) (node (lf 12416639145) (lf 9371846805035894243374) (lf 12416639145) (lf 12416639145)) (node (lf 5973385241) (lf 1044926383820439590) (lf 5973385241) (lf 5973385241)) (node (lf 69827377979483) (lf 8560181040999756775438) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 122606218043535) (lf 7379508360984463310872) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325151) (lf 9371927887421373104206) (lf 17114325151) (lf 17114325151)) (node (lf 8523604047) (lf 6124958618387998687240) (lf 8523604047) (lf 8523604047)) (node (lf 3219847) (lf 1126015363751493652) (lf 3219847) (lf 3219847)))) (node (node (node (lf 95118293082253) (lf 3359031) (lf 9076743924857162055706) (lf 95118293082253)) (node (lf 1342130966965370924) (lf 9371864809538799108124) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1695823) (lf 1157559254048997388) (lf 1695823) (lf 1695823)) (node (lf 138554573095116) (lf 9224011624975863758860) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 1728659) (lf 3375473) (lf 8781695123058330501190) (lf 1728659)) (node (lf 133053390684306) (lf 7822230227550390878248) (lf 133053390684306) (lf 133053390684306)) (node (lf 7852433429) (lf 891795198249058326) (lf 7852433429) (lf 7852433429)) (node (lf 139104664330421) (lf 9076897039547911536652) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 120407060603027) (lf 7822194185559232315408) (lf 120407060603027) (lf 120407060603027)) (node (lf 8254873627) (lf 7822320306140008218676) (lf 8254873627) (lf 8254873627)) (node (lf 67626206978131) (lf 1157555959406379078) (lf 67626206978131) (lf 67626206978131)) (node (lf 140204578660539) (lf 9224443971639603740686) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 29140078370853) (lf 9371864807339775852568) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548465) (lf 9372081016405773746266) (lf 1548465) (lf 1548465)) (node (lf 761945) (lf 1107960283042840584) (lf 761945) (lf 761945)) (node (lf 3293449) (lf 8781343815899115896854) (lf 3293449) (lf 3293449)))))))
set_option maxRecDepth 524288 in
private def p42502 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f543e88bd90fa62f6c03f86df24862e0a03fc7d30fae1a1414c87d1081a10244ff826d00fe2c624ffc7d30fae18bc33f407f8fa61f5c34287d50fa22f645ed8bd70f8e0d64169863f13fe01fc53f85b9074a48f43cc860312861aec922c7f3120927fe3ea87d117b21f5c5eb863f05a60d643e3861f081e10244d784b90d76240c3f889250e9215940ad89fea4871f4c20487d70d0a0a64201820f8db60c82042c7d30fae1a143ea87d117b22f6c3e3861f081e1024201820f010a29fc922800b02b6490c4ff8b830aca0d6c91e86db248f003c19052458faa1f445ec87d717ae18ec31e920f177d490e3ea87d117b20d543e98bdb0dbe1f1c30f840f0812083c0428a7f02b648f42b289fe841f1f543e88bd90fa62f6c3eb8bd70f8e187c30c840f0812100c920800d041e082c5c18b1902b606e436f83550c7e27fc53f8565247949062068403053948fe2048403064130c63eb87d51b46353413086628e1b30c421b8c388e0f1c343158706a3331b4c39b4b9d80160022435c7f710d52e6e30f840f0812459c0ab4b998a7e04e25c9c0f500112e3e02d800893cb45b4451402f8fa21f545cd87d3173a187c30c802f13ca18bc31a8da30dba14445c949e58fa21f545cd861f0c3248bc4f2855d0a122e4a581c2d509721aea52fc39f0f31279691787d70fa619fc34087d10c32103c201919913ca297c04581b893cb00bc3e887d517361f5c5cc87d3173a1f1c30f840f081216e41d28799247a24f41f5835906b61fbc58189e51202056c35d8037096a2e3a8ccc7d10faa2e6c3e98b9d0c3e186436d86dd233148f61d285b90e921e6491dc923247324fc49e52379142216c103523590b2227e468889ea45f1b64316402fa45e00bc03bc6350d9618b2017d22f0fa21f5c5cc87d5173618f45c7863f160618ec20484030db203fc17e802f0c6e0c82017c7d70fa6103420486810cfe0824136802f001201dc6aa523384120c82917d22d0fa21f545cd87d3173a187c30c850717261b749178d92a4631fdc41a522f89e233aa916c63524571b3431652298b720e940d54ced99da1d04672522782ce1d946975225836a488e07d8008a443105490fc629112e487649788e0a43710342019192a433186420784030371485e36b838f01f60c028bac6390d9a45d290ac057032d230e26b87e58002230c47d87e4a4270e3c0c6521183ae063a907c6230c3e002c22c47d98002008c3fd87d8a41b21743fdc92f0ff522968c4822490cf219c4528422a41714fc217520981fa481e02b8008a40b0c3c1035203850e452a900c7d10be6189a0c3c3d1030e079a51ec6550eb10e8e1d18399072a28f21d1ca37074629ba8ffc7cd0aae174430451fd898611420c0c3fb0c22079a0bec18102fa00228fdc1f7036947e61d881f702fe06d20c9c1f707560f3420841918326001c0c84cd599aa334c20851f791160fc28fac667229718a48a58280a3e70bfc36c86cd0a152b3e56780a301422a92567cacf013e2d628f8c22f04c5479e8f383f0a3df082413651ed8da60bfa8f5c7f711bd47a63f88924919324fc46448db8fea236c30451e7911225264a58948904724c441148c182ee230441cc919107147961c5833b23c71b5c1804c578cb21d6262acc5718aa10426aac2df075e082414e4d539aa6355420851e183f2056430f8410a3bf1b3c316487b908e0a443fa887aa3bb18bc316415383f2054a66cccd719b210428d0c6d70c5905660fc815883c307d41e881e090bf468442f4937907a234449b51db9232202a8ecc7b70e7922164a58884a3af03fc7d847b58f921ed28eac93f1081474e3e786b923a30fc44828907111d473e459893f1201473646091cb923224ca8e4c6390c5922e64a588b8a38f462411048e391c618a28e2c0ff1d15470e431882591f620928d7d1af0841470646888aa8fdb219c26b87ed118d46fe02682a5050946f68bd885ca3771fb443b51b98fce21d28dbc7ed10cd46d64338425114b1fb445647df8fbe22942124837906e20264988808a36714fc09e51b18fae1f5432d865d086208c42108221235f22ac4688864a35b1f9400051ab8fae1f4435451a98a3e469e21291a589ae468e45291a1926222fa8cfc419233b225c3ed919b8fb200028ccc50b1725465e277918c90b71fb442d51958cce45428c9c29d0d0144fe333913ea32345b445e516180024584103481b925e206a8c7c047033605d2462c8d11189239e4738628a31b18a426a88e791ce462e47d88c2a31318a442f893111c5461e1568224a30b08e41115183820a33aa8c0c19b021d45fe3ef885f044545f64738628a2f724bc4284803925e200a3f0c9190fc145e68a68282a2ef039402880c4a2eb1f543e9831b0e0945ce6a682391b4545c63f08000a2df0c8c112516d925e225a8b5c7d50fa214f439a5157a2ae217a8b4c62911d21f9e3f487e70001459e07b8008a2cb08148b1c00122c3214449787d8a2bf066c039515d80a200228adc42522b322948abc7df0fbb1f74000515591c6454e49888a4a2a318a48a5828490e3246443847e38fc623964728628a29f14fc273513fa27e4536314914b90e2452648c88e4a28f08948a2c86f228724c442f4d0d854e34328a0c04f054e199c142513f809e0a9c142513d854e367a89dc51309a144e62068409044e099289bc427089d) (q (ReplayFast.packedGroup 6 0x31fc06e80e28ff301ec3f4c4b324de01fa06ec01300f61f5c3e8840d08060fec16882cf05962cb45a38b75006e2f4414e84b724aa037404c82bc839f00c4019924a82fb103c20487d10fae1f54600882d02f6281c30f817d02ae0d543e98c030dbe1f1c49187451116212c1d281ef00f6188c206819b01a22fcc095812d15ce00bc1e181cd07e2026406787e881a3235442587d30fa21f5c60185b903de01ec3ea8c010f8e188c207840d0e2a00bc0948ae70bba18240e7809901a21fa607789b8824b1f443ea87d7024a30020bec7d10faa1f5c60087d318061b7c181817d19d50496093812517e61c54017402d805a00ac925417d8c6a2e0a0bdc35503de1594080814880f71f4c3e887d718061f54600805d24e6281c0f8856506b622345c387e91a1a1fa403d87d10fae05ec5739273140e07c430c840f080606d40ae805302fa33b40048bb7127605fc1de87f917f221242eb81d099db1f4c3e887d718061f54600888d170e1b7c1cf807b0f8e014c0be8009176e05fc5fc85ab0eca1e52611c1f10b72040493247e98fae1f449398a0702f62b9c08a8bf3022222345c3807b0fd2187c30c8611081e100c490854b01fe0024028805319f2040466881bd192122363e887d700f649cc50387e9124249dc07b80ff05da308c446802e982303fc93b4b9999da33aa490c7d50fa20d0c8cc48ab83e2495a446c7d10faa1f5c600861f0c2234442a5924090ff03d4417c05300110eee1f8814b111a0b26493882e80f71f443ea87d7180249cc503800f05921b6c1ad85650f8e10340058409182209b431d8749124a1fc444689210ff221fc3188b8302f62b9c3f4821b00f600bc08983c306550b263e987d10fae300c3ea8c010c3e18642048403115505ee5eb87d10fae0b24004800f24e6281c3e98c030faa300430f86190812100c0bd88aa8593184420783fb01ee03ec0f2417ba3061b348ba86db0fa21f543eb8c0124e6281c1ad85650fa61f1c30f86190c22103c206840907f600140058c1104da18ec31887490e062f6449189250a121fbc3f88841111a01ec180817b173207920bdc7d10fae49cc50381f100ba1f4c601815d02f648a4548407b8fd21f443ea87d7180249cc503835b03e21f4c60187c705d6089c5db8b7507320eec1f882cb059226e403d8b469823002c93987d70faa304490786310cb9460e366917517ae49cc3ea87d30c3e186420684090e0e1c14318850901fe0024005920f04da3042686ca910b72040493292430291325644683f097af103c028918282f31864207840302f206d23f4cbd70fd201548b347e98fa21f5c9398a070fd201545eb80090fa6300c3ea8c010c32103c2018c23170e1b7c64a8ceb020203ec67cc1b51521325693987e90fa21f5c503805517ae002461187d50fa6187c30c870701fe1422611c7d70fa2184420783fb05da03ec01781e502262b9a5ebc7d10fae49cc50387d318061f54600861f0c3210342048403001e002c1318c11241e197431888ab8a220c845f68bd7170d1fa63f48cf90fae1f444558c9518462dd468684a50d5d308e67c88ab192a1f443eb840d07f60afc25286a891571f5c3e8840d07f6026494047e999f21f5c3e8840d07f61fa49408c948fd333e4680927325060a7c61180990fa21f543eb8c0124e6281c1ad856503e20174009800b01ca052c4dc8039007620bc11884310fe20884409886501ba1fa425688ab0841308e1fd840d057e0a7c67c8d010fae1f4493d8c230c6646c423f86a8a50733e43e887d716ea1aac6864c23984633e43eb87d1081a10241318cf5046e2cb2940c2bd054a2dd293fc1f1029a038c93ec82f124e204a93dc6230c3e1034204826b08ae304293cc6330cb549ce93880f724e649de02a8008a4eb252c43f52738c3e103c204800b02b549c620784090c3e055a937c7d70fa2188c30c840f081a100c22f805900b611745fc80ef036e06045f189b915222b9c0508163193149b646e8832a4d749a421b913da27a3582934cd59054e35fa933c059001149263209248a4cb0e940d64a5f8dbe297a931c3550e9149863eb87d3249f18d4340524b8fae1f44925863d249d492e3eb87d124962f4292fc60903a64964469525d8c12496e417892711ad1fce3f98814a4b3252c4245257829a490c0d649179262245a92ac24b2499494e31c8704a307014c0c0407580ea0022386c70d0882460a928c0f31371493e3218b2ca49b18e410b524b8c7e2c5a924c0191871490638a8bf2a30710e46bd4c118fae1f5433187d11802281c5968bd10c86006c61c4bd98fae1f54311861f08a2196a5ebc6df23052efe91a82048fef1fdc40c4ba3a2aa18a25c1c7d50fa6187c30c87050e0e1b2c2844b198c46103c206803501e529fe494874893ff18cc3eb87d5049a19724d7d21f08310216470862880ff01fc3e987d7010a18dc33f40858fa61f5c920868480ff02143e987d70d0a1f443ea8bd917b62f5c3e38619081e100c02e829900fe004c92489ff24962e0c1cf8355249a368c608863d0c7e2efc58c8035135e0b5425c80e3102220543f787f3127a223c3cc879307e216e41bd8a7f036a05f45d1524d8fae1f4c926524b8fa61f5c925924d8c6a19fa925c7d30fae1a1414c923ea4931f543e88bd90fa62f6c20484030db61b7c1908b82a487210449f882c80ff) (ReplayFast.packedGroup 6 0x1f445f3802b16f61a543e987d117ce1f5c5bd86af014632da3f8c9090fdf237440b47e985aa12e406f47db83d2072c574474591ba242458145dd8fa21f4c504840f0c3e1864201887f036a2a4c0818bf10a1203e429f800917ae04da2abc35906b62cc401b8a088957147c2a38bf4878333942788d8c87731b1c1a8c6310c590c4601587d30fa2188c30f840d081209b422b8b3124922f520e7c5b924ca073c3cc420f8a7e04da0e7c9450353237442341898d8e18b20c0c6c902fb18d431640dd81ba2a3c538816d144d037606e8acd02c62eca0bdc49b08d502ee3eb87d30176493a0acc63f06b2048e8e886ba81bb059c0b08ae48177100c2069175053901ee3e8807b149901fe1bf828280f71f4c3e88b7b16e2489c5ab402f82ce34ba015c7d70fa21864207840300f600ac0dc8a90805700ac08887d30fa21f5c60183a50b721f54600861f081e1024017815d0176004c03f8bed024615740f7835b0206053492181a881771f5c3e880bb00fe2fb205dc7d10faa1f5c600840d07f6100c204802b02224784503835b0aca188c207807b01e626e43e98c0303de1f1c30f86dd020602ec3f7882d124605343a480170c7611645e8407f8fa21f5c017807f17f2167c06e412b89aa04a645e81258fb6225c20c40dd8c3e1864284407f805e016c01581110fa61f443eb8c03074a06643ea8c010f8e187c308840f081a102420183fb0afa01fc2fd85fd0ba6175c2e88be315ce2fcc0f48099016e02fc24d89b916ea15242a782cb01fa1b44387819509ca248406e91e1140e49ec1ad863b0e8e1cdc49182eb0fde2e1c43e86df02020c4206ec02b022207bc3e887d50fae30043e3861f0c32103c204801301c2055c2888813140e1b6c3f8835b124a1d1203fc02f02ba00ac088807b0fae1f443e9861f0c32103c20684090806055c03f8a070202040c5c38bed0a221c048ba919280ff00ac088807b0fae1f4430f840f0812055c62580dd140d00be015811100f61f5c3e987d10c22103c1fd81e515ce01fc5fc81630bae314c0948a07022600bc06e8101170e049469782eb0f0904963e987d10fae300c3b282eb176d03763e887d50fae30041ad85650fa6300c1d285b903de01ec3e38623081e10340d488410fde20b446a814d0c12004c06c925080ff00ac08887d10fae187c2078409024601fc3e887d707f618440158111081e079457387d30c3e186408a811317e600bc06e812517da13642d2854b0e621e0a06ec7d10fae01fc06e8bed024b040c668407f8fa21f5c1fd86110056044420781e515ce100c0e08161176e04945f68129140e040c03f875b072104a6015811124e104963e887d707f618440158111081e07945738161176e187c20480dd0247055c50340dd8fa21f5c1fd86110056044420781e515ce1f4c60187d518021f1c30f86190aca0d6c08a811317e600bc26c854b0b4a1c3c3ad80dd0dbe0bac5c340dd874a16e43ca923b0e8901fe3e987d10fae300c1d285b903de01ec3ea8c010f8e188c207840d0dba15743ca893d128a1fbc3fa882d11aa211c304926508de01fc22d8be3095a12ac4dc8bd101e62c640198013165a281c1ac814c805b1364284402b8fa61f443eb8c03074a16e43ea8c010f8e1024201802b0fde24f40168a5f0f32083c5c340d181fe0022067c057172500b63e887d700561fbc05d802d17d902ee3e887d7127a1f4c60183a50b721f5460087c70dba1e62016c61f0c3245d4288402b8fa21f5c0f7807b0faa30043e386230c3e1864207840d105a248c0158a070aca0d6c0a581490026040c0798bed1372005c5e884590a221b6c31d87488057187c207840902ae248c03d87d10faa1f5c60087c70c46103c20680dd17e6155c01589b901e6073c0188033165a198c1ac8c7719ca1d1c0cd80d080571f443ea87d7180203745f980cf170e0494016835900562cb2016c7d10fae033c5c380dd17e6222c0f787d30fa21f5c60183a50f8e248c3ea8c010aae04941f888d50c3e103c204840302b602ec006802d06421b6c3a440bb97361f443ea87d71802155c3e98c030b7207bc03d87c701762b9c2ee87e90c1102ee3eb87d10c22103c094802f07720f045db8b750176061a015c40f0812187c0ad80130fa21f543eb8c010aae235440887d3180616e40f787c7006e00ac5e884b70c1247fc07085dd17f2026457381230302062400440dd8fa21f5c44587d318060e940f787d518021f1c095812d15ce00bc1a883c307e21f443eb80cf170e212c0f7807b0faa3004311861f081e1034204815b01ba04944dc803101de073c331809919ca31dc0cd81cc824b01ec3eb87d105a20b3c5968d55168d03763eb87d1006600dc4dc82d11659033e445884b105a1f4c3e887d718060e940f7807b0faa30043e38623081e10341aa817b140e03742fd85570ac22fcc5e89271025604b4573802f07860fc40ea809901de26e409287d70fa2187c20483e505a2033c59681d5006e2b9c0958158824b1f443eb87d5180203742b08bd10aae2fcc2fd882d02f6281c1aa888b10961f4c60183a503de01ec3e38c4f025604b4573802f07860fc40ea82d101a62cb401b8c1881bb1f443eb87d5180220b40bd8a0706aa1f4c60186df0606248c40881ef00f61f1c30f840f08121d143a4815b02ae004c0168125001205f40e789b90ff2))) (q (ReplayFast.packedGroup 6 0x492c59749298f4e1a7a492c1d7019123de49888f6924746d411248eb91d618a2018c7690eca00c2482c89717be1d845ee48b1a4061a0244bc7d30fa22e945d4875f174d223611c8aea91172ce43488b3490fb2cf451b806912f5219e3488b6c805f00bc34cc6990d2a00aa017c7d700f61a445a98a4b0ed200ba424c985135602a44b848479ace092c61e48418142028c55448358c524554210483396b22f143498bc090332b3c4ce480b837a1f8605880010fc2202a40bc1ef02060d5c0a64815802e0b3c033927e8ff30b8407747f58bd21f123edc33d06020f4409a445589960ba4078445388a6187422a47c783a621244a5880f107e037c1f481aa8e8b130c2de86268d731f3c35c46b5899203ba331c6ff0b8a1e8a2eec7d306d21bdc3aa41b983ee06e22b0c6d30abb03fc2734557874a1e5a27ed259105504b60968361036912d60f980690b6e06b2207c1ef0742019c0d6435586b61594304925b02910c4602a8464836b15b40ab4031836a1f4c3e88355006201442078a9306220022207c4030c32103c1aa803100a248921aac00b001e12d20dad22d0fa61f442068403036a0d54006829d0d6a2d246a6828b18fd0d5601880590fa61f44004921915260c4691687d30fa2187c30c851117e20c440818b9b14110c463e987d1245a187c30c851117e233ac27780ff19c106d6311840d081e03cc01887d30fae187c20183fb00b206d424d80c523560afc21584590c5e27fc8c941b58fa21f4c311840d081e03cc188403390ce088a018c1b500620d54019844b096b48b43e987d1081e187c30c840908060c840ad86b50a222e2450484b519d500ce1aa81b5245a1f4c3e887d5180a00ac30f8619081a1024201832109fa2e2431f8b3104da099401b80330a22282425ac10517e10d561aa84b489fb48b46d18d450fa61f44204840309f912d601587d30fa22f5425a87d5180a1584018841b0c7a110c45788dd125606d491687c70812100c19086b524c62e221aac7d30fa22f542078623081a004c0788663137506d60fe8031245a1f4c3e887d5180a00ac3eb840f0c4610340da89bb01e2155c5ea863d186249e41aa4557a45a1f4c3e887d5180a00ac225803506aa2cc431f8da2836b00c491687d30fa21f54602802b081e187c30c8403036a00342ab81b915261574225851106aa2fc46d18ceb18fe041c31f806717122cc41048b488abb1f4c3e881b5002600ac25c803108361f5460287c717aa18f42b084430e8a22ba2abc013005612e416a81f30062106c3e987d10faa301402e80e31032205444a890711be22c4418855717aa18f42b084428aaf004c018922d0fa61f443ea8c0500561f1c207861f0c3218441fd844b0a222fc42ae855706aa32ec6d1863f09f62cc43048037141217741ad87db02950d563e987d10faa3014916861f0c3214445f883550aaf33ac5cc84ef0c0633820dad22d0fa61f4430f86190aae003c0da8ceb0a222fc42778c1119c1180e368916a836b1f4c3e8840f0812187c0ad8a09245a18640da86028cc71f443e9840f0812187c0ad8a09245a005c6208355183d155e3e887d3081e102430f815b141248b430c84030372155c301c7f5152500c63e887d30c461034207803101e20c464dd87d70faa187c228831117aa49e43864311862218bc5ec45579896307c0668c90836b103c30c8403036a014c91140318fa61f443ea8c050056188c30f80310c7618f42278bd489f303f44174033a45a1f4c3e887d5180a24845cc40318fa61f443ea8c050062155c01884f90cc600cc3e887d30ff2241448389290faa30143e38603166200dc1308a090aca1ad43a447f980561f1c35d460384620d663eb87d50c5e1972041c1030b6622aa019c013245a1f4c3e887d5180a00ac20786230c3e186420686030c0212e425889bb17b603bc01a80330106020402e8b3114122d245498359074222ac3fac1030ff1198e01886230c3e113a27ecce506420c3c5c444f980561f4c3e882d305aa2cc401a89ba806348b40188da319ca0d5691687d30fa2187c30c84ff0ff100c63e887d309f228243ea8c0517aa158401584b5245a1f5c3e384090806198c12b826100620c844dd8b8905aa0d5427e86890d72241448386b514fd13f63118611081a0fec3fa44f989fa04443e987d10faa30145ea856100261f5c3e381f106b6052c41988dd12561d2427c866304c21ad691687d30fa21f54602861f0c32102420183210a222e243708bf089f31f4c3e887d5180a1f1c1ad8bd50ac2004c27e811103e2052c41988dd005612d441a88951162110c46f89090c46184465984f90c12120c5f384a70d121ad227cc7d30fa22f5400987d5180a158408881f106b6052c3e3883311ba24ac3a4922d0c3e186427c87f889fb1f4c3e88bd5002648b4207861107f607a457492711412205c6d18cb309fa342240bc7d10fa649c45048bd500261f5c3ea866304c221043e987d1245a187c30c840908060c845c4881719d604143fc48418fa21f4c9388a090c220fec20781e915d22f54009922d186233d427e8ca0902f1f4c3e8861107f6103c0f48ae9061e332464884fd839607b43e987d10faa30142b0802b0c7a12d491687c70c3e1864308835b022a2fd42a7870f0e8e2494495892711ba235c4198609029a13f43fcc51117e11fd625382c50fa6) (q (ReplayFast.packedGroup 6 0xc7492652838afa1352940c00f22b949ee31982610896197a93cc4d324e710c4289842ca4e3144c212526f81fe0c02932c30f1d0d025e19182fc8127025c0018092a4c7458c101525b87aa0b0a92bc7870f060f643fa52558b4e1062928c00b007d492e1b18754a49303fc17f5241882a48f691a820290ab21544388282a47710dc20a4517886a145c211522986e21e22913c23d044548968bd91eaa4471b54273521da2da105290cd19d082948568e0842484ab0954907c33704590946128822a835f063c0fb81af0c4d480e27984d2a3ff1b241a851fd901a21d28fcc35b112547ae11b8202a3c30aac8a551d3854a47461948224a39b213c1f851c9a28a0a0260fc917183e10928d8c2a50449466619383251125464e45d88d4a3072e8c21151758ad61d528b5c57d09ad455611b91c6a2930dc419183009f6f0c0c1b882fa9aab0a941404d2f886e108a688c0e50079343611882149a0b0c8c680c231045933e62208e1899eb1d043744ced94be18a2675c42319cb468c2694cd18282047c41291ac871b0e1417f4387870e0e342084cc98972474a65bc7710c5932462e683b70371315e3dc86a898a70dc41414c4f8562312e123822a98830f5c0f44c3d8872108a618c51f0a46402260fc47f0e3e1e943584c1989e23eda608c24104053006191822e97eb08c41014bf38a262fc623f842e97db45c48cd887122f60a0c103837112312f9e118822a97cb231442c4be3857208aa5f0c29f17bf1acc3564bdb89e2252a5ecc0cd22e220140384bd78dae03dc1a0830097ab0d0490b4bd184060a04118829f04552f163a08bc391c62f0648b871c976f13bc2694ba986e20a125b1c6d7071e03ec17f4a5f918a134a51ec7dd22a6108a4a5c12909a524fe36491c892631e9438c492f8dae03dc18049278606081a48cc30305fd243e35b890da48a2352483c71f09ae1e942be87888f8f07bc3e3402f8afa00ba0acc2d302b1205625b881486ab07c41aa41cf83de073a47dc7cb2479020e2af808291df016c5b148178abe205a3edc0f70fb5155e3e5855691db1f3452f48dd83de4992468c7d5147922be3ea8c568e931f343a447478f9a1d1a0d5c1ef035506960f781a4834f07bc0d341ad83de06b23d8c7c90f611ece3e487b28f5f1f243d747938f961e4a071c1f301c5037e0f980de8d771f3c35d414d83e205320a4c1f10291051e0f88146829707c40a547958f961e523ccc7cb0f311e463e587908f2f1f2c3cb46b78f9e1ada443c8dd115d213e46e884e8003221c0004829910e20a2410c887104120064438800907b234441e482791a2209a40fc8d1103d201e46888068fff23443ff48bb920e22ea45ac907116921e648388789103249c44048cf927e233a459c93f116523364a588cc91d323ec487483b91f620ea40ec8fb1039201648c880491bf24c447747fd92621ff246cc92f1219235e49788ec8c5323a4314460991be182246ac8d90c11234e46b860891232354304488f91a618221f8c89107e11fae44783f080031fac00041d183da07420e9c1ed03a507360f681cc81c307cc07041d583da07523fac7d10fe9198e3e986628ff307ec3fc46b583f61ad20dac1f903691fa60f987e896071f3c5814ba78ade47f20c3c1f5030d03ce0fd80f281db07ec07640eb83f603aa078c1fb01e103be0fd80ee836707dc0d941b183ee06c20dbc1f7036d07a60fa81e883cb07d40f246c58fae1b120adc1f902b505560fc815482af07e40ab47598faa1d623e2c7d10f891d5e3ea87568eab1f543aa47538faa1d4a3a8c7d50ea1078e0fa81e283cf07d40f347c38fa21f0a3e0c7d10f811efe3e887be8f7b1f443de47a38fa61e8a22ac1fb08a904b60fc812c974b17048fc489387e218248f5889291c318a457d88e0911322241f8489587e222544494b9b83ae030a5ccc4a5085d2e4e02880e501212e2607a81d72429249607280c291f3015c49242c78c52452447c42c185820fdc1634b87855a121440549298cca24a2482d15310a500ae34b868d0055225e33287a70fc500c644b80310fa61f44482487f801621fa5c1d1590841248e3ea87d10e6e1cd4191851312452036468880c96eb14a4212480b8096202a5b6c7410e3925ee3eb897b16da190c31f8bc096db1f5c3ea8be10c822f0a5b1c59f08d52d7607c813c96b31f4c3e8859d0f01246e47d891a926b23ec49a4b3d92721dba59ccb391b59281e3ea8a0692f71f5c3ea897a9653362459e8dbc95ef35ec6d2851f1b19292e33491be940f281c5258af70c7a2bb2587cb290c7a2c3a5a9c23d15d92d262128b47a2a621ba59ec51f1b352ce66bf851f1b212cd610388518c5248744284b2f8f4e0372596cb1b114d20ce3eb87d110652c768d782249637246447c4afb925e21441014af5a2862262499c7a70edd1f8e3b787e312652bae2c488e6940f1f5c3ea8a0694ff29fc57a8d8494ff2bac53f4af997ca2d8c3498be095eb35dc2918d0095d7147c2948d0495cf013c4614a91868204f2547c52122b529fe6cb85211a2124f63ea87d10056492c49e864117a529363b791cd09ad292e31f864116b9289e3e987d115f62be43af8af2940f2dcc57a864316b526e607a81d7027926ae23f899d8a52456a43bc8770ede221c49c48e791ce135a4c2d189044525ee58d8b1d0c7a2c2a49ec7d50fa2) (ReplayFast.packedGroup 6 0x2c8c3218bc8963336342778da2944f13bc27f8ce0940f1f4c3eb867f08fa486a433c865113e10521e0c0590936031458c842a86b301145ec40bb96ce2da436f8b4c80f736e48b98a26805f00ac017849b0c561f4c3eb867f08ba116c30c861f01761b6428386d70da611f45bc8681050e1f44311840d08060a7403d80fb0012082c0068359045611645a18a071b5236941e087a716d501ee30c840307f606dc1c8807b05560fec30881e70fa2330c65f8b2f19311a661558cba80f70fec20183910c3206dc30f850700f61a646dc87a71b6d1a6601887a71b2e34ac277837f169d00c63338c5e805f186430f80bb0db2141c36b862b0fa61f5c33f847d16f2100c1fd8c6700b6016422f81b7072200bc0188d9b1b72330c27782ab16c100be3eb8699005e219c03d4c678db2184430f86d3005610bc2a580f7085618ac3e987d70cfe11f43408623081a100c004829d041600341ac8458817718ac3e987d70cfe11f405d4c5f91d632348dd8b1698731a2c3144c2986b2367a5bcd23f0c561f4c3eb867f08da1b5c36686d91b6a36ac6c884ef0832227c5b9c6690c512d7e1018b5ba2fe214a5a2c8e311be192a5a1c2ab054e3292445c7d70fa2222a59dc2a72295253e922894e908f092c11548338d321f5c3ea87d116e61a445bc41799b1210dc6d4402ba47e1f5c3e9840d08060bdc0bc802b0c6e177c14e868508da20cc6cf8d49108e248e11c82310456359a419c403081a0a7430f8623089e1f5c3e8883312f62bbc145888b9246222c59d4aef9a8a10dc69b497b98ee10dc63349238d321f5c3e88b430d262d12423cd7f1b3e352463d828b086e49022efc05508fa119a015c2f702f2187c311844f247e1f5c3e986810cfe0a1c236847d0056177c4198667108e08ac93588b118ed211e503869912f5177e30f8623089e35fc6cf8c7b009210dc20a8a07127a25ec44d889f0bbe0f24402862900e219a425680a30f66122c45d894e8057100c206829d050e00ac3868923108d20ce3eb87d110661a645ad869116bd211e5778c7a805708c4125802b18f6317c39dc667257900ae00982310faa1f440158d7f1b3e211c21b84151132454c8a188df0846088c325851306461c5439d8dac8057092c118802b1ac2199c89e8c288057092c6998699005622c258bc049050122c6024914a85ef1f5c3ea87d30c46187c20684030c5e196c340867f0cba114423e8261053905e63088623247e129c23f87d70fa61f442068403162e22c411882f70c5618dc31a91f502f20a74342845b0f0230e463392691a6d30e661c8da918ee351433288e0a4d3199c470c28b11c105e602c847d02f147d63ea87d11afe367c6d58437082a22648a988df083e192c28987410e6a36b217bcb17247e1f5c3e9867f08fa0bdc6bf8d9f18f6472621b89238092486217bc4030fae1f4c340840d0cfe11f414e86110c4648fc25380591162082c004862d050e2c5c23f89231a660bdc1174d33a5ba319c934804923e930a602491c904412bbe333922092471f4c3eb867f08fa31dc0248d7b0d0222c4201840d053a11fc491824b0e1a2e0a491d23f18523582458cb17247e11fc115892325be34cc9708d7b227a22c457752e18c3e188c22787d7140e24f493586931621248e58b923f08fe248c96fcd7f1b3e4b7621b8d58a43b279421049238c22188c91f84a70c3e113c4918b17045611fc699921d1af630a689e88b0924748fc3eb87d3081a100c342867f0c6e30a414e48b18cce11fc3e987d108fa116c63b804911621e044918da91b4a1e9c4948b7b16e223f43b291bb050922c63eb87d30c5622c290ec61f0c46113c91f8a0724d649a46acc421243a228a699c22b162e35846ac8c398cce30b621b9220962f1844311923f094e01643eb87d30c3e1034201846d0d0a19fc31b829d089e2c5c0bc8c29985208ac61c92df185930e66998d451a920a9c5034c2981ca08ac6168c291a6608f46a24c2da5ba30e411c8c2ca5bb08dc1208d60a47f1f5c3e886aa962f187c311844f0fae1f4c23686850faa1f44206840300b2128433f86370c6a0a740bc92dd01ca1c3491f8aed162e2c4c58a8b1115fa1a4c36f8daaa5bb017430f8623089e026496e870d25bf002c01e4179881a1024136800b01ca023c004817901814b763eb87d316222c544ba84b10b6a1fa423988b310214b6e35387c4a5b30d8c3ab52d7800603bc07682e5007d4b5616082c305b208b2969c3db03cd00de01b836b02b54b4636a85a101fa1392323c7410c8d4b3e218865ea28f0bfc17e83710646451c8a052cd8192030c965c2db01e54b2646284d6a58f0bb41084c01853e3002962c00d04314b0e28f84249a1310c42164d079a12341c20852c1826a4afe2b6815aa57b0a9c8e352bba47247da95cc52309a54ade1948222a56b144c959c4e909c54ac62fa81e69a1b0a1c68652af88fe1092956d1ad107605ca955c3af05ae1042373c78b0dcd4aa674584ff1dd531be6378c6b0821347e68f8d1d08214a9e3a0864aa54b1b2437f8786a54713bc37546e78e821b9a950c281050e085494fc23104414a762778fc4871b1b5c18b838ca53715cc0ab52999236218a94bc1350ada151a94ac4391bb54a4e21c8e1ca523147c211528f897e10aa946c24d04554a2e23f92898a2610a2943c31b05f94a165ed8fbc863b)))) (q (q (ReplayFast.packedGroup 6 0x1d0433384a1179e2f4c661804d0842228c45388d723b6192c05880af05a60f2c2f184b90f660f164a786b6865f05e4140840d005600c41fd821b0c3e188c17b844f005e1b6c3eb87d50fa2186430885070a8e1c345e38bcd17962f2453f85db0e821d0c345863f02221ebc586894d044e22045c683c5065d1c36513802e8c83187c311844f0db61f5430c8d891af6361420487410a0e1cc46bb4179881a00ac01883fb05ee00bc36d87d70faa1f4430f86190c221c340bc84090a0e151c43b8d7b1aee3614277874117d62fbc5f486410e2e2c945c8824b227121de017803105ee1034140860302f2102436d847f086e2bdc6c68b191067339421246038c3e188c22791ab0c06199c6cf84371afd180e8d586db0c3e186430887d30812141c2a386671b222ce430147d38cce36d2206c02b12420fee3eb87d1081a0fec15f82bd09421aa2398c4ef1795180e2778bc6850300c417b802b053e1f5c3e982810c6e19fc340846d08fa0a1c04288b122da25ec20a428180620bdc015829f0fae1f4c140868508da11f4042916d082a25ec5778403851622c2140c02f00620bdc015840d08060a742ef847f050e0a7c042862911d645ec8b691c123760a040268603196632a4349c4371069180e23f80b90c06108420b84ff19b9180e201840d053a0a1c30f8623089e1c34577800b040608c401e44dd8e821c62204c6d516b104c60de80b0806304c431b862f005e00ac018829f0c46187c308840d07f60b0c02c849b0bbe10ac217846708d610c422c851308da15f420a889b113a21c48c58c670812482c47784dd03ca002401480c288131034204840307f6364469f8c6f0516136e3338b16826300ac01886230c3e184420683fb09b6281c5ec82c3057e016424d89ff085610bc22c824b001a08b400487310262152a26dc7d70fa61a0433f847d081a100c14e802b006210341fd8bd90586016424d842f09b611aa05dc49b0bbd00c63eb87d109321aa2017c02b081a0fec05d8031017611fc017860305ee36046d184370cd220d205dd1ab005610341fd82c3005e180c2ef802b00b2119c2368693085e10ac02c846b0afa46ac6d5866518fe1d6c14f861f0c2210341fd82bf009224846db87a70d320dfc693859f0176152a34cc87705091a4e0178603235636ac33282f71b0230b46d146038d9a180a05dc6230c321844206805908d6169406781d716f2030a018c49909360b0a017c02b0fae1f4c3e8802f0c6a498433f828708fa02ec64686030d961b1c02480310d5211fc24c8d891652456a018c29f006236d2301c7d30fae18d433f847d24c2103420183c197b20a7205dc40d080624fc14e402f9b7200ac14f87d70fa61f440178dab0d52128423f849919760bdc6c0804d1b4610dc21088a3114e45b4438807b0d0a19fc143862b04fa0dc43c1407b88da1052017c689005610341fd86670586016401782f71b02368c21b807b08fe199c41a407b88ce11b4910402f80b2126c235842f0afa167428988e71b2500ae3e987d1247e00ac0178bd91a6618bc05d86351b56199c03d8db711ca21c458d860309360f0434c8cbb16ee36e2301c0bb1a6618d40178bd91a9a48fc6d5840d0806177c14e888b18fd0f0623f849b0d3224a203dc6031b261f443ea87350a26199c3e9840d081245f48c584d70afa1e044908d6904ca0a9c03d40bb805e00ac91f87d50fa2328434980bb1b5a248c30187351b22144c27784d3117a45ec8b68833040502ee1e0866701750f06015802f0d2634cc31786db0fae1f543e8861f0c3236941e086030e6a141c6c68b190a262dac5b28a5f187124f62898bb6817732840158693010a45ec8b68833166a080c1818231047202ec1158d6c81771b6c30f86190c06141c57c84ef0176105c218893c95f324846ae4833994200ac34987d70fa61034204840307f60a1c145868508da11f420c8c8709de180c6374693994234cc317802f005648fc3eb87d30d26367c4918741106623ac42d8203050e0a2c342847d18f520ce36d87d50fa61f4430f86190cd236d43c0859d0afa364428384ef16ce3264139885904051a4e333802b010a45f446b891b10660f043a08af909362d0c117822b064608c438d86930c8d0f06699862f005648fc155913d196608ac24d85df078120ce6998ca111ca2c6c47591bb0c5e00ac0178bd9081a100c4198ba90bbe0a7463b888b8516222a5d4c7d30fa211fc24d8929196636a45bbc04d17521e0a419cca111ca2c6c47591bb00561f5c3e9874110662be4494849b16ee330c0268281050e0a2c342847d19192dde3e987d516ee328436d802f0fae1f4430f86190f02167422d85070d0a2d9c14386e316693286699862f005600bc5ec923f0fa61f44206840908060fec6a486671a56354447588e523762c6c6a2874110662be424d8ca1009a0aac142892906e21e0c6a94d33805e18b2695d23f005600bc5ec8d490cce1f543e886030e6a34fc2898ce189de33b265fc2ad0441329602587e681771f543e980ba9933231444f84ef18ce49cc20b4c6789de134262fd21f082d04be09781e498530a9c1104bd98c6e18b2491d23f0462248c6144b79805203ca5b4d23911212d8631a8704969f49cc3254af990661f5c3ea87d115f12d361538224965f246c8be4b2396a21d845b7493d8fae1f5449e869317d6) (q (ReplayFast.packedGroup 6 0xee41904b7f8462000c0fd81f503f22dfc4ab89c9241a4d3614f809f0182311a906c4070802102c1fc920d182e003462a821f10ca217444f917b082e041c102520d8046483410f4b7f84620014310840703ea100430d840b07f207e4081810116ee3154006820d182e2dfc0a08509189a04dc289853f0066318a9a5c013080e07ec0fb840b03f2258c4e08015145e4d1c14f93490646089c1318c5b041a087c6248a5110ca0414490534983f207dc4e081f5142a001409a8a59022631329a3c1f703ea28540fd896300060304520809f188d4d162cf845b25be15229a1c005028236929a0c2eb026901860fd81f700c201944b1533f888210dc617533d88fa0154342877b08d14be626092f8a6770d941ae822ca67318ac1d783b30d0d4cde27f931188821d0420b93110c954cd6007829904314cce2c484d6a6630e0c208532f80ae075c5c480f5265b06340dcc5c103714cae225842aa65303dc09e81350ada151c36c82fd074e49ba993c35d264b18dc10b5323890a49f621b84208d730b5425c86b88aa30d6c2b2814b24fa03822a6c5510c1a1532990c35f05b2089c13541e181fe1b64991830103c20f440f3853b26414c8e36c80ff07ae44e40f393218bd6139a98fc58909a94c762b7856708594c6e29b842ea6331cf439b85310eb10bce31582f304314c5e14b829308214c562699191a322105a989c3d90bde1ccc3e25311913e23ca96fc0590936119a947d2df251e1b12987c2dd1af64b7c215530d8942119a985c7fb00414c261a3822ea60f1484269461f801a092c2048847189e085c15b861f00554c16125800d0c664a3410b8409260708b41ea835d0055187e006861f26030d84116461f80721ad430f52ff8ad2152a97ec4391ab14bee126836304594be616d80b901dd4bde277812aa5eb17a43bf87c0a5e717cc978c3d90f811d162f28744a5df17c496952ed8b9606e2975c899082d171e2e381b8a5d32e3467a52e7801a097410b52e588821052971c5670a9d4b860668020a5bf131c36252bd801a092c95e52db857208ba95ec215075e085a955c545027149ae126822ca4d317cc3e1526190022282921c439082948fe2f992daa47b0dac09a52258282008a01bc577006d486e21b8416a3fb167491151f584ae08aa8d5c7330fe923c648d88f08e8b15a43a2517f86c64b643ac872502f945ce1d5818323f544f61af8db6a2730f5c09985f103d136f62fa85f70d6136e606580c49b6f0b7c1d484109b6b13fc20b4dad849a19826d5c4d51042231a6d4ccf31842367e0fd81f91b3d369662d897b1899335e68c819b19ad367e0068d9e9b47066c60e497b83ea07e44bd4d9f849600e26cdc8c709a5365e23684189b27231c6c8c04d000136368c884d49b1314848d34d85846e0884912885c9b031b642714d7f8d021a0c1d985c98b921e8a6bdc4bf0d4a0b743624d77a38223ca6b6c829115935a62b38d678bda189a6b0c7b70e6935763bf83009aa700148a987fd2286108c01182230a2604fc19181389aa316742344d4d8dae0bfa6a4d14322a6108c38a82229a8b0c6c17d4d3f8dae0bf269bc05101ca002c4a7808f1a670ed48fd4d2b80b211a2693c36324961d6439291dc9a231cac9254cdd8ad61d5a661c56709b2152a65dc3af075249242a54cb381f2150436884e2915f0db44574ca98b7248e48ea879706fe06aa646c5ef1919328606380c50be204cc1eb805703c932361ec87330f81321e2bc836f02b531fe17480f2850308f43258281044531ee2bc81568ca319443164c778cde18b257fd2430291061e2f88186945715e43ac49cf939e2bfc0818a2a97df18cc1094beb8b3a1b54234800709c92fa635e8bd307ba1aa25e9c6bd0d592f3e2de85c309c92f3604a808f05c203c25e5c6bd0d052f26404882301622fcc090402b80564aaa0d7c02b035d0e1e01583868e8b00ac3a241938056064a313c02b0c4d10460158410965f002c0a78b2e978f147c20f4bbfa33a105a5d4c46d173711fc2334a4d949a2b8a5c9c16314dd2d5e02287e696ab2d545ab875f16a12e4644f8910971b23144884b7997ca13525bbcbbf082d2d9e125822c96cb08c410b4b5987961eca5a1c82502352ce6277894a954329f456b816117412a765068aa102ce2a72597c0e500752ca63f98844963308f41104af986fe0a1257bc529065200ca577d16323d529fe02b8b9a949b2ec40b08a8c8263012c0984a27809a4542503c809015d27fe11c91c692f70d0409a494f80162e4a4a6c257057d214636f8851040924fe8f488d2858f0b1c494492389de105a490c89f082d239e236857d08c522c691e8416911701340574877a312461a3ebcb2f0e3d1f563d38a4c8fa7148c47347d180b6167c23447afa3fa02c23a1cac3156a045c4e347318ebe2b32386c4e9082d190638787b08c471b3c2a5461f801a092c01f4409801a102230cc7a70e31184646c80848c07002c688440d84720882204c24b04290fee1878204865f462c26a42f78472080c169d1bd04410a068db88f482f30c8c18182fc80632fec3b08bae805f45b420b402b805619a4140402b881a187c311803105ee113c01786db0c3218440bc802b1b521024283854715ee2c645e3402b805e00c417b840d02f21904140860308fe187c311844f00560a7c3eb87d50fa20cbc2048dbd0fa6) (ReplayFast.packedGroup 6 0x26c06a86990bc6224210fc1f503ee00140018089199a063c2d1818d03f2272430981fb07f2323c06180c1094222143e1920c811307e40fa821f139207dc4e0820d1106057c00780050006022468a818f070227c4278859f1a750e060fa81f7031e188430d87c6811307e40fa821f139207dc4e0820d1106057c00580050006188430d8089184a063c1c089f10f8f167c284438189e2167c61a408983f207d410f89c903ee2704106888302be026c00280030702063c0c689930b66041c4ef82eb13c60f0c04483a1059e06ac41f884524b21fcc0e985fd01bd02260fc81f5043e27244ef820d001e0bac4f183c3000a07dc4e0888302be026c1fc89d7040e022442989ef0ffa12cc01187c70462090411b85e313f608b497a8a751abd264e20b889911421ff44108023021a0b441ce81ff13ae02244f785b7096606ac59480de870307e40fa821f139207dc4e0820d1106057c04d86210c360e044c989f1082e142428888990d961ff4011824106a234824c9c1fb000607d40fc821f139207dc4e0820d1106057c04d8c970182030c002840107f213a42d984ff020e13c469289df1a3a1b2c27282eb13c60f0c44281ab074a27e43bd8390910b07e40fa89c907f220fc42292590fe6074c3f485e313ee27ec352877f24d10e060fc81f5139207dc4e0800513ce0ef41cb899309d216cc27f84f10356349468e883f0d96360492c88850602074c1c085e30eb632344fd49938c42186c0fc89f1082e2284410810d060647ca441c1f903ea27240fb89c1001e00140018883031a279c0b089929107000c002800f001607e40fa89c903ee2704441818f13ea058c4c9cd15160a2aba441c1f903ee27044418993160b041c5df4b018ff6466a4c9c4070802102c0fc89df06421b34175899319e63084580835104d92c060fc89d1046e08b467b499383f2278c8cd87fb22f6264c1188aaf184e08b4698823d0652350453a8d4e955f466c8bd81fb03ee4864103846d13e70a1c049499380460814613488383f207dc4e081f5026e04d401689f1020e0bac4ef421f841a07ec0fb8003000a003c005821f1326040408184171142216c10382870126220c00a89f303f607d40fb8d911836030c0278c2508b6063a53bc1fb03ea0a7c04e80c1183529d620384010da60bf41908a518c621d2c330499380060014106800f0016220c00a821f14ee264c31081f503ee186c0fc81370a262abc1758a51020a29d420b8509113214fc8a98423185d2abe0fa81f7142a06345308c2502d227ca53bc1f703ea2854310861303f6308408a8a7713e6026c60d80c3009e30949a2818e93e707ec0fb800123364864450917b08da105c0498105050e081a4c9c1f703ea28540fc813514b2044c6104883843e101c0fa81f708164d3c9758a15145e098c10d8993044e2964089834f07860cac8cd8883109e026c02781cc93b31b3417e499383ee07d450a81fb0182290404f8c1b028225ec649421f880e07ec0fa81f7081607e46138141002a33cc09a821f142a28bc13182270182264c520421f83f207d4613814119e604d400a840703f6102c080821f15fa2abc131822701822d2c4c9c09f1939087e0fc81f5026a101c0fb840b12f60bac131818d160a2a5c0b08d14841b101c0fd81f503ee100420583f913b2087c4b78a151b4a2a5c6248101269e2abc1068c54843f27640028003080e07ec0fa81f70802102c1fc8c49043e0dc44f9818d12c64d2c6288da5182e05a400693472335087e62489d903f607dc10f896313263404080899105d6262a10fcc4913b2101c200840b07f22dfc6d2934318b62c049a4934b0646305c10f800d10ba4d1e9758c54a68727646d28c49080e07ec200840b07f207e49a18c171b3e010462a934f268e089c9a45343843631249a189d8a5d745b48bd8417020a08126d2c1fb03f208c400a8041182d00be01788a293b307e40fb89d9138127ce002800303ea07dc1b88161031a31424eccb011a0207e44f1935304360014309897b1b4a0d0c64189f319862762906c3cb13f527ce0fc89f3085a14a463149d983f607e45808d0113c6255c0fa89c916fe2764113804113e2312427f810726aa0042680cb010646340400281f903ea0c8c09a8c4d241a2c049a6824b041a305c62481410046277c3fe810725d54d3600281f903ea0c8c09a8c4d080e07ec200840b07f23154624934f12ae27249a9811913e600b44f88107040a214c42c91530fce026c9a68c46a69f040c0808b76a69b000c0fd81f5018611fc20f849b18c548360fa81f9152e044c4e84b01960231225bfc00303f607d49a64b0183f607e45bf8041182e316c31084070c360fe4008934f16024d444e8823d18e618cc9ab834b0cc21d2c9065357a6a24d4c5bf81fb03f20104008800503ea04dc01689f109fe041c9aacc7d0636277a016c6210c3600b29a9c1f903ea2724002800303ee063c4fa816318a14d465bf81fb03f2010460b8c5b00224d3c002862103ea186c08181010282313409b851326a2005458680330a1214fc63153518c4207ec30d899f13160c6c2884b0183f607e458089e3002a26429a7c0050c4207d430d81f9064604d462683290282320c36982fd063648362888c7d09fe27c25bfcc5b000a101c0fa8401081607e46248b7f064604d4626832919061b4c17e820d04ca))) (q (ReplayFast.packedGroup 6 0xf3410c913d2499266e25d86d5179e1b549118d6909c9264627884d491070a2c8c08207103a215a3efc00b22b91c0607d9212865f0cbc45441458fbe22fa02fc57d028a220c22d8701009211fc0fd81f503ee07e402191a70a26148402f808f189a03dc09b405f883618840fa862503f2001409b8c4d00161144610843900bd25de21291a309a11c0638086e3008608fc4c8470192ee220c22d81450c4207ec0fa81f70c4a010c2be805d011e0014005899b047e12844d284511afa35e4016804f0c5e069431685a3031a1b4c4bd8d8706e2360c67e85230e01266e0fd81f7028a1334310861b1106116c021808f0a12002c00289770c2607e40268ca7191e029460d8499133625ec1178c930686050465e854b0a4628024cdc40b07f20b0a4bbc88308b626a496f899b1106116c96f8499028a1b8c20583f9058a1334310840703f607dc30d80430126023c143800f0016098c28489c112ee323c6698c1d046e47ac8de8cbe92ef07ec0fc8977193a309c15684f115e2276c00a898692ef07ec4e484f112ee261c11b82ad1835272627881f703f2275c11b8a3113a627249a749d783ea010c60d8a7701362a9a4e4c1f90086274c578801714ed270626686210c3614240fd81f91a8e339c61d823709e225dc4e98017116126a6441845b028a010c4c88d57099a188420381fb03ee189430d840b03f20174047800f0016098c69a8cdb0a1230bc228823709e200b44d3c977002e274a4d2c63b0c4207ec0fb862518c6023c227800b267e00b24cdc04d1945264e3db86a893230124631488383f6010c0fa80c31105262e2788ce292c701044abc03b001a099246ec6250c4201740058459183611040164885814a323a441c5df0dc5017e02f802c907f13bc8c88c668f8f144c09b47018cca1f52371c049009a311a0d3c1fb03ea030a030c1a71ae5017e0fd81f700c2266c02f8a7287c318840fd862503f2113c020423f83f607d410fc49b0185083e655859f192d0836218803a834f167c68d4145808601340a2804f0092069c0e8c4070802102c1fc8c6f0b3e31420d3c62103f607dc312847d011e4b7c0058451005a06942cf8d73087230d20d2cd1b087230920a2ccab0b3e013c64b4117887200b206ac1f503f203e410740a589e232aa044c4070802102c1fc84f118dd00b631081fb03ea07dc30d81f900060014106800f001602244b1895712de02940818101133e262c28886fd0dfe1c0436d89a5134e0d6c2b283a50b720354016818f1346058c0d58c251a2a210c9a791e904821d2206ac1fb03ea25bc0fc895703ee258c203840108160fe409b89a1022a33cc610934f046209043308d06814b07ec0fa808912de07e44ab81f712c60834005800f000a000c203840108160fe460e8c0d19aa035408b802d014a267c66285b30abe04d40a281a7043e074466685e3031a06944d4421f83f607d44b781f912ae07dc4b181eb02be087c5578357047e0e740a48381859232520d3c84b109a475416481ad07ce05220d2c73325e905161f083e315fe06b208bc1fb03ea25bc0fb8963031e268c0b18ccc814b101c106840107f2102c0078cd5001630740018089014a08dc66c823104560a7c11f81fb03ea25bc0fc8957028a001406a8c0d03ee258c0f5802d133e16cc08b9171155e21c41ce81ff035a06a41f883bd04f9045e0fb81fb0112258c106800501aa00b44cf85b3080e10041fc840b001e33540058c1d0006029411b8cd9046208ac0fa896f03f2255c089899102be069c41f9259009a323c15c91ab1352178c1e581d2814b07ec0fa896f03f2255c08989910802101c20583f919aa25d410f8263044e03044c180a5191d03560fd81f512de07e44ab8137134204546624089841a002c00780050006101c200840b07f2022460e8cd501aa005437183810c0216b42d98b7711620e741678117043e026c0af80df1652069208bcc1d002a1004203840b07f233540fa8a97022e2b4a1c0c003000a0834007800b011203543718c1d002a1004203840b07f233540fa81f70f8e0e040c78ad3199a059410f47c780060014106800f0016022406a86e3183a0054200840708160fe466a81f503ee0e040c7821f02be3332371cc1d002a101c0fa81f7081607e450a8a2f04c61b8c113813514b2044c66246e383ee07d450a81fb01821b8c5204381841a002c0448c1d01aa00542008407001e102c1fc8cd5000a000c0fa8381152e045e131821f0c42184c0fd81f503f21f1c1138135156e331408b8ad1009a323c061804f268a33323e3c1fb03ea0304552809d191d0e06200840708160fe466a81fb03ea07dc10f809b02be323c0d380c3108a22d41c09241050e116c0494381896611ca10fc1fb03ee466c90c917b08da27cc10140d583ea07dc0fc89c1139203540af8bbf0b66083404480d503f207d44e481f71382058c0b089e713ea003c1c087c70ef6087c4fc8945035223723e3c1f903ee27040fa89c901aa05740b089e708020fe41c846e3813e323a1c0c4070802186c0fc86db09de0c8466f89df0b3a1b8c3d189f881ab07dc0448005000607d4666818f0b3e035210fc75b0ef627e41d2879481ab02240fc81f713820834310861b0a1227c42d981a723aa337c2758003000a07d4666818d06e2063c2be89c9181a002c60e81eb0b4633bc334821f013e) (q (ReplayFast.packedGroup 6 0x1d643c6c6d323b912ae34484010c360cb491687a3109a07d40fb81911a5a198c10f876903f21d84501837506f6303c0f5835b095634745fb44ab83ea100430d832d245a1e8c42681f7032234b4331821f0ed21d845718d250d4a1af45ee8d2101421d040d5c1ab1a51087e1ba837b03ea07dc0c88d250c42101c0f581f912b634a43aa821f0eca1e343988a0517fa1d042b2835b1a4212ac34486bd17f20b5466444ab853e19a460781eb08160fe469182c3058e02642f084ad24bd087e0fa81f7032234a460786210c26101c0fd81eb0802102c1fc81f917fe28245498ae9180a16b42eb87410aca34844c786d91a3e26dc1618059043e12ac68d49b78d121af44878c02931f4774690495b83ea07dc0c886d312b6212c203840b1a3247745ec8d2104ca26dc68a495b8da607d40fb8191080e102c3b2873111020d0c68c91dd17b234841328d1504722caa440c1f9140a07d40fb819106022e5c07b811319e121360fa81f7032234b41968663053e19a44ad81f503ee0644696829f0cd2213469487a71a46263c64b888122a127ae0fa81f70322348c60781eb03f22ec453789eb177216b43a085651a42243c35e8bb4909b07d40fb81911a5a48b4200861b0f4621343af86d3080e102c8ee8bd9109634841328d151a3208e4584484d88160fe40d580991099256e538914d12b5263e14f8669144d256e13f895b00ce263a440c04310a31284235432d8c26102c1fc87c1065a213615e884b880e1004369834305f627dc5ec8320865b184c1fc87c10802186c4fb87a30c260fe43e181f503ee064415c8d191a5a19a431084070802186c20586d313ee15846928d1f23ba2f6469087591a2a0994283823909de2c9c4288b2483571c3c0fa81f7032234b4200861b08160fe40fc87a50cc648b43d181ab06f61d845018ae30bc6074c426884f110225443da8689057e086c1a18b95069e0cb20d5c1f503ee06446928ac514d22ec41e585e30b721e3c0e9884b23aa06ac0338069167e2e8433d913d8da618b2598c2d50d6d243e16a84b9121d26de11c8b30936b15948fc49b38f4e1c7a4cccc51132f015423e8468931f11f4628495b850e07ec0fb809318a201ac0338a628cc707d40fb81911a5a07ec200861b0cc6265c3d186cd0802186c0fa81f7032234b40fd8663132e2664310840708160fe44ad934705fe347c0038ccd08d219f428484f112fd256e18184010c3607d40fb81911a5a07ec33189970f462664334831b166a3452331c1f503ee064469681fb080207e44b4895b132a26dc3b089b5131e198c90889b2931f07e40fd895b03ee25a40fa8191227a263a4ccc28703ea07dc0c881fb268a3454145899918a14d1e07f92490cc613929a2c4010c3607d40fb81911a5a07ec4cb87a313771b345ec499988fa024a4cbc9970eca1d7c4cc4997932e1da44dd41a58c4218940d2934388a200b297ac05903f607d492cc29f018149461308214a49b00e4612524188823482398c7310eca1d8457247318e622b12909c0c7192d48460818ccca27b04046664b5983ee07d40fc89bd0ab2159450e87ad14451fa691887f722790df62f18b58838f071c25c82d511260fc40cf81a30fde49b43f481bd0291071e16a81c686ab0b542b2835b074a0d540e3c1c7038a07041f887ef24da0df21aac3a50b7212e416a856506b6224c30481c3037e1fdc3f4819b06a948360fa8ac503ee0f2c1e180dd23e62e2a8d5d26d0fde158c8ae4da58c4207d41ab835315362acc37e88ae94e7188420381f512a6251c3d8870f0eaa1b6c37a91aa8f5b1884309840707f21c9c3ab8a730ea91e568f980dc87030d5c168801507e20e043f78da48d7307d40fb816123e603740fd897309720e5c310840703d617743ab924b1a0e2b8c3c2863b0db636ec3ca8943128a491446d87ad0d7147ce3108613080e0fe4394875714e6492a8d5c79515c5457600b84b7227b05346d2c19b01c50e0600a82d1070205326b4c01308ad158607f83010e6615826afc6fd150935560fa81f702da059c3b28a249a6707ec0fa896d05aa2b1a5c9c1f503ee2b240b18a6c951b07d40fb8b92951707ec0fa896d097212b456386a1157d26fe0fa81f703f226fc0b189c686fb1fa40cd814886ef07ec0f581f703f229a45468a8b12d22714544837706fa1f2c1ad8d1d85aa12e444a890b0d6d2b86545816115c1341e0b085b915c5272e0fa81f703f2272c0b089c49a031fcc3f54cf782260d3c8e681d499ab07d40fb87690ec22932669c1f503ee1d7c5c9cb93159531561a186d30f6e1cdc116862d06da18d41a186d30f6e1cdc8ec856b0eb2193c3164c1986ba0d2a26fc0070b3a354426f85c3181b4c743134107820e10625bfc42b085e10c42899314969713bc60c4b298b8234ca582c7e509a92bfe1458202956f01346aa4aaf886e460a552c1ef03e601240374a7786ce29d62b9815a906f0aac333869c84eb07bc0f981ed04ea09cc0b88837015529ce8ff87c094b303bc92880f094830da437e87589463012c00049fb809e00024fcc42d097a10ba4fbc6c702f927d63678788805f00bc20f47af8f5e0a12460d3330b1223024f9c469097611aa4f7c6c90f361e1a4f3c8df10a5278e25f86c493bf0014001921093af105c44e918b1321274e2778cf49393199c31449c1863626a6366870a934b) (ReplayFast.packedGroup 6 0x40c5d5850b0db231da1cec5b90f96057c0fd899503f227a40fa8ac50062188420381eb03ee0d5425c878f0eb2483431d8b031212242c92287ef112a22341a78b070ac222bc8f98b9f01ba158c2f188d48403100430d87a30cf246820d0c8b508e5057e01881f5158a057c0fd899503f227a420384010c36102c1f383e9074206841ce819d074a2cfc5be8bb10ce62eb43788013002a005c1008b07173e1b6c10487a304da1b5c32846f183f6265425c81f913d21884071927f0fde157c2b2890917561e3c35d863b1481080659f8b7d03f626540fc89e9080e102c0098015002e2c1c5cf87e70412216413682010ca21bc46a549998f3212cc5b4412385aa12e4091498f83ee07ec4b48a6900620b3c16a8a3b0ce6256a486c61307f206243e048cb8ce2334a464c4b9121a2c0a459c4b300d2219e4488791916611ca06cc1f503ee00c44f789890a02058c0e980dd0baa1f240fd896d0b5a26fc36d81eb0dea1bdc5608aad0abe040c1a980d88a0300c44c489bf13de1b6c0fd81f503d607dc4b08a1303a6175c06e87c90f221bd437b8a67149e169c2af8353020a036667785890a02265c46588c9189248c444880d902991e460fa81f714260f2c2eb81fb12c226fc310840703f22a3466985ab0f2224ec4a18949248a1ec43d9870f0d121d5c31d8b0314d619543298867145926264f786db0062188420381fb03ea07dc0fc816702da25744de81d301ba1da42ea83bf131228941cc87931276250c4a492450f621ecc38786890eae18ec5818a210caa194c4338a0a931307d40fc81f7137a1bd437b8a1b142226060828cee92b707d40fb8a8902c22b7a426c1f503ee00c430983f90f82037431084070eae272c0fd81f90d7a1954329804112a2213400a801b134525460fa81f71466058454d488183122202446c01506ae038c0d0889491031884203875703f626540fc89e90d7a19543298b0710cf010400a884d988a310c3d38c3a83a7184c1fc81d28f1f00c43c78bae909700c40fa81f714991ed61df87b08f53460440d919a8f1f07d40fb8ae08ac300c40fa81f717162ad40b18a56806307d40fb8191006226620d5c05508d100c60d580310ac211a423180030dae1e2442586210c26101c0fd862508160fe40fc923f0f8a031c24c8bd9045609b4331c44f0075158601886d709571e1c3c4837b8cee32da137c6d70f1106ae0fa81f70322346401889ef1a4a09bc69084ab06f611b420c8899113e454c8a189c91a4606ac235847f093249f468d41ab83f607e4001845d03560884118823d24990dee234846308fe0dec20b8899113e454c4e484211a46126468d437b800607ec0fc8431088200ec612426f809207d40fb81911a3200c44f78d2503f6102c1fc826f050e0dec69182bf054e272444f84ab083201ac036895e895713fc666437b8c5e1af48ee86830d0211b43b8837b0d5109be0fa81f7032200c43178d1913de102c1fc826f08da0cb469186bd06f62f4c235805905790dee68c8621080e102c1fc84a1192e0af435582a50f6e1d5432e865b046210c44338220865b199c59d426f83ea07dc0c880311a32102c1fc8d2b192e0af40638d230cce087e4728871156d031e31780c6835707ec0fa829f054a484a063c6bd23ba0dd43b8867e806348b40fa81f7032206ac063832d1a5a188430984070802186c1fc87a31a4a087c69487c10eaa0dd4690874100622ff210fc32d0e1e07d40fb81911a4a100430d87a3018e34b40d58689181e1884203840b043e0dec33186ab05961af46908759095609bc369884b17b218b468c82651a2a19bc44644ab83ea07ac0fc8ac513d22ec45d98baf0796178c3c787b506b6479a1bdc1f503ee06446928621080e100430d840b07f21b4c425856117b2477468c8d1f1a2a348413282390a0e13bc590421f83ea07dc0c8840708161b4c4258bd923ba346468a8d2104ca08e457940c78802186c91687a3018d074e4fb87c0818f07d40fb81911a5a0cb40d5861303f60fe40e986630f82031c4c087651311074e19681ab03ea07dc0c88d2d0c260fe40e987c1018e1b4c5ec8d150cd24774690884b13fe3462063c1f503ee06440638c97054a087a063c1f503f6128406341d38d1212ac0fa81f7032234946078621080e1ea40e9875906eb1af435541d3859607d40f581f911020dec1ba876514122ba460285d7013e21340e94881859607d40f581f9159a27b45de8bbb0bae027c1e381d30f1e21361ad91cc895707d40fb81911a4a188420387a50ed217543af8b5515960f2404f81d3109e25443da870f0eaa27aa196c1ab03ea07dc0c88d2d0c26100430d83f90f86198c91687a3065a12ac5aa87690f511eae368853d09cd1ea65aa876516f512ae2558d22865b07d40fb81911a460cb469487a716e212ae15592f5192d0cb60fa81f7032234940fa81f70322348c369832d16e22b94153888106863462196c1f503ee0644691832d05562c8a196c1f503ee064469187a90f56303c0f581f9065a2d5456289e917620b2c153878f19ee34641a18b8a865b07d40fb81911a461d845b782a7043f212c68c41ab83ea07dc0c88d2d0802186c20583f9065a198c91687a3109a087c3b484ab1a460b0c3d38099035512ae200861b065a48b43d1884d03ea07dc0c88d2d0cc6087c3b487610c42101c2558bfb0eaa))))) (q (q (q (ReplayFast.packedGroup 6 0x2924353923f0f861b3c25541d5829207dc1c08a8110960d542d88a8503ea00c42da8aa10bf229a41cc87cb0352287c1de81f9138a07ec4b481eb19ee29748f9878f06b61fac1f887f3109e03840ea8013002e045453c8a87084e2e9a1c0c1f70292212c1aa85b1150a07d401885b5154217e453483990f9606a450f83bd03f227140fd896903d6028467b8a5d23e61e3c1ad87eb0fe622ec0708013002e29e45d3841b09110dde0fb814914d20dfc018435583ee0524534884b07321f2c0d481f5143e0ef40fc89c503f625a401881eb06aa1d8406e8161150202842f08cf7136a29748f9878e82c31d6c30983f903ea07dc018884b029229a43b080dd0f821f0c3448621080e05844fb83770eb21c848ee435583ee052453483990f9606a40fa8a1f077a07e44e280310c42101c0f58797127625144a38949112a0d3c1ad835314ba1e3c52a91f301ba178c3d888db0e1e157c6af8754835307dc0a48a6903ea287c1de81f9138a07ec4b480310c4207ac3038601096612e42568aa112b62a0433a867110960e8c0b08797128e22541ab834f06b628cc52e878f0caa45fa0b0c0310c2607d40fb83f90eb61d840afc0dd0d421f0a0a4c031029206a40b0837902bd05860fd81f5006205240b0897303ee1f3c3e5895b15c619c43398ad7012601a460441a983f607d4018814902c225cc30981f707f20b3c16582d5153a2aa44ad867303521a8c148c7c30f8a071e3678786835307ec0fa8031029205844b982d512b607dc1678a9d0cea2b5c03486731a0e212c33789cb080e10043c287310aae322c4a282990352308c3168ab30d9a0c820afc1f5006205240b08397139607ac0fb84010c36057c2fd85ff0ab2157c2b2856315ba2b6c3c78ad30f5a369406e889514e61d6c66a86f50f45057e0fa8031029205844e581f702be0d3c1ad835315721e3c55991f301ba068c4258d070f0a33542ab8945127625240e385db15ba1cac42686b912b5071e0fd81f5006205240b0897303d6236c25c87b112b61c3c42641a38c42100430d85dd0dee27d43d1415f83f607d4018814902c225cc1cb89cb0c4207ac0fb86250fd622548fb83f110f222d4922894723aa49b48d58ad303460e040af81c71126341c2db819f15420534338801312b6116431d8122838f00c40a4816103ea2a6c56981fb12e60e5c312840b0bf2071c35b895b0cae1b14148884b0f2e1cc435086a310822b62148c1fb03ea00c40a4816112e60e5c4e581f70ce62a740338291269e103a0e3c5f9013207d4018814902c207ec4b9861303ee18941fc8689090e2b64253842715ba176c06e87c30f8a1b3c3c3837b15ae01a4239415f83d605241cb91f7034622544a387eb248a1fcc0fd81f5006205844b9861303ee0fe40af80df0bf2019c0348a9d154219f433a884b12b61e5c598875b0e621a243e141a383f607d4018814902c225cc1cb81f7096612e4550895b0ce219d44258a9d00ce32a20a4d22d0291057e3f588930fe6068c06f414983f227a425a878f0aca1f341f6815f03f626540fa8ac5006207ac0fb84010c3605245d6835505aa12e40e38bb10796070c0df83c707861e8c06e855116a215843b88013002a005c5838b9f0ca24c820a4c1f5158a00c430981f70c4a102c1fc814907960f1c06e8b510d461b14100c7c30f8a068636791dc829307e44f484b50f1e15943e683ed0292057c0fd899503d607dc312840b0a0e18ec3628201112a06844a38b3f00ce31f40498671109616e43cc420183f227a425a878f0aca1f340a4815f03f626540fa8ac5006207ac0fb82cf05962cfc5a882010cea1a8c4258ba101ba16e43cc84b30bc62da2283c7cd11f61d245d8892d0ce622541678b3e896b0fb40a4815f03f626540fc89e90062188420381eb241a12d460987590c76048c5d688d10ca62c1c0208015187d12d6018920d07da05240af81fb132a07e44f481f5158a07ac0fb863513de243406e87c9096a2eb416a81c7112a17fc2af894717561e6437a8bb0896b07d40fb80310c6a27bc486888101b90fb60a4815f03f626540fc89e903ea2b1401881eb03ee0fb41a7835b06a615843c78b7d23e603742f184b50dee1bf44258bab0b72157c0818799039e2514033806911b62cfc55084b90cea2eb225ac1f913d20d6c3c7834f0ac21884693414983f227a431086db02920d3c1ad85611a4e1e3a0a4c61b0db607e44f486210292040c285439d8daa18b20a4c1fb132a12d459f82cf02be07e44f4803103d6052430285ff0aca103c3c781a9241a0fc20a4c4010c361b6c1ce8bb10f4607ec4ca84b5167e019c16781f913d218843128815173e052430085b324fe2eac0098015160e116428386d50ca105260fd899503f227a425a8b3f102a2e7c03382cf0db6057c0fa8ac5006218840f5840f1156210c0d4801505922c1c0a488af037e1e3c3e683f0873b0e7436e878e8dbf188430d8510873b1b6c0fd8995096a2cfc167839d175a1f2c0af81f913d200c4310840703d61d6490688d10ca62c1c5cf835723560fc236ec6db0c42186c36e850b8a222eaa25ac6db03f6265431084070802080442581a105a20b545838bad11a21e3c36f923316f90686100884b0b7207ec4ca839d175a19d45d084b300d206840fd89950402212c1ce8bad0cea2e840af81f913d2188430d8845096a) (q (ReplayFast.packedGroup 6 0xc4310840703f607dc0d1850102d21d640a48073137e25840a381a9097212dc535865314c106a60fd81f712c228b400a82d1035203820a3c1fb03ee2584516801505a20d5c0fa8a13080e18843ac863b03d6100404c81bd0142070c53281d514d61f3c58181231212242c936886b028e09140fe83090642293a0eac61303f618940fc86530d7a01042538c21038b151421641a983f607dc4b08a2d002a0b440fa8a130bae101c31087590c7607ac30d81f90fde1fdc48486bb14d6194c0208a61180e158c30485a70a22299a039c4070c42034c28087590c7605a4387803103f607d40fb840103f205b44ae89bd0352282c1ab82d1002a01cc51086530d7a010450a8c3b187e158c25b81c510d2091412181fd03aa038440982c9029a0c3c1908a1083ab086c0fa81f708160fe404c82ad058a283a0e2c1f703f607d44ae84b703f226f42b186130c4a1fbc44380e10886026420d8485094e2862039c1f503f207dc01880d302da26f40fd895d002a0b441ab816f03d61f3c25c8b0311fe242448589490fde21ac0718245235a45c440e880500e62d6406e87690f6901ce936835711b605342d485a7230207fc03941498062034c0d184070c4214043ac863b029222bc0e281fb03ea07ac0fb89bf12c2284c5358a6102d6175c3e784b91606158c48488db0b52169c8cf41c5880e188406985010eb218ec01881fb03ea07ac0fb81f902de05b44ae89bd144228543e784b91606158c9228001114206a446a85a924a906a6069803103ea07dc2ea85d101ba1eb450e41a383ea07dc5c9816d144505a60698621080e14043aa414981a6188420381f7029229b428088d08293034c0188621080e07d40fb816d1446262446840d38062188420381fb03ee0524534896902d20b3c16882d5147628cc4ad866f01a61e3c468865502c306243ab40d3829205a401881f714d207ec4b482d512b6034c4c7884b059e28ec33a8a7d0b6a12cc33783eb07de07d450f81f9138a07ac2b281610296044c0e08a5d11b62514476838114a905860a48169131e212c0fb81fb12d20b3c51d803114d20b544ad867514fa16d425983e907de07d450f81eb105a0b2491c88d30f2e17840b08a8081af06f40e2925d0295034e0fb81fb12d20b4451982cb14920b3c51d81f9138a101c312840b0026005c06b80d314f2195c136826b0d8a0a6415c8c4682d307d40fb8149143e07e44e281fb12d229a401884070802102c0ea837d013206f404f80a114922a041cb816907ce0e541c98a3b14aa068c3c785650352052c0098015002e28cc53c820904da0c843668650835307dc0a481d506fa02640fa8a1f03f625a404f8a4901422a041cb8a6902d20e4c52a81a30f1e00c41ca8a3b0ce6256c06e840f038a06a41de882b1062252492284890d7618fc4a8416983ea07dc018814903aa0df404c8a1f03f625a404f8a4901422a041cb80dd0f92103c0e281bd14d20ef40fc89c50c42101c0f5816907761e3c1aa8889192a252416487b102961c3c2af87550dea2a121ddc56506b60eea1cbc40b07f21a9c1614169881e07dc0a481f5143e07ec4b4837d013e292401881c5013207545348169077a07e44e2840703d6102c0098015002e28cc53c87e7072e1e3c3e6835b111232544a491e9078a12241f880dc891307dc20583f90f621ecc389868914ba089c162440f83ee05240fa8a1f0062075453481690802186c207437d83aa07dc0a48a69006207d450f81690802186c1be840f8eb61e8c31a890d01ba1d9c8b4437d83ee0524534803106e607e40fb8149138a07540fd896906fa0054519801714f20e5c3c7835b0f9a29a401881f5143e05a43f38013077a101c0f5840b111232544a491e9078a09bc1f8c7710ca20fb65ec826c878b07e40fb8149138a28cc53c83970f1e0d6c2b288f314d207d450f83bd0062100430d87a30db618d4486874901ba178c3d98c390c910e5e0fc81f70292271431088af13de1bdc37a8a5513022a121bec1d5035207dc0a48a6903ea287c1de81fb12d2188420381eb01c21fbc1be83970f1e1d541aa85dd13de295460a839307e10e5e0fb81fb029225a40d480e10fde075453481f5143e0ef40fc89c503d61f341ad855107e2044c1ca839314ba28ec52a867907030bbc316437d83ee07ec0a489690352038440789490fde29a40fa8a1f077a07e44e280310e1e0df43c78551022604540e08a5d150e1ec439980dc86fb07540fb814914d207d450f83bd03d60d541be83f1072a0e4c51d8a550cf2068c390862c86fb07dc0a48a69006207d43e787c9182a256c06e877106ef19ac316435583f207dc0a489c5069e0d4c52e8a5523e6068a0eac1a903ee0524534803103ea287c0b483bd03f625a442583550bf216d41bb81d501ba0df41cb80e1101e0e044a48640872f07e40fb89c503f625a400b921887030ddc0fb814914d2212c1cc87cb03ea287c1de81f9138a188420381eb10221fbc91c83f10f260d6c36d87550f1d0df60ea878503ea07dc018835506ee052442585b1150a287c0fd89690c42184c312861b013206f40508d1315020df425380d50a110df60a481f703ea287c0fd896901422a0404f8a490062075406e8377035229a434486a506fa0f144ad41d583ee07d4018884b06aa16d45508149143e07ec4b4861307f20e0454081d5013e) (ReplayFast.packedGroup 6 0x486206bc0d3006207d40fb8a1303f625844df80c702d61f9c00b8015010618d44f7890d01ba0f2c2eb86db00e60d6c2b287cd03d6035c06c892b125a236c44a84b30972298c53586750ce20e8a06cc8f306b615943e681eb0e92192461c890e81af07dc0fd89610062034c4df80c7002e298400a8a2d03ea284c041863513de243406e83cb0bae01cc2b287cd03d60b5416580db14d628fc447865724ea06a2063c1f503ee00c4041863513de243406e80d31426175c0fd89610db601cc4df835b0aca1f340f580d701b229ac06383e9059e28dc33a867314c6266454640c783ee07ac4df81fb12c207d450985d701b229ac1e581610966031c4658a6281b30b5425c816081af00c406985a90b4e10644fd88a0810700c406980d70106058c0fb85a70dbe299a06bc1fb03ee034c018808302c6258406c8a6b09720b542eb816b00e626fc1ad85650f9a07ac0b4890f1192223c3048a2d0c7649d43fb815f01ae06a451f868f22d1035e06b80e08353034c0188073137e0d6c203840b002609ac990821b0ac2044c195415f80e600c406989bf0aca07ec0fb808302c6258406c8a6b09721f342eb81eb0c121fdc464863b06b605a451682d503860f1c1e180e1147e1584009932081b307ec0fb80d30062020c0b189610bae01cc4df835b0aca1f3430981f503d60fe40e3815f145a036430488db0fee25140ea8a37059e06fc531867103522a341d1875b0ebe224c06e83c70f861a8c51f41d5838e07dc20384010ce62a344769233149d06fe0fd81f712c2188431282cf00d6038c009801714c2195c22c41a9838e07dc33a867107461e5c54640d981a600c4041816303ee057c51681fb12c201cc4df835b0f9a07d425984ad096e298c5328a610cea195c51b80d9059e03741e581a9018d057e01880d302c6071c0fd81f712c2175c03989bf06b615943e6861303ea07ac1fc8169096612b45318a650ce22a340df875b0ebe057a0dfc16303ee07ec4b081eb137e175c0e381690966298c3388a8d0cea0e8c00a82d1018e1e5c0df89410592052a0e3c1f70b5616a4546867114c505a600a82d102c3035c0a4c6090fee0382063c1fb03ee25840f586010966298c33a867107462a3444a89470f2d020e039803101a626fc1ad862103f607d40fb861b12da284c0638a95002a05840ea84b309722af45638675153a0e840338083029105860fa80c7152a07ec4b6807301a600c430983f902c212cc25c8a8b157a2b1c3e287c30ce2071a0b0c9bf03ea07ec4b6801505a207dc50985ad06b615943e681eb0802186c3f48947121618242c385d30aae2afc54687a30ee2058456391dd01b1058631f8b02818f07d40fd896d006207dc312840b018e34cc16782cb153a2a8c33a8abd096607540b086a30d89031e06981f503ee284c2d681fb12da01cc01889bf06b615943e681eb018e03742ea81a3157605a40d481d5096612e42568abd158e2afc33a86711af62a745468aa307421e5c1e492ba83ab00c406981f503ee03740d485d5142616b403989bf0aca1f340f584010c36236c4a28557151a09bc3d141a98802186c3ad87a319a505a60fa81fb12da07ac31d865702d1068e00b84b7028f1fa430440c781a607d40fb8a130b5a07ec4b68073006226fc1ad85650f9a07ac06381470c7605840b4c8c9158d058630983f90d7a08020a3c1f503ee284c0fd896d0c4207ac312840b028e2b1c36280d90d122a2c3518abf111e182455188b90fee48c43f480a3091a4574009841b08ae2aea0a3c613080e07ac20583f90972243c30486890fd21f143e180130d9e0fb2063c1f50062034c4df80730c26101c20583f90bfa174c2e88abf1586031c06c8ac7028e1f143e1872d0e661e1c5ec837b04ca34ac1cb822e828f07d40fb8a1303f625b41ad85650c42189434484991662242448591ab0fd235a455d40d98c4a102c35086c4818f07d42e88ac30bfa184c1fc863b018e1aec56386bd0f8a1cb48ee40c78c7607d42e98abf0b0e07dc50985ad137e0d6c2b286130802186c1fc8901120648e48f485570e8e2a3438787a306f648fc06387c480e7034c0188621080e07ec0fa81eb03ee07e403981630b5a059c4b689c7159205a406c88af0eb2234455d863b028e2b1c69985630f9e2c0c48491ab11b60d3c2ea87950ac103660b480d3006201cc0b181f502ce2b242d681f70c4a102c36d863513de243406c80dd151a175466983a50f3224ec4a4816107ca34cc3d986550d121b120b0c6db00e600c4069816702c607d456480d9151a0e942d687991286491449d894903ee18d44f7890d01ba334c2ea816903f625b4310840702c20f8c3d8870f0eae18ec32a81470d762b1a0b0c6db00e600c4069816702c607d456480d9151a0e942d68799128a05a431a81f503f2271c0fd896d0c42101c8d58abb0cb205820b4c0d3006201cc0b181f502ce2b240fc89c703f625b42d681f7152a00540b486db0c6a27bc48680d901ba2a3466983a50f322504164881715821bf4556810119dd05a601880d300e6059c0fc81f502c6271c0fd896d002a0b445648621080e07dc3aa8759028e05a4071806700d22a7455e867d23ba2a3439087250e461b3c39887430276344a0b4c1f503f625b431081f9138e005430d88130592205c0a4c5111581051e25c84b7158e194c55d407381a6))) (q (ReplayFast.packedGroup 6 0x3a61f1848901d218ac02a85d305fa47b425a85010bb512d619f80550ba6161c25a85db88863d722e9c0ff19563d742b2c4990ac310ac217846707e31d1423540e98c5603a42b082fd23da0cd419f83f10b0e0e142808cab0ac90fc625a83f08b6713fc7864587872211f42ea456181fe0fc678684ff1ed903a6315858705fa47b41918335067e16cc0748b630a0215820c1c04f1e6503a62e981ab0baa0e442cf81831ee219a402a88eb07e246dc11182370822378c00580e9011d17561ff83a9075601ca2e9c46d083226bc44c88a12286000413d822480e701542338073012516ce7a184b50a023cb40278f4d0b6319a48b4458781f603fc2b0cf3313f6228420b862f086e3da21f1c3e507c6015431584b30ac20bf48f68335067e161c2d6c66908863d9a2c3c7b7070a161c24c89930d620b7415e4587994e159620882950d824cf22b0c0fb0bbe265c24c857d1e6213544fd88c687c703641f28055078a1484259866907c62d8c31785df1e323c8c23f855f809e157621b8b828ab311fc2ef45578c5e3d7a285c46708d611b42be812a877b119c1de846a8a0f231c98f44898c5612247a880ff05fa12d4797804f22d219a47ad85018b3a265a25ac0550c56167c47789f309ce127489c852d035d12267ab805509de12247ad866909674634255c9af091b15f41f744899eae13bc06c8f1d16c63cbc20784579e9e110e24c85de881f14844fd8d9a87e345a44d7805f07df11b423443ed89fe0c3c8be88eb135e207442d846d07d7043c9028199050e02521f4c46d07cf10c490c43e589de13c478943e39e563e0c1e5c521079313bc1e2c4d3117e22f48a9916d077f10645d48424877b15f423692f687770a9c8a341f383e226d2091c1f3024509d6027827487470f349984399809a1eba1cbc6690d3106be02981ae82b31f340ac43959b3e187a1c9c6391349073e1d281ce81bf0b5406f438186be4c9a1bec639138109a636c855c84cf09a4202826685e70014179437b81f2453a1b7c5e519850d5e07b897a86ab18cc6d6432b8d9e4762167c6cf1ac10b263668d44858b0db446840d981ee0362063c637018d00c61e98030852315c4520423f80b208fa137c637266909166cf930484870dbc51542098ad63442100c4cb18fd075607f8d8083a70dbc63d41c78db249ba0dfc6d9249106a627781a3a522147c672416f8882105a0b6c4c101dd05ae35e865c82d30d040b4933b02c105a61a080f702c20c040b2c3a70641058607b82fc82bf16bc23940df8972037c3f88b30828f13cc8c640e1856208ba06ec5290845036e1a4822e81b31b4c1a282fc81af1b3438440d385ae0af2063c00f05320852041c2d907aa089c15e4073898203c45ce80ee80631dfc2f487c2802f184c0fa81f707f200c4069808302ce05b400b80dd01b6031c2fc85fd0ba628640398a2507321e5c4a19245052207dc0fd81f512ba1a243508b31144101ce0fa81f70062005c06e80d3010605b40b380db018e17f42fc807303f226f41ad81fb12ba1f340f580d70ee20dec3168a170cf22a740358473116e0de406c40d78802186c06b40db8802186c3ad8d5501af074c3d140c78062020c1bc81f503ee00c400b80dd00e6034c041816703f205b44de856503f625743e6861307f2035c48580db153a0e5416780c70c0216ac2d48a25142e19c451086b70d120dec3e140c7928e07d40f581f70c121e5c0638a2481b707dc0fd81f512ba07ac06d8609096612e450b86751441036e0fa81f701b5035e039803101a6020c0b381f503f207dc0b689bd06b607ec4ae87cd03d6036454e80d701b716ac2d48a250cfa285a06bc03103ee07d4069808302da07ac03987cd02ce07ec4ae81f9137a0d6c06c8a9d002e03742b2861307f2035c51286730cf228844878689196e1f0a06cc395059e225206bc0730062034c041816703ea07e40fb816d137a0d6c2b281fb12ba1f340f583990f2e22544a282d5059e236c5108a9d096619d450b401780e600c4069808302ce07d40fc81f702da26f41ad856503f625743e681eb0ed217541df8017144a16ac1cc8797128a251c46d8895096612e41678a17144219d454e401781060efc06985d50ed201cc018816703ea07e40fb816d137a0d6c0fd895d0f9a18840f58625002e16a450b86710cfa288454e82d5072a048c44a863b0c7a254c50a87b30f621a44388844f1432109c50e40178062034c041816702da031c1df85d50ed201cc0fa81f903ee26f42b2816f0f9a07ac00b8a15111e252446687b30f621c3c3888a1d01ae13342c540d783ea07dc31086130a8e109c50c869722d1031e0fb81fb03ea257425984b9142e19c4510401781060efc06985d50ed21e94039803102ce07d40fc81f702da26f41ad856503f625743e686210c2607ac2008017096e223c304894924621ec40a5870f0e22044450e854b0db21e249a3408380e61f34069803103f607d40f581f7137e15941ad80830db618d44f780c702c616b44b6890d01ba175406c8017096e068c06b88db07d20b3c4a28799153a19cc54640d981a607d40fb8031010618d44f780c702c6243406e85d503f625b42d68073137e15943e681eb1166034c01880c702ca486206bc1f503f625b40f58ac71a6612e40a340c78062034c4df81fb03ea07dc4b08a1302d6031c00b80d70b52) (q (ReplayFast.packedGroup 6 0x1fbe1b081568faf138c3eb84e68b0f16742cf85868fd7125435f86ac8fd30b6c07847d78b7614423d9c29f04511d8614d82950821193621c8de4878b03fc326416981d20f140b487b31eda3c343b087b5995601542b286671ed51ece3d98055088612cc3338f7a8f670f14317844308fa177c4cb857d193218a43da830f0f6626423dac6671e211ece45e917b11b2081410386eb04620a1c3c5822b1af61a120b4c1691eba18bc2ef8f690f5f11fc37a47939b1a105a0b4c1691ec63c4c3178f75132e10dc2be89d682d303a41e280550c5e265c2be81691e163d7c1878769932222f4388d17b22da236410284170c861ba20b4c62b07c605a47818f23132210dc8c846fd8f6e1cda326c34305f90f161e286fd00aa19347a146fd993a01542b28744878b3d0c1e28f4700aa3d2478386670c7f18a444f863e878b3d0c02a86fd1e820f8c78d83c51e961c443348f4c878b0f147a047118c560d243db832b045a1cdc29a864f06da1d620b0c34102c11bf602a864d9e9218a444f8f070c7f17740a345fb8c9a1ce2074c0e90c7e17f42fd84570dfa1da438884ff1ef619943c947118a021c423b4c4e90ed23dec8be891b03aa144c29e853f1f023c9c19489b30f2714047c1476989d213fc788917d12360754289853d0a7e3c5478183291366140478b46fd8bf6140437e871109fe3dec3328f828e233c443328f168dfb140427486fd1ef63e0c8be8629123647040ea8f6300aa155c2898425084611fc21c846b08ce37a42c7859508ee1b7c3138f270a5a1c4419489b28dfb13a427f8f110c5223ac8e091b703aa144c31785df08fe10947af8699854e10322fec5fd1e9119c607f82fc8c7f19c407487690f661bf43c980550c7e26bc2368d510fa22394438862f0f6a1a643d747b58d323de231fc055196a18fa3c9c7930f6714043d8c6670cd23dfa3c9c0550f26239431489af10e2227c23684170fa235443d88f310f5a3d9a3d8c62f086e3de43d7cf350f5b0dfc8a0479586e206fa3c9cf610c52227c20b84370c5e3dca37ec055194616cc37e8f4f0c7f18a44d7889f0c7d1da602a867101d232743a28629113e1da420c863f88da06ac233858f0b2a123c313852b0c7d1e3e21c84168ed33d0431491c10bfd195e218865708591d9e28f8cec8ec30c3c8be862911d623a444f885b0dd2105c3b483fa8ebf111c299842c8ce303a4338875f0ece3dac7b6866722fa18a447588e9113e216c20b87610dd208143b4c6430c5e3da23b3c05501d212cc333862f0ce63dca3b0c30f1e191d7e7a187450bf117762be85dc8e8b199c7a346fd8c52227c3178417086e3d4a338cf5100aa16cc25945db8b76170c23445b38cce3d522d6c239082512d6191816088270ca4111929916d903a625a80e90886104a2abccb909fe323a22bc45707ca3db222bc4ef0b65104e7b184ff1e1503a602a84b5082603a431584570bb6144c37e84431ec61d142ab8f1f01f21b7c2738de10b5a08dc33845578a260ca42ab85ad04d1155e47591b7044608e42ab474580aa3d742918f1f09661d1426a87498afa265a3a2c8bf117a450c8bd80f7173a378411b91eb04e608822edc4570bb61d144cb85ad8b3a16b23a2c05511d626bc23684670fa212644fd8f308dfb110c7b245db80aa1d142ed80550e921bf47b147498e9201543af8761173a1d9c6f082372622155a3b3c49908d610ac2be8431107d1d8626988bd22da10642368467093203dc78f475f89a622fc4639143000209ec8e84749a2fa26bc8c5846d09a215f40d547459eca3dbc37ec49908d6119c2be846d0252134225ac41301d212d437e85fa8e6318bc7ba46fd87ca13a431587110dfa3db439885130a52138c07c8f268e633db4315862f1eea08e421b8af700663c9c19180f905f91bf61f2871109d213fc37e85130a521cc23a1c80111e91cc631587308dfb13fc388862f0bbe11fc21288a311ae1bf478747319e1a138c07c8f028e5704fc01147138a5e138a388cf8109fe3c52384c57d234d1bde21286a788fe45ac23544b58d4e1bdc317805508fa177c23f86f1087210dc6f28f771ed235447bc86df1e4614a433484b48dfb08e421b92a68def18bc23e85df0d6e11fc28f8f770deb10dc378d21d082d1b7e07c8b9c8dbb10e435dc41713ca108a35cc00b22cd1ade02a81ab08ce15f423f89768d4f3d647ab862f1ea610dc20b889d11d233d41878f08878b147c1e2441381d23d2420984431e8112c6314889f0cae18fa209c5fd1e9618bc7a287411e7e1a242094473886e06a2209c62f1e8a10dc2ff88a322da235c46c84130c961914372823b09621adc2da91cf08e51a962ce8d51133611aa25ac3290c5223ac3eb91c1236e1e9421284b523a10efe8e0889f077d17ee2fd8f568d3308e433cc679238d1a462dd86268ce708e4339867904e609ec931467991d645a442d8271040519ce11c840d238e219442e87e722f609dc101467191d6196642d83fb1e15195e2898cec8c83217c269463f9a12105a287c44b0859143628786150a1918f610286e10c95187e8de82048c0f2bd420b46058a422aba300c239086e2dda2ffc62f0bbe3d1423f927c8bfb13fc78345fb89fe3c222fcc0550965178e21b86691ef117766cb84688ba710e411b8b76896b11fc14f86b088f711ec3134489971a1ba21f1c5210789) (ReplayFast.packedGroup 6 0x11f4233847f0e1206aa4dac25712e526966c888a093473e5407a8fa6829b182408e8121246205324ccc11d024205361a7814c932b22b446386f6931f14848d288ba93133e4407a8fa293034874921497b88da35624bbc4ef11b518f6115822f06be09b20bfc2410c7903c621c84ef0de1020600280070356119c04584c101e22f341ff817f010125ce1a4822c92d311ac4b0c47f25b9022e002800712c2024404783b5011525860028007035605fc047495b848245921f6c62f22010a6e1f6829a92a710e46da494f90b60fea4a3c4f1082d250e21c88c989de2322486c43909e22322434c43908411ade5d1890487db18d41f645d58baa00e21f6c3ed10d21adc07f90f901f641b40278fcb09fe2434143862f08fa43d44a789031c89243607f8fcb01f6254c83643ed87da177a484c04f10d52406003890087db1adc43483ec8abf199c8b443ed8c6a11fc07d80ff0c5e265c1f68909121a3f5c2af8fa0921b243483e855f2229243627f890d0de224b621c8e4c87db265c31784a1093e11fc07d80ff128603944a383ed1fb23e8433287b487db03ec07b80ff12b619941f6903520fa4454728804f160224b21f6c005000e0fb24add113121a446a4a9c04f12a3458c9024949854e10e458e4947a2463f7c72a84ff128b10e4378494381f603fc002800708b616942e0808e90d318d4434490181ca24042f580c2928313c449fc241028211040b7926100452406003890092770d0c39c492d887624ae1209224920b148421248698d6e03ec434862f0bbe1284003890f08fa265c2be84d5117a206c8bd916d096624ac1f59101220e05bc3328e47120a443a495cfcd1f9e05bc3328df7120a3f521f5c005000e0c3c1f5490f89de13c47e8486990d21ada384c5210e1121a631780f7132e15f423e8007121e24ac2778fe310d23e52495c3e30f2610dc7c8490f932e15f423e800709e2264445e917b22da105c21c843707c640f47069205050e253a0a2c521028a4c1a35bc0ff0d6e243c852490d89fe2432487c63501fe42d48eb84ff0c5e42c4486c4370bbe242e23f86f08d6f18d435b490988b624162c88d36920746740b7490181ca45dc06188ff87b6079247dc4f111b51ade35b8faf215613cc46d8997094215f485484d511db23144e448db800e142a35bc0f70c5e2d2c23e89970afa135445e916d0d6e486c80646b78a421ada469c4f319d9234627888cb886e232620b89e511771484211429b8c6a0a6a3dac9fb11d51bce236923a8537017414d408ba3f6022c3794081a3f60204379c5c1035517560a981570aee00f2074c6f30f0502562b3850880e703a42ea933b012a01cc1904095932e11f402a80948bfb49e420b45d581d217f42ea47458a7e10b22fec5fd132d1756074829b08ae18bc22189970afa0c0c3a288bb0baa23245bb8205086221648bd88c5010a10b44cb857d0a2613443da48c9847208dc6f245d5932e15f402a8b9d0baa22f404284d50f6922ee7ab8f530b661d1a3a2cf430e8a463245cc05508f6189c2478466916f2e4437448b388d6119c2f285bd0b4922be24b847a865f0014225803e853703a414d832e8c9b0da43ac45fd81fe01cc2cf859d06420fd41ae85fc8bc711041208b76811b07dc0fd808c8537178c07f80730536265a2c3c4370c990a6e07f832107ea0cc42c381c680e711f41ff83b1053601ca455c3a7038d22562b385108bc7115c2f147af8ffe21623b4c4670bce16923a3c71101091bae1a182288bff08c410245e3932e15f42ef847f0c5e0c0c2f18f411ec63d747af87691e15178e2ff86f51ed102560028ba52676025414d8320877f4c1c21c9190865f03a419785e3077d17f61c881c68bc703fc31584e909ca0c0c2ce85fd0dd6178c7a746eb81fe18ac27484e30a2617f4181862f0bbe11fc44a84ff1e121094451917b040a1b7e11c8f0e877f03a419780ff077e3d046538f4f0606015435285e39ece18bc7af8239040a45ec292c6690109146621b8c5e877f03a4197830300aa1ebc317847d0bbe354423f88950a3218042e98cb1195a379436f8f230bc60efa28cc6f51ea50efe4d780850c5245ec8b688d9077e081420b86e90dd614a428c8525046a10cc3a385b5127d1ebe31785df0f5e3d12197c457065d22567ab8f75047210dc102890508411bf631586fc865f03a43178303132e15f419788951ea23da43008f5c912b0c0c2ff8f4f1ebe08e45bc82048bff01541f18793086e10e479186b91bc90cbe4cb857d1e863d0419785fe911f48dc20c45d5800a0154181917b22da081c20c828708da06ac0b4cba5012903a607485d502d1223624a86bf0d521dcc342488793f6220633388ea90f34a3c34245d58baa115a434c4370a4221a2435c439243121a602a81ab08ce15f423f84d72346107a42fcba31879213e61e89fb115921361e6841088f711dc23d484b892e4c6a422c3cd1021205e3158816908711242164841875647ea41fc85b053e2f9c10248318ef620c20b4c0e902d2175623e85d4902f14ac98e84e28bab01546a887d10c5603fc0df85d5102d20c61d687a29057090498845e38bbe11fc31785e30de1205e0df82fd06760e4240ac46b13e6359a409c337247a08b2408c3cf045d203e305860d0a21185e30b861d0a211fde3db87808fe718ac354866b0f011fc67b287411ebd)))) (q (q (ReplayFast.packedGroup 6 0x2d5627f918096a305040864b3f88fe283a59cc44124491cc631a8730925711044954add845a08ac1918adc87db18d41f64b31a2ae32fa27bc0631455137e21789f90c56137a21fc43f09ee105a595c63520f9137e24b84de964f168c4cb4b258c6a437a591c065160718d487c4ae98c6a2b947b64ac995ca3c3252bc2a50819271e8c491b080c718dc03149778b4611a231fc62b0f6e1fcc3c084a3092a1e7431340638c7e25dc0038ae500c632742b28f471e0e236e56989c887e316248c6406395ca03ec1f888db15922b5c24c8859104218d43178063138e295c187918100e6272473c4a5793923c424e3c9c91ef5018e79c8f051e6a2c0c18782070e22043c031919a87e313c431a83f092ef18fc574863f0c6a13c4277800719d201342b287e713923fa2163c665058d18fe52b8065000e2c8c14d8b2512ee18bc31f897700ca2b2442c8911164e2cac18783fb14ca274c11882391dc6271c7664b2b9e1612844e48fce964f3f345328edc964b2c8c03288db0c6a2c947b1463f9e82128485486670c7e3eba592cac9094227248834a5794ae2c8e0328b218c6a243a58ec30f0e212c26388919a960f18d48394b0380e639b2246c8c7233e12344c84af7918e22848cf841708da10c4234842d0afa44ea579c86504452ba66c88ad695cb001c56c43f1899a001c277845719d20fc2571c0b1101a272245cc0fb1f3d22be45785990b2222e2570c00115ad26fe6c88f04806b2e6425282b925b62f8c01a89bf194100d65cc84a505724b6c5f18ca1006a10aa56fc83b02ed2b7614f8bc895b7231448e48af88d622bc23448438a62210a56cc23f07e12b5e46388a10bf92b4e2788acd913e23142fe465789e2195c55b4acb8a4633b2564c007113e2314563c419091a1352562c73907b249a21f8d2df093610ac1f8842e954303fc5504a7381fe29ca561c22d0686400a560c4f107c52afe1e881e4957b08e49314a8581fe2a1255dc437009e020246ac521167122d645a88d4924b06ec4924ab98c6e18d431790bc956f13c462f4ab589e233b2559c6350c5e40f2556c6350c5e439a554c437117528ae31a8a2a953b18bc7fe43e38c6a18bc7f14081a2b222ea032c0ff00ca0f8c0408a9d009218dc7604aa381ee40c2550c0f720152a7654e862f00ca0f8c31b90b0943b06f450e4a9d800e2a6e00089ca952b13fc8cf4a9380920002539c0f71f1d29be27f8710811718d47ed406581160f8c0408a6f01fe0192537c9b5009e27ec3f391ad1142216440e80ff000a471427f8953061e0fec08684171b9608c409f8a72811703fc1f1800714de0f8c0408a67011626d2546c04905164582545c62f1dcd2a2631a862f1de529be02480010c5e272c5374a878c6a3baa542c0f701f63fea540c0ff01ee3a7a53ec5f503c929e623f927094e710c401f4a718c5e18d48424a6f8c6a4452533ceeb0c623b9a032c3e3000e019442c8a6f13962084000804713d213fc5334065903e227c3f3804713d20c3c0324a6f81f618bc83c8fd7149f13fc4c4406589fe043c0328418936b03ec07f8eb091f708e457f46f5808a3cb21f1c62f07c618d453588db08fe1bd44da88fb07c618d453580fb01ee40f47fe8989149d29961459204936b18d447d804907c629944da8a6da33a28b2535c4f109de26d247dc62f010223ec1f1c62f07c529a627793069313011c18787a892f7011c00043e392f6001c31a898907c523ee53484f114d610dc47d4a6b81ee3a82534c0f71d01299e187920500c6043a532c0f71f21298e024916894af013452b498989e22622530c4f109de3a4247dc90b11f529762be846894af001c52ad19f000211b4463928308d1293e31b900c949b01140004a49809e1f9a520c4ef096528fe31a9000947718bc7684a3789e64c1a519c437128d28b6277921a93d7011c3f345dd8bba26424f4c0fb1f4102b640480ac938f0d0c116408181fe0202045c43713d1020631b808108360a6a040ca2d0c66020431a89eb000e01346c887dd115a2284404808b136f10dc4e3408b800e3f5c27f80f701f61064818907908da06f4233808b08fe26da516c0810c6a27ac0038d91139601343ee88092336206c3f38859000e03dc07d8a2d09fe467c236846707d6022c23f900b20a6032c0de80ac945b18bc7eb49eb81f641f44f58a2b8c5e4452480c007120211aa4f4c04f000e27ec4f44a25886e470444f89c69447001c0bb81710afa0fbc0834a218bd2169250fc04d0fcd08461358210943b14a40904a1588da0faa509d19f235a2164236881d07d528462d1846a941f0aac4054a0b96b60812504c04b22d1281621b921892c311b44b04a0390ea0a0a4fac04d22d127ae21b8007009628c44f4d219115a275e2368b9b0841272e21b88ad1142271e2108ba9247525a62ce846d12d1271611c8204938301342af49bf85ca18f24dbc0cb015926d607b8f949347092c5f140818c6e02024bdc437117622a48c58521000e1a9c003898f0afa25ec234498989de3f8a379c6f308d11e4e06580ae8103106c14d847d010206ac2be8d9313210206003847d08ce11fc20d829b035615f431a89b70f26012c3ee9153084210dc00088c722e2476c8d4808b019602bc0d5857d0132135427782a501011e4e4d184ef0c5e1e4c21b8988810302047ca8fef1f8a26d47f149b7800e) (q (ReplayFast.packedGroup 6 0x2df437849998e3a10c4492c73f0cc107be0f781f1021522e62b387388edb19a467645838a3e134a246c4a117a50df62508128853308c4114407f809e01fa0e7c48d01f6073c7d58669053222e4539852101f6333c665800719da238c475917d0c5213b427591531046462c48288bb09ae11fc21c84330b0637c430489bf0fce48c40248999124a3a0a0e7caf7091a073c290837d0eda13bc7f886cd107b018c316476d8cd22baa1bec1cf081e2bda0e7c48d01ee2e4c663804f0cd216241bf918d0c5223948cb84e914d620f443891cb02ea0a0c3b6878b06fa2b7414581ce95ef123414c8fd515bf013c2d8448d95be13c40038b7f091a13c45c58669173d2b7e14c80fb091a41dc3348bae87e319a41f8448d95be03dc2788007091a2bdc5bfc14516fb11fc0944af7809e2b965649168891b13c40038129175e11fc2508145009e19a42468f2a95bf0a6456f87b515c719a4333910a95bf001c09484a109e20a645d78bc90cd23d9a460c669205d0a6626682988d8f16fc2d246238f3619fa14cc6c700c6188c14c8b7f142a18b436b865709362fea14cc0630532199c334862d0dae2bda14cc299009e03ec031862d0da61b3436b88c115ca2b7c23f8b7d055606f45714b7d9e2a115c56548c1809e3fac7f68ae50a460dfc78881bd11810a6607d8299142a364432b866715ca3cda14cc0fb00c62e44333862d0d9a2df45ad8fa682d3265c23e829902d209ba5b8c5ef0f792b263338669208d1b1e31186c716e2188c36388db15910e5e3d383968d8f018c3168b9d0cce29cc3638b9e8c47018c00380f701f6188a604c6bd0cbd2ee63cd8bb8980f08c49674c0589fe33d2601c47d0d0d2ffe1528f6a9663199c5984bb98e161c142ed8bb8926719944994bfd8f421c1a5cbc665172d1a76359869c910700d435e88829793012c246ca31091904a6278846708d611b42be81288eef1ddc343450fa2ae461a197c0491cfd074e0de8bc8825304a44c8411f8282047a093c1d30a1e0984093832e97f719a43338bf99b223dfa5fbc6690cce447a5f3c5bf0cfd05de0de817697bb0aac1424593891e125c31384790b2611a22fec4ef0bf92f363338bbd8cd23fb25ddc89f02dd2ee62b88508976b03dc81b4bb38f8a1e025d8c0f720312ebe2788b9e975b13c45654af9809e2be25d5c5ef0f852e9e07d90608d8f2e7453586c70d922e845c98ba58b120dfc44b4b9990ca15f49644b69809606f45cc91ac95bf001c5b44ac5809606f456f91ac8e6b2b1439a4641a3a2148c3204ba181ee3e5a5cfc00709652e7607b8f92959303dc5644b9b88624a225ccc82502412e5e8be891b13652e5647684d6908f367c4234b7f89e22dfa5c5c0f717152e4e07b8f98972303ec7d2462389321594217862d1166184c3108622971b135c2be8464971703ec8024b7d8da63ea25bdc441047a05bc930922496e313c44fd8ad696df0a9c9504a5f89de297a5b4c8b3085d2d6e2778aca83a7098422581d3065d2cfe11682ed042d074e0e98660908f4af4423824b081208b410b82d707aa4cec2084b3191c60ca48a18b4c96574a34126821726060852581d33b00552bde0038cef0aca3fb2561c3d30f89220e25282b90d590c7e18f82188e8f10c403d40d78e7e13a406b406381ee019403187471f1a1d1c0318065110603dc07d8ff891071d1c03180650c5603dc07f902509e218bc5ec8635204e4024815830f0e2222f44c8857d132e220c74e4a138c5e43d23a3c0630e8e284c539c0f701f63e1a509c74700c603dc5398ae51e06012c31a8a6b15ed1d1e50980630e8e2a1427880f701f628fc54e830f16062b4c118823912223fdc67a8ac28e8f03dc031804f0e8e2acc27f8ae10c5e2a8a3a3c74709e22bda591c4f112052c0e5098a5387f6216c50a474781fe284c03180071a0618d481a85650e8e294a57bc00700022bda574c2391661284e0318a130c6e2b7607b8f88942703dc31b806315ba2b4c4e48a1295bb18dc5504ac981f63ffa551c0ff1545294e07f9032944718ac2a287389427001c50943eb97b20faa50ac4f115ad284e6798565201d1c36326873889ef03fc07d8f3287d718d4861429b88824862031c0ff00c5046e218870c811701a452940638236022c031829b0116018c31b80fb000e34ec82985650ac22cfc859429b8c6e2b947a1411b8116018c03286372149022e04580fb01fe018c08d829b15920fac57284ff131239d402787e714250fae14d806301fe022c574429b80c603fc07d808b023607f4032829b1f963b6c0238a1501fe018c591411b80ca41b45728f3281172cac025919b10361f9c42c8a31114203fc03180050116046c18784ff13120fec8cf8417021a08c42368431027e05041f5803f1b95046e5958b0301fe018c0038cdf0aca3f64155880b08fe1582045c08b144603fc08d823909ed288e0458b2b00961f740de8b0301fe018c08d823115ba2c9208dcb2b00961f74411917110721f9c42c919b146222840de8b030c5608141818a2306e20bec191811b024249cc975408b81fe018c0454b2b81f603fc03189e9009a2d6c5954b0381f603fc031806520da3f2c0258b03142b466c40d87e710b2019427f8989233e285476d47478cce13fc187874696b713fc18787e7233645848cf8859103611b408783eb00da26d25acc62f1db9) (ReplayFast.packedGroup 6 0x2c2e60b843918c52bf602b818e952f0aac1634a459926306c6688c8e94331b4431649cf8da6320a178c01705e22f623fbc34502691f3e8a291b08e4707d40fb8a45013e2862371d14323a5006e6718d410c42101c0fb84010c3607e428883211b420c3c27f89e10036273a33ec40708020c840fb81f90882309c61f8c1d0cfa0c3c5c28643139d19f627f8c1d0482110457e86e1162516e615282f6878f481427f9235083107ce0fd81f92432466c218917b17ea01020e8c6cf0fed034e143846d03ea07dc20083f908fa19ec37180d308b6117400b85b9002e0dc420381fb03ea100420583f9039e074407e8c3518de0d6402487e7195621d4060829f04f9074600b840107f20f1a069c6e30802102c23e828708da101c0fd81f507f2034c00381cf08d6030c0e881f30b3a30d4655835918dd07ce309861b01fe16920e8c15d01fa083c0e883591869034e200840b08fa0a744dd87cf0006102c200847d053a082c33a80d303f607d4061861308160fe45ec822d04560b0c354877d0e5e1f02069c1fb03ea1f3c00180c30816100423e829d04161b8c31286750cf618842038bd901a6197c32e84510eaa1c8c21740d387f2034c37186750cfa1894310840708b21d64215898303e528be00d895893a330ac61d83bb184925d660d8c8f195e2c8c65548199b3e32d23e7c4010cf60fe40048b8f074b117c1e3801683e7101c205826b074a07ca2f0c46d2431175e309861b17b2468436c85a48b73063c1e3d1a107210e961fc80d3074a328c657823d18350e960fd81f510310d6e89e8c1883e707ec0fa81f703f22c444e88a97145e2c54589897515da1f3c16a835b0b720e9425c83c703e6048c2eb85e1161e116c5854d9f8cce0a0a371c47d0816100414e8d9f0dc611b490646e383f607d420583f900861b8c0d392138182128415f520d88161004906829ca42307ec0fc803aa41b00340fd81f9041a486261bc2a5044106be00b86210c2607d4200862507f206ba567c04f009a325a4c1d33f186e10e46bc41af872203ec0d7496f8c4a184c253862108a207ec0fa8d7d187632d421c8819959e20644c180a912dd20660fd81f5103148062be8371002d301e3198c06a3f31b4c17e51f385be09aa8f4c3d30721479e3669286a3c3092411651d98bda152a6bbc43b0c9635dc21151d7886e1aea6cdc6d901fe0f446cd51d590362d4288fc63304b6447a0abd19102ad473e97c804091570d0c45583c4a39b15d492551c58bd209a28dec2691fee159c2f6854ea35701640644cdd8eae33742b884e2a34f08b416c822ea34b093c157822a8feb1f143fa85ef04d1468e1b38670a32315b42b984e2a3131b4c39b8f1d22ef15ac32651378ad244da8b1c2e501e5194e329875713ee1d628aec63324a145662b385c50c4d453e1ea83cf07ea0fcc19086cd0601078e1eb813903c545361d987a2a28f04e40f248cf870a35322c6c891119e163289dc4c50d0903be26580ee87271b3418d8392a23f0b8410a419183220ec42e345058a0a357a880c0490fb921361ae884ca17b1b046bf4c4b855e312a6d5c4f31b564602842c2b7261141ce36682fea07b0d0411642d3846e0b4c1024177809605da606cc0d094d4006273853b0a720d2a7fec00504313fde36c80ff09c935562ed8d549fdf18dc3404fdb863618e41094fd181fe15041a2813c9f0f03dc4094f1d8da60d0c39e4a9181ee2a4260cc1c7183206fa781cf03253a3efa781c4ff09e2437a6d6c33306ce04d26d2c54d0a9615a42154d9b87ae0c0253ec0c114fa0312338c6d90ce1364e26586c49b1b1b4c18041b78b9a06da6c0c6d30dae1efa6b4c3410451359e005815a9ac30ffc8fd40ef85d203ba1c9c39305fd357e36584e498af0f5416e84108947128c62b4d5982b604d25cfc62f173d35562b388149a9710ec5c14d4793e648042354d45854a0aac86e4d3389de13c47f78fe91f8a2cc47ca4d278b122b1268ec4f11f69344e2788f109a2301142874d078c6248aa67bc05500b63aaa539c3030c6a29ca674c0430a153396250850a99ab021c976407380ba01ca2c9c05b0b25137e26f91fc82471f3c09148dd8c76237203fc66900fd2be63348af8878b1b441e2416b8c5e05aa4bbc05b12ed284602d8a10914b0a9c33388a499a71f748a191b0999f199c8f04ccb8afa265c76f4cc98b3611aa663c4371552263c45188ad0afa45b4000923b00860fba661c29f22a132fe2f292fe99731e6c3c04cb795ea05ba570c4ef15c132c63a38462995b1b3c5ec4ca9893210aa650c44104824b8264cc01900e132567d7800d1bed2dee2788b7a98ff08e45af40e995b218ac24c87b713261ac416e82bd07ea0f541e7931901d21bf263dc499085d31de236847f08c5310e263856908a12cae3198b2a98732b5c50a84ef1fdd308e12b822c982b13c47f74c138c6618b2603c26117f7003410b48af9a8e22bc7624ac7918e22845634bc9893610ba5bfc49b08552b6602c8ad88d3b1a745bf4bb98f361a1a5d7c51f171604a25cfc6bd0cb5275e8e089d6965f11345974b9d8002147c6cd4169800a001c0b44b93827e04ea5c8c43719d52e2e23f883296ff454c8a18421180e08823bec46b0efa1aa25bec4ef19d52bde46388a109de2b1a0e7c1cf15bb018c8d04a738d922ee22ffc3030bfd29ae1819180937f))) (q (ReplayFast.packedGroup 6 0x2566402806e8f530dc4181907280c31ea400d80610d9a343a3d4c01b00c205f468742f181f6063a095c00b131a028a045c3e70855018600d8061189a1b6c045809f00aa2fd204fc4070802491a030c01b0256324c0458303198a13fc04f80fb00c225942be805f160a340a04fc01b19e2011c04f412b8036331427f801b0db6101c045840106420114181812b0136340c00088c709aa15f4178412b808a027a04dc0ff0135040636c8bd8813f006c3d48cc4813707d40fb896281171b6c00d862103ea07dc30d840b07f226840958c930202026c626808b03fa14444ac8069019a286c6d4809f057a291a4acc01b0c42186c662851112b1022e00d8cf30036026c626810113421b6c31081f70c363314288830f0116256204dc10108da006c0958c9313421b6c31081fb03ea07dc30d8055012633142888975050e2564679830f240a2ac442c809b0fcd04064d0801b0db6188430d81f9198a14444ac81010832034c450885b12fe313402a808d12ea002c6798c21061e0fec00a89e092ff006c0958a4d192504ae4bf8965025504060fb81f9170229ec08089fc8257273400d89a11a06073c095857d00c125fe00d897f139a331467880471529273600d86db198a188430d851108020fe4236805908d2119c2be84a11a16199c0a38d0312ca2fac1c881be9343006c27f8cc492ff006c0fd81f7189a014411f8cfd12fe2e124c6c0d3011925fe00d8c4d0016045c6104975801e2fd23d4c7a919e1259607e859f00c12156532828b10a9258e2cf896492b307ec0fb81f9131a259c080895889fb03ec90341cd89fa07324afc6cf0e71255e20381fb081607e44ab826a8f8f11fc8ad47c5803633c42948d28833f14844ca419d833e0674449472380ba188431293428cfb012c2c488c28ca313c498a4357842a0a1c03742f589d20752131c1fb03ea268404f8ad0841f08dc10240d5a2ae0882051c1fb03ee002c047406183ea07dc57e403399b6066c631401b81ee0d5c0308033002e07d40fc8723026e04d417582f50146000c021805b00aa035432887c523ba100400b83f90722118c8d08621080e1d5c20582630a260fe415e86130c4a186c31a8511226e13944ba854712fe126415289d10c42186c288820f15da19f400d47c5880e102c609826b2649194601980170146035423181f503f203dc09a800305ea04dc31081fb0c4a484401c84270ca2113a2ebc8a912362db206ac033002e028c0fa81f901ee04d400182f506ae101c0fd840b23ba035401c8bd904c90356051845d0066005c1fc840100b60e440fa81f901ee04d417582f50e4647740fa81f9026e1884203875701aa1e6c5b040d58c42184c312861b0a221164272842b0a8d028e019801703ea07e407b813505ea0bac09b872307f20d5c310861303ee10040c78009072211ac05184990a8e03547fb420f846e08f46a040d58c42101c312861b0a2247fc3ab913712c6260c016805d00221e6c92940a38066005c1fc840103ea07dc07b818f072211a40fc813505ea1c8c30987c50f0219dc316406183f607d420583f900b2030406184a106ae0afa019c1fb03ea102c1fc835716260d5c2eb84cd01aa167407b86d90b3e0fe4200839106020c8c03080a30f8e017c2be895f041e33041bf896d183600cc0058c8f162a311a4b6c4391479257e2eb80f70146167436c859f07f210041c883010646017c66940a38f8e175c1ab84cd01aa167407b86d90b3e0fe4200839106020c8c030805f194634646b7837f014602a68dc8af8814707ec0fa80a312da02a48ad40a38146456a3e3c1f501ee07e43e3406180c2329c6c3837f12bd175e07b81f503f21f1c2eb495f9b0e19a461347ed83ea07dc2d1818d1b320dc452545d788160fe41ab82bd0c42101c0fb84010c3607e42eb87ed001a002c284829d12fe257c6558c6f19be34ec152828b166e27540818a3492ff102c200829d0c361884284840703f607dc1fc8d5b18b6336469884f105162f6c424ca3900d225fa3f6c5d70c420d5c02f857d0c36212400785090fda102c203826307f20af456a895f19be34ec11b89cd054a32aa4e6c1f703f22bc44e68103145121261ab8a4310912b564af8c34948707d40fc80f7026a0c8c203840108160fe44af8cab18de0a941128b5710c9212602f857d0fdb230c6ad45d781ee07d40fc8c1d01ee1c8c07b92770fda1004205829d0c6e03dc5c785d68fdb03dc20583f906ae0af43f68ca318b621242308008909303dc050845f00111fb65cc80f708160fe41ab82bd0afa002422f84610fda32ac26b88bf2286245c38f87a5044a0a9c3588cb48fdb02843f68c6a814307ec0fa81f70142212456a8b3300ce290a56ac09f01462b525ccc3571b2a35ac65e8b9923611fb63f691b098570c8c1b881c6984f355c3e7c7cf237d30761918134822f1884312841b022d2fd60fd81f7170b11f40474b15a31e20e48b8411788a2045a589c0592426030a588c40108160f02587c2bd0d6125f611b916492c7101c0fd840b03f2258a4bcc06523bd259602d818e92bf15f402f88c28fef016c0c6403383f607e401c803b046210c4019472383ea07e43fb40a183f607d439180a112be01b44b580a912f1257e0fd81f503ee257c054895c814307d40fb806b014201a4506472392ca01a4391496583f607dc4be806d12c9) (q (ReplayFast.packedGroup 6 0xc0bb8b7508fe069c95b8ca319ae01a20bbcaff1a9d01ee03d802c828700348ae40a3811a005c0958d070c420184046802d08da006c309919f09d2050c2a780a3087230fc46a81d51869050e04680170f1a04aa044c02d08fa11b40448b0b24310226016847d02560004450846d003618843098143000a312454a841918fa13a404483b90d96153c2714143805a11b40fd81f9041a1052095c02d08da0004450923b243245c441c802d08da260c8cf84e90256262c6c5412b8c4a1884227812b005a018400d861303aa153c36884e50afa117c22d859d034e369c657837f02ed04ae0fd81f9000a00ea00bc08d005a11b468d8017140a348200bc02d08020fe431783a5002e346c046846b0afa04ac0a181a58db24772095c62f227a1f1200bc02d08b6005c23f8d1b011a10041fc862f0722477c3e2915a811b013c046804918a102360278043005a034c02e812b011a069411f8ace85971b548ee414988da467a051c5e10059027e289826880d301848d6883b0e1100b6051840b080200b402e8061029206f4034829d0c6e468404f4149814600b404f897702921b546a88beb000613a40228001114207ec0fc8417086200ec61291dd2481052604f8977014600b402284070802102c1fc8d1f0002231c0a48ccd038313c42694149808a01843ee88090a26148468d8c7b085a10bc691843108fe0aac667921900d602ba0a1c001118e0fe420084070816347c26884f11999028e016809f12ee0184203840108160fe40518c9700b208fc69580491aa2346c2be89631a3d028e016809f00c207ec0fa81eb03ee102c1fc81f90146000c00380591816116444285090e46323c15e819b12ce270c50d8a7b148e050c0a081c108de11c416581488a13188430d85088e47018400d86210c2607d40fb81f9191e066c4e18a1b0226045452d8a830686152a22cc0470036184c0fd862508160fe40fc859d23fa005c231851306e2116439182c3094e08bc213832300762912391c59d093231548de445988fe011c651913f196a12648ad8ca6814700b4023809f03f607d420583f903f23544233847f014632ac11f81af1ae600044568421086210e421b8c351b1601044a680c08147027c234857d08ce00b4023806108160fe40e780a3047e12641618cb50dae199c2218ca3045e0d0c3e98cbc888744fc15387dd06e2450c1add16f0601028e0e78061013e11a46a8802d008e006c31086130a92028c29185211b06329c0d78d7d0cce1f748a181731aae2cec1538443023208920b9c6cf1e3a0d0c6ae40a388d215f40168047118500b604f802d12ee314403084070802102c1fc804f0146311c02c823f02e63544631847f151e31ba051c97718a2101c200840b07f228c446380a30afa167463789911891028e030897718a228c4456846308fe1b5c507835b18f100b604f81fb03ee024c02a81ab050e2fd44ba80a31aa2119c02f872310320184310862508b200b44c18499199e22bc6738d9d187625046c748198e5e027a391c055013e2fd40518819047e1c8c397898290332374657872f8c5e4682034c44300d11c260de817124022592221c1fb03ea07dc2218a1700ce25c2221c1fb03ea07dc036806b12b9098e31a8bb8835f0164986417380b2069a08bc523118501a60fd81f503ee2a7c506806912d5028602487e6813f027c08b8173014201248a880610cce19a46608db1035e119c231805b0afa2b1469641af80c207d40fb847f0932202c6c38d2d01f6026c02d818f0e123662050c173022e0a7c0d786670cd233046d882a51ade028424c84431b0e0a7c030801b0c42184c31283f90f82153c6dd83750a52369c227843704c5028602e861307f202843588b110f821cbc11747f79ae6026c68d4443868608ba178c637227906be531811682e7045c04f81fb03ea01640d7925902e50a1621c8b82835f0164333866908ce12846d841738092454208bc09f03ea07dc08b81731916311c334805925ea454402f804f05e231420b9c1fb03ee024c0d7828700be05cc11f8443237220620b9c1af00aa04ac5fa805f0e460a1421c87e702e63112142cd870fce05ce3348a02822f3644026809f03f607dc456817300aa024c095808f050e1f9c43a82830cce19a46d88c450886045c6c3417380c2013464586690fce21d414282ab18f205cc23f849918c61fdc5ba89ce8fef01340b9835b18f20aac8a8435b88fe4774639849924fa318a0b9c06108c6119c2be805b158a314204fc3710fee026c04f805500b20dc400b805f0afa01840b9837f191633044b2819b19dd05ce2d88d2c813f0dc40fb87f7037e1b640fd8173011e05f404f417386e21fdc0fa81f701fe06340b9835b002e25fc696866900be45a24c6c47f16e925fe1b887f7038e0d0c0fa801700be15f403081fb06fe36ec6778c8b03362594660823f018626ac6c34965837a4ab21adcd1906fe35ba0b9c3710fee086c0b983f9003606fc0fd81f7011e027c31a835a82e701841b8801700be07d40fb87f701fe063400d919b103645c441c83f9043630640e38323037e0c0c2be89651a5a33bc645819b230205cc08484e9037a04540ea8cc10a7a069c3e38d8692cb0dc400b805f0fce21944b2822506fe0a9c691496588ce12841bf91b1192d1fde00b861303ea07dc30d85a501f61fda4b1c5211185) (ReplayFast.packedGroup 6 0x270c158809b13a20f744e182b101360c5c17982fb05fe0d0c00387c10c16183414742f387ba270c158809b062e18ac4ea822705f2041c17949d593860ac404d8317020e084a208c0490821274656e838c939f0f744e18106939b0e1404d82bf13870cc48f049bd800a4b1a05fc5eb1356169402c80bf0b7a119a2abc2d70aad26ae2f592d2815b011406680ad0fb926860238b1482f701640bd499b8a7a262e273898389c625fe21789f90bce16ec98e80a292eb1994314420d874e083225dc5e70976028a4b8c5750ea922e602a81ca81a70f3410c821706be034a3f7c75d0dc91f962b888b88ae71f94269415782ae15cc3f791a292df0fcc1ff82bc8fd301345ee45f58bea23ba1d5c197031e0eac97640b981721fa226dc74116890bbe15384da8403080435642eb85d60bbc92b496b80b611a24aed33904311f1634186870f421f124abc0551d5d184e060861301910f6e984834707b604d2265c4cb22752556274890b0d5125364a684372525253667c906e889f00fc01c84c9089d1a460c786910329248635687230d5123762208241040a23564f3864a915f18ac2a08738910b144c959841690ef04e4121873890a30cdc04d484da382227c420c42117521052140d227050221943708920853718ac2cf829b09cd20be29f808c90331844374429b8c56167c02d829b09c90236315808d09cd205e2ce84e48dfb1bf469f4815868a036437ec6fb0df92046134829b1fed101e07b840703c23f423fbc341045d1fb60238b4323591f16173835f01351bd6233846300b61bd23ccc7b70d550f661c5878907b20c023b0c3f307fe0b0a391c3dd0f811c2627784d31736105a251c49908c618b423c84750cda10bc21584a30ad2028a380c3ad0135005e00b91e68df30db404d46f58bd6079a1a7c113069e052a352c543085d1a461e881e883630eac42081b10c2a359a331c9df019d130e26180a28a731b4429c84e68b5716ac3cc463f9a8a3d42313c81101a518961ea839a8c431af4354461b97464a42309c4c122c517c602386f48bc327cc29f81a70936125c27085db03f517363178c088b2715d425e80a28acb075c09a45619f5a08f47d9455b847237d22abc5df05390a3e2f4828e8a13405c810851f203113ee3b986a889bf08dc06a44b7840e48d420b41e383c6079a23dcb4b216a13fc7d844598b2211a2225c6a10f0110460cd8964805b04dc09e85730059102e0eb8136880f3f442a08069031609a2200c28b040d0196032862c87f317ac2f8826887d308948e1812087cf199443b4253849e094c04d41438b9a0edc8fd40758016050c3198261024e01d41f0c44b00790e962c880a287470c0417e8845074e026a1c9c23d2621005e00b83928737005c5814387802e456219cc01718ad0a6e00b8d54851f005c6a3423f802e2052106c017109907ee00b8c0c83f3005c59541f7802e164a0fac0170ac107ce00b863e83d7005c26f41cb802e1a920e4c01708f5069e00b856482ef005c3b0412b802e0e8a083c017262d041600b899a81a7005c6db402b802e00aa052c017070d028e00b86268137005c208408d802e10bc2f389f909c6205c34840898df215c41218759067204e203dc3230a262db2034c3451b19018602c885080bf002c4174033826e00b61b0815a803747f42ce800708d5005e0fa81f7002e016c380802d01a6100430d80331a0e477431787a30da61a0435e8017005a07d40fb805b01f6063c22d86130036188404d854b00be11b403083e70851018600b81f503ee016c07d818f00be102c1fc802d08b6069c161806123ea157c4b74061802e07d40fb805b01f6063c04d805f005a116c0d3846d003645c48cf88710aae34cc3f68f02806700b40fa81f7002e016c07d818f08b6017c236808b002e026c0ae802d08da48648cf803309e2362c21b87f68067338c21b8cda802f00cc8ee86d9025600cc00b801b0c42184c3c6854b085900ce019802d08fa005c11f808d00c231cc65780690336338a030c033005a11f400b823f011a11b414d807b08620184908808880c300cc016846d011a0a6c23e8017047e0184044cc171836368c0344061800a01ec21880610066005c0fd81f9008200341188957085610b423f85130112202c6008b68811300b422d847d002e08fc2368c47191e327457f8859113e106427485571abe029203dc02d011a1782019c02d08fa31440308017047e325c607808d08da07ec0fa81eb03ee07e400087e7114221640198c250256010401d8231001a34546668415083208140f9855b09f60e6c1828105020e0a3c4de89550396072425b889280673334016846d011a0a6c6908a951a0e349200bc061002e023401680d308fa01ec051863701120854109800d060630bc66d8033028246b440e81088113028c016847d00f6318c00b808d08da08c40bb8c2f053635e43c6824d0112360a0bbc02d01a618840fd862503f2050c0068662814701ec69a808d002e01ec051412b811a0fa401640a3805a11f405182310fce21d4631846d051601fc6c3812b185e45c490c8805193104ae39783e08147318c57f89eb10b102260308d5713d60ca4579407b805a005c04680d303f607e4095800111420224051878d028601ec218804104ae00ec0fd81f900c2023400088ad114201ec218804104621f9c42c87dd2286)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a344328303012e46c23f6c7ed18c6018c4ef48418fda318c03188411512277e005927690832ae414580630c56466c8b88a8d22f621c41818aff046208ac14f827d06e20bfa3f6cab918e61cc4420805500b62a2453889df155a316c1d18ab3064606f43f6814107c5277e1458aee908331cc398884107da0f8c63789df142a28aa4efc063053620bc0468a711566144c4ef4c7989e22b1a420cc6f114222b44204c7398de22844568ad900b20fb4420c439108131be55c885b236e31bc5568c7318c647ac11b822104e20002639cd910e62018c6394c6f9b221cc40318c6f18c631ce3ef8a93151131be6c8873115b20fb462d8ab307c624344fd8a2b053629c2635d1b710b6018c315820502f2088a631c6350c5e396262dc3410745315e31580d9068a30d21f5c62b07d51b9e18186e705d52fae5f582fc80f7018c1d1807b01191c061e7870082b70d9c0ad402980521324079428180c618ac181809705011c2e31a870b0d0e31462748d96982f0fdc60b4bcb8c5e2f2a626c47d035d3126129822a988f018c315836106ce0bf206ac04d054a0352622cf451e823c6c4688f06987f402c8298ac51e8530ee1a183a3a34e018c31583a326760bf261ac7b70656477c37d8736985f233c69f8331013530964f98c2508d1309e24f80a2984b11e40514c21847a30a24efc1bd009605044ef4c1d809e01247574c1b893a028a60bc2e514f92f961fd8be52405303e1b593008e671ac459687331b4907ce215842f0ad2303c0f98da4981f17bc2f287f2981b01148d64c0ba35a20745a84c09800e069a600c04d23292fd62c780a28e0b1c14385857125b12d3e3a08b4f16d92fae51a8300825f0f5c09740bd817a4ac2329c3fd0ca52f7673a828b1e8517062e0917281a70bfc06991f89773090410246fb8df645da2f0c0f90bc12ece0268cce8eeb0d7c3ba41578db2055a42ac04910a92eae1a191888e0718d438149d789e6275a3acc3f50eb10f6636b83d8973703dc6d649a3879e041a1cac9a3072915861b2856084d7195413547e98cce1fa240bc6d5102d102e07a840a973312f489b4847801a211a093c633024d1296252842a897716f425d429b81fa0a6a417c0f9105d20c62df883080d303dc0344b6f8cce2dba5c2c7390bde1cda5c0d30f04552de607b8341027127860a089e096c31b5c1ec8bb29697499c004803b00aa4b5a5a2c9fb1d652d0e0248e8c967701340248e68966713149654b2d8bda17bc35843d18f360f42595c5ed0bde1aa2594cd590a9d1ca627887668af311d405143df87be15e4394914685d30ba46c94ac38942284252cc0b714b117ae1ff82be8a1314242f590d70a4243822f5c5230a52433a1eec2a5055643921e8c3dd079e1e0a0f3c5eb07a2062c0f3466f8bde2b0a2b0c2df23dd156e2ad866f0ac11b1617186c4962b16f42f280a292cb013c4b24a97890a2a5a018c0ff068a01a42a08031162929361e2834314992c5636c873c96271edc8f44b11862a0c6404d4b0b8b424b445b1838f25492c0e2ce846283a7012c0e94afd8a7a125c2c9842c95e701640d34af1913e23142fe4a2f8da2139a4ebcb79240926f61b3929a935310dc61689d70c51267e02a800f02d2002241ac43b106925a6450885b1132450c111820503e30c8c0f848ff92a648d41fd415386d6054a3e2c9bd12511d5e3cd924e8ea725a46a846ef818623fc06246a38c6a1f12337c23704823f021bbcf8d15e23e5a162c2c51f2a13c481a42c589de13fc7c7426b86da0b9c362866f058a15ac1bb87530d463c74173836d133e18dc13546a385ce0db439087290d462f641324377858a15c41bb863513510b161b682c513ee1d5a337c66f06ee28bc4d486ef0c590996117826495e3147c7c74a2f8cde0db489e875293e30adc358499f85ce09923d1cba301b9156e6fd855b1be509ae1b6826b258a0992184c30911251d4684d8437212d005600a8a2f133d005600c801513e11bb611b82391cad0dde37686d306ed1bb633587510ea61bb431647518cd60ff431686ed0ea2185436b87a295db0ec466a4ad581f21b641a08a4d05f92b462b4856b173d279691d89e51a5d253e1878cf50472253c4894acf9042244a558c4371b69194621b86508dfb1bf48ef4a9f8006179c2f580c88e071e8438193390e0d2a0e3648cb894b719c4526ca35038d292e2ca8810948b10dc06e4a438e721cdc1e98baa946b0e9c42291a7146928e602c81ca806b18dc01a46118c2233d2047c08f1652024251ad33b013528a689c819694370c8c5b44a178c561ce437d82fc941b10dc4428d2e9407124c23349fd885a476421549e781f214bc0a7813893c32c0400f44b5860612d205cc4c1017107c618189d883db07c40f6852113bf1f74411811c93ab0bf417f837106461f3a4e7c54518f51896315822d042e08ac3128214939b0ad4984493b886e4a423e1c32907d11efe47c8a791371096e12d82148eeb0d2c123809a8eb30fdc19d826a851f270c1ee828f0eb21a8c158809b07520eb47f74759939e0f746c089c30eea1f0c5d587bf0c1a0d0c49d926b0eb218e418d8ffd23cd1dd64e783dd051e273416e87751fdd26f6596842485e710dc51e428f87ba270c1478d81139e0bcc18b809b137a0c041a187bf13a318dc8d049bd85da469a179c2fb05fe089c4de428f87ba) (q (ReplayFast.packedGroup 6 0x108c2dac4170a4f144c17a439f886e316c3a088f3123a18a432286b307460c8c5b6871b0a261e9434581d512aa3a8a01ac62f02120e7c76e8529074600d41918ef70a4e45a4000915b235a247c556847f104a1c7c75987a50d2e28747788e7705721ac2293c0630a37010c0e5439f82121d041cf8529086e34bc45188a911ae246c3258d0516d90e7e3a0810918ca31843cb91690002247c8cd83a306462db438d85130a4e146c0ea84e9233e45b446c86e5082e16d43ae843d112248e41cf479785363072384c323074513661208d7682e722ac26c8f1d02e647a20b8ca4d021304240b886351d9a10dc76a8e8709fe2ac41878519114212dc13b80008d2b0d144574109821205c463f91852286238c2b1c86504ee1f9a0b8c109147618bc76e80630ac61a540b881cb0b623bda0b8c29b00b239dc0f081710e123bd47e88ea08d2b1a5402c8cd31ced1a5604b8a8b0ba713bc52a45638c5e025c36d80430ac62a2c277850b08fe05144198ea10a3e3bd41a288768ac718bc14d83d3809e3aca084c6951476018c191862b05fa0c0c04b86db0c5e3b742b1810903aa13a414885d30e72373477a83290f2e3a82084c62f1dba018c1e98ef515b63bdc0848a391ced2b6e317862b00c60c8c180837105363acc334804f11d6454410e8c6a87a718bc03183230c560bf436d917706020e9c39b83d315b60a6c1c84adb80c618ac17e9217186a3acc778876d809e110a2b1c62f1dba0c8c04b86db151613bc43b85631d4229a4463876d1689158e08885631d1922d61b4832090ef018c31585130a42147c75088771de91a5619180630c561a5476686351daa22d476c8669155e146428984e909de138c76748b580c618ac17e8303242e3ab402788b51d9e018c56d84e9102d2b6e21b87111146108c28991fc916b13bc58446958646018c31582fd04720c0c102885310b245ec34a85251dca485c60e87e68d2b450c110829f11be454c31584371a5e108432586490a2611fc39f8d490d661a5439c85af8d5a3bea2a9cbb715b62db2254c84d10b1057e45088ad086e1084211923b082e1764254815f0b5e154c45a4b4985363adc031882f011a2b64752851315ff2da473d4aed95623a12575c0630c56000451e88a11246105c95a8ec09583272424c8ec49447227c416cdb51d091e463348eca8b6f2bc44e4456389de0c3c5ed8be5262a2edc11a8237095e22f440d810f021a16dc2b1814b0f2220b2505c0dd065235b450e47ed80c61fb2121c0632556090c51146b584720ca450540b3962230ba01fc6351ba100e6001803f007202cc16d86b495131b5c3c34a71800a000c1c78b6312ee168c57681948edb485c3b68ef6944f46fc8a491b090c7147c575403587460d0c77a832318b63a8401a8edd0a52289c5cb8ef1057219a431488e32382307a01ac3a306863bd41918c5b1d42018c01a8ef1172e144c2918862806b00d4513ce77138f01342d84863811a3b9a0c8c38f10c6015c0c848638db203f41c785a10f0e32440ca4325890a2d243f44171809a271c1918329064a3a8477380f702e20dc418086cd10c63bca4e3c1091dee241e33489c690c7067474643258646071c1b88170833b147c279857282e3042477b8669054a289a084c2a5021203fc07d80f71dce3acc750851f037a1f0a084ca71043604241b8817110ca218c8e08827118a246c212847f14223acc36b82ff06020c8c1ae8907143a3b9c75088170b3a47f4581833d20021e1c23a838682e30a9411291d3064624bc7504109809a1f748ad847f151229c4152804d18ea31c48a99143084a08948e982210902120c1918325064e3a8469f8303194a46b443a881d107609f416685171d1a06740b88109037604fc09a4ab980b603f40e54ab38a3e2652515c00114552ab6463829b176e3b9a544ca111d6529c6289851f23fa3b9a515c8c7105e31ec7738513142b2edc04b49e7910246ec8db80630c562b6473b8c5b1da22106156822506460c041b887e88fd72bc431441918c56018c27284e706020bfc89c81908e13013408887091dba018c31580971b221f9c8d688c710ca21d44128a6915160a6c75987eb1da20a948e991b1170e2be477a83231de23bdc61a82fc8fd729341d18ef506462872384cea101d32b6473b804d15b239dc31580e91da2025c3f586670cd236447788ef7118e228425185fd0b3a2a2a074cad91cee0a9410d80971b221f9c46388a110ca21d44e491d11de23bd424c80e90e123bdc5458af910811fae3f589e706e2018c31583010fd6279c04b8063142a10b404684311516487c4914a1586462854778837115b2144c89c8ad91cee018c62d8c3b1d423bd45b48b971d663bdc02d85a3032d285656c8e77034e31ec02d85131d66316c1d18a1b1d411fae56c8e77053e0a941558ed11de208bc65484990d5a31ec3f586b10cda15a459680a3191a164423149e795b2289c73b484185363aca3f6c53d01191f5e62d8ea08f9718ac3178bd91d851e5e4f387d689eb13d421a8416873f1ba4372839f0f2d0fb63e587cd0dc90f8e8db8220812f31bc4508063012e0124027804d151229c4398829b15b21f7c51583ed18c610e45608416812f31bc55c80630c56210455687ed1512025c398805907c62a3418182ff06e231e4515829b102229c42be89a0812f2ae4031862b16ae) (ReplayFast.packedGroup 6 0x3bfc01f8ed518b60e8c75283230a46051453092b91296231c236863515b2000473d804b08d2069c75b85a30725051631a8ad91cf62da402d8eb6807f18d401f8ea5256e21944628a61257100fe01a8635007e0c8c111886514c22b3201fc0630c560c0417e83a70606081442c889f0c6a03a401a81fd14c20c8420b8405188e0d945cd8431007e10ac2608a5880f701ec0748035150e3bb40a2839b1dda057c127842d0a260d2c74f85ad1d9e109c1d188530646245c5b6434b98b60d2c767424f9dda1d04218864b11ea216c213415f9dda1d0411c8ecf07460c8c0af891516da144c21684311d1613fc18788b71b69057e11882391d9e08ac62d916d049e10b4218815e849f45b4127854b13fa17b4658424f8c1a15b42b491cf1b490516776834b1d9e316c1d18323028a10b44fe842b0a2615b45b6891522f60a046e584270462093a213c3fb1d150a0646b917b088209040bf9310828b3bb40a2834b1d9e316c65f834b1d9e1d04140839b9b96090499b8e8a850310bc2f3843107460cc419d863b00c618ac22480a3097616fc1408231045635ec342839b05ae0bfc1d4809a869708e41a5820510ae23a46028e8a86970c3c74542818c9623cc44f815f9b6a3a2a0a2ceed0e82051462d8ecf02be372c129c445091e10aa0afc441050223720a2c61d0c1e152c4fc407b81d200d43ae814504a6018c31584e50a6e14ac417807b0462090411c815f06460e8c6e381b582da2fd20afc5370a562fd4289859d02bd05b6222842b0982010462381b482bf18d4247842b088a37440af8dd480f70514031862b09ca163c03d415f8cd22f1203dc0e9006a1d7412985370a56144c417863500c618ac051807b02be0c8c17e830306961d040b6820511ba214c8bd8dc711be245c04284450c8e1374215868b092a3b4a0b6c0e90e82018c315832305fa0c0c01a882f0652081446e816d10a6370c8a188df088a1034323842b0d1e1254751434b9d4a0ca476a415f80f600d43ae85370a56028c074814504a6018c31584e50a2620bc31a84271d4a3b5495b86b516be219442e8303050e227c8bd88d70ce20bfc1e688310696132c623835f007e1054236815e807f10c42208041007d109e5b68915123e45ec8db83fb04463a1a03dc0350eba14dc29580a3091e00d41d183230eba14dc29580a301d2094c289882f0c6a10ac2188445099201ec14d84271d4901ee3a0807b11e2192a213cdd10c2e010c6688e9087273c045cb8ef884a7144c12983a3064620bc7538ad9053639f45b48eb884a73b5c11c8ad901aa39f20b6c08511d645ec0abd1b7040a088c18183230ce10516074863b0c6a00d43ae852b0a6e20bc031862b09d20dbc1c981451dfe22545e785c502ae3a4c187816d1dae08e48b28043102105b631a8eff061e07f41d1833b02da10c420b8b77096e228411882870d0a2e044418d911cf905b6215816d049f473c115416d8c56093c1298cbb0d0a12649474145806a0e4c3ae80e9094a1d04417836f09d214dc28985e3028a10ac21884171132227446f88e90c9633d411c9264828b144c29b882f06de178c274863503fa018c21381570d1a2b6431a81fd00c618ac0a2832305fa0e9c190840506ca05b4020414596da2f1448a8b1d0289178e3a084e903fa0e8c03d8323122a2f1446c87110dca0c3c3c586e1028b20bc7408e6916d23a0c0a285e28dc3018c4418b610bc719a474a44a581d200d41c9875d105e18d475284a50bc63b5230bcea51d6e1bbc57f45e38c6a0e8c1918b48894b13a429b882f0c6a18ec031862b043608e419492b70d6a31fc4328303050e227c33882ff0832105c1e6846d08620d2c2158405188e0d7c020861702da0e1c2528878872713a43ae8513006a20bc31a80e90dc208e42f183931d4a374465b92b6872703a42d683931b851b862748035105e03a43708ea71ba624fc74946e1806a20bc274863501d21b8407480350e1201ec48e8915113e236467a830f02de37023aec03500c60232384c82b1b8d178e77f8dd308820a042f146e19d4a374449f8e908d1b018c31582ff060230641ae83f30641090e1a28242832313bc0b8c5230ae503a6317803501d23a844f38ef1034e010c51540e98c5e03a401a41458b42064201ac109006a05c45458b59012e13bc31787d7028a29a423f88c70b5f33a400041718b5e00d4084863502e23bac62d8ea514c2232a0b8c5af02e200d4084868d18763bb2346c4371192316c61d8ea68b5f05c40848c3b1dc505c601a810902e23b6c31a8c5b1dc23a743a084ef0a464ae445f89170b5d05c601a81090c6a10dc0b881a918b63a7c3a084370a520374454891b0b5f1c2438e4171886e3bac62d851f1d4a2794040898f007311b40218a5c806b0424031862b02e218d401a80971dc23bfc21b8c5b1d4a14a434b89e50d762164479846d09d2138c27285e50a9e46442b4815f0462090401f822b008200e497c846682bf018c31582050406192418182870d660bfc4188684806b05c408480351dc618bc77a84370d2e2164479875d0c96081432483030dc21acc314815f0ce21bc4113847f0d1a16ba3aec23102bf18bc77a84370d2e3214640815f073e39f4518829b1d710e7e5f189c91df500d63178109006a0e7c3eb469780c618ac8e0889f110a108a1cfcc5b1d3a10dc1cf91c1113e))) (q (ReplayFast.packedGroup 6 0x1aa41c987228a631f0458744dd88d6118c021808b88da022a265c59517e9130e2248499085631ec2b4853d0a6e1324231858f0986028a264c4790af1130e2638920894b19b44c944a389e2467a24ac32923a24a6438f4449a34218ac5ec84488913245c46f874109ba19143d286b30d5111268d0862b093210ac63d8569034e3024251859908be164405184c7111a1ab42ab8447875e233a0c1c04d0305109e026804f1e59104e11e864884b7096c04d43e989de15ca1d2c42b085e150c261439f8006069a1cdc4990c5e2f4c31086bd07260e6c391862d0ee219fc23a84790856111c051439b893218843178c7b0e5a18b21c9c499165610ba1b7c2a516310d8e123824901350d2e145804910b646ec5e8420984120d8c4b8842c867f412c277903885eb40ac2779024859f1064447889b060621c462981be852321d44368807113e45ec03884150032080a127c2df0df101b6006821480cf019c4b3806b14f5019e033806d135907ce523898700ce2cda0efc059035e018425085bd11f203240ef85a482db06f415283e882bf03fc51c414587f22afa074c04b1ce1037e21b861a814f13bc2448bb6813b17b4061408d807e18d43158bd901123b0404680a7013a3afc290851f1d323b241a2806901b21ce41d388b4813b0234684862b17b200fc04e80df01d2288c31440e9807e18ac5ec814481bf00fc3158bd901123b0404e84ef0afa135445e916d1059029e046803f013a18ac5ec80891d82029c75f8bb7117a45b421684311059029e01f809d0c562f640448ec109de2e443e5408d807e02743158bd901123b0427787cb0a2602345c88ebe811b144c01f809d0c562f640448ec109de1f2c06f8e99011a2edc45f88bd228645b446c816f014e37147648ce10f2200fc61d8ebd0a62179431a862f01d20c8c111823102da0e92074c0630c560c0417e877f22ee1cda06fc03f013a18ac5ec80891d8218d431782431d92029c52f8910814f00fc3e5809d0c562f640448ec100c6274c18182fd0646154a046c03f013a18ac5ec80891d8204445db88c519c218ac5ec803f011227243348ac11d8a07cc7654089807e18ac5ec809d0f96022475e8c5b1d322934764808d014e037c1b780e91d7e0e8c1918bc5028b19a43338ecb09463b12074c62b17b200fc0448ebd011a037c2b38c5b149a0dbc74c8ec9014e1f2c20d8aaf237a153c33486670bde3b2c3f98ec481bf00fc62d8e99149a3b2404680a70f96018c31584e712fe3afc557866923fa3b2a053c0630c56144c29484e712fe3afa046c03f149a3b2404e87cb00c618ac271851307460c8c5e28669102e3b2a044c03f0c562f643178063011a3a640538ec9196615040448694814f00fc3158bd9011a3a6404e80a70646037c27f8e8481bf018c01f862b05fa0c0c4178ebf013a1f2c67a80df1221029e3158bd9007e023474c882f1d7e02743e581450a260bd401f87cb013a18ac5ec808d1d3220bc75f81450a26018c04e803f0f961d044178ebf23fa3b2c7428ab11132227444f891711d218a43f7871a811b00fc3158bd9013a1f2c0318111014e3b2419480e902be3afc046851306de2db448f8811036b010c000415f865214a40a2c5d71a5d03a61948111007e02743e580630c56138c27285130bca104c5b68231047a24746e291c11a5e3afc29581b4814f00fc3158bd9013a1f2c03187ed1d7e029c27185131a5e228c8b68aec814f18ac5ec803f0fda3afc3e5862f00c613a405382fd05221ce428991d6814f00fc3158bd9067e0c8c3f68ebf09d21f2c21b8111013a18d407486f1082e203c23f889922862bac11280a7053e39bc064829b03c903a601f87cb0c562f643f68ebf086e02740218aea81bf227c576409d807e18d43158bd91d8d00fe074803f013a18d461d8ed5028a08e447580df0646088c2b18b5e81bf18d461d8ed50472018c31582fd060608148b28853228609ec206409d806a03a431d8635007e090c0af809d0fda3a7a04ec03501d200fc0af8635049e08e404e82cf0fda109c3f68843049e0d2c11c81110c7607f4031862b10a621648a1881f230a0c8c18082fd074e0c0c32687391d16143419084ff1b6a04342028c4706ca10c4089816d0856010452c8a98813b051447a834b047211040b7864902fe23ac429917b0ffa450c010840d0d1e466c04e80de859f057c12782390c6a18ec031862b1b9614f40ea82cf10a6450c8c2832305fa1f9438642cf87f637020a2c85b236e0512127cc3b0fda3b3a0afc15f09de30ec12782cf0bfa0d2e44c88a12286216c0a242cf89de30ec6e38441048205bc48188b1113e09dc314424f917e22f48a1917b22da05140b78dc682bf30ec31a863b10862bc442c8865122218a40a2815f22fe49942778711254622f45db84d50a261d8c76c82cf02f3199c769415f89de18ec031862b05fa0c0c32687110e7222f449e414580c618ac11c918500f705e4102403f8c6a03a403d803f0472051477f8ed518b60e8c75283230a46298495c9315117e190c5e0414581d200fc11c823100f600d40a284ef15e21d04031862b122224743748303061e0bf4743832318b62db42918e80828b3b5c749830f14de2bc445e839f0bfa269473e403f80f603a401a803f028a294c749414595e2018c315885911e624741028179169d00fe01a807b0c6a) (q (ReplayFast.packedGroup 6 0x16e47ae80e3835e128425240af815e3d740d784a108da038c0e1c5df1db5038e02788fb051615a2057c04f1ae235d411c82a50b72103476d886510ba177c0c0880d22f6235c23f90f9016202bc10189c50c8e0a040e182d50972038c14483071a0104261ce8063147222e40848f610b723b7a084c39d00c6205c45c8a3912fe0e7403188b91472086c08481d10b723d920e8c59d073a018c40b91fd0ace074429c879d0992185a4bfc4e9043604242dc894f83023d8c4a78f0a87bb0f7487a839d00c6205c45c84e91dba025c4c48fcc8f8713243368b2a87bb086c0458ad922263dcc2ce8825073a40ec03181eb037a1eac289912707ba1f0a4b7c33305f925a61458283040e0dc41818d4c92ab386c4aa8f3292cf0a7c2ffc1610bfe35a24aac7df1d61252e1458bec927f0a2c196493d84621baa49ac0f70f2124c61878c0a904b1b544124251855e0942493c34b110124968a988688df703dc36b83410df62f5a490c47f08621c4248ac371124e06fa478c4390f45227675a889d1c3d2376440915110b608161b8820506060be2467c6cb06a1232e70f8cd11f4922f61a08c22916f0c8c5cb47b78862248a195d14322a61edc111822106460a7c1958a790d6122d602191689167237c47148b197360c82457ceb5113b1f7c79b489b9e7a226c71248858da6290c180482b89e23e6a2fdc0f711090d6e1b8835a8a8b08e441541c58da60d142a281c50bf644f244dc7df1d75224603483451485223e15389fe911b455c34c487786e221da442c545068a285c89e4883854e465243cc4ef0302416243bc30323d91a7647b869c90e70fdc8f8486d8ce2210c0e3485784622492429c51f11851fbe475885b046e01ec3f7437597a64bcc1ba4747850e17343a38bca90870fcc4214847874e210e1c883f50641027e2be809e907f3cc470c87df1d5d20b61818794905725a491d48278862180a412c53f06f603e44c1481f847226123ebc2310fad1fbe11b89848fdb147c36e47e5874646823ebc4310b991cae09a92ef02710d264b98349027208c4395477b93861dea3e5d1d51179047e08f89b28f4b10e462f40b3a3ca02ca3cbcc3b22791e46369834317d51e2e115822d053e0c8c1638bf3172d0f8631491c104c3147c61e42438b9a47340b540ef962241ca05ac243227901d60068261265601d493d83e1016a03ba3bdc1071fb51dd621c81a883e308dc4718085228645ec11181f1041d1c1631b8846898f131c32e43cd8db218e418d91e7037e1c141e6877b0f420e423b8c24d13860c6c7ed81bf13464a323b1d21f12a505ce1a18173038d1d76126865d18860d523acc38d013505be0b78af516311cd607f86d90a7e260c1bd47338a7a178a396c665058e20fc475471f863618e436691e70e0a1d641a08775075a0bfa38dc6d113351c465cf86210e7e24c2386c871236e289a384c51309d2475a209c47f08251c0e1558c008df728d417e4607844610dc30346f9816e03b2374c53f01f213822dcc28b0b710d3e7518edf0a523bea0e6d32d032d044e1e18113039a0d3a372c84d10c91b861188c288d6b17cc3de46a9a0ea44442c490fa8d2b19a4811468fa36a088a346c42b0862317a0f1c1e3026d1a2e21d91af1631194e15591948c9f193c37d464d879e0afa322c4ef103105568c88154836f0edc0db4643891e125c0fd45e78d0e179c34245eb879e17ac1c8461788c617be2488c1a8bcf18bc6bd45e58926309a2f1c6d901fe262a2ebc0f9236516ee23384690922132a019c03302790b962de85c309c101f617284c500fa009c07945ad89ce1384365880e8b2b1b4457e87348ad3216440385688af3003c93b411f923a209c08f4569a2be3f2a2b1c2a70929155e19487ce82db0ca40b645318992309429884668a97016c23a854380b607dc233447588f211d458a823e8a63123c26544dd923a26ca261c5e50bda118a24cc0591405122614f91f48893366c0f243af80b6167c408439f8a460c3c27992e9240506e607b81d700ae2e240c682f9076206e21cdd1b72376289a0d3d1c7010a09c457d408b8116016c0d3408b866a11245798c7b0a26022c1cd8f3d1b22231c26984f11f550e6e2248499066a133463d88b30086144c46184990afa118c24c842b08da19a4218922081170cd424c808b18f6118c2be851315cd022e027849901150e4e1bf8d26866b126426e84c3089230241cf84990afa069c021805500b6117c2158c7b0862144c2f285a50b7e0cd41cd86370d0e0a1c1c98017075e14c488c912522463bbc24491008a6319a41bf807f10e624d43b787a519861ac21d7d08120f241f483f86690912238a1c9c2f1066b150c26181a700aa112402d8c7b0bca16942df845f075e0e6c63d8449181212645798335139e0e4c360829d0d0e18ac62d853107ea0cf419082fc866b10ac2b48da50a96323419a86a88a971b4c18082fd1626193439b4335866a0ce439943af8892069c02d84c318f617942d28499085615a42df845f18122bcc1d786870c560fcc64686b112de30ec62d854a87e70c041d382fc875f130c2248c7b0bca1264215856918122bcc1d783a907fe0fcc8f682f90a960d0429845438892069c02d84c318f617942d285bf0b761264215856908be015431a867f0d0e1b0414e86530e05104e58c8be108250e4e22484990d5a) (ReplayFast.packedGroup 6 0x156c0278035235a20743f3887510ca022c0e786d707760fac23d86990d731b5c51391b10cce0c8c7da8a6b1a7d0eee02791ad103a073c7378f071e8e13c453583ba8d33210476243eb8db61b5c01a808b039e4684513866707d5156e0e7804f214e3d0475f86d712f627ac152855b1226219443a91b106460c0469f837107160c0c61a827d215a0a1c4e990ab16221b043ab455b9e823afc85486d713d606ae33380af90ca21d45134035806a140401a86b9035602bc2ad85990c2a0154301805502ba013c37086988dfb27ec4e546f5887221ac376cba91705156e02a855b0c07180c23f846708da2422301c439009e2e0a2adc55b02ba180c0d784a123fe11b41c28e511bf2013c54a46038b32180c3768e4f0dae013c15387e70886219403191d123be394a376c5990c2a0574370c47d1a6d1a3e19485290d1d180e0ae8e0b009e0e1422687e70942180c43286e12065156e2cc8055165e156c6fc86d7009e1bb40d791ff08da2a54728459980aa1bd4233846b0b32072237ac055093e17940e484588ddb03dc3b68e4e8d7306ac01a80af0e5e1ae236fc3fb1ed91ae656e805511721b7c10786b88dbf05740c146b980aa277c34cca9b1c9904c6152835b090a2034098456981f2072a2adc0f7041d06ae01a86fd03550e1648087de8657354c44c41ab83560cac01a821b039e1f7c2ad804f0ad106ae01a8055015e06ac29086f4835706ac37e8034835700d402a80af13f62acc57b86ed077206ac7ca432b806a02bc38580350dfa0e1405780350d3201543768731009e1f748a1832b0d721b7a398c04f0fba450c35c8f0f111a3c4235cc21b054a0354206855b0d723e42385c5210e150e1605783850a4200d4385c0550deb27ec4ca4385806a1bd405741ab8d9e03640348345070a0c841b48b850e6e1ce43bf8535039206aa37ac6f50dfb27ec02a8c788deb1a6402a89fb0dda477c31d8af7012d1bb602a8f971742083c35c8dfe8d3301544fd8ab2827706ec09d44a98afa11fc8d441ff854e25fa01ac731015e07fc254815f009e1bb400080350fce228477388650d311bb60af8e8a8d331a6491d894f1dd100d602787e710ca057c36b841b0dda3ba4153835b044a00d454091df06523bb2376c63b02be06bc8d0846d152a299a1adc87510ca0a9c1ad9140895307fc398805913f62b1c0c08a6085df13c45d74223887212a48f541ff8e62057c0ff872f0516011c3f3917110b221d440288fb05de3f5c889894f22bd083e11b8439109a21644328223041d07fe023873100b202bc000872f03fe067c02380011566073c2b48af7104a08dc72c8e5b1c1a1bb440a913c83ff1cbc0238001115a45c4402805902ba07fc088890508fe119c235846d0b321c2c37741ff80b2011c0008ab311421f9c43a81cf15ee07fc4128fe51f223f8c14582ef068a1bf47f041ff8336011c8d6881d22e220142b484f10462105c8c0810b086207fc09f806f0196010205ec0bd0de925e636b82a50fce25e2169c30305a525e6432887523620c8c1458a8d1f6e09f249fc3031a7d1cc6057804f0e621cbc4d1893f12f221da49fc6cf009e1f9c42c8865132624fc4d2c06323bd268e3978731015e268c36a804f00ca21da4d1c04f0dae1f9c42c886513260a9449f840d1546474488b49939ed223ec73a493f854a46c420683231dce24fc17e498b80c60e7243bd1fd102e144c274915b233e11fc2368b028e6302bc0278001118e15a411c872f131621dc73b8a8d0606036489e8f2314d21cc243bc98b015e013c0e7841b234221dc01a498b8e5e013c2b482390002468446380af083600d404b84ef1312160c7f2493f86062a32385c0cb127d0f7602787e710ca30a2057c72f015e0f7456c804f0fce21944fd88a1118e022c2fe870b13163dec34c8f749317260c8d0470b8d9218b43858239012d260e152840d012d25fe333840292fb025c8d046ed8fce15a443a82370dda25f46e6493f851601c2385c04f0fce00048b2885911420c0c10182870f361c2a2b4c1cf0ad112e62788a5487bb12e40578181127e265c23e8c4d0b2205748d086d71a6e018c1ee804f00b2174a1eed10707ba391a49fc4b90e5e02bc4bf8059234200d449f8982929f11b40d744b9815e12e402791a10fce21940c089a3012e295c7b144b9809e1cbc8d080350972018c145898b10ef0a2c5ab82a522c221d443b827c8973269405784ef234200d4031872f132612e44a78f64934b46840c08035012e16e47b149a380aa174a4cdc0590d7a12843be49939dba12e47af498b957a3d7a25ccb57151a219418184b92361260e4c190ff130b0a2c55e49838942142c0c0890e92ff057460e497d85160bba42ec23701a9209611c85698fce459443282238606088c25cc3231a7d0f7602783dd12f91296008800887bb0c0c1dd42d58cce0a9c8aa41eb9eba1f7c72241d18096143a0b6c23901a902be44380ae82130e7403191fd0a6e16743d5881716c20e1c33b848f160502be39783dd015e022c56c81091ed608e4152840d10ba45ec0c0911b07f63f62084cad9011608e42ce8825073a018c0f588b90f56144c0848f7d1e4a39e4194828b16bd04262dc8efb02da3a8a057c3dd021243dc8d080af21f6074476d82d5189a3d7216ac2a5081a219442e85df101a45ec23f89c502620c0c06c902483a3)))) (q (q (ReplayFast.packedGroup 6 0x229c456843123b646dc05882cb1e6902c61528c372362222c05882310646032c0dd8135007a29dc69f42219d623ccc2dc86d7041f477483c41238b16044401a803f150a1b5c091859d03960dec2ec89568247048c799401b80362c0c297853b0991048e8368eb1066a18c201fc03f164e048a043c0cf010e198a0d6c415083210c4274857a8247121c0918f9b090e048c1079051007e06b40e787df1c2a10e402a850a841f00fc05d81ad8246121c21381ad20a200fc0e789df1c2a015437a41ad890e048c796808b20ae073c36b84270885048e243803f024611c40e787df0836015402e820f0446380c0d68521129a2df430041ad8c76073c04c8e030a42088444e81ad078508863338b3119c2181a107c1cf0fbe143c0e780550dae083c1108df109e212d2287c055039e1f7c2878598844708dc11186f504ee069a287c1cf041e37c41778e230a6a0d143a6895e88e300fc091809900ba121c0e78ad9107e0b546269070844301544ef820f1c39048e243803f024601540e7847113be4a546ed884d046e088c37a886504e20882238c1cf00aa01346c886f513962bdc4ef83c39c3a47fc710412380aa048c1e18f3101163cda1e1c6d7009a36443ee8af72286260c3164123932e15f42ef847f0cce048c8cb81811e71048e33382a7009a087c3298d9101aa1f74574850f05120f0c47e8235101220dc091888a807f11c427e8487007e3aac024847100b2000443c8ac68817144c20544718b1600fc2438f2d0ab600fc24385f31b22035446388a1046221e42c1905b08e227dc82a8a2d20b1156e243803f0ab63aaa2f9c03f090e17cc56c84fd20a117ce2c5803f090e4144213808b0abe415a2adc1cf0dae2d5c0d5403f8ab600fc27eca7109f900fe2ad8059090e17cc34c8eaf1d060bbc01f8eb88dc309c4206403f807e477a34cc059093604a474145f38ab6121c2f9804900b21a6437046ed90b6272a370c001139631e47d14699809218ec02c800115ee265456380970a3e13c48ef8fa88c0f388c1dc8e208c03060471045f38ab6121c56c804905163e7c02c8129065a128483845a7890a48540d544b58472181c25a86008ab7156c01f91a08b17016c07d85a68ab7156c508805b0b4617cc02d80f50b4d156e2c584870092156c3f388c710b223ec34c86b91e323cd48ff8a691e711ae602489788d3301243f3885911f61a643978f348d3301243f3887510ca0a2c15291b104fa0c8c1b8892e8be703ec36b838f0d3217cc3c44699a42e0e3c62081968ca7013415287e08c630a2c2dc821f0cce194a2d3ca710011162e243858b0dae016c02180070c62022c34c85a71cd91a6636b82a50fce21940d5840d0ca71cbc84146319d5e176679885b923ba41ba2c5c1cf0012121c538858a8b4f0a2c1968f368b17156c57b8ac709e206047d3455b9b22000428bc0491cd9142e27889be8917142c21c890a890f13340714471834243148ff85cd0f6e4322237cf4101163d1a1eec047009639ba1dec29f1b710eee31483a1918a470428f86f684eb000455940e3806a05d402c80e307421b5c13a80650fbe180c71543a181c609d40ba8059006a3b04023872f216210dc376804714090d6e21c884c81c70e840e786d704ea05d402c8035009e27ec3f388ad11422acc1ad89b7217e42ec07191de8743073c36b8175006a013c00087e706b6228402c83a1035e47fc236847b08310e8663c8fb484eb05d401a827515b242921b7c47b135d09d601a827515b2016485482cd894204a47d74275839e1b5c3b641ad89420ef20bac03504ea0eec39781751e8600d420d8055009e1bd46ee800b22ce31120bac72f077609d401a8175216210dc0d680631542282c8ef90b6835b00d40ba90b10dae057421b8055109a21948d8836f064638ac180800b22ce265c1b8857d187d05d636b805500ba00d415281cf00961f9c000917101aa219443a883923620c8c4ca8ac7060213c427684cf06e209f40ba82cd074221ec0d643bb84ea00d41dd8f411e8611bc7a2803501163d1c0e789df1bba08f41ee446f8dae47fc1f5c0730c590eee13a80350dae0eec1f590a5011642cc156846f15421564405446f8096110e3f381aa8823239438688ea87d7012c01a87e710ca1b5c02a81cf03560fac04589df21760dbc71743eb9b222bdc0c090aa87771b5c0258275006a0eec852808b0c5a42cc03184428777015402580350fce364436b81cf035646843188af72156022c861434d854e22948a4919484eb1cbc1a6803504ea3b0401a90b1086e25ec4508417051b060423d42758e5e0d340e780350dae013c13a8f451936327c7378a05086e27ac238846f170628f41ad85d9091614548c94275809e1b5c0e782751d8610dc1468ec5010228f474c851f1d920dce62b91de851b4c8c8e0835a84eb013c15286d7039e25ec4f580d5115a2284432887506b646c45138323060234fc1b8827d050e09d4166828d06e630d41dd8d43217e214c94885170b0a160421991988777281449d8a2d08da098c8644373809e46b440e89eb10ea21940e78fb509e21ae21a6c04f0e5e00d43ad83bb21623d0c76090a50dae022c8598667054a34f469c8fb113d603548d68d110ca6219443a834d04762074191837106f20dcc51382fb11122a8418188cd101610448c084870b4e162a1ddc72f006a) (q (ReplayFast.packedGroup 6 0x29da0f4c6d903c2366c2fa859f06f607a208ac3290222086c07f86d9055a1e9c8c3849510c2144c8e5826903aa15f43b7837105fe26f416089dd022a2aaa0bec11b02fa1b84851808b213a25d444f824f209e167c3e88c511fed093e08d86e102fa428c04587cf213905f608d86e1011603fc36c85e317d62b544138513064605f41278b9715aa2934809870b20b5093e56a90570e16403a0bec66f20b9046e36c91dd023505d61cd888082db14ac2a5411b849e05b408d83af01fe1b6402682a50cd205d43c4871b210d046e0b6824f02fa1b842dc808b01fe0134298853d0f56163c2ca919d023514c683487cf21d905b6370808b01fe1b6429885b902da44a43b690888a63093c0be86e101fe1c6c879424f81fe1b6412786690822093c3348403049e19a4370817d0a62022c07f88e311d623dc8dd869920ca407403f8691051649dc769469985562ecc4948af9051611fc2ef8eac8b73167c3e8805b04d214ac23a424f81161b840be85310d3203fc36c85b9049e44a22dcc6990dc2022c07f86d9047216e40ba873b15923bf434892768d3305f43708735204514c64e385308c0f2dc48e287bc8a630134169808b138243ba201c59f0fa23fdc236860682fb1b8404586d9149a178c56a852b0a6e05f4201804b0e16411482682ab06fe4652201c8270116423484a86650a6218b402a8927011105f636c80ff17d60cec19185e30a6e14ac289882715aa2934045840302fa1a645cb8fff009a2b241bf874d11d645448dd834b053e01fc751822b050e0724351417d81161b6482090470cce05f43a644038e16271c36c80ff17d60c8c2f18513104e022c847804d0556199c7d58cd1080638944ef8eba906703fc36c824e83a30ca40e8470d855a19948e341fb8b3e1f440fa89f3092e07ea348c005000614fc4fc87452416125c2f0859f0e1a132a2e5c47f058d07ee34885cb03f6028c29584e0904f0a6c31640a9809e0a94054482586fe44fa40acf2f1ce20a2c44091bb00fd2036334861e901725c432e47e1a2d2010c00447cf8cca28223dbc84305f91e261bf91508ebb03fc36c834c8eb3219443a8b6e8a2346442884757842e47cc10c421f843e343406a463b8a262e5a2fdcbbb0c510ece31d83b319a237b45cb8de687673c5c5cb8f1085d70cc419d85fb01360ecc175474d978a410c5cb904a8e8f2f147bd8b971f051cc662787588e4f026c1588c488dcf0bfc37383008e3f4c4c3c4411b83aa046c214470d8aee078a093d01106963a9203ac127001a01d4004470b8bc6296c2898a1a879b03fc1e646f9848a1d7237bc24d0e3d165604585948ddf1b4c448417381fe05ca371c30f14dd0b6616c8c1687bf1c9c1ef40d38da6034a2f0c5e124151b8604581088bf7479461744c189821be205ac5fb016917de0fe803487bf17dc1ef46b98126004234cd03b172e40fa347cb971e5119be7a68b692029198e8208b691ef118ee6f58cd11e2918c63f389748c3f0d2c475460789d226ba300c18121850f0e1e190128be703dc80945d98fbe37da2d0cc6918da47da2abc5571d19156e5808b3885ef08e40d3827704f60bda2abc7df1bf5143e02489848a172394042887122f625a2280c23911c113f618189d288e311c411b81a704f609dc6c244df9c8a1f7c76d44d989d20522238c47122d112d611888268447000411144878f0219bc3c3447195de09cc26f44438346160c28f8431117e20cc48b847f0e2110363cd840c87a327bc3378a82871f1b241e8435d8b422c2c5b19217071e2a241ae840d8f3e0c821e3c4f10ae50f0e28f8a3c8107020c1214223a2c245944508222866b1d0426c402d805a138a196c04b05a71b8c3ee424f9102199c1cd422384621d1a107c485055a1a720bac2a50472275420683030c3d05be2e6824f173d038e1878daa807f10c4945403581c61404071815f01c6262c0b780e3006a072c02d8f2d01c6072c02d8035007e41442ce86d509ca13a4273851323ae00d407181cb00b60b2c82a403f806a038c0e5805b0daa167401f821b066a0dec3d590571fea416c33383290f9e0f641b88c1882df038c36a803502de01941ee887682df05bc071803f078505be0ba803501c6167475f8f41214e0a9440882691fee000c274856702de38a47d7819b181a035440e8231021604fc22741758596038e0ba8035007e038c27e905282eb00d401f8175041d08863338a62841f162c8294123a616466a058c6e1040500d605884fd0162057c01a803f0162016404c81231d62166430a860d017641b41118e1b12aa083c0728d3701ee41e44b086ee841f183475880991c362554072800b089a2cbc0318a85007a1bbc8ef823108fe1a3c83f412395ba0a2c56c906d1f4207fc83d81af08da0f1c83e91ff0a8a41e2058c0b10a0200fc01a80b10246162c7994123964e015436b812320da36444e5820e824720f419a907b0cce0a944ef89d505a6386a058c58b016200d401f812304420cb427b8e6d009221da196c04d0d7226d443b412382460cb479883c3866a0422196c59d04360cb44da8eaf1d2e0cd43d583d91d6a306475c866706e2155a196c5b90516087c33382cb20de0cd48414123a0da3ac40c1833505160cb483d40b18b1600d401f8111150a048c110859d0daa139c272801b0396144c274847f0006010c8eb84250de2) (ReplayFast.packedGroup 6 0x429c85d80fb07ce0e6c7a287df14c63b0a1f3d0a71c5a10e462f84f11f650e6e01a90c1090a0a9c47582c707361b4c85f40df81be42a421b8aaf0c0a239430d8513201e21c48628069068a0dc44dc91bf1e8d037e07d805b01be00d485788eb236e18a4462889f18420f9c7a09267192a13f627885dc87cf45f447488e510e223ac1f3839b237e0c8c36986cd06e20be485684fd2155101e369839a81bf037c21b8aaf0c0a229462f8513064613c44dc8f8887bb10dc55b42e5a59629fa06fc0fb05820a9c17283dd0da614f406f8f4a87bb0f741a6804913be39ba1eec39b115a4c8a172c26708a614fc21d8b5282631b341a6405f826210bc1d790a52166016c858843700be38ac3728c2080bf016c07d805f1d82012454d4131885e04c401a90af20a220948544131885e04c48599053055b00d441290b8826310bc17281311e8e415c0258537217504c601a83dd20aa43047a28485055a04c48068407058e42fa098c0ff0db204c21eec3dd0a4d14de21b840287bb03fc4ef843707ba3cb475584850be215721eec3dd0805149e01a85271e9a14dc71a4527904a149a29fcddd0a7b121434945279c2a3cb411e870c85cb14f482a80ff076210e471689df05ca3b0a1d8d18305ff149c62f413780b220442c780ff0db2177c23e85e50a5e46443ed8139026e0ccc05b8177012647ec2e083b105fd14f602c89a88a6f1214156868a8a63415485d8825218114ae02784028a2300d44128e34885f10bc1d790990a0b1d4462f849589e23eb2222c84d0c5110be3da904e885310ec51e4403a33628f48b685b4806303fc36c85410062139a1e6cfe303023f9a1d9cfe903023fb2141c28b05050e0e2788fc886f708c45a7433986fe2152196c32317d507ee21881fa8653312c04d42d385b208aa12cc7a70ac5093e11e91c683f723ac8db8329256e215c5e141e997a61c8c310417d96e21ad4217416d8a262f2208fc8950f3a121a084c25900d902a627f8930806f2b6405486d901fe07a439981090a7e093c01b4109823e04240be80ff0db2022c0b68f37211e3ffc334804d03f641943f380ae83f7042404580a90bc6296c28983230e0a232a08fc11f02121ccc0b689c11e5e3c645988f3a823f0424399817d0152178c52d81fb0a260c8c38282d313823cec79e8f05023e376a169d005172e400a084c73303d203fc36c80a902ba042429f8037806e0dec09b81d5079a163c28841098212022c169817d15be3dfa169c08b02fa1ccc084832d138e012c899904705a643ba196c733021205f404580a90bc6296c28983230e0a013c19683b31e490cb65b48ae4821305f4084832d01fe1b640278631069a3d6a196ca311101042607f808b015204242f18a5b0e36013c28983230e0a0cb419c868f1e550ce604583b2865b02a404585e301fe1c6c19c85790212296c19185130e160cb219cca5b138618cc126928d0ee21d8419c91750cb90cb6027832d022a21bc43a8917136627ac753432d8cc6413456482ab0e9a454418d8794806f093c41780f90a7e02a403a875f0d2227e43a2884b0996078c3748a77006e085a172c04722d1094e1bf8882849f167c02d85e082db022c2cf87d101fa05b447782e50c8613820fdc08b01fa016c0fd415581fe1b640aa41d193861cc20bec6d517b202a208dc1d30fb904561bf87e8815303fc054811502361c6c7a5411b8b72046c054811501fe1c6c04580ff0db23df43b68f3a82371b6441381150152022c3998f7d01520454370817d0cd21b647ac91dd022a02a479d804f01fe3ddc08d8ff709d2240c6f589df124e39f208dc0a9022a2b547948a5b0646178c29585130dc2022c08d417d9eb629347c241158152106c08a846f02fa074420d80a9022a11bc0be80351e9a199420141d181fe1b64213834c82fb02a408a841b08de022c79f85e30212296c28988b71e990456054811502fa16e404581d115be3cda0e8c0ff0db219943f788e510e207fc3d68e6d0357277c6ed417d822a1b84054808b0db23dfc0be8f3d0b3e1f447fb837b08da13a41538f2b08322bd48e8417d81521b8408a808b1efe03fc36c876c822b02a437085b902fa1c3c04580ff03563d5479b85e315aa013c1bf866914b6144c29585371e4a0c8c08a80a30996141478883b31ef6277c42a8e78822b296c191808b15aa3c942f185130e1e04520d5c0ff0db206ac44b857d04d2144c5cb832305fa0c0451a8997102906ae07f86d906e20c04191863b0bc505f604580ff0db23dfc7ad85e317d62b5441385130a5614dc1918f2b1e7a013c333817d1fee13a40d591dd1ef106ae0458747120614146f68253014505f6387808b01fe1b642ce8f5b1e7a178c5f5804f0a2614ac191811b89960456247842b088a0eca054c08b01fe1b6408d817d022a02a42cf87d11fee1eac23684e9218a106444f81aa8153046c0be81d1011620cc054905683a304540be80350236022c07f86d9218e43343d5859f0eda417208ac1e901fe04542cf87d100b63fdc134818f032e14ac29b83830392171a08ac1d102fa046c0f4808b022a093c80785d70646241a127c17d03a203fc36c86650821045601a870f0c0e04541969056822b199408a41d1875e046c0be80350116431c0f480ff0db241740e890150a7e0dec348813703aa03448c884610cce27542658429088a))) (q (ReplayFast.packedGroup 6 0xc409b8ad500be0f6409884bd084e027a25ec03107b21b6420d829b0b3e09a4289853b0a5e17940e4831108fe129c25e84bf084a196c32f88a9115a1cfc118891b236e186461490a087b31b6401a859d23fa0f6479f85130fea48a41924131804600c456a83af0262027e04f8600826f178404381368763385421c83b08c03199c851905d054e013c33745e180b200448b3409f8db2199c1a680011c4e413c85088ad127210e41bf87a70846027c3b744a580b212920dcc64d0849068e2428a0e810f167c04387d08047008c0dc83df2166068c8078001118e29a486185e103020bfa2f0d16907bf01340248f470fbe3b120d1c0230372277c76280490bc206e401190b3068224d461190c5217610dc30082ff07be068a300d0b3126a431428f834118462abc85d45e1a13a00d406f43df89de18020dcc02307be06e42f080228bcb18c485145e18cce157c02485e10a42277c55a8e848bc3277c2f041b98372008c1efc9df04423b020dcc41b037224d4156c78d00bd06e601182ad00460f7c4ef855f009a01247428ec91cde13c428f8b8b03710f7e4ef83df02c9171e58889d887bf0d044ef841b171e016c1ef85278abe144602680491cdd0f7e0eb809c873712148ad42ad93be05962af8131809e179204ec135027a053c012809d0a8d01e602d89770b460eaa011c0231c5e42cc03c900f1a3a0efa03cc0231c5e10e4859841b0262415c02789fb147a01e4450851f00be248c86283b9218504c62c582ff0b1638bc21c841b22d201347a385f500be3ed40b284f10b8d037e17f916880f31f7451e87fd0a26147c1a490c4804701e401180df1c56402c8298439009e28f429490b70f220ab484c40e78872377206fc6670736037c70a85111c4d037e21c8131009e020480380df01cd0e6e3c8839b0f6a38521cdc4390262013c07341319fea20ac1df402380f204c471590530872013c3ee9171147a1ff443885130046426401a87ad2171008e5bc813f00460b6e118903c8263199c0988e15009e0b6c71387e7006a0a9c43a8af91c690b6e49a8e330a3e2ad46f941318cce106c21c82db00be0e6c0008a3d1142144c28f892302621b4c06c83450e7a04f409c873907be056a098d0a1026243221cdc667009e413c01a905d1f360594278839a85b710e449a82db0a3e416c4fd88a112464324683852685b724d421c8a3d009e186c82d407980f20b6a2dac4390b690b6e2c5866708360b6c715900b217210e4345909900be16e485b83b90d1d1a2e3c887a3216d0b6e2c5866708361a4402f82db0a4233843458e351c4e38c412c83b91c650b6e33382db1c091a4633387910d221484670868b1c6a38cc71886cd116e2faa348ce0507c2404a345c66705b50f0e508897708fe11b497e42db88720b6c55b8f8885b710e45d188ba81cf02041e1407981ce162c20d85f500be0b6c03c816508fe127c34c83230d1638ac4a490988d171a4421288690d151a4645488ad231646dc5a686908d33075c94b89b88d233eb485084f10b050b6e00880ce8373075c8d58a7f05b60afc1c483d5037119368e089c881cf199c4fa8f431bba3c1c21c8ab680f3033c0eb805b235629fc03c80e70c9a0632347d0b50ec63ec2345c51f1c6511260018a9f08920322337c7dd2286454461582248977131425d8a7e8cc70dc419246438646296a31dc1bb0a262a42318c5a71e9917d61a081d713723e1c96045f38a42234a2f8c0cd140e1f722f2c0491d55178e3db83008bc3298c74c45dd81f609541a08d070bba08bc8d3876105860c841c482f88bbb03ec12a834103ae4b044dc45d78b12258a2e3c1a321890e6e2e382a70bae068c1cd905a8baf0e6c82945c7a09e4264850858906fe147c3ea45c18e96290a0b2c6ef01b201a43a7874b02c916e629482588b6b12140268b828b2b46e403f4579869a413a2b1c485258514c6369837380ca1e42053c0fb0f21017e02f80a7212e06d601a8669215d029e02f8531036a1d4484d8563213219a485180a70302427a053c1cf2136232480383732142147c2a98741064624fc053456381fe14ac2a5c669214514ae8fe8709102d06d602f80350a5619a486090b9086e3eec27886f1082e11fc45081b50251150602391ac8a5700d433490c1006a10dc1d7852b20b914fe26485ba8a63104c333909c882700d417fc6690cce431a02fc05f05fe425c01a90af082642947d78505a2fa462c2788991135e4c7c2be846d12d64142209d097006a42bc1d7905106fe03fc8538faf0c52227c8be883b14123d0403081af0afa11b48c792e51d7e1f7c71442ff85fe017a203c43b08250bfe203850505fd101e17f840700c644f4003862907ce0e842f94407880e14c47a28fb30a7b01641be453191d618a421b884d00b601644fd8f2c880f18a444f84070a4e186c21b87291f65101e20388ea8a4f3ee451990be885f43341bf905a87cf18a446285210d4e1ada17fc2ff216223ac1d789fb20a90bfe1f382ff086e18a4475842f1e860164426442f9462414a17fc43705fe2aba210c7b520a5104e209842087cf016c4d440df8da60d3202fc42f006a037c02f85308737013c3c4405f81be017c3da905680bf037c217803500be414441290ae80bf037c217803500be0e6c443905c873723943148871113e1eb421b89471f35037e217805f01be) (q (ReplayFast.packedGroup 6 0x12fe4d49030831f0274933807d02561e4402c818f092a0f9c25488d1177912a63349128892b2b2429c418f8f220274933807d0046016424a89df031e199c1f3418f8cce063a24ac0110bbe265c23f857d0cce362428383df89e246321dac04912950e5e5318ee6831f1e4425f91a50d9a2fac19d833101dd02763c8805924ce0d040eb809d0be904ae3c884951a0e04ac0c6d26700fa008c5fb862f0c52470444f818d0fbe177c23f818f16ea3f7472989532241063631491c122fa246c47580110a8e095c611832302ce0d2c77641678a52266406e412b8f22499c03e84951a0e0e5c293812b0fbe177c4cb84a907bd04ae933807d04a21e4402c801123ea095c61182b5066204ac04d83230a4218bc4ca8829024206ec0b3818d0afa32441da898f09ae1a1c21888bf08da198448b873f0e3a2f6c7f54397892a341c2d385df072e265a2d3cd070f22499c03e8023092a094402c801118460c8c19885790a42265441481210376059c2be8b948af3199c25fd17d11d6462c25f834b1d0103be09580ee8a8f187c74f4539a08a1ca47c94527a08a2b2416287668a0f37bc1bb885e8a0b202c32f44bf897e13c498344bf858a1d9c1a58ea6892b0d0461185f488f719a428c407d80b2128415c807d035d10868d483df9fd639844869044872f11fc2be817d91da05f21aed17d23161f4c4c88f8c838b147c30c419798be1d9c21b8e5a8187016406180bf08d5064e34988e3124a39320c7ce0b206a1d8c7c7407d818a01f4115417d89aa362416241758c6e041c3414167832e064c0c74141828216920aac94d10d22f1c70d414580b203240618b3308c9050602c860f093e4b32019c60b0c2a151c019403f82821a2401f80230cce00dc1ae87b520a10506344803f006e008c85786650db205047a0815501fe05120aac03f006e1a2401181411e8242bc07f879102aa1f3c82841558db203fc01b8ad5026d05160ba9096828300fc01b86890046059c828804f028205f484b4141807e00dc3448023215e059c828837f1f5e03fc52690ad02821f7c75f84210afa09a47fb856700b22b54525854e828300fc01b8689004642bc52690ad0f4e181c0b3905106fe013c3328faf1c522b548048155028227b43c484bf028a0a7c2be91bd235505f63ae803e82cf0ebc01fc689007e1b5c282858b006a2b640be8f3f2132413c7d6849500960aac0e78667110246348a8882102ce0dc448c810e82fb221c344803f0df61e5c2c590531f36416c7fa86671759037e5188506807f00fc2828ad913823d0a01fc527007e109c06f403f872e149c16082ff0a0a071401f80fb07be141478384110d9a11ec28686d3054e3ee43d3817c87bf195c282417d82fa2daa01fc0fb092a3cfc02d82ab009a00fc1ef86d31b22231c381919f09aa0dc4236857d0602065c2328497188100fe05a90a1058e33b401f8c5e838b03ec7a690a300b60134000834d0d9a2bdc86540b5838a02d212cc52304b10e5e0e785270a5a1e442bc82ff072e14e4866842f20b6349c7a54397884e405478d8ff520260dfc1558589072d15e629380fb00b614b43c882ff0af214e44e08f4a8a73148c29c8beb064627045cb8f4c8af33e2427884b28a731b3423d8aca8a5b0d043fb92d5108a453c17c432d8d9a0cb2293cad90a0b008c281858b110e4142281c023215e42947d786650a0912f607d8b8e88ef2e04173928e888b00d484c4421a31e24dc49943df892a401c56590a085cb0b9447c403187ea00c21e8d1f520190ec621c884d12e90b2e23b8498850b03e493341c981fa167c47789f3094e17b42d64031880a0ccc2e3402f808a17c2011c023005e1b5c032402f804603fc01182ff01f6073c21040238062008c017881723fa13a428991d7059642ea0b9c437013d00be01882ff005e27d47a3402f8062008c17f81730da245a4027804907be415c7628e2f0b3e10e4517853909ca144c29681c909d20c4423f802e82e743148b4804f07be415c717808708721e8c80741658872027e471915308464ad462f4087810e027a08fc6cb0a061c4a073c6d5244613941e8811e8063008c0b286d9050a109c018859d23fa144c2f082f323ba3d12018c165004600c40738285084e1b6425e83b1090a111450785270a2614a413481d520b605cc2bc4527855612142d387c5209e1e4482d4445897a1f3c7fa43b1884e199c78d8f2d104a1e244fd8f3f053e22b43c891f51e9629147a242858cce016c2cf844481cf00c40b280230db20ec421382850a4e16748fe851301ce178619283710e3e071a293c3b1084e12f429385e1090a0aac5078e150be233da142c3b1084e072c25e85270bc2121450782851c29178621384031bb9149e7028ff51e36121408a8b4710d112f682e8f4d034640521d8c66700b6167c7fb826909d2144c1d8832506e228a40e343b18f4a3772073c0e71479059601184bd07621f7c0b244e79fee4b8c13443b1804612f41d844038872100a222cff704d213a42898444897f0dfc4fd8b3c8763199c44383b0897b167c13485131fee13a402c8667088b0214471916d22a60f6620c842508da11fc23241378b3e139427385670a9e17b4477413188721112018c031026204da1d5c3411522071c2898662826f277c29341318062277c0118165013f01642cf81d707561f42018c0230836) (ReplayFast.packedGroup 6 0x22844568a0c8b5b22b448f85ac8c033c5c73f8b551f05095e8ee82571846090c392816a8a2f013c28b45f1a382246c2d645e59b222aca2f0c66902610ec61d88de28b9719a4731439b8a520e6a2d6c51f2586248494841b9890a06e22d3c43911de1f4423f846d13010ec61d88f708b3332843d78c10848309046508743254d15e68ce89228a8f10e4728453988723972293c03f08dd141e6028acf16a9140e571916889fb11041208123808a048a121c2570486308a26fc05b097d048e0668122897f364457b44b7811600dc1e643df80962b821cfc03f1e8d0b4e01f8fb4831f00dc1ae412f8cce19a4898407d825e01f203fcad900fe063c56e807c832710dc1ad824111e64a9a0c7c193031e43dc03f858b110e41b20c7c19300fe1cbc0c780590b160b4c03180f723be12dc1cf818109be016429483df097e3f5c83c9115149e3b9a1cfc06323be1cbc2c58181073e137e83f86fd222d0e7e294839f097f10dc37e86bb20fa13fc7d044b780b2127e54286fd15450b4e03f87910dae0b4a1efc5290b320e1430a847f1a6e2dd48ad846d1146013c8b6923b20f10e7e83c884f1c99064e03f8add00fa064c24f807f03020e7a1e5c6e31fa50e7e25f87910b161bec1e5839f2212221c83a439f8a460f7c33390ff220e0e7c7e743df8b1618a446284d70afa265c60e850b176e3b821e5c58b097e1e44816902b204e40a47fc8667009e021428582eb9d3a277c1408e0885a72fac16982ea832701fc56e807d093e1e4403f84bf0dae162c02c818107be064c3339127225e423402784b70796411225bc6670f22058418184ef0dea10dc73084b713be0a2c77d41938b1645a43c8804f03250f7e02c858b0f22026426f866704ea012402788af07bd137e02c83ba897f1e4436b825105d62faa169c0590b160abc37d82d2893f01fc24f8add00fa0d7224fc02300fe1b5c032807c892b495c114414382860ba404944218dda30421efc667211a387c3ba908a87bb008c1aec03f215101fe56c807f025e0d745fb807f06ba03ec0319169009e41ec8368a85227a420483f89c922fa14a48e0891b13662abc61e832320f2308c70d43cd807e42ca1dacbf722d10e5e01f90c686bb073c03f41858a3e1484753412f85724b6c03084a1235606146de812e867322dc04e407d80fa499a184d10525ca392a150c66907690a0e21c8dd084ab298c777418f804642920bec66914c505561a0809c81c71b345f540c3861e2d4203fcad900fd0276117822d053e08c446e407f8f220274933807d01862b8c0c780e321fa41b487d90f70f4e0dfc44087e3237615f403f828b132e3b6a071d26700fa2b8c071910b1f9e41c42c483de81c7499c03e8ae301c61aa41ef8fd281c7499c03e8ae300b202148be916d2316038c5d284fd1f3d038e27e8fd481870274933807d01862fdc07187b520f5038e933807d01862fdc04e80e30f6a41fa071d26700fa038c0618bf70046027402c88e30c52454c0be82550fbe265c2ef857d08fe225c1bf815484ab02148b688e510e209541bf807f112e0a2c2be86f31dcd095630f8eb082fb016451291188187499c03e80e3013a030c0be91330cd209520bec51f02fa12a43288bbc8187038c04e80c30cce095647589fb0327421c1ee8fa88187199c28f917d2316030c8b5899681870274933851f22fa462c02c80110186135c3b3857d08d211b45db84f1185a0f32061cb97064608b41178027053e172c061418d86963aea0bec7291fda218c7d2412b80920a0a071c09d24ce01f4095818f01c605f487e906d21f643dc1bf8749112d05f6933807d15c601640be818d032618bc4cb85df0afa127c2d285bf18060a1c68387d31fa6275c886418da052442c88490710b12013c08b417d84aa273431789970bbe11f40bb849f0d8e1a1a071d26700fa04ac571809d002247d414f80e321fa41b41bf8c1d22a1038e933807d002204ac0c78ae3013a016445e8d0701c605f48858fcf20e23b7c19c910681c741d43548fd31dc6038c886417d95c60a840c9412b825605f40c64305a066393c478911c82fb027409583050fbe499c03e89970bbe341c2be847f02fa1082182c305031b341c0c64305a4ce0044611832304ae01f401180590c5e341c18284950a420c241d0891d02ce0f248a991011df10c268468feb09e2103a182c66707ce15e2095c251013a499c12a89cd01360d04611822f0022265c2ef80bf093e4ca204ed26700fa01643c8809d02562b8c0c7830506120d747e790f7175a44221aed26700fa2b8c1ae90f51f962204400892b0c3e137a1aed26700fa2b8c3c8835d22063f4c44089411c92277c1a58ee286bb499c03e8ae30fa62b2c2be899711d613c41a58e888613064c8144305a4ce01f4095818f15c61e4404e8d07060a441c81490f716b64422182c09d1a0e499c03e8ae30f2201640c983051f9643e444084ff061e20841a58b5109bd0c16683926700fa2b8c3c8808522fa0a848bd918b1fa64434532899105531d2477142a19596341c487419395c640bc7c6902519fe33ec81684f106ba1e9c4d78c5f11c633b42be85d10afe11b4257855511ee119423f869f0e5a0a8415483050611063e28190a882570274933807d00b204ac0c78bf7097e1e44314819313be0e5c28380a11dd9141e2948aae832700442ef847f0325))))) (q (q (q (ReplayFast.packedGroup 6 0x74c397829f22260dec11540df8b16060487c911b20fa030e3f282ab0646046a05ec127032e02f406180df01c606a427782050cd2146417a8341126a08b47bb8231184637ac47f8f1485eb3ca43c68f22840b3e1449a8f2a8353073c0d48341126a421407085c71f0106a69168f2681c7147c07181a90eea10dc102866919c108167958f79117a37b2071c51f039e038c3348629238230f417a820500860eea17acf271bb21b344ef82a11cd5038e79580e31f05037e0e7834b01be250c53488c7000201243c88deb13be39f206fc34b01be19a430282f5012e44f206fc0df11a23c5a1a5c70f072619bc663862d0cd23de436680df0106308c4a18dec85eb3e046838f7681bf3de46838f82818702f40cb812705ea01342d8834b01be030c0e783a1126a137c84a43a18f22413206fc4ef0db601340e7857901be10dc21c8791225a095c733434b818601340e785b1069648b4825434b868224d484280e10b8e44d217ac04d0a3e0fa402682f50b620d2a102c66904090d2e28f804d0002265402d922d21250bd628f80c3009a28c42d88573147a22b4463843708720d2c31686cd067e399445e912a818714846c888c714d2030c17a86d30d9a305426942f585ea18b2061cd91118e29a41c992b9138e18b427886cd1fe102f60cb81270116073c05e8f670cd2030c78f8341210a038411685c704623d8c2fe8f3100b62bdc04586588187022c0e7922d1ec613bc1f88f3100b62bdc4108001009239cc4ef8de101863c2a05ec197024e022c05e83c907410f2e70c89df1d5d0f2625f805b12ae05f483b4377811648b481540bd86ee0e84277815d009a022c2d884bf233e15cc817846d0a26421405e8a9081c70d0407143a1809a022c2d8837486ef271c026808b039e0dd40c887912221065e093858b18aa468437d819706ee0e847948f1913f622b4463834a8743162c1c98f3b13f622b4554872f1eed0e4e2908cc7012e064402183c886ef468417a8d91115a231c450834b0df63154397922d207e28b4824434b8a3e24ec50a42f59b220b7645688c7155229a404b41178a4215cc08b8a3d22b613b42758433090616320cbc6fb18aa162c04581971eca3cc478f804f0322197a0cbc6fb0116065c62a804d1b22466c463872f245a409c17a902b09a61b8c1bb4197811646846c888c7032e022c62a804d23361cbc9169103079644320cbcb212571049e1d982dd024e0d2c3d881cf11c6454c0cb8f7d0a3e30f46f389df0c3e39e20cbc2dd024e0d2c3d88629113e073c1c987b507423cec794861f1e2a39f427889df0bba1e3c0cb43a18f6218a48b4804307410e4e31488c511c6454c0e79307117645a427884390092375c4ef83931cf90d2e1a583b3839e1e421a5c9c1009a1f9c1a58b7322650d2e6c888c7115a013428f85b112762edc345912885bb073c3c8812705ba0d2c1d986fb1e490ece2c5866707661ed479d43b38cce27248e088c50a3e1d9c67084d709e215f41d98f0f23fe1bec79343b3886e30b463b8bc68697162c33786670e5e3cdc55d8f7285bb27041a5804d039e479436b8d910fce21641d9904517ae05842ff830305860b7416b8a8d267a3bea1d9c8c70eb6147c2b98bb707650d2e6c888ad118e2aa4534897c824f073c3c881cf024e0d2c7b28f610ca23d9c4ba8665118a0f7c78f861f1ce6277c6f08f0b09e24c7c2fd8f310bba3d7a1efcbad1e150d2e1a58f7d0b6e48b47c0434b86960f7c2a986311e49154e4e48631245a2bc479343df8f62148c1c98d1319d90e4e29181cf15962eb422b86cd17d60c8c5cb8f16869746841c98f7d0cce06047c0807309de39f41a58ad687271bec1c98f2513922bc40c08f268727073c36b8beb06460e4c0c085231ef6154c3978f728727162c33389c9175a29247824127839e0f7c1c981270d2214b4816469187be049c1c981cf009a2b8c0aa8205205115663489150840b0d040e7820482ab01341558bb30516055481785591d391a4642d89668bfb16248cb412787be0e4c0e781270d2248b42fe46918a5a41122fec63120922bc44ba904c824f0f7c1c9922d024d140e2898bf1058d049e0e781270bfa140c33487ea8bfb14b48214127809a073c33382ab1102272404e834b113e23141a08127124610c421685130672319c3a48ea8824f049c2ac904a8a0718c48234393809a140c6c88393245a30e21c9c04d1b22228446385fd022e27042be922d025e298c4cb8ef8865b0e4c291888716d20cb489843df8d220f7c02686fb0abe41121efc58b039e0f7c36b862d0df63ffc3338703010a0dc446c8a3f0dce2a721efc3df0df6221c81443df83021bec44383df20851a462c58d91118e228434886990bfa1a4c0c090908d3301342af91088d2701343ee83df0fca0c8c0e982ab030244ba348cd91118e01343ad8191257227041d9c4f1076518ee33483e687333dc414f81830f110c9633382ab090a2f5c1b883990c760c92347c6670cd2423a2f8c6290be245f2326c3710c991a2e68391308cdf22d41f3466396d20c8c3f24661a342018c4ef808c8cbf48b47b14205845a08bc118829f040919462c588871e6119368a89165053e24f21bad22d221d020e0418374840b02148a8917b0409070e1558bb3058e0a2c23f81c28ab31564163463181ee14b230cd1dd20a9182e4e390b88c0f) (q (ReplayFast.packedGroup 6 0x75413484e90afa477408b909508f6421a08bc9fb158a0dfc303912c81c71b6431680c300ee4774071811711d61b6407f814913be0224150818c829300dc31491c1129a108a08bc669212a424c84484370d2e247408b411b806e09a459684e6822f190c5b640e380960522059c083075e020c07f8791009a020c08b80a90db203fc05980e3029a0d0408d8160829b1b6407f8ac9208e05941508e0f13be3a8a071c1e10756038c3e7814d1101038e8018a97200902ce02686d901fe00dc2ce881723fa121c274856701c602cc2a7414d9462401208bc083149a044405480830db203fc01b813701fe045c289852904d247f42be89c1211a44cc1bf8ac4822f013408b81b9029216c484741498db203fc5b483230ce2046e0e383f306060e448b283cf0531045e026811101fe00dc2ce8817237a13a40a484628153020c07f8791022e020c0548ad5006e40b436c80ff018640bc334837723ba409c04282a105d5045e04180a9022e046c093c343038e315445583c50db2209c316839116260adc78e87370c9e1baa08dc04d0db203fc01b811b104e19a483a837f158a252c154411b806e030c8884117810602a408b86d901fe00dc413862d023641dc3348b0723ba41bc04282a105020f2a08dc04d0db218b407f81270cd20dfc4a5811b1589049e8cd86d9006e0dd48ee91050dc63f5208dc57d011a015440841178e1e030e1ce8ad5006e167427391bd0f721fca054c083018602a408b80ff0f2200dc56a902c822f03fc01b8ae315aa055481440a9822e030c04183af006e2b8c36c80ff009a02a41e28343060619340e340a9a21202a483a41178186020c38781110db203fc01b8ae3009a045c2cf805b1fee46f426c8464822f013408b910b20e216541bf828b19962b1208bc2ab015241dc16382a108fe177c75740a9809a252c05440c38106030c52686d901fe00dc2ce81cb102e22e48fe8487008613a4071902909ce3a7426181158516199c23682ce81c717140b086ff1129030e52680ff022202f601b859d0396205c8fe84e7008613a4059c149098502a602687e710ea283c08a847f0bbe3b9204ec9c7009a147c0f68d91013a247c3e487cd0e31027628f8963151e1f7404081170ae616142c08481104610d421c81bd09e20532041c0bd013a022c0418f5d015214c47b740a981163d740598de301863da421b80a91e4203dc1a0908501c21bec4ef85c701c5030e0458f5d0166378c3878192816710e40548f210df63dc4334861f0262015473a40a981ba22b44fd8f330b16046c7b84083817a027406180830152013429885b1224902a62c58c5520fe28c4450872f245a445c8908ab11fb9020e061809d017a02cc0548083245a095c0718055093e277a071c0e30cd220347738eeb1d3e10dc16d84da81c740e488c91231dde0d0421b8741051608b411888d50405020e05e809d018602cc387804d01c6341c0418d070b623954891822d046223fc7ef40e3815202f404e80c301c603dc1a080e1045a08bc1368813181e4cec5bc872b05f2061c25e81e708d211f400840a9817a0274061870f0152049c0c9cd070485049e29480b3009a48b409387c70bbd049e0938669101a2abc7734127809a448c777828b12a23f7a054c0bd0186027405981931a0e049c294804d015219a43d1862922fa10c48e0891b131a1c42054ce5501523f7a0c9c529245a049c0c986690f462abc49641939caa0cd488c4127a246151c08dc6690f4502ce2c586fb01663fec39780e30cc23e3c527922d2069038e7058439206248b481a81930482015474f40b38fca14a456e91e50b160134191833116d2038c330872705163e841ff8951016641f2071c72f1c3641e419a922d20f9030e026809d011602f406185b121f9030e026808b2342466c509922d21f21b8c7e5409d817a02747b5866701863dbc1a180e300c603ec27b822f23be0e62071c09d017a030c3c88f6e818702f404e8f6b0cce030c07d80df830645a2061c0bd013a3dac0618f5d0cce037c30f8e7500aa277c1d840df817a027406f8f211ed61b5c2c58bd703060dc433385591101037e04e80bd01863d747b586670a52037c7b887a3172e2abc21c83231ed2308c6f140df8cce1b5c2c58183133a2fb423f85df17b9030e04e80bd01861e5c7b740c3817a02747b580c31ee222043c5885b04623c3491686de81873dac2c581830abd027605e80c301be0274093809d0236038c49a83252239038e3c89036813b027407b8a8513f62204819409d81c62fdc0cb8341013a187c774805513be04c4727409d809a02720cbd033152e40e2071c6fb2066199c026850b0b6a065a06fc0c3017a037c071812780c644f45da40e3817a1e44296903681bf030c05e80df0c6240ca06fc0bd0186049c02682ab01c6037c07b8a850f9e40e206fc0bd17ee037c3189038824f049c37d9032832f198470541278b161bec4438ffa818702f4061812702361b5c2c5819706e644720cbc6d703460dcc83f412782221c3c09380fb0b162fdc0cb830513be187c7744127809a14a40cb907b16d228f419184370872049a0cbc04d0735049e7278c232225030e05e80c3023701341da40e3838643f206fc5030671030e05e858b01be01343cb911d20fe030c87d40df8b1602f40c180df138243dc83d8a31123e23d43ee87e50646) (ReplayFast.packedGroup 6 0x26820d4c39107fa0e4418b81a881673fdc40780b284873d7c2fd8de084831fc440c423d839e2fda108c04d0a2d081621d84da818712840d7806101860b92070d1dd094201842468621053e17a4391872101c107ee07a8b8e83ef13fc28c41cb800600140e541ed91b63bf20f3c75f0a8607dc23c83a4824b149427f812483c345a402181308387016c0e1846a83a712840f441c38b3607a20dcc81d230106a61ff83a90421068e3349040832f372c0988eda8327378c0988f5c831f3c9c3028f74831b17344b8816a830f13bc21b8a2d0de2228423f85ae82ab0c0c603414d854e2ffa0a4c10704b504ee81786412221049e45986488237499c6f641179baa08f477b41158c661be2071c24b0ded030e30e84ba816700dc27340af81ea17d2043c0f5010d027607f89e880ff426401fc07f00e5007e00f8073007e020c7a1403f80e6007c79f8035003e073c01f8f411e9a19a42d880430a22277c0988ddc807f007c20d8526803f027401f801f214a022c1e6403f803e01cc0579097007e022c84e40af80e602cc0108035011602cc17f86cd007e0e5c152804d22a21f9c1bf80af01f6415a059c035003e02cc85590af009a0a9433481cf09de1044475917d22a21b4c8db918b11d20dc485691b106460be4181864525461c543b284d08167022c059401f803e106c03980219a0e017a00fc09d00e6030c222801f00e6030c026909f09de00845ce90a08043427c36791dd14da426a00fc03501850076289832323361fec8b891db019a007420e8021003e087409f813b01550076191804523361fec066802f015a08740dd8b930039038694f816a8187106c03982ad00e6106c02f8023013a013406190a1219a0a9433491510152016c21740c38046182c2d691b70be2030c2a5851f00462df421885cd046230da061c669219502f624e86bd0c5e05ac2e685750b2613245f38c24815318a48e387d71099029e29481fb0f45027603980838db200dc8ee805e80e701cc04e80a701063d0c01b8f41004602a40618f4c815301cc04180a7013a3d0c01b8f410152109c7968f4b15aa3c6c29480ff0db219a41bf8aaf1e8a05948a884891bb902a60398083013a0ebc7a14083814e027403980e1010602f4852408380e60274070808315aa038a041c115013a01cc053808301c202a208ac0e1014e01cc01b835d009a00dc08883af20a2030c857866906fe046a070c0730046029c04e81151542049c80590850df60d0485c80e10b8e42d4292916d1f622ac44a98116824f008c56a83af1fea012c36c80c3202a19a41bf8165013e45447028437053e0f4208ac073014e04541d780230186013407f86d90222008c0938a310fba22b44118149219a10bc334811b8f122b1414f857d023505265ba8a1d08fe0c8c18083f323d227c41c84127a0b641742948669155e186208ac073014e027485b8529009a04548298a3d16d210e421b8323022f38ac61190b0822b01cc053809d216e14a4011858b217219a455790b11a0e1e8c21c82431c55038e80580372011029e053809d00e6038c0c783cc81c7029c04e8073024e02a604590a4814f01cc011841b0da6029c0938065015102763cb809c81530d0c36983f30602315449a91e907221cdc78e83f507ee0adc2b586eb0a9209942f686550d5d0276039809d1e96045479681171e36038c36b80a9072618b2071c073013a3d2c2668083022a3cb408b8f1b0a463d342c49333117e454c48b80e323520374554847f08621c447a240a9899a02a40414117839e01cc37d83411e9a2fac33485fd0d9a3d2208ac073013a3d2c08a80e3022e19a42c58f4c822f148c039860519c23d146838f48815301cc054411580e602742668083039e3d2c78d8bd5210a0d048d38f4d0b8e19a47a484ef0ece038e039809d099a020c054c68908dd0276266808300e60274071811520b602a48098117234228c416e41178096175c86640a9839e421437d8341219a469c33480a8822b01cc2668083013a038c08a901300b6162c31d90cc822b01345ea85b1219902a62e380a881c7022c856409d899a01cc08a80e3013a045c0a48073009a147c0a6867d0cd23fd45578341184641520a6d01506820bcc61190c0822f045c0a4c05b0bc9045e026851f022e19f433483e11c29045e4b68e34813b0274071c0730106022c07181158106022c039858b0df630c408a8ff500960f1c7c4411580e6020c08a83932341045604586fb1862162c82886632011038e4e390ae817b022c041c073073e02f403983cd00e6020c82b90c500e6073c0258631201e148c0c88573051a0cb205ec0730b1602ce17f89f48153433482d85fd2191020e01f80738106293404183af016601cc05480830db203fc01b8ad51e3e3cac33482a102ca39ac4ef8dd88167020c0618073010602a407f80370b3a072c40b88b915aa46f4231804309d239ac08a8f2480e702a404186d901fe02f403991dd022e19a4071407381061b6431680a9017a03fc01b8f67245a01cc05941179e7a3de44fd860681c71b6407f88e5010a23ac438917b13f605247368165035502f6088808301fe02f2059c2a11ce502a60418a4d01061b644138083016602a4071804d022e45a20a4c28b122a04aa08bcad50db24774061804d0cd214dc82040e3810602cc05486d901fe030c07185130a52))) (q (ReplayFast.packedGroup 6 0x426083831f0211052612e831c828b00dc02a9209039100664e88018827703dc09d41418c6e0a6407b80d3071a0422035d11b00d63f6209dc31312dd01d603a8e4c8237013428b84570bf1034e1c5833d125d01d688a828d1fad01b683f91d11ff500e68c689af007245a200cc99f0031007627885f8803326ec00c801d001a01b404584bd00ea2f340e7926701a60aac78b40d391ca0aac4388f110f5a3c1203ac01d00da003425e807500320504069863704be022c00087e7118e2284432875909e226441788efd226236bc6d99129211e3dfc20c8417226610fc28385850b0246c406a84af061a08ec8cc40d3803200740a0800d097a034c3158bd881a719a410f814880db01b400e800d0032046c59d80d31fe23f542778637227a2e747f940d3801a19a40a280630c660214155916d1e163c4c5168f0e80db0074006801901a601b40a0825f23361f9c8b681cf034607ec09d910b1dfa44c48478a2d09e206e40aa912880db034c00c801d0c6e003408d913d04be00348cd91ad22da462c4c884f10afa054c06a82310946105c036846d0862118c01e84910ff1054e7c28f67033a3e0a0a2c669001a087c31488c522d2010c02491671ce639ec5348e6a8283003408d40d380320074006811b001a034c031819681a744f433488eb0002012453080d28237073c93340d38cd2087c6768e730a3e39f200ec019003a022c0698bcd0236298c74a411b8b62012459d8e91093603ae277868c81a7007400c80d301d6022c02481ec81d7007400c80d301161f9c07580030236272489884bf1efd046e00088c709e205b426940eb81a600643f38101003a1434045821b039e499c160813b09e2398c77e8f7f164603341529129130e447c07540d38cd2006432b801d8032007408d80d2824b056434d411b80320074178817d05b9007600e8019023604940a080491e023b9477e866704ad050600087e71142272408b4125800612e4027804904be06a40618eba8237046c3348019003a0014001814102a616c40248125030a30747718edf1dc2075c1539197058e15f423f8144830b13c40f78eff0fda37420a9c00501b20d1418b85b1009a013c024818504a630740a98e72830b0d1406c80051cf63adc0a9c9b904b614d40ad4141828216c4024825502a63b8c12c8e9c82a713c40c281ef050633aa0a0c14100921e340a98e9d1b922dec76e41538cd213c44d481ef1de50506369834d0575046e00c801d00060bc408d4125809a012416d40bf818601840d781df0b7a02fc0a0411b89720134024837d05b5007600c8153003a034e7f88e011faa1dd41788ff2803b054c06980f724ce097c00087e71142007409d81179cc6442c4a99130803b18dc0a980d301ee499c00c825f0002228408b80d5003a2d9208bc11b1ece254c7c1401da27a03dc933825f2336206c3f38865000223d445088c7115a0c0c18984bd04ca03548d88231031a045c00e910f222241dc2839104803b0b94203801d240644aa069c01902a606a402480010fce231c06981a3024a018c3ac40d38032073c06941a99dca37544868ea8834700043f388c7024a04ee3ac862b06990496885913114d2411a069c1250c6e040428681530032086c89e8217046203540698f671f0637b43ba8f84824b18dc00c8153060606a4024919b10360004450910111be450c8a98313062e040489e81d5013612f40928265054a035410f8231031a068c487813a83470b9420380cd034614e44f042e59cca2ac472e42658c023cf2092c4bd0249097e026832e83533c047728dd504ca3aa20a9c019039e065a0a4c5170b61034e10c8297042e034c02c916700c206bc25081530a9a05243ab845307ea0e041b6857b05f213242cd81a88293097c5f4814885bb3a447448dc10eea3a4a16dce7b1ce636fc3ba8e7c857719a453182559b9e3b7c4868ea284a713c40f7424f809e012474141978cd21f82092c061035e128415d85bd0d621eec2d240199376267c00c406ba1ee1d8c72740198202065c0458bf70032003425e82ad22d10066080819701162fdc12a8101032e022c5fb80191d1637e47ec8049054e094c1278fa11fae1e340f38fdd16623e3a00cc101032e022c5fb8019055a0ed200cc1010a1a00640458e5122360a9c12791150f1a079c8908b3120690066045821b09fe04944728c5f10e210c4215849b091e0b040a680ed238e261c00c8dcb00d62c5a0cbc101032e0b6c7ef90fd22463bbc27f804905ba420400081b911420c0c5588c0722310b76080819705b63bbc0068637009203ec0fd926720723dc43f3913d054a21948e8912485b719a408082db001a03ec933810105560b3a0cbc101032e0ab416e8fdf21fa448c72a919d12a5065e080805b032e3f7c6fc85e11f95065e080819721fa448c7778e5512a62a4c450419780b604043348a63032d0b7608082db855a16c2167ca631ce907360ec81cc855b013c0248eb08557087c315841083df19a4092852519c2465c62f881b11b2147428a857f095e07bc1f688668553395472787ad1c350a6618992e684bf18cc189825f042d0a363b190f485031f7c43f8f2084cb13cc3e58a36821318dc084425ba65e075c9a042578ec637520eac293217906e60dc85408213026c0838108821f011c2a08a3d103a144c0cd81d504d213a42be810f105a) (q (ReplayFast.packedGroup 6 0x27d4475916913f6069c11b883f075e07aa020c02313ea23ac010916914c627ec60e8edb1ce626d404386d9026e1b4c475885b00f6298c3c68edc804700640108083214a0064011402589de01646724023803e016416683dc804300840128023008201ac07f81cf01bd01ae02080690d9a23ac0f8841113f606aa020c6cd010a45ec31480fb02ae01ec208804106a23c3c00e8f6880831b3407d8411010a45ec03d83510067298c73b4023804a00844719143010a235c8bd88e510e223ac00c8035004600cc0208c4d00d6073c07b847113f641ec15482a7016201b2035c6cd11c6450c042917b11ca21c431488c511d607c403d87df05521b344fd8e1d1c3e37c45a684f10646160c18085c11c45010601988eb003200d40358041039e298c4fd8eb080831b34042917b00f61ed40208629118a3ac47598e831d6a13c439d8c5f0b0608c42188a511d7101ae01980590d9a23ac1a8806b1352073c4fd90788067016436688e3228602148bd8019006a03ec0f8807b00e201743ef8033013a01d46fe8557169a0c8c18085c1077637fa04ec0fb0fbe1b3400c80350392393c72982a7169a47441918e0b0062061495f85648067016436684a106a200cc0e6407194c603ec035808522f61b3403d8019006a01c400c80fb010a45ec366807b00b2238c8a1803522d201d45a18e8f169a0c8c18085c107763a4a03ac4f1007101c636686db11c6450c47291cb10e23b9c7778ee9054e1cec5a6823504660c8c18083710b8209fc77682890f4e0c9c49985a10ed648e42d5406b810a45ec366807b03e212841a88a6300b23b9c019c1290aad008e36688e3228618a407f8165013e055c011805d189a1f7c3da80ff00b202643668019006a086c44d894d1c3e1e341538b4d1c460c8c01940238c52055c3668022808307fc150908e8067071c1f982c70bd60e4423f8d9b019100960108025006601048b4811b030501a61089168808300cc4719143010a45ec4758019006a1b6407f816d08220c8c112916913f609c478292051e7100ce31491c111c6016c07d81570066017404e862b0da626a4098884d086601d403489df008201c410785631cb501a64719143003200d40a6822500d627d4034407580b604c44d4805d00ea277c09889f500e101d602d862900ea287c034c05d00d23dbc053828080eb378c03a82a50151027607d801908220faa038c019006a375c6f482531bd901a600c80351eea3c3c7b482531ef100ce531862902ae00cc07080388067298c4fa8e74804b0084314889f11d601a4012803300e2073c238916913f641f40d3809d1c3612d46da407180ba01a402c809911ca21c400c80350fbe313409882a90082221c710889b04a637c2020c019006a397c73182531bf900ce012806922d2006401a8049009e093c1568eb704a63aea012c06900b2238c8a18019006a03ec012805d0fbe313402086d302620b2c03880590c5221342198131003200d4191806b07ce02dc0eb89b90aca00cc2b6823f0b36028a05bc019006a38446f782531c2501ae042917b11ca2c6c72a8df9186639440358e5307f6481418784ff10320a9c3d3832705120492020c019006a01a401280fb0fbe313402e88e322861fbc0208071969a397c7318dfd04a6393a020c0fb0fde006401a8069004a1f7c62680590c52470410d832306020bf41f98389064210141b482bf0f7e010403883e7058a00e2038ce551c1601ac2dc8e528083006401a8884804b03ec03480590c524704062926700e2044c19180410c561b4c09980b703ae04d44dc80250a264abc53f41339352239458d86292382238c15381ff01c226bc236846708fe109434f869d0e2e3bd2089c8e3228618a48e08b4d044a0a7c05b81d711f2030423f80250816109205bc08522f6065c31488c514c603849838ea2808301a4038801301f6057428680590132006410d832322d20c0417e83f30092069c1c4832101c208c410e840506ce26bc62f82bf13b611b4218843502260104553818b016e1192038c05911ca21c43148807094206bc23689af01c201241458071077a2c5a070ca612551031600c84a480d3238c8a188eb0c52006401a86d901fe05940ab816d06462d3403487df189a27ec70f406991c6450c00c86d9006a18a40ab816d0646089414f8b4d01fe059402c808522f6227c4758a4b02b2499c0e98061094206bc2c780c52356112423684c50146009409980690666038466e81ac83a727ec8458fa514ca3ad20acc0ff0db2006401a81d302b2373a0e9c0590942080406241499e662be47b840d7809a013c79e40b181ee05240e780d7009e02c40e940d7839e018c00c80350002228406b81d30f1a444c412911883a71e3483c41cd835e0d4423685451c9907261dc8e4c82af227c8e0805b0b3e09a47fb851309d20f62058c2390161008e0ab83510fce01241e940218032086c02f80210046477400f81af08da1b641b740d7886e08e44e2864b082e0c0c06b415781fe08e4303885b02ad06a68ee8e5c80f708e403d881e830b0fcc180813d137207741c8406981b201a40c28846834708dc0d34197a2363f645328ee8830b036403481d7074e22c20bec0591496074a041c0190436020a0b6c0ff10d905663f781ff0542398a0a4c4a10709042600681490c7204220aac19b12b245c20a9c0a50399) (ReplayFast.packedGroup 6 0x3c04549850f012e44ac89e85ad2269037e916866901be039c0e784f10a7a097c00091ad09462c144508ac7103a11b42be84170006016c231843109222d2c09f810d02160c3c780819b2125039e8918eef061e2a3206fd22d011619a402a8c4d0bbe265c23f857d01be43f48918f71061e01342ae82232231037e33484f1158e2c1442d8d9104ee48147c140cb8cd2199c5fb823d179a13c40658efd00aa1f7c5fc8ac68197143c54680c5061e18bc915812e819342e400f853d1f75027e04f809c810f3974043850f01aa37546268dec813f19a40458e4b1caa48b4732809f035239743698e6709de110a04fc669030e395201dc03b013e00fc039815f0076027c01f807300fa016401b809d15c60bfc07f86d913be18b431a862f011a04bc06289cb10b629945e640c58cce12a205bc08b0c6e267c1ca862d049a17340b592fb0aea25c4228872109221882058d08506c6313c428822c813f00ec4e8809f0e0a027204fc09f13a218dc01d913d1386267c316922d072a022c0c686d90cd239747338e651c9611cc72a409f93a218dc01d913d133e092c04e807d0c5a48b404586d90cd2097c7338e651c9639540ce8e00813b199c2e5408395ba47940e8406d870201ae1a38106807b08345b3403b8cd2027c01d803d00d6022c2c5905f20c21b548ee90630ea6001c295406b8116390c87190d920d6016c477859f01fa1f44041829b0a7e11fc23692dd21d21af4568844d0cb615c4270403d8076027c334803d039e277c334806d20d63b64024805b0116436403582750c6a0624879406b8cd2022c86c90f100d600947ad406d81160604036905f21aa016c56184bf1e9d01b60c0806d004a2b0c833406d80d6162c797406b899a3644035906700b63c0c563406b9b222284463804d0fce244433484ef097e0fb45db84f512462c148cf805b0a3a10cc2d48d170b1900f67218e170302016c5618e3f097e377a01dc03b013e00f43348e43030238fc277808b1c6e013c0128ddf146215e446384370b0638ec317809c807b19a401e8fc9030201ac2668f031f8a2b1c0128a311e1101ae03584cd0302013c02c8f031f8a3c245188579118e10dc2c18fc103423f1a035c08b1f7900f604586690a7a00f486c8f4f0302435425f808b007a19a486c818121aa013c02a8ecd00da02c486b872f0282434403590968163477c0d08c5680db405c0c88a4f21ae0bc484b403d8a7a13c40e7804f0cd200f44ef8ed903363d6c5188c0d09462efc5828ac7103a11b4218857d0006042c231813f09222d2a01ec4f1081e013c01e84cd0302143427881cf094600045df919b160a11b45638431103615f40018463092212745a5813f029e042c05181990f3a173a01ec18109e2407c5df806d086e40840d0901a8077027c334803b014e00f487180a98302013c7818bbf086e1cbc86d403d813e00f433480a9034a43a2054c04f086e2efc334804f1f92000427f86070d9643c201ec81703961b5445c8a3923fa167427485130ace0e748ee87c31606185c2488b990f3a1e043c386a10d0a1fe41d483c105be00f48eb8e3a814f022c33490d9219e205c45c8a3909d23b341ce808b0c6e18d400f90d513123ef201dc09f011619a4031803b21b20e74867403b80c619a404f803b1c860e7471c403b8cd200ec0d7846d009e03fc87180651336281486d403b80c619a401d8f5b073a3d4201dc0630cd200ec5d880f9073a408a01dc04f011619a408880a7007614a4054806314323f1a01dc1bd000a001c02787dd22b628f4404882308fe10c408e846b027e15f401d8ac5019609e405540a7837a001c00087dd115a208c0538425023a11fc233846b08da15f48cf810312c9029e088808b0a52029c054d0e3134a1422053c06314320e74879409f813e199c33490ef014e43740e7804101521f7c02c92671da600347e1909d05162b1c42d8a65040e29cc87540a98cce19a487780a721ba01047aa804d1ac635947e184a31b2246b4582846d118e2284563881d0b5225dc269841700aa41942e884310aaa12bc769819b037202a4304810b24620d4c0a540a98a26148421690d2808313bc02040a78cce19a487780370b3a1b5486980ff2446139428984e923ae43940d080e6813f199c71e409da3be3902043c239046e3972041c49d00b6332203dce07019e385a03ac019036901b6036819c80e319a400e406d80860bba035c30f0a0d01163b4846880830604875402380463cbc0228eac8047011c074401d80460074035806d13ea18a40388041039e277c5698dd680e345a432b8b3a80db01ac011801d11d646ec4fa8037011605342fb8f6b02920b540ff80fb1bc6277c73a406b803a02ec00e802300d6004c03681cf11d6216c045865709364cac07580710a0207fc7f040718aae3a3c74882f7138a1ea4441406d803a008c03580370116126c995806d0a0207fc889406d8046007401b8ee9111e3b9a035c03714c601046e586571b81010611b86788047007400c80230116195c1694023803212da00ec023004201040e789f500d607c4036801d0bb23c2a036ca6313ea18a44628e7300b23a2427884ab132101ae03585f913ea073c2778f630fbe45a40d18e4680d7298c4fa8e731dc20164520405d89420acc35640418042008c475806b00ba0102035c0ff01f627ec836405d80ba)))) (q (q (ReplayFast.packedGroup 6 0x116c4bd826315ee021a02ec667018500ee020807508fa300c22c86850c5e0ba44f18d610125005602080b900760054234846701be18b40318008807702e40d780410152060401a8075004a004c02a86d723422f64046801f00ce118c24880ed00ba06dc06a828b1e0600ea033c055008202a48d0808d01a600940098035017206bc0c080750b221184072868508aa1b0415e850d1e0606cc358806703e609e43bf887c81cb19ac27d40b98172117c22e8059008611f423680250dae46845ec86770cda023400f87870d5a0dc414f828b052209f205cd167002b0094009801508fa27440084015808201d40128013179606bc233846908b2037c2f78bd904ce02e434284550d421e0c00a815103621ae200ac041015200d400a40b9804a004c5e580a900ea119c23480df17b2099c0d784590bde18b424e8181006a1e7c335877310621aac05c89ab01ca15b400a40e5800a078c09e83610642353206fc62b08b61dda06ac0410152060428640a98b3a1b5407c801b24461394082849d09220e1c02ec44b0d09010601a807500ba001c02084cd006e205c00d84e908fe02a40578025128a029c82f40af804a251433390d28153010402e86d500b22f64039404180ba016402080af00e5029633390dc813f199c832404180ba001c01a80750082418433390dd0152029a043c66721d50106057805d00aa001c02082e3013d010602e8059003e01540038075013e015402c8043050e00d401283f707fe101416b82df0cce01047978ead20ca16643cc9063030218bc28240418cce00d4020808701163b4a043c667006a0094020808b1eaa13f40c090e50c5e068428240418cce0a1c01281810fce27ec42c88a11822021c02084ef0f3206348734087804a105c3c7843121a605bc868405d80ea15a4043829305be0b5c1718295050e199c01f8405006a029402e80d920c90176202803f006a022c02e87990302007c0c68023004a032476690d10b323d3a052c03f006a009403f90dd01161e640c090cf031a108486d40878ad200d403a80a5133e177c4cb803f08fe15f404380d50116060406f90610152433a06fc075004a037c83380f120bd037e0278f03160903562b4899f007e01d406a40d993f6010456340d5806a199c7aa8fc320ca437402584b8810f00d42b485df010e126c333899f007e3f0c86e90d309e202f2052c0af0149030e01286f521a502be36b80d30276041a035c33700d5029607b809f888e0a72043c1af094219ec33a877d0c5901e6238802480eb162c043805b004a01d417f83af17ee004c03c8097046e2f3425c84f104f60f8c563408780ea021c0398025003e022c2c58669013e436442e8f66813f19a41d7922d00ea021c0398025003e162c02d809f21c643c41ad877510b243cc06c878d06062ee4874409f804a01d40438471003d021e0128013189a030a03cc0af00e501d606a805b013e03d45c7899f00ea18dc2d18a11010e01e44f981d703b6076405284a703ce18b423b868119221de40ca40a5989e029404d879f1fde1a843c240d5813e016c4cf86670cd2032c06a80df01ca022c25c8fd481cb12e45e640df81be442c01b8bf681bf022c1d790fc81ab027c4cf86670cd2032c02d80c88197012412f807d1df9032637a8024817b122c012409f80b6027c4cf80250026030c05e808b003219a412f86f521b102f604580190147060455c80250786433c7a784bf21a9027e02d899f0032025c55c866721ba01047698a93158d021e00780f505260a5c0a9810680eb016c043897708da284423f8ab900ea0d7c1b58249003203d409c851308ea14cc05140918cd2438a043c07506ca09bc012824900320d7c1b58091013e022c334825f010e3f22051c02525fa4a14867409f80ea092400c80978cce19a4877409181ea159203ac019018e483c01286670cd201d476c8fc921de01240458087a1b2169c25c90e280eb03d401280131572168c508897700f227cc23f84790376075c0ed84c10146054400a8f55015a3b4a00ac0250026022c05e818108a614347818015134e2c3201ac019006900ee4248b40804b00ec00c80350076009403a80870ce6025c917408f81f2047a03ac0370cd2199c00c8074810f009401b86690cce00ec00c8087011e01d6863801f00ea31340d7809d1d9611b48e490c0811f19a43338091013e3dfc02c8bcd061e2a3477e800b08fa265c27c80e5011d027e3348667009a1f9c43291b10646032423f85df1dfa027c54640c9809a00dc57187e710ca46c4191865322b606ec289811916ba2b22048c1a5012102763178a1902f902463348673013a3de4152804d0fce1f74432880923620c8c04f8a8d22c23bdc143800b00aa177c23e809108fe1e4a04fc3030ce1027662681af1dee11b47f380491529021e01286690076006404e8e35034a021a012c03b013e006401286690cce032486340258cd2032c045922d004a002c02a8c4d0bbe265c8b3847f0afa035406f804d1e5636247b340df80022c1457b833f033e443a06ac47f011643f47b880d5009a157411880bd2231009606580df245a19a47ef866901ce13bc012825f0002467c58288c71142244c2d48bb712460fb42aa85d1095e03a4644886681d3466c40187e710ea21641458a8d04062a941858307046616344498379054609f2073c08b221e) (q (ReplayFast.packedGroup 6 0xd636c8007000200dc7a78043135247747a9402f800207da012c0010485008e0278006802f262c000851b22d1005600081728027092c5fd4007a2d200060178023006a005c020802508720054011803b234218d401780350026001c36b91dd00020204450901f145a406a020c0150046468431a802f006a004c04586d723ba017c2c5802520be434486a80170882010201dc0150b1600bc01180350116004c01d90cf20be03fc053403b805e008c0458035002a1b5c8ee805f0b16004c012803b2342418486d8b250876005c020c0250fce21644fd88f502fe240a01dc025002a03fc40b91fd09d2144c36e4015805e008c01a8013004a0054020803b08060242020c02f004600d404580130cd2436201dc03b004a00bc0118035002a10e4040403b805e008c01a8013000e1a5201ac07d00e5008e0178013004a008c04b803f00e600dc1d7805915c6180c3474023805e008c01f815f00e5008e009858b013e00d401d80a501fe28e445c85b30046010201dc0130b16027c01a803b0086016402a85b3008301140bc403b8026162c04f866701b100be08089d1005e2f34045922d0cd2001c0128f991faa3fc44a18fde805f18dc8d0802e806b004c0038667203900be31b802f006a48bc003803a806b0094003802f1592022c46084cd245a0b1405e843900862efa017c04b005e00d49168025133e04bc4868ae300822b8201ac637005e44f4025899f011648b405b8041004a46b48c589910382148429184cf1206440a017c04b099a18dc0098007002a025c8d6808b227a462c01a8509245a00bc901933321e1012e4cf804b004a18dc003913d00ba2fdc01b86d9075e2b8c609868f0192031402c843b0852352c3d8810f090a0d3a02ec637227a00944cf804b00022284456808b0c5a48b436c805d0872254c06e91208097010400a40478c6e085c10c829706c501163ee8809037a009406680ad015611fc139827906b2239c56240418cce19a4065403b8cd240e201ac02500b61bd4009866921b2199c869805b1586028a017c0130cd241aa00bc015002601340278049002e39c47568ac302f1005e0098b270bbe027c2508f2e802b004c04b8669009a00546268f5a802b004c33480491db1004e00c8079082601e400c801f043600d40458061094206bc02f85bd0f1a070c023401195aa00fa003c01100b20054012801301161ec40038073003e217404b40078022010c01280150026022c00088a1000e000c00c8637012e18b40fc8625018a11dc118824908824b943ec846d027e0f6c0ba40138cd2199c012801100b200bc039800303f20054021800700260004450803b08da01045e68017022d010631b80b117b20a5c4ae403b804a21ac01d402f802a004402c80550086000c03a8025005e18dc33480191f923b647ad906b21b203340cd843922e2048c402823106ad00be012801100aa005402c804300ea007c01786691f923b647ad906b051603340aa402f802201640354011805e00440208469002a01d402285bf009606bc037899f003e019c33480d680cf01e4033406f805e00440d78075002a010423480450b7e012c1088067003201ae03c801e80cf024425c86691f91012e01f80b10c6e0a5c3434041805e00440d785bb0a5e03e4233849d00ea078c36c919080230094017801500ea004c236847d008202fc03e8285009610e420a88a1002200643348ed912f641aa025c041005e0054012801308fa02fc04e846d011601d401d88a1183a0002020c47d08da00bc045801500ea0844020804b00ba03e40009219233e228421884e900762e7c2e68cb306da01dc3aa91750c1a138422d81e880bb19a487e404b88fa01d4108846d10d60092023c62f0c422fa42f485a514321f02020c015005e11e42368075004a1334020804725fa11fc2358a210c41011e23e8211011612e43348fd4808300bc23e8075042211b4012801510d6022c8ce803b804a004c3348308805f005403a8025005e1ec401d8ae300361a3c02580011142010423684c925ca1d7c0624041802a00ec571803717ee01d4347823d004a00bc3d8804b00022bdc0978013003611a4022857d0c2a176c2df88c30a26078c0ad8c870e0d00ee012801500ea00ec233847f10d20104456403b804a10e400a8075008d00be00a8075004a00bc01b8ae3087200ec023c46d082a2284020c6670cd227ec847403b802a0094017803715c603e42338469093211fc26589450a5e13a427186cb025e13fc5e6402f802a01d4012823d24ce00bc23684790076025c00c82ff046e0104571817b00361692020c02508720cac20a403b805e11f400a8ad915c6199c33480cb019100be00a8bf700ea0094233846909324b7c022847f15c616fc1ad894510b213bc09786350d0e19fc14386c5005e025c01f806b24d500be012801923d60bfa00dc4970d49005637d8041006a01d400a809f0076001c021805900aa16cc0bc801b08fe11741318087005e029401b881709d202ba017c025019a13bc8b8802f015a2c14402816304e601ba00dc035002a00ec021801b014a00d40c0808709de2c14473919e807700d400a8569014a00ec233846b08da15f497b8181010d00ee01a801500761e6c0438075013e15a4052804f0ba500ee07b8075006a005404f8569014a010401d8179008e017424b80b516c2) (ReplayFast.packedGroup 6 0x6945ec8077002218b403983a3008e01445f182b90662009c059826d0b2e0b9c97886aa819f0ebc01b8c1d000d00e601b8038819b10e421b8dcc81370abc15a809a81970034027402d87f214ec0164027a5b62f8c15c80d106760b6453e80270c790196278806480df01bc90240c9808e3b5a002c005165101160028044818f00142f140c5800a0612016c0050059030e00282a0817f001407740a5800a029205ec00503c502e600291e2816f00141f940af800a479a036c00520e5018e0029280809f00149334047800a1f7a01ec0051a9900ce00291ec804b124c0794013802601d476c4013804a004c86c402580560094721402b800a277a012c0550155004e01b90e3008200dc1c190e280130024002c1cf003a001407f8023174d001607d80ff00c6001401f81f90066004c83f9117176a3f740278b3f007e08c4125855b1ca5004e07f803f000a018c009831b04320a1c01e802b007e02bc012403d81fe00fc002831b008d00ae07f803f01f605a4156401381fe00fc00281f901f6004c0158231000e013c83e90791f424cdc70d401381fe00fc4e180f701f6018c00280130812092c95e85d505da0a1c170822901360a7c01e402b81fe00fc4e1800501f6018c10a8217050e0bb4114829f005600f615a818300d900ce01e834300650216067808481630c3c4ad406980ea3b42010c069004102be1b880ac80a71484049403181ee00c201cc023075e417a005c00b01060ebc4fd90668017437c038800b21d6016425081291f89002e01190670072014c34480af21be00dc86a80ab1c7e002c0a240af899a3c0c000403984423b52000c001007102b600091788157000409840a9800217ea053c00102550296000816481470004308409f8002186a04ec00119c1025e0008146812b00044d74093800233b2048c00122f9021e0008ab6810b364401a4083800223aa03cc001159501c601a8069809a001a02fd0dd21c20b1c871404b8086001a020c001096100f64e186d3068647e411682fb000a018c3138218806749ac18d8bab051e08ba012c33b05910086012922d0041009602580730e0a00cc0128041000200cc20d8025007a45f4314918b1236227c02f8de31ee20d6c02d8adf1e65017e0398a69124610c42c3843906aa09346ec8ded0e7e25cc0e28dea808300047b58de709de1e92019c6db004a01cc31b803300be010423b899f00d2000c00281f500e21a0c340845b0b920eb41db819500f101c60398293041608ac92d822c80d30004039899f097a01a2020c07324d60d0c020405f93a201ca020c0730c6e0934935928d04120f540204033800245a4039899f009239ca012c04b011601cc3828033010609340124033800248b4010808500e6020c12682310e0a18dc0198a1901b6017c6eb8de30be6376202fc05f07663da202fc00100bd00ce000808500e6020c12682310e0a00cc7bb8deb00bf10ec0384033800248b40398083049a00841188705006637942c384da8067000402f922d0042020c118820500e609bc041824d0065017e000922d00be01cc041824d004208c438286370ac235fc35980871bca1d8c7874087800222cc3234033800200ca012cf5d1e1613c40124071906a11fc5ef8070810b00040398083049a092404587050c6e0adc1138363020e021c10c80050c5a021436587a10d0e1a0423686bf04d62ff42748a750b8602540128139185a37947b483bf1e45021603986370106092415b8107010e0864002824d0e0a022c113824704621e440008107004218dc10c800511c6021446f916d0122024c32386b30d021c0417c40939ebe37944a98f0e81233d9478a8ab11eed021e0398083056e0c5c1b1408380e6020c31b822b0562021c14b83170425021e03989c30135020e15b822a80f3000403440718002049a036c0012295017e041807280bb0004471403d80e618dc8ef806d1eba01c401e872f004900f6039863700be004c01e830300ba0082036c07900da021c0488439086e37ac02f8f76812300040388c5e810f01c4040403d80e61b243cd86370212092c00983f7071e00f424a408180021d9a038c4ef00e101b600080731ede02047b4843711c6454c06e8f2100da000c006819280db00040408f69086e01cc31b808511ca235c438806d0462136c32480210d6630b4236862280db00040398637018e085473a828700da1ecc58b4081800201cc12680c7059d01e6656807280e306040104035800245f48c58f09006a3d440388f5b09e2019498f805b1e5d01d6024800680e300042c587b51e5d01be8bd806b80020212033c0010c51019600084b280c300044d4405f848a01ca02ec0010481012e00e8035020201ca00ec001003901168f383430676038c3bd404185861b0c32e4021800200847b180371eda0f94258402180823db402280211eae000431487ff0002017431491c1009501760008073049609144b9818e8097073c6f48439084622ec28983491e4d0086000841b004101160008f8100823db422b87668083010400080451e4e012c7ba84370f463e04368801580ca0052025c00100323d5c1228de908721e8c7c086d102ca00140fc4045800203e420d804100323d5c022824b048a00347ba8625086e317c27484e30a5e113c0968b66808b00040f08de8808301cc7ab801700e23e0a01dc0011669))) (q (q (ReplayFast.packedGroup 5 0xd4476884f1010e2644049843f012a10f40184033817601c2018c5a90ba2219a016c0050066001401680bb006a01342ef847f011618fc015803720c2162c02f878d227a00c45924037800a00b40fe85df08fe022c05d863f006a437450790190e0602d41b8805f017200f436b925706661032016c005005a162c0119060805b00140098015005a18ac31780c321b63b3c02a8060805b44f4033802d00e100c60028e391f7e02c486d402f80a60052016c01500b20d6c008402780ea3b3a00ac005002a00fc0168075004d00b60028015007e007486780550071009e00e8ecc802b00540138029800e010c0324027800a267c03a8eda802b267c03a8e888023005400e80110196018c0184011800a00fc03a8010802b009c00e802f006e005428f8005007e00a200ac02f0a3e0054014c09d00590056319851f0132094403e804f048a49ac0318323002a37f48d08b971c01005612686330a3e13c42c188bf22a6245c0b3871d0e7e0d5408a8015086200a42bb856f178e26c458f8a01095a0b442a84037800a00dc71c803f00fa49ac03186331c9e0c8c1a08dcb2342382c0248e550a521f9c26e4037800a011c027800d007e01fc019cecf1f7e0124145803b00de00cc056402f800a00bc8678e45048a00fa017c005005e38dc01f804f24d607f40318341192a372470484f1009205c2017c00500b2013c006803f007100b6683800a804f0014013802d00b200bc01b801d21c100de013802d00b200bc01b8437003a021c7e34037803a435a017c01d000a00dc8678fbf005e002c3668b250c5900de01b803980ca3ef201bc067118a227c8e0923b086e147c236841f08fe2e32019c00b06060dc4036402d800a016401f804f00c600340168df91c8a00bc0228e50805b001401f800d03fa00b40328c94805b00b4018c0751ba500b603391c11275009e0028027005a018c01f402d804e011c00e8e3a804f00740348005007e013c00680751b99005e1b88032802b09141aa8451049a18cc263835480230324720400580ee004400a81a50db201d400b8005011218b2002c3af133e001200bc075003a004436c8ed1014a00ac71d40158db20052008c01d075e00e4067802d00e6011c002802706620cec0bb8635002211f460188cf02861a0a002c073008e00140288011149a1b6400b80c7016611f42ef83310676163c0bb803118061a142f3862f05d229f2018c017229a20c40df400580e61b6400b8341000a031a016c99f019d009e03986d9002e19c405b81c7062a026c1c888730451001652686d9002e00dc0b08341005a031404780310632071c0028d9b0721004652686d9002e) (ReplayFast.packedGroup 4 0xb1481880810035003e0f28a7d0c1e458a006c00b133e001c31b82130432089c00186128017267c4e18007020e0a4c15a83d700b246ac01280c080130054035916d00ea001407080cd082d001e006804b0011000600f80070032004c007800b0001001e00f8007001f001400c899f004d001e00f801900ce2314011931f000e00a47ce800f00ce227c0418019082e10c46c88085006a3e2c5bf802e8053003c03388c52382020c00c8991012a134c6c8857d08da144c01a83111792032c23f801500a621a403d400780ce231498f801909aa15f401480870862001c024804d006a032c5bf8dc708720052014cf9d00b60fbc04a4023803e13c44cf801900ea3a1a00fc005007e007400f8023209d007e00e8005007e007c02b807f00ca3eb200dc0410029002e27781810015005e00b801b0052015400a80ab005637d2014c01700aa01940164017805a00a404180171526006c00a805d22a6024448d802d1dae098428f809f1276004421284311da200d423f87110ac63f0a00bc083002e023489e4017a376216c20080a70606005a00dc08b00ea00b40198e87011a3b4c89e8ed711020244410918b0062002c18784f3012e480c051810d00f215f42898ed1027e3a6c0bd81e7003602f2018c075005a01ac8b6809123163a1c62c8c5d0d9a)) (q (ReplayFast.packedGroup 2 0x400f800324d6267c00380af0011000e00189c306760c5c19440039386000c126928d17de0ad408340038682002c191899f1386001c00681bb07ae18dc1098219048e089c001800f0f2e02fc0098ad90021004e002801300ce02a405080e08027001402e8823002601d40908ef50a463b9a009c005207e) (ReplayFast.packedGroup 0 0x1d0006005c00040038006001401f400383fa0006000802115b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42502 : (runProg 6 (evenMask 217) (s42502,get4 s42502 0) p42502).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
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
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 58] [15] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [63] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 60] [15] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 51] [63] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [63] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 12] [15] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6699 := (m.poolC false [54, 60] [63] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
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
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h34 h50 h51 h57 h67 h74 h85 h89 h101 h115 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u98 := (R u34 Z1712 34)
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u118 (R u113 (R u101 Z2713 101) 113) 118)
  have u54 := (R u118 Z2734 118)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s42502 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),Z3359,Z7304,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33)⟩,⟨(R (R Z905 u17 17) u50 50),Z5036,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1650 96),Z5870,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2462 48),(R Z6763 u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z288,Z3575,Z7473,Z288⟩,⟨(R u21 (R Z1065 u17 17) 21),Z5167,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨Z1984,Z6093,Z1984,Z1984⟩,⟨(R u118 (R Z2782 u117 117) 118),(R Z6901 u74 74),(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨Z471,Z3827,Z7784,Z471⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5353,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨Z2159,Z6260,Z2159,Z2159⟩,⟨Z2992,Z7035,Z2992,Z2992⟩⟩,⟨⟨Z652,Z4815,Z652,Z652⟩,⟨(R Z1489 u25 25),Z5618,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2302,Z6592,Z2302,Z2302⟩,⟨(R Z3152 u117 117),Z7170,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3420,Z7330,(R (R Z164 u2 2) u3 3)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5069,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5966,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2483 112),Z6790,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z309,Z3641,Z7499,Z309⟩,⟨(R u21 Z1152 21),Z5217,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z2019 101),Z6116,(R u101 Z2019 101),(R u101 Z2019 101)⟩,⟨Z2821,Z6926,Z2821,Z2821⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3858,Z7830,(R (R Z538 u3 3) u9 9)⟩,⟨(R Z1359 u74 74),Z5398,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2204,Z6326,Z2204,Z2204⟩,⟨Z3026,Z7061,Z3026,Z3026⟩⟩,⟨⟨Z679,Z4862,Z679,Z679⟩,⟨(R u32 Z1533 32),Z5720,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2340,Z6662,Z2340,Z2340⟩,⟨(R u118 Z3202 118),(R Z7195 u74 74),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3452,Z7387,(R Z192 u67 67)⟩,⟨Z1005,Z5105,Z1005,Z1005⟩,⟨(R u34 Z1834 34),Z6020,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨Z2647,Z6816,Z2647,Z2647⟩⟩,⟨⟨(R Z347 u67 67),Z3701,Z7556,(R Z347 u67 67)⟩,⟨(R Z1197 u85 85),Z5261,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u112 Z2065 112),Z6166,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u118 Z2870 118),Z6952,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z567,Z3876,Z567,Z567⟩,⟨(R u89 Z1400 89),Z5474,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2231,Z6378,Z2231,Z2231⟩,⟨Z3054,Z7086,Z3054,Z3054⟩⟩,⟨⟨Z737,Z4911,Z737,Z737⟩,⟨(R u32 Z1577 32),Z5764,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2378 112),(R Z6714 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3260,(R Z7221 u74 74),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z251,Z3501,Z7416,Z251⟩,⟨Z1031,Z5138,Z1031,Z1031⟩,⟨(R u101 Z1912 101),Z6065,(R u101 Z1912 101),(R u101 Z1912 101)⟩,⟨(R Z2678 u115 115),Z6879,(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨Z378,Z3765,Z7616,Z378⟩,⟨(R u96 Z1241 96),Z5304,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2131 u97 97),(R Z6208 u74 74),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2962,Z7006,Z2962,Z2962⟩⟩,⟨⟨Z621,Z4757,Z621,Z621⟩,⟨(R u96 Z1445 96),Z5559,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2259 48),Z6428,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3109,Z7141,Z3109,Z3109⟩⟩,⟨⟨Z771,Z4984,Z771,Z771⟩,⟨(R u32 Z1627 32),Z5832,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2410 48),Z6739,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3321,(R Z7279 u74 74),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z3384,Z7311,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨Z920,Z5056,Z920,Z920⟩,⟨(R u96 Z1654 96),Z5879,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2471 48),Z6770,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z292,Z3614,Z7478,Z292⟩,⟨(R u21 Z1100 21),Z5183,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z1999 u37 37),Z6097,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2787,(R Z6908 u74 74),Z2787,Z2787⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3831,Z7792,(R (R Z480 u2 2) u9 9)⟩,⟨Z1324,Z5371,Z1324,Z1324⟩,⟨(R (R Z2184 u74 74) u98 98),Z6272,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z2996,(R Z7040 u74 74),Z2996,Z2996⟩⟩,⟨⟨Z659,Z4824,Z659,Z659⟩,⟨(R u89 Z1504 89),Z5652,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2314,Z6600,Z2314,Z2314⟩,⟨(R Z3157 u117 117),(R Z7174 u74 74),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩⟩,⟨⟨⟨Z180,Z3430,Z7366,Z180⟩,⟨(R (R Z984 u81 81) u115 115),Z5074,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1812 u97 97) u115 115),Z5976,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z6797,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z320,Z3647,Z7535,Z320⟩,⟨(R u21 Z1163 21),Z5230,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u48 Z2032 48),Z6136,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2834 u115 115) u117 117),Z6931,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨Z544,Z3862,Z7839,Z544⟩,⟨Z1380,Z5409,Z1380,Z1380⟩,⟨Z2209,Z6342,Z2209,Z2209⟩,⟨Z3032,Z7066,Z3032,Z3032⟩⟩,⟨⟨Z694,Z4867,Z694,Z694⟩,⟨(R u96 Z1547 96),Z5731,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2350 48),Z6672,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3225,(R Z7200 u74 74),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3460,Z7395,(R u21 (R u1 Z200 1) 21)⟩,⟨Z1017,Z5110,Z1017,Z1017⟩,⟨Z1853,(R Z6034 u74 74),Z1853,Z1853⟩,⟨(R (R Z2651 u50 50) u51 51),Z6854,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R Z352 u67 67),Z3708,Z7564,(R Z352 u67 67)⟩,⟨(R u32 Z1203 32),Z5265,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2074 112),(R Z6172 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2924 113),Z6957,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z588,Z3880,Z588,Z588⟩,⟨Z1406,Z5508,Z1406,Z1406⟩,⟨Z2237,Z6388,Z2237,Z2237⟩,⟨Z3078,Z7092,Z3078,Z3078⟩⟩,⟨⟨Z741,Z4927,Z741,Z741⟩,⟨(R u32 Z1581 32),Z5770,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2388 112),Z6722,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7226 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z262,Z3514,Z7421,Z262⟩,⟨Z1039,Z5143,Z1039,Z1039⟩,⟨(R (R u101 (R Z1922 u97 97) 101) u117 117),Z6073,(R (R u101 (R Z1922 u97 97) 101) u117 117),(R (R u101 (R Z1922 u97 97) 101) u117 117)⟩,⟨(R u49 (R u21 Z2699 21) 49),(R Z6884 u74 74),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩⟩,⟨⟨Z391,Z3773,Z7622,Z391⟩,⟨(R u96 Z1247 96),Z5312,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2136,(R Z6222 u74 74),Z2136,Z2136⟩,⟨(R (R Z2970 u50 50) u57 57),Z7018,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z632,Z4763,Z632,Z632⟩,⟨(R u96 Z1452 96),Z5570,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2273 112),Z6440,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3121,Z7152,Z3121,Z3121⟩⟩,⟨⟨Z775,Z5007,Z775,Z775⟩,⟨(R u32 Z1633 32),Z5840,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2430 112),Z6745,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3326,(R Z7287 u74 74),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3393,Z7317,(R (R Z87 u74 74) u98 98)⟩,⟨(R Z930 u81 81),Z5060,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1658 96),Z5942,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2475 112),Z6776,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z296,Z3618,Z7486,Z296⟩,⟨(R Z1121 u54 54),Z5189,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u101 Z2006 101),(R Z6104 u74 74),(R u101 Z2006 101),(R u101 Z2006 101)⟩,⟨Z2795,(R Z6914 u74 74),Z2795,Z2795⟩⟩,⟨⟨Z512,Z3848,Z7796,Z512⟩,⟨(R Z1330 u25 25),Z5378,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R (R Z2188 u74 74) u98 98),Z6288,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3005,(R Z7049 u74 74),Z3005,Z3005⟩⟩,⟨⟨Z667,Z4839,Z667,Z667⟩,⟨(R Z1516 u85 85),Z5690,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u101 Z2329 101),Z6640,(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨(R Z3179 u54 54),(R Z7182 u74 74),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩⟩,⟨⟨⟨Z184,Z3436,Z7377,Z184⟩,⟨Z989,Z5081,Z989,Z989⟩,⟨Z1818,Z5996,Z1818,Z1818⟩,⟨(R u113 Z2550 113),Z6803,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z326 u3 3),Z3660,Z7546,(R Z326 u3 3)⟩,⟨Z1181,Z5240,Z1181,Z1181⟩,⟨(R u48 Z2044 48),Z6147,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2839 u115 115) u117 117),Z6939,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨Z554,Z3868,Z7850,Z554⟩,⟨(R u89 Z1388 89),Z5417,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2223,Z6350,Z2223,Z2223⟩,⟨Z3041,Z7073,Z3041,Z3041⟩⟩,⟨⟨(R Z718 u74 74),Z4883,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1557 96),Z5745,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2360 48),Z6698,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3234,(R Z7208 u74 74),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3488,Z7402,(R u65 Z221 65)⟩,⟨Z1022,Z5117,Z1022,Z1022⟩,⟨(R Z1866 u98 98),Z6042,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2670,Z6866,Z2670,Z2670⟩⟩,⟨⟨Z357,Z3756,Z7599,Z357⟩,⟨(R u32 Z1218 32),Z5271,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6176 u74 74),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u113 Z2933 113),Z6965,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z601,Z3885,Z601,Z601⟩,⟨(R u32 Z1420 32),Z5537,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2241,Z6396,Z2241,Z2241⟩,⟨Z3099,Z7100,Z3099,Z3099⟩⟩,⟨⟨Z747,Z4942,Z747,Z747⟩,⟨(R u96 Z1601 96),Z5785,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2402 48),Z6728,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7262 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3521,Z7457,(R Z270 u2 2)⟩,⟨(R u21 Z1045 21),Z5147,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R u34 Z1942 34),Z6077,(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R u118 Z2774 118),Z6888,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z404,Z3797,Z7631,Z404⟩,⟨(R u89 Z1287 89),Z5333,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R u34 Z2145 34),Z6234,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z2979,Z7023,Z2979,Z2979⟩⟩,⟨⟨(R Z639 u9 9),Z4775,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1466,Z5580,Z1466,Z1466⟩,⟨(R u112 Z2280 112),Z6573,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3132,Z7157,Z3132,Z3132⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5014,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1642 32),Z5852,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2434 112),(R Z6749 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3333,(R Z7291 u74 74),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3399,Z7325,Z160⟩,⟨(R Z934 u81 81),Z5065,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),Z5956,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,⟨(R u112 Z2479 112),Z6784,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z300,Z3633,Z7494,Z300⟩,⟨(R u118 Z1140 118),Z5201,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u101 Z2015 101),Z6112,(R u101 Z2015 101),(R u101 Z2015 101)⟩,⟨Z2807,Z6918,Z2807,Z2807⟩⟩,⟨⟨Z531,Z3854,Z7822,Z531⟩,⟨(R u89 Z1340 89),Z5389,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2198,Z6298,Z2198,Z2198⟩,⟨(R (R Z3020 u51 51) u57 57),Z7053,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z671,Z4858,Z671,Z671⟩,⟨(R u32 Z1523 32),Z5704,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u101 Z2335 101),Z6650,(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨(R Z3184 u54 54),(R Z7187 u74 74),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3445,Z7382,(R Z188 u67 67)⟩,⟨Z993,Z5095,Z993,Z993⟩,⟨(R u34 Z1822 34),Z6008,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u113 Z2557 113),Z6811,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z336,Z3680,Z7551,Z336⟩,⟨Z1193,Z5253,Z1193,Z1193⟩,⟨(R u48 Z2050 48),Z6158,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2865,Z6944,Z2865,Z2865⟩⟩,⟨⟨(R Z562 u67 67),Z3872,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1396,Z5427,Z1396,Z1396⟩,⟨Z2227,Z6373,Z2227,Z2227⟩,⟨(R Z3049 u115 115),Z7079,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R Z723 u74 74),Z4900,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1573 32),Z5750,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2364 48),Z6708,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3251,(R Z7213 u74 74),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3495,Z7408,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1027,Z5128,Z1027,Z1027⟩,⟨(R Z1870 u98 98),Z6049,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2674,Z6871,Z2674,Z2674⟩⟩,⟨⟨Z366,Z3761,Z7604,Z366⟩,⟨(R u96 Z1232 96),Z5287,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2110,(R Z6184 u74 74),Z2110,Z2110⟩,⟨(R u113 (R u89 Z2939 89) 113),Z6970,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z616,Z4744,Z616,Z616⟩,⟨(R u32 Z1431 32),Z5543,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2249 48),Z6416,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3104,Z7105,Z3104,Z3104⟩⟩,⟨⟨Z762,Z4969,Z762,Z762⟩,⟨(R u96 Z1605 96),Z5815,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2406 48),Z6732,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3317,(R Z7274 u74 74),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z284,Z3531,Z7468,Z284⟩,⟨(R u21 Z1057 21),Z5152,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u118 (R u101 Z1958 101) 118),Z6086,(R u118 (R u101 Z1958 101) 118),(R u118 (R u101 Z1958 101) 118)⟩,⟨(R u118 Z2778 118),Z6897,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R u65 Z447 65),Z3821,Z7779,(R u65 Z447 65)⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5338,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R u34 Z2153 34),Z6244,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z2986,Z7031,Z2986,Z2986⟩⟩,⟨⟨Z645,Z4799,Z645,Z645⟩,⟨(R u21 Z1480 21),Z5585,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u112 Z2287 112),Z6578,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3138,Z7162,Z3138,Z3138⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5019,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1646 96),Z5865,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2456 48),(R Z6757 u74 74),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3341,Z7298,Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3372,Z7305,(R u65 Z20 65)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5049,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1651 96),Z5871,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2465 48),Z6764,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z289,Z3578,Z7475,Z289⟩,⟨(R u21 (R Z1067 u17 17) 21),Z5172,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨Z1995,Z6094,Z1995,Z1995⟩,⟨(R u118 (R Z2783 u117 117) 118),(R Z6902 u74 74),(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨Z472,Z3828,Z7785,Z472⟩,⟨Z1307,Z5362,Z1307,Z1307⟩,⟨Z2165,Z6266,Z2165,Z2165⟩,⟨Z2993,(R Z7037 u74 74),Z2993,Z2993⟩⟩,⟨⟨Z654,Z4816,Z654,Z654⟩,⟨(R u89 Z1498 89),Z5624,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2307,Z6594,Z2307,Z2307⟩,⟨(R Z3153 u117 117),Z7171,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3424,Z7331,(R (R Z165 u2 2) u3 3)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5070,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5968,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2484 112),Z6791,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z310,Z3642,Z7500,Z310⟩,⟨(R u21 Z1159 21),Z5224,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2020,Z6118,Z2020,Z2020⟩,⟨Z2822,Z6928,Z2822,Z2822⟩⟩,⟨⟨Z539,Z3859,Z7831,Z539⟩,⟨Z1360,Z5399,Z1360,Z1360⟩,⟨Z2205,Z6334,Z2205,Z2205⟩,⟨Z3028,Z7062,Z3028,Z3028⟩⟩,⟨⟨Z680,Z4863,Z680,Z680⟩,⟨(R u32 Z1534 32),Z5724,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u101 Z2341 101),Z6664,(R u101 Z2341 101),(R u101 Z2341 101)⟩,⟨Z3207,(R Z7196 u74 74),Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z194,Z3454,Z7392,Z194⟩,⟨Z1014,Z5106,Z1014,Z1014⟩,⟨Z1843,Z6022,Z1843,Z1843⟩,⟨Z2648,Z6817,Z2648,Z2648⟩⟩,⟨⟨(R Z348 u67 67),Z3703,Z7561,(R Z348 u67 67)⟩,⟨(R Z1198 u85 85),Z5262,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2067 112),Z6168,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u118 Z2879 118),Z6953,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z569,Z3877,Z569,Z569⟩,⟨(R u89 Z1401 89),Z5484,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2233,Z6379,Z2233,Z2233⟩,⟨Z3067,Z7088,Z3067,Z3067⟩⟩,⟨⟨Z738,Z4914,Z738,Z738⟩,⟨(R u32 Z1578 32),Z5765,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2385 112),Z6715,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3261,(R Z7223 u74 74),Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z255,Z3503,Z7417,Z255⟩,⟨Z1036,Z5139,Z1036,Z1036⟩,⟨(R (R u101 (R Z1918 u97 97) 101) u117 117),Z6066,(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R u101 (R Z1918 u97 97) 101) u117 117)⟩,⟨(R Z2679 u115 115),Z6880,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z379,Z3767,Z7617,Z379⟩,⟨(R u96 Z1242 96),Z5305,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2133 u97 97),(R Z6210 u74 74),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2965,Z7007,Z2965,Z2965⟩⟩,⟨⟨Z622,Z4758,Z622,Z622⟩,⟨(R u96 Z1446 96),Z5563,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2260 48),Z6433,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3113,Z7142,Z3113,Z3113⟩⟩,⟨⟨Z772,Z4992,Z772,Z772⟩,⟨(R u32 Z1628 32),Z5834,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2411 48),Z6741,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3322,(R Z7280 u74 74),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3385,Z7313,(R u65 Z62 65)⟩,⟨Z921,Z5057,Z921,Z921⟩,⟨(R u96 Z1655 96),Z5883,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2472 112),Z6772,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z293,Z3615,Z7483,Z293⟩,⟨(R u21 Z1101 21),Z5184,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R Z2001 u37 37),Z6098,(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨Z2789,(R Z6910 u74 74),Z2789,Z2789⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3832,Z7793,(R (R Z481 u2 2) u9 9)⟩,⟨Z1325,Z5374,Z1325,Z1325⟩,⟨(R Z2185 u74 74),Z6278,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z2997,(R Z7044 u74 74),Z2997,Z2997⟩⟩,⟨⟨Z660,Z4828,Z660,Z660⟩,⟨(R u89 Z1505 89),Z5658,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R Z2316 u37 37),Z6630,(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3158,(R Z7175 u74 74),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z181,Z3432,Z7367,Z181⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5075,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5978,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u113 Z2508 113),Z6799,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z321 u3 3),Z3649,Z7536,(R Z321 u3 3)⟩,⟨(R u21 Z1164 21),Z5234,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u48 Z2035 48),Z6142,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2835 u115 115) u117 117),Z6932,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z545,Z3863,Z7841,Z545⟩,⟨(R Z1381 u25 25),Z5411,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2217,Z6344,Z2217,Z2217⟩,⟨Z3035,Z7067,Z3035,Z3035⟩⟩,⟨⟨Z695,Z4868,Z695,Z695⟩,⟨(R u96 Z1548 96),Z5733,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2351 48),Z6692,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3226,(R Z7201 u74 74),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3462,Z7396,(R u1 Z205 1)⟩,⟨Z1018,Z5111,Z1018,Z1018⟩,⟨Z1854,(R Z6036 u74 74),Z1854,Z1854⟩,⟨(R (R Z2652 u50 50) u51 51),Z6855,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z353,Z3715,Z7565,Z353⟩,⟨(R u32 Z1209 32),Z5266,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2076 112),(R Z6173 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2927 113),Z6958,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z590,Z3881,Z590,Z590⟩,⟨Z1411,Z5511,Z1411,Z1411⟩,⟨Z2238,Z6390,Z2238,Z2238⟩,⟨Z3080,Z7093,Z3080,Z3080⟩⟩,⟨⟨Z742,Z4932,Z742,Z742⟩,⟨(R u32 Z1582 32),Z5771,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2389 112),Z6724,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7258 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z263,Z3515,Z7422,Z263⟩,⟨Z1040,Z5144,Z1040,Z1040⟩,⟨(R (R u101 (R Z1923 u97 97) 101) u117 117),Z6074,(R (R u101 (R Z1923 u97 97) 101) u117 117),(R (R u101 (R Z1923 u97 97) 101) u117 117)⟩,⟨(R u118 Z2771 118),Z6885,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z400,Z3774,Z7627,Z400⟩,⟨(R u89 Z1281 89),Z5322,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u34 Z2138 34),(R Z6224 u74 74),(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7019,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z633,Z4769,Z633,Z633⟩,⟨(R u96 Z1456 96),Z5571,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2274 112),Z6442,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3127 u57 57),Z7154,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z777,Z5010,Z777,Z777⟩,⟨(R u32 Z1636 32),Z5847,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2431 112),Z6746,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3327,(R Z7288 u74 74),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3394,Z7318,Z141⟩,⟨(R Z931 u81 81),Z5062,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),Z5943,(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,⟨(R u112 Z2476 112),Z6778,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z297,Z3619,Z7487,Z297⟩,⟨(R u118 Z1134 118),Z5192,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u101 Z2007 101),Z6106,(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨Z2796,(R Z6915 u74 74),Z2796,Z2796⟩⟩,⟨⟨Z518,Z3849,Z7819,Z518⟩,⟨(R u89 Z1335 89),Z5379,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2189,Z6290,Z2189,Z2189⟩,⟨Z3006,(R Z7050 u74 74),Z3006,Z3006⟩⟩,⟨⟨Z668,Z4849,Z668,Z668⟩,⟨(R u32 Z1520 32),Z5692,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u101 Z2330 101),Z6644,(R u101 Z2330 101),(R u101 Z2330 101)⟩,⟨(R Z3180 u54 54),(R Z7184 u74 74),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩⟩,⟨⟨⟨Z185,Z3437,Z7379,Z185⟩,⟨Z990,Z5083,Z990,Z990⟩,⟨(R u34 Z1819 34),Z6001,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u113 Z2552 113),Z6804,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z329,Z3672,Z7548,Z329⟩,⟨Z1184,Z5242,Z1184,Z1184⟩,⟨(R u48 Z2045 48),Z6148,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2840,Z6940,Z2840,Z2840⟩⟩,⟨⟨Z557,Z3869,Z7851,Z557⟩,⟨(R u89 Z1389 89),Z5422,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2224,Z6352,Z2224,Z2224⟩,⟨Z3044,Z7075,Z3044,Z3044⟩⟩,⟨⟨(R Z719 u74 74),Z4884,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1558 96),Z5746,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2361 48),Z6699,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3235,(R Z7209 u74 74),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3489,Z7404,(R u65 Z225 65)⟩,⟨Z1023,Z5120,Z1023,Z1023⟩,⟨(R Z1867 u98 98),Z6044,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2671,Z6867,Z2671,Z2671⟩⟩,⟨⟨Z359,Z3758,Z7601,Z359⟩,⟨(R u32 Z1219 32),Z5272,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6178 u74 74),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u113 (R u89 Z2934 89) 113),Z6967,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨(R Z612 u74 74),Z3886,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1425 32),Z5538,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2243 48),Z6398,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3100,Z7101,Z3100,Z3100⟩⟩,⟨⟨Z748,Z4945,Z748,Z748⟩,⟨(R u96 Z1602 96),Z5787,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2403 48),Z6729,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7263 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3522,Z7458,(R Z272 u2 2)⟩,⟨(R u21 Z1046 21),Z5148,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R (R Z1948 u37 37) u54 54),Z6078,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨(R u118 Z2775 118),Z6892,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z405,Z3799,Z7632,Z405⟩,⟨(R u89 Z1290 89),Z5335,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨Z2146,Z6238,Z2146,Z2146⟩,⟨Z2983,Z7024,Z2983,Z2983⟩⟩,⟨⟨(R Z640 u9 9),Z4779,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u21 Z1474 21),Z5581,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u112 Z2281 112),Z6574,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3134,Z7159,Z3134,Z3134⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5015,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1643 96),Z5859,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2435 112),(R Z6750 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3335,(R Z7292 u74 74),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3412,Z7326,Z161⟩,⟨Z936,Z5066,Z936,Z936⟩,⟨Z1765,Z5958,Z1765,Z1765⟩,⟨(R u112 Z2480 112),Z6786,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z302,Z3635,Z7495,Z302⟩,⟨(R u118 Z1141 118),Z5203,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u101 Z2016 101),Z6113,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨(R Z2809 u51 51),Z6919,(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3855,Z7827,(R (R Z533 u3 3) u9 9)⟩,⟨(R u89 Z1342 89),Z5393,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2199,Z6314,Z2199,Z2199⟩,⟨(R (R Z3021 u51 51) u57 57),Z7054,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z676,Z4859,Z676,Z676⟩,⟨(R u32 Z1530 32),Z5706,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u101 Z2336 101),Z6652,(R u101 Z2336 101),(R u101 Z2336 101)⟩,⟨(R u118 Z3189 118),(R Z7188 u74 74),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3446,Z7384,(R Z189 u67 67)⟩,⟨Z996,Z5097,Z996,Z996⟩,⟨Z1828,Z6014,Z1828,Z1828⟩,⟨Z2628,Z6812,Z2628,Z2628⟩⟩,⟨⟨Z340,Z3684,Z7553,Z340⟩,⟨Z1194,Z5258,Z1194,Z1194⟩,⟨(R u112 Z2058 112),Z6160,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2866 u54 54),Z6945,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R Z563 u67 67),Z3873,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u89 Z1397 89),Z5430,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2228,Z6374,Z2228,Z2228⟩,⟨(R Z3050 u115 115),Z7080,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z724,Z4903,Z724,Z724⟩,⟨(R u32 Z1574 32),Z5751,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2375 112),Z6710,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3257,(R Z7214 u74 74),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3496,Z7409,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1028,Z5131,Z1028,Z1028⟩,⟨(R u101 Z1899 101),Z6050,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2675 u115 115),Z6872,(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨Z372,Z3762,Z7612,Z372⟩,⟨(R u96 Z1235 96),Z5293,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2121,(R Z6198 u74 74),Z2121,Z2121⟩,⟨Z2946,Z7002,Z2946,Z2946⟩⟩,⟨⟨(R Z617 u74 74),Z4746,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1432 32),Z5547,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2253 48),Z6422,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3105,Z7106,Z3105,Z3105⟩⟩,⟨⟨Z763,Z4972,Z763,Z763⟩,⟨(R u96 Z1606 96),Z5816,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2407 48),Z6733,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3318,(R Z7275 u74 74),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z285,Z3533,Z7470,Z285⟩,⟨(R u21 Z1058 21),Z5158,(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨(R u101 Z1959 101),Z6088,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨(R u118 Z2779 118),Z6898,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z3823,Z7780,(R u89 (R u65 Z449 65) 89)⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5339,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u34 Z2154 34),Z6257,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z2987,Z7032,Z2987,Z2987⟩⟩,⟨⟨Z647,Z4802,Z647,Z647⟩,⟨(R u21 Z1481 21),Z5586,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2292,Z6580,Z2292,Z2292⟩,⟨Z3141,Z7167,Z3141,Z3141⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5020,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1647 96),Z5866,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2457 48),(R Z6758 u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3351,Z7300,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3375,Z7306,(R u65 Z21 65)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5050,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1652 96),Z5872,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2466 48),Z6765,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z290,Z3589,Z7476,Z290⟩,⟨(R u21 (R Z1068 u17 17) 21),Z5173,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨Z1996,Z6095,Z1996,Z1996⟩,⟨(R u118 (R Z2784 u117 117) 118),(R Z6903 u74 74),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨Z475,Z3829,Z7786,Z475⟩,⟨Z1321,Z5363,Z1321,Z1321⟩,⟨Z2168,Z6268,Z2168,Z2168⟩,⟨Z2994,(R Z7038 u74 74),Z2994,Z2994⟩⟩,⟨⟨Z657,Z4817,Z657,Z657⟩,⟨(R u89 Z1499 89),Z5635,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2308,Z6596,Z2308,Z2308⟩,⟨(R Z3155 u117 117),Z7172,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩⟩,⟨⟨⟨Z178,Z3427,Z7363,Z178⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5071,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5970,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2485 112),Z6792,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z314,Z3644,Z7532,Z314⟩,⟨(R u21 Z1160 21),Z5225,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2022,Z6120,Z2022,Z2022⟩,⟨Z2823,Z6929,Z2823,Z2823⟩⟩,⟨⟨Z541,Z3860,Z7832,Z541⟩,⟨Z1369,Z5400,Z1369,Z1369⟩,⟨Z2207,Z6338,Z2207,Z2207⟩,⟨Z3029,Z7064,Z3029,Z3029⟩⟩,⟨⟨Z692,Z4865,Z692,Z692⟩,⟨(R u32 Z1535 32),Z5727,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2344,Z6668,Z2344,Z2344⟩,⟨Z3211,(R Z7198 u74 74),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3455,Z7393,(R u1 Z195 1)⟩,⟨Z1015,Z5107,Z1015,Z1015⟩,⟨Z1851,Z6026,Z1851,Z1851⟩,⟨(R (R Z2649 u50 50) u51 51),Z6849,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨(R Z349 u67 67),Z3704,Z7562,(R Z349 u67 67)⟩,⟨Z1199,Z5263,Z1199,Z1199⟩,⟨(R u112 Z2071 112),(R Z6170 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2891,Z6955,Z2891,Z2891⟩⟩,⟨⟨Z573,Z3878,Z573,Z573⟩,⟨(R u89 Z1402 89),Z5487,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2235,Z6380,Z2235,Z2235⟩,⟨Z3075,Z7089,Z3075,Z3075⟩⟩,⟨⟨Z739,Z4916,Z739,Z739⟩,⟨(R u32 Z1579 32),Z5767,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2386 112),Z6717,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3262,(R Z7224 u74 74),Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z256,Z3505,Z7419,Z256⟩,⟨Z1037,Z5140,Z1037,Z1037⟩,⟨(R u101 (R Z1919 u97 97) 101),Z6067,(R u101 (R Z1919 u97 97) 101),(R u101 (R Z1919 u97 97) 101)⟩,⟨(R u49 Z2692 49),Z6882,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z380,Z3769,Z7619,Z380⟩,⟨(R u96 Z1244 96),Z5306,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2134 u97 97),(R Z6212 u74 74),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7008,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z627,Z4760,Z627,Z627⟩,⟨(R u96 Z1450 96),Z5568,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2261 48),Z6435,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3115,Z7143,Z3115,Z3115⟩⟩,⟨⟨Z773,Z5001,Z773,Z773⟩,⟨(R u32 Z1629 32),Z5836,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2428 112),Z6742,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3323,(R Z7281 u74 74),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3388,Z7314,(R u65 Z64 65)⟩,⟨Z923,Z5058,Z923,Z923⟩,⟨(R u96 Z1656 96),(R Z5887 u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2473 112),Z6773,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z294,Z3616,Z7484,Z294⟩,⟨(R u21 Z1103 21),Z5185,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z2002,Z6100,Z2002,Z2002⟩,⟨Z2790,(R Z6911 u74 74),Z2790,Z2790⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3842,Z7794,(R (R Z483 u2 2) u9 9)⟩,⟨Z1326,Z5375,Z1326,Z1326⟩,⟨(R (R Z2186 u74 74) u98 98),Z6280,(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨Z2998,(R Z7046 u74 74),Z2998,Z2998⟩⟩,⟨⟨Z665,Z4831,Z665,Z665⟩,⟨Z1508,Z5665,Z1508,Z1508⟩,⟨(R Z2319 u37 37),Z6632,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3164,(R Z7179 u74 74),Z3164,Z3164⟩⟩⟩,⟨⟨⟨Z182,Z3433,Z7368,Z182⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5077,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5980,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),Z6800,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117)⟩⟩,⟨⟨(R Z322 u3 3),Z3651,Z7537,(R Z322 u3 3)⟩,⟨Z1167,Z5236,Z1167,Z1167⟩,⟨(R u48 Z2039 48),Z6145,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2836 u115 115) u117 117),Z6933,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨Z548,Z3864,Z7842,Z548⟩,⟨(R Z1382 u25 25),Z5414,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2218,Z6346,Z2218,Z2218⟩,⟨Z3037,Z7068,Z3037,Z3037⟩⟩,⟨⟨Z697,Z4869,Z697,Z697⟩,⟨(R u96 Z1549 96),Z5743,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2352 48),Z6696,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3228,(R Z7202 u74 74),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3463,Z7397,(R u21 (R u1 Z206 1) 21)⟩,⟨Z1019,Z5114,Z1019,Z1019⟩,⟨Z1864,Z6038,Z1864,Z1864⟩,⟨Z2668,Z6863,Z2668,Z2668⟩⟩,⟨⟨Z354,Z3733,Z7566,Z354⟩,⟨(R u32 Z1212 32),Z5267,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2083,(R Z6174 u74 74),Z2083,Z2083⟩,⟨(R u113 (R u89 Z2928 89) 113),Z6962,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z591,Z3883,Z591,Z591⟩,⟨(R u32 Z1418 32),Z5514,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2239,Z6392,Z2239,Z2239⟩,⟨Z3086,Z7094,Z3086,Z3086⟩⟩,⟨⟨Z745,Z4938,Z745,Z745⟩,⟨(R u96 Z1599 96),Z5773,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2390 112),Z6725,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7259 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z267,Z3517,Z7454,Z267⟩,⟨Z1041,Z5145,Z1041,Z1041⟩,⟨Z1924,Z6075,Z1924,Z1924⟩,⟨(R u118 Z2772 118),Z6886,(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨Z401,Z3793,Z7628,Z401⟩,⟨(R u89 Z1283 89),Z5330,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R u34 Z2141 34),(R Z6228 u74 74),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z2973,Z7020,Z2973,Z2973⟩⟩,⟨⟨Z634,Z4773,Z634,Z634⟩,⟨(R u96 Z1457 96),Z5577,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2275 112),Z6444,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3130 u57 57),Z7155,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5011,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1638 32),Z5849,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2432 112),Z6747,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3328,(R Z7289 u74 74),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3395,Z7319,Z158⟩,⟨(R Z932 u81 81),Z5063,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),Z5951,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨(R u112 Z2477 112),Z6779,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z298,Z3620,Z7488,Z298⟩,⟨(R u118 Z1137 118),Z5197,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2009,Z6108,Z2009,Z2009⟩,⟨Z2797,(R Z6916 u74 74),Z2797,Z2797⟩⟩,⟨⟨Z519,Z3850,Z7820,Z519⟩,⟨(R u89 Z1337 89),Z5380,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2191,Z6294,Z2191,Z2191⟩,⟨Z3009,(R Z7051 u74 74),Z3009,Z3009⟩⟩,⟨⟨Z669,Z4854,Z669,Z669⟩,⟨(R u32 Z1521 32),Z5700,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u101 Z2332 101),Z6646,(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨Z3181,(R Z7185 u74 74),Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z186,Z3439,Z7380,Z186⟩,⟨Z991,Z5088,Z991,Z991⟩,⟨(R u34 Z1820 34),Z6002,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6805,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z330,Z3675,Z7549,Z330⟩,⟨Z1191,Z5247,Z1191,Z1191⟩,⟨(R u48 Z2047 48),Z6154,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2861 u54 54),Z6942,(R Z2861 u54 54),(R Z2861 u54 54)⟩⟩,⟨⟨(R Z559 u67 67),Z3870,Z7852,(R Z559 u67 67)⟩,⟨(R u89 Z1390 89),Z5423,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2225,Z6366,Z2225,Z2225⟩,⟨(R Z3046 u115 115),Z7076,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R Z720 u74 74),Z4896,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1559 96),Z5748,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2362 48),Z6700,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3236,(R Z7211 u74 74),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3491,Z7405,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1024,Z5122,Z1024,Z1024⟩,⟨(R Z1868 u98 98),Z6046,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2672,Z6868,Z2672,Z2672⟩⟩,⟨⟨Z360,Z3759,Z7602,Z360⟩,⟨(R u32 Z1221 32),Z5277,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6180 u74 74),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2936 113),Z6968,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z613 u74 74),Z4733,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1426 32),Z5540,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2247 48),Z6400,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3101,Z7103,Z3101,Z3101⟩⟩,⟨⟨Z749,Z4952,Z749,Z749⟩,⟨(R u96 Z1603 96),Z5788,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2404 48),Z6730,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7264 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z276,Z3524,Z7459,Z276⟩,⟨(R u21 Z1051 21),Z5150,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u118 (R u101 Z1953 101) 118),Z6079,(R u118 (R u101 Z1953 101) 118),(R u118 (R u101 Z1953 101) 118)⟩,⟨(R u118 Z2776 118),Z6894,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R u65 Z443 65),Z3800,Z7776,(R u65 Z443 65)⟩,⟨(R u89 Z1293 89),Z5336,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R u34 Z2150 34),Z6240,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨Z2984,Z7025,Z2984,Z2984⟩⟩,⟨⟨(R Z643 u9 9),Z4789,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u21 Z1475 21),Z5583,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R u112 Z2285 112),Z6575,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3135,Z7160,Z3135,Z3135⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5016,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1644 96),Z5862,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2436 112),(R Z6751 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3337,Z7293,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3417,Z7328,(R (R Z162 u2 2) u3 3)⟩,⟨Z941,Z5067,Z941,Z941⟩,⟨Z1770,(R Z5962 u74 74),Z1770,Z1770⟩,⟨(R u112 Z2481 112),Z6787,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z303,Z3637,Z7497,Z303⟩,⟨(R Z1142 u85 85),Z5211,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z2017 101),Z6114,(R u101 Z2017 101),(R u101 Z2017 101)⟩,⟨(R Z2810 u51 51),Z6923,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3856,Z7828,(R (R Z534 u3 3) u9 9)⟩,⟨Z1348,Z5394,Z1348,Z1348⟩,⟨Z2200,Z6322,Z2200,Z2200⟩,⟨(R (R Z3023 u51 51) u57 57),Z7055,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z677,Z4860,Z677,Z677⟩,⟨(R u32 Z1531 32),Z5707,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u101 Z2338 101),Z6658,(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨(R u118 Z3192 118),(R Z7189 u74 74),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3447,Z7385,(R Z190 u67 67)⟩,⟨Z999,Z5100,Z999,Z999⟩,⟨(R u34 Z1830 34),Z6016,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨Z2645,Z6814,Z2645,Z2645⟩⟩,⟨⟨Z341,Z3697,Z7554,Z341⟩,⟨(R Z1195 u85 85),Z5259,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2061 112),Z6162,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u118 Z2867 118),Z6946,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R Z564 u67 67),Z3874,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u89 Z1398 89),Z5455,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2229,Z6375,Z2229,Z2229⟩,⟨(R Z3051 u115 115),Z7081,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z735,Z4904,Z735,Z735⟩,⟨(R u32 Z1575 32),Z5752,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2376 112),Z6712,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3258,(R Z7218 u74 74),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z247,Z3498,Z7410,Z247⟩,⟨Z1029,Z5133,Z1029,Z1029⟩,⟨(R u101 Z1901 101),Z6051,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2676 u115 115),Z6873,(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨Z375,Z3763,Z7614,Z375⟩,⟨(R u96 Z1236 96),Z5298,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2122,(R Z6200 u74 74),Z2122,Z2122⟩,⟨Z2958,Z7003,Z2958,Z2958⟩⟩,⟨⟨Z618,Z4751,Z618,Z618⟩,⟨(R u96 Z1440 96),Z5548,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2254 48),Z6424,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3107,Z7138,Z3107,Z3107⟩⟩,⟨⟨Z767,Z4978,Z767,Z767⟩,⟨(R u96 Z1607 96),Z5830,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2408 48),Z6734,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3319,(R Z7276 u74 74),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z286,Z3564,Z7471,Z286⟩,⟨(R u21 (R Z1063 u17 17) 21),Z5160,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R u118 (R u101 Z1960 101) 118),Z6090,(R u118 (R u101 Z1960 101) 118),(R u118 (R u101 Z1960 101) 118)⟩,⟨(R u118 Z2780 118),Z6899,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u65 Z450 65),Z3825,Z7781,(R u65 Z450 65)⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5342,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨Z2155,Z6258,Z2155,Z2155⟩,⟨Z2988,Z7033,Z2988,Z2988⟩⟩,⟨⟨Z650,Z4805,Z650,Z650⟩,⟨Z1482,Z5603,Z1482,Z1482⟩,⟨Z2295,Z6586,Z2295,Z2295⟩,⟨Z3143,Z7168,Z3143,Z3143⟩⟩,⟨⟨Z883,Z5022,Z883,Z883⟩,⟨(R u96 Z1648 96),Z5867,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2458 48),(R Z6760 u74 74),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3352,Z7301,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3378,Z7307,(R u65 Z28 65)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5053,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1653 96),Z5875,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2468 48),Z6766,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z291,Z3613,Z7477,Z291⟩,⟨Z1095,Z5178,Z1095,Z1095⟩,⟨Z1997,Z6096,Z1997,Z1997⟩,⟨(R u118 (R Z2785 u117 117) 118),(R Z6904 u74 74),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨Z478,Z3830,Z7791,Z478⟩,⟨Z1322,Z5368,Z1322,Z1322⟩,⟨(R Z2183 u98 98),Z6270,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2995,(R Z7039 u74 74),Z2995,Z2995⟩⟩,⟨⟨Z658,Z4819,Z658,Z658⟩,⟨Z1502,Z5649,Z1502,Z1502⟩,⟨Z2311,Z6598,Z2311,Z2311⟩,⟨(R Z3156 u117 117),(R Z7173 u74 74),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩⟩,⟨⟨⟨Z179,Z3428,Z7364,Z179⟩,⟨Z967,Z5072,Z967,Z967⟩,⟨Z1796,Z5974,Z1796,Z1796⟩,⟨(R u112 Z2487 112),Z6793,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z316,Z3645,Z7533,Z316⟩,⟨(R u21 Z1161 21),Z5228,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2028,Z6134,Z2028,Z2028⟩,⟨Z2833,Z6930,Z2833,Z2833⟩⟩,⟨⟨Z542,Z3861,Z7838,Z542⟩,⟨Z1378,Z5401,Z1378,Z1378⟩,⟨Z2208,Z6340,Z2208,Z2208⟩,⟨Z3031,Z7065,Z3031,Z3031⟩⟩,⟨⟨Z693,Z4866,Z693,Z693⟩,⟨(R u96 Z1546 96),Z5730,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2349 48),Z6670,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3222,(R Z7199 u74 74),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3456,Z7394,(R u1 Z199 1)⟩,⟨Z1016,Z5108,Z1016,Z1016⟩,⟨Z1852,Z6030,Z1852,Z1852⟩,⟨(R (R Z2650 u50 50) u51 51),Z6853,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R Z351 u67 67),Z3706,Z7563,(R Z351 u67 67)⟩,⟨(R Z1200 u85 85),Z5264,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u112 Z2073 112),(R Z6171 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2921 113),Z6956,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z586,Z3879,Z586,Z586⟩,⟨Z1403,Z5505,Z1403,Z1403⟩,⟨Z2236,Z6386,Z2236,Z2236⟩,⟨Z3077,Z7091,Z3077,Z3077⟩⟩,⟨⟨Z740,Z4926,Z740,Z740⟩,⟨(R u32 Z1580 32),Z5768,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2387 112),Z6718,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3264,(R Z7225 u74 74),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z261,Z3506,Z7420,Z261⟩,⟨Z1038,Z5141,Z1038,Z1038⟩,⟨(R (R u101 (R Z1920 u97 97) 101) u117 117),Z6068,(R (R u101 (R Z1920 u97 97) 101) u117 117),(R (R u101 (R Z1920 u97 97) 101) u117 117)⟩,⟨(R u49 (R u21 Z2694 21) 49),Z6883,(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩⟩,⟨⟨Z382,Z3771,Z7620,Z382⟩,⟨(R u96 Z1245 96),Z5309,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2135 u97 97),(R Z6218 u74 74),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7016,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z628,Z4761,Z628,Z628⟩,⟨(R u96 Z1451 96),Z5569,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2269 112),Z6436,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3120,Z7144,Z3120,Z3120⟩⟩,⟨⟨Z774,Z5002,Z774,Z774⟩,⟨(R u32 Z1632 32),Z5837,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2429 112),Z6744,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3325,(R Z7282 u74 74),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3392,Z7316,(R u65 Z67 65)⟩,⟨Z926,Z5059,Z926,Z926⟩,⟨(R u96 Z1657 96),Z5895,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2474 112),Z6775,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z295,Z3617,Z7485,Z295⟩,⟨Z1107,Z5186,Z1107,Z1107⟩,⟨(R u101 Z2004 101),(R Z6102 u74 74),(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨Z2791,(R Z6913 u74 74),Z2791,Z2791⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3847,Z7795,(R (R Z484 u2 2) u9 9)⟩,⟨Z1327,Z5377,Z1327,Z1327⟩,⟨(R (R Z2187 u74 74) u98 98),Z6282,(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨Z2999,(R Z7047 u74 74),Z2999,Z2999⟩⟩,⟨⟨Z666,Z4833,Z666,Z666⟩,⟨(R u89 Z1511 89),Z5671,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u101 Z2326 101),Z6638,(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨Z3165,(R Z7181 u74 74),Z3165,Z3165⟩⟩⟩,⟨⟨⟨Z183,Z3434,Z7369,Z183⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5078,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5994,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6802,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨(R Z323 u3 3),Z3658,Z7538,(R Z323 u3 3)⟩,⟨Z1180,Z5237,Z1180,Z1180⟩,⟨(R u48 Z2041 48),Z6146,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2838 u115 115),Z6937,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z550,Z3866,Z7849,Z550⟩,⟨Z1385,Z5416,Z1385,Z1385⟩,⟨Z2219,Z6348,Z2219,Z2219⟩,⟨Z3038,Z7069,Z3038,Z3038⟩⟩,⟨⟨Z706,Z4875,Z706,Z706⟩,⟨(R u96 Z1556 96),Z5744,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2359 48),Z6697,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3232,(R Z7206 u74 74),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3465,Z7398,(R u21 (R u1 Z211 1) 21)⟩,⟨Z1021,Z5116,Z1021,Z1021⟩,⟨(R Z1865 u98 98),Z6040,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2669,Z6865,Z2669,Z2669⟩⟩,⟨⟨Z356,Z3735,Z7598,Z356⟩,⟨(R u32 Z1215 32),Z5269,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2084,(R Z6175 u74 74),Z2084,Z2084⟩,⟨(R u113 Z2930 113),Z6964,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z600,Z3884,Z600,Z600⟩,⟨(R u32 Z1419 32),Z5535,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2240,Z6394,Z2240,Z2240⟩,⟨Z3087,Z7098,Z3087,Z3087⟩⟩,⟨⟨Z746,Z4939,Z746,Z746⟩,⟨(R u96 Z1600 96),Z5783,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2399,Z6727,Z2399,Z2399⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7261 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3519,Z7455,(R Z268 u2 2)⟩,⟨(R u21 Z1044 21),Z5146,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u34 Z1937 34),Z6076,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u118 Z2773 118),Z6887,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z403,Z3794,Z7629,Z403⟩,⟨(R u89 Z1284 89),Z5331,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u34 Z2144 34),(R Z6230 u74 74),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z2975,Z7021,Z2975,Z2975⟩⟩,⟨⟨Z638,Z4774,Z638,Z638⟩,⟨(R u96 Z1458 96),Z5579,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2279 112),Z6446,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3131 u57 57),Z7156,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5012,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1640 32),Z5851,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2433 112),(R Z6748 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3331,(R Z7290 u74 74),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3397,Z7323,Z159⟩,⟨(R Z933 u81 81),Z5064,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),Z5954,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,⟨(R u112 Z2478 112),Z6780,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z299,Z3632,Z7492,Z299⟩,⟨(R u118 Z1139 118),Z5198,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u101 Z2014 101),Z6110,(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨Z2801,Z6917,Z2801,Z2801⟩⟩,⟨⟨Z522,Z3852,Z7821,Z522⟩,⟨(R u89 Z1338 89),Z5381,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2197,Z6297,Z2197,Z2197⟩,⟨Z3018,(R Z7052 u74 74),Z3018,Z3018⟩⟩,⟨⟨Z670,Z4857,Z670,Z670⟩,⟨(R u32 Z1522 32),Z5701,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2334,Z6648,Z2334,Z2334⟩,⟨(R Z3182 u54 54),(R Z7186 u74 74),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨Z187,Z3443,Z7381,Z187⟩,⟨Z992,Z5091,Z992,Z992⟩,⟨(R u34 Z1821 34),Z6006,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6809,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z335,Z3679,Z7550,Z335⟩,⟨Z1192,Z5248,Z1192,Z1192⟩,⟨(R u48 Z2048 48),Z6156,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2864 u54 54),Z6943,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R Z560 u67 67),Z3871,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1394,Z5424,Z1394,Z1394⟩,⟨Z2226,Z6368,Z2226,Z2226⟩,⟨(R Z3047 u115 115),Z7078,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z721,Z4897,Z721,Z721⟩,⟨(R u96 Z1561 96),Z5749,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2363 48),Z6704,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3248,(R Z7212 u74 74),Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3493,Z7407,(R u65 Z231 65)⟩,⟨Z1025,Z5127,Z1025,Z1025⟩,⟨Z1869,Z6048,Z1869,Z1869⟩,⟨Z2673,Z6870,Z2673,Z2673⟩⟩,⟨⟨Z365,Z3760,Z7603,Z365⟩,⟨(R u96 Z1229 96),Z5280,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6182 u74 74),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u113 (R u89 Z2937 89) 113),Z6969,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨(R Z614 u74 74),Z4741,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1430 32),Z5541,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2248 48),Z6414,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3103,Z7104,Z3103,Z3103⟩⟩,⟨⟨Z761,Z4956,Z761,Z761⟩,⟨(R u96 Z1604 96),Z5813,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2405 48),(R Z6731 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7272 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z283,Z3525,Z7460,Z283⟩,⟨(R u21 Z1052 21),Z5151,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨(R u101 Z1954 101),Z6080,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨(R u118 Z2777 118),Z6895,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z3820,Z7778,(R u89 (R u65 Z446 65) 89)⟩,⟨(R u89 Z1296 89),Z5337,(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨(R u34 Z2151 34),Z6242,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨Z2985,Z7026,Z2985,Z2985⟩⟩,⟨⟨(R Z644 u9 9),Z4792,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1476,Z5584,Z1476,Z1476⟩,⟨(R u112 Z2286 112),Z6576,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3137,Z7161,Z3137,Z3137⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5017,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1645 96),Z5864,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2437 112),(R Z6755 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3339,Z7294,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3418,Z7329,(R (R Z163 u2 2) u3 3)⟩,⟨(R (R Z958 u17 17) u51 51),Z5068,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z5964 u74 74),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2482 112),Z6789,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z308,Z3639,Z7498,Z308⟩,⟨Z1148,Z5213,Z1148,Z1148⟩,⟨(R u101 Z2018 101),Z6115,(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨(R Z2813 u51 51),Z6925,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3857,Z7829,(R (R Z536 u3 3) u9 9)⟩,⟨Z1351,Z5397,Z1351,Z1351⟩,⟨Z2203,Z6324,Z2203,Z2203⟩,⟨(R (R Z3025 u51 51) u57 57),Z7059,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z678,Z4861,Z678,Z678⟩,⟨(R u32 Z1532 32),Z5712,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u101 Z2339 101),Z6660,(R u101 Z2339 101),(R u101 Z2339 101)⟩,⟨(R u118 Z3193 118),(R Z7193 u74 74),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3451,Z7386,(R Z191 u67 67)⟩,⟨Z1001,Z5104,Z1001,Z1001⟩,⟨(R u34 Z1832 34),Z6018,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨Z2646,Z6815,Z2646,Z2646⟩⟩,⟨⟨Z346,Z3699,Z7555,Z346⟩,⟨(R Z1196 u85 85),Z5260,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u112 Z2064 112),Z6164,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u118 Z2869 118),Z6950,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z565,Z3875,Z565,Z565⟩,⟨(R u89 Z1399 89),Z5459,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2230,Z6376,Z2230,Z2230⟩,⟨Z3052,Z7082,Z3052,Z3052⟩⟩,⟨⟨Z736,Z4910,Z736,Z736⟩,⟨(R u32 Z1576 32),Z5760,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2377 112),Z6713,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3259,(R Z7220 u74 74),Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z249,Z3500,Z7414,Z249⟩,⟨Z1030,Z5137,Z1030,Z1030⟩,⟨(R u101 Z1906 101),Z6052,(R u101 Z1906 101),(R u101 Z1906 101)⟩,⟨(R Z2677 u115 115),Z6878,(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨Z377,Z3764,Z7615,Z377⟩,⟨(R u96 Z1238 96),Z5303,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2130 u97 97),(R Z6206 u74 74),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2959,Z7005,Z2959,Z2959⟩⟩,⟨⟨Z620,Z4754,Z620,Z620⟩,⟨(R u96 Z1444 96),Z5550,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2255 48),Z6426,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3108,Z7139,Z3108,Z3108⟩⟩,⟨⟨Z768,Z4981,Z768,Z768⟩,⟨(R u96 Z1608 96),Z5831,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2409 48),Z6735,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3320,(R Z7277 u74 74),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z287,Z3572,Z7472,Z287⟩,⟨(R u21 (R Z1064 u17 17) 21),Z5164,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨Z1977,Z6092,Z1977,Z1977⟩,⟨(R u118 (R Z2781 u117 117) 118),Z6900,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z3826,Z7783,(R u89 (R u65 Z452 65) 89)⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5345,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨(R u34 Z2156 34),Z6259,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2991,Z7034,Z2991,Z2991⟩⟩,⟨⟨Z651,Z4806,Z651,Z651⟩,⟨(R u21 Z1486 21),Z5610,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2301,Z6588,Z2301,Z2301⟩,⟨Z3147,Z7169,Z3147,Z3147⟩⟩,⟨⟨Z894,Z5028,Z894,Z894⟩,⟨(R u96 Z1649 96),Z5868,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2461 48),(R Z6762 u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3357,Z7303,Z3357,Z3357⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42502 ok42502)
