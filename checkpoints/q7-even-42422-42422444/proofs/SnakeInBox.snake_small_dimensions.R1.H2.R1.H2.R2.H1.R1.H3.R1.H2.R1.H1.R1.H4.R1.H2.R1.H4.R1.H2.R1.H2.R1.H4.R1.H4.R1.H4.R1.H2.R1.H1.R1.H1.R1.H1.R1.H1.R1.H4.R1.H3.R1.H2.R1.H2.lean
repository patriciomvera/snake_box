import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s26502 : Store4 := (node (node (node (node (node (node (lf 2113602) (lf 900812289283219496) (lf 2113602) (lf 2113602)) (node (lf 11879686285) (lf 9371729701549977747484) (lf 11879686285) (lf 11879686285)) (node (lf 5436448785) (lf 9372081014206750490710) (lf 5436448785) (lf 5436448785)) (node (lf 2089087) (lf 7748542315054057996300) (lf 2089087) (lf 2089087))) (node (node (lf 95118293049483) (lf 702640708720492560) (lf 95118293049483) (lf 95118293049483)) (node (lf 30239992635415) (lf 981880382318559262) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401685) (lf 88520215805966) (lf 5973401685) (lf 5973401685)) (node (lf 3244315) (lf 9224254824853300346902) (lf 3244315) (lf 3244315))) (node (node (lf 30238650343447) (lf 8855391997673941401616) (lf 30238650343447) (lf 30238650343447)) (node (lf 16980091037) (lf 9371873823335123632168) (lf 16980091037) (lf 16980091037)) (node (lf 14832853149) (lf 1157536165243994138) (lf 14832853149) (lf 14832853149)) (lf 3391821)) (node (node (lf 8117414157133615939724) (lf 7379535382582227583000) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1646665) (lf 7822320306140008218676) (lf 1646665) (lf 1646665)) (node (lf 201218144714798) (lf 1098989370558283850) (lf 201218144714798) (lf 201218144714798)) (lf 3375485))) (node (node (node (lf 10134560903) (lf 1116988373153112110) (lf 10134560903) (lf 10134560903)) (node (lf 1450033) (lf 9371783744745506291740) (lf 1450033) (lf 1450033)) (node (lf 1522263958689046594) (lf 88519813005320) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 3162371) (lf 7453367389375915655182) (lf 3162371) (lf 3162371))) (node (node (lf 1171471) (lf 954842291477135376) (lf 1171471) (lf 1171471)) (node (lf 8120639541) (lf 1144016568389681182) (lf 8120639541) (lf 8120639541)) (node (lf 16711885001) (lf 1157562552718147598) (lf 16711885001) (lf 16711885001)) (node (lf 3309861) (lf 9224254827052323602458) (lf 3309861) (lf 3309861))) (node (node (lf 1253401) (lf 7379400274593406222360) (lf 1253401) (lf 1253401)) (node (lf 516145) (lf 7822338316140471222316) (lf 516145) (lf 516145)) (node (lf 14967070927) (lf 90170758856740) (lf 14967070927) (lf 14967070927)) (lf 3359067)) (node (node (lf 270365) (lf 9150539907251877609496) (lf 270365) (lf 270365)) (node (lf 1486237360290619458) (lf 7896161326730020814902) (lf 1486237360290619458) (lf 1486237360290619458)) (node (lf 139104933028021) (lf 1157562559563251828) (lf 139104933028021) (lf 139104933028021)) (lf 900799095143686160))) (node (node (node (lf 110512261111943) (lf 1144024264971190339) (lf 110512261111943) (lf 110512261111943)) (node (lf 11879653521) (lf 9371900838335818137628) (lf 11879653521) (lf 11879653521)) (node (lf 64327135158293) (lf 1125988426656464904) (lf 64327135158293) (lf 64327135158293)) (node (lf 3383707) (lf 90162503909396) (lf 3383707) (lf 3383707))) (node (node (lf 1187857) (lf 7527055287578597376016) (lf 1187857) (lf 1187857)) (node (lf 8254890043) (lf 1080981565829988382) (lf 8254890043) (lf 8254890043)) (node (lf 104576584825608357357895706) (lf 10805379092) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326251) (lf 107760058925094) (lf 3326251) (lf 3326251))) (node (node (lf 50029859676187) (lf 6420223625954293252120) (lf 50029859676187) (lf 50029859676187)) (node (lf 1515697) (lf 9150422825756193669166) (lf 1515697) (lf 1515697)) (node (lf 1810649) (lf 10805493798) (lf 1810649) (lf 1810649)) (lf 3211625)) (node (node (lf 98967322140804) (lf 900805692213149724) (lf 98967322140804) (lf 98967322140804)) (node (lf 12249052440094493409292) (lf 8855419042361449857082) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 113643749955258445950943320) (lf 675614717875765256) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 954846689523949592))) (node (node (node (lf 13624254603) (lf 1144050653250650179) (lf 13624254603) (lf 13624254603)) (node (lf 29140480991253) (lf 819747494782369822) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098997070630109380) (lf 909815644810723340) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3457297) (lf 7919697940) (lf 3457297) (lf 3457297))) (node (node (lf 7674638256168252833928) (lf 8043618164838932889616) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1126004372998078618) (lf 8855220874082240544808) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8191345281055680184474) (lf 945844442500841494) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3547567) (lf 9224281871739832057924) (lf 3547567) (lf 3547567))) (node (node (lf 981886983818403978) (lf 6715425574329711493144) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 112713432342661) (lf 7896161322331974303790) (lf 112713432342661) (lf 112713432342661)) (node (lf 1621361843598065704) (lf 945863679390810145) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3228023)) (node (node (lf 101166882300068) (lf 9371702679952213475356) (lf 101166882300068) (lf 101166882300068)) (node (lf 5302214671) (lf 9372062992111659581512) (lf 5302214671) (lf 5302214671)) (node (lf 139105067032763) (lf 9002920909869565952008) (lf 139105067032763) (lf 139105067032763)) (lf 1080949679992627228)))) (node (node (node (node (lf 1138823) (lf 1144006672785104936) (lf 1138823) (lf 1138823)) (node (lf 1433647) (lf 9150395794262824747036) (lf 1433647) (lf 1433647)) (node (lf 14027448525) (lf 9372081028500401651824) (lf 14027448525) (lf 14027448525)) (node (lf 140754603163838) (lf 945832894541742092) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 112710479126669) (lf 6641530507245635469328) (lf 112710479126669) (lf 112710479126669)) (node (lf 93694038668630720082395158) (lf 837768490630152222) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8120901717) (lf 882794047180668942) (lf 8120901717) (lf 8120901717)) (node (lf 3391773) (lf 909809596020375574) (lf 3391773) (lf 3391773))) (node (node (lf 1252047977422454807) (lf 9298140877041540218896) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4228309023) (lf 9371909852132142661672) (lf 4228309023) (lf 4228309023)) (node (lf 14832738461) (lf 141297579786266) (lf 14832738461) (lf 14832738461)) (lf 3359055)) (node (node (lf 52228882915351) (lf 7822320290746845429784) (lf 52228882915351) (lf 52228882915351)) (node (lf 12101532535098593320968) (lf 9371900851529957670964) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 13577380161131920359472) (lf 1157562556744679498) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3473789))) (node (node (node (lf 1237127) (lf 1116991671687995444) (lf 1237127) (lf 1237127)) (node (lf 3288702993) (lf 8855337961075482624028) (lf 3288702993) (lf 3288702993)) (node (lf 118211795902611) (lf 738678858701897736) (lf 118211795902611) (lf 118211795902611)) (node (lf 3227907) (lf 9224254820455253835790) (lf 3227907) (lf 3227907))) (node (node (lf 43433863667727) (lf 6420223621556246741008) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416639157) (lf 981894675969933342) (lf 12416639157) (lf 12416639157)) (node (lf 1794139) (lf 141297579147284) (lf 1794139) (lf 1794139)) (node (lf 3227943) (lf 909811795043631130) (lf 3227943) (lf 3227943))) (node (node (lf 31337759285257) (lf 8043483061248158040088) (lf 31337759285257) (lf 31337759285257)) (node (lf 1056825) (lf 9371927868729675431980) (lf 1056825) (lf 1056825)) (node (lf 17114587343) (lf 90170758971428) (lf 17114587343) (lf 17114587343)) (lf 3318163)) (node (node (lf 1319065) (lf 8855401009271242670104) (lf 1319065) (lf 1319065)) (node (lf 120410416439435) (lf 9150548930943806783542) (lf 120410416439435) (lf 120410416439435)) (node (lf 138555110105268) (lf 7453124191697502322696) (lf 138555110105268) (lf 138555110105268)) (lf 1080943082922860560))) (node (node (node (lf 92919001391241) (lf 963883575726948419) (lf 92919001391241) (lf 92919001391241)) (node (lf 1378133375436881971) (lf 9371909845535072895004) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 102762974726248130400632852) (lf 141296639574028) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3293449) (lf 111055640772628) (lf 3293449) (lf 3293449))) (node (node (lf 26939175854089) (lf 8855220860888101011472) (lf 26939175854089) (lf 26939175854089)) (node (lf 8254873651) (lf 1135026961187029022) (lf 8254873651) (lf 8254873651)) (node (lf 138003542139083) (lf 10805493780) (lf 138003542139083) (lf 138003542139083)) (node (lf 3195187) (lf 111058593857574) (lf 3195187) (lf 3195187))) (node (node (lf 1270064574955225115) (lf 7379454317788934766616) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 2105521) (lf 7822320302841473335342) (lf 2105521) (lf 2105521)) (node (lf 1777873) (lf 882803394304573490) (lf 1777873) (lf 1777873)) (lf 3285391)) (node (node (lf 161631296618535) (lf 963856087935860764) (lf 161631296618535) (lf 161631296618535)) (node (lf 121509793849541) (lf 9372026955618059157562) (lf 121509793849541) (lf 121509793849541)) (node (lf 140754200461528) (lf 7453223270889304653832) (lf 140754200461528) (lf 140754200461528)) (lf 1116976278525206552))) (node (node (node (lf 909811796654784651) (lf 6198790635077291409424) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 101716973740197) (lf 981877083783626782) (lf 101716973740197) (lf 101716973740197)) (node (lf 65427317907539) (lf 141296640262156) (lf 65427317907539) (lf 65427317907539)) (node (lf 3277077) (lf 693636813906198550) (lf 3277077) (lf 3277077))) (node (node (lf 12013756563) (lf 7822320286348798918672) (lf 12013756563) (lf 12013756563)) (node (lf 4094009373) (lf 7822230227550390878248) (lf 4094009373) (lf 4094009373)) (node (lf 6241869909) (lf 1157559254720086038) (lf 6241869909) (lf 6241869909)) (node (lf 3342661) (lf 9224317900536851087428) (lf 3342661) (lf 3342661))) (node (node (lf 15944730714125) (lf 7896017195049270280216) (lf 15944730714125) (lf 15944730714125)) (node (lf 112163609419908) (lf 8855419035764380090414) (lf 112163609419908) (lf 112163609419908)) (node (lf 16980222125) (lf 107762944901188) (lf 16980222125) (lf 16980222125)) (lf 3408249)) (node (node (lf 828759099802157192) (lf 7600833263271384809500) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14027448463) (lf 9298239990318203011150) (lf 14027448463) (lf 14027448463)) (node (lf 1144052860663316666) (lf 639588120819515404) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 95662008287262)))) (node (node (node (node (lf 9463472261) (lf 837765192699297838) (lf 9463472261) (lf 9463472261)) (node (lf 385039) (lf 7379517370382741323804) (lf 385039) (lf 385039)) (node (lf 14027432137) (lf 88520216551438) (lf 14027432137) (lf 14027432137)) (node (lf 1056895) (lf 7231799294908138962958) (lf 1056895) (lf 1056895))) (node (node (lf 112711552835717) (lf 7822122127965194256400) (lf 112711552835717) (lf 112711552835717)) (node (lf 855785096552530070) (lf 981883680853491742) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 8120901657) (lf 1157540562485264398) (lf 8120901657) (lf 8120901657)) (node (lf 3359007) (lf 909811792090546202) (lf 3359007) (lf 3359007))) (node (node (lf 118207768879251) (lf 9372062961325334003728) (lf 118207768879251) (lf 118207768879251)) (node (lf 8523341855) (lf 7527055302971760164908) (lf 8523341855) (lf 8523341855)) (node (lf 6376087583) (lf 141297579900954) (lf 6376087583) (lf 6376087583)) (lf 3277139)) (node (node (lf 52228882882575) (lf 9298059816646293913624) (lf 52228882882575) (lf 52228882882575)) (node (lf 13490495625) (lf 9372080995515052818484) (lf 13490495625) (lf 13490495625)) (node (lf 68727597867061) (lf 115459526410322) (lf 68727597867061) (lf 68727597867061)) (lf 3383707))) (node (node (node (lf 40134926016521) (lf 1144014369366499382) (lf 40134926016521) (lf 40134926016521)) (node (lf 7583703057) (lf 7822338307344378200092) (lf 7583703057) (lf 7583703057)) (node (lf 981902380739747986) (lf 1157532865501102088) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 3318163) (lf 909805197973864462) (lf 3318163) (lf 3318163))) (node (node (lf 96216999387271) (lf 6420241635954756255760) (lf 96216999387271) (lf 96216999387271)) (node (lf 12416622761) (lf 954876376337989662) (lf 12416622761) (lf 12416622761)) (node (lf 67626341195859) (lf 17247289364) (lf 67626341195859) (lf 67626341195859)) (node (lf 3424553) (lf 7748515306650433257508) (lf 3424553) (lf 3424553))) (node (node (lf 84628054252200188107194376) (lf 810731499300306968) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1564857) (lf 7600878309163263246382) (lf 1564857) (lf 1564857)) (node (lf 761937) (lf 107762944606246) (lf 761937) (lf 761937)) (lf 3473761)) (node (node (lf 160531650773029) (lf 9298239960631389061144) (lf 160531650773029) (lf 160531650773029)) (node (lf 119860593516682) (lf 9372062982216054931510) (lf 119860593516682) (lf 119860593516682)) (node (lf 69827109511223) (lf 74769340989448) (lf 69827109511223) (lf 69827109511223)) (lf 83567380250648))) (node (node (node (lf 6198790635083801870468) (lf 1144030862041055299) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 102816619602099) (lf 9371927859933582409756) (lf 102816619602099) (lf 102816619602099)) (node (lf 121510330785989) (lf 1157509776025010188) (lf 121510330785989) (lf 121510330785989)) (node (lf 3293453) (lf 909834881834975252) (lf 3293453) (lf 3293453))) (node (node (lf 82209907429036952849072140) (lf 7822230214356251344912) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 138001528610995) (lf 1144052852273938462) (lf 138001528610995) (lf 138001528610995)) (node (lf 122610245066907) (lf 1157509776696098838) (lf 122610245066907) (lf 122610245066907)) (node (lf 3359031) (lf 882803391418892338) (lf 3359031) (lf 3359031))) (node (node (lf 120407060603027) (lf 7527046284777389129752) (lf 120407060603027) (lf 120407060603027)) (node (lf 614467) (lf 9371846805035894243374) (lf 614467) (lf 614467)) (node (lf 1712289) (lf 141299190399026) (lf 1712289) (lf 1712289)) (lf 3441009)) (node (node (lf 22542605918217) (lf 6420223628153316507676) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758980237) (lf 8855365006862502707272) (lf 13758980237) (lf 13758980237)) (node (lf 2056315) (lf 945830694041731080) (lf 2056315) (lf 2056315)) (lf 756690503801831452))) (node (node (node (lf 42334217707533) (lf 6862873421732043227152) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702322573477) (lf 918828887084204062) (lf 134702322573477) (lf 134702322573477)) (node (lf 103367511432038939215151126) (lf 1125988426924900364) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326231) (lf 909809593067290646) (lf 3326231) (lf 3326231))) (node (node (lf 29139004497941) (lf 9150485859658302554128) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685107373) (lf 8855256902879259574312) (lf 12685107373) (lf 12685107373)) (node (lf 8389369941) (lf 738678859909857306) (lf 8389369941) (lf 8389369941)) (node (lf 3457353) (lf 1126007667170394180) (lf 3457353) (lf 3457353))) (node (node (lf 51129237069837) (lf 7379517368183718068248) (lf 51129237069837) (lf 51129237069837)) (node (lf 1695945) (lf 9372026949020989390894) (lf 1695945) (lf 1695945)) (node (lf 16913105068) (lf 107762945015876) (lf 16913105068) (lf 16913105068)) (lf 3506553)) (node (node (lf 19998916652) (lf 9371720694350722990108) (lf 19998916652) (lf 19998916652)) (node (lf 999913480378728590) (lf 9298122900026426048596) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 14020102025499227619420) (lf 7453223273088327909388) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 116553870237726)))) (node (node (node (node (lf 13221601413) (lf 954858784151855150) (lf 13221601413) (lf 13221601413)) (node (lf 11812593806) (lf 7527109337371195686940) (lf 11812593806) (lf 11812593806)) (node (lf 14027399313) (lf 725156514947497992) (lf 14027399313) (lf 14027399313)) (node (lf 2105599) (lf 882783596853903374) (lf 2105599) (lf 2105599))) (node (node (lf 7527046280383705464964) (lf 9371648630159615164432) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3825655861) (lf 1080963973643681822) (lf 3825655861) (lf 3825655861)) (node (lf 14564384921) (lf 1157559254183215118) (lf 14564384921) (lf 14564384921)) (node (lf 3522847) (lf 7748515301152875118618) (lf 3522847) (lf 3522847))) (node (node (lf 963870386017198226) (lf 6346382606463792283672) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12819292335) (lf 7527109346167288709164) (lf 12819292335) (lf 12819292335)) (node (lf 8523604047) (lf 801730904430362660) (lf 8523604047) (lf 8523604047)) (lf 3424597)) (node (node (lf 86441664369572614550798350) (lf 7896134288639582126104) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1663051) (lf 8855337975369133785142) (lf 1663051) (lf 1663051)) (node (lf 1675407239156768820) (lf 10805493864) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 756683906732064784))) (node (node (node (lf 1188989886728896521) (lf 918844280247222339) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 16174686383) (lf 7896161312436369653788) (lf 16174686383) (lf 16174686383)) (node (lf 1744981) (lf 88519813693448) (lf 1744981) (lf 1744981)) (node (lf 3449251) (lf 882787994900283412) (lf 3449251) (lf 3449251))) (node (node (lf 7600842263877932630150) (lf 8043555114444149587984) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16711622825) (lf 963886874261880862) (lf 16711622825) (lf 16711622825)) (node (lf 50033349713947) (lf 141300398063636) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195179) (lf 909817292601770020) (lf 3195179) (lf 3195179))) (node (node (lf 7969822190145161576584) (lf 981868287690522648) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1548473) (lf 9371765740242601426990) (lf 1548473) (lf 1548473)) (node (lf 1827033) (lf 10805379110) (lf 1827033) (lf 1827033)) (lf 3228003)) (node (node (lf 99517145063557) (lf 756690501989810204) (lf 99517145063557) (lf 99517145063557)) (node (lf 51132458688525) (lf 8043699252721969889338) (lf 51132458688525) (lf 51132458688525)) (node (lf 1684412239320891446) (lf 5682272789415183171592) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 819738699561877528))) (node (node (node (lf 7379454317793767399558) (lf 1144031961552699459) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 100067639189650) (lf 9372062967922403770396) (lf 100067639189650) (lf 100067639189650)) (node (lf 134705007206597) (lf 141296639721484) (lf 134705007206597) (lf 134705007206597)) (node (lf 3326223) (lf 111057654333460) (lf 3326223) (lf 3326223))) (node (node (lf 97316511015053) (lf 8043600150440423374864) (lf 97316511015053) (lf 97316511015053)) (node (lf 1126004373065261234) (lf 7379481348182792060968) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 120410684874907) (lf 801729254424723478) (lf 120410684874907) (lf 120410684874907)) (node (lf 3408193) (lf 7748542345840383574084) (lf 3408193) (lf 3408193))) (node (node (lf 120409073868939) (lf 7379481339386699038744) (lf 120409073868939) (lf 120409073868939)) (node (lf 1459208065542299714) (lf 8855364992568851546158) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 66528037642281) (lf 141299190513714) (lf 66528037642281) (lf 66528037642281)) (lf 3178869)) (node (node (lf 57727649128457) (lf 7600815248872875294748) (lf 57727649128457) (lf 57727649128457)) (node (lf 13758931085) (lf 8855401035659521736776) (lf 13758931085) (lf 13758931085)) (node (lf 69827243499579) (lf 882780300735184904) (lf 69827243499579) (lf 69827243499579)) (lf 837755297094647836))) (node (node (node (lf 1207006484530069517) (lf 7822104113566684741648) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 1098979476296319140) (lf 900815587817930782) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14430134423) (lf 725162012908371982) (lf 14430134423) (lf 14430134423)) (node (lf 3473689) (lf 7453367393773962166294) (lf 3473689) (lf 3473689))) (node (node (lf 1243022086335823893) (lf 9371864802941729341456) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12685058205) (lf 8043618178033072422952) (lf 12685058205) (lf 12685058205)) (node (lf 8389369885) (lf 801729254693158938) (lf 8389369885) (lf 8389369885)) (node (lf 3195211) (lf 9224317903835385970762) (lf 3195211) (lf 3195211))) (node (node (lf 85837127663781805736230924) (lf 8855256894083166552088) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1761487) (lf 9371765743541136310324) (lf 1761487) (lf 1761487)) (node (lf 7583948847) (lf 945866983227408458) (lf 7583948847) (lf 7583948847)) (lf 3244411)) (node (node (lf 3020201997) (lf 7600842270470639566876) (lf 3020201997) (lf 3020201997)) (node (lf 7583965263) (lf 9372081013107238862932) (lf 7583965263) (lf 7583965263)) (node (lf 16980599029) (lf 7748434228663000907788) (lf 16980599029) (lf 16980599029)) (lf 136347495456798))))) (node (node (node (node (node (lf 1106053) (lf 918826688061136936) (lf 1106053) (lf 1106053)) (node (lf 11611185293) (lf 6862999529118679597084) (lf 11611185293) (lf 11611185293)) (node (lf 7583965257) (lf 9372026973210245202010) (lf 7583965257) (lf 7583965257)) (node (lf 8523833463) (lf 909804097522712588) (lf 8523833463) (lf 8523833463))) (node (node (lf 112711552835723) (lf 6198808649475800924176) (lf 112711552835723) (lf 112711552835723)) (node (lf 65424633258023) (lf 1080959575597105182) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973401673) (lf 141296773939214) (lf 5973401673) (lf 5973401673)) (node (lf 3277083) (lf 7748542320551616135190) (lf 3277083) (lf 3277083))) (node (node (lf 47830836387863) (lf 9371900831738748370960) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228341815) (lf 7896161319033439420456) (lf 4228341815) (lf 4228341815)) (node (lf 14832804045) (lf 945844442769276954) (lf 14832804045) (lf 14832804045)) (lf 3440973)) (node (node (lf 990895282853224588) (lf 8043618169236979400728) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 57729259970569) (lf 7822338320538517733428) (lf 57729259970569) (lf 57729259970569)) (node (lf 201219084238894) (lf 111061479899210) (lf 201219084238894) (lf 201219084238894)) (lf 3391869))) (node (node (node (lf 1122439) (lf 1135002771931029550) (lf 1122439) (lf 1122439)) (node (lf 3288719405) (lf 7600959364060951412764) (lf 3288719405) (lf 3288719405)) (node (lf 1522266157712302146) (lf 141296371138568) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 3187075) (lf 7748515294555805351950) (lf 3187075) (lf 3187075))) (node (node (lf 25840603766799) (lf 981863889644011536) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825541145) (lf 927851479636181022) (lf 3825541145) (lf 3825541145)) (node (lf 14564270233) (lf 88520752545812) (lf 14564270233) (lf 14564270233)) (node (lf 3326245) (lf 7748542322750639390746) (lf 3326245) (lf 3326245))) (node (node (lf 13745439023113) (lf 7526974227183351070744) (lf 13745439023113) (lf 13745439023113)) (node (lf 499769) (lf 7896161321232462676012) (lf 499769) (lf 499769)) (node (lf 17114587355) (lf 141298250874916) (lf 17114587355) (lf 17114587355)) (lf 3391835)) (node (node (lf 270361) (lf 9298113859841822457880) (lf 270361) (lf 270361)) (node (lf 120410416455883) (lf 9371900852629469298742) (lf 120410416455883) (lf 120410416455883)) (node (lf 136905641074869) (lf 141304022384758) (lf 136905641074869) (lf 136905641074869)) (lf 927820693310562320))) (node (node (node (lf 92919001325701) (lf 981896874993221699) (lf 92919001325701) (lf 92919001325701)) (node (lf 16174686377) (lf 8043744272225569259548) (lf 16174686377) (lf 16174686377)) (node (lf 51132995510293) (lf 725157614727577612) (lf 51132995510293) (lf 51132995510293)) (node (lf 3178761) (lf 945846087204503572) (lf 3178761) (lf 3178761))) (node (node (lf 9346855575561) (lf 7600842263873569800208) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228341787) (lf 1144031961552699422) (lf 4228341787) (lf 4228341787)) (node (lf 104576584825607806998102042) (lf 17247830036) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3457325) (lf 945866977925742630) (lf 3457325) (lf 3457325))) (node (node (lf 50031738724379) (lf 6641584554839210524696) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515681) (lf 9297996778346138517550) (lf 1515681) (lf 1515681)) (node (lf 1810641) (lf 17247944742) (lf 1810641) (lf 1810641)) (lf 3342697)) (node (node (lf 98967590576260) (lf 918820090991067164) (lf 98967590576260) (lf 98967590576260)) (node (lf 114912724082885) (lf 9150566947541339553850) (lf 114912724082885) (lf 114912724082885)) (node (lf 113643749955258445950812216) (lf 675614718815289352) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 963853888912908312))) (node (node (node (lf 10403045515) (lf 1144052852273938499) (lf 10403045515) (lf 10403045515)) (node (lf 64324987412517) (lf 900812289282998302) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098999269653364932) (lf 945844441829752844) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3490065) (lf 7231817313704694988822) (lf 3490065) (lf 3490065))) (node (node (lf 10403111059) (lf 9297996761853464100880) (lf 10403111059) (lf 10403111059)) (node (lf 4094124061) (lf 9150368779262130241576) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956933029675162) (lf 88520753217558) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178821) (lf 945863680867319876) (lf 3178821) (lf 3178821))) (node (node (lf 8043618171440365453450) (lf 6862999526919656341528) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 117111478853765) (lf 8855401021365870575662) (lf 117111478853765) (lf 117111478853765)) (node (lf 16980517069) (lf 945863684692525124) (lf 16980517069) (lf 16980517069)) (lf 3252619)) (node (node (lf 96768365985928) (lf 6420241642551826022428) (lf 96768365985928) (lf 96768365985928)) (node (lf 6375989263) (lf 9372081006510169096264) (lf 6375989263) (lf 6375989263)) (node (lf 140204578660539) (lf 909801899438981128) (lf 140204578660539) (lf 140204578660539)) (lf 1116978477548462108)))) (node (node (node (node (lf 1204359) (lf 918828887084392492) (lf 1204359) (lf 1204359)) (node (lf 3154436111) (lf 9297969746852769595420) (lf 3154436111) (lf 3154436111)) (node (lf 14027448521) (lf 9372081032898448162936) (lf 14027448521) (lf 14027448521)) (node (lf 1153061709118423230) (lf 909805195020632078) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 112711552868493) (lf 6862891436130552741904) (lf 112711552868493) (lf 112711552868493)) (node (lf 93696104730989123407757334) (lf 900818886352863262) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385241) (lf 909815644944941070) (lf 5973385241) (lf 5973385241)) (node (lf 3440925) (lf 9224281846451064619030) (lf 3440925) (lf 3440925))) (node (node (lf 1252047979033067543) (lf 9371927853336512643088) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8523341879) (lf 9372026945722454507560) (lf 8523341879) (lf 8523341879)) (node (lf 16980353181) (lf 1098966830100152346) (lf 16980353181) (lf 16980353181)) (lf 3162451)) (node (node (lf 34636696870927) (lf 7896107267041817853976) (lf 34636696870927) (lf 34636696870927)) (node (lf 99135754527527676485861384) (lf 8043744285419708792884) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 140753663295664) (lf 115459526295634) (lf 140753663295664) (lf 140753663295664)) (lf 3506557))) (node (node (node (lf 1122313) (lf 1144013269854871604) (lf 1122313) (lf 1122313)) (node (lf 7583703085) (lf 9298059818845317169180) (lf 7583703085) (lf 7583703085)) (node (lf 120410819158163) (lf 88519813152776) (lf 120410819158163) (lf 120410819158163)) (node (lf 3252619) (lf 7748542316153569624078) (lf 3252619) (lf 3252619))) (node (node (lf 1216014783430656015) (lf 6862945479326081286160) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12416639145) (lf 1080973869248479262) (lf 12416639145) (lf 12416639145)) (node (lf 67626206978131) (lf 90170758299668) (lf 67626206978131) (lf 67626206978131)) (node (lf 3260711) (lf 945840591123136538) (lf 3260711) (lf 3260711))) (node (node (lf 48929945329673) (lf 9371648634557661675544) (lf 48929945329673) (lf 48929945329673)) (node (lf 1056817) (lf 9372026947921477763116) (lf 1056817) (lf 1056817)) (node (lf 778333) (lf 1125990077601628196) (lf 778333) (lf 778333)) (lf 3375457)) (node (node (lf 1319057) (lf 9150548914451132366872) (lf 1319057) (lf 1319057)) (node (lf 119860593524939) (lf 9371909859828724056118) (lf 119860593524939) (lf 119860593524939)) (node (lf 136355885252788) (lf 7748272096877392019464) (lf 136355885252788) (lf 136355885252788)) (lf 1116971880478695440))) (node (node (node (lf 110511187435657) (lf 1117005965339246659) (lf 110511187435657) (lf 110511187435657)) (node (lf 168228903354419) (lf 8855419025868775440412) (lf 168228903354419) (lf 168228903354419)) (node (lf 102762974726248130400518164) (lf 725162012774154252) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3178765) (lf 6979633172) (lf 3178765) (lf 3178765))) (node (node (lf 44531361898505) (lf 9371729694952907980816) (lf 44531361898505) (lf 44531361898505)) (node (lf 67623924949019) (lf 1144034160575987742) (lf 67623924949019) (lf 67623924949019)) (node (lf 121510733373595) (lf 17247944724) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227955) (lf 7453367409167124955186) (lf 3227955) (lf 3227955))) (node (node (lf 1270064576834273307) (lf 7895963151853741735960) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 2105505) (lf 7896107279136445759534) (lf 2105505) (lf 2105505)) (node (lf 2105561) (lf 909824992068845618) (lf 2105561) (lf 2105561)) (lf 3309935)) (node (node (lf 161631833489447) (lf 1080949679992324124) (lf 161631833489447) (lf 161631833489447)) (node (lf 13758980293) (lf 9372062984415078187066) (lf 13758980293) (lf 13758980293)) (node (lf 140754200461496) (lf 7748371176069194350600) (lf 140754200461496) (lf 140754200461496)) (lf 1134990677303123992))) (node (node (node (lf 1155085) (lf 6346364587667236257808) (lf 1155085) (lf 1155085)) (node (lf 134702591025331) (lf 1144006672784883742) (lf 134702591025331) (lf 134702591025331)) (node (lf 65426781003799) (lf 1098966829160628236) (lf 65426781003799) (lf 65426781003799)) (node (lf 3293461) (lf 7453223278585886048278) (lf 3293461) (lf 3293461))) (node (node (lf 14161240211) (lf 7896107262643771342864) (lf 14161240211) (lf 14161240211)) (node (lf 8389107757) (lf 7379517376979811090472) (lf 8389107757) (lf 8389107757)) (node (lf 6241869901) (lf 88520753332246) (lf 6241869901) (lf 6241869901)) (node (lf 3375433) (lf 107760059220036) (lf 3375433) (lf 3375433))) (node (node (lf 33537051025429) (lf 9150395792063801491480) (lf 33537051025429) (lf 33537051025429)) (node (lf 116561655931012) (lf 9371927869829187059758) (lf 116561655931012) (lf 116561655931012)) (node (lf 16913400012) (lf 141300398358596) (lf 16913400012) (lf 16913400012)) (lf 3424633)) (node (node (lf 163831125229612) (lf 7822194192156302082076) (lf 163831125229612) (lf 163831125229612)) (node (lf 14966972619) (lf 9372026966613175435342) (lf 14966972619) (lf 14966972619)) (node (lf 138555311210682) (lf 909804095509004300) (lf 138555311210682) (lf 138555311210682)) (lf 100060054863902)))) (node (node (node (node (lf 11074084997) (lf 900815587818102830) (lf 11074084997) (lf 11074084997)) (node (lf 3154436111) (lf 7822239228152575868956) (lf 3154436111) (lf 3154436111)) (node (lf 16174948557) (lf 10805583892) (lf 16174948557) (lf 16174948557)) (node (lf 1056893) (lf 7453160223793056235534) (lf 1056893) (lf 1056893))) (node (node (lf 112711552966797) (lf 7895909104260166680592) (lf 112711552966797) (lf 112711552966797)) (node (lf 101167352135830) (lf 837769590141796382) (lf 101167352135830) (lf 101167352135830)) (node (lf 14564384981) (lf 88520216346638) (lf 14564384981) (lf 14564384981)) (node (lf 3408159) (lf 7231925402294775332890) (lf 3408159) (lf 3408159))) (node (node (lf 118209782161559) (lf 9372080975723843518480) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819325111) (lf 7822203208151649861676) (lf 12819325111) (lf 12819325111)) (node (lf 6376054863) (lf 1125988427864424474) (lf 6376054863) (lf 6376054863)) (lf 3293523)) (node (node (lf 86440483642843358226989070) (lf 9371846792941266337816) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 14027399305) (lf 8043618185729653817398) (lf 14027399305) (lf 14027399305)) (node (lf 66528305913909) (lf 141301337997394) (lf 66528305913909) (lf 66528305913909)) (lf 684626312694005776))) (node (node (node (lf 40134926082057) (lf 918836583665786938) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702701) (lf 8043699236229295472668) (lf 11879702701) (lf 11879702701)) (node (lf 117661972979858) (lf 909815644542287880) (lf 117661972979858) (lf 117661972979858)) (node (lf 3326211) (lf 9224281842053018107918) (lf 3326211) (lf 3326211))) (node (node (lf 113811198713999) (lf 7527046280379342618640) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416622745) (lf 981897974504865822) (lf 12416622745) (lf 12416622745)) (node (lf 52232909905947) (lf 97867339808788) (lf 52232909905947) (lf 52232909905947)) (node (lf 3457321) (lf 7748542328248197529636) (lf 3457321) (lf 3457321))) (node (node (lf 828750302635278472) (lf 900803493189894168) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564849) (lf 7822239238048180518958) (lf 1564849) (lf 1564849)) (node (lf 729169) (lf 111061479538726) (lf 729169) (lf 729169)) (lf 3490145)) (node (node (lf 160532187643941) (lf 9372026936926361485336) (lf 160532187643941) (lf 160532187643941)) (node (lf 1679437) (lf 9372080996614564446262) (lf 1679437) (lf 1679437)) (node (lf 66528440148023) (lf 945830694041583624) (lf 66528440148023) (lf 66528440148023)) (lf 756688304778575896))) (node (node (node (lf 7379382255801213173892) (lf 981902372551442499) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 100617462112403) (lf 9298239962830412316700) (lf 100617462112403) (lf 100617462112403)) (node (lf 134705007206611) (lf 738678858970333196) (lf 134705007206611) (lf 134705007206611)) (node (lf 3211535) (lf 945863679390810132) (lf 3211535) (lf 3211535))) (node (node (lf 82209907429036952849072136) (lf 7896017190651223769104) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 138001528610971) (lf 7527046293573482151976) (lf 138001528610971) (lf 138001528610971)) (node (lf 138003676356811) (lf 738678859641421846) (lf 138003676356811) (lf 138003676356811)) (node (lf 3522871) (lf 9224254840246463135794) (lf 3522871) (lf 3522871))) (node (node (lf 102814874558603) (lf 7895981166252251250712) (lf 102814874558603) (lf 102814874558603)) (node (lf 680003) (lf 7822347324439237607470) (lf 680003) (lf 680003)) (node (lf 9445732885817342951584) (lf 1098976176418750514) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3482023)) (node (node (lf 57727112241189) (lf 6641584557038233780252) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027432133) (lf 7896161336625625464904) (lf 14027432133) (lf 14027432133)) (node (lf 69827377979483) (lf 1098953083654029320) (lf 69827377979483) (lf 69827377979483)) (lf 774704902311346204))) (node (node (node (lf 42334217805837) (lf 7379382255796850196496) (lf 42334217805837) (lf 42334217805837)) (node (lf 846777897163571364) (lf 981879282806915102) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14564384979) (lf 1157562552583929868) (lf 14564384979) (lf 14564384979)) (node (lf 3375385) (lf 7231925400095752077334) (lf 3375385) (lf 3375385))) (node (node (lf 46731190542357) (lf 9298059812248247402512) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685107357) (lf 9150404808059149271080) (lf 12685107357) (lf 12685107357)) (node (lf 6241820701) (lf 1157515274522755098) (lf 6241820701) (lf 6241820701)) (node (lf 3490121) (lf 945866979402203210) (lf 3490121) (lf 3490121))) (node (node (lf 85837127537679366701088780) (lf 7600878297068635340824) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 13893181575) (lf 9372062977818008420398) (lf 13893181575) (lf 13893181575)) (node (lf 138554572898476) (lf 141300398473284) (lf 138554572898476) (lf 138554572898476)) (lf 3539321)) (node (node (lf 19998916654) (lf 6715398554930970476572) (lf 19998916654) (lf 19998916654)) (node (lf 1712209) (lf 9371909876321398472788) (lf 1712209) (lf 1712209)) (node (lf 114852675792889672658288700) (lf 801717702841647116) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 117653516083230)))) (node (node (node (node (lf 13221798021) (lf 963865983540813870) (lf 13221798021) (lf 13221798021)) (node (lf 104465417232526) (lf 7822257242551085383708) (lf 104465417232526) (lf 104465417232526)) (node (lf 16174948497) (lf 1157502079175065608) (lf 16174948497) (lf 16174948497)) (node (lf 2105597) (lf 909805195020779534) (lf 2105597) (lf 2105597))) (node (node (lf 7527046286980976582794) (lf 774698303697960976) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3825655833) (lf 1135007169977434142) (lf 3825655833) (lf 3825655833)) (node (lf 14564368585) (lf 88520216461326) (lf 14564368585) (lf 14564368585)) (node (lf 3178789) (lf 882790196339834906) (lf 3178789) (lf 3178789))) (node (node (lf 7896026202252887867526) (lf 6420169582758764707864) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 17114325175) (lf 8043618180232095678508) (lf 17114325175) (lf 17114325175)) (node (lf 6375989279) (lf 882795697723179044) (lf 6375989279) (lf 6375989279)) (lf 3424599)) (node (node (lf 86441664369572614550765582) (lf 8855364980474223640600) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12175256455500821782594) (lf 9150485880549023481910) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 1675405039931916340) (lf 17247944808) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 783705504496336912))) (node (node (node (lf 1188989886728962057) (lf 963880277192015939) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11879686313) (lf 8855392004271011168284) (lf 11879686313) (lf 11879686313)) (node (lf 48933972369477) (lf 141296371826696) (lf 48933972369477) (lf 48933972369477)) (node (lf 3482023) (lf 945838390622994452) (lf 3482023) (lf 3482023))) (node (node (lf 927837190414786698) (lf 9371720687753653223440) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 16711622809) (lf 981901273039798302) (lf 16711622809) (lf 16711622809)) (node (lf 104576584825608357357961290) (lf 111061479538708) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3244331) (lf 909824986230177830) (lf 3244331) (lf 3244331))) (node (node (lf 972878685320454280) (lf 1080947480969068568) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1548465) (lf 7600896323561772761134) (lf 1548465) (lf 1548465)) (node (lf 1827025) (lf 17247830054) (lf 1827025) (lf 1827025)) (lf 3260771)) (node (node (lf 99517413499013) (lf 774704900767727644) (lf 99517413499013) (lf 99517413499013)) (node (lf 12249052440094493458500) (lf 8043708259921224646714) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1684415537855774774) (lf 7231799291609604079624) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 900803493190197272))) (node (node (node (lf 7379454317793767399556) (lf 1144034160575987779) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 102266662445202) (lf 9372080982320913285148) (lf 102266662445202) (lf 102266662445202)) (node (lf 9003002018649834406084) (lf 801729253753634828) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3375377) (lf 1098989367538040852) (lf 3375377) (lf 3375377))) (node (node (lf 7674566190327676371080) (lf 9371765723749927010320) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 9224227824150620029082) (lf 7600842277067709333544) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003407855771) (lf 1157522970835828758) (lf 138003407855771) (lf 138003407855771)) (node (lf 3473729) (lf 909834883848290372) (lf 3473729) (lf 3473729))) (node (node (lf 837755303000948874) (lf 7600842268271616311320) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1459212463588810818) (lf 9150512897748741242926) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 62129453998121) (lf 1125997774183022642) (lf 62129453998121) (lf 62129453998121)) (lf 3309941)) (node (node (lf 89464347826477860678582280) (lf 7822176177757792567324) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8117504253868195217548) (lf 9298122893429356281928) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1702429936701104218) (lf 882780301674709000) (lf 1702429936701104218) (lf 1702429936701104218)) (lf 900805692213452828))) (node (node (node (lf 1207006484530167821) (lf 7895891089861657165840) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 1098981675319574692) (lf 927837185984806942) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14967038103) (lf 725164211931660302) (lf 14967038103) (lf 14967038103)) (node (lf 3490073) (lf 7748515298953851863062) (lf 3490073) (lf 3490073))) (node (node (lf 1243039680132481045) (lf 7822347307946563190800) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 16980091061) (lf 9371783751342576058408) (lf 16980091061) (lf 16980091061)) (node (lf 14832853205) (lf 1157522971104264218) (lf 14832853205) (lf 14832853205)) (node (lf 3244363) (lf 1098989367538286666) (lf 3244363) (lf 3244363))) (node (node (lf 121506572230797) (lf 9150404799263056248856) (lf 121506572230797) (lf 121506572230797)) (node (lf 14430101639) (lf 7822257255745224917044) (lf 14430101639) (lf 14430101639)) (node (lf 8523472943) (lf 945866981079924810) (lf 8523472943) (lf 8523472943)) (lf 3277179)) (node (node (lf 4094009357) (lf 7822203199355556839452) (lf 4094009357) (lf 4094009357)) (node (lf 5436465169) (lf 9298239994716249522262) (lf 5436465169) (lf 5436465169)) (node (lf 16980598973) (lf 7453367388276404027404) (lf 16980598973) (lf 16980598973)) (lf 139646432993310))))) (node (node (node (node (node (lf 1138821) (lf 1080956277062393896) (lf 1138821) (lf 1138821)) (node (lf 12684992653) (lf 7379508363183486566428) (lf 12684992653) (lf 12684992653)) (node (lf 5436416017) (lf 9372081016405773746266) (lf 5436416017) (lf 5436416017)) (node (lf 115457138711704186634616894) (lf 9002920912068589207564) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 86321394720901) (lf 6346382602065745772560) (lf 86321394720901) (lf 86321394720901)) (node (lf 65424633258007) (lf 1144009971319816222) (lf 65424633258007) (lf 65424633258007)) (node (lf 8120901719) (lf 801729253887852558) (lf 8120901719) (lf 8120901719)) (node (lf 3293467) (lf 909809595080851478) (lf 3293467) (lf 3293467))) (node (node (lf 47832447000599) (lf 8043744265628499492880) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341791) (lf 9371900844932887904296) (lf 4228341791) (lf 4228341791)) (node (lf 16980353237) (lf 1157540563290570778) (lf 16980353237) (lf 16980353237)) (lf 3457357)) (node (node (lf 17044242358287) (lf 9371783742546483036184) (lf 17044242358287) (lf 17044242358287)) (node (lf 12101532535098593321028) (lf 9150539922645040398388) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1974385) (lf 141300801126474) (lf 1974385) (lf 1974385)) (lf 3416479))) (node (node (node (lf 10134610055) (lf 1144009971319988270) (lf 10134610055) (lf 10134610055)) (node (lf 3288719377) (lf 7822320292945868685340) (lf 3288719377) (lf 3288719377)) (node (lf 1522266157846519874) (lf 725162012505718792) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 3195139) (lf 882783599270068238) (lf 3195139) (lf 3195139))) (node (node (lf 43432789811215) (lf 1143993478645268496) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120639529) (lf 954873077803057182) (lf 8120639529) (lf 8120639529)) (node (lf 16711884953) (lf 141297310679060) (lf 16711884953) (lf 16711884953)) (node (lf 3162407) (lf 909811794104107034) (lf 3162407) (lf 3162407))) (node (node (lf 31337759301653) (lf 7822122132363240767512) (lf 31337759301653) (lf 31337759301653)) (node (lf 499761) (lf 8043744281021662281772) (lf 499761) (lf 499761)) (node (lf 14967038159) (lf 1098968479837356068) (lf 14967038159) (lf 14967038159)) (lf 3440987)) (node (node (lf 270353) (lf 9371900836136794882072) (lf 270353) (lf 270353)) (node (lf 113813212455051) (lf 8043744286519220420662) (lf 113813212455051) (lf 113813212455051)) (node (lf 139104664330421) (lf 5534653800828964536328) (lf 139104664330421) (lf 139104664330421)) (lf 963849490866397200))) (node (node (node (lf 110511187370117) (lf 1117004865827602499) (lf 110511187370117) (lf 110511187370117)) (node (lf 16174686353) (lf 8855401011470265925660) (lf 16174686353) (lf 16174686353)) (node (lf 64327135043605) (lf 1157503178955145228) (lf 64327135043605) (lf 64327135043605)) (node (lf 3211529) (lf 90166933094420) (lf 3211529) (lf 3211529))) (node (node (lf 26939175854093) (lf 7822203192758487072784) (lf 26939175854093) (lf 26939175854093)) (node (lf 8254906427) (lf 1080983764853276702) (lf 8254906427) (lf 8254906427)) (node (lf 121510733439179) (lf 134151224066068) (lf 121510733439179) (lf 121510733439179)) (node (lf 3506477) (lf 111057654333478) (lf 3506477) (lf 3506477))) (node (node (lf 50031738740763) (lf 6715371531134182948888) (lf 50031738740763) (lf 50031738740763)) (node (lf 2105529) (lf 9371783754641110941742) (lf 2105529) (lf 2105529)) (node (lf 2105565) (lf 137449758998566) (lf 2105565) (lf 2105565)) (lf 3211631)) (node (node (lf 30239724216359) (lf 927827290380025884) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027432139) (lf 9298140900131284402234) (lf 14027432139) (lf 14027432139)) (node (lf 113643749955258445145505848) (lf 7453178234893030866952) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 981868287690825752))) (node (node (node (lf 13624270987) (lf 5756068777307456864272) (lf 13624270987) (lf 13624270987)) (node (lf 64324987412501) (lf 927833887449874462) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098999269854716100) (lf 1157540562351046668) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 3522833) (lf 7748326147769501958166) (lf 3522833) (lf 3522833))) (node (node (lf 12013723795) (lf 9371783738148436525072) (lf 12013723795) (lf 12013723795)) (node (lf 4094074909) (lf 9371729708147047514152) (lf 4094074909) (lf 4094074909)) (node (lf 9224371956933029609626) (lf 141297311350806) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227973) (lf 9002956971651933814852) (lf 3227973) (lf 3227973))) (node (node (lf 981886983751221386) (lf 7379508360984463310872) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 117111747289221) (lf 9150548926545760272430) (lf 117111747289221) (lf 117111747289221)) (node (lf 16980517037) (lf 945863682545041476) (lf 16980517037) (lf 16980517037)) (lf 3277175)) (node (node (lf 101166412497032) (lf 6641602571436743295004) (lf 101166412497032) (lf 101166412497032)) (node (lf 12322848423588720623630) (lf 9372081008709192351820) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 139654890217690) (lf 945830695518486536) (lf 139654890217690) (lf 139654890217690)) (lf 1144000075715338268)))) (node (node (node (node (lf 1204363) (lf 963864884029186092) (lf 1204363) (lf 1204363)) (node (lf 385063) (lf 9371756723147742019612) (lf 385063) (lf 385063)) (node (lf 16174948559) (lf 88519813898248) (lf 16174948559) (lf 16174948559)) (node (lf 140754602934462) (lf 5682272792713718054926) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 95118293049477) (lf 7379400270195359711248) (lf 95118293049477) (lf 95118293049477)) (node (lf 855785096552530070) (lf 954862082686615582) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 8120901705) (lf 1157536164438687758) (lf 8120901705) (lf 8120901705)) (node (lf 3473693) (lf 945838392099880982) (lf 3473693) (lf 3473693))) (node (node (lf 1252047979033116695) (lf 9298239956233342550032) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4228243487) (lf 9372062974519473537064) (lf 4228243487) (lf 4228243487)) (node (lf 6376087639) (lf 1157559254988521498) (lf 6376087639) (lf 6376087639)) (lf 3195219)) (node (node (lf 52228882915343) (lf 8043681219631762702360) (lf 52228882915343) (lf 52228882915343)) (node (lf 14027399365) (lf 9371909858729212428340) (lf 14027399365) (lf 14027399365)) (node (lf 2007157) (lf 141301337882706) (lf 2007157) (lf 2007157)) (lf 3539325))) (node (node (node (lf 22541666230281) (lf 963870381587324982) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288670225) (lf 9371846795140289593372) (lf 3288670225) (lf 3288670225)) (node (lf 120410953375891) (lf 801729253485199368) (lf 120410953375891) (lf 120410953375891)) (node (lf 3285391) (lf 909805197034340366) (lf 3285391) (lf 3285391))) (node (node (lf 1216014783430770703) (lf 7379454313390888255504) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416639129) (lf 927853678659469342) (lf 12416639129) (lf 12416639129)) (node (lf 67626206978123) (lf 141298250317844) (lf 67626206978123) (lf 67626206978123)) (node (lf 3309863) (lf 7453286336677250744356) (lf 3309863) (lf 3309863))) (node (node (lf 84628054252200188107210772) (lf 756688302966554648) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 96718788214909369626001440) (lf 9372080991117006307372) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778329) (lf 1157562554194542628) (lf 778329) (lf 778329)) (lf 3408225)) (node (node (lf 1351717) (lf 9298122867041077215256) (lf 1351717) (lf 1351717)) (node (lf 113263389532298) (lf 9150666024534118629430) (lf 113263389532298) (lf 113263389532298)) (node (lf 138554908508340) (lf 675614712372822024) (lf 138554908508340) (lf 138554908508340)) (lf 1143993478645571600))) (node (node (node (lf 110512261177481) (lf 1144027563506122819) (lf 110512261177481) (lf 110512261177481)) (node (lf 168229171789875) (lf 9150566931048665137180) (lf 168229171789875) (lf 168229171789875)) (node (lf 119311307530437) (lf 1157507577001721868) (lf 119311307530437) (lf 119311307530437)) (node (lf 3195149) (lf 882803388063301652) (lf 3195149) (lf 3195149))) (node (node (lf 44531361882121) (lf 6862999522521609830416) (lf 44531361882121) (lf 44531361882121)) (node (lf 8254873627) (lf 1144046255204073502) (lf 8254873627) (lf 8254873627)) (node (lf 122610245066955) (lf 137449758998548) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277107) (lf 7748515314347014651954) (lf 3277107) (lf 3277107))) (node (node (lf 1270064576834289691) (lf 6420241640352802766872) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 9445588753034933305504) (lf 8855337970971087274030) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1777825) (lf 945853789087875122) (lf 1777825) (lf 1777825)) (lf 3342703)) (node (node (lf 161631833538599) (lf 1144000075715035164) (lf 161631833538599) (lf 161631833538599)) (node (lf 112713566560397) (lf 9372080998813587701818) (lf 112713566560397) (lf 112713566560397)) (node (lf 1153058410180837560) (lf 801715503818391560) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 1143997876692082712))) (node (node (node (lf 24740957921293) (lf 6420151563962208682000) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915996995749) (lf 783720896249823262) (lf 103915996995749) (lf 103915996995749)) (node (lf 65427317907479) (lf 1157559254048997388) (lf 65427317907479) (lf 65427317907479)) (node (lf 3211543) (lf 738672810179985430) (lf 3211543) (lf 3211543))) (node (node (lf 14161436819) (lf 8043681215233716191248) (lf 14161436819) (lf 14161436819)) (node (lf 8389107741) (lf 7822239234749645635624) (lf 8389107741) (lf 8389107741)) (node (lf 6241869853) (lf 141297311465494) (lf 6241869853) (lf 6241869853)) (node (lf 3408201) (lf 1126007667170279492) (lf 3408201) (lf 3408201))) (node (node (lf 51129237069845) (lf 9297969744653746339864) (lf 51129237069845) (lf 51129237069845)) (node (lf 116561924366468) (lf 9150666020136072118318) (lf 116561924366468) (lf 116561924366468)) (node (lf 16913399980) (lf 1098986072023400516) (lf 16913399980) (lf 16913399980)) (lf 3449251)) (node (node (lf 163831125229612) (lf 7895981168451274506268) (lf 163831125229612) (lf 163831125229612)) (node (lf 13893197967) (lf 9372081009808703979598) (lf 13893197967) (lf 13893197967)) (node (lf 139654822838458) (lf 7231799293808627335180) (lf 139654822838458) (lf 139654822838458)) (lf 102259078152222)))) (node (node (node (node (lf 13221568645) (lf 918829986596020270) (lf 13221568645) (lf 13221568645)) (node (lf 104465417232526) (lf 7896026204447548293148) (lf 104465417232526) (lf 104465417232526)) (node (lf 14027432081) (lf 88521021857818) (lf 14027432081) (lf 14027432081)) (node (lf 1056889) (lf 7748308128972945932302) (lf 1056889) (lf 1056889))) (node (node (lf 6346382602072256233604) (lf 8043483056850111528976) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 104465954168982) (lf 900819985864507422) (lf 104465954168982) (lf 104465954168982)) (node (lf 14564384969) (lf 141296774479886) (lf 14564384969) (lf 14564384969)) (node (lf 3440927) (lf 7748434236359582302234) (lf 3440927) (lf 3440927))) (node (node (lf 819738705199775878) (lf 702645106767003672) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12819325103) (lf 7822230229749414133804) (lf 12819325103) (lf 12819325103)) (node (lf 8523604055) (lf 1157562553523453978) (lf 8523604055) (lf 8523604055)) (lf 3342675)) (node (node (lf 86441664234464075638292494) (lf 7822338305145354944536) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 14564270217) (lf 9371783759039157452854) (lf 14564270217) (lf 14564270217)) (node (lf 68727329169461) (lf 1126015366369067090) (lf 68727329169461) (lf 68727329169461)) (lf 702640711203520528))) (node (node (node (lf 1188972293469110281) (lf 954865381221621818) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 11879702697) (lf 8855364982673246896156) (lf 11879702697) (lf 11879702697)) (node (lf 119860996235410) (lf 945844441561317384) (lf 119860996235410) (lf 119860996235410)) (node (lf 3350935) (lf 945833994053369870) (lf 3350935) (lf 3350935))) (node (node (lf 783705509597364358) (lf 7600833256674315042832) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16711622837) (lf 1080977167783411742) (lf 16711622837) (lf 16711622837)) (node (lf 67626341195803) (lf 141299189956628) (lf 67626341195803) (lf 67626341195803)) (node (lf 3522857) (lf 909817291662245924) (lf 3522857) (lf 3522857))) (node (node (lf 972865490711134344) (lf 927825091356770328) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1564833) (lf 7896026214343152943150) (lf 1564833) (lf 1564833)) (node (lf 106390194915959185433296928) (lf 141300800765990) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3514795)) (node (node (lf 160532187676709) (lf 9372062965723380514840) (lf 160532187676709) (lf 160532187676709)) (node (lf 44535388921869) (lf 8043681238323460374586) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826975031351) (lf 74773770174472) (lf 69826975031351) (lf 69826975031351)) (lf 783709902542848024))) (node (node (node (lf 7379454313395251101828) (lf 1080981565829988419) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 102816485367955) (lf 9372026939125384740892) (lf 102816485367955) (lf 102816485367955)) (node (lf 134704470319301) (lf 1157515273583230988) (lf 134704470319301) (lf 134704470319301)) (node (lf 3244303) (lf 107760058925076) (lf 3244303) (lf 3244303))) (node (node (lf 82209907429036952849055752) (lf 8043591143241168617488) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 138001260109979) (lf 8043555127638289121320) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003676356763) (lf 88520752676886) (lf 138003676356763) (lf 138003676356763)) (node (lf 3350935) (lf 7748542335944778924082) (lf 3350935) (lf 3350935))) (node (node (lf 120409073885339) (lf 8043555118842196099096) (lf 120409073885339) (lf 120409073885339)) (node (lf 1613893) (lf 7896134300734210031662) (lf 1613893) (lf 1613893)) (node (lf 2900034) (lf 1157559256599134258) (lf 2900034) (lf 2900034)) (lf 3506545)) (node (node (lf 57727112241161) (lf 6715371533333206204444) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027432077) (lf 8855392028460266979400) (lf 14027432077) (lf 14027432077)) (node (lf 69827377979451) (lf 7453367386077380771848) (lf 69827377979451) (lf 69827377979451)) (lf 783712101566103580))) (node (node (node (lf 1206988891270283277) (lf 7526956208386795044880) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 9002857885867424759972) (lf 1144008871808172062) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564384919) (lf 88520215658510) (lf 14564384919) (lf 14564384919)) (node (lf 3408153) (lf 7453286328980669349910) (lf 3408153) (lf 3408153))) (node (node (lf 46732801155093) (lf 7600977371862391160848) (lf 46732801155093) (lf 46732801155093)) (node (lf 16980091067) (lf 9371765736944066543656) (lf 16980091067) (lf 16980091067)) (node (lf 8389369933) (lf 88521021112346) (lf 8389369933) (lf 8389369933)) (node (lf 3539273) (lf 9002956974950468698186) (lf 3539273) (lf 3539273))) (node (node (lf 85837127663781805736280084) (lf 7822239225953552613400) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1761481) (lf 9372080992216517935150) (lf 1761481) (lf 1761481)) (node (lf 8523751503) (lf 1126007669787672644) (lf 8523751503) (lf 8523751503)) (lf 3187075)) (node (node (lf 1417261) (lf 7379481341585722294300) (lf 1417261) (lf 1417261)) (node (lf 5436465229) (lf 9298239993616737894484) (lf 5436465229) (lf 5436465229)) (node (lf 14020102025499227422780) (lf 909804095509151756) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 119852807774238)))) (node (node (node (node (lf 882795696314450053) (lf 981880382318731310) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 104465417232526) (lf 7896044218846057807900) (lf 104465417232526) (lf 104465417232526)) (node (lf 1728595) (lf 725157614459142152) (lf 1728595) (lf 1728595)) (node (lf 2105593) (lf 945833992576614414) (lf 2105593) (lf 2105593))) (node (node (lf 7527046286980775231620) (lf 900799095143383056) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8120639543) (lf 1144014369366392862) (lf 8120639543) (lf 8120639543)) (node (lf 16711885013) (lf 141296774594574) (lf 16711885013) (lf 16711885013)) (node (lf 3195173) (lf 9002893898167406329882) (lf 3195173) (lf 3195173))) (node (node (lf 963870386017198214) (lf 6715317487938654404632) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 17114325167) (lf 9371783753541599313964) (lf 17114325167) (lf 17114325167)) (node (lf 8523603999) (lf 909817295487451172) (lf 8523603999) (lf 8523603999)) (lf 3473751)) (node (node (lf 1318945) (lf 7896161310237346398232) (lf 1318945) (lf 1318945)) (node (lf 1486230763086635074) (lf 9371846809433940754486) (lf 1486230763086635074) (lf 1486230763086635074)) (node (lf 1675407238955171892) (lf 141304022384744) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 810727102260609040))) (node (node (node (lf 92918464454791) (lf 1080973869248479299) (lf 92918464454791) (lf 92918464454791)) (node (lf 11879686289) (lf 9150539909450900865052) (lf 11879686289) (lf 11879686289)) (node (lf 64327135158341) (lf 1157559253780561928) (lf 64327135158341) (lf 64327135158341)) (node (lf 3514795) (lf 82470351585300) (lf 3514795) (lf 3514795))) (node (node (lf 927837190414786694) (lf 6715398548333900709904) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1531963) (lf 1144030862041055262) (lf 1531963) (lf 1531963)) (node (lf 104575551798932480008470554) (lf 115459526115348) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3260715) (lf 909834881834975270) (lf 3260715) (lf 3260715))) (node (node (lf 1269787) (lf 1134990677302820888) (lf 1269787) (lf 1269787)) (node (lf 1548449) (lf 8043618181331607306286) (lf 1548449) (lf 1548449)) (node (lf 2105567) (lf 134151224066086) (lf 2105567) (lf 2105567)) (lf 3309923)) (node (node (lf 98967590600869) (lf 819740897712521244) (lf 98967590600869) (lf 98967590600869)) (node (lf 100344237589254090412032012) (lf 9371873833230728282170) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2039929) (lf 7453160220494521352200) (lf 2039929) (lf 2039929)) (lf 918817891968114712))) (node (node (node (lf 9597722763) (lf 1117024657037197379) (lf 9597722763) (lf 9597722763)) (node (lf 102266796662930) (lf 774711497837576222) (lf 102266796662930) (lf 102266796662930)) (node (lf 990910679573217476) (lf 882794047046451212) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3408145) (lf 111058593857556) (lf 3408145) (lf 3408145))) (node (node (lf 7674638256168252850316) (lf 7527109330774125920272) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1126004373065261210) (lf 7822203205952626606120) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 138003407790235) (lf 882794047717539862) (lf 138003407790235) (lf 138003407790235)) (node (lf 3506497) (lf 9002920942854914785348) (lf 3506497) (lf 3506497))) (node (node (lf 981870491076804746) (lf 7895990173451506008088) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1459212463857246274) (lf 9298086850338686091310) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 66527500509225) (lf 1157562555134066738) (lf 66527500509225) (lf 66527500509225)) (lf 3342709)) (node (node (lf 89464347826477860678565896) (lf 7895963154052764991516) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1695823) (lf 9298239987019668127816) (lf 1695823) (lf 1695823)) (node (lf 1702428837122097210) (lf 7748542312855034740744) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 918820090991370268))) (node (node (node (lf 95117487743115) (lf 8043465042451602014224) (lf 95117487743115) (lf 95117487743115)) (node (lf 1098981675520925860) (lf 954858784151683102) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 999917878962176150) (lf 1157509776159227918) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3522841) (lf 882787997316579350) (lf 3522841) (lf 3522841))) (node (node (lf 1243039680132513813) (lf 8043708236831480463376) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12684992669) (lf 7822320299542938452008) (lf 12684992669) (lf 12684992669)) (node (lf 14832853197) (lf 882794047985975322) (lf 14832853197) (lf 14832853197)) (node (lf 3293515) (lf 111058594103370) (lf 3293515) (lf 3293515))) (node (node (lf 990879889489084556) (lf 9297978751853001097240) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1761415) (lf 7896044232040197341236) (lf 1761415) (lf 1761415)) (node (lf 201219084517454) (lf 111061479784522) (lf 201219084517454) (lf 201219084517454)) (lf 3309947)) (node (node (lf 11068316686594672459788) (lf 7895990175650529263644) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 5436448841) (lf 9372026971011221946454) (lf 5436448841) (lf 5436448841)) (node (lf 16980549853) (lf 7748515293456293724172) (lf 16980549853) (lf 16980549853)) (lf 783718698635870248))))) (node (node (node (node (node (lf 1204357) (lf 1116985074618228776) (lf 1204357) (lf 1204357)) (node (lf 846773498580074636) (lf 7822230220953321111580) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7583965201) (lf 9372063014101892137072) (lf 7583965201) (lf 7583965201)) (node (lf 140754603163870) (lf 909804098462236684) (lf 140754603163870) (lf 140754603163870))) (node (node (lf 95118293082253) (lf 6420169578360718196752) (lf 95118293082253) (lf 95118293082253)) (node (lf 65424633159703) (lf 819754091852234782) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973385289) (lf 1157522970298957838) (lf 5973385289) (lf 5973385289)) (node (lf 3375389) (lf 9002920917566147346454) (lf 3375389) (lf 3375389))) (node (node (lf 47832447049751) (lf 9298122862643030704144) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228309039) (lf 9298122875837170237480) (lf 4228309039) (lf 4228309039)) (node (lf 14832803997) (lf 88521021653018) (lf 14832803997) (lf 14832803997)) (lf 3490125)) (node (node (lf 34636696870935) (lf 7600959361861928157208) (lf 34636696870935) (lf 34636696870935)) (node (lf 12101460473106039078920) (lf 9298113875234985246772) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 7584161873) (lf 1126010968322555978) (lf 7584161873) (lf 7584161873)) (lf 3441021))) (node (node (node (lf 1171591) (lf 954862082686738484) (lf 1171591) (lf 1171591)) (node (lf 7583703087) (lf 7896107269240841109532) (lf 7583703087) (lf 7583703087)) (node (lf 120410953392339) (lf 725164211529007112) (lf 120410953392339) (lf 120410953392339)) (node (lf 3219847) (lf 882783600209592334) (lf 3219847) (lf 3219847))) (node (node (lf 43433863553039) (lf 6346436645261274316816) (lf 43433863553039) (lf 43433863553039)) (node (lf 8120639513) (lf 963880277192015902) (lf 8120639513) (lf 8120639513)) (node (lf 9150562459341049888920) (lf 88521021014036) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3211559) (lf 9002920919765170602010) (lf 3211559) (lf 3211559))) (node (node (lf 48929945346069) (lf 7895909108658213191704) (lf 48929945346069) (lf 48929945346069)) (node (lf 466993) (lf 9298122878036193493036) (lf 466993) (lf 466993)) (node (lf 17114587351) (lf 1157559255659610148) (lf 17114587351) (lf 17114587351)) (lf 3539291)) (node (node (lf 1319069) (lf 8043744270026546003992) (lf 1319069) (lf 1319069)) (node (lf 120410282221707) (lf 8855401025763917086774) (lf 120410282221707) (lf 120410282221707)) (node (lf 138555110105300) (lf 7453115184498247565320) (lf 138555110105300) (lf 138555110105300)) (lf 981863889644314640))) (node (node (node (lf 110512261111941) (lf 1144026463994478659) (lf 110512261111941) (lf 110512261111941)) (node (lf 1466419) (lf 9298122869240100470812) (lf 1466419) (lf 1466419)) (node (lf 102762089264516544363790356) (lf 88520081440780) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3227913) (lf 90167872618516) (lf 3227913) (lf 3227913))) (node (node (lf 44531361898509) (lf 8043564121643404345360) (lf 44531361898509) (lf 44531361898509)) (node (lf 3959840795) (lf 1117012562409111582) (lf 3959840795) (lf 3959840795)) (node (lf 138003542139091) (lf 141303619682324) (lf 138003542139091) (lf 138003542139091)) (node (lf 3162419) (lf 1098989367538040870) (lf 3162419) (lf 3162419))) (node (node (lf 1270046982769180699) (lf 6862945483724127797272) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1450145) (lf 7600959373956556062766) (lf 1450145) (lf 1450145)) (node (lf 1810593) (lf 141304022384678) (lf 1810593) (lf 1810593)) (lf 3244399)) (node (node (lf 1324087980348211239) (lf 954848888546902044) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 114912724082829) (lf 9371927876426256826426) (lf 114912724082829) (lf 114912724082829)) (node (lf 113643749955257345633878072) (lf 738665108229881864) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 1080947480969371672))) (node (node (node (lf 13624369291) (lf 684626310210977808) (lf 13624369291) (lf 13624369291)) (node (lf 64324987297813) (lf 963862685005709342) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 88520082128908) (lf 1761367) (lf 1761367)) (node (lf 3178773) (lf 693636812966674454) (lf 3178773) (lf 3178773))) (node (node (lf 14161207443) (lf 7600959357463881646096) (lf 14161207443) (lf 14161207443)) (node (lf 8389107765) (lf 7379508369780556333096) (lf 8389107765) (lf 8389107765)) (node (lf 1810525) (lf 1098966829831716886) (lf 1810525) (lf 1810525)) (node (lf 3293509) (lf 945863681806843972) (lf 3293509) (lf 3293509))) (node (node (lf 1286173) (lf 7822230218754297856024) (lf 1286173) (lf 1286173)) (node (lf 116561924391109) (lf 9371909855430677545006) (lf 116561924391109) (lf 116561924391109)) (node (lf 16174915757) (lf 1157540566109143108) (lf 16174915757) (lf 16174915757)) (lf 3342711)) (node (node (lf 101166882300040) (lf 7527046286976412385308) (lf 101166882300040) (lf 101166882300040)) (node (lf 14027448523) (lf 8855392031758801862734) (lf 14027448523) (lf 14027448523)) (node (lf 139654890217658) (lf 7453124193896525578252) (lf 139654890217658) (lf 139654890217658)) (lf 92363473354782)))) (node (node (node (node (lf 80273610948740) (lf 819750794189783086) (lf 80273610948740) (lf 80273610948740)) (node (lf 4228243471) (lf 6863008536317934354460) (lf 4228243471) (lf 4228243471)) (node (lf 14027448465) (lf 88520082333708) (lf 14027448465) (lf 14027448465)) (node (lf 2105473) (lf 6567716508253387145230) (lf 2105473) (lf 2105473))) (node (node (lf 112710479093893) (lf 7600761199080276983824) (lf 112710479093893) (lf 112710479093893)) (node (lf 104465954169010) (lf 963869282075574302) (lf 104465954169010) (lf 104465954169010)) (node (lf 5973286937) (lf 945844441963970574) (lf 5973286937) (lf 5973286937)) (node (lf 3490077) (lf 82471291781142) (lf 3490077) (lf 3490077))) (node (node (lf 100615582834835) (lf 9372026932528314974224) (lf 100615582834835) (lf 100615582834835)) (node (lf 8523341871) (lf 9372080988917983051816) (lf 8523341871) (lf 8523341871)) (node (lf 6376087631) (lf 88521021767706) (lf 6376087631) (lf 6376087631)) (lf 3227987)) (node (node (lf 52231030431771) (lf 8855337958876459368472) (lf 52231030431771) (lf 52231030431771)) (node (lf 14564270277) (lf 9372026952319524274228) (lf 14564270277) (lf 14564270277)) (node (lf 68727597867093) (lf 1157559258746617938) (lf 68727597867093) (lf 68727597867093)) (lf 3359103))) (node (node (node (lf 40133852274697) (lf 1116992771199623222) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583703081) (lf 7600977378459460927516) (lf 7583703081) (lf 7583703081)) (node (lf 119861130461395) (lf 882794046778015752) (lf 119861130461395) (lf 119861130461395)) (node (lf 3293443) (lf 9002920913168100835342) (lf 3293443) (lf 3293443))) (node (node (lf 96216999387275) (lf 7600815242275805528080) (lf 96216999387275) (lf 96216999387275)) (node (lf 16711622839) (lf 981896874993221662) (lf 16711622839) (lf 16711622839)) (node (lf 52232909905995) (lf 10804838420) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326247) (lf 7453367401470543560740) (lf 3326247) (lf 3326247))) (node (node (lf 84628054252200188107210760) (lf 783709901133430808) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564861) (lf 6863008546213539004462) (lf 1564861) (lf 1564861)) (node (lf 761945) (lf 141299189956646) (lf 761945) (lf 761945)) (lf 3440993)) (node (node (lf 1315079681447624741) (lf 9371909843336049639448) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 119860459298954) (lf 9372026953419035902006) (lf 119860459298954) (lf 119860459298954)) (node (lf 69827109511255) (lf 738665108095533064) (lf 69827109511255) (lf 69827109511255)) (lf 702645109250031640))) (node (node (node (lf 110512261243017) (lf 1117009263874179139) (lf 110512261243017) (lf 110512261243017)) (node (lf 168229171806259) (lf 9298140883638609985564) (lf 168229171806259) (lf 168229171806259)) (node (lf 134704738771155) (lf 725164211797442572) (lf 134704738771155) (lf 134704738771155)) (node (lf 3244301) (lf 945853783786012692) (lf 3244301) (lf 3244301))) (node (node (lf 82209907356971112272592904) (lf 7379508356586416799760) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 138001394393243) (lf 1144050653250650142) (lf 138001394393243) (lf 138001394393243)) (node (lf 138003676356819) (lf 725164212468531222) (lf 138003676356819) (lf 138003676356819)) (node (lf 3309875) (lf 882803390479368242) (lf 3309875) (lf 3309875))) (node (node (lf 102814874558611) (lf 6641602569237720039448) (lf 102814874558611) (lf 102814874558611)) (node (lf 565315) (lf 9150485876150976970798) (lf 565315) (lf 565315)) (node (lf 2105553) (lf 97867340251186) (lf 2105553) (lf 2105553)) (lf 3408241)) (node (node (lf 1384489) (lf 6346436651858344083484) (lf 1384489) (lf 1384489)) (node (lf 14832738507) (lf 7822347338732888768584) (lf 14832738507) (lf 14832738507)) (node (lf 140754200232120) (lf 909801896485896200) (lf 140754200232120) (lf 140754200232120)) (lf 85766403506204))) (node (node (node (lf 42333143965709) (lf 6641512492847125954576) (lf 42333143965709) (lf 42333143965709)) (node (lf 134702859460787) (lf 837764092583575582) (lf 134702859460787) (lf 134702859460787)) (node (lf 12617996333166656897046) (lf 88520082243596) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3277079) (lf 882787994900414486) (lf 3277079) (lf 3277079))) (node (node (lf 945853788618670227) (lf 8855337954478412857360) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12685107381) (lf 7896026211044618059816) (lf 12685107381) (lf 12685107381)) (node (lf 6241820749) (lf 1125988427595989014) (lf 6241820749) (lf 6241820749)) (node (lf 3424585) (lf 9224471022924181962820) (lf 3424585) (lf 3424585))) (node (node (lf 33537051025421) (lf 6863008534118911098904) (lf 33537051025421) (lf 33537051025421)) (node (lf 14430101705) (lf 9298239972726016966702) (lf 14430101705) (lf 14430101705)) (node (lf 16107798700) (lf 1157559257807093828) (lf 16107798700) (lf 16107798700)) (lf 3473785)) (node (node (lf 19998818348) (lf 8043555121041219354652) (lf 19998818348) (lf 19998818348)) (node (lf 14966972559) (lf 8855401042256591503444) (lf 14966972559) (lf 14966972559)) (node (lf 2072701) (lf 675616916899020812) (lf 2072701) (lf 2072701)) (lf 112155286855710)))) (node (node (node (node (lf 11074117765) (lf 927837185984978990) (lf 11074117765) (lf 11074117765)) (node (lf 12752126127) (lf 9371765730346996776988) (lf 12752126127) (lf 12752126127)) (node (lf 16174948553) (lf 107762945105988) (lf 16174948553) (lf 16174948553)) (node (lf 1056881) (lf 693632415859687438) (lf 1056881) (lf 1056881))) (node (node (lf 7526974222789667537028) (lf 9150287701274697891856) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 104465887019158) (lf 927841584031383582) (lf 104465887019158) (lf 104465887019158)) (node (lf 16711885015) (lf 1098966829294845966) (lf 16711885015) (lf 16711885015)) (node (lf 3490079) (lf 7453367395972985421850) (lf 3490079) (lf 3490079))) (node (node (lf 963853893275631750) (lf 6198808653873847435288) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 17114325179) (lf 9371765739143089799212) (lf 17114325179) (lf 17114325179)) (node (lf 6376054815) (lf 90170758316068) (lf 6376054815) (lf 6376054815)) (lf 3391829)) (node (node (lf 86441664369572614550798358) (lf 7822347312344609701912) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 972891882211803272) (lf 7896107283534492270646) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1675407239156768852) (lf 141303619682408) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 79169333739536))) (node (node (node (lf 1188989885655154697) (lf 963872580610580538) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 11879702673) (lf 9371873816738053865500) (lf 11879702673) (lf 11879702673)) (node (lf 119861130453138) (lf 1157540562082611208) (lf 119861130453138) (lf 119861130453138)) (node (lf 3416479) (lf 738672804676943892) (lf 3416479) (lf 3416479))) (node (node (lf 927820697673220230) (lf 7822194185559232315408) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12416524441) (lf 1144027563506122782) (lf 12416524441) (lf 12416524441)) (node (lf 67626072694859) (lf 107762944606228) (lf 67626072694859) (lf 67626072694859)) (node (lf 3162411) (lf 9002920925262728740900) (lf 3162411) (lf 3162411))) (node (node (lf 972878685320454294) (lf 963853888912605208) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 2105535) (lf 9150404811357684154414) (lf 2105535) (lf 2105535)) (node (lf 1827037) (lf 115459526115366) (lf 1827037) (lf 1827037)) (lf 3539297)) (node (node (lf 99517413531813) (lf 9372080980121890029592) (lf 99517413531813) (lf 99517413531813)) (node (lf 42336231399437) (lf 7822338323837052616762) (lf 42336231399437) (lf 42336231399437)) (node (lf 1684415537923153974) (lf 74774709698568) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 810731500307120152))) (node (node (node (lf 7379454317793297612932) (lf 1117010363385823299) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 102816619585683) (lf 9298275991627431346204) (lf 102816619585683) (lf 102816619585683)) (node (lf 134704738771141) (lf 88520081588236) (lf 134704738771141) (lf 134704738771141)) (node (lf 3293455) (lf 945866977925742612) (lf 3293455) (lf 3293455))) (node (node (lf 79724190736521) (lf 7379517363785671557136) (lf 79724190736521) (lf 79724190736521)) (node (lf 855787295844221082) (lf 6715398561528040243240) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 138003407855819) (lf 141297310810134) (lf 138003407855819) (lf 138003407855819)) (node (lf 3375425) (lf 909824988243640370) (lf 3375425) (lf 3375425))) (node (node (lf 120409073868947) (lf 6715398552731947221016) (lf 120409073868947) (lf 120409073868947)) (node (lf 46734412161093) (lf 8043708253324154880046) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642313) (lf 97867340365874) (lf 66528037642313) (lf 66528037642313)) (lf 3539313)) (node (node (lf 57727112224777) (lf 7379454319987958022172) (lf 57727112224777) (lf 57727112224777)) (node (lf 14832738501) (lf 9298113886230101524552) (lf 14832738501) (lf 14832738501)) (node (lf 68727731871803) (lf 7748515291257270468616) (lf 68727731871803) (lf 68727731871803)) (lf 810733699330375708))) (node (node (node (lf 1207006483456327693) (lf 7600743184681767469072) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 1098981675520925874) (lf 819750793317302302) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14967038163) (lf 141296773791758) (lf 14967038163) (lf 14967038163)) (node (lf 3424537) (lf 801723204963287062) (lf 3424537) (lf 3424537))) (node (node (lf 46732801187861) (lf 7822338300747308433424) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685058221) (lf 7379535391378320605224) (lf 12685058221) (lf 12685058221)) (node (lf 6241755165) (lf 141297579245594) (lf 6241755165) (lf 6241755165)) (node (lf 3162443) (lf 945866980341727306) (lf 3162443) (lf 3162443))) (node (node (lf 85837127663781805736280076) (lf 7896026202248525037592) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1646727) (lf 7896026217641687826484) (lf 1646727) (lf 1646727)) (node (lf 8523751471) (lf 945866977925742625) (lf 8523751471) (lf 8523751471)) (lf 3219847)) (node (node (lf 3288702989) (lf 7527055294175667142684) (lf 3288702989) (lf 3288702989)) (node (lf 5436465225) (lf 9372026969911710318676) (lf 5436465225) (lf 5436465225)) (node (lf 14020102025498824769596) (lf 945832893064986636) (lf 14020102025498824769596) (lf 14020102025498824769596)) (lf 131948912074782)))) (node (node (node (node (lf 9597689991) (lf 1080959575597277230) (lf 9597689991) (lf 9597689991)) (node (lf 12752117902) (lf 9297996768450533867548) (lf 12752117902) (lf 12752117902)) (node (lf 12470404365078758056002) (lf 1157503178686709768) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 2105585) (lf 7231925395697705566222) (lf 2105585) (lf 2105585))) (node (node (lf 7527046286980976582788) (lf 918813493921300496) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3825639449) (lf 981886979388424222) (lf 3825639449) (lf 3825639449)) (node (lf 14564368537) (lf 1125988427059118094) (lf 14564368537) (lf 14564368537)) (node (lf 3227941) (lf 882790197279359002) (lf 3227941) (lf 3227941))) (node (node (lf 963870385950048390) (lf 6862891440528599253016) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516153) (lf 7600977387255553949740) (lf 516153) (lf 516153)) (node (lf 14967070935) (lf 945846092506480676) (lf 14967070935) (lf 14967070935)) (lf 3539287)) (node (node (lf 270367) (lf 8855392002071987912728) (lf 270367) (lf 270367)) (node (lf 1486237360156401730) (lf 9150512902146787754038) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 139104933028053) (lf 141303619698804) (lf 139104933028053) (lf 139104933028053)) (lf 819734301515366416))) (node (node (node (lf 110510650499207) (lf 1117002666804314179) (lf 110510650499207) (lf 110510650499207)) (node (lf 16174686381) (lf 9298113862040845713436) (lf 16174686381) (lf 16174686381)) (node (lf 46734814781461) (lf 88519813808136) (lf 46734814781461) (lf 46734814781461)) (node (lf 3547567) (lf 801725399422943252) (lf 3547567) (lf 3547567))) (node (node (lf 927837190347636870) (lf 7379481334988652527632) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 4094124059) (lf 981902372551442462) (lf 4094124059) (lf 4094124059)) (node (lf 104576584825608357357961242) (lf 141301337702420) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3309867) (lf 945863679390810150) (lf 3309867) (lf 3309867))) (node (node (lf 32437673631771) (lf 1143997876691779608) (lf 32437673631771) (lf 32437673631771)) (node (lf 2105533) (lf 8855274920576303972398) (lf 2105533) (lf 2105533)) (node (lf 1826977) (lf 141303619682342) (lf 1826977) (lf 1826977)) (lf 3342691)) (node (node (lf 94569275629700) (lf 837755296490438684) (lf 94569275629700) (lf 94569275629700)) (node (lf 12249052440094493458444) (lf 8043735281518988918842) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 66528440393833) (lf 7748308125674411048968) (lf 66528440393833) (lf 66528440393833)) (lf 927825091357073432))) (node (node (node (lf 10403029131) (lf 1144046255204073539) (lf 10403029131) (lf 10403029131)) (node (lf 1482805) (lf 783718697226534942) (lf 1482805) (lf 1482805)) (node (lf 1098999269854716114) (lf 1157532865769537548) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 3440913) (lf 115455700910100) (lf 3440913) (lf 3440913))) (node (node (lf 7674638256168252850312) (lf 7822257235954015617040) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1126003273486450842) (lf 7895990182247599030312) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9224371956933029675210) (lf 909815645481811990) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522881) (lf 909834884787814468) (lf 3522881) (lf 3522881))) (node (node (lf 981886983818403986) (lf 9371729699350954491928) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 117111747322053) (lf 9371873826633658515502) (lf 117111747322053) (lf 117111747322053)) (node (lf 1621361844068098120) (lf 909834887673495620) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3211639)) (node (node (lf 828759099802157192) (lf 9297915703657241051164) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 44535523139599) (lf 9372026963314640552008) (lf 44535523139599) (lf 44535523139599)) (node (lf 1702429936633724986) (lf 909801898499457032) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 981870486714081308))) (node (node (node (lf 112709673787531) (lf 9297843639466133225488) (lf 112709673787531) (lf 112709673787531)) (node (lf 1499191) (lf 963865983540641822) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 738678859104550926) (lf 1777753) (lf 1777753)) (node (lf 3162395) (lf 882787998256103446) (lf 3162395) (lf 3162395))) (node (node (lf 1237015) (lf 8043735258429244735504) (lf 1237015) (lf 1237015)) (node (lf 16980091053) (lf 9371846801737359360040) (lf 16980091053) (lf 16980091053)) (node (lf 16980353243) (lf 909815645750247450) (lf 16980353243) (lf 16980353243)) (node (lf 3342667) (lf 1098989367672602698) (lf 3342667) (lf 3342667))) (node (node (lf 990895282853224602) (lf 9371765728147973521432) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 117661570236550) (lf 8043618184630142189620) (lf 117661570236550) (lf 117661570236550)) (node (lf 201219084517422) (lf 141300801011786) (lf 201219084517422) (lf 201219084517422)) (lf 3342715)) (node (node (lf 11879686309) (lf 8855220867485170778140) (lf 11879686309) (lf 11879686309)) (node (lf 7583965261) (lf 9372062999808240975958) (lf 7583965261) (lf 7583965261)) (node (lf 9445872513900345000124) (lf 882782499758440460) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 819747495654899752))))))
set_option maxRecDepth 524288 in
private def p26502 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd142b6856b036e07a40208047001e020c69646298c32187c5d7861d1762155c5ce861b202615b42b58d8f07b20d7c30d8619176618745d88ba30b1e40143144d8f8c32187c5d7861d1762156457a8345067e363c80ac1b704f919f631f867c9b1f186430e8bb10c362ecc5bc85911b1e152c2a2845b1ade2e8c21f8cc6a027186430f8baf0c3a2ec42ac8af50c3640462b6900f8c3a186c1a483450b5206dc0f0500d86be169a665cccb0b7e330a801c1430bae34526d0cda1059235527b4cf8706b12c5e30d861f06920cfc7c1462b8c3e186c2b646298c320cfc2a2834b0306285c6368cc702d234348018cc70c320cfc2a2834b0306285c58b8f6918da20c42a78349068a402c4bf80f116f2000413b86290c56097435d82bd03e207d403681bf11b600f4070500b8a960d2c1a28137004204ea802cc6d0c3240248028a16a01315141a5833f0305401e0c18a16a00b401430c854b06960d1419f80e901c609dc09b8cc716f203c44bf50059a1a05a466350038c3215141a5833f198e060c50b9003001e2c5c7b4c6190a960d2c1a28f6900262e8c09d80f312fd2c5e636861906920cfc693820703f22c5a7ffcd3f1ffe400480180eb001d400e69f861906920cdc0318c99042a082c59c5001867e0cdc6b382da9fff18642a5854506960d1419f8fff00263da400b813b198e060c5d1897f01e6285a7ffcd550c320d1419f8d2704ea2de41308cc69ffb0b54074825c9ff70d441ce4ff98c3e186c2b54ff79ef610927fac2d502b53fce78c870e9fe3153c2a5801900220e5a310c0010076190c3104fef80723fb635286438eea190a7f5c08503053cae30d86191e5617927f4c2810c4d3cc60f786bb0c561ce639c8f309fcf03ac031800e9fcb099c0da41538c3214a42a9414f82a6053c0074fe385f23f860d3817e9fbf14d4302878f0e553f6e05380a5125d058624d845e82bf0584006815e954714847ed8aa298bf317462f834c9fbb0d7c28183da9fb713ec27e836c995b32b4655834c9fb324d4051895a9e1b1b641964b478aaa3c340f74aa388160e3c2a94a799546029c0528a7895472a8c0518b469faf06dc0f44fd586e6003a7e9c05f01293f4631f87369f9f18e43b54fcd8a6a1a243c2872c95af2bd41878ad68e67069c284809303011c5e29a84470e5a1e1438b47078c7a1ccc29a43c185d613d40fe83c10d8a1cd4383478f8f221e3a7e5c3a309c119b63bb866c8d031d8c3404fc984760bdc0db8c5598aa314c1a64d2d84760bdc0db82069a5734ac696834c9f8f06a47dc854b06993f160db82f704e904ce0d481329f87126c2088fc186be0e5a7dfccaf19620d327dec6831f771d2435e4f3f873a3cfc0f84fb9835204e27dbcf8b0e1d3ed60568fb38d521d8c32a4fb18f0a1a223bcc7630ef11c263c887089f5f3cfc1cf4fad9e5a07227d5c6ab0cdf1d243374fa98a8a14f407680e909c53e9e31586bb03e118d635784250c6a1c527d2c20b03e53e8e34d86a49f433d343404f6d80ba3db27cfc1f11f3b07d42b64f9b87ba3d027ccc6350d813e5e31a86e89f2b0e847c9cf3f03e53e4631a86ae8ca71ddc3294f8f88f200a408f4f8d802606fa313c62703993d961418f651eb12eb630f861d0ab615745d64f8b8ec61bea6b3c61b0c32359c2f24f8986ba3e1e37186231f0b18840004f6b8dc61dd43634f0388be2e8a6cfc6350d45359e2a2853d1e56138430d86190bce0af46cf8f030d7618ac39c8d670c3e186c7bb4d679ed6359a6cfc61b0c32367c2f34f83840e15b2792c35308453c4634d86b69b3f0d4c15e8f108e773ccc385467f80023c940da40fd82d2052c07e867f0e271dd4333463182d2052a316c61d0c360d4c31884230872169c389824f0d9a18b439d83530aa91c4e1418d9e8c63187430d87130c621b3c127824d0506097c2d48d9e9f0300840074f7386a616442c7824d1ee6108a7bfc7290e253dee7bd85549efb15542118f7b8e761c463a487109ef3117c1b54b9f8c3e187430c8bb1175a15d45cf4f77879615aa7bac353084a093c7b9c7130e521b3a7b8c21303993cae30d861909ae3cac2f34f6f85063d727a8c5551ea2093a7b6c019001d189e35386270d92093a7b5c34f0aa93da62a58545003611927b3c16901f93d960e68f639e0a1b227b0c24b0d923d7e31386a703953d761408cec9eb711542d34f598506093a7abc73b0aa91a6e3ba869a9eab3d442aa4f538eea192a785cf0b0df53d4639d8f4f8e921b327a6c7630c513d2e0fa8f499e1e07c2795c2bd1e553d1e2da8b72873f0d441cf4f2b9e561ce431586bb1e053cae19b8349042e15541a8820d1e553d1602e8f3a9e87187430d82710b513d0678b83a09e7f1afc79ec7290df93cee013800e9e73189c35381c69e6f0e7c78bcf170df53cd613f81cc9e671dd43714f3186a21552797c1cd1e5b3c743534f2b8c3a18641a283371b0a155441288211e5616bc14a847910353cae30e8619101e20942d888209e53155439e862f8c6218bc0004f2780023c9634d87750c413c8e02e8f21803e003a78fc05d001d3c7631386258c4a000278dc5551e1a07ca78cc7630d753c2678481f29e2f18ac78ac7390aa93c4e23c84369e233c0c787c5551e1b1aec785c7630e713c260e68f078d723c163bb86a69e0708340f94f0184a216a220fc353083d) (q (ReplayFast.packedGroup 6 0x186430e861f180e153c1a58349066e037c01f803d15fe325469d8d0d842a082c5b846d38c32187c48786d3003e0cdc5668349042a2dc40518bb1841a320a369c6d30ee70d241a281e68da7186430f890f051226cc5858023200a00b4368c00b0012000c30f86191faa009c5f58c1f014a2b3231fc1a30262035431ec6770eda197a144d00b206a0a2407f861f0c32186c604861d180e183c81b8111021e039407380e3159a29545fe8047090a16cc14e83091a22364c6ac8141027e3dcc5e485c320020a2e3b9828b0c7e1b4a144d039206a03fc035861f0c32187430d833f066e003c02f806117622954566903b1a1a0a24023811317fa145c31e813f17923c0416b463d8c36186430f8c0905da13e40d0860f067e0cdc0bb86870d1e190431e86910f16065c2f983050ba20b745e442898c36186430f8c0905da13e40d0860f0a8a14f4184828902ee1a1c34786410c7a1a443c581970be614442e884e518050a2618486190c3a187c603829d0c36302417684f90c1e151429e833f066e050409f8c031792139416b85d11ace091c2f982890f021e443684d0d8c32187c56685450a7a34340a08c0309ca359c69f503b8c32187c566861b18121874603854b0a8a14f41a2833f0b1a163c2c88bf7171e117c13b8479023e10dc12884e51792359c09f8cf6a073152c1a58345002204ea81bc54506960cfc81a80e302fd2ec62a2834b067e2ec281ac34b068a152c09b4fcd834205042888fcd02ed40ce30f86190a9e15141a58349067e0f6c1d3806500ce0e9460180dd03022fac4878a55159a02940a08c7ca0631cd433d502f841a34ea80bc55b202d40b6184832ca0330bb40bc40938b22024a6aacd551a7e0d1419b8ce9051a3e5a57fc61f0c322bfc2ab901895ff187c30c8aff17bd40ae1a483451fad3c2e2ac8f0aa053409439550278cee1db4397463b8c761982393c63f0e4d40963c88690a04704c453a8178a0431b2480fc7770ebd40761a28337051d406e070890ea03315745854aff8ab22bfa80bc0311875404e4da85b3135d401e30d86190c3a302c30f8c090a9e152c1cb8be30aae00bc61d50058c3e187430c8c0713662c2c5ef855d006630ea7aecd591eba350a7ffc35d1f8b363c0d94f978502011a790c63f0cc93c2e0168c3a9e07061464a4da1804a037a04ec54f06960d2404f809d00ba037a5d8c05f02fd01061a483450082079a5d7c54f06960d2402680e09747179c6ce4b9d890a171a5bcc5551e160e72567c0eb08bd02be30d861f015e15ca53ac6890f0a19d2452c61f0ad514c62c6827c8457005c13e40b1892214c2057c349067e081a043c047020202c414d861f0c3a186c30c860f0a8a0d2c19f80af0b1a2b445668acf0aae14c42e389cd0ed6060c31c87510b1208ac1188a75010e22923b7c5c707161dbc378c7530de12af630e861b0b5102be023810101620414057861f0c3a186c30c8ad1159a2b3c55e85570b1e365a506c0f501e62832535c1bb0c5502c630f861908062b32057c54b0a8a119422f861f0c32153c1a5834916f202bc5618acd085208ac117823114ea29ac45280df01ba01f4008803d001d02be2a5854508ca117c30f86190a9e0d2c1a48ac3159a10a41138231150a229405880af001e3db400a80e096f30d5430f861d0c32183c5668acf0aae0e2c2c48af58dde1db43a84a1786920d140f081e700263c8235ac63f0d69236e2a5834b068a04dc805874f81ca003a359c61d0c36169a358c0e3001d1a8e1af84648c53019c00741af8a960d2c1a2813a808f186430e8bb10c3e186c2a585450ad606bc0238489091a2e8c5ce835f08b90b9e11884070b11024e17385f6808f06bc30f861b0ad615b430c854506960cfc3148047142e024c0c14047808e186430e8bb10c3e2ebc30d8bb30c1e152c1a5834509f20bb42fb85310f060c9c15282a70c6e2bd44bf874f027616240278403173918a630c861d1762186c5d9854b0a8a16342c78f028a630bb427c85c70bee1da40eec7850f0506be30f861b0ad615b402386190c3a2ec45d78bb30c1e15141a5833f035e2bd4152822f0d4607742e387690ed618dc31c87830ea2162429884070bee236c176808b200d07760ee81ad0c3e186c2b5856d0c3218745d8854b06960d142428489091a12445d58ba3173a25fc214813b201601140078083162d077635186190c3e2ebc0d78af5045e18745d882a5008e183c2a5834b068a18a42e38533092216244bf8751027618e401586b103b91a8e30f861b0ada07d430c861d17622ecc4188345067e16342c88b7904ee03b412e82bd1e9118a630c861f175e08bc30e8bb1054a186c2b5856d008e183c2a7834b06921dac3b786390c761d44359858903ba101c01588db011603820d7c61f0c3615ac1d9856d03ea011c30c88310c3a073c31485a70b5210e422a825f036e348c6b586a3035d363e35086e78e521b9a314c6190c3e186c2b68345067e18a480a8b788d471a8c7cb835c8c53186430e8bb10c36011c5d985911b2d011e30c861d1762187c5d7861b0ab22bd480886190c3e2ebc30e8bb10ab22bd41a4834503ce011c30c861d1762186c5d9861f175e156457a83450ada3f145bc85910c52155c5ce80411a7e3ffc7958da11729011e31486190c3e2ebc30e8bb10aae2e742ac8af501da096430f861b0692) (ReplayFast.packedGroup 6 0xfec1fb890f17be03845d7804b00562c2c4d982a502610326213845c818b187c30c801506c20d945ef8bf701920442049c61f0c3615ca022c61b0c32187c60482ed09f21874603860f068a0cfc02286370f06031404985f70a622e3a062c0c51ff1031e076800e818b187c30c861b1812187460382ed008a18dc3c184f90c1e17dc2c78bf70b1a03142a585450d45031602286370f06186c30c861f181213e430e8c070c1e064c0628195018d03160628013007a187c30c861d180e153c1a5834915fe3394634802102d2015468480dd00c61ac20cac1b70c55064e30c861f0c3a301c6658194819f004c0db80552016016a062c0450c6e186430f81950b1a03140c986190c3e153c02286371ff2043c5fb854b1f81031630f8619021e2fdc2a58545019e031423241958c3e186402286370f06186c60482ed09f2183c2fb40cf8c32187c1a583450a9604ec4d980f1171e153c1a4803d01c2243c5ef9005019e06dc0368b2a83272f7c088c6190c3e153c1a4834b007a0384487854b068a04ec611802f1365043e30c861f0f06186c60482ed09f21874603860f0b1e17da064c61f0c32152c1a5834501e60322067c6190c3e153c1a4834b007a0384487854b068a306c01780c9827626ca063c093171d011630c861f034200f430e8c070a9e152c1a583490cea01144d98491054e04bc096802b01e603845fb890f005e2f7c1cb80c586be3fe2022c54b06960d1409b803d0c32187430f8c070a9e0d2c1a480c917fa1214022890f01c234fc6348cc302d2031a022c6190c3a187c60380c917fa011415280cf1615011630c861f018a2e3c0648bfd0c32187c30787690c3a301c242854b06960d1419f813b019e043c009804504fa16342e3410fa0160d2c1a2854b0276030430c861d0c3e301c242860f067e0154088800f11b6043c13b858d0b85044601e8ff9072240ca067c34b068a152c09d86190c3a187c60384850e5a186c60484f90342183c0278bdf080a14d428b8acc8193186430f86d90c36302417681a10c3a301c3078113159a011c14e8309065a186430f80c5171e1a4c0d0803d0c3a301c2a7854b06960d241a2813b0192243c06e8d3f0142330c63481690325032601e861f0c3208b41148b0b1a5a2caa062c6d90d2619d430d86190c3e302417681a1007a1874603860f0a9e0d2c1a482a11a1a26cc067852d090a2ff481a8113159a011c184832d0336028406e890f0192187c30c8321018a066c56640c98c32187c30e8c07019e12345ef848517fa14b433a8d0d13660a8436c86930c36302417681a1007a183c6268113159a011c184832d033608b40648b0b009e306a067c6190c3e187460386751a1a26cc150861b181216443b4865d0342183c2a5834b068a170c2e3811101ee04ec805813717ee00ac022810f001e065469f890f1aaa033c06a4d55807a187c30c84051ff22f7c1af9032819f00ac30f861906920cdc116822516162dc40278bdf080a033c05082149a7f01240258afe832b0d2c1a286190c3e187460386751a1a26cc2a58111026e0a8430d8c090c1e1b6434982ed034200f42a7834902d2031c5fe8113159a011c1848193065a02840628d3e818f1cb4349861b0c32187c60484f9034200f4307854f06960d2456685170a6a065405080c71a7f0374487410f8c32187430f810f180d044630c861d0c3e301c30d8c090b22097c55e8cc6821f04440878bfd0b66011a022c04500862bfa686c2a103421244078812c941b332c66346778346408a214c61d0c363d6a144c0e304a7017c00741d98eda19da01fcc3d0246331a01ec61f0c322b3430d86190c3e302419f803f1e0200f4214800f01c615141a5817f14aa0bb414489b304a6163407280ff0c3a301c15384910346183c1a48345066e283431b86750db21da409785c70056079c1478b0b008e07648164a0d8c36186430f8c09067e00fc780803d0852003c0718545069605fc52a82ed09f20a244d982530b1a039c0d1806b0c1e14f4344878302ee17cc0a085d109c6300a214c61f0c3618641a4833700ba34fc10a8b71159a028c487807f00fa15ca129c61b0c32187c604861d180e152c2a2834b068a0cfc07280e701c609dc22f817f171e2fdc5068591198d00fe780803d0c32187c14489b3068a0cfc01f8d0d1a7e003c7ea8d550852094c13b44298c3e187430d86190a9614f41a283371e860a342d38047020a2ff4214847c9aab187c30e861b0c322e3c2d4861b0c32187c604861d180e16442a2834b067e35527eac6190c3e0a244d9803f1a1a34fc01e8f01001e186c604861d180e15141a5833f1faa2e3c2c890011aab331c6aa80f101d205fc52a5001851200fc30c861f1366343469f803d1e02003c55e8fd58c3e18641a2833f04e6094e129804702022b32780c28906920d1400b801103be3fc48024d3f8c36186430f8c090a8a14f419f833700ba017c0308c831ace0b742728ca11792175c6014d0d807e00f430c861f051226cc2a7834b06920d1419b80a1159a040c080818517fa011c1468d3f1a1a003c00b801103be037c802890f014a0dbc5f54d0d80be343467b4d3f8c3e18642a2834b067e094c0748b8f02fe32a40788a549a1b187c30c8349066e02846864d1181da09da01fc03f0da70cdc1a48216807f335c30c861f041a2dc201ec6d3004e))) (q (ReplayFast.packedGroup 6 0x31a46848169198503362a2803f0c3a186c29e80cd08da138c58b85a90b4e10ac535800e88db186c30c85e6819b151419f834b0302186431c80cd1e8615cc33a8bc708da288233ac33f1e8615141a581810c3219d40ca8a5086cb0d941ed4675867e0d24103861b0c320d1419b814314b627c42eb8c7303f234aa2b9c33f0692081c30d861918a2345467981f9165a2ca42eb8b1c819b151419f834b030218642a78349066e03340578bc70ae603744728aa1028231f4051821502c515ce30c80af178e151419f834b0302033401f854b068a0cdc2b98d150c46340425b8d05084604dc66889851542040414880468c470fb41d845738c3214c65e3846d82822a82211c0e71e2502be29882cd015d033630d861914b6294451085d70a6202be1638d5c807f18642a2834b06920cfc19b803f03020334032862b040e3d0c16b86230c7202bc5288a21139a051429840af867e0d2419b82071e860b5c31186390c3215cc5e38aa108da05042148d09015e108a32ec579177919060a28d148c73186c30c85e88c47186c30c85450a7a179c27245738c320654298cd15059233ea236c619178e2a840a08d011a0a12dc68a40cd8c3e186c066856c889729642ac89e080ab0e4402a4423807a187430c8bcb0ab22bea0cac143027e2b2a057c54f0a8a0f6c05781b71579058e30c81631401033e16681f0819b0d2419b833f007e01a430f861b0ad60e9430c83a7040e3d0c16b85e90a8a0cfc1a5818106920d1419b821b019a033c0b1820d19ee05a47df41638c3618645ba8b6b20062d12088c1431a29033e30c8c4518b231cc628820b059a2d1201fc03f1ff1033601e8619146e15e450040c5818a226403988ba818b01bc03889f0807f0d2c033854f0692018c06e861f0c3a186c3598fdd0ada16a41a4833f040e34b47a180cf203a011c01f8aff010f34ec6cd82831aa100fe01e861d0c322f844889017161900f630f86190a8a0d2c19f803d007e060c52a40458722014a01fcff90c32187430f8c0706920cdc19f8345008a03fc0438fc71366153c1a5803d01c2243c062861b1812033401f858f0b222fdc5c78fdd17be40140178c1b00da4054595403f819a186430f8349066e0cfc1a2804501fe021c7e3803f136503362a7803d018a15141ed86190c3a187c6038349066e0cfc1a2804501fe021c7e389b3054e12441a580e1121e186c60482ed09f20684307854b0a7a163421485f70f0618dc39687690b8611f45fe846b08da319461b80cd0a69021e062804501fe186430f803d0c3a301c2a78345066e00ac0888bf70cba26cc2488ff91fba2f7c14a80868223031402280ff0c36186430f8c0905da13e430e8c070c1e152c2a2853d06960d142c78489022204f456681411806139427085d1083a17cc3c386390e32112407985308223186430e861f180e186c604804501fe0bb427c854b06960d140ca40c5808a03fc30d86190c3e302417684f90c3a301c2a5834b068a044409e80c50056058c5fb81958a6212240d082a701e604c453a817482c70314088861f0c32058c60184d900ce01142a58545032a117400a8023001d065626e80ff0c3e18642a5834b068a3ea409b8acd032a26ca062c1110c3e18640b18c0309ba011407f8349068a0cfc19b8fc7136603147d48acd032b0404087c689008d031630f8619022204f408780c517ed043e30c861d0c3e301c1a48337067e0d1402280ff1f8e26cc15384910a9e0d2c01e80e1121e186c60482ed09f206842a5858f01e6043c0ba86370d1619d431c81310e3200bc2258bdf06aa0e5a062c6190c3e0d2419b833f068a011407f8fc71366153c1a5803d01c2243c0888067018a003c0ca8423005a010458544238c32187c2a78349069600f407086d1121d06561a48337067e0d1407f8fc70ee64012062c4390c32187c1a48337067e0d1402280ff1f8e26cc2a7834b007a0384487811102c6300c26c885f032a2f7c0178c1b186e01bc2118ff90e1603143118c310dc60d720cac54b0a8a0d8c22e41638c32187c0b185111599058e254811100ce059c30d86190c3e30240ca8bc902c6175c0748640832b12a40888067027a011407f803d0c3e186430d854b0a8a0d2c1a48345067e15cc3498137032a26cc0798bf7075e0f2c2328f431f051a4e19f833705b1065602280ff007a187c30c854b06960d1409b8c49032a26ca344c345066e0a32320c111027a0e6430d86190c3e302417684f90c3a301c3078345067e130439086410f0217cc2c6859104ee2e3a2b9c4a90c3618642f24111808a00f430f861b0c322b340888c0302821444628865d13660404023819501e22e3c2b985e51a2915ce30d86190c3e302419f83370ba2175c5e4825105b5065630c861d0c3e301c15384910c36302417684f9034200f4307854f06960d240ba86890c6e19d439681310a6a00ac066901a8223011407f86190c3e152c1a583450a62186430f8111032a2fdc0798ca88223186430f8337008a2b3419f8189027e2f242b98bf70cba26cc07981110ba20b7232ec04501fe40d22b9c6190c3e011407f834b0a960d140ca8531826e26ca0cac6190c3e14f402280ff159a152c0818bfd0327109c23e41118c36186430f8c0905da13e40d0803d0c3a301c307854f06960d242c784890be61e0c31b86750e5a14d47fc83a317d6) (q (ReplayFast.packedGroup 6 0x16fc6b940938126005c089803f0c36186430e8a0d1815044e30d861900d60e2c5f1834b068a152c09d89b7018204e401f861d181600f42a2844b14b603cc5fc846506e6044a1c5c6190c360d2c1a2854b027626dc01f861d181600f4017838b187a0a7461140938c32186c1a583450a9604ec4db81ad007e00f42a2833f030614c452d80f301e22fe45c88465012601b40378b2d17ca06dc1af8485161d024e1aa861b0c321874605803d068a0cdc60d838b005a2f8c587835f1f92024a298cc491846030c63b44b3879a018404b438b8922101c11881a50aae00bc06a838b08d3199437086f4889700fc30d86190696152c2a28345067e04ec0bf89b700be003c07580e902c209dc5fc80f517210dce01f861b0c320d1419f8a5b01e603c45fc8b9106be09f40db809e863f330c13e826717210a7601f861b0c32152c2a28355088a0a72152c03f0c36186430e8c0b0a9615141a2833f04fa11945c8859317f10a762328bf88273008c30d8619054a2f8c1a5854f0a960d241a2833701be244c0148139136e2b440178c1f01460a72152c3730c32186c1528bec85cf1cd433142a58c36186401e8349066e15e414ec21d16e90276118840701a102160c88ad080931cd43aa82e6808708345ba404181ce033201fc61b0c321874605803d0696152c2a28345067e00fc0bf818300be0104024813b136e010c5f18557198630ec01781231226339404286b08087186c30c834b0a960124020833f0a8a00fc0c1817f00be153c1cb8ff10852010c007404980820cfc2a2834b007e060c0bf805f0c361864008800f01d6010e07180e908962b42020c0230c32186c80589b70c3a302c01e834b0a9e0d240248be300822c3c0138f0b01be244a01fc61b0c321874605803d0696153c1a4803f201626dc04e804900862f8c07080411226044e7858b0e813b008c01f407d884e0572021c6190c3600fc80589b7000600241a5854f0692010c0248be30c6e009c06f80968093186430d900b136e010c1aa861d18160a9c2c6803d0c1e0d2c2a783490aae18ac661802f0246244c6d08ce48087186c30c834b0a9e0d248038913004e037a01fc6190c36170c5c8861d181600f41a5854f0a960d241a2807d008604ec1cb89b717c6401c2ab89131986027461d803f01be00cc091805d161e33940f480e70372003a021c6190c36296c0d0861d181600f41a283370056010c15384910092155c2ac8be3161e013401f891300d608c420380d50cc21d4c33c812f01fe2b4408082951765012630d86190c3a302c0218491054e00ac03e8a5b034216343078cc3013a171c079877117f21cd433d812f007e0044024800f01d610ac6848c0502822b42024c61b0c32017c02e8ad11e063422021c02b00fa186c30c8a5b0342163430e8c0b007a183c1a5854b068a26dc09b80430096013c01f8913161e01ac11884070ab20a9406a809d0cc611e439a8c010ee22e72021c34b068a152c30c861b136e04dc03e85c314b6163430e8c0b007a183c5f184030aae123404e80e70b4e10e40218b0f045e0a942e3876b0eda1d442c440439986186430d89b71722218c0218049001e244c0898d0908da018402e80fb1afe2b4464a8667028202943ba86f70741044e30d861900be31a4696806d1659027630d86190a96151422e853117f101f630c861b0b862e4452d81a10b1a1874605803d0c1e0d2c2a5834506aa10a403e8be30806155c2468cc31b1a0274015862b07160c7c193829d054a0a9c37586f30dde2ecc58789b70f221cd43b68049026e1a443b8865f122603fc08985c101aa3004568816908d2065a04ec03d0c36186430e8c0b0aae3634661834b0a9e152c2a2853d06920d1409d8c3b136e00cc0178123161e244c67281e92056038406f81b9013a3db41e680e31afe138468484b9180901f621483550c32186c2e18b9114b606842c6861d181600f4307834b0a96151429e8345072204ec4db803f054e124403580190c6e2f9404e83ff09ee40ac58785591e16330c61d8d8d0b8e244c09187690ed601f467287850eda003c380872f01c60ef429a8d09073212cc2708c048c6f187430d900c8c57100c2ab848d0edd170e12f8abc8a63330c6b5843f1b19121680b8be28897186c30c861d1816152c29e8345066e11f41488c01008e16cc0838cec821f13e480c86390bed033623c8116816300541c88368807f18ac066803f0b1a187430d86190c1e152c2a2853d06960d241a2833f040e060c225800f01c603ac0878137016224ac4da89b709f20bb42fb87830c6e1da433a8047053a11f44d78531090a170a33ac03f019a0cfc1a482070896003c0718688821f033401f833f0692081c225800f01c63d0c087833f0692081c7a18cdb1ede335a058c33f0692081c7a1803f019a112c00780e301d619d42a2834b0306163401e861d0c361864307854b0a7a1a3c023810508fa30045ff8a49016203c42ac8b8d1a5a2c22347c33f0692081c344cf430d1119d66528cb5203a3e5c65846398f1616a639a868e81630a9c05845738722015a298c61d0c32404a225c1bb1579033619f8337019a0b743158d671a7600f46b3861d0a62151419f834b030218641a48345066e403c62c8fbf02d2112a298c5311ace33da298c337067e0b740664195832a29445108145139906560ca853088db) (ReplayFast.packedGroup 6 0x8446c480a101060d241a5854f00be037419b821b0c3236143018b5f0b13232c0528a84807f186401f8b6b0bae2d120b1c8250aa901a630f861b00d215b2088c57511920294541406980f2028430f861b00d2196c04140698cbe0cfc19b82dd069601e405083490436186c2a2806900c206043308163022216245ae8b570c822cea088c1630c3e04442ba8b688cc3084403c442983e202061a78f0e80d30cfc19b82dd069201e4050821b0caa01a404084288cbf187c30d85450a7a139432ec3a70ad519561a8861f0c3615ac1d98b7907c201e2325c20b168d19062ea864080f301e432a865d00c6019469a8d670cba019402e8545067e018c03c86551a020d2c0c086190a7a0cdc16e84e51b12192c0ca465d80f2195430f861b191a196e1d2856a8cab0f741a8861f0c3615ac1d98b788107153c29e83f080f301e4041806500c619546b38d348cab01940318545067e0d2c02e818106920cdc16e8217085334046c482cd0a8a14f427284290c97180c6c24637967a174c5a144298c3200f432e8162810701e4646806718fa0d2c2a2833f00c2060430f861b0c320cdc2b583a70bca328416e81950c06327203cc61f0c3615b430f861b00f2020c2b5407983ea0e6430f861b0c32153c2a2856b07660f6c21480790bce179415e84a90b873ebc0f8407983ea170c2a28063067e0cdc16e834b0302187c30d856b076607d4004839d0dfa1bdc39487750d7e192c0f880bd018201e462882cd18e50e761cc85450a7a13941a8839f073a0446088862b8af615e401e41118c3e058c2ba8b3f13fe176408844298732187430c8349066e01a410d81591942183c1cf84b7192210a46418c9d00fe08343018b728c1f0d4478b45c384123cc22e0c8c111ea02a444f45b78b6e228c05488c68b6f02940538a808b13187c30c8ab7156a15dc53d41598c3618642f381590bc914c653c88e689130614056848580023d3432a405b86a23e5202cc05b00060162236c1a101e60a8c098444b85fa060a221c617045e156c2c4438b847a03721b9c5230c190c7e59b8f4716c90c1635387450ebe071c2bf85590b6d0a960e6829d9e0e07b2144c41b048a037a13ac41109fa154a113c5a50a0a17fa0c1c1a703050896076843683d30bb42fa41af892a1494205855282ff0d04198821482c3009405a41518a6a40a40cd4139834214440a08107032e12fc39386988227044c4658227121d044e118822516e1024e0008fa1028d021615384910a6a409c096404980421d3a01fc0930226012402e80a10c36186401e834b0a8a0cfc01f802b003e035c007891302720694118840701a6296c32d817f029e05443c8813d179a2b446028691060a14440cc403f8c361864089804900ba00fc52d81391e7500fe01f8345067e186430d854b010a15142328bf90c3a302c0b08593172209dc1a58113009201740bf80e91e75058630c861b06960d142a5813b136e00fc042854508ca2fe40898049067e30f466380f30246296c674817f004a0a22089c0850022005c0894093810a00fc30d861906920cfc04981610026081c1528b2d1a4e07e463641618a8a153c0428ff907b601240328093003e186c30c800f2012296c09cc085007e186c30c854b0a8a0d1419f846517f204e407b80f3172226dc46d82768273186c30c803f0a9602142a2846517f218746058345067e331c65c8593087a2e446888cbe8127186c452854f06920d2c07080850092151419b83db00ca009c1f6821701710216024861b0c321874605803d0696151419f802702c22f8c2ab808501263db40078063030211b452d4093810a024c0b0803f0a9615140768f78810b005400d8084812700f430d86190c3a302c0b08be30aae0124013803f0a96151404981af00360dac0078acf007a186c30c861d18162f8c2ab8d091aa2186c30c833f066e04e20b0c049004e0e4430d861906920d140b081e7161d06be6a880490c36186419f833700c607a209cc2d702710586042801b009200fc30d86190c3a302c01e834b0a9e15141a48345067e073c0e081bf035e26dc785891301c2022c7b6836d1a2205820f4c2d71a1204e61638bcc810b186c30c861d181600f41a4834503d22c3c2ac8084822700fc30d86190696152c2a28345067e09f409d82a508ca2e444db8113198d0126024861b0c321874605803d06920d14042855903c22c3a089c0f517f1024e01f8d971a46186c30c8345067e09d46a882631721021601f8d971a46186c30c8345067e0c7a03fcc99192a16fc64e4049827200fc30d86190c3a302c01e834b0a9e152c2a28349068a0cfc024891301be0374009808517c6155c6cb811306d60da422f807f0116003c68881c2810b00fc30d86190c3a302c01e8391009a044c58785591b2d012601f861b0c321874605803d0696152c2a2833f012602140c18a5b00920e44232811317f2365c6638c6d01ee15640368b91161e06dc59640498c361864049802b007a101c30e8c0b0c1e2f8c2ab848d071201243794085805600f42038231034a186c30c861d181601ac06a86650cc21b843a987370dea19e40428be30aae12341c44085805600fc30d86190c3a302c01e860f0a9615141c8846517f2122450681131932365c6b7855908862c3c29a804f136e0a9c042812e8227186c30c861d181600fc506829d1ad6)))) (q (q (ReplayFast.packedGroup 6 0x8440f9407f86920cdc01f80a1042a00f419f831f060a084403f83711a86356479582d90b12368a18fc349066e00fc0508215068a0c14147821100fe0dd418f430586920cdc01f80a1042a00f4034861f0c36153c2a5833f01da084403f837706ea003c2198ff106c6177a0b1c5bf0b71011e01e831f06ea11e403f80471b39056626c83b0810f1d243b240838e921dea01ec03f01420d2419b821d0106119c108803d039e021c18f8d431b260d4c7d64087807a0d1419b828f02b20a5201ec03f0422020c0508337069208740348087007a058c6cd853d07c236141d88545060a368c33c8d590b130b243204163807e028419b8349043a020c108808702c600f630e86191a76350c29e858900790c16043803f0422028419b8349043a01a430f861b0a9e152c19f830502c6366c03f83770a7a0f846c283ad07623ea40078ff106c2177e1cb80131f0514f630f861d15b62d6c2ac8b5882c7021c01f82110106119c05083370692087430c831f04fe3dc435786d50e7e14f40b185898c3e18742d7857516d914f630e861916be16bc5ad43058c3a186469d8d431a8e180c01ec03d16e615645724087807e0844041846701420cdc1a4821d0c3618641ee837100fe34ec6cd831f04fe073435786a70daa1ddc3a686b90b063e9430182bd1745020e01f80a1066e0d2410e80690c3618642a5853d068a0cfc108808703c2079c0118013001e020c1bc847d02b2038c16b85e7015e1902041c03f0422028419b8349043a0c1401f80a1066e0d2410e861904222d9c30e8b650c3e2d8c30d808306e22d2c2ab8d3b1b36180c6ce85e50a8b13746b34087807e0844050833706920874034861b0c32152c2a2853d0cce0de41ba837d08fa01fc69d8d9b0cc20f846bf83b10bbe179c6ce84e30c06038c316800f010e16222efc4a9057a198c7d284dd0d82367436a86030efe177a330cd9b1a7600fc05083370692087430e861b0c320d145af8b5b0c0616c46ce86611661199e01f80a1066e0d2410e861b0c320d145b386671a76366c301831f1b3a1986330828e80ff187403f46798c36186419f833705b20b5c26e85e48ceb01a41a4834503c2079c0098f808cc70cfc19b8d6705b919862f382d51acd18de7878fa480ff01fc33d8ae30aae2b62182c61f0c322d545b1857516cd05660348349068a07840ac81e6808f180c02383051a760a1c672434b8ec61d1a03fc61f0c3a19e201fc6190c3600fc2f285e700d2151429e8349066e01fc10b802706960b5431b84e107da02fa31bc6190c36179c16a8d670bca12a426b8d3506a23e6c331434b804e0d2419b821700d20d1419f828f05ae055c05f8a1706e20de433a839d069640bc18f8d9a873b18dc66b8f5d050a34ba03fc6190c3600fc2f284a90bce0af41a48345066e08546418c9d1ace3cac26e82d51922020c1478c8705063dd4106807f0b5e2e7a182c61d0c3200f457f839d0ab62f8201fc03f0c320d2419b82170cc2328464a8c83193a1a24106860304fe209478e83048cc7009c33146898c3a186464a8c83193a0834301831f007a2dcc1ba855716a1199e30f861d0ccd19ee2ac855b169d19e65b68ae10aba2d3233ac0e3023d18b630e861b0c32354469d902f05922d145a18b410ba62cf426c8d8d1ee618b2333cb6515be15645b1466584fe073435387770d721992330c06907da197e01380be8cbb1b042ef86d50efd190630f861916762d142ba8b3e8697187c30e834b175a2e642ac8b9a8c6f3d74141828719b50d2e30f861d15e22bcc2ab8aea82b3004c024408781d201a41a58545067e190201fc159010e323469a820d06920cdc10b8d8900d2187430c8d850c0600f45b98d7f007e15640748a1715c90e7630e861915fe2c321b2c6030b050c7e30e8619063d021e0ac80870cc10c7e18f83650b6216bc59a43658c32187418f80470b662d9a043c349066e085c32e8351004e0e7404383650c6e00fe1a48337042e01a430e86190a8a14f419f82d90c0600f45b9803f0ab2137c57280eb142d0d961a48337042e19741ce802706a20d9431bc65f06a23c5c333436586a2187c30c833f066e0b646ac82c9168a2cfc2ba8636810f009c034861f0c3618642a785451b36180c04380e9001e19d45b584b71b1a15ac2b6843501220d9233ac6630cce0f7437c85830c571ddc3a24087868a0cdc1478087008d0e76013862b06920cdc10b861f0c361ce43b186bb0df6199c1ce82bd1f3d199e1a884a90cc60f741d0462b86920cdc10b865d06a20834697862b059218da32ecd47041a0d4401386670cbe368c6a383510cba3572333cd47041a0d4430f861b0952198c1ee83a10dfa1ca435f86659f3a07ba331c069017d19861a483371942327410d8603176201fe01e861f0c3a186c30c8b73192a01fc2ac901115c9197e1ce82bd1e3519761418f2e8cb71cfc2aa46558026003a320cfeb02b518de30f861b0ad615b41d981f51e7d0e7603480e902c905660ac85450a7a139419f833705ba186c1ce8d891a020b343698637007d0e7619f833705ba187c30d83490ad615b41d9873303ea07bc35f87290dfa085c1ce415984120cfc19b82dd0c3e186c0ac83510ad615b41d987331e2e0e720acc20d1a6901e600c836880d3187c30d861900d2179432e806902b2359c32a8d3480d31954034806700f2) (q (ReplayFast.packedGroup 6 0x153a53ac4f903ba3ec42fa82cd02ed18e631c85f494e7149c18d853c94df0f2c1d64a6b894a0aec09d4a5b848a03823a1c1d50ac21d0c0e549d3894a04da4a1c011030504764a18ae901e6274a08cc1190016047239bc4d7075e003421a407987b201e22a9c4fd0a0610d201ec03d0e6d05ee01e817a898f00f426342d3807a0b4a13ac03d04e906be01e81ae869b00f455142e1807a154a16fc03d069909ee16f832f05c109e613d833904f1296603382d69417006404c49cd841a2d124b6c9cd15911b365c3896d01e6282a0f6c6cd03d929565a18b450ba62cf23adc6e70eb529462ce8f251efe1d6a527cfc506b528de1a78f28939314741888fde937b27240808926923b26f4081891c946728cc557813f1771279e07584db02b926de4db89e6942f26ec539814314dd1b7605280a30db9035e06b8052941b006c0df49ff859a07ca4f8c281049527365e2813f149d26de0a08a7088d311a41c449b587020d6a4d9c6e706b5261603384d9075d1b7e36f80ac92f3174c550491180c20f341d6490f84221b7246dc2770385015601180549197074c0e448c984ce06ca463c1d303623e8c0e447439f221d0a36ec6dd1ff522ee0c280ac8cbb19740f948a58426072244ccf8706b5218e10681c88f2307742ef4785876610e434c478392f2040c54c477b9ebe1a723bbcf2d03951dd61068b468ee7006c3b8c25103851dbe07482d88edb01841e883ac8ed70abc2c44327834a181c2ff863b03b2034c19381308ed30194007476580360da2027c04f056e04ea3b1c457071e00641b5475f84b6096415e827f1e111d6605f80b70ea708dc070475181ca096a3a7c2a905211d261638f648e8f3394671834c8e8b186478a4741850e072a39fc4db01d610da366c1f50d991cf619d834104ed1ce6142824e82933d5c30e81488e6f0bdc119834c8e6b3194631834c8e673414681834c8df707d437d81be8b3316fc2cc47319e721ae2043c0870d551aee35d824a8e5f3e2c1cf472d8562079a395c27104b11ca620a838a8d4f1afc36786a68e4f005c78f46dd8dba1bfa391c0ed04b9027e7b5835c8137027c002809a8e430d4438dc4a91e6d1c6679381b08e1717ac2f3831b06e51c16157854e8e0303b412d469f86b2363c0d842979f4e1a7a10cc21904990a4e14b833105251bf61638f588df7073c7d646f9850a3d4237bc1d503951bd622a836c8dc31b8421a44c7898e133c2a946f39d7e082c71146ef88aa1b8e21986e1800e0db2358c6b10849183e3078ffa82f705740d3817b0aa51b7e01f86be8dbb3e640f746db802a0e441b546d9854e0cfa36bc1d103611b5620483688da70a1c0e646658cca0cb2368cf1103dd1b360e781be8d8716fc2cd442188421552337c123021619bc7ab46c18c5e1b3c12542d3859e0b4c1a6450b8a160c040c140f9824603e235dc25f0b551ace0eb81b08cf312e433c86b19f6e0e7a357cf151f0a3c6434d81f1036a19ee15e867a8d2310fc34846a7858e09340f8825f0d4707d40e1469980360db234bc353000110867bf84208d27006c0e1469188421a3e39d835c8d130e4401180528d0b0d4c33f468381ca097233dc25f04b519e625c84248c6b0d4c31a41118af60442042c1a3010904e62768138821f0684087467589da3f32338cfdb1fb10566033815888db122c236466b86a23cfa2b9c0150ae5015600a805483d3184c0f44669834240621aec34f06b9171e30a85c68b8b18542e24177834205da0bac1a102e905ce0d0817282f306840bc46058c2218121adc34f06b50d661a7835881ab069406a40d1834a0342098c1a3026104b60d1812c825f068c09745f38c2617ca2fbc6130bed17c630985f08beb184c2fa439b86a20e6a1d0c3510741199e39a86f28ccb1cd434b40018daa0002331c6d50ce1198639486848cb31ca433546518e521942324c7290c91195e3a987048cab1d4c361464f8eda1c6a322c76d0e3119063b686ee8c671e14391462d8f0a1c0230fc7910e4118763a486828c371d2433446198ec6193a306c7770e81182e3bb86448c131dd43ac45558e7a155229ac7370a69181e39885348bff1cbc29a45df8e5a14d22e7c72b0a690cb636e832c88971b6c19640018c660002210c353084110961a98424832f067c0cb4199833e0662069c1a501a5066e0cf819a8887100c221408d811a112a1b9c61906e5089e30d8226871706ac1c544b3803212ca2e6c01b06d502760d2809c8b9710447ee40e18356038206dc1ab01b5037e0d580de81bb06ac06e417d834e05f20c0c1a70301162e30f858a827706a409d4135835204d209bc1a9026d172630c860c8b1318742e7454f8c3a17322a5c61d0b95151630e85c88a7b1864305439d8c3218221a4c6190c0d0d1630d85fe851306ac14442fd85fa1cca19fc32d0a6a3f4436f43378dae0cb218fc32d0dc21b7a10fc24f03e608667dd86cc815f0d44794407f84320ccc10f40699f6a0732023c6d50cb100fe3948656807b0d241a2833f066e01a401f80a1007a011c18f821d03c2079c29e828f0046004c1ce800f01d601fc10882d7015e2cba29ec047007a039c33a431f807a03b4023806906920d140f081e70046195203fc03d0c36186419f83370bce179426d82d6808f01fc1a48337007e028410a803d0c3e186c1088d3b1b363cac3328046860b) (ReplayFast.packedGroup 6 0x4044d4432183522eac5618101135d06e62358f74832f00a408a4175835605ce01383ed016d03360e8869e819330940e88cd2808306a4020403b82ea065c8128686803b15340d581a70a8e06a40028003000e188400e8017002200ec4468873113a033407980f111d2233c23285a30b4a163447888f3054e124417684f902e603240ae88ed028205dc67e8c2719e21a2c3738fcf03ae171a0b9c1ab113a06a443981a7111a0d0c19e8347066a045c475810319a6309466e86430dcd03361a1801d067a0cd41a38017195a00446108621196e05cc0e88fbe81971474188819880770074008803b1842032c016833d0686005c1a38335195a18840668cb682e70cf41a18347066a32b4066c34f0356069c7c28f690d360ecc4d981b08197188401d81a7035224840b984f3003a00ec3108cb7019604f40d48933034e24840a0813f130206e44c68017064210ec2f080cd13221e2c2d48668887706a40d389211266032c09e813f13020cf419a82dc86430d0c19e85470352163421e827d197a259426b8595068a26420dcc1a9131a069c490853f0a8e13942e885e1132219a41768638819706a40d38921007618840b984f3019505ce65b834f1131032e0d38007000a007401d8ca702ba032c26d801706860cf42a381a902e6163413e834512ca16544c84173807606a40d3892102e61a3431d868b0c8a1a1c81280cb083a329c4998621196e0d3c0038005089214b429981b903320c8406841b9834e057426c8cbb095206a449980a51e81032e0028007034e00ec653815b02ba06a44908621196e153429f8547197a11744c484f3087a05cc2d4878b019a032c26f40cd8ba217844c882ed0be5032e01d81a9034e2484310801d0a9a151c22e898909e605cc7d88cbd196e10ec0028007194e056c15e815d095224cc60980111842067426e8ccd019a028c065865d0a3a177a066c1a7000e001401d8ca702ba13740ad81a91266000c29f81ab066a31d405b81b90a7a252201dc01d0c42033401d41b9835224cc19a8687204a066428e89930bc62bfa01dc017002206e40d481a712421eec01d80f71131190e0eb8746807706a43dd8f850c861a6c01d89c11852345c502c1d51a4127067c2869b0356069c7b481b5076626ce0fa809a807700ec0d98c28837306a43dd8c2f1a363e14321803b03a234c2066c01d0022005c3108007000606a40668c2f024600b466e8117185e048c66e854d0686069c2a3834703be275c0798afc819b00140018007003a005c00880cd069e06ac0d380011f0a3da4374869b07660d6c04d80f503ea06d2066c343034e0d1c614802d169630a40918cd3005a0d0c1a380f115ce06a408a8343034e0cf41a3827304a2077c0ad8af714c604fc678401d8c420d0c0d581a7067a0d1c19a8c5d140a007444e89c1149e298c62380f10dce2a2c0dc8c54803b06ac0d380cd003a2232066cc47140a188462e8343067a0d1c19a80cd149e315c00e8b4f136609fc60c81c700261a9462a8f330d360d6c07a81b295d703c41244a4f835606a40e7802d00b23062502c1a70352007449049498622264a373c0f301e2293a00ec01d188d033600180050356281200ec1ab0352033402c8c1918ae00744a481d518cd03262a685470191007606681ab0352016460c8c570c42007437388d7000e000c2a6854701e603c40918c4b022e2bac0168afd95fa11e422e4aeb8a9a0d0c0d58547066a23a4467846504e20a3a46bc1ab03522bac4b8802d11ad1b9e3108c5d000e000c2a68547035209fc08a8c4b0502048c62d825904e2119463584451311033662b8007000606a462380cd04fe0454625828718dd03360e78003000a06ac0d480cd10e624cc3738a058412028c4fac0b518851b9e3108c5d06860cf41a3833513ea30640098c55038e1ab435286e70d360d6c07b81b293eb00ec7f681c6819b073c3108c5d000e000c2a68343067a151c1a38335035203cc0788a4f18aa004c0dc8c191702048c22e80cd189526ce015862118ba0d0c0d581a7068e06a44468921005a275c4fa8209169e09fc0ef8c570372071c6238a050d5a03d44d94b4f8352069c49089c1000e000c08a8a110202312a4fac1a7138206ac4468003000a02d44fa4b4b83be275a4facb4f13e9188600a801918320cd41a38343067a006c62a862103a2315a310c01500323064623862102462d2a573c1df15cd2d3e0518c429697000c00381a90032312c08a827f002a006c1a1834718ae077c40087768c43005400c8c1903521eec31040b3881e02ca5a3c34f0c5d02f600b8203038502ee05d800901792d16699828719bd2d0e1538491025e18f631e80d29683100427785fe967f0aac11a81e69677008408f45378a6e150c1f84b378636149c2e44b2f85f6089a596c06507da0eb2059c23701660372595c5230bc614f2594c4a1093a173257dc31d15f514262848182963b105c2c54b17837e0bdc0e04b0d88120fc257fc5290a792bee29485c88947048c01d404f8946013a579c4d7086d2bc62f18a7295d30f841d04ae385e605547f04ae187920e3c1704adf99ea05a4657473b86ba1cec7924ad185b2056a567c40d0472162a566c5710ada2af6209858a956f124c55ac52505c12a8e26b83ae95430d447a04a9985021dda542c065075d2a0e24b85888327124c0c94a818572))) (q (q (ReplayFast.packedGroup 6 0xb940b582ed16362dfc5e285651782222c0d588e1080e06a44c1854d0c7e122c2488bbf1326174a445cb1b16fe06ac47081a913060d0c1a3802b005a3f5c57c4733834e292c09f8ac48db315341a185888cb731043018c3e8ba700ec2e98bc28cab0d0c2a6833d04ee1c1439145d98076069c4b645d79ece1c4c7c245d3834e29322d2c03b034e2e4c5498141141d14d629f83350b9217b2022c1a90006001c08b403b8a6a069c0af8cf50076252468581ab068e0cd40d48d070b4a33f44c680050012019463d8215041601146838cf5068606ac1a38c2703ce075457f88a88b4b0d3c2d285d307663e222e9c34f075e22640048005035606a41c0838300a6309a2d2c445194d14d60d3815f19fe14d430781a702be33fc0d58347066a0f7410b83e1158114d60d3815f19fe33d41a8865b1f3212b40fa84b1841a07ba256c3b30aa20d1c2c5856e895706ac0d388b900de27ba162c3dd1541044e0d58ab311fa028c5ab403b9586069c0af8d130a7e0cf42a383350a7a00ec1a28113034e057c6878603058a29542eb8b74858b069c0af8afc807700ec0d3815f1a262b0c089c1a702be2bf45b581a702be044a160c347066a086a113c551068e162a021ca9f068e0cd405080a304362cf201dc1a702be00ec02181a702be344c089c6031a1d010e67a8347066a085c4e6403b834e057c67a8d13044e30541a1833d068e0cd416282c10bb200ec39984ab0962085c10681a912be15341a181ab033a15441a3858b16e2044c20382490b122dca01dc1a702be344c2eb85d9007633e419e8b4f19ea0d1c19a82170085092624886d8813f180c2dd403b834e057c689809f059207c435e8f4f1a1e1ce41238343034e0cd40d48cf5051e0a0c4b78a93172a09245078aeb0a220c4417284ed007505de03083d1075d027e0d3815f1a260b24123822706860cf40d481f50452222c1d98535189e0f441ec8cff19fa12b465385a505d205dc346865503fa06b4130827312c60934079809e8b4b069c0af8ca7048e344c1a1833d1442174c50f88e519e209cc1308a028a6b069c0af888b045207d460a819d035201ac0fc81fb00da33c43ec891f144226fc28e83110ba6287c5a58cff0a6a2a642d28a0303860a7c0098337184e40940618198911707d40d581a70136313c038868580da286229ac335067a0d0c1a387330a9a069c2a383d10796313c67e806d08ba329c21f8a1a844f0cf42a381a702be344c0d5889511c623e42a68343068e0cd4113853519f22d3c12d8733001a12dc6538cff075e26342b48cfd08ba10fc45b45358356069c0af81a9059221c444585351199089e19e81a702be344c0d5889511c606a4113868519f20b24438888b1522237a342c25f067a151c0d3815f1a2606ac44a88e3068a23e41a18347066a2d3c13887330d0a33c244ac1a702be344c0d5833d0352225443e88e11216175448488d5044e2a4447f48d5835206ac43e81a7112a057c29a88d491f307d40d3815f1a260d0c0d5833d068e0cd447188f919e207e4627809b07a233fc25b8733194e2d3c67c8273059209844664b4f81da1c04113843491f30cf42a381a702be344c0d588e3068a07d44728c4f169e23e403980c50bb2222a47cc8dd0bb223e25a7c1a702be2d2c67f83cb034e057c67e8ca70356238c2a6854703522d3c22e85a50e0233e41648871111603c44664b4f869e069c0af834303560cf41a3833515321ccc21f88df0bb2240a54cc435000e039c07681bf199e33e40e78a9919e92d2e0d3815f06860cf42a88547068e0cd41cc84b707b61ccc00d8455085e244e1ba836a91cb0cf40d3815f1a260d0c0d58347066a026c05e801707a2089c04a8cff001a12dc21a873291c7238c2eb85d311c9238e47185d912252bfe0308065189e030c63d4afd841a33d2573c2090169243e1f0890e95970d0c19e827692f325e42eb85d5159525e64bc8a9e831f08240d583dd031d2b0605d8c7a952303cc653418f8176063a29ac0f1194d0b9e01380b4831f029c63d412d831e101c118833f065a05b40b882e7206202740c2812c831f08c40c740858462124415382ed010a063e0c7818d03120cb417390311581021617684f9080e08c424882a7067e14d40c581871e4202740b480848bff40c4173848f0bfd29a62a682a3053e29a454885a3150117ce2a683430f1a153c2c6859f0be52b1e29f83350b912b0e1a38335042d17ce2f98ac88bff00bc202813102d20352238c5ff0c9e11c2560c09d02d204b2526ca4d027e2b1a49cc1a7035224e409f89289223069c2ec85d512d91d261068748879b0f3400c8911075e0d341b44ab784ba096c18d8a8b85520a52531c353069e375a527c353069e3b8a4f2c2b31383127c09d49b3842216024c9c2b50b46153a22cc23d01c1115e22b845905c126361e583ae930304d424c849f085d1b7e36f81f292cb0ebc20483b0929317e42f5426d868a0bd413687009243183434e48f3881a162a478c35111db0f847a048cf84e216b229dc5390a760e5c1bf47bb8812154c21b8ab708691b9e226836a8d1710fc792468780223c8a334ca6f0a420eba321c3531ef918e60748ff48c43001c04b45c78356069c00b80968b53069c0d4894f01e62792299c343066a06a4014828f022914b613881c0887b0164029801303c110ee0d48ba71582) (ReplayFast.packedGroup 6 0x19c47c475f80ce1d7a178c2f105ad29362fc85e4949717e42d349d38502274a519c33305ad28862d685a704be16f412590210b71242e2fc85708d9708340e4855b0b0107b6485825f049a1b243658f051e3207b40e4490b8382070c0e781f5053a0722041cf4f0106093448585dc83730a140dc45db8c06176a50fc2710385037e12080de9433149c1a445978bde16fc2cb4a178bf225264a485e7159a283e199837293e3180c32e49ef83f216a62d48b1493a702f4042825f039e3d8249cc5f912722522345c43f075a0ec41d984a90d1527362fc85ac939306141098a7693270a0c7b8468f9e5a3dc2345c68f0d15260e270803a92f30a041068f2e92df06140a644cb87ce0fac17083cf09960eba4b6c3b703f2170a313c2810592189a4b1c5ef0ae10efe19a8547067a0b6c1df48e3830a238c7ab496187661a424afc38109451bee10686fb0ee924e62f28317862e1722498c5ad0b4e244615a8a82921717bc12f85ac92130b1c140820d1e111a5e21f81790d2e1ba22aac34f0aa923fe1408f5091fb048c07d43e987de0fa417046558caa0d7247cc4dd075d239610488c6808f011c3a648e38c3a0532470c319042923561408f708c4f083431347bb91aa03b43dd48d59ce6039c766471983a61c62466c2650ae5232e07580e31cf5226632b8606912b3bcc0758ea486ab10fc1aa4705888a3e220d9c70503a61a9434d81b2911707e47f246c78e261b1a3abc05300ae05c612081708d6b19f43c641db83b61ad43ab43cd879a3d8c38247df9d7e0a0473d47d984163fa23bdc77b03651eee0728e7a8ebf13741d841b384c206ca399cea1058e3b4a382c1d30e091cbe16381f08e0b0a040e5469f80a601441c081cf0d3d1b9613280fa8db3367c46446c5893204d2346c4b91ef917de2fb88c8821f160408788ca8cd3074c0eb8dd08cab1cbc372464380021c5420f463f8926117204cc23f048a02622ffc3b1075a147c27e84e2812b069c0d580948bef192435045f386260b7a2ecc2f31fc1174e1c088988b4b178417a83448b470ec44b28ab48b432ddc543810312c1167e5be8a890206258a2b9cf55049914d629a8a8f020225a22b2ce0f058e38322b1c2ad026d14d60838105126114ae219852b086d14be11b80de8a5713ec23244f7863a14f2102c20504020b7a231c0ed04b1118627d8503075d112e0e98163850e072c043816288030d3c00043e38f760ec21e6c26313e10f06231854108c10efe271803a865b0e04196435b841a1d7a124c1a304910d561a98420865b0d3c7b44325833e27220bdc05f02f50c8e03083cc861306945a042e5871a2b8209cc30902710b8e1a78ffe83cb0f2c33440d78022035a0f1c1e50682078a0b9c06502e5064e28f81928587008c2b941e989f207a214fc49d13250106014804082eb01940ba4229892e1c120fec41b14b506b60768432832b0aec4e9418b862e2caa046c507011905e61c1835a82e3103c06e416f88aa05ae2198143800e0daa096c4410c85043e1a586a881a313fc1a2409d848623ca042c017040606fa021c343068e079a01dc03b008602140a18145034e1f3c7944085808600ec04281410fda3ca2042c1a70fb23ca2021c1a700861f7c79440438076010c04e80d105860212068c1ab0076010c09f88a3034e185c30987331592158c2b28aaf013601bc607409d835600ec021813f114608c41138732810b00ec021813f05c624e40ce81a7067a151c042852f0916124455d85d3158e29a40ca831f0be61744488859f0689021601d80431272021415386d90ba502160d5803b008604fc45182e3127215340ce81a70aa23c3419690310bfe2aa4087809d01a20cfc27b816d09e628cc09880851575034601d8043027e2aa401d8043027e0f8c1b88ab2813b067402182e31e1a043c18f878d089618ec0d5803b027e228c29f81a7066a0274068852b00da01bc50b8a330ad217642fa85d10a7a25e2087c1ab0076010c09f88a305c6069c200840714661ccc2b185670bb2285c0368a74813b112c19f863b02e20342021c1a913061b642e984910c2a010c0b581ab11c22a7c01d819d044e2f041188407025a062c0c3830d06122d0c59e85a5005600b459f8af88087010c0b581ab11c206a44c18a9f007606740d38329054e0a7c2e98b7f158e065428e809d0b42168c2ec8bbf09f2122c07985f7021e1e2c036806f0e0e2c6c51984070ace2f0204ec1a913060a9c2e9829b0b4a15343824043867a151c2c68043178a14d41a2408580563f02021c09d0ba6163c5df859116fe06a44c182a7010a06ac4708043163601b4114858d02d600ec2a68343067a151c13e8465035a0d7c0fe8bb50bfe1b1204ec58d0a9a0d0c2a740858b1a15341a18bb9013a06ac470840100862c6c03682290b1a15341a1833d0a8e16442c78b7f177e09f423281ad06aa0f02021c58d0086176404282271781021630981ab11c206a44c18a9f007615341a1819d010a02762a785d2808705ac0d588e10352260c19e85470aca15a41a28bc1177208c4203806f09ee0274346817901e62efc02180f116fd010e2a3854d08be06ac47081a913060d0c19e827d04ee06dc57c85ed0caa03b401680430ba62adc07f8b42813b06ac47084070a7e154431d8657013a0efc05083e107320fc45dd416b80760c8c19282e902de)) (q (ReplayFast.packedGroup 6 0xcc07d47ff9a6e06a40d58689186a0d0c1a38ab51b16075437b87ff1e592b6e12f82610382347a568c007000a14fc0d385470076056c27048b5869e0d446af45b1835616c445a8ad100e6226c05488b095a306ac0d388870152220245ac1a700e2029403789ba8b63223c03785b0911f06ac0d388b500e6223a553caa7172e040c54a4aa7820a04045534ac98a7e069c2a3829d02f2137c07489f980c605724e2cc33024632ea487c90f19bd260e63c8983183925de4bd89770b5e25fa4c1c66f18e925e614082871aad256e2df8742925f0b5426d803a918702bc69947759e0e3dc2395c29d0b8605e238cc4a914a91b46071815c8d9700cc018886c8d3f0414083892e8b63069c4fc80a3138915a6010805285cf039c2d8429d8a7e0cf42a38335053906d659888bd014a29da0bcc53f067a151c19a82d909be00ea088c1f5022206d40bc8af908520b9c031800d0a661b2a173c347066a085c0d5869f0a660b9c36544298a7e0cf42a38335130505e60da8111068e0cd410b81ab008205e42e182e7054905e602083350a7e17240da8111068e085c21481f5068606ac19e854703520014004800d0d96018c05d82d707ba0dc41bc803b00a610cc25484e503ce10e42f381c10bf215a412f83690da21c646a08d3d1a6205e469c4719841a07bc35c86bf1e0a3cf443183a103aa35f2365cc8b1902321463c835112f11a7e1a38335042e06ac00580b50eea32022e1c1a7067a0cd407589e715a10a966408c8518f6242463c429d85ba139401d41b58d3e10a40fa8111053a0a9400681b500c606ac1a38335042e02ec19e85b707ba00141a181a906e20de44798a8b052a014c11282bd05ba178423184a90ad609c41d981f10b861ae46be8d83186634cc6c08f050c1a18ac2df81d50d96158234fc1f5054a06d403181ab068e0cd410b80bb07ba14fc2a384e100760af457c81f10d7e3cf43ba8d330d3e0e822ccc343067a0d1c19a8ceb0e8e166467345b783520de408b41b583ea04440da42a583ea044414e8347066a085c0d580b503690a7601381b5991632041a887748227003429f854700be06d2088c551068e044c2c581108227084429f855101420fc41a38335042e07d40d48029008216c408a853304fe16dc12d82bd0c96044c15282d5053a3dc46998d37096e3512152c211054a1a7e6998d37097233d2325c53f0a8e138416a84de8b6f09fc10881f503de1ae435f8f051e7a09447b8803b1a6612a457445b18a7e0cf42a3833501ca038c4c14111866a14fc2e482110aa202841f88347042e10a40fa854d068606ac0d381a9052a04444ad88c313f229ec5af8b310202337c4878ceb19aa0ecc03785b10506312c5ad8cd9019a1cac2a7437786860cd40d4837506ee045c08c80e5051d10a60fa853f068606ac0d3833d0aa20d1c19a81a9040e2b04066801d003201e404b800900ba0b042db81df06ea0dc408b858b0b9210a4108854d06861624088862116b22b6c5ad8559187104461a18335052a06ac1f081111b062d1459c4621835606a44ad88c3005a2b6a2dbc39100f103360d581a7001a188200ec64b15820d1c19e820703ea0d0c0d581a70352007404b800900ba0334028c1e100a103362a68551072e0b0429f855107e210a406685b707062b222dbc34f0eea34e2089c1ab0b6e044a214c69f18fd06d62708ab680b70f74104805a803b0d1c19e82070022192c1a7806b03ea15342a88397003a06d41c18c290e3230aa0dac1f51a4206d466081f504be09846a7825b057a10a20dac1b515fb2d1c35049b5936a014a325cac1068e0cf410381f515fa01746448d5f06a2192c6984afd8356069c04b80031abe0d440d58347066a34c43258217016a322257cc35306a235e2560ca3703ea0ecc19e8347040e0f646af8351000218bc37f86bf1581260e16b89828e0b0d3c3824aeb8102033a570cc5b1896313c16388e295930d3c3ba8c2a958f00cc43c4ac586b630aa34bcc1d18ea324c34b8c8e819b06ac066409184060242298c03b0a9a14fc19e8551066a14c2368cc2b184a309c4848c2c8a630b6416e80e902f5033653c80cd117e02a444e40cd835614c2048c0910da20ecc1e880cc95830e7c0f88abb89520af401d490f921e31e255bc54d0a7e0cf42a88335007605ec16b46d183ea0ecc04081f1057a1c8401d469f983a320410686d10dad03361a781f51a3a033434f801f1a66192c645469f835606a434f475b85ae00ea2e2c1ab0352008434f40cd9866347469980cd070635f2145c28b0b8905e60bc875b0d851da600f8768956b0e440f34ab380ca02fa1b9c5c906e6149c11242b38566118a557c499093e10ca070c24101c12aa6249850505c12a8602f806109c91e0617d83448e9f09443a7446980420452069c48d0062157423480d28983177c31984c08beb187c3c085f485f30be40c14a9f88a610d2397c30d033117ce15485f284330b1c10c872e8b430d4c31745358a6a168254cc4fb0a460b82549c01b03812a46076843495171c8c5458700951f0c6411c82de951312842a245ad8b5a169c25082b50b112a1e014847502760452541c56f0ad60bfc282834494eb115421943e387c60eba534c4fb0926147c17043599f8a0d62265c0670995296e1a8800094ab0d4c7fb43258c220c9206bc01f01ad1a2600a868891f3) (ReplayFast.packedGroup 6 0x704173818f004a045413f804500760af41bb820903d63c2461541eb8382230c1bb8209037a06a40e082e7031e009408a827f008a00ec15e81eb1a3a0d4478d41eb83f2074439881ea86ef06a40e082e7031e009408a81bd0222011401d81ab016a018c1bb8251083d10fe0e88776883f06ac05d83dd068e0d0c0ef841f06b6345a20fc03b057a07e420f843f18660d447a4443f8356069c0d481d115be22140168918883f00ec15e81ab034e2b5452e89cf114e01bc0a0866b19fd063e0de804500760af420f8351031e31fc0fc8f48831f0d1c0de8343031e077c19a8215083e0704088804500760af40d5843f1a2e30a410580c30c3222a221fc1ab034e07e40f886b70d3610fc615820b116229b44f1806f0db910fe0fc81ab0caa1acc1058d38831f063c0d581a90d11107e0de81c1191634740fc8d330416231c6be418f80d606f40e08111008a00ec15e81ab0aa2151c1a3833507b608540c7841f0b620f74299843f1a6630cc2348d1c887f0edc21f4533835634c46178d1b08d3082c32a443f835610fc68b8c290416030c460443f83f219aa20fc3470686077c2a3855100d60f6c0888c1d18fe32046458c8903f207441db8ad2831f0d1c19a82150a8e15440e0806b07b606f408882e7008a00ec15e81ab034e107c63f8c8b191207e44b683b70b8a22cc58889b70cd600140ae818e883f07041a38335042a151c2a8806b07b6044429f83f10b6106f60e0811105ce011401d81a9037a11a400987710a6506f60e082e7008a069c20f815d0379107e0e0811105ce011401d81a9000a00241bb8771022906f60e0811106860d1c20f81e70379107e19e804500760cd416b81c105ce0d0c0d48251150e04621bbc1c105ce14ca0e0c0290b820394022803b0352045412885b7000a01841bb841f03820d1c19e8207075610f6479856e88432b64454802f128107061a1834703ce070220fc0450b6e0ddc1d585c103520394002811706de15a21bbc41f06ee108220fc3430b820d1c02280e50352045c01d81150b6e01841288005066a079c1d28467083e085402081c1079610fc21e8ac503561864310820b1152029452f46218356188445780a314c918660e88a048b6f01142e080e50b6e0ec22e0c0450076069c19e833505ae235c368441f83560d1c19a8afe808b06ac1a38335083e2bfc020804501ca06a42e084670052045a2e0c347066a08542a683430356069c19e85470352170430c86890026004422e8207087e1c646478735197a347c10581f91626253407989e2887f0d1c19e82070a8e153422e83430356069c19a8d3718ae34c47df8d17087e07e434889eb00de22da30cc5c10a9a107c25481ab034e151c32184b3002e117430c83470686077c19a82150d621c6465e8d1f03a2192c1058c8e8c97069c0d48add128203cc4e846438c86192c358c7191869192e02285c1068e0cd410a864a8cab030c0fc88b08c9706a40728003022a09fc1a181ab067a0d1c19a8719191e1cd410580c3039a1e6c79646438952186652a8d36836b06ac0da45c1808a107c072861900c2170230cc347066a085425486190c5329546474619883e0cf41a3804501ca0d0c0d581a7066a00a431483770ad21c6439a8c351a06084465e80c302d2221a2e0c029001d16c60d581a70b62170430c8b1100da27da30cc0a3014e2ab220fc04501ca12a429f81a70a8e0d1c19a81a90222010427084df15f2192c31c8ffd15a20024031805f04fe045c10a84670c321ac421c8643083d18d625486348c8710e425486430caa323a20fc347066a085469b8c8118ae107c3878f8b0c691ac625487751a6e315c35883b3076e0db46984775868e0cd410a84a90caa323c62186b107660edc1b68c888cab12a47b886ad1e7a3dfc1cf83a107ba16c42128c628c6b0e7c1d083dd0b6118666bc8d33191618d47b844ad8eea3e92022c0fb008a038c2e18d4b06a2044425484ad1e6d170e26c84dd077d10a625481ab034e0cf419a805f02b6170c16c8d4d09ba32cc0888d4b087e026c1d98654808b12a407d81ab034e01046a6842906a6186403084b31a9202440228467196610fc32140918356069c04a8091012d186607d861914a328dc6a4461981f6316c67c80411a9a0d4c29f854709c610a425481ab035229440ba8689190a30b40618f150c3201d40b48cb294a307d40fc8d1900360f2c0e186990ae2097c21c85ef0bf229446a94b3f8582028c4f14b3d99662cc631886811e292cae19e833509ae00ec16b88d70b852c6e1e8809a81f7010407d4b1580c6170a2b4c1ab035215a257fc06502c3085c0b04a598222026a46bc33d066a29623a4c3cb06d107260558fb3039115ce15e85728d2f0d0c0d38347035207440ef811c887b1a5c6444421868606ac1a381a9004210f207dc0fb11ae038c1238343066a06a4147811906a6119c003874906ea0dac21c84208e9328dc6b88cfd0e9234c256dc4a902b9282665b82611a3525ae67e84b91abd235e1238532911312a47be47ff8356069c061816911110efe1df81a7067a0cd40bc82d90dfb019c0ad43bf8a7e0efa32cca0901e625aa07dc24706860cd42998d37000e038c51b8d03197a358c6c8828f05061ffc69b8283035206ac3448c3506d610e407d81cf03961aac7a786fc81f7235c56d824b0d921b3c78286590396))))) (q (q (q (ReplayFast.packedGroup 6 0x328a05ec1a7087d025e01080c3184a06ac0d486890042030c6128ca3034e33741a78445012e0004374835d00de01c44f540978042328c222834f0b1a0d0c021833d04fa06ac0d481b70ba60162021c58d004215340d38547068e0cd402180fd012e31e409680bd1896119407b806f138e028c10a89fa81ef00842a68547194611940f540bd808604b405e83b3004233740d581a700c2026c65180f703ea334c57e8fe4817b0ecc0108cdd0356069c66f83b71896026c06680bd003904b607e8021008633741ae86e90042010c2008cdc8253069c0d48b83146203c44ca40978042010c66e80970e0a328a04bc0210b1a010c66e80fd012e328c2a6854708ca07ac0d3833d066a0ecc1db806f19be281c0328265075e3364254812d19c20a2c39b82dd0e0103f6010804319ba111465140978042010c66e8c4b00ba328c07b8cd304ce05d404b40f7802e024204bc0210b1a010c651854d0a8e119466e844503d601740d581a70352259c08880910136005c00883b319a6309401682e2808700840d581a7025231e40218c4b0966006402e80f7012e2b0404a404380d600840948c79008610e40de8ce1194607840ec803b0e0212a4215811d199e107c07e411d834e04720ecc021194601ac0948c79038e0c0c13681d88607008403581e1194604a463c81c7008610e4165c5d7199d0a5e01081a700761c0450184d719b20b2c677428b81d613641bb41e1804204a463c81bd19c2328c19e833504ca099c66c8cd30e0209b400d81c305ba044426b83cb1509071e0108351025705d466f4129804206f46708ca30356069c0d4812904ca099c66c8cd30e02118c549801b038603dc15e827f039e07d4625826d199e05a403a81e10f2901d60b480210c5e3e1404986ad1ea601d405181c719a904a602184390042328c0d3812919b204ac625826d199e3d9c0b4861b0fae3d5a136c021189606f46708701057a328c1368cd30036070c08884d900ce2632136c88b03f20a5a095c02101ee334c01081a7035612cc66f83510cfe07d41ec809a825300840d581a9079a008465181bd19c206ac0948c4b01861ffc3ce8ccf0c5e1b3c12682bd0076136c1648cee82530084651802b008610e40de8ce10356069c2598cdf06a23e14360862f0e261a6c30486cf0dca0934094812b057a0c0c01d842701ee334c464859b0192075c016828b0b66234a07bc019034e06ac25981110385010e01081bd19c2328c2c6854d0686010c07b8cd904ca09b47c286090a9e12442f7859881ef16340d3870108c606b4548822908d212442c980f70b2a295a248c1a703521b342c7865888d30cf42a385e10689107e0108cd9162a0b1c667426d834e06a43eb80f30f6d07660108468808700840de8ce1083e31e41368827008633642b98a8d034e281c0108b7b027e333c075811d80c6056a021c0211946069c13681a912ce2a3420f81eb037a33842c6870108c606b45488af104522e245c2851d06220a9c248819b0d2a0764097802b005a010c08e426d804206f46708ca30b1a069c2a381a904ca099c66c8cd30e02118c0d68a91045209b429980f1134216444d14533947a164451f426d8bc209b220fc021194606f4670841f19be0d442998569895223c2299c02100762a44234c2bd119a336220fc0210356069c259841f189510fe26c806702b9107e01081a90356328c0f581e181860f320dec021194616342a681ab0a8e06a420e844108be06f40f581e1079b1a246124355870217320f0c441004206ac0d380c3189612cc00c81e1199e0b9e0888fd283d706ac0d381a911a222440788878837b0084651844106a6069c63c81bd19b207ac66780e900c622240ae41eb82ea07861a980210d1a337a0dec021037a328a0e0c4b3022106f6132844106a63dec1a98f25095215cc01d419792f6040c5d4418f8042320463c8c93190a325c1e68c7e82c3008467e8c8911c6337207dc1ab035201640108343067a0d1c19a8c2519aa1d1c6258c7901f6075406188ac822b06ac0d48c2f191235a46988c5d196e030c0ea812310d103ee0108343067a0d1c19a8c250e8e0e0c66e4051868606ac1a381a903ce0784011801300a5012662380c318e90116001836a808306ac0d38011012d008607d804503820b9c0288021156e316a010c1c105ce011401d82bd03520084004811504fe012402e80411a6612b464540418356069c0e081110092026c1d980210aa214fc022854d05ce05ec0d48009022e119c0b08cf5008219e469b41618356069c0e081110092026c1d9802100ba154429f80450a9a0b9c0bd803b0352002408b8467057a01041a8863718f619e464740498042070417381a90012045413f805118ae31841a880490d1e310a024c051004207041738045035200240208c61022e119c1bb8048804300840e081a705ce01140ae8051037a04440d581a9008200a40078af9032e045c13f846703d6063c62b8d370032026c1d9816083d706ac0d38c611af2006404d8d5f12c232ea0c7c1ab034e012400c809b0766058461a843f1a3d058633c8cfd0d22329a024cc4f18c612e452a402183820b9c028834303560cf41a383350352008408b846700821a24024801118be311c1aa8c6280a306ac1a38335031e05840c781eb035200940de834303560d1c002805086ef069c4fc41eb8352) (q (ReplayFast.packedGroup 6 0xd3c1668b3c80a30074040805119fa0d3c47f8cf480a3020401d84a900a235d4041809712c6177204bc77d0efe19847cc814b03e201cc419862e810707d406786bf196e1984318405180760d3c02881f515d6025a028c34f010200ec25485710bde025c2ee8b470ef9010e006872b067a0cd416c803b085603ac066800b000e12a401081ab075a01440218c5b189e31c4163808315c21af46218ae703e5010e003800b019a003439583ad00a20cf419a82d9007610b4075801d034e06a405e8cb31ab633e40b482cd008502f601d842b01d612a41a38081012e020c35e81f103ea10f204bc0810952344c5988ccc81030b1c1648d1280eb06ac0d388df00de286a028c01d035606a41a7817506e2014402981148087247c4df810314390076010801d146e3372020c0831ead007600e800701020ecc010804319ce14fc19e8547066a1bd402080e904560074003808107660da400681c7012d0106010804319ce02041d9801d000e1bd4670836d08720cf419a80ef00823c94254803b05b223e4088890a808300840218ce701020ecc00e80070dea33841a98f7a803b00840218ce7003a010404083b30356069c088809b1896242c03a81f919a61a64349827108aa05e203ac0210086339c04083b3003a01040888cdf0356069c04d8c4b121633bc29f854700ea00141b6845519c2137c25b84aa80eb0104010804319ce02041d9801d0222337c0d3890b053a33bc03a8c79017a057435f84a91e7a2ba200ec0210082337c04083b30356069c66e83b71896026c101801c80eb0104010804319ce02041d981ab0222242c14e8ac900c61154377836d06ce000c1b780b6808300840db8021008203ec09581c119c203dc00d804319ce09c40e181f504b209fc12d82bd0a5a073c0648ca308720d4c62581a71eae01d43888ccf1e4a019c56d40f783d600840208c4b067a0d1c66981e101ee081c0fc826c81ef008404083b311f2333c09580fb008203246518439038233841a98c4b150a12a4598867b01ed09b60d581a7110a26ec0108b3f18f1078607d81c1004214fc19e8547066a33bc0f0822b89c60b7401d41e18042010407d81c119c2032421c8c4b034e019c0ae84a91e4a07e40f041eb81f6008402080c9194610e40e08ce1189602041d981a700e605a4667806711f2057467784a91e4a07867f980bc819300846258081076606ac19e834703521a641b68015194603240378073040e21ac07988b6819300846698c4b0686069c19e8347040e33540ef81f90192273a0e3c08107660dc41d641c18042010c673808107661154377837506cd04ae07d80210082312c04083b30086339c1a1833d066a3364095845501221cdc6518699199e0b6c669827302d2098414b412b804203ec67083531eae1c4404083b3025610e479284a90076235c1d7412b8042336404083b306860cf434c836d19a600546518273184a098434b8cd481f70084095806518f200140208c4b01020ecc19e8347058203ec2d88207004233741a786fb19a903ee0958065008203ea095c021025606de0ba8c788257028404083b3004201046258cdd036e03ee1b880fa808302041d980210356069c03085c70082026c2598cd3184a07d466e834f0c5e1a8436b8cd4817b00840d381f1019e0af40ad8cce812303ac05e4081804204ac63c8211004204ac63c80811896024466f81ab068e0cd40d481c107961a2461280c3043623020e0c0210102312c09581c10c5e1afc66e81c70a9a15441cb80fb80a203ea0e3c1ab0352008c0e3832d00a5071e01080811896004c66981f903dd07060108c7903560d1c19a81a9069e33743448c25043a06f6061879a82570084048812a810300840488cdf034e06ac259817518f2337410881bd03ea02020dec1a703562c6a040c08103dd025e0888021012d03f60d5805d016e000c04a40af87ba2de2048c02101220e6408880978086339c2fc82270ad902461cc81110042010c67381a7067a0cd414e8721007614c416c8c4b01d20574002809107320a74390833d066a00ec16c80e900420ddc487409183f2287c66940438042025c625858d008603f40488061015e337a07ec343067a08aa048c0210356069c04880950382337204bc021012e31e40ba802119461634035854d0356069c2a8854719be03f466e846507b611141db88f7146201b40888b2081fb008466f80fd199e16341a18043067a09dc04b8c79038e097c0de84a909723384548843901ed06f601080fd0b1a0d0c021833d04fa025c63c802119be071c12f81bc83b3006c08881be837b000437f80f70f0a0e7a07ec58d0686010c19e827d00360084651809718f2071c07e81bf0c4a073c66a8f0510c506de01083b7075a337a04bc0970086163401083430356069c19e827d194606dc21c8441088a338466e81d90d32333c1d981690f2a1d1403b41b78b1a010c0db80970142097c2a681ab0a8e0d1c19a81bd03b2117c45080a9043623120ecc58d067a010c1a1827701da06dc01080bd07c2337a0dec021194606ac0d38ccf01ee05a43ca41b7812e008405081ab068e0cd466a821d04261e6c24280aa825b069c03385c302b903f62c6833d00860d0c13b8021034e03a408880bd00ce33840ae83530882222204bc021018630942c6854d0356151c0d480970d12119207bc0210596) (ReplayFast.packedGroup 6 0x25c26b803a828f024c6b18091067a0cd43fa84d7012e0b743f64129803a151c2a8804100d60f6c0488cfd02ea32240c281a7025204ae0a387ce8253151c2a8804100d60f6c04880cd99fa05d40404093803a29542358d7081030204644405b94fe04044ae4041803a010451b805b11f233f40948c89012631740308aa3075a358c1ee83530912082c6984093803a28dc020805b11f233f40948c89030a04ac254803b057a033465b8d6302d20d4c049412b803a28dc020805b11f233f40948c89030a04ac1a987f509ae358a095ca3702523224020805b11f2020467e412982ea016a07bc1751911026e062819900de017e039886a80b704ac29f854700be016c27080ed095228dc0d581a7008205e464481110136317400e8cfd02b6061c0c48d5f116a305c09480010c5e0af415f813f0dfe1afc12e8199073e0e8408183b507720f7405d890b041207bc0fb80710492224c114889680b704ac51b804102f232240888d5f00be22d42a6854701ee25ac02d8d62833306ac0d381a9018a2464038886481ef03dc01d4179946e017c67e801d030a04440ad4081828e02020adca370356069c04d80af18b9017e020812b146e357c45a81a70c720b5402f8063022200ec62e8c8900021bfc0a4c2c10c6904ae088812a828f05a465b4081803a3d5c30e8080825728dc0958c5d028e0524020815b121635b20adca371a9215342a3858d02b632dc23282650b51056e2c68aca829328dc0208343067a07e468d890b11b5051e51b812b18ba3524020854d06860cf42a38111028e346c65b82731412242c23289ee828f28dc6a48041003a0d0c0d5833d0352004c6178cb7024603144858d6d04ee09944a7807110dd04ae0d581a714b103360208b2b09ae08941bc83aa815f02bc06640c5834e06a4062892281ef0af409440c5835606a44a8806d10e902060c2814715760202057c1ab034e02bc4e1806d113d02be0d581a700e601c4440405b9522242c232404180b6031402080af116a0a746af80e901ee32241bb84a9025306ac0008f1b0dfe08241d083dd017503ee2358a5481ef02bc45a80c5019d03360d581a714e226ec037889a817b02a478d40af80b6031400e833d066a05d464480af06a6358c04882dd19fa06143f640af80b603140ba80cf1911016e06280410356016c07d829d019a02bc6458063004e02d410480bc815f0a74088834f076e3d2407b80af022903de1db80e9027a0d3c0d583dd02520ddc05d84a904123e4c07b41299e36304400e81ab033a06a40fb81fb18ea04ac03688750252227a095c01d033a069c0d489c3124604a6186851b0332049433241158356069c47a8b1f00da28ba07dc0c5017a05d4108820d190102f61a78f1a80b7031402080cd017a310c0d58175004e0a7463080e900c60ddc05b80b50952016a05ec1ab034e02f2066c0c5069e033a064c1ab035202a40538866818b010400e854d0a7e06ac2a381a9057a00ec02180ed0e021c8c13f80cd000a002455080c90122047445a8115025203146298271188e14ac6358467088a000433786e9136a3062062c041057a00ec02187230a7e151c0668aa101da0324048811d095204540948111116a03ec45a82bd00861c0412f872301da15340d581a71b0e34741388cbb0a5636045398705088a0004062875d0baa1672094c111116a0d1c62e8c891abe000437f88e10c69045602082bd0076010c07680cd0192024408e88b5012214fc2a38aa10952045463088ed1885045607681f90d5d03de1db839e819b0af40d38041008603b40ad80c9946e025e67e82cd1ae9020e0c286030ff502060c2814880eb33d41668d44808700ec29f81a70a8e138c26f80e90df901061a1833d066a0b64020807504ee010c0418a37034e35b467e8cb704ca02040b48a028107010c04b829c80a300845708c42808701042a6854708ca0cf41a1827700ea010c1df833505b200ec29f81a702b604b458a8aa101ee311c6358c5d00a231c203acd490082354c021833d066a0b6401d854d0686151c13b8465196611140948075025a10a46a583b718b501d6020854d0a8e119419e834304ee32cc6a48d53088a04a46ad833505b233e404182cd00e9010e020833d066a0b6401d8343000e033402180eb085a10ac13b80c9022a354c6ad8c5b19f232cc22282cd00ea2eda08ac01d0352020408a859f198a329c666826315d61a8c6554115807612a400e81a90102167c13282611a1631ac69286310cc21a9a064c33d0686010c13b833505b200ec21680eb003a06a46a48d6d196e0204132859e80870cf419a82d90a9a0d0c2a3845b14a209dc51b8d6d1aea358c65b82c90882010a028c2c9088a010e1328b7a80830cf419a82d9008629442a3854d08ba00ec2548a371aea358c16483530081010e19e833505b200ec254853f034e151c021805102b604b458a8aa1116a032407b8d4901f6352a07bc111116a00ec25480f71aea361c07dc3b71e6d03de45a81ab034e0b2407b8c8919160edc58c868511b903de16480cf8c5e1afc18240c9867a0cd416c803b18c215a46214051853a014404bc0830356069c0408097189e33f405ec09b069e3d2a04bc1ab034e28dc62e80610136171c0fa8a090431020e0d581a71a92356c62d8cf9013607d45754051867a0cd416c803b095201446a48d5b19f2))) (q (q (ReplayFast.packedGroup 6 0x69c028815f057a14fc2a88af9017a0fc402d4073804212a401d81a9008206ac3448049188630740408073191d00ee028806711f200ea040c3530c5e1b3c35f8c11034e0144254815f057a04f40ce8c8b022212dc25780af193e3c6c0f882d504460c3439781fb190a409419b824d0532093a039c051003a06ac0d48091022231d4091809a8093014403181ab034e01240ae800b158602d202dc1a7022a223c038806f13d101262548020807701440d3833d066a03340af402180760082021c4b300320b9a01dc46700b500de1b88368804301440108091008206ac00e81a90d1200ec02480370246020201dc051012201040d381ab09660d0c19e8347066a295439a403780a202440ba8629018600ec0d581a900a2024443e84dd006e01440488043057a069c0d481ab10ca1e4c0208f4b10d601cc1e58874807701040d381ab096605d40d4868900a2024400e824714aa04b40248c8f18c632f4061812310fa13740ab8d95059221c201bca551a99008601b80510356069c010806313ce2be400086ff004e02dc1ee8a55074235e2010c037004200ec040ca55197900ee028801d09b624bc65d803b19660d4466482bd0df10086088803700a201040d581a900420d4457c868901d6136c07e4021806e0204020801d004206ac0d48689012a260c6428285193502560d4804103561a24088805101ee0af401d80cb09b60064089809481ef000437f80510356042407584db01fa03dc1d08f1b014e228a07ec01d138a03f2084c01d0c4a19b40248123021203dc52a8d7881ef000437f80bd0741032e00086ff0222014401d84db14aa35e40a48c628103007401b8051008206ac0d4892f1ffa09fc33786890093295461a4037819606a402081ab0d12014407b80eb003a153429f8343067a15441a38335022200dc6108081007605ec16c8c470092228c45c887d020207e446c87731959020601b8cbb18ea04441a383350102311c10a83511e2e18d2040c0410a7e151c08e4037822206a402081ab0d12014407b80eb003a14fc2a380811916271407e803718c2047600c8aa1012900de0d4804103561a24619801d138a0084061879310f621ac312819303f2182c68e8355006d03f6028854d0a7e06ac0d38551035205ec494887d12aa01b46304081803a0d4400086ff01fa19bc00e88f10102320207ec1a9008206ac3448ae91839032e0288041003a06ac0d4806301961a2401389c5058a02da065c05101ee03ac08e837700c60284020813d0a9a0d0c0d5819d034e0cf42a381a9004e02dc05a818b01fa29d4493893710f626bc1a2854f1fce2b3c3088311019626b44d5801b13524094176827d046225a4150833681fb014403181ab004e0de405b40f78a7e151c26f803b00a20074010854d0a7e0d0c0d581a70aa20cd40d4847d120a269c55f8a4302022e94148825704a205ec5c5811101e22c940368c46812726f450a407595e6135c00683b080a3014419e812b066a0b5c01d8347008201d400d834304e6000c0028021052200742a6853f0356162402d821708fa064c1bc80b509ae16ac07b8093031e25e44e44051867a04ac19a82d7007612a4028829c80eb04ac19e83350eb60104010805b0326244a02dc347068606a402081ab0d12079c02d4051808204ac29f83350a7a05d40d381ab096600841a1829103521a2400e8347043603f403a820b12f2203c45e8b3900a2030c32d412b808204ac00d8343035206ac344834703ce06fc0888041035604ac1a181a90d120d1c0f3805b07960dd43b2412b8a7e00842a6812b08fa06a402081ab0d120d0c1a381df00b70d0c19a8021052a14fc1a385c9042e089c0a3815b02c215dc02d415b866a14fc2e4801d02b60c842bb8b3482b70cd429f85c902b629dc2bb8a9c82b715341a18589003a06a4081819712ee25142ac8d98828f00740d4815b0f0610ea02dc01d0352051c02d4161803a06a41908107020a24fa0adc01d035210ec08381051275051e00e81a90d3d04ae0958021067a0cd416e8a8a825701040108343067a0cd40958a9108aa09f414a8462825715341a180410b12008419e833515160a542f084631eb609f2049c1ab068e0cd410b80bb01263202094c3cb008103e607c801c80eb0cd419e82dd003a0d0c0d383470352315c7df8c2b15be01d4091891e81fb008415240f7868e0cd410b802106860a3400e8c7b19ea33e410682810369025e1f08cba812700746998cf507c206141088a7a81030a1c64d4041946e024c254803b034e0cf419a809707ba020402080670ebe03363b7815c808301042a6853f0356069c2a8854707b604440bd80071fa5020604b83dd008215442a3808107b6357c08880fd07c23222040ccfd012e03341ee809309520ec4030806501023172066c01d03560d1c19a8353116a358c0ba8091191233f40c28797014e08543f44097808200740d385510a8e025c62e83db019a0d4c6b181750122322467e8185025503362a385510082025c1ed8c5d012612a401d82bd003a069c31786cf019a019c0ae80e91a921ce46b840978082025c1e88d5e812f01041d9860e812704a462e80931912010404b811101fa0f746af83b314b61bfc1cd409781ee024e0498d63003a02840a3809119fa061404b414780820ecc45a8f371abd04a604981291ac5025e0a38161057a) (ReplayFast.packedGroup 6 0x11fc2508296851713f42908fca832b29ac59d8194833706b405d81191c2a38ec1088957166603cc4f9418f921627342fc85a70ada0b0417782b504e60a2c594808482f705ec339818f125615ec48d417b8a2e1e3c812817b033602a45004297852e041c082893512662454162893c852f2474165851702060a5c4b8897312fa18441fb81a685972a5c54a8a9b058b144c1fb8613034d021627e84130b16090c04282bb87b6137415d428b921613f44e682ef0bf215b4209808109aa0aea06ac5f90b4e273415a8589139a17e42d382c10bf2169c24b84a1094a11fc48584fd0ada104c2c685d10316179c57180d50b1506a60d080f3131626bc4d689990c2217c40d4878a81ab08841218239048a076415f80d517b62c9c4d68b07120e291c151803300da0ba4079867681ab184c2f887870f121e34322863b0892035449389ed13ba27f40d182eb05460c7c1878a4881ab03cc4c5895310f6252c036840501a907665f8828b17e62c8c5818b61133a28e430982eb05460c3c0ec42c1856a162429c8938857f13cc2788a46857728cc2c5418b8316285a137c52109920f9c040426b84d609bc03942a589ae0eaa150c81d0f4e10540e04133856e04ca14ec08507b201e4101819d0add005e00b82728537218c78384b0853307440eb8e4a852f25fc083893e84eb13bc13a4291934a26742da8974851f284c51c85b514810a3651b8e54851706940d0889084eb0ff41ab83ba84e316241a0858a828f36d40a38dae84db144c28a8b0084c7129415d858884c32b5c185830715c9096612c8ac711d10966018802d1311095e2bd890284a72bdc4a3802f1155093e2778898849713f452584de8493099c36181d30db21d72123c3c3010108c654486e70a8908ae24e829f0ed6096202fc3e700bd08a621b8435044f11dc22880808447102c20c80b68437198c3b34215882a15ba086c2870219083e032862281ef0bbc07b420b8a4210240404205850a001c12582050d9210e4305895f06d5081612586c711f90256003800d012907ee0b2815d05e614220fbc23503e3085419881e683d7094438541e5924215820f0c28312b5077e1c181d706b1076e23c8e8882f714540bd41d9863e1e340f441c7888600c42ad81da838308dc06e41bf8426180c4078831063a0e720dbc52107e106d622886e0835f0a0c3bd41ab864e0ca419581318c7a04c20d4c51907ee1c1a0d3c1a109f21e440f4419d84862c720ccc3ef0a75065e14787510529063e080829b025d06260cf83fb014a146c0a841878a061044040417b8b6a18120bcc17902f6252c083894482f704040818aee82f3299c496810514c105d61088e1c82c30bbc18a8072812b29bc4c680950e91057e226808082b7103c07041579b9a374c1318dc682a73a1c73582631ce9052672081d51c89051e0e98db0827b0b1c74b40d580620352096c6450e0504ae122858a825306147da41258a4213ec2268081012a1b5208ec00d0865007608b811f093e0072012c025022d04360e68fab0219045630182cd041a1972000c0011551044e0008a8e822300042d1410980020f8a07ec001153103e60008a6881ef00042f940cf8002132a066c00107d1032e00082048193000422b40c580020c8a05ec00105c900f6000803c816b000426340af80020b4a04dc00104e9025e00081ae812b00041a640918002054a040c00105c101ce00082de80bf0f0c02f8063800a0eb202fc38d07860da202dc00107d60b84282804880a300041e5836d06ce00141c7838d03ca263417084ff009315ac2b8823f1639010e1f68a6e8083022c22c403b83fe090c0df40118022094a010c117003b0ab409d400180a201040d381ab00860144010806300ce04440248041003a06ac0d4805b0002322c3448c33138a030c3c9886b0c4a07e43058d1d006a073c0ec400180a20084031835100021bfc31786bf008200ec033811100920ecc0d581a703520e7c7fd84a902be0af40f881f303f607e40fb805f18fe1a4c0ec825f039e01cc3448c1c80e718943058f570c36012400e812301f201b401a405f8a1e010400e81ab033a069c0d483df041e02a405380c911020494091812709da0cfc3448c0c80b700ec028802100ce018c1d98cbb18ea0d4400086ff012e3fea010c0210076016c02881a7095205740758af90c5e1b3c020815f057a0ecc00e81ab03521a24088805f0e7223fc126825f0d2634a41308cae80bf01440d3815d01d62be400086ff01d2002c0af82bd003a06ac6a58cb31e3630b47fd8209024602d40648c8480b704a401d404980b6318c028805f00c60124621405f80b6318c1a980510356069c01084a902be057415e800b1e36012410489f480b700ec1d98051034e02440758c6106a2016c38d815c80b701440488c6106a200ec1d980631886000437f83e11ff501261a9862f0d7e069c02880210952057c15e8fa518ad00ee0398021095200ec0d3805102be0af40248c6106a2033a024c073004212a401d81a700a2057c15e81a9008206ac344804900b6017c61983511e36082c615405f80820084254803b022201cc0d3805102be0af40d481ab0d120074061805f138a0d440408f1a80bf06ac0d480c500be0662040c073004212a401d8111041216c402081a7004212a402880eb02ba001401b405b804212a401d8111015e)) (q (ReplayFast.packedGroup 6 0x3405f80b701ba01cc3a940dd80160034111875881ab3c14336810b0066072a065c4030ab6110c57a83848177142c2b840af88360852039c41506d1007e05a8436802f005c00f89cd0bf2169c15a819a80b3149c18b403d8812082c0488a4c803f17e42b589cd002e0bdc2d382b50b1a17442c48263122216b42a4853908fe01cc01e80af01de063c06583d10ebe0bf400f80d51a5a016407b89390b92178c05d831b023205e406e8253084208442b240dd9b7236940b48dac81ab0bf40e7805901ba03540d1803301f604c40a681490a260fdc0e381511219052651a814917d105460d18513038e294c5b784f301e6029c0d5414d948a2fec0a4c46d0d6a07a2098c90114762fd45f78be7080a184c09840fb8066156c51b8dd881ab035420280fb124a267c4d1899d132e185c098c513034d03ee20281a5026226c44d480fb133504c601884050ab6110c3aa86670711037617e813101aa26244c8898b131e261c0d28148803f08f402080dd003e2aca098c1a305fa05340988bd511d22f4c5e78bd716922a9430b84f902a104c627980f3026223bc5ec8bdd17a22d34555861302a30c3408181888263185c09888bf11ce22741fc830d015223ac0d1851302060542098c22f054600b453c8407026105364468a291446289c5158149144903be4e685f90b4e0ad403985890a720c5c0774149880e03ee289823e81df17e42b58017139a233c2d38911056a01cc2c485390a820bdc2f580ef07a2283c10340f793b2275c44189db13ba277c28983f7034a071a077c1ad09c207ac7fe40d590f6219443b8873058a21fa057c5f90b5a27342d38911056a16242b58017015e17ac1d180cb035a07743858ffc8197273400b82f70bf2169c15a818f03be080c13940af80e617e42d389cd056a162429c831680e717e42d389cd056a16242a485410b5a24442b580170bce293405780cb00e60e8c145816f07b501ce4e685f90b4e0ad400b856b122216242a085390bce29342d680af019603ec25482bd08fe098c1d9825f0b1a17440778073066608840ff8233047608f41788059035a0944270811901763ddc1d380f7032a05240a6815502da05ec07980d51c2a1a2c708417b84b236fc39d8dba82db05b457685b5160905b613680f304aa16d44a24155851e05b40aa826113b2220c4ea89b9122e00bc0bd416d942216d451641558ab6272c51a8a53033e146c1fb823e829b293c7338b311bdd05260a4816d124e27744fe8893142a291451382a30389052602c8b0304b22f4c5f7855b1b8103de23f82cb012605e40a482bf035203da0a4c149052103de52a8e431cbe075c6d9407381de27342fc85a7056a005c2b589110b12179c52685ad015e032c07d84a9057a098c1d982f70b7a097c2e8807301ee0b4408c818f03be01d40a682cb012605840aa818b084a1c343878715203e1a042dc82871be610043188e4c831737e40b48e4e82ab055474a4161850a28820aac1b91c7e1a44749414d829a1b3c12685551ce505362d08b471cf503be4e685f90b4e0ad400b856b122216242a085390bce29342d680af01f6098c1d982f703ea097c077814d00e603dc16881191cd2086473b414d84be0ccc0ff823b047a0bc402c81ad04a2138408c8f77029902be52685f90bce273400b82f70b4e0ad426e82d5015e063c10081de81f7055417e40ef8bf2179c52680ff0b4e273415a85890a7215242a085ad1222098c2b583b3002e0bdc0778333040207fc119823b047a1d3c02c809301f6137416a818f07b503ee05d825f05e206b42708f7701f6062a077c5f90bce03fc2a489cd002e0bdc2d382b500e602bc07b82d10126063c065820703be05840dd807500820374077876882c317e42f389cd0b4e0ad40b080bb015e0a3407dc0fb1bd205a470b425596122c3c5808b0b13c2120430983f9034d052655c8101174103ee06a80f301f5051e0a38299029108fe24081c78c2613c40e341df8a8215241ed41dd8bd6179c29184e10a8613f42b581d9847e162a065c2f70406032c1688272838f177c0ee85f0807b0c7401e41c5838a071a0cdc23f0b1615242c4414b89fa147c0404017939a17e42d382b5002e162207dc0fb02962ac40518b52829702940538a7c81f723ec12b88c481ab19c443b8867015221b2049c093123a041c0828914802f17e42d384970942129423f85391216052c52684fd0952179c15e80d5083a0d4c2b683b3139a097c2c685d1002e094446782d505a22b8c14584e104d604641e883cb074e08841218239048a016407d81950d16398c5988dec832b38dc71e8e3903be36b207dc059052e024c0ec82bf035203ec0c5cdb71caa39840ef8e46810b083408640178bf2169c250890b029629344e685e705de0ad404280170316063e2e682728317242c27e85f90ada104c15d408589420bbc2b682b506d60214139416d857e06a20a5c5f90b4e062c0a5414d9b8639b474781df1cfd052e48585f90ada104c49c853904e103562fc8949139a0bbc15e85f90b4e15b406a8467121616142de82b50ba20b0425484fd0bc62b8c0c781ad04a2095416a82d100e608e4122819502320a2c05d819b05a638ec7468e651c2a0c1410886b90d7e183431586610abe26cc2bf814d0296120c1fb85b502da0c920cdc4670bf2169c4e682b50ba2066c169c5890597) (ReplayFast.packedGroup 6 0x39e423b80171dc201bc54880ed09ca394450c81230c06375408c80f480df0d3c00c8351033211e473c8edf1d960a1477082931432014e30188308033011c1a8835308ce03e400c83b307ae0f641e9814b010206e423b847b1d06014c77a837506a60d447008ec3050e01bc004800b0046009c6ee80db1c5606d43cb81850f423a8c06a815d0c9a01da037c35306a23b0c1438ef30b7e112c0b1809f1d66073c0ea81210036015c6ee405386a20d4c023801907a60f5c040847701f211ec74181b90a4e052c2338a4d1df20dd476182871de6180c420883103421dac2ae8860803303e402380b106f201f41b3838d00de11e423b8081003217f4498401989ce1b141b38351069e0d4c54480191cb6397472c85bf1096211442787c907ea122c1dd812d088d00661b38a890d8a0db400c83810d320d4403880af01720d440eb8efb1d0a099c09187c10f921edc2c780530f9502be1a88dc91bc637846ef82670b7e213c3e4882901e609e43f18501152101c61a880711b92378c6f080af1bbd01c61a8807101733adc75a8e6b1d72028e2df81230f9101c61a880a300e23a1c74280af82022322038c3510246128c3de87b30c16038434e8793036223240388e0481470d440ed8eff0bee128a037c07d06ce0e0434c80b101f20d441a98ddd1de6395c75981d700de3bd4464869d0c1a15842df8ef680df03e41a983510162377403e83671de61a6475981d706da0064700838d002e3be4051851f09be140477b8a190c06211c40487e501c201bc3d640a381f20d4c1a8807d002e3be40588ddd06ce3bcc34c8eb303ae35ec6bb8379069e3bdc50c8603108e2134404885b10a20fd402784eb0a1e1f341dd848b113101f603e837506d1023610687fc80fb10e41bc80b101f2011c1a880050006001c00c83630036078c05c847908ee11442138455130202042a2808d014602dc065807d017602bc3cc87a10aba1eaa057c0af083608f42b582ff040d032e1a787950fa21ebc3ed841b091e032c3f040bb9cb205a475240b79bd637c47018df51c0e092470240a3808e151423c898103c6030405b815d00fe03041a880a3017601bc42188390fde1ef40a0802f1b8902ee6d38de71bea084c0a6408d811a02ea051c7d10fb61f8c3e787d5045a028c06940b983c60d441a98e011d66395c7798ec31dee074c0d7880310023b5411588070aae20140fe8799036a01c447280b8837706ec036806f101506ee3ee80710fa506d61a883531c0237740618e2a81f301441e5805f01f226341d5800506de1d220c8c51f0a4a0eaa085c1b5010103d642880f501e620ac17c87e4820316fc0f240b382d21f5204fc10b043616e2029c2fb06da1a64003827904fa2a4415480dd04b9011e0238493092a0d9c1e5836b002a001c00280790932125c29c854106a20d4c23984751cae377477b8e8302461f2404f80b30496014c77a40b386a20d4c3e281fb1d4605f40a087ae813f12641a98047092a124c1b5836707960d442398e5708ea3a0c00a8ddd02461ec2042c6030f99014e2df8ef2808f011c1a9834f08e611d473d8ee708ce021475f404786a60d3c239847506a23b6473d8499092a14e40e381770376083c1bd8e23030a3a6403383af00a6011c3d080b30422204a023c473069e0d4c1a88ed908ea071c0bb8e7b041e388c0c28e9900ce125424c853903760dec1d7805303ba06441ee8d611aca3b9c249849708fe027c2e889391dca011c26181010e4a213c32085bf070907761a7835306a23b641d7820f1c460844150410189d21302029c34f06a60d4476c80671bfa03040618a6300a6001c0fd404786a60d3c1a88ed9041e388c2018405042226cc02380aa813f0d4c1a78d611aca3b9c24c849308fe0d442338ee91432180c428885b0f9a13a408084bd013e187c3b085cf0696100c2be41c786a60d3c239847506a23b6473d8d611aca3b9c249849508fe071c1f683a31c4606140c88e9909ba3ba450c8603108e214442083fd0397093c13a41c789520d4c1a7847308ea0d4476c8e7b1ac2359477384990926125c24a847f0a7215042338ebf03961d7c7748a190c06213442888410f9a021c1fb8213038d072e1a9834f1d7e0d4476c8e9909c6061400b8e231dca009c0328173165a02fc11b8ee3157a16fc0b1885d0ab620fa0e3c3510a3604041f2809f0e121d842e7877909e2176a0e2c5bf0fc506ee1d883ab00ca019c0d383cb069e0d4c233847308ea04320dcc4771ded06ae1c6838f00520204066847b00e6045a0b3c5850add01de0b380768263133409841a99e221aca0d3c3cf078a02020d2c733059a0b2474941a385921f62043c287010e1b4a0d0c2870e82021e04385ba821b39ec7118ee71d323afc379810c8337068427685df0c66050428884be83330d4c1a88ed8832b118424d8080821b06140864129842604a446a418f804e008c0f8408b81161ca20c5c2ad1f71062615582b108c5061e20a80da82f725941d783cf0101055e0bc853503ae074c0ab416d86a60d4476a4155859a1b7a0a8c1d51149053621086cb117e00b44ac41498422083470c4131898a020208cc023002103ee24d80fc81ef03bc1af80270331038e073810881a71014069402581c60092021c065008500ee00d803a81df126c0c340dd89fe1692026c419009a037a039c00b000e)))) (q (q (ReplayFast.packedGroup 6 0xd3c1a9838b009a07047c687fd03a63ac2079c34f07960d4c75f8213014237f40868411005603ca093c15103aa3fba086c34f06a60f2c00980011d7e0dfc0118027149e298c71181d504260f141e88dfd01b6030c3cd81110f3103e608683c501f104360098001004e0dfc0868fc281f3004c3b680f8822308d40c7410d8a060f2c0098001021903e61e585030026000407c810d80460dfc24d845c81f30d3c1e583531bfa3afc711821301f1042608181070f261e7c24f818a82031e8c3d485750f5903d6226813081c71e9442480a50fe50116022837e817b1154217408f8f8e1f342bb87b480d3215408187f6802f180c07a4013874600041f5810d002e02f40478012802f0e8c1d2810d01c6000403483eb069e005c73e85d1069208941a78ecf1dd6180c14282931061005e08683eb0746102400080170102140c217401782120e8c1d2810d01c601a41a783dd0002044400b8dbb1cde084c08081771bd904662df87c8802f08941f5842f093a127c2e8834f06920a4c08c8ec11bb639547688281002d046630180d310b216cc41840f581ea1f32088c3a3074a04340718001044a01a41f6834f1c22387c3138e1882130434000802307da0fac1d283a307a2069c1ca8109085e001c24f8756821b01a42e883ed07d60d4c1a783cb1c463afc1098ee70c0601fc1a488248203030c0ea81c881f3298c079c0db018603a603f879a81ab1ea43d085570f5501a61e5806881a7218442b85b5105d02b643088210aee2172047c44d028610c2034c34f074a0e8c00080d300d2023c071822507da0d3c217849d093e0a4c03f881b0fd220843da880f020616cc73f408f87da0522034c0d307da0d4c1a78ee91c4601a4108854101aa18041a783ed06a6388c1d183dd0b061d2c3a6803f1f3202b40478e9903e6051457d881c811f0f741a783ed06a6388c06a86010b061d347c883a50746023c0b280e911963b3446a8ebe81ab0d3c1f683531c460e8c1ee80d5011e17a418083d10305023e1a78353057a0b3c16a8ecd0422087c18286b90ca602ac079814f011e250c6fe80c314c503ce1a7835300521f7a06ac3a30bb217a41808177030101a600083a3074a034c23f834f07da0d4c7118ee907d60f7475f8ee7149e084c06a85ed057a03e4080821301e61fec3f985b500d104061a783531c463afc109807f0fa903e61a783531c463afc109807f103903ce1a783531aca3ba4288814103363a642c3815d0c72043c0038ecd03da3ac206ac3530b922bec18d87e9103a1f5440d8139101d034e1f581a6819f075476140a78aea029a065c47308ee004c05d847708e6004c1f3836f044e0d9a05dc05f02620eaa05cc20d02e902be1c683c30ec9029e2bc8824813f180c412408380060da203ec3511c5e3784702807701861e4a03bce871bc2048c72d406f8c92128c72b405986a60d441068ec2808f011c42e883f0ab6201a023c0471002155c40240478aba156441e4019830a1faa00bc1230f71004e1e4824680030064009806f000201dc00b8a4d09ae132431f400180de004c0238527034e01f415284d70e6e01641f380010bd501f602380130a4e069c00c834f06a62cb4711821101063a6459b847d0b92016418e868310220b1c7664077808e004c0418019069e0d4c2338077034e0f140a5847708f6083c086407780ee004c0c8806f00fa0a9426b83e70002179203ec019078101de009804700de00641a783530e6e2cb471182111dca3b9c77185bf0a8a01fc410406f808e004c04180a708ee069c03783ab02620fcc2138b2d143200641a8834f06ea052403f8825102a1fa440988190c2214740cf8487039501be02380130106029c23b807d001a11e40d38b2d143201bc00c83dd07ce0dbc1d4808109ce2a7c2a28077013e0d3c7788eef1d0238a42df81850ff1027e1a7809f0c06389c73f8211030a055204fc351069e211c3fd884110b621841fe819f096a1854246807080ef0d3c74f8ea100ee3a7203ec1a702f601f41d6408380ce020c04f40a780320d3c1a98ee90026029c3018a191d7e0de410685ff104a019403f40a786a600641a78ee6813f019c06783ac810f0b344ff8fbd12dd020e1e783c50296044203ec3e7026101be0378019069e3baa037c07d00de00641a784791cf901be037807d8032293a037c01314320064023834f08ee069c59689851dda38940418e9a80af09ec408401388ce00641a78351033211e473c8edf0026015c76e834f06a23b6c2df809f050e3af202bc34f0032066423b847900ae005c0c9893880af0d3c00c819900260d4476f8479008e3b8403780571432021202bc563056604da009c019069e0d440cc8edf08f239e423380570026114c2fe801702c228647708ecb0c062a4472888510a0203cc3f2401380320d3c1a88edb069e0d4400c80131db901c644c83ba8027048400c834f06a2004a02bc12100320d3c1a880711dba3b6c009cebd06ea00641a7835103323b7c23c8e7908ce112c0b18eaf039e07546ea837d0026015a03bc6030b7e15144304071808e0d3c00c819908ee02041f9837506a23b7c23c8e7908ce01c40c98e510246049c49c8ee11432180c42d8841070e1bac37687090c5a01dc42384eb077501de1f98351069e102420a884d0f5a3af428783e5014e021a038c34f003206641a88edf08f2) (q (ReplayFast.packedGroup 6 0x39c46de81d50b7e20fc403802f01be1eaa00cc013002e0044011835100320dfc0b780450142000c2268231026a0094029807700663a247428e711b7a07542df821310420444403403386a200cc032cde302463972019c0330fe61fe401a85af05261fec18d837280670d440c281031b8a3a44752883b0066058a029c0170f7e1ec407980a90f2602343da4025802e004c1a88e0b1b5238b47188e13014638ba00cc0110026005c0118351070210441af838f072206b403a8135085e0a4c04d8523004a006470d8e331c260a1c02940198526019400c82870fd620b408187b880330d4475d8e91050a0062032c29306a239d47458e71050606fa01ac10502061faa012c01700260d447188efd1d12378c7648e5d024e048c079402388f2039c014802306fe0d7c219402388120092008c013002e0d441a783531db2004420480231cf200960db842280470d3c1a8801300463b2c00080171c423af4140834f06a20d4c76c81a31dc212b439f813c80470044204800100260d3c1a883531db2005c0db8224802300041a78013002e0d4471083531db23af401280351cf20044005802300ca3754042873f1dc2068c7658225035a1344040849f1ca23b7c1a4806e810b004c1a78351002200d473c80171c423a5c0c2834f06a2008c6ea8ebd1db6084c0ea87e902221f9a008c01306a20d3c01a8e791d7a005c71083531db23b7c143801101da03ac14980191d2d00461a78013002e0d4471080011d7a084c1bf80351cf200941a98ed900ca10cc21b83db01de3f0c2548011099e3a5c0438ee0806b00941a8834f0026000475e80171c420d4c76c80e70052108c08b8edf155e10cc109801f01fa3b8403f809e804b0d3c0098351000210441bf80291cf20d4c76c800b086602846ea8415002e388407183d51bf6030c0848796802f000400b837106a20d3c0098035004a005c2048ebd1dbe3b6c04281ad086610bc7658e5101ce13f473c83db0366274c7574085802e0d441a78013006a0fbc0138025081210e428183db0102113c24e849f1ca23b7406b85bf049237543e48eaf02461c9c0738e7880df048c04240418a06057a01ac01700de005c000802502d6140c22680cc804b005c20483dd00260d441a7835303320fbc07b8ef31dee009401a80810192173436d80411d66078c2c28669008e29ac3d940c9869e06641a883530192127424f81191de901061a883531de63b0c1a781990b9a3acc106810e806b0d3c00983d703310096009834f03320f5c009835106a60d3c0cc8017081203dc0008ef31d86048407c8ddd03aa00d40128ea307de395c040804101921d8c2e68e0102fa078c0b487d08083048401a801306a20d4c01380f7069e06640008ef50082050c253811b055e152a020c01306a20d4c1a78199002e102407b8ef31dee16fc761812101f237740ea8e5708721274124883f100e3acc01787ab02b6010406c810d8e5a1a4a07cc01306a20d4c01a834f0332005c20480f70002009475183ef1cae3bdc77986db01ae140c0648e01010205f477a8169093a071201ac01306a60d441a78199002e10240008ef71de60fbc74180350db6140c06480811dea127c24e807b8b7e215c3e4806d82061fe201ac35100260d4c1a781991d860f64009835106a63bcc6ee81d51cae3a0c0918ef7050e1bdc3568649006a1aa478c8651069e06641d98e0107ae01b403d80f903ea142c0c1833b159903e63d781330fa101b603684b081ef004c00b834f033201be1c783d70199005e0098351069e0d4c00b8199004e3bcc05283810722377476181d51dee03dc741874100de1ab207bc01700260d441a9834f0332009c77980a50722377476181d501ee05b41b0838f01ca3d14700829b06b607e4759826907ae04ec0d540f7869e004c00b81990002012c1af8013002e0d4c1a88ef7069e0664779804b07020e447618ddd05061bdc3a181e10d5616f477a8f4f0d750296000837e80eb02d421740178002005c025835f072210cc1ec807280cb13f428184308057048c3d9401780020d441a7801300563b2c0258ebd002e039c0758e7912123a5a00bc4110aa610cc00b83da8057004c0768001035a012c2e580178d0e03da009c0010026005c0328225099a06b4077802b0097009c1bf402b87960d3c0a480650002004c00b8225099a06b407780ed009601d41e5834f06a6205c40d87e91026145c24183f701f202943cd841502622abc24e87b51042040c153846f0e3e1c7433e86f1025e0e1401585570512207a07cc34f1c520d2404f8e2680cb012c0098001002e01d40ac83cb069e01940d2827b01f104062bd857910bd03e61a7814910210196032804b0026197a079c7b1014a1efa046c4150a5d012e04680130002005c03a83cb069e012c26684f701e615242088413082a0f1c1bf8027022205fc2c480471bb238946ff80c3020103ce009804b074e023403f80270eda1d62046c01300020234050c02306fd023600b8411072a04c4025c20f00fd005e009876d021a10441a7835307963afc0508e23149e05cc00b8a6301c21d4c0ea808c802f0f2c1a7835301f204340508e23041e13f47738173072a012c0d3852309a63ba400b8e5281430d3c1e583531d7e084c050810d082203cc6eb8a4f025a03a403f834f07960d4c0098ebf0426205c05287e8825b) (ReplayFast.packedGroup 6 0x359474c8dfd006605a40be87d4801b002402883dd0012004447c8001001600341a783531d32388c6b28d610ba2000c008800f031a005415e81f30d721afc329862b0cc202ac2c0840700fe206440d8481102a0d441a7835309de00cc30385cf0cae187c1de84bb0c6100561a783531c463a64007818d01fe35940018011002a20d441b883303e6120435c846f0ca6193c18480aa802b03fc1a783531d32000c1638145027e3b343dd868304b601fc385881d0faa13fc7f1400f800601fc3f4400d869e0d4c74c8e231aca3584001801106a239ec0c288bb0fde1fcc3f8803f09de12043a585810b060ffc28a8070801301fc005801111f200241d6846107ce0fac001819510260ebc137849d1042003c062800d149d003e0018353001a3824755817d0166397a006c0030aae157440f809d0ff900260008353069e002c001800900c2003427d84d307520dfc03f849b01020e341c984191c46298c0de8dfc801b00340048005002223e400085d100160eac1f383eb001e139c282850700fe000c1a883531046206c40e87d50a1a12ec17685f4801f000c008834f06a6020424f8037022e01fc7118e990fd2061473d400b80222cb4012800b00fe003c5978011130a005401a870108c60bd418982dc801700444c2801500fe00d4001807f06a60044007882300460f9c1f583791036205427a8613044a0ea409887e9032a11fc24e849f033e145c1a4881310421ed40058824806b000c1a781a500ad008e0088001075a0024024837e801f004400783ad00020472007c011001e261439b8015069e0f9c0988473035a06940114033869e0d4c27787168047004439b800f07ce04c44c28b2d08e606b4001827b00fe2042007c011075e00340008430801716bc08183fd08e1001e22a86ef012e0d9a001c03306a6000c02080590007001c008856b0066000c1c6801100320004029801504120d44007801f001a002c01b8064801f0044019800101620064001805306da114400e800f004600d41128293026a1bbc00a8345065e2c5c1ce8063005500d60088033000202c400c800700060e34029836d08a2007409a80230dde00541048351016a049407e80d101ba1e0408080ad011e0cbc19c8197109200d4017405386c61b8a001c0110066000400a801906a20da41b3800308a20dfc066805280cb02fc0294063800e08241a8808f015a01bc032807680570d447628e591d6a377c74281d10055005e70e8dab03aa38d2007c00f004e0d4400b80538422083470d4017801e009c029400f802200cc058835303c61d941c7801700b2003c00680330022000405881e30eca0e3c1c68699000e08241a8804f003a08346e78e491ce2048c04780fb0451003e0198011000202c403181cf001e016437780c701ce08341a88dcf1d923b1c75d8e491ce20994102406983c60dc43b240638036078a003c0330022001c0ce8765008702c40f140078066010c00383630022000402886e300b1001e0218011000e018c1f68053806600441a980150171001e0218003014a010c003835106a6103402981b707e2083429284371d85014e019801100b20d9c00c84510199010e019801106d200cc0088351082e0db421c849b07222c740ec800106760d04122803b0086016422a845104fa27040298099030602dc0dd87990f2a1e4c3ce80f1028d014e006801f068a15c2021c03300220d4c00bc0170083010c05c4033806601040088b2c80830d3c1a8820d1d7900f60738f8e80670d3c0a4402580022a8c0068af280471bbc544401d81ce00a400e402180021b8a00cc44d071e0d9a00bc05f017604c41f5810a802b032c02f86e301ea025421b40138042047a008c00106a2004c1a98017003238ac0128ec31dee084c00881cd13261b4c13f816d1d06039459d401180260d441a980190002009400883910142008c00b83f10a5214e47618e2b042606dc1ee801506d610e477b85371de61a94354860906960d9477c803d0bca165c77a402580220f641a8801306a600646ee8ef30022005c0c381b5004a00cc1218567021a078a012c01306a20d4c00c8024806700cc0e7801900260d441a98ef30702377400b81b5007219243568e2b02a23b0a019c017030e006400981b50f520d441a98ef300221e8406a855b0f32078c15c801b0b9a079c14f823b03850096067879880470f4c00840198002006407584370002006407584330032134400883d30081006600080130022006420483dd002e008c1a88353004a098c1f881b70a7214a411280bd0ac604d409b806f07220d0415b88f3086e011c71688951dae04a476240258026004400c801700460d440128e13161a0d4400980171c6238b400885390a4202f42a2807b1c5d009600980110032102400b8023004a00541c88689058602740b7836b011605c4092843707e208c40358089044a14a4019829300de2a9c0298069006a024c24786150806214c3f9880d05d219d2037c3511d1200bc069402580320dc4012406d86a2011402980658b7e0192029c06d10ad01166ef81231cb100ce1a883530f921ec401781851d5222542df8ea6805f3a2474285bf1d0d009600c84090026005c008802306a205bc1f881b70a7214a41128545052600943e687b90f621f0c2da81071d110096008816f00260d4403b8033002e004c1a88e891d0a))) (q (q (ReplayFast.packedGroup 5 0x28345498b170466085c1988319062a1c8c13b4017800a000c1a887fd1042207c3da802f0ab20112006c293002a0032009c01100121bbc001858b06660cec1a0823900760a5413e881b0f6a203c23181050019001e0048011000e1144010400780020044004800700320334002800f0a8a004c04881b7044a004400480190a8a001400580b1001e04d4001829300de005400d8a93162e1cf413b8331043a206c3da81030fd100560bc800506a209e4015814702ae14d475b82651d59004e00880090032001400580b1026a0e342068765008e00aa007c011001202c400c847901ce00a4009400b802202c400581e2801b00141a88153005e20a2005c0110002002400c86ef01621d9434c838d08a20a7400580cd033a01cc00f8a8280170024008801900021bbc54087650d320e34228829d0162002c00e804f000a000c1a8807d03ee206c41087b5005e04140068293101d003600887650012006402780010dde2a0405880050006062455a806d046a1ed2005c241009a0384013805d019a079c1988217017d0026002801106a20d3c1a981990012002c759876507220e34006829d01c100361a8800506a60d3c0cc801100163acc3b283911bba0e0477980090182000c50680cf03ea00e40f78f190c8d002e002834f03320044058800506a20d4c7798009069e06640088ddd001a07d40fc8e0100f20e34095856e801300141a88353069e0664008800901623774779800b1d6600340fa81f91c020174505400d800606a40f7400b800a0d441a98011069e06643b2800d039e0674005856e801b00141a88353069e06640088ef30162377450680cf001707d414d8ec280130d440028353069e066400480551bba000c77980cf00fe1ff2004c00500220d3c0cc80b10006002414e81b501d100260028011069e010c0cc400580222cb4002805f002a002406280da80130044006800900fe000c002801503c61d940ce881f0d32205c02f83ab01f6029a004c01506a6002c001800900fe1e6c3fe800f018a0012006c005002a00340088068801b01fc0048005002a004402f83530016000c3cd87fd001a00b401887b51026014424f805a802b001400880b0801f005c00680c31bee0754704400d9ba237940e98dca8013001402a83530016000c0088699141a02bc549807f03b20a7c4f287fd0f36207c41087b50ab200b46f2400580160d3c1a980051dd200241f5807f069e0d4c77480031dce0d2404f400986a60d3c00580111d7e0eb41d58ee700ce12a408a8e98800b0d4c1a7800b0006004400088f9001200341d583ad00fe13240028061102a206440b881b07ea144c240836d1ac2) (ReplayFast.packedGroup 3 0xd3c1a88007000a3af40078ecb000208942548edf001a000c30189f10afe0af43a687231f223cd2007c003069e00140038351001e087c1418ede801f0d3c002800706a2002416382c91d2e3b84000873e801b002c0fa801102cd002e1a78351000e001476f800906a20d3c0028007000607bc35c8f05001639e475e81cd04fe00f2005c351069e001400380030da63af2003c001000e0044005838d01060dfa005c0110012002c00280b1001e006409a86ef0a8a001c009801700fe012c37183630036003418e8319002a01ba006c0170012085c19d8341052a09f4231800c802b00241978331063209f423180148037)) (q (ReplayFast.packedGroup 1 0xc0028009000e002c0fa8ebd1dbe3b6c0078ecb01da00040d6822504560034770835b121615bc2b88edd01ba17ec2df872310420aa4089400d8012) (ReplayFast.packedGroup 0 0x3ca41a783510022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26502 : (runProg 6 (evenMask 217) (s26502,get4 s26502 0) p26502).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 44] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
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
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h21 h50 h51 h55 h57 h74 h79 h85 h99 h115 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u116 := (R u115 (R u113 (R u99 Z2604 99) 113) 115)
  have u123 := (R u115 (R u113 (R u99 Z2615 99) 113) 115)
  have u83 := (R u115 (R u113 (R u99 Z2617 99) 113) 115)
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have u54 := (R u118 Z2734 118)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s26502 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17),Z4275,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17)⟩,⟨(R u118 Z1137 118),Z5114,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u48 Z2045 48),Z5862,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3211,Z7009,Z3211,Z3211⟩⟩,⟨⟨Z281,(R Z4751 u79 79),Z281,Z281⟩,⟨Z1374,(R Z5230 u79 79),Z1374,Z1374⟩,⟨(R u48 Z2243 48),(R Z6118 u83 83),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3445,Z7361,Z3445,Z3445⟩⟩,⟨⟨Z518,Z4885,Z518,Z518⟩,⟨(R u96 Z1561 96),Z5396,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2378 112),Z6320,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3672⟩,⟨⟨Z721,Z5002,Z721,Z721⟩,⟨Z1818,Z5610,Z1818,Z1818⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),Z6618,(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4411,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1201,Z5147,Z1201,Z1201⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z5962 u74 74),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3317,Z7129,Z3317,Z3317⟩⟩,⟨⟨Z300,(R Z4777 u79 79),Z300,Z300⟩,⟨(R u32 Z1426 32),(R Z5267 u79 79),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2285 112),Z6168,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3495,Z7452,Z3495,Z3495⟩⟩,⟨⟨Z565,Z4911,Z565,Z565⟩,⟨(R u32 Z1629 32),Z5474,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2429 112),(R Z6378 u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3733⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5039,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1897 u5 5) u53 53),Z5687,(R (R Z1897 u5 5) u53 53),(R (R Z1897 u5 5) u53 53)⟩,⟨Z2985,Z6708,Z2985,Z2985⟩,Z4011⟩⟩,⟨⟨⟨Z177,Z4587,Z177,Z177⟩,⟨(R u96 Z1244 96),Z5177,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2146,Z6026,Z2146,Z2146⟩,⟨Z3341,(R (R Z7202 u74 74) u83 83),Z3341,Z3341⟩⟩,⟨⟨Z353,Z4817,Z353,Z353⟩,⟨(R u21 Z1475 21),(R Z5299 u79 79),(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2319,(R (R Z6210 u74 74) u116 116),Z2319,Z2319⟩,⟨Z3525,(R (R Z7595 u83 83) u123 123),Z3525,Z3525⟩⟩,⟨⟨Z622,Z4938,Z622,Z622⟩,⟨(R u96 Z1652 96),Z5539,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2477 112),(R (R Z6442 u83 83) u123 123),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3794⟩,⟨⟨(R (R Z933 u81 81) u114 114),(R Z5063 u79 79),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R Z1950 u54 54),Z5743,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z3073,(R Z6773 u116 116),Z3073,Z3073⟩,Z4095⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4727,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1315,(R Z5196 u79 79),Z1315,Z1315⟩,⟨(R Z2186 u74 74),Z6070,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3395,(R (R (R Z7281 u74 74) u116 116) u123 123),Z3395,Z3395⟩⟩,⟨⟨Z405,Z4854,Z405,Z405⟩,⟨(R Z1518 u85 85),Z5336,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2343,Z6266,Z2343,Z2343⟩,⟨Z3620,Z7747,Z3620,Z3620⟩⟩,⟨⟨(R Z668 u79 79),Z4979,(R Z668 u79 79),(R Z668 u79 79)⟩,⟨Z1751,Z5566,Z1751,Z1751⟩,⟨(R (R Z2652 u50 50) u51 51),Z6541,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3853⟩,⟨⟨(R (R Z1037 u83 83) u116 116),Z5087,(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,⟨(R u55 Z1993 55),Z5787,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z3141,Z6860,Z3141,Z3141⟩,Z4175⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4311,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1148,Z5124,Z1148,Z1148⟩,⟨(R u112 Z2058 112),Z5871,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3259 u119 119) u123 123),(R Z7016 u116 116),(R (R Z3259 u119 119) u123 123),(R (R Z3259 u119 119) u123 123)⟩⟩,⟨⟨Z288,Z4755,Z288,Z288⟩,⟨Z1381,(R Z5236 u79 79),Z1381,Z1381⟩,⟨(R u48 Z2254 48),Z6130,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3452,(R Z7375 u123 123),Z3452,Z3452⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4896,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1578 32),Z5407,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2389 112),(R Z6328 u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3680⟩,⟨⟨Z737,Z5014,Z737,Z737⟩,⟨(R Z1843 u35 35),Z5637,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R Z2866 u54 54),Z6628,(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3877⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z4459,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u32 Z1215 32),Z5153,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2113,Z5974,Z2113,Z2113⟩,⟨Z3321,Z7136,Z3321,Z3321⟩⟩,⟨⟨Z320,Z4785,Z320,Z320⟩,⟨(R u96 Z1440 96),(R Z5272 u79 79),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2295,(R Z6176 u74 74),Z2295,Z2295⟩,⟨Z3501,(R Z7466 u123 123),Z3501,Z3501⟩⟩,⟨⟨Z579,Z4916,Z579,Z579⟩,⟨(R u32 Z1638 32),Z5502,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2435 112),(R Z6394 u123 123),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3756⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5043,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1912,Z5695,Z1912,Z1912⟩,⟨(R (R Z2994 u114 114) u121 121),Z6740,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,Z4035⟩⟩,⟨⟨⟨Z184,Z4627,Z184,Z184⟩,⟨(R (R Z1275 u9 9) u17 17),Z5182,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2159,(R Z6036 u74 74),Z2159,Z2159⟩,⟨Z3357,(R (R Z7219 u74 74) u83 83),Z3357,Z3357⟩⟩,⟨⟨Z359,Z4822,Z359,Z359⟩,⟨(R u21 Z1484 21),(R Z5305 u79 79),(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2329,(R (R Z6226 u74 74) u123 123),Z2329,Z2329⟩,⟨Z3555,(R (R Z7610 u83 83) u123 123),Z3555,Z3555⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4942,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1656 96),Z5544,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2481 112),Z6494,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3823⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z5067 u79 79),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1955,Z5749,Z1955,Z1955⟩,⟨(R (R Z3099 u116 116) u123 123),Z6798,(R (R Z3099 u116 116) u123 123),(R (R Z3099 u116 116) u123 123)⟩,Z4111⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4735,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨Z1335,(R Z5203 u79 79),Z1335,Z1335⟩,⟨Z2201,(R Z6080 u116 116),Z2201,Z2201⟩,⟨Z3417,(R Z7305 u123 123),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z449 65),Z4861,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u32 Z1533 32),Z5345,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2349 48),Z6284,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3641,Z7753,Z3641,Z3641⟩⟩,⟨⟨Z676,Z4985,Z676,Z676⟩,⟨(R (R Z1761 u97 97) u114 114),Z5577,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u118 Z2780 118),(R Z6546 u116 116),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3859⟩,⟨⟨(R Z1041 u116 116),Z5094,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u99 Z2010 99),Z5833,(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨(R Z3155 u117 117),(R Z6899 u123 123),(R Z3155 u117 117),(R Z3155 u117 117)⟩,(R Z4199 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4379,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u55 (R u21 Z1164 21) 55),Z5128,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R u112 Z2067 112),Z5883,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7058,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z292,Z4761,Z292,Z292⟩,⟨(R Z1409 u123 123),(R Z5242 u79 79),(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨(R u48 Z2261 48),Z6144,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3460,(R Z7415 u83 83),Z3460,Z3460⟩⟩,⟨⟨Z542,Z4902,Z542,Z542⟩,⟨(R u32 Z1582 32),Z5422,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2405 48),(R Z6344 u123 123),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3703⟩,⟨⟨Z742,Z5019,Z742,Z742⟩,⟨(R u99 Z1848 99),Z5652,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2959,(R Z6646 u123 123),Z2959,Z2959⟩,Z3881⟩⟩,⟨⟨⟨Z160,Z4511,Z160,Z160⟩,⟨(R u32 Z1221 32),Z5158,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2131 u97 97),Z5992,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3326,(R Z7150 u123 123),Z3326,Z3326⟩⟩,⟨⟨Z332,Z4799,Z332,Z332⟩,⟨(R u96 Z1450 96),(R Z5285 u79 79),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2307,(R (R Z6184 u74 74) u83 83),Z2307,Z2307⟩,⟨Z3510,Z7524,Z3510,Z3510⟩⟩,⟨⟨Z591,(R Z4924 u79 79),Z591,Z591⟩,⟨(R u96 Z1644 96),Z5524,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2462 48),(R Z6410 u83 83),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3761⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5052,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1923 u97 97) u117 117),Z5706,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨Z3006,(R (R Z6751 u74 74) u83 83),Z3006,Z3006⟩,(R Z4055 u79 79)⟩⟩,⟨⟨⟨Z188,Z4671,Z188,Z188⟩,⟨Z1281,Z5186,Z1281,Z1281⟩,⟨Z2167,Z6044,Z2167,Z2167⟩,⟨Z3378,(R Z7249 u74 74),Z3378,Z3378⟩⟩,⟨⟨Z377,Z4831,Z377,Z377⟩,⟨Z1505,(R Z5312 u79 79),Z1505,Z1505⟩,⟨Z2334,Z6236,Z2334,Z2334⟩,⟨Z3572,(R Z7695 u123 123),Z3572,Z3572⟩⟩,⟨⟨Z651,Z4957,Z651,Z651⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5550,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2485 112),(R Z6512 u116 116),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3828⟩,⟨⟨Z992,Z5074,Z992,Z992⟩,⟨(R u118 Z1960 118),Z5764,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z3105,(R Z6811 u83 83),Z3105,Z3105⟩,Z4127⟩⟩,⟨⟨⟨Z263,Z4740,Z263,Z263⟩,⟨Z1342,(R Z5213 u79 79),Z1342,Z1342⟩,⟨Z2212,Z6098,Z2212,Z2212⟩,⟨Z3430,(R Z7324 u83 83),Z3430,Z3430⟩⟩,⟨⟨Z471,Z4865,Z471,Z471⟩,⟨(R u96 Z1547 96),Z5359,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2360 48),Z6294,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3656,(R Z7768 u123 123),Z3656,Z3656⟩⟩,⟨⟨Z680,Z4992,Z680,Z680⟩,⟨(R u115 (R u99 Z1797 99) 115),Z5583,(R u115 (R u99 Z1797 99) 115),(R u115 (R u99 Z1797 99) 115)⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),(R Z6562 u123 123),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩,Z3863⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5101,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z2027 u119 119),Z5841,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R Z3179 u54 54),Z6951,(R Z3179 u54 54),(R Z3179 u54 54)⟩,(R Z4227 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4395,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1197 u83 83) u85 85) u119 119),Z5139,(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨(R u112 Z2074 112),Z5954,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7097 u83 83),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z296,Z4767,Z296,Z296⟩,⟨(R u32 Z1414 32),(R Z5254 u79 79),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2275 112),Z6160,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3467,Z7446,Z3467,Z3467⟩⟩,⟨⟨(R Z561 u79 79),Z4906,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u96 Z1603 96),Z5455,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2409 48),Z6358,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3710⟩,⟨⟨Z748,Z5030,Z748,Z748⟩,⟨Z1871,Z5668,Z1871,Z1871⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z6666 u116 116) u123 123),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3987⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4555,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1236 96),Z5172,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2136,(R Z6006 u116 116),Z2136,Z2136⟩,⟨Z3333,(R Z7178 u74 74),Z3333,Z3333⟩⟩,⟨⟨Z349,Z4808,Z349,Z349⟩,⟨(R u96 Z1457 96),(R Z5292 u79 79),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2313,(R Z6196 u74 74),Z2313,Z2313⟩,⟨Z3519,(R Z7544 u123 123),Z3519,Z3519⟩⟩,⟨⟨Z616,(R Z4932 u79 79),Z616,Z616⟩,⟨(R u96 Z1648 96),Z5531,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2473 112),(R (R Z6426 u83 83) u116 116),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3769⟩,⟨⟨Z923,(R Z5057 u79 79),Z923,Z923⟩,⟨Z1933,Z5720,Z1933,Z1933⟩,⟨(R (R Z3023 u51 51) u57 57),Z6764,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4075⟩⟩,⟨⟨⟨Z192,Z4691,Z192,Z192⟩,⟨(R (R Z1304 u81 81) u121 121),Z5191,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨Z2179,(R Z6052 u83 83),Z2179,Z2179⟩,⟨Z3390,(R (R Z7266 u74 74) u116 116),Z3390,Z3390⟩⟩,⟨⟨Z382,Z4844,Z382,Z382⟩,⟨(R Z1514 u85 85),Z5330,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2339,Z6250,Z2339,Z2339⟩,⟨Z3615,Z7741,Z3615,Z3615⟩⟩,⟨⟨Z664,Z4969,Z664,Z664⟩,⟨(R (R Z1735 u2 2) u50 50),Z5562,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨Z2646,(R Z6528 u123 123),Z2646,Z2646⟩,Z3842⟩,⟨⟨Z1008,Z5080,Z1008,Z1008⟩,⟨(R u118 Z1969 118),Z5775,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z3121,(R Z6842 u116 116),Z3121,Z3121⟩,Z4147⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4744,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R Z1357 u74 74),(R Z5225 u79 79),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u99 Z2230 99),Z6106,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3436,Z7354,Z3436,Z3436⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4875,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1557 96),Z5368,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2364 48),Z6306,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3663,Z7802,Z3663,Z3663⟩⟩,⟨⟨Z697,Z4998,Z697,Z697⟩,⟨(R u115 (R u99 Z1808 99) 115),Z5597,(R u115 (R u99 Z1808 99) 115),(R u115 (R u99 Z1808 99) 115)⟩,⟨(R u55 Z2797 55),Z6602,(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z3869⟩,⟨⟨(R u21 Z1101 21),Z5107,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u48 Z2038 48),Z5852,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u118 Z3189 118),Z6985,(R u118 Z3189 118),(R u118 Z3189 118)⟩,(R Z4243 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4279,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u118 Z1140 118),Z5116,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u48 Z2047 48),Z5865,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u55 Z3222 55),(R Z7010 u116 116),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z283,Z4752,Z283,Z283⟩,⟨Z1375,(R Z5231 u79 79),Z1375,Z1375⟩,⟨(R u48 Z2247 48),(R Z6120 u83 83),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3446,Z7370,Z3446,Z3446⟩⟩,⟨⟨Z519,Z4888,Z519,Z519⟩,⟨(R u32 Z1573 32),Z5397,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2385 112),Z6322,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3674⟩,⟨⟨(R Z723 u74 74),Z5007,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1834,Z5618,Z1834,Z1834⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),(R Z6622 u123 123),(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩,Z3874⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z4415,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u32 Z1203 32),Z5149,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z5964 u74 74),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3318,Z7130,Z3318,Z3318⟩⟩,⟨⟨Z308,(R Z4779 u79 79),Z308,Z308⟩,⟨(R u32 Z1430 32),(R Z5269 u79 79),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2286 112),(R Z6170 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3496,Z7461,Z3496,Z3496⟩⟩,⟨⟨Z567,Z4912,Z567,Z567⟩,⟨(R u32 Z1632 32),Z5488,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2430 112),(R Z6380 u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3735⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5040,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1899,Z5692,Z1899,Z1899⟩,⟨Z2988,(R Z6712 u123 123),Z2988,Z2988⟩,Z4019⟩⟩,⟨⟨⟨Z181,Z4603,Z181,Z181⟩,⟨(R u96 Z1245 96),Z5178,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2154,Z6030,Z2154,Z2154⟩,⟨Z3351,(R Z7208 u74 74),Z3351,Z3351⟩⟩,⟨⟨Z354,Z4818,Z354,Z354⟩,⟨(R u21 Z1480 21),(R Z5302 u79 79),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2321,(R (R Z6212 u74 74) u116 116),Z2321,Z2321⟩,⟨Z3531,(R Z7605 u83 83),Z3531,Z3531⟩⟩,⟨⟨Z628,Z4939,Z628,Z628⟩,⟨(R u96 Z1653 96),Z5540,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2478 112),(R (R Z6444 u83 83) u123 123),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3800⟩,⟨⟨(R (R Z934 u81 81) u114 114),(R Z5064 u79 79),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1951,Z5744,Z1951,Z1951⟩,⟨Z3075,(R Z6777 u123 123),Z3075,Z3075⟩,Z4099⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4731,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1316,(R Z5198 u79 79),Z1316,Z1316⟩,⟨(R Z2187 u74 74),Z6074,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3397,Z7297,Z3397,Z3397⟩⟩,⟨⟨(R u65 Z443 65),Z4857,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1522 32),Z5337,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2344,(R Z6270 u116 116),Z2344,Z2344⟩,⟨Z3632,(R Z7748 u116 116),Z3632,Z3632⟩⟩,⟨⟨Z669,Z4980,Z669,Z669⟩,⟨Z1753,Z5573,Z1753,Z1753⟩,⟨(R u118 Z2774 118),Z6542,(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3854⟩,⟨⟨(R (R Z1038 u83 83) u116 116),Z5088,(R (R Z1038 u83 83) u116 116),(R (R Z1038 u83 83) u116 116)⟩,⟨(R u55 Z1997 55),Z5788,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨Z3147,(R Z6861 u123 123),Z3147,Z3147⟩,Z4179⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4335,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1160 21),Z5125,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u112 Z2061 112),Z5872,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3260 u123 123),(R Z7045 u74 74),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z289,Z4757,Z289,Z289⟩,⟨Z1385,(R Z5237 u79 79),Z1385,Z1385⟩,⟨(R u48 Z2255 48),Z6138,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3454,Z7376,Z3454,Z3454⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4897,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1579 32),Z5414,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2390 112),Z6338,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3697⟩,⟨⟨Z738,Z5015,Z738,Z738⟩,⟨Z1844,Z5638,Z1844,Z1844⟩,⟨(R (R Z2891 u116 116) u119 119),(R Z6630 u116 116),(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩,Z3878⟩⟩,⟨⟨⟨Z141,Z4467,Z141,Z141⟩,⟨(R u32 Z1216 32),Z5155,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2116,(R Z5978 u83 83),Z2116,Z2116⟩,⟨Z3322,Z7145,Z3322,Z3322⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4788,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1444 96),(R Z5273 u79 79),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2301,(R Z6178 u74 74),Z2301,Z2301⟩,⟨Z3503,(R Z7468 u116 116),Z3503,Z3503⟩⟩,⟨⟨Z580,Z4920,Z580,Z580⟩,⟨(R u32 Z1640 32),Z5505,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2456 48),Z6398,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3758⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5044,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1918 u97 97) u117 117),Z5697,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R (R Z2996 u114 114) u121 121),Z6741,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,Z4039⟩⟩,⟨⟨⟨Z185,Z4639,Z185,Z185⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5183,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2162,Z6038,Z2162,Z2162⟩,⟨Z3372,(R (R (R Z7221 u74 74) u83 83) u116 116),Z3372,Z3372⟩⟩,⟨⟨Z360,Z4825,Z360,Z360⟩,⟨Z1485,(R Z5306 u79 79),Z1485,Z1485⟩,⟨Z2330,(R (R Z6228 u74 74) u123 123),Z2330,Z2330⟩,⟨Z3557,Z7689,Z3557,Z3557⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4946,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1657 96),Z5545,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2482 112),Z6502,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3824⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z5069 u79 79),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u118 Z1956 118),Z5751,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R (R Z3100 u116 116) u123 123),Z6799,(R (R Z3100 u116 116) u123 123),(R (R Z3100 u116 116) u123 123)⟩,Z4115⟩⟩,⟨⟨⟨Z247,Z4736,Z247,Z247⟩,⟨Z1337,(R Z5207 u79 79),Z1337,Z1337⟩,⟨Z2205,Z6090,Z2205,Z2205⟩,⟨Z3418,Z7312,Z3418,Z3418⟩⟩,⟨⟨(R u65 Z450 65),Z4862,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1534 32),Z5353,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2350 48),(R Z6286 u123 123),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3652,(R (R Z7757 u116 116) u123 123),Z3652,Z3652⟩⟩,⟨⟨Z677,Z4988,Z677,Z677⟩,⟨(R (R Z1762 u97 97) u114 114),Z5580,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),(R Z6548 u116 116),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩,Z3860⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5095,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R u99 Z2014 99),Z5834,(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨(R (R Z3156 u117 117) u121 121),(R Z6909 u74 74),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩,(R Z4207 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4383,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u55 Z1167 55),Z5131,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u112 Z2070 112),(R Z5887 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7060,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z293,Z4762,Z293,Z293⟩,⟨(R (R Z1410 u83 83) u123 123),(R Z5247 u79 79),(R (R Z1410 u83 83) u123 123),(R (R Z1410 u83 83) u123 123)⟩,⟨(R u112 Z2269 112),(R Z6146 u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3462,Z7434,Z3462,Z3462⟩⟩,⟨⟨Z548,Z4903,Z548,Z548⟩,⟨(R u96 Z1599 96),Z5424,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2406 48),Z6346,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3704⟩,⟨⟨Z745,Z5020,Z745,Z745⟩,⟨(R u99 Z1851 99),Z5658,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2962,(R Z6648 u123 123),Z2962,Z2962⟩,Z3975⟩⟩,⟨⟨⟨Z161,Z4519,Z161,Z161⟩,⟨(R u96 Z1229 96),Z5160,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2133 u97 97) u121 121),Z5998,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3327,Z7151,Z3327,Z3327⟩⟩,⟨⟨Z336,Z4804,Z336,Z336⟩,⟨(R u96 Z1451 96),(R Z5287 u79 79),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2308,(R Z6190 u74 74),Z2308,Z2308⟩,⟨Z3512,Z7539,Z3512,Z3512⟩⟩,⟨⟨(R Z612 u74 74),(R Z4927 u79 79),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1645 96),Z5525,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2465 48),(R Z6418 u83 83),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3762⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5053,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1924,Z5707,Z1924,Z1924⟩,⟨Z3009,(R Z6757 u74 74),Z3009,Z3009⟩,Z4059⟩⟩,⟨⟨⟨Z189,Z4675,Z189,Z189⟩,⟨Z1283,Z5188,Z1283,Z1283⟩,⟨Z2168,Z6046,Z2168,Z2168⟩,⟨Z3384,(R Z7250 u74 74),Z3384,Z3384⟩⟩,⟨⟨Z378,Z4832,Z378,Z378⟩,⟨Z1508,Z5318,Z1508,Z1508⟩,⟨Z2335,Z6238,Z2335,Z2335⟩,⟨Z3579,Z7696,Z3579,Z3579⟩⟩,⟨⟨Z652,Z4960,Z652,Z652⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5559,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2487 112),Z6522,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3830⟩,⟨⟨Z993,Z5075,Z993,Z993⟩,⟨(R u118 Z1962 118),Z5768,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z3108,(R Z6815 u83 83),Z3108,Z3108⟩,Z4131⟩⟩,⟨⟨⟨Z267,Z4741,Z267,Z267⟩,⟨(R Z1354 u74 74),(R Z5217 u79 79),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u99 Z2217 99),Z6100,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3432,Z7343,Z3432,Z3432⟩⟩,⟨⟨Z472,Z4866,Z472,Z472⟩,⟨(R u96 Z1548 96),Z5360,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2361 48),Z6296,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3658,(R Z7797 u116 116),Z3658,Z3658⟩⟩,⟨⟨Z693,Z4994,Z693,Z693⟩,⟨(R u99 Z1798 99),Z5585,(R u99 Z1798 99),(R u99 Z1798 99)⟩,⟨(R u118 (R Z2786 u114 114) 118),(R Z6564 u123 123),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,Z3864⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5103,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z2030,Z5842,Z2030,Z2030⟩,⟨Z3181,(R Z6960 u83 83),Z3181,Z3181⟩,(R Z4231 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4399,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1198 u85 85) u119 119),Z5141,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u112 Z2076 112),Z5956,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7099 u83 83),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z297,(R Z4769 u79 79),Z297,Z297⟩,⟨(R u32 Z1419 32),(R Z5256 u79 79),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2279 112),(R Z6162 u123 123),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3488,(R Z7447 u116 116),Z3488,Z3488⟩⟩,⟨⟨Z562,Z4907,Z562,Z562⟩,⟨(R u96 Z1605 96),Z5459,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2410 48),Z6362,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3719⟩,⟨⟨Z749,Z5032,Z749,Z749⟩,⟨(R Z1893 u5 5),Z5669,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z6668 u116 116) u123 123),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3995⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4567,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1238 96),Z5174,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2138,(R Z6008 u116 116),Z2138,Z2138⟩,⟨Z3335,(R Z7181 u74 74),Z3335,Z3335⟩⟩,⟨⟨(R Z350 u79 79),Z4812,(R Z350 u79 79),(R Z350 u79 79)⟩,⟨(R u96 Z1458 96),(R Z5293 u79 79),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2316,(R Z6202 u74 74),Z2316,Z2316⟩,⟨Z3521,(R Z7580 u83 83),Z3521,Z3521⟩⟩,⟨⟨(R Z617 u74 74),(R Z4933 u79 79),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1649 96),Z5534,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2474 112),(R (R Z6428 u83 83) u116 116),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3771⟩,⟨⟨Z926,(R Z5058 u79 79),Z926,Z926⟩,⟨(R Z1945 u54 54),Z5727,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6769,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4083⟩⟩,⟨⟨⟨Z193,Z4707,Z193,Z193⟩,⟨(R (R Z1305 u81 81) u121 121),Z5192,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨Z2183,Z6058,Z2183,Z2183⟩,⟨Z3392,(R Z7269 u74 74),Z3392,Z3392⟩⟩,⟨⟨Z401,Z4848,Z401,Z401⟩,⟨Z1515,Z5332,Z1515,Z1515⟩,⟨Z2340,Z6252,Z2340,Z2340⟩,⟨Z3617,(R Z7742 u116 116),Z3617,Z3617⟩⟩,⟨⟨(R Z665 u79 79),Z4971,(R Z665 u79 79),(R Z665 u79 79)⟩,⟨(R (R Z1736 u2 2) u50 50),Z5563,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨Z2647,Z6530,Z2647,Z2647⟩,Z3848⟩,⟨⟨Z1014,Z5081,Z1014,Z1014⟩,⟨Z1972,Z5777,Z1972,Z1972⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z6846 u123 123),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩,Z4151⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4745,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R Z1358 u74 74),(R Z5227 u79 79),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u99 Z2233 99),Z6110,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3437,Z7355,Z3437,Z3437⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4876,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1558 96),Z5372,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2375 112),Z6308,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3665,(R Z7805 u116 116),Z3665,Z3665⟩⟩,⟨⟨Z706,Z4999,Z706,Z706⟩,⟨(R u99 Z1809 99),Z5601,(R u99 Z1809 99),(R u99 Z1809 99)⟩,⟨(R u55 Z2807 55),Z6603,(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z3870⟩,⟨⟨(R u21 Z1103 21),Z5108,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u48 Z2039 48),Z5858,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u118 Z3193 118),Z6993,(R u118 Z3193 118),(R u118 Z3193 118)⟩,(R Z4251 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4299,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u118 Z1141 118),Z5117,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u48 Z2048 48),Z5868,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3234,Z7013,Z3234,Z3234⟩⟩,⟨⟨Z284,Z4753,Z284,Z284⟩,⟨Z1376,(R Z5234 u79 79),Z1376,Z1376⟩,⟨(R u48 Z2248 48),Z6126,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3447,(R Z7371 u116 116),Z3447,Z3447⟩⟩,⟨⟨Z522,Z4889,Z522,Z522⟩,⟨(R u32 Z1575 32),Z5402,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2386 112),Z6324,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3675⟩,⟨⟨Z735,Z5011,Z735,Z735⟩,⟨(R Z1839 u35 35),Z5635,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨Z2840,(R Z6624 u123 123),Z2840,Z2840⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4419,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u32 Z1209 32),Z5150,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5966,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3319,(R Z7131 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z309,(R Z4783 u79 79),Z309,Z309⟩,⟨(R u32 Z1431 32),(R Z5270 u79 79),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2287 112),(R Z6172 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3498,(R Z7462 u116 116),Z3498,Z3498⟩⟩,⟨⟨Z568,Z4914,Z568,Z568⟩,⟨(R u32 Z1633 32),Z5494,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2432 112),Z6390,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3737⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5041,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1901,Z5693,Z1901,Z1901⟩,⟨Z2991,Z6715,Z2991,Z2991⟩,Z4027⟩⟩,⟨⟨⟨Z182,Z4611,Z182,Z182⟩,⟨(R u96 Z1247 96),Z5179,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2156,Z6032,Z2156,Z2156⟩,⟨Z3352,(R (R Z7209 u74 74) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z356,Z4819,Z356,Z356⟩,⟨(R u21 Z1481 21),(R Z5303 u79 79),(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2326,(R Z6222 u74 74),Z2326,Z2326⟩,⟨Z3533,(R (R Z7606 u83 83) u116 116),Z3533,Z3533⟩⟩,⟨⟨Z634,Z4940,Z634,Z634⟩,⟨(R u96 Z1654 96),Z5541,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2479 112),(R Z6446 u83 83),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3820⟩,⟨⟨Z941,(R Z5065 u79 79),Z941,Z941⟩,⟨(R u118 Z1953 118),Z5745,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z3077,Z6785,Z3077,Z3077⟩,Z4103⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4733,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1317,(R Z5200 u79 79),Z1317,Z1317⟩,⟨(R Z2188 u74 74),Z6076,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3399,Z7300,Z3399,Z3399⟩⟩,⟨⟨(R u65 Z446 65),Z4858,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u32 Z1531 32),Z5339,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2345,(R Z6272 u116 116),Z2345,Z2345⟩,⟨Z3635,Z7751,Z3635,Z3635⟩⟩,⟨⟨(R Z670 u79 79),Z4981,(R Z670 u79 79),(R Z670 u79 79)⟩,⟨Z1756,Z5574,Z1756,Z1756⟩,⟨(R u118 Z2775 118),Z6543,(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3855⟩,⟨⟨(R (R Z1039 u83 83) u116 116),Z5089,(R (R Z1039 u83 83) u116 116),(R (R Z1039 u83 83) u116 116)⟩,⟨(R Z1999 u35 35),Z5816,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z6863 u116 116),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩,Z4187⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4347,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u55 (R u21 Z1161 21) 55),Z5126,(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨(R u112 Z2064 112),Z5875,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3262 u119 119) u123 123),Z7053,(R (R Z3262 u119 119) u123 123),(R (R Z3262 u119 119) u123 123)⟩⟩,⟨⟨Z290,Z4758,Z290,Z290⟩,⟨(R Z1407 u83 83),(R Z5240 u79 79),(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨(R u48 Z2259 48),Z6140,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3455,(R Z7377 u116 116),Z3455,Z3455⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4899,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1580 32),Z5416,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2402 48),Z6340,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3699⟩,⟨⟨Z739,Z5016,Z739,Z739⟩,⟨(R u99 Z1845 99),Z5642,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2946,(R Z6632 u116 116),Z2946,Z2946⟩,Z3879⟩⟩,⟨⟨⟨Z158,Z4491,Z158,Z158⟩,⟨(R u32 Z1218 32),Z5156,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2122,Z5986,Z2122,Z2122⟩,⟨Z3324,(R Z7146 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4789,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1445 96),(R Z5277 u79 79),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2303,(R Z6180 u74 74),Z2303,Z2303⟩,⟨Z3505,Z7514,Z3505,Z3505⟩⟩,⟨⟨Z588,(R Z4921 u79 79),Z588,Z588⟩,⟨(R u32 Z1642 32),Z5508,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2457 48),Z6400,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3759⟩,⟨⟨Z883,Z5045,Z883,Z883⟩,⟨(R (R Z1920 u97 97) u117 117),Z5702,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z6748 u74 74),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,Z4047⟩⟩,⟨⟨⟨Z186,Z4647,Z186,Z186⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5184,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2164,Z6040,Z2164,Z2164⟩,⟨Z3373,(R Z7238 u74 74),Z3373,Z3373⟩⟩,⟨⟨Z366,Z4827,Z366,Z366⟩,⟨(R u21 Z1486 21),(R Z5309 u79 79),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2332,(R Z6230 u74 74),Z2332,Z2332⟩,⟨Z3559,Z7690,Z3559,Z3559⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4952,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1658 96),Z5547,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2483 112),Z6506,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3825⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z5072 u79 79),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1957,Z5752,Z1957,Z1957⟩,⟨(R Z3101 u123 123),(R Z6807 u83 83),(R Z3101 u123 123),(R Z3101 u123 123)⟩,Z4119⟩⟩,⟨⟨⟨Z261,Z4737,Z261,Z261⟩,⟨Z1338,(R Z5208 u79 79),Z1338,Z1338⟩,⟨Z2208,Z6092,Z2208,Z2208⟩,⟨Z3424,(R Z7318 u123 123),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z452 65),Z4863,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u32 Z1535 32),Z5356,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2352 48),(R Z6288 u123 123),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3653,(R Z7758 u116 116),Z3653,Z3653⟩⟩,⟨⟨Z678,Z4989,Z678,Z678⟩,⟨(R (R Z1763 u97 97) u114 114),Z5581,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),Z6558,(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩,Z3861⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5096,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R u99 Z2016 99),Z5837,(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨(R (R Z3157 u117 117) u121 121),Z6922,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩,(R Z4211 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4387,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1195 u83 83) u85 85),Z5132,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u112 Z2071 112),Z5895,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7061,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z294,Z4763,Z294,Z294⟩,⟨(R (R Z1411 u83 83) u123 123),(R Z5248 u79 79),(R (R Z1411 u83 83) u123 123),(R (R Z1411 u83 83) u123 123)⟩,⟨(R u112 Z2273 112),(R Z6148 u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3463,Z7437,Z3463,Z3463⟩⟩,⟨⟨(R Z559 u79 79),(R Z4904 u79 79),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u96 Z1600 96),Z5436,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2407 48),Z6348,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3706⟩,⟨⟨Z746,Z5022,Z746,Z746⟩,⟨(R u99 Z1853 99),Z5662,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2965,Z6650,Z2965,Z2965⟩,Z3979⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4527,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u96 Z1232 96),Z5168,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2134 u97 97) u121 121),Z6002,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z3328,(R Z7152 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R Z347 u79 79),Z4805,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R u96 Z1452 96),(R Z5288 u79 79),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2311,(R Z6192 u74 74),Z2311,Z2311⟩,⟨Z3515,(R Z7540 u116 116),Z3515,Z3515⟩⟩,⟨⟨(R Z613 u74 74),(R Z4929 u79 79),(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1646 96),Z5526,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2471 48),(R Z6420 u83 83),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3763⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5055,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1928,Z5712,Z1928,Z1928⟩,⟨Z3018,(R (R Z6758 u74 74) u116 116),Z3018,Z3018⟩,Z4067⟩⟩,⟨⟨⟨Z190,Z4679,Z190,Z190⟩,⟨Z1286,Z5189,Z1286,Z1286⟩,⟨Z2170,Z6048,Z2170,Z2170⟩,⟨Z3385,(R (R Z7255 u74 74) u123 123),Z3385,Z3385⟩⟩,⟨⟨Z379,Z4833,Z379,Z379⟩,⟨Z1511,Z5322,Z1511,Z1511⟩,⟨Z2337,(R Z6242 u83 83),Z2337,Z2337⟩,⟨Z3613,Z7705,Z3613,Z3613⟩⟩,⟨⟨Z654,Z4961,Z654,Z654⟩,⟨Z1712,Z5560,Z1712,Z1712⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z6524,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,Z3831⟩,⟨⟨Z999,Z5076,Z999,Z999⟩,⟨(R u118 Z1966 118),Z5770,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z3109,Z6840,Z3109,Z3109⟩,Z4135⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4742,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1355,(R Z5221 u79 79),Z1355,Z1355⟩,⟨(R u99 Z2224 99),(R Z6102 u74 74),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3433,Z7345,Z3433,Z3433⟩⟩,⟨⟨Z475,Z4868,Z475,Z475⟩,⟨(R u96 Z1549 96),Z5362,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2362 48),(R Z6298 u83 83),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3660,Z7800,Z3660,Z3660⟩⟩,⟨⟨Z694,Z4995,Z694,Z694⟩,⟨(R u115 (R u99 Z1799 99) 115),Z5586,(R u115 (R u99 Z1799 99) 115),(R u115 (R u99 Z1799 99) 115)⟩,⟨(R u55 Z2795 55),Z6566,(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z3866⟩,⟨⟨Z1095,Z5105,Z1095,Z1095⟩,⟨(R u48 Z2032 48),Z5848,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3182 u54 54),(R Z6963 u83 83),(R Z3182 u54 54),(R Z3182 u54 54)⟩,(R Z4235 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z4403,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R (R Z1199 u83 83) u119 119),Z5142,(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,⟨Z2083,Z5958,Z2083,Z2083⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7100 u83 83),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z298,(R Z4774 u79 79),Z298,Z298⟩,⟨(R u32 Z1420 32),(R Z5257 u79 79),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2280 112),(R Z6164 u123 123),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3489,Z7450,Z3489,Z3489⟩⟩,⟨⟨(R Z563 u79 79),Z4909,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u96 Z1607 96),Z5463,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2411 48),Z6370,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3721⟩,⟨⟨Z777,Z5036,Z777,Z777⟩,⟨(R (R Z1894 u5 5) u53 53),Z5671,(R (R Z1894 u5 5) u53 53),(R (R Z1894 u5 5) u53 53)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6672 u116 116),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3999⟩⟩,⟨⟨⟨Z173,Z4575,Z173,Z173⟩,⟨(R u96 Z1241 96),Z5175,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2144,Z6020,Z2144,Z2144⟩,⟨Z3337,(R (R Z7182 u74 74) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R Z351 u79 79),Z4814,(R Z351 u79 79),(R Z351 u79 79)⟩,⟨Z1466,(R Z5297 u79 79),Z1466,Z1466⟩,⟨Z2317,(R Z6206 u74 74),Z2317,Z2317⟩,⟨Z3522,(R Z7589 u83 83),Z3522,Z3522⟩⟩,⟨⟨Z618,(R Z4935 u79 79),Z618,Z618⟩,⟨(R u96 Z1650 96),Z5537,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2475 112),(R Z6438 u83 83),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3773⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R Z5061 u79 79),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1946,Z5731,Z1946,Z1946⟩,⟨Z3052,Z6771,Z3052,Z3052⟩,Z4087⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4711,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1306 u81 81) u121 121),(R Z5193 u79 79),(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨(R Z2184 u74 74),Z6062,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3393,(R (R Z7270 u74 74) u123 123),Z3393,Z3393⟩⟩,⟨⟨Z403,Z4850,Z403,Z403⟩,⟨(R Z1516 u85 85),Z5333,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2341,Z6254,Z2341,Z2341⟩,⟨Z3618,Z7745,Z3618,Z3618⟩⟩,⟨⟨(R Z666 u79 79),Z4973,(R Z666 u79 79),(R Z666 u79 79)⟩,⟨(R (R Z1737 u2 2) u50 50),Z5564,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨Z2648,Z6532,Z2648,Z2648⟩,Z3849⟩,⟨⟨Z1015,Z5082,Z1015,Z1015⟩,⟨Z1977,Z5784,Z1977,Z1977⟩,⟨(R (R Z3130 u53 53) u57 57),Z6856,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z4155⟩⟩,⟨⟨⟨Z276,Z4746,Z276,Z276⟩,⟨(R Z1359 u74 74),(R Z5228 u79 79),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R Z2238 u123 123),Z6112,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3439,(R Z7356 u116 116),Z3439,Z3439⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4878,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1559 96),Z5375,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2376 112),Z6310,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3668,(R (R Z7806 u116 116) u123 123),Z3668,Z3668⟩⟩,⟨⟨(R Z719 u74 74),Z5000,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u115 (R u99 Z1811 99) 115),Z5602,(R u115 (R u99 Z1811 99) 115),(R u115 (R u99 Z1811 99) 115)⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),(R Z6606 u116 116),(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩,Z3871⟩,⟨⟨(R Z1121 u54 54),Z5109,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u48 Z2041 48),Z5859,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u118 Z3201 118),Z6994,(R u118 Z3201 118),(R u118 Z3201 118)⟩,Z4259⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4303,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1142 u85 85),Z5120,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u48 Z2050 48),Z5870,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3258 u119 119) u123 123),(R Z7014 u123 123),(R (R Z3258 u119 119) u123 123),(R (R Z3258 u119 119) u123 123)⟩⟩,⟨⟨Z287,Z4754,Z287,Z287⟩,⟨Z1380,(R Z5235 u79 79),Z1380,Z1380⟩,⟨(R u48 Z2253 48),Z6128,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3451,Z7374,Z3451,Z3451⟩⟩,⟨⟨Z531,Z4892,Z531,Z531⟩,⟨(R u32 Z1577 32),Z5406,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2387 112),(R Z6326 u116 116),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3677⟩,⟨⟨Z736,Z5013,Z736,Z736⟩,⟨(R Z1840 u35 35),Z5636,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u55 Z2846 55),Z6626,(R u55 Z2846 55),(R u55 Z2846 55)⟩,Z3876⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z4443,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u32 Z1210 32),Z5151,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2110,Z5970,Z2110,Z2110⟩,⟨Z3320,(R Z7135 u123 123),Z3320,Z3320⟩⟩,⟨⟨Z310,Z4784,Z310,Z310⟩,⟨(R u32 Z1432 32),(R Z5271 u79 79),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2292,(R Z6174 u74 74),Z2292,Z2292⟩,⟨Z3500,Z7465,Z3500,Z3500⟩⟩,⟨⟨Z569,Z4915,Z569,Z569⟩,⟨(R u32 Z1636 32),Z5497,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2433 112),Z6392,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3741⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5042,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1906,Z5694,Z1906,Z1906⟩,⟨(R (R Z2993 u114 114) u121 121),Z6723,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,Z4031⟩⟩,⟨⟨⟨Z183,Z4619,Z183,Z183⟩,⟨Z1254,Z5181,Z1254,Z1254⟩,⟨Z2158,(R Z6034 u74 74),Z2158,Z2158⟩,⟨Z3353,(R (R Z7213 u74 74) u123 123),Z3353,Z3353⟩⟩,⟨⟨Z357,Z4821,Z357,Z357⟩,⟨(R u21 Z1483 21),(R Z5304 u79 79),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2327,(R Z6224 u74 74),Z2327,Z2327⟩,⟨Z3553,(R Z7609 u83 83),Z3553,Z3553⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4941,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1655 96),Z5543,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2480 112),(R Z6448 u83 83),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3821⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z5066 u79 79),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1954,Z5746,Z1954,Z1954⟩,⟨Z3078,(R Z6793 u83 83),Z3078,Z3078⟩,Z4107⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4734 u79 79),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1327,(R Z5202 u79 79),Z1327,Z1327⟩,⟨Z2189,(R Z6078 u116 116),Z2189,Z2189⟩,⟨Z3412,(R Z7301 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z447 65),Z4860,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1532 32),Z5342,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2348,Z6282,Z2348,Z2348⟩,⟨Z3639,(R Z7752 u123 123),Z3639,Z3639⟩⟩,⟨⟨Z671,Z4984,Z671,Z671⟩,⟨(R (R Z1759 u97 97) u114 114),Z5576,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u118 Z2776 118),Z6544,(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3857⟩,⟨⟨(R (R Z1040 u83 83) u116 116),Z5093,(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨(R u99 Z2004 99),Z5819,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨(R (R Z3153 u117 117) u121 121),Z6893,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩,(R Z4191 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z4375,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u21 Z1162 21),Z5127,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u112 Z2065 112),Z5879,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3264,Z7057,Z3264,Z3264⟩⟩,⟨⟨Z291,Z4760,Z291,Z291⟩,⟨(R (R Z1408 u83 83) u123 123),(R Z5241 u79 79),(R (R Z1408 u83 83) u123 123),(R (R Z1408 u83 83) u123 123)⟩,⟨(R u48 Z2260 48),Z6142,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3456,(R (R Z7386 u116 116) u123 123),Z3456,Z3456⟩⟩,⟨⟨Z541,Z4900,Z541,Z541⟩,⟨(R u32 Z1581 32),Z5417,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2403 48),(R Z6342 u123 123),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3701⟩,⟨⟨Z740,Z5017,Z740,Z740⟩,⟨(R u99 Z1846 99),Z5649,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2958,Z6644,Z2958,Z2958⟩,Z3880⟩⟩,⟨⟨⟨Z159,Z4503,Z159,Z159⟩,⟨(R u32 Z1219 32),Z5157,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2130 u97 97) u121 121),Z5990,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3325,Z7149,Z3325,Z3325⟩⟩,⟨⟨Z329,Z4791,Z329,Z329⟩,⟨(R u96 Z1446 96),(R Z5280 u79 79),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2306,(R (R Z6182 u74 74) u83 83),Z2306,Z2306⟩,⟨Z3506,Z7523,Z3506,Z3506⟩⟩,⟨⟨Z590,(R Z4923 u79 79),Z590,Z590⟩,⟨(R u96 Z1643 96),Z5521,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2461 48),(R Z6408 u83 83),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3760⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5046,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R (R Z1922 u97 97) u117 117),Z5704,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z3005,(R Z6750 u74 74),Z3005,Z3005⟩,Z4051⟩⟩,⟨⟨⟨Z187,Z4663,Z187,Z187⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5185,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2165,Z6042,Z2165,Z2165⟩,⟨Z3375,(R Z7241 u74 74),Z3375,Z3375⟩⟩,⟨⟨Z375,Z4828,Z375,Z375⟩,⟨Z1502,(R Z5311 u79 79),Z1502,Z1502⟩,⟨Z2333,Z6234,Z2333,Z2333⟩,⟨Z3560,(R Z7691 u116 116),Z3560,Z3560⟩⟩,⟨⟨Z650,Z4953,Z650,Z650⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5548,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2484 112),(R Z6510 u116 116),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3827⟩,⟨⟨Z989,Z5073,Z989,Z989⟩,⟨(R u118 Z1958 118),Z5761,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R (R Z3103 u116 116) u123 123),(R Z6810 u83 83),(R (R Z3103 u116 116) u123 123),(R (R Z3103 u116 116) u123 123)⟩,(R Z4123 u79 79)⟩⟩,⟨⟨⟨Z262,Z4738,Z262,Z262⟩,⟨Z1340,(R Z5211 u79 79),Z1340,Z1340⟩,⟨(R Z2211 u35 35),(R Z6094 u123 123),(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z3427,(R Z7322 u83 83),Z3427,Z3427⟩⟩,⟨⟨(R Z455 u74 74),Z4864,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u96 Z1546 96),Z5357,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2359 48),Z6290,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3654,Z7767,Z3654,Z3654⟩⟩,⟨⟨Z679,Z4991,Z679,Z679⟩,⟨(R u99 Z1796 99),Z5582,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),Z6560,(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩,Z3862⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5097,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R u99 Z2021 99),Z5839,(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨Z3158,(R Z6926 u116 116),Z3158,Z3158⟩,(R Z4219 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4391,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z5137,(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨(R u112 Z2073 112),Z5915,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7080 u123 123),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z295,Z4765,Z295,Z295⟩,⟨(R (R Z1412 u83 83) u123 123),(R Z5250 u79 79),(R (R Z1412 u83 83) u123 123),(R (R Z1412 u83 83) u123 123)⟩,⟨(R u112 Z2274 112),Z6158,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3465,Z7445,Z3465,Z3465⟩⟩,⟨⟨(R Z560 u79 79),Z4905,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u96 Z1602 96),Z5453,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2408 48),(R Z6350 u83 83),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3708⟩,⟨⟨Z747,Z5029,Z747,Z747⟩,⟨(R Z1870 u116 116),Z5666,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6664 u116 116),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,(R Z3983 u79 79)⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4531,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u96 Z1235 96),Z5171,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2135 u97 97) u121 121),Z6004,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3331,(R Z7174 u74 74),Z3331,Z3331⟩⟩,⟨⟨(R Z348 u79 79),Z4806,(R Z348 u79 79),(R Z348 u79 79)⟩,⟨(R u96 Z1456 96),(R Z5291 u79 79),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2312,(R Z6194 u74 74),Z2312,Z2312⟩,⟨Z3517,Z7543,Z3517,Z3517⟩⟩,⟨⟨(R Z614 u74 74),(R Z4931 u79 79),(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1647 96),Z5529,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2472 112),(R Z6422 u83 83),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3764⟩,⟨⟨Z920,Z5056,Z920,Z920⟩,⟨Z1931,Z5718,Z1931,Z1931⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z6762 u74 74) u123 123),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z4071⟩⟩,⟨⟨⟨Z191,Z4683,Z191,Z191⟩,⟨Z1292,Z5190,Z1292,Z1292⟩,⟨Z2176,(R Z6050 u83 83),Z2176,Z2176⟩,⟨Z3388,(R Z7265 u74 74),Z3388,Z3388⟩⟩,⟨⟨Z380,Z4839,Z380,Z380⟩,⟨(R Z1513 u85 85),Z5328,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2338,(R Z6244 u83 83),Z2338,Z2338⟩,⟨Z3614,(R Z7706 u116 116),Z3614,Z3614⟩⟩,⟨⟨Z663,Z4967,Z663,Z663⟩,⟨Z1723,Z5561,Z1723,Z1723⟩,⟨Z2645,(R Z6526 u123 123),Z2645,Z2645⟩,Z3832⟩,⟨⟨Z1005,Z5078,Z1005,Z1005⟩,⟨(R u118 Z1967 118),Z5772,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z3115,Z6841,Z3115,Z3115⟩,Z4139⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4743,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R Z1356 u74 74),(R Z5223 u79 79),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u99 Z2226 99),(R Z6104 u74 74),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3434,(R Z7351 u123 123),Z3434,Z3434⟩⟩,⟨⟨Z478,Z4869,Z478,Z478⟩,⟨(R u96 Z1556 96),Z5363,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2363 48),(R Z6300 u83 83),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3661,(R Z7801 u123 123),Z3661,Z3661⟩⟩,⟨⟨Z695,Z4996,Z695,Z695⟩,⟨(R u115 (R u99 Z1801 99) 115),Z5592,(R u115 (R u99 Z1801 99) 115),(R u115 (R u99 Z1801 99) 115)⟩,⟨(R u55 Z2796 55),Z6601,(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z3868⟩,⟨⟨(R u21 Z1098 21),Z5106,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u48 Z2035 48),Z5849,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z3184 u54 54),(R Z6964 u83 83),(R Z3184 u54 54),(R Z3184 u54 54)⟩,(R Z4239 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4407,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z1200 u83 83) u85 85) u119 119),Z5146,(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨(R Z2105 u9 9),Z5960,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7118,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z299,(R Z4775 u79 79),Z299,Z299⟩,⟨(R u32 Z1425 32),(R Z5263 u79 79),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2281 112),Z6166,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3491,(R Z7451 u123 123),Z3491,Z3491⟩⟩,⟨⟨(R Z564 u79 79),Z4910,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u32 Z1628 32),Z5473,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2428 112),Z6374,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3724⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5038,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1896 u5 5) u53 53),Z5684,(R (R Z1896 u5 5) u53 53),(R (R Z1896 u5 5) u53 53)⟩,⟨Z2984,(R Z6704 u123 123),Z2984,Z2984⟩,Z4003⟩⟩,⟨⟨⟨Z174,Z4579,Z174,Z174⟩,⟨(R u96 Z1242 96),Z5176,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2145,(R Z6022 u123 123),Z2145,Z2145⟩,⟨Z3339,(R Z7191 u74 74),Z3339,Z3339⟩⟩,⟨⟨(R Z352 u79 79),Z4816,(R Z352 u79 79),(R Z352 u79 79)⟩,⟨(R u21 Z1474 21),(R Z5298 u79 79),(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2318,(R Z6208 u74 74),Z2318,Z2318⟩,⟨Z3524,(R Z7590 u83 83),Z3524,Z3524⟩⟩,⟨⟨Z621,(R Z4936 u79 79),Z621,Z621⟩,⟨(R u96 Z1651 96),Z5538,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2476 112),(R Z6440 u83 83),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3774⟩,⟨⟨(R (R Z932 u81 81) u114 114),(R Z5062 u79 79),(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R Z1948 u54 54),Z5733,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z3054,Z6772,Z3054,Z3054⟩,Z4091⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4719,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1307,(R Z5194 u79 79),Z1307,Z1307⟩,⟨(R Z2185 u74 74),Z6064,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3394,(R (R Z7272 u74 74) u116 116),Z3394,Z3394⟩⟩,⟨⟨Z404,Z4852,Z404,Z404⟩,⟨(R Z1517 u85 85),Z5334,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2342,Z6262,Z2342,Z2342⟩,⟨Z3619,(R Z7746 u123 123),Z3619,Z3619⟩⟩,⟨⟨(R Z667 u79 79),Z4978,(R Z667 u79 79),(R Z667 u79 79)⟩,⟨Z1749,Z5565,Z1749,Z1749⟩,⟨(R (R Z2649 u50 50) u51 51),Z6538,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3852⟩,⟨⟨(R Z1036 u83 83),Z5086,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z1981,Z5785,Z1981,Z1981⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z6857 u116 116),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z4171⟩⟩,⟨⟨⟨Z277,Z4749,Z277,Z277⟩,⟨Z1360,(R Z5229 u79 79),Z1360,Z1360⟩,⟨Z2242,Z6114,Z2242,Z2242⟩,⟨Z3441,(R Z7360 u123 123),Z3441,Z3441⟩⟩,⟨⟨Z512,Z4884,Z512,Z512⟩,⟨(R u96 Z1560 96),Z5381,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2377 112),Z6318,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3670,(R Z7815 u123 123),Z3670,Z3670⟩⟩,⟨⟨(R Z720 u74 74),Z5001,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u99 (R Z1813 u97 97) 99),Z5603,(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),(R Z6608 u116 116),(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩,Z3872⟩,⟨⟨(R u118 Z1134 118),Z5111,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u48 Z2044 48),Z5861,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3207,(R Z6995 u116 116),Z3207,Z3207⟩,Z4267⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26502 ok26502)
