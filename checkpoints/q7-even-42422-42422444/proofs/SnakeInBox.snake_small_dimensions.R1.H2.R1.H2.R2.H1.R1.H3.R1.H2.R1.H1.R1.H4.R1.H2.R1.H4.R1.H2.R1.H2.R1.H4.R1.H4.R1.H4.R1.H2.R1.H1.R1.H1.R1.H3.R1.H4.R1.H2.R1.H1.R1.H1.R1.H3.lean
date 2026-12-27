import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s31582 : Store4 := (node (node (node (node (node (node (lf 1335435) (lf 1135026963804553306) (lf 1335435) (lf 1335435)) (node (lf 168229171806259) (lf 9003056024455457079316) (lf 168229171806259) (lf 168229171806259)) (lf 5973401685) (lf 3277077)) (node (node (lf 1187857) (lf 8043618181331607306286) (lf 1187857) (lf 1187857)) (node (lf 12416639157) (lf 9002758795676143108132) (lf 12416639157) (lf 12416639157)) (lf 66528037642281) (lf 3227987)) (node (node (lf 981886983818403978) (lf 115458116829196) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 96718788214909369626001440) (lf 9224281855247157641254) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 16175136944) (lf 954870333050617872)) (node (node (lf 11342766245) (lf 7748515294555805351950) (lf 11342766245) (lf 11342766245)) (node (lf 5436448837) (lf 9003056040948131495986) (lf 5436448837) (lf 5436448837)) (lf 2056315) (lf 1116987276527599660))) (node (node (node (lf 10403029131) (lf 6862891440528599253016) (lf 10403029131) (lf 10403029131)) (node (lf 101716973740181) (lf 9224119719063502241818) (lf 101716973740181) (lf 101716973740181)) (lf 16846119123) (lf 3490077)) (node (node (lf 10182981059645553180693) (lf 11006148641) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 11585104751533025091610) (lf 7748515306650433257508) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 1117020815994978472) (lf 3195235)) (node (node (lf 12684861581) (lf 9002920912068589207564) (lf 12684861581) (lf 12684861581)) (node (lf 178126521434181) (lf 111063828348996) (lf 178126521434181) (lf 178126521434181)) (lf 68727329169461) (lf 981891931351760920)) (node (node (lf 3288703013) (lf 9224480000436622770190) (lf 3288703013) (lf 3288703013)) (node (lf 130855776895174) (lf 9224281872839343685702) (lf 130855776895174) (lf 130855776895174)) (lf 9372081034555501134010) (lf 981891933230809140))) (node (node (node (lf 112709673787531) (lf 9150548914451132366872) (lf 112709673787531) (lf 112709673787531)) (node (lf 9002857885867424759972) (lf 9076599809669085937690) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1745053) (lf 3195187)) (node (node (lf 14362591384) (lf 1108000964973576225) (lf 14362591384) (lf 14362591384)) (node (lf 4094124061) (lf 97867675353126) (lf 4094124061) (lf 4094124061)) (lf 8389533773) (lf 3277173)) (node (node (lf 1368227) (lf 9224065669270903930894) (lf 1368227) (lf 1368227)) (node (lf 118211393167559) (lf 130855440597066) (lf 118211393167559) (lf 118211393167559)) (lf 9298276040562678857908) (lf 1080953531236483100)) (node (node (lf 131403519221927) (lf 9002749779680795328532) (lf 131403519221927) (lf 131403519221927)) (lf 1089988771796639938) (lf 115457138711704186097745982) (lf 1135009371618508858))) (node (node (node (lf 5301985295) (lf 9150539909450900865052) (lf 5301985295) (lf 5301985295)) (node (lf 12819292339) (lf 9002956948562189631514) (lf 12819292339) (lf 12819292339)) (lf 1876163) (lf 3227973)) (node (node (lf 50031738740763) (lf 9224065668171392303116) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341815) (lf 9224173768856100552742) (lf 4228341815) (lf 4228341815)) (lf 140203907735759) (lf 3309947)) (node (node (lf 3691323431) (lf 108861181181966) (lf 3691323431) (lf 3691323431)) (node (lf 12175328519692063703115) (lf 135256305746036) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 1144050661371822262) (lf 954870334661230632)) (node (node (lf 7583703081) (lf 134150351650836) (lf 7583703081) (lf 7583703081)) (lf 134704470319253) (lf 3252619) (lf 1135020366734786638)))) (node (node (node (node (lf 581647) (lf 1144052854756982908) (lf 581647) (lf 581647)) (node (lf 1089971177462849698) (lf 6567779565245240213530) (lf 1089971177462849698) (lf 1089971177462849698)) (lf 8120901717) (lf 3408153)) (node (node (lf 9731956877) (lf 8855355991966666555450) (lf 9731956877) (lf 9731956877)) (node (lf 12416622761) (lf 111061680865316) (lf 12416622761) (lf 12416622761)) (lf 1621361844068098088) (lf 3391829)) (node (node (lf 10478020867438799962132) (lf 135249326424076) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1548473) (lf 9224443984833743274022) (lf 1548473) (lf 1548473)) (lf 16443662515) (lf 734172511369134104)) (node (node (lf 12416524455) (lf 7748542316153569624078) (lf 12416524455) (lf 12416524455)) (node (lf 13758980237) (lf 7748542345840383574084) (lf 13758980237) (lf 13758980237)) (lf 69827243499579) (lf 927848737299611694))) (node (node (node (lf 13624369291) (lf 9150287705672744402968) (lf 13624369291) (lf 13624369291)) (node (lf 134702859460787) (lf 111061009776666) (lf 134702859460787) (lf 134702859460787)) (lf 16846119067) (lf 3195173)) (node (node (lf 117108525703317) (lf 13154394180) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015911276699) (lf 7748524313849688014884) (lf 105015911276699) (lf 105015911276699)) (lf 1007723) (lf 3342691)) (node (node (lf 86441664369572614550798350) (lf 7748299121773691174926) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 125908377247941) (lf 134153572876356) (lf 125908377247941) (lf 125908377247941)) (lf 1675407238955171892) (lf 774708756574732316)) (node (node (lf 103915460010125) (lf 7231817312605183361044) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465225) (lf 9224317903835385970762) (lf 5436465225) (lf 5436465225)) (lf 9372076526007534436538) (lf 918834390481076278))) (node (node (node (lf 112711552868493) (lf 6862900449926877265948) (lf 112711552868493) (lf 112711552868493)) (node (lf 9002857885867424645268) (lf 7748515301152875118618) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1135026967093543068) (lf 3326259)) (node (node (lf 1253401) (lf 7748272099076415275020) (lf 1253401) (lf 1253401)) (node (lf 8389107757) (lf 115459861659686) (lf 8389107757) (lf 8389107757)) (lf 1639378441600843852) (lf 3211639)) (node (node (lf 160531650773029) (lf 7748371179367729233934) (lf 160531650773029) (lf 160531650773029)) (node (lf 1646665) (lf 127557442535506) (lf 1646665) (lf 1646665)) (lf 66528440148023) (lf 774708756708950046)) (node (node (lf 131403384938639) (lf 7231871355800711905300) (lf 131403384938639) (lf 131403384938639)) (lf 64327403610195) (lf 140204578824383) (lf 963880282359513160))) (node (node (node (lf 113809185431691) (lf 7822230222052832739358) (lf 113809185431691) (lf 113809185431691)) (node (lf 16577388723) (lf 9003056027753991962650) (lf 16577388723) (lf 16577388723)) (lf 1925283) (lf 3162439)) (node (node (lf 1270064576834289691) (lf 7231862344203410636812) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 8523341871) (lf 8560172046994641551398) (lf 8523341871) (lf 8523341871)) (lf 140203773255855) (lf 3441021)) (node (node (lf 95668787273890) (lf 130851414065166) (lf 95668787273890) (lf 95668787273890)) (node (lf 113813212455051) (lf 7748515314347014651954) (lf 113813212455051) (lf 113813212455051)) (lf 66528440393833) (lf 810742501865848876)) (node (node (lf 11879702673) (lf 7305712375291212873748) (lf 11879702673) (lf 11879702673)) (lf 134704470204565) (lf 3449251) (lf 1080980471888609364)))) (node (node (node (node (lf 13490266257) (lf 7526956208386795044880) (lf 13490266257) (lf 13490266257)) (node (lf 31339638579237) (lf 7748371185964799000602) (lf 31339638579237) (lf 31339638579237)) (lf 52232909905995) (lf 3244315)) (node (node (lf 96766755192972) (lf 9371927876426256826426) (lf 96766755192972) (lf 96766755192972)) (node (lf 16711622825) (lf 134151425392676) (lf 16711622825) (lf 16711622825)) (lf 136904835899561) (lf 3318163)) (node (node (lf 103914386186389) (lf 7453286323483111211020) (lf 103914386186389) (lf 103914386186389)) (node (lf 1614019) (lf 111062620389426) (lf 1614019) (lf 1614019)) (lf 16846315731) (lf 774708756306296856)) (node (node (lf 128104984289445) (lf 8560235084195285319694) (lf 128104984289445) (lf 128104984289445)) (node (lf 61028197556295) (lf 9224281871739832057924) (lf 61028197556295) (lf 61028197556295)) (lf 13946306040904549089338) (lf 1135002774548742190))) (node (node (node (lf 42333143965709) (lf 6862900447727854010392) (lf 42333143965709) (lf 42333143965709)) (node (lf 101716973625493) (lf 134150754304026) (lf 101716973625493) (lf 101716973625493)) (lf 138003407790235) (lf 3326245)) (node (node (lf 116558702772373) (lf 13557047370) (lf 116558702772373) (lf 116558702772373)) (node (lf 855787295844221082) (lf 8781559996377811468324) (lf 855787295844221082) (lf 855787295844221082)) (lf 8255266891) (lf 3178861)) (node (node (lf 105014032031887) (lf 6051225688587089690638) (lf 105014032031887) (lf 105014032031887)) (node (lf 1026937276696404162) (lf 115462009143366) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 136905641205941) (lf 837759151358033948)) (node (node (lf 103365905588364) (lf 9076491719979493965844) (lf 103365905588364) (lf 103365905588364)) (node (lf 1728595) (lf 9076897073632771997770) (lf 1728595) (lf 1728595)) (lf 16980599029) (lf 918836589504331834))) (node (node (node (lf 918828892453707914) (lf 9371657643955939688476) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 65424633258023) (lf 7453376403172240179226) (lf 65424633258023) (lf 65424633258023)) (lf 6376054863) (lf 3522875)) (node (node (lf 10330573028833030774804) (lf 7231790286609372577804) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12685107357) (lf 135251071254566) (lf 12685107357) (lf 12685107357)) (lf 1957999) (lf 3408249)) (node (node (lf 125906229469349) (lf 7305658328797149446158) (lf 125906229469349) (lf 125906229469349)) (node (lf 128106595147973) (lf 137453047332946) (lf 128106595147973) (lf 128106595147973)) (lf 1684412239320891446) (lf 927848736225869854)) (node (node (lf 1071953480082833550) (lf 9002758786880050085908) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 64327135043605) (lf 140204511772862) (lf 981896879892283468))) (node (node (node (lf 113810124955787) (lf 9150395803058917769260) (lf 113810124955787) (lf 113810124955787)) (node (lf 9076653869361651925158) (lf 9224443978236673507354) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16443580645) (lf 3162443)) (node (node (lf 120409073885339) (lf 6567788564747913576460) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325087) (lf 7453376409769309945894) (lf 12819325087) (lf 12819325087)) (lf 1144045712696787118) (lf 3539327)) (node (node (lf 26940786663461) (lf 7231925395697705566222) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634004080183119200394) (lf 7748524321546269409330) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 136905775554793) (lf 918841537910636588)) (node (node (lf 16174686381) (lf 9002812830075578630164) (lf 16174686381) (lf 16174686381)) (lf 12617996333166656897094) (lf 3178765) (lf 981902377450422358)))) (node (node (node (node (lf 13423149200) (lf 7822131135164449013776) (lf 13423149200) (lf 13423149200)) (node (lf 64324987412501) (lf 9224110711864247484442) (lf 64324987412501) (lf 64324987412501)) (lf 67626072694811) (lf 3375389)) (node (node (lf 46732801155093) (lf 9932382228) (lf 46732801155093) (lf 46732801155093)) (node (lf 67624059232307) (lf 7453286336677250744356) (lf 67624059232307) (lf 67624059232307)) (lf 136904835670185) (lf 3490145)) (node (node (lf 12684861595) (lf 9224254819355742208012) (lf 12684861595) (lf 12684861595)) (node (lf 1613893) (lf 134152364916786) (lf 1613893) (lf 1613893)) (lf 2007157) (lf 918823944382414872)) (node (node (lf 15637815465) (lf 9076870019049658892302) (lf 15637815465) (lf 15637815465)) (node (lf 131405532717255) (lf 7748542346939895201862) (lf 131405532717255) (lf 131405532717255)) (lf 140204578791643) (lf 954862087988478004))) (node (node (node (lf 1207006484530069517) (lf 6715371531134182948888) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 134702859460773) (lf 7305712378589747757082) (lf 134702859460773) (lf 134702859460773)) (lf 2072795) (lf 3359023)) (node (node (lf 14429708441) (lf 15972810785) (lf 14429708441) (lf 14429708441)) (node (lf 1126004372998078618) (lf 9002956954059747770404) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 137454927306954) (lf 3285391)) (node (node (lf 270365) (lf 7748326143371455447054) (lf 270365) (lf 270365)) (node (lf 5302198343) (lf 135253218738246) (lf 5302198343) (lf 5302198343)) (lf 9298276040563618513076) (lf 954852741669879836)) (node (node (lf 11142328850567662002190) (lf 7231862348601457147924) (lf 11142328850567662002190) (lf 11142328850567662002190)) (lf 185823505580115) (lf 2089087) (lf 981886984287633466))) (node (node (node (lf 25840603766799) (lf 9297933718055750565916) (lf 25840603766799) (lf 25840603766799)) (node (lf 135802102669491) (lf 9076689881661633511450) (lf 135802102669491) (lf 135802102669491)) (lf 12987084340326780502048) (lf 3506497)) (node (node (lf 1269787) (lf 6125012663782550487052) (lf 1269787) (lf 1269787)) (node (lf 16980091061) (lf 7748434242956652068902) (lf 16980091061) (lf 16980091061)) (lf 13503584177088541573198) (lf 3187075)) (node (node (lf 1026919682362613922) (lf 8781397854696597929998) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 127556839325892) (lf 137454523727976) (lf 127556839325892) (lf 127556839325892)) (lf 136905775308983) (lf 774711505823563816)) (node (node (lf 3288719405) (lf 111060607123476) (lf 3288719405) (lf 3288719405)) (lf 16443416787) (lf 1056893) (lf 1144026466477916236))) (node (node (node (lf 927828394321764490) (lf 9150539918246993887276) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3825639465) (lf 91270471270436) (lf 3825639465) (lf 3825639465)) (lf 16443547813) (lf 3293515)) (node (node (lf 120409073868939) (lf 97865930522636) (lf 120409073868939) (lf 120409073868939)) (node (lf 17114325175) (lf 7748542329347709157414) (lf 17114325175) (lf 17114325175)) (lf 111225898279995991730552880) (lf 774708755769425936)) (node (node (lf 10920724719606218145828) (lf 8781451897892126474254) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 5436448843) (lf 9076707909254282559538) (lf 5436448843) (lf 5436448843)) (lf 1121531563521933496) (lf 963864889196724268)) (node (node (lf 1466419) (lf 7748542319452104507412) (lf 1466419) (lf 1466419)) (lf 14430134471) (lf 3457297) (lf 1080983768276009050))))) (node (node (node (node (node (lf 1597579) (lf 1144034163059310682) (lf 1597579) (lf 1597579)) (node (lf 102816619602099) (lf 9224443974938138624020) (lf 102816619602099) (lf 102816619602099)) (lf 5973401673) (lf 3293461)) (node (node (lf 82209907429036952849072140) (lf 8043618184630142189620) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639145) (lf 97867541135396) (lf 12416639145) (lf 12416639145)) (lf 62129453998121) (lf 3277139)) (node (node (lf 981886983952621706) (lf 127552744914956) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1564861) (lf 9002956955159259398182) (lf 1564861) (lf 1564861)) (lf 16577896691) (lf 981874338628845584)) (node (node (lf 128104447402149) (lf 9224254820455253835790) (lf 128104447402149) (lf 128104447402149)) (node (lf 5167947789) (lf 9224443991430813040690) (lf 5167947789) (lf 5167947789)) (lf 69827377979483) (lf 1135001675037114412))) (node (node (node (lf 13624254603) (lf 7822122132363240767512) (lf 13624254603) (lf 13624254603)) (node (lf 134702591025331) (lf 97866870046746) (lf 134702591025331) (lf 134702591025331)) (lf 14698569883) (lf 3359007)) (node (node (lf 1243039680132481045) (lf 11140382753) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 103916399648923) (lf 9002893903664964468772) (lf 103916399648923) (lf 103916399648923)) (lf 1117024664621220008) (lf 3228003)) (node (node (lf 846763051944411276) (lf 9224281840953506480140) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 178126521466949) (lf 115461874925636) (lf 178126521466949) (lf 178126521466949)) (lf 1675407239156768852) (lf 1134996726496591896)) (node (node (lf 3020201997) (lf 6051225691885624573972) (lf 3020201997) (lf 3020201997)) (node (lf 113813011087502) (lf 9224317901636362715206) (lf 113813011087502) (lf 113813011087502)) (lf 9372081034555501002938) (lf 1080962877555081268))) (node (node (node (lf 95118293049483) (lf 9150566928849641881624) (lf 95118293049483) (lf 95118293049483)) (node (lf 9002857885867424759956) (lf 9224173762259030786074) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 2072781) (lf 3227955)) (node (node (lf 14362787992) (lf 6124958620587021942796) (lf 14362787992) (lf 14362787992)) (node (lf 8389107771) (lf 107763280150566) (lf 8389107771) (lf 8389107771)) (lf 8389533741) (lf 3309941)) (node (node (lf 1466531) (lf 6125057700878335901710) (lf 1466531) (lf 1466531)) (node (lf 113263121064130) (lf 134153975529546) (lf 113263121064130) (lf 113263121064130)) (lf 2023543) (lf 1116982328255512604)) (node (node (lf 131403519221903) (lf 9224110708565712601108) (lf 131403519221903) (lf 131403519221903)) (lf 1089990970819895490) (lf 115457138711701987074490430) (lf 1144016570873266234))) (node (node (node (lf 43433863667727) (lf 9371927859933582409756) (lf 43433863667727) (lf 43433863667727)) (node (lf 135802505322675) (lf 9076743924857162055706) (lf 135802505322675) (lf 135802505322675)) (lf 1876131) (lf 3260741)) (node (node (lf 1270046982769180699) (lf 6125057699778824273932) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 4228341807) (lf 7305793449980110340134) (lf 4228341807) (lf 4228341807)) (lf 140203907735727) (lf 3375485)) (node (node (lf 3691372583) (lf 111060204470286) (lf 3691372583) (lf 3691372583)) (node (lf 1486246156383649867) (lf 137455329034356) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 1117028513516011702) (lf 981877088682983464)) (node (node (lf 7583703057) (lf 135249863294996) (lf 7583703057) (lf 7583703057)) (lf 16443416773) (lf 3318163) (lf 963886881576763476)))) (node (node (node (node (lf 581671) (lf 5756068777307456864272) (lf 581671) (lf 581671)) (node (lf 1089973376486105250) (lf 7231862351899992031258) (lf 1089973376486105250) (lf 1089973376486105250)) (lf 5973385241) (lf 3424537)) (node (node (lf 97316511015053) (lf 9298077849736501100602) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416622745) (lf 115459727441956) (lf 12416622745) (lf 12416622745)) (lf 1621357445551554600) (lf 3424597)) (node (node (lf 10478020867438799962124) (lf 137448349712396) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1548465) (lf 9224480013630762303526) (lf 1548465) (lf 1548465)) (lf 16846348531) (lf 878287699444989976)) (node (node (lf 128105521160359) (lf 8781559984283183562766) (lf 128105521160359) (lf 128105521160359)) (node (lf 13758931085) (lf 8560199085085080240196) (lf 13758931085) (lf 13758931085)) (lf 13946306041455445885018) (lf 954870335063883822))) (node (node (node (lf 909811796654784651) (lf 9297861658262689251352) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 99517816152213) (lf 115459056353306) (lf 99517816152213) (lf 99517816152213)) (lf 138003407855819) (lf 3227941)) (node (node (lf 117110136316053) (lf 13288128545) (lf 117110136316053) (lf 117110136316053)) (node (lf 138001528610995) (lf 9002902910864219226148) (lf 138001528610995) (lf 138001528610995)) (lf 876619) (lf 3178857)) (node (node (lf 10551960982613844549646) (lf 9002677718788222386190) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 8412670172896167502018) (lf 135253084520516) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 139104933028053) (lf 783715955829489692)) (node (node (lf 846773498580074636) (lf 7305604288900155785236) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436448841) (lf 8781695125257353756746) (lf 5436448841) (lf 5436448841)) (lf 2072701) (lf 954870335600754742))) (node (node (node (lf 774704907479523466) (lf 7379409283991684235292) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1499191) (lf 8560172040397571784730) (lf 1499191) (lf 1499191)) (lf 6376087639) (lf 3391797)) (node (node (lf 1261056276323049492) (lf 5682263784414951669772) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 8389107741) (lf 127554489745446) (lf 8389107741) (lf 8389107741)) (lf 1639378441600843820) (lf 3252619)) (node (node (lf 160532187643941) (lf 8781388847497343172622) (lf 160532187643941) (lf 160532187643941)) (node (lf 48933166964805) (lf 130855977467986) (lf 48933166964805) (lf 48933166964805)) (lf 69826975031351) (lf 837759151492251678)) (node (node (lf 131404458745999) (lf 7305658332095684329492) (lf 131404458745999) (lf 131404458745999)) (lf 64327135158341) (lf 140204310388927) (lf 981894680869027912))) (node (node (node (lf 113810124972175) (lf 8043591150937750011934) (lf 113810124972175) (lf 113810124972175)) (node (lf 12819292327) (lf 9076843004048964386842) (lf 12819292327) (lf 12819292327)) (lf 1990851) (lf 3211591)) (node (node (lf 87421711769739) (lf 7453223273088327909388) (lf 87421711769739) (lf 87421711769739)) (node (lf 8523341855) (lf 9002893904764476096550) (lf 8523341855) (lf 8523341855)) (lf 1144046262788374734) (lf 3506557)) (node (node (lf 100066833784994) (lf 134149948997646) (lf 100066833784994) (lf 100066833784994)) (node (lf 120410282221707) (lf 9002893911361545863218) (lf 120410282221707) (lf 120410282221707)) (lf 113643749955258445950812216) (lf 837764099630121004)) (node (node (lf 16174686383) (lf 7453286327881157722132) (lf 16174686383) (lf 16174686383)) (lf 1098995421161226388) (lf 3482023) (lf 1117009268907638868)))) (node (node (node (node (lf 13490266265) (lf 7822104113566684741648) (lf 13490266265) (lf 13490266265)) (node (lf 33538661834789) (lf 8560027925209495666714) (lf 33538661834789) (lf 33538661834789)) (lf 67626341195859) (lf 3277083)) (node (node (lf 1220629) (lf 9372062984415078187066) (lf 1220629) (lf 1220629)) (node (lf 16711622809) (lf 135250937036836) (lf 16711622809) (lf 16711622809)) (lf 136905372803273) (lf 3375457)) (node (node (lf 10537361557) (lf 7453367388276404027404) (lf 10537361557) (lf 10537361557)) (node (lf 1630403) (lf 115460666966066) (lf 1630403) (lf 1630403)) (lf 16846315699) (lf 810737553325326360)) (node (node (lf 12416524453) (lf 8781596013080202592270) (lf 12416524453) (lf 12416524453)) (node (lf 43435743043599) (lf 9224317900536851087428) (lf 43435743043599) (lf 43435743043599)) (lf 140204713140443) (lf 837768497676632116))) (node (node (node (lf 42334217805837) (lf 7822131139562495524888) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702591025317) (lf 135250265948186) (lf 134702591025317) (lf 134702591025317)) (lf 1126020317460381850) (lf 3506473)) (node (node (lf 116560313385109) (lf 14093533217) (lf 116560313385109) (lf 116560313385109)) (node (lf 1126004373065261234) (lf 9002920925262728740900) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 16846282987) (lf 3244397)) (node (node (lf 12819095695) (lf 84671925010446) (lf 12819095695) (lf 12819095695)) (node (lf 1026937276964839618) (lf 127556637229126) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 136905641074869) (lf 900809546141335580)) (node (node (lf 103365704188044) (lf 9224065672569438814228) (lf 103365704188044) (lf 103365704188044)) (node (lf 50033618231379) (lf 9224471026222716846154) (lf 50033618231379) (lf 50033618231379)) (lf 139105067245757) (lf 954865386523361338))) (node (node (node (lf 918828892453732493) (lf 9297915703657241051164) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11437512784544570728486) (lf 7748524308352129875994) (lf 11437512784544570728486) (lf 11437512784544570728486)) (lf 8523604055) (lf 3350935)) (node (node (lf 1253525) (lf 7453151215494289850380) (lf 1253525) (lf 1253525)) (node (lf 16980091067) (lf 137450094542886) (lf 16980091067) (lf 16980091067)) (lf 69826572574827) (lf 3424633)) (node (node (lf 125906229502117) (lf 7453232281387094294542) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490512069) (lf 130857453863016) (lf 13490512069) (lf 13490512069)) (lf 1684415537855774774) (lf 981874339568369694)) (node (node (lf 1071961176731410574) (lf 97866467393556) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 12544308436063486623764) (lf 140204511707326) (lf 1080976071694614604))) (node (node (node (lf 113811198697611) (lf 9297969755648862617644) (lf 113811198697611) (lf 113811198697611)) (node (lf 1515577) (lf 9076897047244492931098) (lf 1515577) (lf 1515577)) (lf 15638241477) (lf 3195211)) (node (node (lf 102815008776331) (lf 7231871351402665394188) (lf 102815008776331) (lf 102815008776331)) (node (lf 17114325179) (lf 7748524314949199642662) (lf 17114325179) (lf 17114325179)) (lf 1974385) (lf 734170311808974864)) (node (node (lf 31338833174565) (lf 7305712371992677990414) (lf 31338833174565) (lf 31338833174565)) (node (lf 8634058123378647646346) (lf 9002902918560800620594) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 136905775456441) (lf 927836092177694764)) (node (node (lf 11879653521) (lf 7453367392674450538516) (lf 11879653521) (lf 11879653521)) (lf 12618104422856315822162) (lf 3244301) (lf 1117010366271782998)))) (node (node (node (node (lf 13423149208) (lf 8043618164838932889616) (lf 13423149208) (lf 13423149208)) (node (lf 64324987297813) (lf 91269800181786) (lf 64324987297813) (lf 64324987297813)) (lf 67626072629275) (lf 3391773)) (node (node (lf 46732801187861) (lf 738675003700289562) (lf 46732801187861) (lf 46732801187861)) (node (lf 67624193450035) (lf 9002812838871671652388) (lf 67624193450035) (lf 67624193450035)) (lf 1117024664621449416) (lf 3514795)) (node (node (lf 103914386137229) (lf 8560181039900245147660) (lf 103914386137229) (lf 103914386137229)) (node (lf 46734412161093) (lf 135251876560946) (lf 46734412161093) (lf 46734412161093)) (lf 68727597867093) (lf 954870333587488792)) (node (node (lf 15637881001) (lf 9224443971639603740686) (lf 15637881001) (lf 15637881001)) (node (lf 113813078204559) (lf 8781560015069509140550) (lf 113813078204559) (lf 113813078204559)) (lf 140204578791611) (lf 954870335466537012))) (node (node (node (lf 1207006484530167821) (lf 7822230218754297856024) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 134702859460757) (lf 7748434236359582302234) (lf 134702859460757) (lf 134702859460757)) (lf 1794205) (lf 3506479)) (node (node (lf 14429905049) (lf 16375513121) (lf 14429905049) (lf 14429905049)) (node (lf 1548349) (lf 9224317882944665042980) (lf 1548349) (lf 1548349)) (lf 8389484621) (lf 3506545)) (node (node (lf 270361) (lf 8559982882616152113166) (lf 270361) (lf 270361)) (node (lf 5839069255) (lf 137452242026566) (lf 5839069255) (lf 5839069255)) (lf 9298276040563618382004) (lf 954870333855924252)) (node (node (lf 91277957943850287122137102) (lf 7305649324896429572116) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 185823505596499) (lf 69827243729007) (lf 981891933633462330))) (node (node (node (lf 43433863553039) (lf 6862999529118679597084) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416639143) (lf 9224263834251578359834) (lf 12416639143) (lf 12416639143)) (lf 2900074) (lf 3547567)) (node (node (lf 32437673631771) (lf 84671790792716) (lf 32437673631771) (lf 32437673631771)) (node (lf 12684992669) (lf 8560090982201348735014) (lf 12684992669) (lf 12684992669)) (lf 13503584177088541573166) (lf 3219847)) (node (node (lf 1026919682631049378) (lf 9224119712466432475150) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1663051) (lf 134156391448686) (lf 1663051) (lf 1663051)) (lf 140204310421719) (lf 810740302842593320)) (node (node (lf 3288719401) (lf 115458653700116) (lf 3288719401) (lf 3288719401)) (lf 14295916693) (lf 1056889) (lf 954876383787122766))) (node (node (node (lf 927837190414786698) (lf 9298113870836938735660) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8120639541) (lf 7231871364596804927524) (lf 8120639541) (lf 8120639541)) (lf 15369543845) (lf 3342667)) (node (node (lf 837756402579759242) (lf 107761535320076) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12819226783) (lf 8781559997477323096102) (lf 12819226783) (lf 12819226783)) (lf 132507192074417) (lf 837759150552727568)) (node (node (lf 10920940896786848227366) (lf 9076599803072016171022) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 5167996997) (lf 9224281861844227407922) (lf 5167996997) (lf 5167996997)) (lf 136905708437688) (lf 981879287706239020)) (node (node (lf 1378133375436881971) (lf 8781559987581718446100) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 16577650899) (lf 3490065) (lf 1080983770423492698))))) (node (node (node (node (node (lf 13020446858) (lf 1135039058432458864) (lf 13020446858) (lf 13020446858)) (node (lf 837769598330101922) (lf 9076897043945958047764) (lf 837769598330101922) (lf 837769598330101922)) (lf 5973401625) (lf 3326229)) (node (node (lf 10035389090458612408334) (lf 9150548929844295155764) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12416639129) (lf 107763145932836) (lf 12416639129) (lf 12416639129)) (lf 66527500509225) (lf 3293523)) (node (node (lf 1286173) (lf 130851279847436) (lf 1286173) (lf 1286173)) (node (lf 1564857) (lf 9224317884044176670758) (lf 1564857) (lf 1564857)) (lf 16846332147) (lf 981891930814890000)) (node (node (lf 11879653543) (lf 7748524301755060109326) (lf 11879653543) (lf 11879653543)) (node (lf 13758980293) (lf 7748524331441874059332) (lf 13758980293) (lf 13758980293)) (lf 69827377979451) (lf 1144008874291871788))) (node (node (node (lf 10403045515) (lf 7895909108658213191704) (lf 10403045515) (lf 10403045515)) (node (lf 103915996995749) (lf 107762474844186) (lf 103915996995749) (lf 103915996995749)) (lf 16846119115) (lf 3490079)) (node (node (lf 1243039680132513813) (lf 11945787425) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 138001394393267) (lf 9224254832549881741348) (lf 138001394393267) (lf 138001394393267)) (lf 1925227) (lf 3260771)) (node (node (lf 1302559) (lf 81373390077966) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 127556503011396) (lf 117111747322053) (lf 117111747322053)) (lf 1675407239156768820) (lf 734173611149213724)) (node (node (lf 11068316686594672459788) (lf 84672327663636) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 130855776895118) (lf 9224471024023693590598) (lf 130855776895118) (lf 130855776895118)) (lf 9372081034554964132026) (lf 1116991674574110772))) (node (node (node (lf 112711552835723) (lf 6346391615862070296604) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002839869819446395028) (lf 7305793443383040573466) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1679517) (lf 3277107)) (node (node (lf 117659959279768) (lf 78074720927756) (lf 117659959279768) (lf 117659959279768)) (node (lf 8389107765) (lf 108862791794726) (lf 8389107765) (lf 8389107765)) (lf 7583932461) (lf 3342709)) (node (node (lf 1351717) (lf 90169483231246) (lf 1351717) (lf 1351717)) (node (lf 117661167575234) (lf 135253487173706) (lf 117661167575234) (lf 117661167575234)) (lf 69827109511255) (lf 1134996726765027356)) (node (node (lf 105015105872015) (lf 91269397528596) (lf 105015105872015) (lf 105015105872015)) (lf 1089990970954113218) (lf 140204578889967) (lf 918844286085726280))) (node (node (node (lf 87420906365067) (lf 7527046288075924013086) (lf 87420906365067) (lf 87420906365067)) (node (lf 12282388647) (lf 9224317877447106904090) (lf 12282388647) (lf 12282388647)) (lf 1990891) (lf 3293509)) (node (node (lf 1270064574955225115) (lf 90169349013516) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 4228341791) (lf 7453367402570055188518) (lf 4228341791) (lf 4228341791)) (lf 132507191861423) (lf 3391869)) (node (node (lf 100617059377319) (lf 115458251046926) (lf 100617059377319) (lf 100617059377319)) (node (lf 1486246157188956235) (lf 137455463252086) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 1144050111280234678) (lf 981891932425502760)) (node (node (lf 11879702701) (lf 137448886583316) (lf 11879702701) (lf 11879702701)) (lf 14295802005) (lf 3350935) (lf 981901277938794580)))) (node (node (node (node (lf 11342651537) (lf 5829855753602429288464) (lf 11342651537) (lf 11342651537)) (node (lf 1089973376620322978) (lf 7305649328194964455450) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 8120901657) (lf 3490073)) (node (node (lf 11879456911) (lf 9371909862027747311674) (lf 11879456911) (lf 11879456911)) (node (lf 16711622837) (lf 127554355527716) (lf 16711622837) (lf 16711622837)) (lf 1621361843598065704) (lf 3359063)) (node (node (lf 10478020867438799912972) (lf 7231925394598193938444) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1515697) (lf 107764085456946) (lf 1515697) (lf 1515697)) (lf 16577880275) (lf 734173610880778264)) (node (node (lf 15637749927) (lf 9076707889463073259534) (lf 15637749927) (lf 15637749927)) (node (lf 112713499443340) (lf 8781560013969997512772) (lf 112713499443340) (lf 112713499443340)) (lf 13946306041455445884986) (lf 981880387217866798))) (node (node (node (lf 1155085) (lf 9371648634557661675544) (lf 1155085) (lf 1155085)) (node (lf 134702322573477) (lf 127553684439066) (lf 134702322573477) (lf 134702322573477)) (lf 120410684874907) (lf 3260709)) (node (node (lf 117110136348821) (lf 13288611910) (lf 117110136348821) (lf 117110136348821)) (node (lf 138001528610971) (lf 9224263839749136498724) (lf 138001528610971) (lf 138001528610971)) (lf 8255299691) (lf 3211625)) (node (node (lf 10671579279) (lf 9076464695083194810382) (lf 10671579279) (lf 10671579279)) (node (lf 954875284611965122) (lf 137452107808836) (lf 954875284611965122) (lf 954875284611965122)) (lf 139104933028021) (lf 810737553593761820)) (node (node (lf 103365905588388) (lf 7748326146669990330388) (lf 103365905588388) (lf 103365905588388)) (node (lf 7583965257) (lf 9224416983027188301898) (lf 7583965257) (lf 7583965257)) (lf 8389615733) (lf 981884785264377910))) (node (node (node (lf 918820095555379338) (lf 7822131141761518780444) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 31339772796967) (lf 9002893898167406329882) (lf 31339772796967) (lf 31339772796967)) (lf 6376087631) (lf 3359031)) (node (node (lf 10330573028833030774804) (lf 6051198665889813790732) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12685107381) (lf 130853024677926) (lf 12685107381) (lf 12685107381)) (lf 1639371844128178220) (lf 3277175)) (node (node (lf 160532187676709) (lf 91268994875406) (lf 160532187676709) (lf 160532187676709)) (node (lf 57729259987013) (lf 134154512400466) (lf 57729259987013) (lf 57729259987013)) (lf 1684415537923154006) (lf 878304192522305566)) (node (node (lf 855780697969049742) (lf 7453232284685629177876) (lf 855780697969049742) (lf 855780697969049742)) (lf 46734814781461) (lf 140204511772910) (lf 954875282128011340))) (node (node (node (lf 113811198713999) (lf 9371783745845017919518) (lf 113811198713999) (lf 113811198713999)) (node (lf 16577454263) (lf 9224416956638909235226) (lf 16577454263) (lf 16577454263)) (lf 1990819) (lf 3293511)) (node (node (lf 102815008792731) (lf 9002749775282748817420) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325111) (lf 9076680881059448520742) (lf 12819325111) (lf 12819325111)) (lf 1144046262788374702) (lf 3359103)) (node (node (lf 100067236438178) (lf 135249460641806) (lf 100067236438178) (lf 100067236438178)) (node (lf 120410416439435) (lf 9224254840246463135794) (lf 120410416439435) (lf 120410416439435)) (lf 113643749955258445145505848) (lf 900814494413422636)) (node (node (lf 11879686313) (lf 7748434233061047418900) (lf 11879686313) (lf 11879686313)) (lf 1761367) (lf 3514795) (lf 1135023665269669972)))) (node (node (node (node (lf 11275534480) (lf 7895891089861657165840) (lf 11275534480) (lf 11275534480)) (node (lf 29140480991253) (lf 9002749782979330211866) (lf 29140480991253) (lf 29140480991253)) (lf 67626072694859) (lf 3293467)) (node (node (lf 29139004497941) (lf 9395511308) (lf 29139004497941) (lf 29139004497941)) (node (lf 9150418326558640242840) (lf 137449960325156) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 136905372803241) (lf 3408225)) (node (node (lf 103914386186381) (lf 7748515293456293724172) (lf 103914386186381) (lf 103914386186381)) (node (lf 1663171) (lf 127555295051826) (lf 1663171) (lf 1663171)) (lf 16309182643) (lf 837759151089598488)) (node (node (lf 128105521160357) (lf 9002956941965119864846) (lf 128105521160357) (lf 128105521160357)) (node (lf 61028197556239) (lf 9224444001326417690692) (lf 61028197556239) (lf 61028197556239)) (lf 139105067032763) (lf 900818892459933748))) (node (node (node (lf 1206988891270283277) (lf 9150296712871999160344) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 134702591025301) (lf 137449289236506) (lf 134702591025301) (lf 134702591025301)) (lf 1794261) (lf 3522857)) (node (node (lf 116560313417877) (lf 14093918290) (lf 116560313417877) (lf 116560313417877)) (node (lf 1126004373065261210) (lf 9076707901557701165092) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 16040943819) (lf 3211631)) (node (node (lf 104464276209806) (lf 7231817309306648477710) (lf 104464276209806) (lf 104464276209806)) (node (lf 1630279) (lf 130855172161606) (lf 1630279) (lf 1630279)) (lf 139104664330421) (lf 918823944650850332)) (node (node (lf 1433647) (lf 6125057704176870785044) (lf 1433647) (lf 1433647)) (node (lf 1522266157846528083) (lf 9224480033421971603530) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 16980549821) (lf 954870335869190202))) (node (node (node (lf 1171471) (lf 7527046286976412385308) (lf 1171471) (lf 1171471)) (node (lf 101717107957927) (lf 8560181047596826542106) (lf 101717107957927) (lf 101717107957927)) (lf 6376054815) (lf 3375425)) (node (node (lf 1515673) (lf 9224038646573628030988) (lf 1515673) (lf 1515673)) (node (lf 12685058221) (lf 7231925408891845099558) (lf 12685058221) (lf 12685058221)) (lf 69826572574767) (lf 3449251)) (node (node (lf 810742502202319010) (lf 7748380186566983991310) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 15638012103) (lf 134155988795496) (lf 15638012103) (lf 15638012103)) (lf 140204444672215) (lf 981891931754414110)) (node (node (lf 1071961176664227982) (lf 107762072190996) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 12544308436063486509076) (lf 140204243271870) (lf 1117004868713644108))) (node (node (node (lf 113811198828687) (lf 7527109346167288709164) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825655833) (lf 9224470999834437779482) (lf 3825655833) (lf 3825655833)) (lf 15638241445) (lf 3244363)) (node (node (lf 120407194820747) (lf 7305658327697637818380) (lf 120407194820747) (lf 120407194820747)) (node (lf 12819292335) (lf 8781541983078813581350) (lf 12819292335) (lf 12819292335)) (lf 7584211049) (lf 878285499884830736)) (node (node (lf 57727112241189) (lf 7748434229762512535566) (lf 57727112241189) (lf 57727112241189)) (node (lf 8634058124478159274122) (lf 8560199075189475590194) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 136905641238713) (lf 954857689941966892)) (node (node (lf 16174686377) (lf 7748524305053594992660) (lf 16174686377) (lf 16174686377)) (lf 12618104422856315822150) (lf 3293453) (lf 1135024764781297750)))) (node (node (node (node (lf 109962438312080) (lf 5829873772398985314328) (lf 109962438312080) (lf 109962438312080)) (node (lf 93091568025198314593337364) (lf 7453232287984164061210) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 12765696389844702937114) (lf 3440925)) (node (node (lf 1243022086335823893) (lf 738675009941438490) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 67623924949019) (lf 9224173767756588924964) (lf 67623924949019) (lf 67623924949019)) (lf 1117024664621449384) (lf 3539297)) (node (node (lf 10537312397) (lf 9076689873965052117004) (lf 10537312397) (lf 10537312397)) (node (lf 1459212463857270853) (lf 137450899849266) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 68727597867061) (lf 963877532842246168)) (node (node (lf 8560118009301034123428) (lf 9076897040647423164430) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 131405532717199) (lf 9002920943954426413126) (lf 131405532717199) (lf 131405532717199)) (lf 140204578660539) (lf 963869287243235380))) (node (node (node (lf 86321394720907) (lf 7896161310237346398232) (lf 86321394720907) (lf 86321394720907)) (node (lf 134702322458773) (lf 8560090975604278968346) (lf 134702322458773) (lf 134702322458773)) (lf 1745101) (lf 3522863)) (node (node (lf 14429905055) (lf 16509747233) (lf 14429905055) (lf 14429905055)) (node (lf 4094124085) (lf 9224443983734231646244) (lf 4094124085) (lf 4094124085)) (lf 8389484589) (lf 3539313)) (node (node (lf 270353) (lf 8781343811501069385742) (lf 270353) (lf 270353)) (node (lf 5839118407) (lf 115462277578826) (lf 5839118407) (lf 5839118407)) (lf 9150688575524852891828) (lf 963859940924637212)) (node (node (lf 11142328850567594819598) (lf 7453223277486374420500) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 120410953392339) (lf 69827243728991) (lf 1080966176089964602))) (node (node (node (lf 3154370575) (lf 8043591149838238384156) (lf 3154370575) (lf 3154370575)) (node (lf 16577405111) (lf 9002920919765170602010) (lf 16577405111) (lf 16577405111)) (lf 1925349) (lf 3178821)) (node (node (lf 50029859676187) (lf 7453178237092054122508) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091053) (lf 9002812839971183280166) (lf 16980091053) (lf 16980091053)) (lf 13503521126143666798638) (lf 3244411)) (node (node (lf 1368103) (lf 97866064740366) (lf 1368103) (lf 1368103)) (node (lf 50033081294923) (lf 135255903092846) (lf 50033081294923) (lf 50033081294923)) (lf 140204310192311) (lf 837761900606865448)) (node (node (lf 3288719377) (lf 127553281785876) (lf 3288719377) (lf 3288719377)) (lf 134704470319301) (lf 1056881) (lf 981897979403911246))) (node (node (node (lf 927837191354318991) (lf 9150666019036560490540) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8120639529) (lf 7453232293481722200100) (lf 8120639529) (lf 8120639529)) (lf 1099005867796758692) (lf 3162451)) (node (node (lf 981871590655615114) (lf 108861046964236) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 17114325167) (lf 9002920926362240368678) (lf 17114325167) (lf 17114325167)) (lf 16175186152) (lf 918823943845543952)) (node (node (lf 97318121824421) (lf 9224173755661961019406) (lf 97318121824421) (lf 97318121824421)) (node (lf 42336231399437) (lf 9002956961756329164850) (lf 42336231399437) (lf 42336231399437)) (lf 136905708339384) (lf 981891932693938220)) (node (node (lf 168228903354419) (lf 9002920916466635718676) (lf 168228903354419) (lf 168228903354419)) (lf 16577650887) (lf 3178773) (lf 1117012565295038554))))) (node (node (node (node (node (lf 319503) (lf 1135043456478969976) (lf 319503) (lf 319503)) (node (lf 8929061901273753084066) (lf 90170288537626) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 5973385289) (lf 3375385)) (node (node (lf 10035389090458612408332) (lf 9372062981116543303732) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 16711622839) (lf 108862657576996) (lf 16711622839) (lf 16711622839)) (lf 1621361844068098120) (lf 3342675)) (node (node (lf 15944730714125) (lf 134149814779916) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564849) (lf 9224416963235979001894) (lf 1564849) (lf 1564849)) (lf 16443662547) (lf 1134996725959720976)) (node (node (lf 128104984289447) (lf 9002902898769591320590) (lf 128104984289447) (lf 128104984289447)) (node (lf 112713566560397) (lf 9224263857341322543172) (lf 112713566560397) (lf 112713566560397)) (lf 68727731871803) (lf 918829992434565166))) (node (node (node (lf 13624270987) (lf 8043483061248158040088) (lf 13624270987) (lf 13624270987)) (node (lf 103915996995733) (lf 108861986488346) (lf 103915996995733) (lf 103915996995733)) (lf 14698504347) (lf 3178789)) (node (node (lf 99516339658901) (lf 13153894433) (lf 99516339658901) (lf 99516339658901)) (node (lf 138001394393243) (lf 7453376408669798318116) (lf 138001394393243) (lf 138001394393243)) (lf 909419) (lf 3309923)) (node (node (lf 10551960982613844549658) (lf 7453151216593801478158) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 125907840344261) (lf 130855037943876) (lf 125907840344261) (lf 125907840344261)) (lf 1675405039931916340) (lf 756694358065217564)) (node (node (lf 97318390243469) (lf 6567734525950431543316) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071970524325265550) (lf 8781596046065551425610) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 9298289549712696230074) (lf 1135006073083625524))) (node (node (node (lf 95118293082253) (lf 6641539521041959993372) (lf 95118293082253) (lf 95118293082253)) (node (lf 9002857884217955877012) (lf 7453367395972985421850) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 2072733) (lf 3309875)) (node (node (lf 14362787998) (lf 7305550241306580729868) (lf 14362787998) (lf 14362787998)) (node (lf 4094009373) (lf 111061815083046) (lf 4094009373) (lf 4094009373)) (lf 8389238829) (lf 3162487)) (node (node (lf 29140078370853) (lf 7453223274187839537166) (lf 29140078370853) (lf 29140078370853)) (node (lf 117661570228418) (lf 137452510462026) (lf 117661570228418) (lf 117661570228418)) (lf 69827109511223) (lf 1144003926019784732)) (node (node (lf 131404458746023) (lf 6567788569145960087572) (lf 131404458746023) (lf 131404458746023)) (lf 1744981) (lf 140204578889919) (lf 954873083104755784))) (node (node (node (lf 96216999387275) (lf 6862999530218191224862) (lf 96216999387275) (lf 96216999387275)) (node (lf 135801968418983) (lf 8781695098869074690074) (lf 135801968418983) (lf 135801968418983)) (lf 1925315) (lf 3342661)) (node (node (lf 1270064576834273307) (lf 6567779557548658819084) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4228243487) (lf 7748515307749944885286) (lf 4228243487) (lf 4228243487)) (lf 140203773485263) (lf 3416479)) (node (node (lf 819750800968704162) (lf 127552879132686) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 1486246157188972619) (lf 7453367409167124955186) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 2039929) (lf 783720904101576748)) (node (node (lf 11879702697) (lf 7231925398996240449556) (lf 11879702697) (lf 11879702697)) (lf 16443416725) (lf 3416479) (lf 981901280086278228)))) (node (node (node (node (lf 13490135185) (lf 6641512492847125954576) (lf 13490135185) (lf 13490135185)) (node (lf 1482805) (lf 7453223280784909303834) (lf 1482805) (lf 1482805)) (lf 1794139) (lf 3162395)) (node (node (lf 11879456909) (lf 8855419042361449857082) (lf 11879456909) (lf 11879456909)) (node (lf 12416524441) (lf 130852890460196) (lf 12416524441) (lf 12416524441)) (lf 136904835899593) (lf 3391835)) (node (node (lf 86322065875085) (lf 7305712370893166362636) (lf 86322065875085) (lf 86322065875085)) (node (lf 104466222612656) (lf 108863597101106) (lf 104466222612656) (lf 104466222612656)) (lf 16577880243) (lf 878288798956634136)) (node (node (lf 11879653541) (lf 9224281842053018107918) (lf 11879653541) (lf 11879653541)) (node (lf 1695823) (lf 9076707919149887209540) (lf 1695823) (lf 1695823)) (lf 13946297033705294348346) (lf 981891932828155950))) (node (node (node (lf 24740957921293) (lf 6641539518842936737816) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702322573461) (lf 130852219371546) (lf 134702322573461) (lf 134702322573461)) (lf 138003407855771) (lf 3309861)) (node (node (lf 98966516727957) (lf 13556596769) (lf 98966516727957) (lf 98966516727957)) (node (lf 138001260109979) (lf 7748542328248197529636) (lf 138001260109979) (lf 138001260109979)) (lf 7449960523) (lf 3309929)) (node (node (lf 12819095707) (lf 9224038647673139658766) (lf 12819095707) (lf 12819095707)) (node (lf 1026932878649893058) (lf 111063962566726) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 136905641205973) (lf 819744752848519196)) (node (node (lf 96768634421388) (lf 8559982885914686996500) (lf 96768634421388) (lf 96768634421388)) (node (lf 7583965201) (lf 9076870052035007725642) (lf 7583965201) (lf 7583965201)) (lf 14020102025499227619388) (lf 981891933365026870))) (node (node (node (lf 918828891648401546) (lf 9297870667660967264284) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 34638307680295) (lf 9224254827052323602458) (lf 34638307680295) (lf 34638307680295)) (lf 6376087583) (lf 3359035)) (node (node (lf 1261056277933719577) (lf 81373255860236) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12685107373) (lf 134151559610406) (lf 12685107373) (lf 12685107373)) (lf 1639378441197944876) (lf 3309943)) (node (node (lf 99517413531813) (lf 7231871352502177021966) (lf 99517413531813) (lf 99517413531813)) (node (lf 12101460473106039095364) (lf 135254024044626) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 1684415537923153974) (lf 918823944785068062)) (node (node (lf 1071961176731410598) (lf 7748380189865518874644) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 64327135158293) (lf 1148555360443678910) (lf 963882481382768716))) (node (node (node (lf 96217938911371) (lf 7822230229749414133804) (lf 96217938911371) (lf 96217938911371)) (node (lf 16577388711) (lf 9076870025646728658970) (lf 16577388711) (lf 16577388711)) (lf 1089999767986520226) (lf 3424585)) (node (node (lf 120407060603019) (lf 91268860657676) (lf 120407060603019) (lf 120407060603019)) (node (lf 12819325103) (lf 9224254833649393369126) (lf 12819325103) (lf 12819325103)) (lf 1080995317913600174) (lf 3383707)) (node (node (lf 1384489) (lf 137448483930126) (lf 1384489) (lf 1384489)) (node (lf 8634058124478226456770) (lf 7453376416366379712562) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 113643749955257345633878072) (lf 918828892922937388)) (node (node (lf 11879686289) (lf 8560090972305744085012) (lf 11879686289) (lf 11879686289)) (lf 65426781003847) (lf 3547567) (lf 1144030866671910996)))) (node (node (node (node (lf 13423018128) (lf 5829873768000938803216) (lf 13423018128) (lf 13423018128)) (node (lf 64324987412517) (lf 9076536759274302636058) (lf 64324987412517) (lf 64324987412517)) (lf 50033349713947) (lf 3326235)) (node (node (lf 46731190542357) (lf 9529729038) (lf 46731190542357) (lf 46731190542357)) (node (lf 1531963) (lf 7305712384087305895972) (lf 1531963) (lf 1531963)) (lf 132506789159081) (lf 3440993)) (node (node (lf 10537361549) (lf 9002893890470824935436) (lf 10537361549) (lf 10537361549)) (node (lf 1728707) (lf 130853829984306) (lf 1728707) (lf 1728707)) (lf 9224480056519836713138) (lf 878304192119652376)) (node (node (lf 15637749925) (lf 9224317870850037137422) (lf 15637749925) (lf 15637749925)) (node (lf 61028197523471) (lf 9224480030123436720196) (lf 61028197523471) (lf 61028197523471)) (lf 140204578857179) (lf 918833290969448500))) (node (node (node (lf 1207006483456327693) (lf 9297870665461944008728) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 103915996881045) (lf 7231925402294775332890) (lf 103915996881045) (lf 103915996881045)) (lf 1794253) (lf 3506477)) (node (node (lf 12282224793) (lf 15570108449) (lf 12282224793) (lf 12282224793)) (node (lf 1126003273486450842) (lf 9224281854147646013476) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 16846250187) (lf 3244399)) (node (node (lf 270367) (lf 7305604285601620901902) (lf 270367) (lf 270367)) (node (lf 47834058006599) (lf 134153707094086) (lf 47834058006599) (lf 47834058006599)) (lf 9298276040563618513108) (lf 927831143905607708)) (node (node (lf 61026049777679) (lf 90169885884436) (lf 61026049777679) (lf 61026049777679)) (node (lf 185823237144659) (lf 9224444009022999085138) (lf 185823237144659) (lf 185823237144659)) (lf 139105000128700) (lf 963872585778118714))) (node (node (node (lf 5301739535) (lf 7600833263271384809500) (lf 5301739535) (lf 5301739535)) (node (lf 12416639155) (lf 9002902905366661087258) (lf 12416639155) (lf 12416639155)) (lf 8523603999) (lf 3440961)) (node (node (lf 12416393365) (lf 6051225687487578062860) (lf 12416393365) (lf 12416393365)) (node (lf 12685058205) (lf 7453286337776762372134) (lf 12685058205) (lf 12685058205)) (lf 62129856700463) (lf 3506553)) (node (node (lf 1026915284316102818) (lf 8560036925811680657422) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 15638012101) (lf 135255500439656) (lf 15638012101) (lf 15638012101)) (lf 140204444672183) (lf 1134996726899245086)) (node (node (lf 1450033) (lf 108861583835156) (lf 1450033) (lf 1450033)) (lf 14295916741) (lf 1056895) (lf 1135019267223158860))) (node (node (node (lf 783713206245908618) (lf 8855337969871575646252) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8120639543) (lf 9224480007033692536858) (lf 8120639543) (lf 8120639543)) (lf 16443547845) (lf 3260747)) (node (node (lf 120409073901723) (lf 7748380185467472363532) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819292319) (lf 9002902911963730853926) (lf 12819292319) (lf 12819292319)) (lf 7584161873) (lf 734172510832263184)) (node (node (lf 57727649128487) (lf 8560090969007209201678) (lf 57727649128487) (lf 57727649128487)) (node (lf 1679437) (lf 9002920932959310135346) (lf 1679437) (lf 1679437)) (lf 136905708437736) (lf 954870334929666092)) (node (node (lf 16174686353) (lf 9002902902068126203924) (lf 16174686353) (lf 16174686353)) (lf 135804116164807) (lf 3326221) (lf 1144031964036055126)))) (node (node (node (node (lf 9597722763) (lf 6641530511643681980440) (lf 9597722763) (lf 9597722763)) (node (lf 101716973740197) (lf 7748380193164053757978) (lf 101716973740197) (lf 101716973740197)) (lf 14698569931) (lf 3473693)) (node (node (lf 1243039678521868309) (lf 10335035418) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 11584834534455804051482) (lf 7453367401470543560740) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1080992018976014504) (lf 3162467)) (node (node (lf 12684861589) (lf 7748542315054057996300) (lf 12684861589) (lf 12684861589)) (node (lf 178125984563269) (lf 108864805060676) (lf 178125984563269) (lf 178125984563269)) (lf 66528305913909) (lf 981874339165716504)) (node (node (lf 1417261) (lf 9224470993237368012814) (lf 1417261) (lf 1417261)) (node (lf 131405532684431) (lf 9076707920249398837318) (lf 131405532684431) (lf 131405532684431)) (lf 9372081034555501134042) (lf 981883685752750132))) (node (node (node (lf 95117487743115) (lf 9150539907251877609496) (lf 95117487743115) (lf 95117487743115)) (node (lf 6936804533563976614036) (lf 9002812833374113513498) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 2072789) (lf 3162419)) (node (node (lf 12215107736) (lf 16778215457) (lf 12215107736) (lf 12215107736)) (node (lf 4094124077) (lf 9224471005331995918372) (lf 4094124077) (lf 4094124077)) (lf 7181279277) (lf 3178869)) (node (node (lf 1351843) (lf 9076491716680959082510) (lf 1351843) (lf 1351843)) (node (lf 1468220762757857351) (lf 127556905664586) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 9298262528114529304756) (lf 981874339434151964)) (node (node (lf 97318524477583) (lf 7748371182666264117268) (lf 97318524477583) (lf 97318524477583)) (lf 981902380739748034) (lf 69827243728959) (lf 1116994973108994106))) (node (node (node (lf 5301854223) (lf 8855355975473992138780) (lf 5301854223) (lf 5301854223)) (node (lf 105015642841255) (lf 8560235090792355086362) (lf 105015642841255) (lf 105015642841255)) (lf 1990885) (lf 3195205)) (node (node (lf 50031738724379) (lf 7748326142271943819276) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 9076599816266155704358) (lf 1564735) (lf 1564735)) (lf 13503584176538449985582) (lf 3277179)) (node (node (lf 30239724216359) (lf 107761669537806) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829979623499) (lf 137454926381166) (lf 58829979623499) (lf 58829979623499)) (lf 1144050661371822294) (lf 918826693899681832)) (node (node (lf 3288703017) (lf 130851816718356) (lf 3288703017) (lf 3288703017)) (lf 117112149942421) (lf 3187075) (lf 981897981551394894))) (node (node (node (lf 927837191354310794) (lf 9298276000423524368428) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8120639513) (lf 7748380198661611896868) (lf 8120639513) (lf 8120639513)) (lf 1908841) (lf 3195219)) (node (node (lf 981886983952629915) (lf 111060070252556) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17114325151) (lf 9076707902657212792870) (lf 17114325151) (lf 17114325151)) (lf 16175186096) (lf 927848735286345744)) (node (node (lf 101716168335525) (lf 7305793436785970806798) (lf 101716168335525) (lf 101716168335525)) (node (lf 5167996941) (lf 9224317890641246437426) (lf 5167996941) (lf 5167996941)) (lf 136905574121656) (lf 1080958479508570156)) (node (node (lf 168229171789875) (lf 9224281845351552991252) (lf 168229171789875) (lf 168229171789875)) (lf 135254360342726) (lf 3227925) (lf 1117012567442522202))))))
set_option maxRecDepth 524288 in
private def p31582 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4dc0944085827a0212095c1370255334618b8cd098d704fc6354083827a020a62bc14118ad31661888c58829f0a240a7432f86220cba1b8c31506e10cb6188832c86670c4419943c1862e0f021dfc317077d0eb62ee83ac86570c44195434586260d121a1c31306850f0e18b83c2878b0c5c1e2436f862a0dba1bac31506e905a60a0816886e70c541b9420d828608320b5c14102d505b60a0816c82cf05040b34157827e055a0acc13f02b1055609f815482b704fc0ad420982860822103c143040d08160a182048417050c1054c9f8622327a681c349090d195632a8300911704b403c46dd803e022402746a3881e33e21a3c313073e0d1a342c45b17ce1a9c35186910d961a1436e888b07753406044807699ff0fbc5eec415177b0d9c377cc4707751ade22d8bbd0d6d07560db8ac483a3074418381d48d430dec5f644df895a137a31cc6ef0c7119ae33586db0d422f7267ec24b040133ee1f68ce28d6b189c0a444dd88b61a8436d86b509b933e60968c80990f15a42a846cd8d721b3236fc6b90dbd2f862578be097f32fe40ff462788b6321c3134cf7881e0eea67ac6cb0d6d33ce25685bb19d933c62dd859099df12c420d836699db16442f0c5e10db933ae25486a499d310646714c3d8b2230f41dd4ce7825a031a672c3ef19c71a941dd44df8b76137a670c6db0d691aa6354845a9117152c2c848899112130c4454cdf869a0c7a66ec41b19b712c45ed4cd983de0242240c4db0902153a06bc0d70165335e0a18261041a0bc405f44f98bba13e266ac1ef0361334e187821f0355334628783c4993f11cc64f4ccf8926125400c434f880e0c6c1a74ccd82720b0406f8108819b10140664ccb842e086c4f44cc98a0e0c5c1f083c28d7702340c780188bf71aec34d85fa8107078c1d78082998f140c662c47108dd30de23c8c369987050c0024cb7862632da660c13f000932fe37586218d36188265ec50308dd32ee1a9801a997311dc2374cb786a60cba65ac31308dd2efe1898507177d32ce1a9801886630c4c1a9833099630d4c00b45e7881204e413f80970bcd32be23d833081a304ec06846578602033c32b860b8daa182a656c65706011936377864c8d3304e406e844f0d32042a36bc6d70c1b1a6c3064cab804e00122fcc2cb021917ae2f585f88c471bbc311460981ea0012068c0d10c120432654c6410d931b6c3644ca78302192a652c3b7181e07f2651c1410a1208bc1328208994311e429c4c9981a6030a19dc33b06410b1618882c48c9704fc23c8158858b0fa464c421d8a3a0b1410e856f0c961b9c3684c9f86ae0cba64ec3231917322c0a54c9b804200125f5c65d06451a7e34f845a8c6b116c5f583628c370c7c64581488c13186c37386088a8300fc002453b8a82117c29d45ef8bde18d264cc4770665325e0118004808b01140024087827a0ebc0434c9582760342372c6e70dc9324e64783229923116c2ef869e991f199c646c5e50299322e31786658d2219922f3c1090c36179c30480d0988331043684c89863e197622d865d190f1b6434f4c8581a602fa641c1430a260abc1064c81804a040a63fc12d01f931f61be8bde98f70fe46394c79804a001263bc21b029931d62258c7098e70c4c1a34c718d320432637c2d118db0bb41874c6b88ea0562634c1e50361319e1888435086e0cca26ec4f509b93196188833098c70c4c00246d38042012a2f4c5e90da51a6622c861b0dce1a52344c6e70d1117b62f6869908b11bb637786ec95772aec20b8ab690630a744184c6181d2317e34086118d96184262ec29d11f1316e14e8b0c98b311cc1984c578556097c289820c893312642bf4c55893214da629c50b08dd053e0a78c5185aa0902627c2d503da0c3a626c2ed0561312e09f823102fe056261fc311187d3126289846e988f19d434046e18c2a1a443704c458b8a1592327c6ef0c9d310e259846e8b87175c2e14c418dce186a61fc3df078530f63408c3b8d961b7261cc47908dd1a36377868c8bc71a1429485e30d851ac636c86b0986f08f40ad4c358d42116a336c6910cd930ce1c78bd698630fe40634c2f872630b62558bd68ceb1b2c33a4c2b8cba1b6431f4c298796305a318c14b0bcb17943184387862a0e1c19945df8bbe189c0a64c27879630961dc8c23864630865e7867c8bfb1b642fe4c1f820e039a60ec3ed0775306e0ff8c0f0771306634886848d4b1a9422d4c1788b60ee4352c6a50d071ae43414c1586a2126a609c6a517b930461dd8201181f1a143488646981b085c605c175029530261288be788b62f9c1004c0786fe2f6a602c37f17d9300e08380a4980309441004bff8d4a116a5fecbf117f705345fcc63f17ef1b643134bf597e22fce5f3845a97e3085c0ff45f18db217c25f7c3df01692fb62558bda97d72ef433a4be988b607fc5f3c6a50c8b1ae43224be5803e01ea5f1c37717b52f5e5eb836697c3116c1c886a70cf20d9a5efc36517a32f4418f46798d2219e25eec4a708b52f6e5eb836497b3177c32e832097af178433a4bd586f62f4e1b2832317a319c45e7c6d90cb92f3600f808900f52f2e0d1837f1793041c01d4bc7803e00125e2c6db0cd517862f08bc38d46116a5e0c46708ca2efe1fc83c4977b1b2c3514bbb87220d9a1d6c3ad03c2120c27c416582ca06725dcc34106b1) (ReplayFast.packedGroup 6 0x371e6e383669ccb39947444ea78c8a07f2752c021021e0142751c48302913a861078e9f821e02d274ec6ab099930f62dd8c3c9d37118c2308caa9cf700a473d4e99804e330a74bc4ab0c693a562558dae9d2719941904e918d4e30d2747c3ef19a53a360a0846e9d17085c5f94e898b7615326dfcdbf099d3a1e34e869e9d0b086c0a54e838cba0c72740c26502d51ade35b84de9cff15a42a64e7d87f20f1273dc315000939e6256845a991f323c18f4e7782de067c0a44e7587da346a739c3cb19a539c6257827b86fa18d210ec27b043939be32e83209cdb37a42464e6b882a0eea734c41519c5399e2a78e658d9a2ffa5f9cbf303f9398e1fe8c729cc30ff41a24e5f80220d0a72ec4af0c69396e10b8c9c8c1b18340674e59986a1a9c246407d817a01f207cc0f90009395e1a68c889cab022400c4e5389d21752728c2870af9393e0f48c9b0121393604881f30035392e65581349c93144c115820a9c8f0b6c0d84e4583d613fa721c1d103a6079c0b54e4185f604d271fc4f51b7e133271ec511085e0f0a71dc569091138e61c883629c6f19d41b14e3586920d12719c5f70cf536c61258db09c6313d4243854509b1373e1bd8dce9c5f0f1c20783c29c5b092c0b54e2b878e14a2714c42f1b75378e2178de29c4f00245714e2583da06c2711c2cd056138866e38d849c3f0c5c64d4e1d862e31e270dc2d503ca0c3a70cc5a91c2f10e42d04e158ad21232709c5050a6a169a708c19708ea055a707c3cb0a51383612881fc8a4b15a4292490d86fe0dec4864e0b87962742479c37f06f623ca6b2c513044a3592704c1f109fd34060968d009c0f0abc67c4e0581a602ca701c39306c5060e0c181689c0319d41b24dff845a08226fec0b900f9351620b8bc308b619d460c8d449bf7344435c4df987da31ca6fbc23102b108ce119864a9beb19c45e78d0e9be70f1c20783b89be30f446874def87da0eda6f6c475032e0d5424f4deb876e37a61a483ed0689379e2b385369a6734cc1b34de587f210846dd4de387f236ea615cc2b03fd378628884210785377e2d082f90ba93776143857a9baf013c6eb804c955300245544ddb8a22376619984370785375e16d81ac9bab0a5c6044dd386f637465e1845b0cea19946e7c365081e0f0c1e383229b9b0f746324dcb86a637261fc83449b8f0e3c63d4dc586f636e26e1c3db078534562b48d149b83007c661408b81162f926dfc6b10d3d36f61ee83c09b7714441e24db988b6199469dcd85071e34ea6dbc3b70d0219f433a8bcf06c634d418e4db5896633120c5c18b04b605aa6d9c11501f536c610781fc9b5f0e4431a4dad86ce36ae62383b89b5307246d3c18d02d136962598cb89b4713d424541878382061c0b44da1822e03f26cfc3cf076d33162828cc49b3b19140ff4d41882e35026cdc35718b1366651c8d7d14ad365e2fb86669b2b0f1c19845a586a20d0a2d1c5a508ca168a6c9c377193d36461c8833e9b1f0d541a14d8d86aa0d126c5c3c719a536261bb8d87878e0cca6c2c37b0c69360e24f849b1b030a442bd4d7f862211cc2374d7d842e07f26bdc353068935e60058a549aef034c00d43b5878e0ed26bac38f1ae70d4c1a14d71849605bc0b54d6f8ad2149a6b6cd571abd334e669845a9ad706040b54d69825a01da6b3c3c7076d3596152820a9ac706040ab4d6186f6105c5ed4d57854e355a6afc505096616a42d385c90b660c3a6aec23302fe192a6adc21903f935661bf86349aaf0ab418746e588be056a368c6d10dca16ba6aac1c102fa05a26a9c5270d3a18fa6a8c38b0665353e0c081549a9b06040b44d4b845e341a6a4c1f50a01351e1bd83cd0645351635c83671a230fb46884d43882e0d0c1a2838f07da35061b38c470d7134fe60c862e9a7b07240b44d3b86860d2418f4d39873e0d0a69bc21517f534d61a48d33871e0d0a698c5050b62169a697c3cd187134b610b8bfb97f607f2695c26502d92f465e883629a5309946414d2780423496188800499730c442828cb89a4715a461a86c90aa134862598d1f86261b9a68ec2cf0361346e1e583b69a33034c0584d178b5613cc2644d158a9a121c2dc84f309d5344e23d83329a230e3c6394d0f86f60c8a686c3131a1704fc64d4d09871e0d8a683c513055e082a669cc19076d31d635286b898e30d241bb832e989f311c1b24c3998460eda373c13f0a0a30e236dc021021e040236cc31319351b561bf83628d97192433d46c18a260832328c41706cd116632884588d7f083c0a646b9882e0eea359c0b701fd1a6e2a983bb0b72103c2d4469185aa334a32dc13918e1194e09c8c74843b176410e434f87560d3a066c13b019917e609c85f88baf0a24627456f8bb615ba2b6c5db0ad9042e09c810a821304e4084410d827204322e0c5d70b8115ae2ed856a819704ec06540cf8276033a2d7c5d90b5d194632d86508c7b196c31e46258d361892324c6530c91185e32986168c0b194c30245f78ca617da30ac6910c29180e34886028beb1a442fa468b8daa1a2a337c6d50cdd1a3e373868e8d5b1ae436046138d72184a300c6b90c011aae36586b28be71b2c2f946a78db61ab234ec6d90d7d1a5e36c86aa88b71a9c22d44598d3a116234ac69708b11a4e34a84588cb31a4c22c43018cb20c02682c311178d049e09b81268253)) (q (ReplayFast.packedGroup 6 0x1582814c41706c9409e14b8bf0a04b18bc323901fa03e052a811c4c70bbd408610b83b70bc619f45fb8bcf029a131c191501f82de38b40fe501d84ce082280dc4ab0cba351a80cc45f04de17140b5856109220a442bf501784ca0822247c48f0ac540562538968a00f401c1a250138c5e052a808c5670a4d403e21a843d06e540361cc8c72a017085c7064fa9873231ea7c0c40f1f513b867c08ee0a013199c801500787da334a6b0c4ab1ac140161c78e62a00738d4190500186aa398271bce371a1d36ae6d583649fff12ac78fc37b17d512ee7fe84bb097b0c8c33386630bca1ab425e814c897712fc25d814d1e3e14a27fecbff0d522fac35685e50a52131c0a64ffb878e3b621b0c41506f60d82707c4bf097605347078f1f8d5a18b21b0c45b0cf219945ff868306c23c7c18f4ff9869a39ba7fbc4a90956263a7fac41509622f52700ce010cc13fce20a84b1182d3fc61cc8d8e9fdf05d41a68c8a9fdb0fb412585670ac53fae1cc8e629fd3002c4a64fe78402164412585b90ac93f9614e841918213b3e76785269fc70a7420c8c1a9fc30e641b88fdf886e0dd27eec92907a226527edc4a912dd3f66355866092570f2c1e6892a9faf103c1bb83729fab067c0284fd383023ca226ec4a709b939962568e648caf04ec32b4ebf894e3afa725c3151c953f462558d849b4300846d04f2b83023caa7c1c4791f053cde23d8f369b7b141c6de4f5185063d427c5c13f1f15314e2598c529dbb12ac76e4fcf88c6376a2b6c40d0ad93e1e23c8f869f9b11dc1f48c649f9714541e24f7189663dc2770c4b71dc131162858c449dcb142c7724fb185e63ec27e4c2ff0ba13f1e149857e9f8b14541064fc388f60cba7e0c515041530de09f8c369d1b0c4c7464fbf9eb608227dec00912893eee16682489f7307040b64fb784de05b27dac50f04d208227d9c5090a7919360f281cc8c0f0a2c055824284a7033c129864d0c0d3ec62ce85d28adb09fc2b64657881a09fc32b4faf8c4a04aa7d6c51108dd217606d885c8bc7085c2f183b69f571a7c34e85289f53008c1b94eb98ad23ae235bc4ad0d6d3e9e28683fb07893dee1ce8f7a9f4b16ec2a94fa388e215c424d4fa188e215c424e44db99c2136a377c6ef06c93e7e1288bf29f3b10545ed4f6389523d8a762c4571d891b46368856e99a3143c106855d19a12a8e1f78d9e938310dc69849b9937227041e68aa293730f2c1e789b89f370a8c105484b827204f409b8817001e212a7ccc61101c93e5e1378f049f2b31dc10d845b097b12f42944f9385aa08fa630cf5708323182314c6a70c513e4623d83df06653e3e05280df03fd3e361e380b49f1706bc3b74f89879635ba7c3c22d0a1214fa7c2c20b050208327c1c2ed02b63bbc3254f818a220ada7bfc3cd07713df6253869e9ef712d41ba4caf862232ba7bcc6010c593dde1a88473093d3dd60d181489ee7140c2b24f718b8a13aa7b7c22d0c953db62538e3e987b12b461e4f6b82de12827b4c21b0a513d9e10a81fe9ecb15c429c4f638b5a36fa7b0c109024e188c30c412988ae0bac0944f5f859616ba7aec5090411166e2cd85d29eb70a24140816a9eb308ac6354f5788320eea7aac025025a33e47a9c43b01f506ce66c8014835f06bc18581b29ea30c3418482810362055271cc4af1c7113e60f183af09f13d3e189831509c20e827a6c46b08c214dc29e82d905120c3a7a5c31106260d627a4c31706260ffa7a3c313062a0e8a7a2c5151e8a083417881349e8b0bdc09a4f4388320ee27a0c1a703520c3a79fc3cb18430edc61083209e7b0be42ae85d49e7719943574f39804e0e6c1b84f3786260d04197843d195d3cd625a839d06e13cce135816c9e6318143334f2f8302358c6a68d5502b2071c7958e1a8307060423a818302b2358c0b582f50502386a796c47b02b13cae7918f2981220052793c5b7087217542d44f2585fe04d2791c28502d53c8623c8cbc80db07a403680909e3f0cdc1dd4e5385fa394a78ec4eb1e3713c478cc1eb0a013c5e27a84cc9e2b0df418f4f138b5a14a26d6c4151b593c4620a83b89e1f064c0ab4f0d87723b3c6b74f0b83260562784c6170cf53c1e0c08f029e0b07240b64f0382ae0b540ac4f0187fa030a77fc2cd02b53bf616b80509df715fc2b04ef985a2012a77bc28f017d3bd61a683209de70fbc6a04ef1885636ea777c2831ddb07b4167830e9dd70f441904ee98c0a1a1a773c51507813b962e2855e9dc713b46a481689dc310ac1b94edf8a26082a76ec37b06c53b6e28982089bbb15646ee4ed987f614341e044998522126276bc2f90aba174215cc11b015d0ade21b843d0785091e15b830305710916123830904893b561f7833e912715244494ed3878e305a768c6650d853b3e60c86c29d9b0ddc6df4c8b99160c82765c39b06e93b26044804a9d8f0f3c60b4ec585d61702761c3cb18713b0610c8bf29d7f30d43538da290cb21d442a80db10c93af604480169d7705bc2464eb98d4e1b242468d710aa138de6398661071e38da741c37b1d053ade08285fd01493ad660c83b89b8f2f0c33a8dc6983b30641b3838f183a31ca619c3ed186631ca5efc37b17bd222e012888a9d671ac433846b583461ad2758c6790c5d3abe231846100093ab65fb814a8c4f189c0a54eab882e0ee2754c3cb0641) (ReplayFast.packedGroup 6 0x46be59e84b116a146b65a384ad168146ae1e59124983b19e460e51a9841e123429e4deb879637aa8d3c61101cd469610b919287eb1a341fa51a3842a45342f28649217246860b081fc986710546198e68a33f12c48cec4151851466e20b8b00a33308647f1519787963d0a8cac1ef20c918ae3158148a2eb092c8ba4ea79d4e42e28c9d01f0d5146462549166a31f0e6c639518d968e14145a15009842e408480f83ed2011462e88c855e9f4b2ffc3668fa4a30b140c8c25189853a08028c3c611178546162b8853ca3070f9c29f51818ae2157a8bfc513188545f620d8364a2f716c429c4c49896e31228bccf071a9a06046b1816b02b2079417a905ea2ef0e7c6c7517587da3e928b9cf5b1c3545c617985d4a2df08e40ad516d8a7e14dc146857c94ff129c5a5494994fe001c4a4515b89562cf2062c0c51f6e456c7204fe1896a3f828b5c19f1ac545a62598b40a2cf0a746045165853a2a527d6c4b71f59458e107853ea2c30864555515f8c7e1a746b7515d879a105c5e94bd5882e12ac5ea515b9cc6031403a8fb6a2b30ff41a351578bb6195a8aac45f07fa158a8a9c1752171454612d9042a29f0fb47ab4ea38706068c75140c584de0ff4730816b002603128a6c3cd2249452e0038924a293023c1874f31a2722d2a76ec21b07a20df47984df59bea3b728a3c11b061d45162f286492061450e25786a8a2830f444ed5109895644226e2c4ab1b8944fe4d590bb842a42ea876c21521d941d61bd86650cf241d418f513d842a129c85d4dfb882e37ea882c37d064537ee2578dfaa183430410050b5a20a42d289dc4af072a2f5a6fdd139183237ec5eb4367882e0d9c6238f7ea27312bc22d5137888a012a89ac1a322670e0c0838d97064544c625589d8a25f02240264e5f894e277a251c4a31b1938de1a3839f03923c1469e8e5f00f936de6db83ed1c6d350e1aa8d42a25b3064367512b834e090c6a7512985ea0732893c20f17e5449634386671bd544161e6906ca00f0f3480391049faf0c8c7eb83b8a00f0d24803512386ee3db2890c29d1675447e1c18f6c9c7f129c1c181a31c7d44765658471159d446e59b8471166544662b182f90ba53f7e79c839b1fbd313e2558c4ea22f0f3c1dc511583ee07d400c4c4f86f6313a877d0ef1795444e1bf8bcb222338cc1b2510f962a11c458c510d86ee1b72885c4ab21fd43b625590bb8d522fcc2f290ec9ae342ec35441fb9ae207ea884c4a71681441e23b8b42a20b0f347375103827204ec04e40cf8ada1b5c067510186720c7a87fc41708b62f5c60c90fd867a1ae287dc68b07a5313e20b8c4f21f30f2c75550f7869a2cfa87ac3831e633cc460150f388f22d0a878c03b21df17d431750ed9ae242e2875c0c91d7943a61e58ffea1cf12ac1bd8e56a1cb11e423b8a0aa1c72a2c23c8b4ca1c30f448164d979b2e00ea86fc1a3191943761c181a30075436e2e285a8a1b3285423d8a4ca1af068c63b50d58bfa18fa869c38317d543461c18e56a19f07cc04850cd88320a742f0c4a90bc24142861c3cd21851af610c8c028bdf07c428043ad951a11ec592417b875a05ec2f786bca1970e0c66f50c9842e08544f050c7879e300a77ac3cb1de943160d188eea1870f2c4f050c181d242fe30a8646a17b092c78250bb8bca42e2218c43106e942e610a814a891b159c24650b78952116a85ac215204942ce2538b26a16305b4141816898c30a7463050af84ce35aa856c1811a7942ae1378d6aa153064c1188154a14f083c0a550a588ba3c72851c0c9014542862538b16897b0f2c10b84bca13f0a240ce509d82ea3a12810c3cb2041426e00a834902de186a751c45b17861a7c33286ab17ee3a8c18f462b8c56133284cc26f02d5425e1e682151939425610a8bf2a11f086c1e7908ea12708640515091853a12a45fa4e01882e12ac1bd8e011a8d34fe69f8e84a11f028c7bc8e84a11b12ac354508b8d5242262f28e84a10f0f34190508584360f440518f319e620c8a74ece9d0cc1420e1e88beaa10307a4187507f894e2cd2751cea309993c6e22e85c51e363dc283ec3cb079a27da83dc4171d8d3c9e7938ddea0f30f3c669448b869a2fdc5e786970292337c262848aa0ef012c222804ea0eb34d476e507381a641c672080be8947363c0c6816902d63774251506f8c5e41b63328c191bd737ac190506b821e02c2834c3f91b193b467688526a0cf07c40fb804ea0cb0b540d6506384820b5c0585061851a15fa82fcf5b061d417608280e69f5716b42548faaa0b70b341205059882e36aa82bc16f0295415614580b0a0a712ac4b150518b5a163a827c11d0161413620786a09ffb0534267862b8d5618aa7eec1750c4d383e22f902a925709a464144bd9ffa383c25e4883823a0142435c2fd0ac1219e4958fdc90bb0bb4823485b90b6217442380df10d52176070885c90b7216c44180dd10cd412e4b184af12d136be253837b1b5d412664d81349def096c77b816aa08f0bbc0b64053811e014a822c5c50b3d410e0c4816aa083013416d804ea07f0f0481ec435078940ee0c6816aa073129c22d5035823a02d2251c341206a0d0425184e509fd40de0a58ea79d4e18b281ac1eb094540ce333901f8bca192480f5031842e407a817c67d205b2fdc5e7869d02960c8424285269f030ddc7c0502b8b8a))) (q (q (ReplayFast.packedGroup 6 0x2b0c231814f0666110c0a08fed1586118c0a78333086e0a5c91b8ac908da11a42d38ad3082a0e145634325852e11b40a084690b560c922f1c1411faa3fb45618463029e0ccc21b8143158248dc56483ed159e04fc53c846d08d20edc2f187e50d0e16ac3248bf1052e0c962c385a715a5053e0a0923715923fb45618fd507da053c1e38325076e19a433e523782823fb4561846d08c640f61eb8dd89fdb053c7ea83ed069205045678143158211b479f8ac91fda0f1c1e1842115a610e42118a1b048e0a742d687c09fdb050409f8a7902862b04567814f06923f541f68f3f1592085c19086670cc6179432486ad029a14a481e8bf11faa0ef42d5814102862b0409f8a79159e085c2368469052e169c56985870f3e3fb4122503d88da0f0c21b84c70f993fb614b814102862b04236800108d202b41de81010b4e48da7eac14f0692050409f8a79159e050c56082171faa2b0c81e8ac90796308419086670cc6192434186ad1fda149a81ec13f028640f4122846d07b60f0281ec141027e29e47ea8ac3029e0d2456781431582085c236879d247e0f1c19086670cc6192434186ad0a4e40f47f6c141027e29e40a18ac1042e11b47f681fd0a922b4291fc14102862b0409f8a79042e11b41e0879907962b227eacfd5205d48de50d9085853a2b4a817c14108da0f045648463027e29e46338d51204f23bc0d781a30ef61dd41d987789fab053c0a08143158204fc53c8acf042e118c0008469064a319c1f2844107ae403c1228ac9158e1e7c20b8669143618fc81381008cd30f1c0a0813f14f22b3c0a18ac1042e00045fb869d029a14a40cf84c703461e5c4778245015a01420a7c14108c648fc0a78141027e29e456781431582085c23686690f323f54817903da07a2b22817c1411faa053c0a18ac1027e29e456782170cd21e6418c83b107d63264069824b003605bc81b4fd58282050c560813f14f22b3c1f68fd520422b227eac14102862b0409f8a79159e085c0a786690f32000423483bd1faa006c0b78c9d06ee40b61b992369fab05040a18ac1027e29e456782170f3211b400084690192034c4e280a308820adc80790850c022b1c316837d029a3f5447746698282050c560813f14f22b3c10b814f0f2a11b41e5831b15920adc3cb414f827e050c1228141159e40b456180d3027e050c12281410cd22b2c5608a79159e085c000801b02de053c0cd824105ae02c41e38c9d06ee01441c188eea05b050409f8a7902862b0410b846318ca0f1c05583df00362b240b7814b0c5e18b460c8645076e0fb481746698282050c560813f14f22b3c10b846d08c619a41a18ac5205a3194561834d0f2a1f1c12283cb1592490e1e1924181a6427e21d80b0a05b05043348343158a11fc0a18ac1027e29e4567821708c640b43ca834d247d19a60a084630cd248fa817c14102862b0409f8a79042e4902816c141028604fc12280ab002e006c0f9909e8cd319a40a0902f158a050c560813f14f22b3c10b834d0f2a0914816863f248307f41258c98a05b050409f8a7902862b0410b846d179e40b477a83c707822b22334c141205e2b141c7813f14f22b3c0a18ac1042e118c1f6923d15860d3419f8669178a2fdc5e78c35029a12fc66f502f82822b3c0a18ac1027e29e4231834507da0fe4564902f247f2b0c91ecc65087a0cba817c217079640bc1db523b958a48e6004894ca46f0dec563523581a6005a919c141000945061e59140a463068c0a64f59832e3d62917c23d0c9543960148a069f5b0c547d64c49862a312286cd0e521b13cae1868f2a9ecb11c47b251e988e247a28b4c4b722d148b60a08e1ea457143480e4431805210c26e7c4ab1b9d3e563618f94a45300a450d5227821e03ea912c28b0481488e08780ae9cef39dc36e522186262f1a90fc0231fc13c8609f8f20a43b0b3c158521b86aa128290cc315028212dc6625217807e006290aca89047a2762909c19702b1484680f91249fdb0f2c10b8527076e3fb40fe520f828232ae18a8caaa41b0e6c1a14fdf804e3f7a7b2c5031ec9482e1f79209895e0e4422d8cd30cda364418d8634a40f002c5635205801629e2901c4af21fd3f5e1f78c208c9f1a1c33383cb1fad10c625b8430852b066c14a45518a7e14dc107856703fa32a42a842a18c9e0a82900c567094147f609c91fca3ff0f3419d51fd8276027a8fdc3cd1fe947e60ac815b02fe3d028fbc4a921a547d6064801aa28b451434351f3894207d427f51f18ace15828f7c99b095e263a8f6c4b5197947ae1f78c3ca3d3140c2b88536a0a312a482851e786fa2f6a8f2c0071589478e20b8b4686771a7c6698bcf0675478659d84b1165d477e20c8417174147761f783911a81476e20c8ba0a3b30fbc7ab84b10d49475e2588bfe95632adc2568ab0a3ab16ec2c54b83895e12c45c151d3800e25728e8c6a51efd473e2578b16a39b12c435451cb800e25928e4c3c71805471e8af8d5aa38b12bc5a551c3800e25128e0c28304e146fe2588c32a37b105c2578c16a377403c29f5163878e458a678c4ad19e13e962568fa4a0130f2c8044f3998be307a611c3cd07363ce41ba8377081e308a8dcc0071265308e6118f7ea35719248d551b7853a3d0c6078c00a36b2b4c2568acc9dd33ba41db50d5a1aa07f28d9d0d5014546c65a884ad1695) (ReplayFast.packedGroup 6 0x1f1e14580be8f3b145410446f18a1e0832372c6e5041518f631e86f08d6707dc048454d9f06082a2a3c507078514ae282916c864b320c15786b2829f0d540cb8d76819b12cc82240a9815210d4054840f0282053c1f6832515920eec33e8bf701990c96054841f02822b1c0a0846308da37641928ac2865f034c11f40cd819a02a40a0813f14f210ec21b852a829f03340548141027e29e4236846307822b243e4814f158a10ec21b8c67065e2b0c0a685e5229a1e720a7c14102862b0423683c115920334054840f029e15343e38ad107de0eec33f86870d9219240ff81fd0496151c06347c7887247a22a6c335015205042318acb0a9a10dc19983588f3b034c4e2454d98ca1f3c561834d0f8d151e0a0846d07822b24054814f08c62b441f785470b723f242a685931bcd151e066879d052e053c236814108d21fdc2a387f30a5a1fd42d0858515a51f3e3e4814108da0f04564846318ca2b0c06983cd13891f26054909f028211b41e08ac90f921f3c0a180a9027e271411f8f9305ae10dc231814106660cbc56183cd0ee91f3e236814f08c61f3c29e828701851f3e14080c28f9302a40a7846d08c610e429f47c586fa0d92334c20f1c09178e29f8447016916be5f68ac6819b053c2368463041e033429f843901510c9682680a8819b10d4054c14f0282000423485e306e62b1c05483c7019a27141f48fff158503360a0832515a604fc53c814315820854054800108d2178c1b98ac7029e033414b8e130f2e0dec1f18ac2819b03343018647028204fc53c81431ece2b02066c141027e29e40a18ac1042a02a41e380a5019a2fe40a0813f14f2050c5608215020a178c295c14d065f050409f8a790002067c02890c4819b0414066814100020a5c06f8bf0864b050409f8a7902862b0410a80a9078e0c943008645014a0cbc0ff43258282000423485e306e6475c56340cd81520f1c0a7814102862b0409f8a79019a271410a832515a614ac56183dd15920ee460d867d1d6e3672295c1410bc61f3a197c1051b390c960a780a9028204fc53c8143158203344e282150f3e0f1c2348e13052e306c1ec8ac8819b178c3e880a9028200042348373158e1f140a740a98282000423485e306e62b1c231833315860dec0a0813f14f2178c2318333158611b4054814f0a7a083c29b85ab07862b24000846906e62b1c3e687d1079a105c4e28a1b09563ff40cf81a31d4a23ba054c5e3029e05040a18ac108c60cbc1a480a906662b0c066820f0a5a14ac3e887d7063e0c94615452b8282178c23180a906662b0c00084692059084608e8448819b050423680a90bc6118c1998ac3000211a41b98ac7029e14fc1bd814108da02a41e18ac90bc6118c1998ac3000211a41b98ac70f9a1f441e68417138a491450d40a98282000423485e306e62b1c0a7851902862b0409f8a79078e14ac29986690fa21f5c3cb82150422084c4e283e907c22b0c5648c39082a105c2d786e90dd6182c31081090e6a02a406687188cd3053c299852b0282000423485e306e62b1c33489c50f8b0fa41bd8ac28cd305040a18ac1027e29e410a879f0f4e0c940ff90230c7d0cbe0a0800108d2178c1b98ac708c60cbc56187c515920dec33447c58f8a0fb40a085e308c60cbc5618567000211a41b98ac7029e050c560846d0f922b4491b8415082e2b4c50d923f076e0f1c1e689c519520dec9224ca98a7e167c2d3820f0b720a5c2a68ca903fd49160a78141027e29e42968e9f11de068c7c5523f8282000423485e306e62b1c3418c46a46f05042f18463065e2b0c3e7c00108d20dcc563837b0fa11f260a085e308c60cbc561814f0ae22b2c3e487cb069a398456247c98282053c2b88acb0f8a155409f8a790bc6118c1978ac3000211a41b98ac708da105420b8ad31436167c295852d0956406c75189c51d3e23ba3e2c1410bc6118c1978ac3000211a41b98ac7029e11b41e2834515922b143e78ad10ae22b2c1a687cb0f921f141d9835f06751f3e1f787f10f921f3c18d835f19a547d617b8270a05f00245625027882a12c42c5458d895216327f6c2471fab0acc17880fc9b3b05040a18ac100020a5c14e8bf18202286a2f1c43d088a050423685e3078a2b248178ac317e21f941e68d1913892fc60a08bf1158e178c21e846308da053c221853f041e050c56083c5159211a420a8ad31a620a5c0ff8645188f12ac5ff4bf1887a050423685e3078a2b2409f8a790712409a2f1c377029e05040a18ac1027e29e42368463088a10f415b84430a7e083c2f18ac7071223bc0d781a3029a1dec3c1862d064a36722f1c46308da053c29b853f051a083c0a0814315822b241f68001027e178c14b81ff0c8e306435c8a1b01fa0b3411f80b90161178e0a0814f000211a4698810115a6286c25885e28cd3053c0a08143158204fc53c846d078633241e383dd138a2b0c10a8323193a199c0b7860523ea028a2f1c6b9188e40a20a7c14102862b0409f8a7908da118c2348acf1faa0fb47f68ac3246e2b240a78333086e178c1e789c50cd22fc43238c1907760e1456384150d722b4c50d84430b4e0a9c22280b1244a02d2334c5e302823f547f68ac308c6053c199843702862b0409f8a79159e085c2368469052e19a43cf84431002169c28d8ad30ffa161414688030aaa15ea334c1411fda)) (q (ReplayFast.packedGroup 6 0x192e050813b027204f4125864b04b609ac40988a101da226406980f1002a202c0c291469027060423c880f9e82055a325c24b1146192c069889901da228409f800b0e1f22ac910880e8c9702b445181f90c961c36044880e8e1704ec09c81370e1a1c3c41b881c8c9704ec09e8137101a00542a2c2f7238102b6050824b04d209bc12e826d015a2292078c08f105608ec18740ad914603c444c80d3027604e409e854504760c3c0038897011a204c056880a8a8b034c1f380b281eb07b472340f181da228423c91fd027604e409e86030c8e07f4107800b02b2056c455818f1e823984723801101e903b610a90d523f9028645d80e3116602841e383cf0796226445380d3016602c414082d71b3622dc07688bd04d209b4120830f08f6063c00a81ef02ad03b6069813b026e150c2bc8569106a02f4420843b0766210a050c0f1114622ec07188b3027604e409b80ed04d2095c13088bd0c961514107870b01422264115822711420c3c0f9801b0692205c05e8833015a207240bc20f027604e440b88ab07de2094056883c902f363465d88b7114e05d464540a1827604e405086030bfa1b0c33e8d6f076e2a8c45b83ed102d1c2e07188b3027604e406980bb1132028430185fd0d8619f46b78aa30e15205e6c688aa8c9704e409e81370c9602dc372c81708822062325c13b027204f44058441102515160768269117a038c2a288a10c962aec372481f9f321a02372c8bb027604e444c821b1076110440f464b917604e409b80d3016e226410d8847088221a22a2c26104ae09a409c8137105e0c3c6b2864b0a8a034c05b800d109a3cb41f54545827604e409b80af103a208c05e8fc907d620944168f2d0a8a065c2bc88288c9731bc16d86e481db22ec12588a50c96226406980ed1063083c55d482f83de07cc0aa482b85724522076c24b1176229407188b30c96226406980f1114607f4323863f18321a741db83b907da03b445e83ef1ade1c2e4558d8d116d03b6060813b027204f4076870b10161c24410c00500ca203a076c40f01da208467c880e9043103c44f8417083222bc45f84b70a16111c2d340ed81da0b44626464b827604e432540f19176038c459813b0272092c132825b04de09ac45280f111320f3c325cd5b043203ce3238603014103c645e88a5028222ec09d813901a603cc07883ed07de03044558c631b1a31cc45b857d00e215a409a8113105103c607883b681e722ec1e383cb016602c445382d704820c3c23d81811ac607bc00a40f18cfe1a1c3648649190e07f445b821703062282072ce33006d038e07180e501e2229407988990432085445d88a1027e329c451864b1c3a203e00388968c97038c07888a501e6226410a88a1062e04fc00280e5043222ec23c8f0b02b6192c09d8139027a04dc44f880f1042205c006881c90430b6c0218122901f067c28382f7017a3d041e08dbd112a0f1c89988a681e7039406983db0165038e12580f1114a03cc44c80e5062e07f43238615101e22fc09d8139026e034c38980af105e0014075889f053a038a407c24b01e22294079889901ca0c5c09d813d026e034c38980af105e203c0028065007a02f40758ef10055039607888a50496083c07280f3113103d6009880a81e7435488140e5862e04ec09c813701ca034c41880ad0e12207400280bd01e603d47148821104e22fc21f8587105520c607280f981a6044c05840e5841e03c44528139026e092c44f80f90156029c418840f01ca184432181fc9063227c4528139026e0f0c1df8511017a091c45f829d109103e607888a5113e083c09d8139026e092c07c881d017a07f4323861501c6039414e840f1b7622fa07cc0f1114a02b416b8c4d0876227c09d813707860efc28880bd106222fa078c0f101f22144110822701a632a4056843b0fed32a609d8139027a04dc40e880b05ee3d14046830e90a303c4427c0d3157520de01e80048c13034c05740f981e214540a183170c123f0407c8dc28c1303c428a8317027604dc1178203117632a42178439117e182442780ad014e0f0441988371bba146c41a484f827604e409b881d1092213c055858507823b5c428460982861822654c2031f961fdc05680bd01fd03c665480f108461fda078c899028603c410791031952387c44a85ff0be604e409e8d9d085a22bc1bf80369b3b32a407882031f9602f422080fe99532264078820f220617fc308813b027204dc44f80e5081e3f2c3fb80bd0176183e220881c81e304e409b8fc1052e03c444f80e30c1e17f46548c6d887631b2654c8990a2a367405e8ca89b3b226428a813b027204dc40e80bb19530f041e391fc81e33f040a1831701e203e409d8139026e3f2c05d80bd103903c67e080f118db11043fb4c2b87b2151a441c0230712220a5fcc28118d92fc61e782192366356a5c9c3cf2331096612c822104112e260e38f3296070f1c05941b381a606ca55dc0af088202ca510c5090415287e49c89890836265a50eca1d143e105c20c8b90943f2e4c20d8b88943b293c5248415148d273e4e78a191422105450749cf9576106c20c8aae939327245828a1f08362be24e4c9c90832105450e49c9a33628823fbc515078513962728e448fe70fec13480c68f9f16b450a47c98f922b9c57583cf13911f263e48e0b139d1f261e883cd1605) (ReplayFast.packedGroup 6 0x43ec34a465388da0adc0a0846902860ac44e089c88157110421e813f0156101606881ae8703050c2c0858705661cc2068c001027e01348ca805081571104068843f0f0610f43b784690002014421a900f028604fc260877f0156091473f85331c460f6427f872311fe1e0c260877f0ef611b4234837b06ba24543b9841509c2167c48c40ab88820344394843f0f060b2c2ec84350ef610f43b7800100a211a48078143027e024c1f383e507b602ac3888723080a0e04475440586f623ea1c0c9211226247c488902107021014329472387060dfc59040d18002110421e8051087e11a480783c7041e050c09f8723048a024c1f283db0156391c0688033034602a45458a89150a201e255800b1b6e2a1a068c13f11ca0b1c0a180a911fe240447d88f9120e0dec64e90210e3205cc20280d08e470f9c73f85331c46146421f843d000211040288143027e391c1638ea70fae201c01984c5100a140423f8eb7059a08fc182827305160ac439180d9081a042c620856e9d6f10d421f8801087a1f5c1ec844108d200048078d3102021f0450e80df06f62372753c43d087e110472382c707ce39fc1ec85330a3211a40008051086a403c09f84c709861f443ea87d30a0211fc75382cd1a6204043d889cf0b0e037c0d188e09d4f050c09f823f060a09cc1458719081a1b442c0858705661ec273fc143027e0c2c186823e9c8f1d1426387349c4711b423183e30666110c29b41e382863334084876b01b20bc4711408583c60212121c30b061a090a307c3df1bb100fe01f80148087034c057804305b6183a722c12d018138ce3f983fb0de203dc7e544db89ea136c61a4dff81a60302660c18503120c3a52ec50b0966436a523c50707ba37622a0c313027e38440cb8541141f0d5400c488985122aea28bc38f00d63c9409a8e4106060c1418382f705e2024464c80d307da33040008003007e00f40118041015e02c421a83a3041e0f1c1f2843f07ce0fe41fe834102da168c00d85171bce22246ff8a5d148e12ec5074dff9bce37fa705c41517ad37fe7e88a1d17ad379e25484ab168d222643a8d41168639cc5904875967a3ffc591451781620f1c057820f1c2208ac0a8851708de140425288891bce2c4c59e8b2316a20a7443a4de79a822d1c7f18b10911328ac50d8a23146609446ce487586f6222443a4cc18122379c1898cc11bfd379e1d183151bce00126ffc0d30626330c08e80af01620f9c1204de7815236ee0058dab800e25826cec0af0162083c1e38ca499b312dc7ef431d869a0c72367c20d04122174166830e8d5f117c2bfce7d07f214ba2a7c3cb1b5514be21a83c0892309bc0b5856309220a44297857e89a71b3c35785690a9e134c71d848702de0d240b5834504960fb4643454f8ad21b3c3578e7f0a9e0fb4125834502d60d2475d46ef8962105437746f184d21bc2654c0271ef5313623d815697bb0e446774ba3882a0d92528c4ab06c521a61178aba90a3009c79a484d89622f72425c143189121260a18c78908f142c2b14843842e40da36ac4ab0da921065fb8e84907b0f34610483b842a3a9a41bc14118c520d61a88c58906711cc7b5482d862645fa066c50b019920ae23a9212904b143c10448238a1237fa410c17f02d5207675c8b2a902711d440948198e9a05b417d830e902f0df45e9481398d63bb40ad480d84ce1d322dbc5b7084210fc3fb474d82d6079c0b6471d830a06fc0b447178b6e10e461547158a1e4072387c4b309fd1c3617a82ef060a0c0c124823f0a120832385c2f701850b0616382c110e91bd61528ede8d1f1a3c52891db17311a3e3478ba30836294a347c417082a296a20ec6930d1e1072372c1e903a5192e07581348c1f2aec091435f8e2a1c5c00240ef85ea4202076c0ef0009038e283853e815b1d2c3a68004808f011c66c40a181c622cc05080ad078e03b406980b711320f34453847718ca0ccc1a48445109503b605080ad078e04ec09c813d026e092c07680b3041e08f411788a1114a07f432385f506be20343858895034600d21afc24b014203b405683c7016608bc452820f03fa191c332823d11420a0417b835f114e40dc0b7801b002a0d24078831f070622521afc0b108ee03ce222833281db038c45980a1015a0f1c09d813911320f344538477066603b405e8445104a0ecc21b882681db04ec09c8137088a2072056c64b112a038c45980ad117a04e409e80ed0286099445180f301a622648fe85ff0c0217f42f9867d076e0ee41f788ab0626001401b800717fe225c1af8027115d03ce05688bd01da0994451814301c622cc07980bd0c1e0fbc4558313000a001c44b812d004e0d1c44f88af237a22e2307c13b027a205438e882081e704ec09c81370c1e20ca076c24b114a03cc45080ed1132034c55d824b114a038c45980ad117a083c0fe86470cca30641db83ed07de22ac1a28d7b06920c8445340f3814204ec09c824b0a9a2294372820f047a07f407988988dcb02843258479112a04e409e815b033e213c44c91fd006a17cc2ff454d8a1208b42a6464b8c96229413288a304c2095c0a180ad117a028407188b30dca1bd444c80d301e2005237ad1fd0bfa19f41db83ef0e1d1b9632588a504ca228c1308143027204f409b86f5016e003437246f58e1a04ec09e8137101a1bd464d8bc70269)))) (q (q (q (ReplayFast.packedGroup 6 0x1614485812983462a5207bc05b05820e04723838102860b3416182b305de0bcc183805b01560b04224824701ee036409f846d08c6038429b828d047e024c000804900a20b1c08486190c460f5426388090eae1e44094805500b2024438343d58fb21d3c3c3812900aa016404886fc8703050c16682c305660bcc16f805b01560b04224824701ee036409f846d08c6038429b828d047e024c02487830e521e143a482cb08ae3d82161c2cd0092016c05582c10892038428c81430b02167421482b1060e0bc417782c30f061ca43c287490ece3d7c37186ed1d8a134426a84ff0efd0b0e0a182cd00b602ac160844908521094210813f08da118c0708537051a08fc0498333058604fc0d18a8b242a2a146b08a068587050c166805b01560b04224842905620bc418382df0b3a160409f846d08c6038429b828d047e024c28c8e47058e043430c86210dda1bac1618f5f0fad0b0e26284c7100a20243ab84ff08ae13442e042c188da016c055846301c214dc1468049041e11a40a1813f05ae111421d823f0226047416082b1048e0bcc2cf42c188d211b42d382c305821daa161c46d0786118c19982c30f0610241ea42c388d2118c00083731bce11b41e1833305860e041ea42c388d200041b9846d078604fc3bd8c91139d038602d8049015611b40a0800108d2050c09f824501c20b5c222843b02260474053824107860dcc1828273051a0a2415885a7084e1e0c3bd87110eea1dac3c087591392273c2c3840b0586146c0ba86d0884f11a423685a70786118c19982c107aa0e04204c46900020dcc09f88010346273a1eac46900020dcc48583d50fae200450e840586f623fa1eac4c70b0e1f421c0c46900020dcc09f81a3098e273c3e842c18f82131c3d8429b828623ec47c837b053a23fc21388da8423050c14d88f883af1dbc018838306fe1be40488851164106ae09680fa82bf002c34740e1828604fc0558d19048903460008469081e0dd42e9839d09c2024409a87bd0df61d2c1d7802f0d31016e0558143027e0b64223805b048a4154120405b887211a4000844306e611b405583c3088e0b64024820f028604fc28c852d0b62016c11f8093016203440d580e101fa0bc408040e19bce00040288463066605040a1813f048e273c4e48a1d042209f4160873103ae0384399872500260bdc17d87270e5e057c39542c1858e037c3d887bf0f6600cc20482c1021908461c0872883af1ce418d8734835711b405584390786110c2d8804905b2111c28c852d00b6050c09f823f012602c4068846900020dcc1598101028227244e7830f03ae379c028820f04221ca43a187390e6209f42ed8409057e03840d58725016e02e4397873d0ac609dc17083b30a922304656421184220e063ba87810ed6102466682c183561872108c21101be09f60d188da835717a40d5862684230b1c3d887bf0f6600cc204810d0c3a17a40d5875d03ea13143de41ab84fa05d42b740d182861dec3fe87e50fa21cfc1638409006604e4086861d0c4217a434583d506361f2c0d582b301a21ee20d5c5db05be004c3b181df04fa0c02068c30f03ae034413e80130ec503462ed814102860c042b582e10a8609c43d6405b80020144234837308c60ccc23683c302860c14144828b050208d4159810100b61dec38f87e50fa21cfc04b803311a60dec468405b8002014402d87290e861c9c384872f0e62176c0ef82e1057e195a02dc4630666287402d80d107061f5438c82c10f62037c2f340d18eea00cc3e6405b80b603443d980df11ba237c7fa88e081a3000404b83cd06be037c46f40878f9a025c38c4083805e00c43b7405b91a6235420d88ca809304fc02d80490886111c202405b85aa02ac0a1813f048a3144186828b209e06aa024c2d5015611b42318143027e14dc146823f0106103c02482110e05012609f9065009204e406880ab028604fc16a846d08c614dc146823f06ee020c04985190e46067c1078469060e075c0f781e503da1c0c1c484d70702127c2be8e61010e1fb4402805b0bba0ebc1d0869509da15543fa40878286021a26bc1430e0e17e431086eb1ebe16042c382b30df50e060558723028604fc16a846d08c614dc146823f0126020c068804903de07940f687030712075c183813906ee14640cf8381010f17e430f86210bd61bac7af85810b0e0acc04387bc8703118c0558d5108da103c1e18519041e1fb440285dd075e1a543fa805b17720d047d083fe80b71e444028469027e13bc3f08be52212016c26b8ffd1295012622280d10e821d142ec80ab0e72050c09f82d508da118c29b828d047e02c4041840f012614640a08001035e41946a8804907120c1c0f281ed0dee0e043958727027a0ebc34a873d12261ccc39b8fa104e21cbc05c815f01fa194a39bc72b0dee11b40a084690afa2ee42ac85550e6e2f94397859f00b6057c4ad491386920062068c13f03e24192041c08301a2111421b873e81a3050c09f82d508da02ac2318537051a08fc381811d01a1020e0a1813f05aa11b405584630a6e0a3411f80930a3204140418801086e0344381c13f035d020e082872305aa00040a1813f0bf2187c31081af20ca17ac37580d1060e07bc0f281f11ebe10dc381878d0ff2160404182b300aa016408081350ea51c8e09f802d035d1a5622583b30802) (ReplayFast.packedGroup 6 0xb7402d41318252118c199802f08da050c070853f04362dac1bd87cd079a026c5be873508760f0a094c02f08da118c0a18443087a038429f821b1631049e070821b005e11b4231800108d2050c07b91bb162103de0a18b1881c300bc2368463000211a40a180e10a7e03dc05a811d088a10ec1998373024e24345b383831221049e0a187d70f9a148458c410d800211a4085c389084a0dca07bc14313a503862348001201e0f1c0a189d316220f942558f1f1619036e8a08b23079e2752068c79f0e5a1e9c236800108d21e4c2d381d68197050c58c802f0842108c1238b6314620a743c940ada1862ca2055c9fd042a2dda043c087042a086c5c040879402085c4f7407b800204fc1678703009a016e0f781ac809300040a18fec805f0b04043846901c200bc4e08143059a016c23680ab027e118c29b828d1a3208fa017c087086e0b040558143009201ec065802f0b0e1cfc056829d020e34644e940ad810e10dc16080490002084408081df005a04fc06e402f81960b04043843703be0844024807b01a2036c0168001020211b415b805b0156118c0708537027e1cc401786fb015a037613e8a06815b1ee400084690836106408380dd015a3c947e4806b0aaa155c1ba80c301a627e206dc00102021d1c40187c301be161c51a40d180f60b0404384370422032c2c285830f71032e0ef8049027e04a203dc0010582021c21b82110202016c3a287c11002037c03d88090b1228d203dc05b01561fb40438437100200041608211020211b415b87c10e8a037c51583b30fea118c0708537051a050c09f85551dae17447e48303065e02fa024c0010582021c21b82110202077c23682b700b602ac23180e10a6e01243a287ed0f82200416380df021628ac03d861908260ecc2c486230fea20242aa85d11f920b7c093875680930b040438437042202ac06580490f661f9406f858700f5032e1608087086e084423682b70e621cfc2c3807b12160e248f18b5080f700041608087086e084407b404983be0b24043843708da016c055846301c214dc1468143027e078c03d8049047e0c0c06585870b0a1d4c40182e501b6174408585550c321fc43118455024d032e0a1813f08da016c055846301c214dc14681e300f6012411f830303be0b241608087086e08443dc874b0b06113c06e87c30216174430c85430aaa1a343db83b308020fca024c0010582021c21b82110202077c23682b700b602ac23180e10a6e0a34024823b0986032c3dc874b01ba04c44418a29082a28aa065c0010b0e16143fc87531006036c098804b03ee0c3c27f82fd09c21e3403f87dd00c624ca03dc1e300020b040438437042204040ef846d00b602ac23180e10a6e0a34065823b098603442c385850ff201ec40140d180020b04043843704220404236805b0156118c0708537051a1ee43de85830f8601ee7928fc905fe47a418785d31e3207dc270807a8197078c0ef80010582021c21b8211020211b402d80ab08c6038429b828d0092050c09f823f060604d4068829b0592032c000810b021a0b0c04b835e8197000430e860b02620b0c1af80970816032a068c0010582021c21b82110202050c09f846d00b602ac23180e10a6e0a3411f8303026a077c02480b9053604c40a1813f08da016c055846301c214dc146823f060639fc0f181df0592176400082c1010e10dc1088101056e0b0c3dc87b70b06106c20c84010f86034448f42c3828631720f1c1df059200041608087086e0844080846d056e016c055846301c214dc14685190092050c09f8f5f0dc61bac3468621021604340498097047e0c0c0f187b901b61d4c09a890b0537000476441e38282000406f80dd06be02b405c87b708960ecc20083f100162c120efc087086e0b0402d80490f06078c0ef424d997e3d7a108c001028608420f1c04900b61e0c16087290596021c21b877b08da02ac23180e10a6e0a3428c800108d2050c09f85811382167c7af82cd05e61bac11f82b10c42024c0f180fc83bf00040a181df0ed608461668fec83bf1dec3948001052e075e06f858701ef040451a40878582016c02480ab08c600041998051010e1dbc3c1872901ee00c437c84c10efe07dc0eb84fe81ef012402d80870f060b0439482cb01ee1dac05587750ede11a4231800100a21124199846d01c214dc28c81df0b0216847af86e90dd619bc310810b021a036c04980970e92130473f87110efe140427f80b9092613843bc876d0ee60cdc1a7408781ee118c024805b00020b0402880ab08920ccc04387450fae1f0401981b9084a077e14d890a8373101447d41a191d20dec4754131827e09f446b4087810e03dc26387b105821cd4055805b01c20004024805108c60b0c16485d908da14dc0a1813f09861f4c0d0808303461bf45418a9503ee1acc14e8501140e15c407d81310ba106863d8890b04221cd409c8001028604fc05488e511f2068414e827d021603ec3108fc90602155c12687a8810f03dc26387b105821cd4055805b01c21464000804900a2118c22482c305920ccc23685370b02108421284291ebe1b8c37586390c42130c3e983810216043406d8093010e1d3c73f80b71e4a140427f87a900aa125426884e305c21d7c3c381df03710e0609f81a315162a145038d6115110b0e23684690b42131c09f87b10fb2)) (q (ReplayFast.packedGroup 6 0x414a1baced106450dce2588b6286bf0c2c1868240869f034c05880b3022203ac1208281017d0cbe1be8d3a86570e0c0d18c8e8637117c1fd84911db10c061c98e9685cb3a1c29342e189523a8a16fc3fb07f22e7a16dcbcf0cf2373a165c42b07850b267198f450fe50b1e1bf8f628587082c7c28e1a8583171425984ec8377170c31e81ba85370c0c18581d284fb31a40f2830303a509360f4809084270d441f183850655084617e85d083df0f5c0f7833283ef0c1c2e841ef87ae117c1e141e388e630546c08f7683bf0d4c91e408589f217ec04241d78a9a208a04bc095012e1e6a0dcc50707c20f020d0c20b04e1013600f86dd05b60132098c2930af502161d78084824f2a1c0d188fc821b2ccc27a8b3482130b34177830e81ef056c0ac8205208e3bb2070c4af03460dfc27a862a80fb0e7c03e834681bf0bd48b940d1903202fa065d0a50665020e1078b0280f711746c1405b87f2403c1df4049825a02fa019c3bd0a7d00be003896c801f1c2c09a4001800211a409f800f009210f421f8441201e016c03d8051010600bc3eb87830066032c0d04083809210fc21e805b00f611047238728805f11a4024843d00b601ec000844100a2403c068800f005e050c09f80df010603845418a8915220dfc28e82190b5a3e2c37e87d5136e2a5426180af07ca0f6c3e98293070207dc6ab40e1809204fc06f83e307b211a4000900f078e003c0548a8915162a141bf880681bf012421e805b00f600042208051001e04fc47240cb8002012421e844100b601ec028800f027e0f8c1f2810880b7012421f8435001e11b42348143027e169c02d80cb01be038420d8a8322ca1ee2070c049086a30ac1ed84690002403c068800f028604fc54c89bd04322aca06fc049086a016c61583db08da11a421f85a701a2003c0a1813f153a270c10c8abe8197012421a805b18560f6c0008441020203440078143027e282450a8219134501ee0248441087a01ea02dc469000201248078441087e10d4007846d028604fc08085a701961ee40708a83053a281a024c00f005e11b4231813f01be110c21c844706660f0c05a804901ee04343ba805b035d043606f8443027e003c2318333005e111c05a846d08720f0c02480f70f9a1ce4000819f00660144084404988da037c21c83c308d20004221837308c60ccc223800f027e16c42da805b009206bc08089cf0e7e1f443bd80330371042647680d1001e050c09f88cd0432239a06fc46d005e118c29f80d1001e00042348143027e2a0c5488219136e02d408984450876281c199837307862a145448c4f15150346007802f08c60004234813f01a2111421d84410f2e0ccc1b98a8506f62a22068c109005e1e9c007846d08c604fc068853f0f3202d454889b70b5a0f3c0868a9515163f3c54240d1821200bc21a80df01a10436084800f005e11b4231813f078e0f4429f8a908213003c017846d08c60004234813f088610e421f844706660dcc3cf83c30f3202d407b85b10b6a273c024810081ef26e45508ab907a226fa070c143027e2a748b28a1881bf00bc3d3802f088210f43cb807b098e1da2065c46d000211a409f81010b4e273a007c00f01c200bc231800108d204fc2218439087e016c3cb8373066606bc3b481a30371003e05480e1001e00bc2368463027e1e9c0658797086e0adc222843d01a214fc3cc80b5052e037c28d80db0f4a0e2c6328499035e1d6c3b481750346366c48140df969a430c0ff8b290c7e0e2c5fb9231120d032e01780e10f4e11b4231813f0982131c3d1876903e214040d781ad05b60b3c068843518ce14fc3cc80df01ee430c18d879509261e9428d80cb169903de59485ad01b6108459640e1801e00bc2368463042e043409381090262038429f80df01ee241a070c131024e0424086800f042a084c10b83c708820f941f383db165203845a64131824e0424086800f042a084c10b802f08da118c864853f07c60f641e3844113aa276c070c37b1fea2f543eb80e10e69049e086800f042a00bc221843f088e016c05a80f7119d04360078215005e0004234810d088610e421f844706e602d44ec410d801e085410b802f08da118c00084690212043480783730a7e10ec05a90c8821b00bc236846313b2460c5a14109801e00bc2368463088a10f405a853f21910386126810881bf00bc81a400f800211a40a180e1001e049c22180de801f04c4070800108d2050c00780df88720dcc588400f805e1e5c070846d08c600040a1813f0f4e130426387a30ed207c40d781ad05b60b3c396804d01be10d4633853f0f3202d400789eb13ce27c4086841f0b5a0f2c5bf400f827e00bc3b481af0282050c04b87130112003c3ca831b15aa04a6003897081c300bc0a180e102621e5c094837f0ed223e4263805b0f4d04c6017846d08c6050c15b8443088a10f4589853f0f3202d458c83cf13a504a609f81af005e11b423181430f2e016c1bd87a709821e8c0f881ad05b60b3c06f843518ce14fc3cc80b513ce2dac1e785ad16d210845b640df8f261cb43d3846d000211a40a1879f0202169c06f8587148503860a1812901c223e407bc1a306fe3e2a070c12908da00042348143027e016c070813104360f1c21a844100a201340f781ad059e169c07b83d9163a3fcc589405b800204fc2238051009a) (ReplayFast.packedGroup 6 0x1b4a310c3e5070a0cca30fc477148d187680c8c52807717c45e7803b064604147c6461990ba0c3a0fac1f50339182e149857c81b72a2c54883cb150902b606d80ad169917fe4f689f10796279a2b1c51504ca158a2f5c21b1ade05d484486c48bd30d3477545e7869a20f22f1ce490456135c76d45dd8a9a1e722cac3dd0a8d158e104854d89923f1227bc4a71c610bce2b082f30ba51326166885d0e9a417a236c4730c1d114e11386f488230c342bd845d00f607d42504379804e3b82165ce871add00ce2838595006509061338c82828308547c7413d8a220b2a09dc45d08ca14f209cc41108a60eea09bc4ab09ee0de426440a188be158c2988208813f027c01a88ab18e600d4455809f0142004445980c3023a228c06383170002178c002411d868a004c0b540e58a22183a054c4771b99027e01a88ab00220fe44594035806a225400888b3062e002c00480a9178e225a01ac035114e002c00480a91146225c0508f051172027c65588ae813f04e409e837d01ca38e201ac0350012225a01ac11d112a027c00888b3027204f409b845f08c611ec1e18cab1142103c45781a306fe12ac8888034826f027c1998377002222cc6ec846d0a22387465588bf113e3374457411d801600240548d05112d03de22f83c0813f00441eb88b2802317744558011023901ae2588e0a802317741d880111132028403588a5013b32642a683fe80d7028404e806b114e004444c8311028200142f581f9013e034c06880b1017e0b5c075889f026e22bc7258023241e0c141838fd30481027e04e80111c0a226204ec011113201ac1f288a6808b312c132822b01ed00462f5809d0bfa19f46b3809d0bfe17cc03588a70022228423d8141062204e409e8d1306ee00dc44a80451ac5027600888a123fa0f1c03588a7013e32ba008c01102d604ec09c824b04ca229410a90d5013900462f585e90bce0f1c2ee806b114e0ec409d813d02de423c45d847718ca004c00883ff102917a6137816b02de17a22f5c5dd11560fbc45e85eb213205bc30588990c3217a445046198bd6177445583ef215622f2305c5dd11560fbc45e85eb04de17ee1f68c988bd7177408e88aa813f11ec09d8139027a440c04f820f078e3cb419980130022111440545e9827604e42f4814b1ef202722f4c20f042a3ed445245dd8bba17a405080c28bd3177403588a706220fb40508353017e32c42f480050bd6019444f8137115e17e60118e4c8bd717a46588cbb03e604b469380908bd3118c0ef45dd81a617a403588a706a60fb444c813b027248f423b88bb079e17722f4c06b1af6229a09bc139026e105c40f86b88bcf04ec09c85dd9dd2027a2ecc37f1d2d053e1a483cb17b104be25883931c1501ae050806b115604bc0a783c7079622ec08e80d181a602cc11d823501a1053e050812f19320fb41db867d179e04bc069806b11560c841a4834d003622dc0c6811c827f08bc7da412f913201ac45583cd0bb2180433180a106420d3445b903b023b002c451406b814201ac64c8899079a17643008663200501ae0a7813f07da01ac44c83cd1dd21762035c3fd117a2284050813b01a602fc03588b7023a05ac45183e702ea02cc41c822f04a2229208ec0a101a602fc189812f023a005c0f98065111248cc0ce411d827604e409e801110161bcc08e844519562254408837d115d04be05080d3017e04ec09c813d025e00444058113026a222418383d5033904be069801703e60d0c28b809101e3000436c406b81a60d546c78017003601ac28b81990336024409780f0829f04fc45080a111760f2c0a783ed07fa0edc610867d069217f45fb85d91132034c05f8017003617740b781991b1e052c0358517041e488c048414f814204ec64c8d8d113222dc847816f02ea05ac451413f829e22642ec86010bfa198c33e813f1bd622ea2f1c00700e2225a09fc14f11320f3409f831308f245e44518007112e2f1c6558895220a22ba0a7c13f06260014050814f1932034c1fe80bf0bba08f461b80af01d6010a2eec8bd116e04ec09c88bb0aee0f2c2b4883f088220a22edc22f1eb917661e691fc8b873c0c0d840df88be05ac0ac816901be055a2e0c1c51e6516d611590168b3b106c350459b838e3b8c17c816c86030dec1804589861e3d040c881568b0f144418b8c428b0b2cbc5988a27166e313c58f425584aa20822c1c45d1e4d12660c6849886e33904219802700ea10dc1b8456f824a0fb4063456b804e3b2a2abc30f1aae36ca2aac32d06d20d0a2a6c50f04b21c54133880d041a04240b6454987ee40fa273c46518e6159417984e70b3514b61668bf889f311cc6cd843d196d13860118ee089af0bb40ad8eef02b1135623d9178898b12dc65c44c38432457c70644bb84360edc33e85fd17ee028c74280c902de32ea24cc16906220d5c64f80192466019c020824c892306fc0b344698d0219d4699444f86060c2c0e64449862a325a213c67d18322fdc7ca442386a20fca209c50908ee178a205c5691cb10d8e1ca84af06fa0d8a204c28104e20c0c12044058b8a12cc78e440186fa2f421f9c3e518c90fc61a18f3706890f8e0598281073d0f6e25b85051d190f6610b84ba87ab3ccc13582fb017d0ef606983ae8713034c05980b11eb60e221d7c35900350e7e83180b287130b5c1204381804a))) (q (q (ReplayFast.packedGroup 6 0xc9c7f08ff1201a0e6401484b51e3a3b5c792834302d6004c05f467f8346240232fcb510b5a2d322f7c4a916a1084674e831e82ff0c9c1cc84b509de084427540cb9f520e6425a85ef06de10d47f58b23073212d4193817f019608442e884ef060e14022f7c3851645146e596843198b62892193c7d3073212d43378315243e0d0c7f0900d06920c9c37385ef0cbe10c44db8925119e0e0c0d1861b000e05bc4e2816b02d202ec1264431862a12d437383490862146c1e68a8b120228ac1c181a3020e1f7228dc4b5062a1b9c00084c507da0d2421883210cc61a0c28d465f8732197a2f7c39900020c541938db5096a487c37381af098a1f4c218866f1e3a3c94212836f088a2a1447d89d5144a257c0d18107108a017c42b43278732363c193451b876e1f84480432787320d0c25a851b0bde0c9c3ec45ef873217bc32fc13d087a1a2a2f7c3990a3617bc78d8145201a0fb43e984b50f520d0c1a487e50cbe19fc0568c3913a91f766cb831e8cff0d0c1a48d2f165234bc6cf867f0fba2c923f2cb4f16560c7c33186831a5e346c502465f96460c7c32f90e316921f7636486a71a291ea61cc84b506ee1f622f7c47d0a370e6425a842506de0e141cc921f096a19bc28d81af0bde16948bc87a88a37487c0008fad201a0ddc1f687d30a36233c47d8d2f1201146e1cc843100023eb418a8c53201a110c3ee815b06ee1f4c1f5857707da02b43f08c3916522a140d1851a8fc32c8c5458a2b226a276a3eec00118920e643e984b50cde0914121850109de13ac2e487d71ac607323e9c3990fa612d43ecc42506dd1f5e8b9864c8fab23140d189448fa710f43e8c4451a311f3600389808b4b31a40d881f109dd05fe1cc85a482fb05f40bf830e847305f40bf847923f208e418747cb86a234e2026c08900991f0e1bd84ce8f8308bc51047bf8a0a16cc29c416583ce05923dec4ab23591ee647b800711911dce05b80768a3b1dcc28e44db8b76136a3dbd0610ac11ece6bb834308c6318c91a8069219d1ec61e885ea8bab09a42ea47ad87963f5a3d4c44f09dd1e9e0b783bc8f4b346c8968c868c97034c91a801b03e601940ce83050512192c05747a388c248ca37ac0d31a9a060412645d59e023f1c8aa455988be0f0c23884390ab1093600a80670499168e289820d0b4e168c2598f3c854b0c0c18582a50ece168c25985d48b6f16dc16c86f4882708bc209479f87de33a2248c18509211e661138f9a8f2f0e4c175479580523b823c9c65308b51e460008c528f1b0f2c19d4787878e38123c2c16f1e511b3e13286ce8f070f343c0c41718491dfe21d8c2a8ab314541e0879d0a760a1c2ac857c84eb118c230845f1f6a09a413a477b89563a0a3bcc6671b9d1cce39982088eeb0bbc14d82b080ff009403f477385060a243ce476f998205a23b6c45f050a0a2c104476b8042489a3b4c5691ccd1b3e3a6845f1f7e1b3a13ac5c518a609d42b047678a2608342d3820b05b20a04187422188a60c3c11082571db5147e0058a0c8a3b066418744dd82d605b40b781b509b912ee6bd83ed0975146e28d851d10f2148443f451d8a3e147443d451b90e621c428d886e8ec710542f044bb879e12ea3afc28f1e45136e25384da89bb137469a8ebe87170e2c196475d84a220ea3adc4ab23251d661fe8d7a8eaf0f3c6228e0f07da159c7678d9e8ea703bc00a474f882e44ea3a5cdfb164d1d2669f91168e8f414c6a24745882e445a3a1c47109451d062558d4485e30bc403b473f86ee416224dd1f309351b661bd8d0f063e0f1c1a486d88e7b15c488c87108e73394429c47378ad239b4643473587fa37fc069800e8e6713241064731800e257a397c4fb09391cb603881348e57236c47c829d12151ca60f281e920ed1c9e13780c68a63082c26b882485d30f7c62c40d7846a035a13ac53120c106ee17481ba84a709d412946f78a321bda392c4ab17bd130e1e784c28e4712c47ce471f896236b238cc4ad23a90fce1a983f2842711cc109441387d2104a38ac31523d91c4e8568f2e85d712c467f412b85d604aa1c0c02907011c462819180884711cc211470b88e246122a4c50d0a91004600888b2806b00d445547098a0a45ea383c5710a0611c429b82d9230916d613280c2808b011422f85b48bf332ac18a80050bf2005a381c00b12e51bf60d189048df70d3404244578b8a3bea095c45702551be600680be8def17fc1e783d116d119661e68e8e819f094406741cf85f6073a2b6c65916e6332c54b44518616073a13fc27f0ad90cde22883368de7006414780168ddb0a0c14780c28dd7002c5434655944e0fbc51542a18542195232cc659042a085c4fb4659a2c226ea1fac2ef089e0ac219bc403066e0ea41fa86588b430bf417785a08dd30bbc70d46e38016291236bc00b14a515b62b6840d0dae325236cd1e91a2e3e8a368c3df0a2a376234cc21703462ff234ac4a71e2d139e13486f107f63ec4273454da456099c2a644e78a2a15920a1c313028609a428786f109ce11ba111c22304520c3a29ac42f1c7a341c1578c830a6a384c2d182f9096633442ea468d845e0f84059468b896e10ac1b7466f804e3f8232bc37f1ed9194e3328c191bd518f628683c48c73106479c8f4282ab0c3c7a0818f02a9120e1be91010c6905ee241817a8c4f0d346d14623821e) (ReplayFast.packedGroup 6 0x149c51488cd0e6e0a7c2de887b0c9629d425d89b28c9712c45ff86830b7f0d4c4ad45bd88ee147c47487231b123fca293c8cd053e1cdc51484f911d214967f982bd878e366a14fc0650e6e2334514829f057a16f42928a291b9616fc29384b1148629b42d289b28a4f1aa42f286490c9609442938175135e356c534464b947a28fc84e89a68b7f12ac35486490b7e002c6cc45bf80020c441258251147a28fc0ba840b000a32141a4864a81ef03dc1fc87e48b7b01944668737053e0af451485bd14ca297c53084b1239a05d420585e506923a144d688650dad16f651484ab0d52179441284a11af205d400589ab1d0a295a250c515107d0af64668477057a002c0ef8a52857b1cdc46680650cf60a7e514829f09f20af4250852594ca298451d84b1116d1286514835711d212c45ff86ad239a179423982e91b360f1c29282510a4e05bc45e84a08a4f002c41d89aa8a4b28fc4d3821b1d0a149c0b79200857b28a44f68a65147612c412883571f9a247a14fca29053e13e415e86d708e61b446cd83c709622ffc3568a31134a16b47b44459878e376215ec4f913da1b5a14fc4f911d1019639b88cd063228a450c84b100ca279c509829f141209440058a0d03be35ec48890d8853f12c45098835142a2ffc35681f9082a2f0c61d86ab0ad2227444d87cf0bc2149409b90270a460af42de85bf0792116414f48358962252c28fc47703bd0bae1c882ea80cb1cdc50c8a290962233450888351426237c50482510a3e28546918ec107da01944d1451f942220e428f4835942228a439b8a190962233446f8a0904a222ac50a8ec113460f7c41a851e915727b45084737946627c450388cd145227dc4558001062212ac51687370d5205d42f28f75144e236c00488ea8e6f144c4fb84ab146228b461a81750d4e1b24205834906861cdc1c7824b0c6a08241bb820f065a0f1c16549f788ee077c40149f1919a13e440149ed87ba366a41cc8391b79279e27c851e86c312c41b049c380d60e3c6fc8e6a937f034c05983c71fe52526258894893030fbc735495b868a0fb4735494b941a25261f78e68926312c4614492186f6380a48fd095135924661be8bea922b0df4841491389623882488c3ed1a4524361be8cde91bf145446f48f780022f1c49848ed9cde0f1c1df42db8d3e116c28382da91d72f1c49948e98016296a473c4b1146923861fc852e91bf15fc28f48dd86fa3742466c8cd144923560058a5891a7002c52b48cd9436229c40148cb8b56458a460c3c7081e1fda45fc00b21d2295a45ec131003522ee51690e7144d22e635485e50016295452b8c0d147122ae5118a3104a222ac62348b7842e3e7a459c175112d22be2888dd2915719146be48a79b8a28a2452c3cf0432471a451c3c70cd1228623c9178913f000400280d3003e0f5482480be84cf143c133873291331aa434f8e6f0bca1a5c1e391a90295225e1e5821720da404a44ac16902d606d412586b71a223e92240c16f02d205ac0da824b090122260998076910708f47e6801310e521fe7b185ad06ee361c29447d188ee0fa43e8833286a30d4473045d587fa17540a143f388f60fca43dc35310c921ce1f480b28a83065c6c785411bda283c03486b290e308541e68ca490df48d44378d7690cb48d46bb886510df07cc141819c90cb000463188578c963212422cea91e76385228bcc850a2e48d2411c001104518f676c84350c7916661328d6a881316643884065907e1f6422f8c66807b00046ff80d3000a326417b8015081209c403280af061a00f4794483f87be490a314ce150c52052a41cc3f70cf70f7433d48299aca0c3a297c5070a5e2efa412c5150afd135e3ce84d71f81208e2388cb490430ff4731873500e237fa40fcc991bfe0bdc3968c72902b0004631481184de40ea406c16f0815202e1ca8fd088930004224480980020d4c2aa8c62892300046828491198248cc187816705160932403c08f030a00521dfc3f9077d20161c8827a8c4b36c4059412b8c4a04aa11fc23f0a79200e0058a269003001c4b747fd92660e4c514400f801e03023fcc2670a1e1fd680b84c90d811fce21c83d70fed118e65b83531af6118c05d85f888a30bbc22882b48fe30a740ff43419ae60d046bd40f787f203da1a0c34107ca0cb207bc3df01ee0cca0dbc963036e2b1a3f6c515207d07be20f81ee8b0f00042c347e5886e1f623f0cb0f2242289a3ecc3df077d1f4e62a916c8ef307b468e468d97ee3dd233dc4770a0e45b421c85948cdf0f5c6a8449b86a211cc24d455ba0ba02d2065c0cb0ab517be0008cc48b4b05d43ae455b87ee45c21ccc1b51b4d0dbe00488c2864f034c34641f78cf61de20bfc4b507320c9c7f5817f1b1e07da108c383063d07de28081f71e39032e065839904223ea41a18349096a0dbc1938377063e19942f7845a86d725940038ac8842308441938fe107320d0c01184b50cde3fac2ad836b08ea42940fb85008ab7125c6a4436b82ae3c0c2d24211864e3f8401480cb1f5240341cc83430692008c25a836b042213cc275817f1dae156c2e5820d0f520ad2108c5ef1516240433f838304211ee612482088f53083416682088cdf3fac0bf436b8cde0c9c0658fa91fc2008c7f88399005212d478e8f25035e10ec1b587a91292091c33f87b90706219451547a98cde)) (q (ReplayFast.packedGroup 6 0x36421c4c3e5071114ae51486d9140e288c032833d0a5628c410b875a8a5712ac29585b1a1762692295c47708460fa42d8852a8db31afc032448d867a01945148a2b0d7e187c51184ab0822281a234c3df071110468d28a3087fb1044387433d944a11a424683fd067a019451488e70db2239c3888f9706c229c236cd1ff04de3edc83880d3134915d6257871088d3281c246833d07fa01945148575102211a42e284b309563b8c8ff89a50c3309bc839446989561c4423445759f2e28a4255909904de05bc81d87110d3e122c533448d867a01940628a26867b0ff436c8a07144a28a4032848d0aea29dc51484150962116c5eb8c19067a39aa2bac3ef0aea25245219209001229c44a08f0511ce092c747919310e20f1c1078e05136515d647383ef08b63a3c7398c19079a39ac4d98ca314e912360328a290aea439c5358daf091915d625586bf07de116c3368c1924163a3c73983bb078e103c1ae8a2f144628c42ba8a2c86bb0d3472b835d1da915d62828471030e464c107853d0a7e15d42d986191abd1236537818d1a7a1232388c39124120cec1d98bd68db3289c4538a2489cb105435044a3831a369c25183551b1e11c4272849e8c7b089c10243fd94560ff4262c3fb0c790ff651483fd098a292452f8dc521ce294a35fc51304ca1fd2262ca33144a28a41fe88bb145201941fe86d90d7e131425583171426116c3328e21141a0c0486588f711ad131647386a90bca116c332857f07f237242838349146213147758a2f134a38dc5c481351bfd1b8e2108dc28db314441fe8a29144a15fc45d46bf8ac601922acc22f07c215621fec3fd1449137e14b86bf1f810ff636c83fd00ca137c51941fb8c5e191c0fd814a89bf28a44738a35144e116c1bd8c350cf2338470184df126636a451744df87220e661cc84de8db341a451545fb841e08122eac18d2435131651a8a311446225410b905687fb0ff4515448f84ca40ea246c009127d0ff651283fd145111a6004893c87fb12ac457414f879610542588f110cfa053c234406594360194401432d872201aa07bccd30c6a0ddc1e3832c81371fb48dc406581361d6403240a18142175204dc0651452026c24784c501ee0ff42468a0b149e292c51b8a4d096205d46b882170bf51236514889d0db2226c5218a6d116629d21fec09b01ee13140328a290a061c445058a4f149628dc25881750d3e35c434b89a90dc61cd473083fd06921232388c065091e026c2628a290e2222dc44d8838916f28a46e288e88e230ec451489cf0d4103de262809b00ca28a407b8a0b149e292c25881750d3e2fdc8538fb481ef019428784c5091e026c5148711113a22dc25884150de203dc14b85b919d922de5368a7507963ed42ea820f1fde296a44ec3b1145228644e7893114291c46262848f00ca026c5148a070e2212c420a869f17fe2fdc3418f7f1f6a083c1178c0b135d1c4605088e8898b026c24783b100ca28a42628a0b143a293c258889d146e1c4452682171d8e17ee22d8bf31352306412585fb1cd51c463888a4e913b050c371489ba00a01aa388c4b108b62f0c60c8c3b1fe639ac1e383ed23d21c442d585b9204d1316247809b00ca28a447384c52002226c8ce889c9157085c1e58c1a898b28a447384c487fb0ff48c5489d86c2295a44dd0e914e90bce28782f2891f019424786e30a92292242bc21503f9123e42b8a2a8287143c13483fd1cc2123c0a1485790ae019239ec50d07f61cf242bca291ff63ffa36cc8e9096222e2179c6f104d20bca04dca250136281c51486d9114e20e66bc84ab21ce3ffc80d869f13560f1c5fb866918151cd68ac873481430ff413480a102851b66032809b1452229c45f84ab098b1a7c5e786b10db1000600084c48bf300042fc48358002349230ec0010c3920ce0008da48e2b000438a482d800220b2076c00101d9209e0008e7a8fdb000491047cf800232aa3dbc00119791cde000917e8daf00045e3460b800236d22dfc0011c3d16f60008e1c8a4f00047274525800235fa237c0011a4d111e0008c7887c7000465c43b58002331a199c00119350ba60008d04800b0004002429f800211ba13bce771ca903de7da82690f6d033e1fd87ec8137026c52488a70dad026e6f2880281332f8c199406594362334514873700ca29dc50b84b10132290404d8a6b02ea1aa45ff85e50d0642e44d880cf14c6105460b8e6b078e0fb406987d107c63262067ca1714d605d45208a77145212c435485e5217226c407b88d4813729dc5208a290962026c53184151da6366a04dc47f14ee28a425889ed14e6085c1ab8d9b05d20f1c4d882e50d523b0413b860501461034067409994521cdc0328a770962285c466809914e6026c53581750d522ffc2f286831d0a26c42508a630b7e235204dca290962026c2928a62813711cc36889b104360d5c6cd83c70d520b942f285671066052a04cca2914ee12c423b8509053e298c21984150a4a104c53589b102ea3fcc35483c70bca052c107809b01323ecc29f860b088e209a14fc3dd1b3619ea032c737053e01944668a290a4e16f43e788e9096210545ff8683106a20e40ba872306ee234c763840b13560d241f783b5065920e64d78a55154629a241ad1cd0bca20d40a588a31fe520d62588bff0d0605d44c08a548fcb21bc42b47cf80ca) (q (ReplayFast.packedGroup 6 0x101403281610e9623240058473062207e408982bd0f221f2c6cd83c71179232600581610622182c20280650e960af618c82bd11911d2e0b0800b0e951d6e17488fe8e971014488416180160584202806502261d6c3a548b3880a208e6b080648eb71d6c8bb83b10b091d6e25985051046225a3a5c75b11661d2c58f48b3882e22cc2578c291a862cda459cb3516b61fb4613837d12091d6e282875b112f358458f475b9a861294411416180161014089816122ee2cba0b0c4051642044c20289a311fe17bc202806502261d6c4c28d8f06aa05844ad881482c307e445b906d224a191c30288b3112e05846be4985897a2e723adc75b1309268e3f68b2e930b14148b4882317351d6e4c284a703460e0c34f875b049d26162828b2f104612944c0c3ab13b1256e034923492431414411474789f60b0239bc3ef18e908860e1830e8333144c0698cd70442066404680148bdf101403281130e8e17bc39b892092970df461349219ac2248245dc7ed11f11cde6b0800b0e822c7c18884730e6d17be58885ef1642108c47545ef91d60c4c45d84a5221217bc1a38d39168623a61f683491e7d22ee22d86530e6a2d0a3a3c40500ca1d1c47488bb1c02248658684f9123f002c58748bb880a0194700800b123e11cc45d8b1e923f1014032800b1242247a498cb2b05d22422490c82d2212350a48fc40500ca380458f83110e6f1cdc59a82bd895e0af46c9905891d310140328747080a23a4590800b122313e459748e98226101403288e911ef0c4c475c00b165d23a61e686d7226a23fa3a3c9d90e8e11cc23889d521862f523a3c9d913a61d1c41688e78016275a3a3c9df095e002c6a189d68ab32054597441d881e2f82089c00b0226001c202855900ca25844b3817520a61aa42f28f7501e22312089c113000e13e44b0424f8d52093c5f943ab842a35c40b08bf28227001c3a383ab12be002c202855900ca044c4b08de312c9044e202855900ca1074089815d12c223144b3831306fa05d484b89250fca1d9e1a481a30c350eae003895f0756002c4b08de512c90eae08984050ab2019400583ab083b008440a8960875725848d185b71249093e2f28161029505ce069922282e308541e682a10c5e191c85c814d02e605c412742a18cca30641918321076e0eac1dc424f83fa07fc12782a088073a7c6f986da8757112c20183ab083916de1aa85a3a46a433c6bb453593ae37944ed41138226474c202855900ca341c107800720a63f744b34325879a4412089d1d300160c9400384b3080a156403282af0a2625844118112864b002c003840512c20e946c741139c32172428984b3055e14d421481130b4e0c9421f80b08a6b341c641828109660abc124830b08521d9a217ce29085e14d415785b70b451d1e202857f800e258a2acc00b0afd00ce66481b90ab21f0411780328aff001c3a385110afe258246fc3d71bc1235e1f68dfe86bf0d7c55d48d587f237fa371c5110dc5234e2e2850b0966385c52e48bd882e0ee460788bc919b1d0458f48c9966a13e4593474780161d1a3f2c7e5000922fe25589208adf092c2b74747a396101400389630e8e258239fccb70e7e0cc23a3c4050e8d18c631891428e7f0f1c39f48bd961e2cdc8058b38917712ac6a148b983460e0c30d48b7879a0f2c4fe48b393fa02ac60146bd878e1af2453c00b166122761e58e5a91372cdc25e8b0e9073289c0bf8a2e90070f3410a8c928a572a1c0bf8a8e880b002c29584048ffb0f34601452b896e3f7c2958a868ab70f34869427584ea1e42202c52b23850ece1e383b30ab50e761ce84048ff310ac2888c3e8feb05d47ba452b801614aa3e9c383119118a610786288f2f2494664896a8eb7083c01d452b8892192c66c852b02ba1e5c23f8175000e1d6c4af800106a625ac43284bb12491d6e66c817f118a0e0c3ad479799b212dc18a8007118a259c2f78d8d09f225ac1f6895f07063b0a3adc8c50b2a25a239ac22f109d1b6662f80e68cab0c5436b464b862a36ac30ec027000916560d184f5094e18aa2a8c0071309032e09e8ef10a2210ac25b80ca8a5714ac5988cd9239514ae6f2852a819710fc2d380cb0b3d14ae1bc8daa81330f1c04c44699b2a3fca208c25704110cf60cf9122857f0f3448c42a1857e0a8207bc013247902a61a98d7b06860fb41c780f680d70c44419861c80cb019405484c5067a28a45158411146a01ac0628a2714521ff41c88f97145d1046503909902de09bc18887f9144612ac35490bb0bca26947ba889f11b502a6519864b1452104432a80a9082214ac0328a2911ce0cf45038a2b144642ec23489a481531044295864b00ca28a4473833d140e02a43e8845b18321d6c73583ef227e28e2054c52b067a019423b8a2b1446141c6de83dd015216541f684390aa21f4c716464b80ca14ac514841111ce0cf436c8735140e0e24325875a8e6b0cf423b87348eb726cc85d8a428e6b077c19e46d9867a372c515452b882214ac36c8a3314521cd403246558762239c32a8e6914691cd6132873502d91d6613287328e6b289c51a879705d624cc0e48a2e8e1f099478246d980ca158c515466b82de3a02295c33d00ca123636781de88230cf40328a29091a1b642958a33140e288c20890ed134910462558a0708220ec44198fcd145e0d2432a8a270cd6) (ReplayFast.packedGroup 6 0x1656189844682cb04b401289f5106a321412e83bd033a05941e0c08d00ed0b7e0ba80330226101410a90b90b4a18bc30183c10bd6002c16f8e290b2a01922f5c3c104ea101459e45959bca0c5c59c86d71db2472447e4587894a0a7a1e0c03302ea161a070c6d711f500ce00580e11bca17ac0708b0f104a044c18b80330dae23f2019c07b166605d42178405019e2ce4032831702ba0f044eb8033166e165459943c1966605d48778f7481c309d4589811301c217ac13a840516962cc41898669022634e41a4827522b22d3c03d8b4902ea0c4c1e086d7120212ac33f837f0816186c5a6841316450f061a4827502260c4c4ed874b0dae0d4c0838b2306fa19fc3ee40e18eb6044c07083c1062e379436b890e878317ac39a83c081c31d6c1e085eb0226209418b81750dae038447e475b878217ac089817504ea03843a543c18bd612bc13a807b02262d2459983170a220fe473e83c1081e0f1c1988dcb102e2c922f5c275080a2cf45888825165d161e2558d708843105c255809887c7105c04cc099182d09d6005811307c609d43ad83110dae1d7403d877f06a634e441885870842241425783aa8b0f044c1f1817504ea01ec0ae85870bd51dfe2c389d70fa22cdc10b84ab049d1d7613a83e30eb605d403d840502ba2cbc1a9887b1cc227643ae8b448eb701ec13a83e3080a2cfc0ae858713ba21ec599458789560eaa213c4af16660d1c5a943e3884e0f8c47d81990fda044a213c00b084e161c0898405102a009441145878eb6109c1f1811311fa007c0ba82750dae3abc2c3842108d6034c75e834903f212ac44c889a8eb7002c089807b07c620845994587842a0f342c3442787c6044c20288ff0fda23aa1f1c00b07c6044c2028427163e0c4c22388cd00c91cd60ba80e0884f0f8c3b884268cd3111c03246319c7e2cd2213c07b1666371459243e380160f8c0ba827502261014213862996422cbc69c834722b20d241f68b45184209443ae83c7206e14d633489d8884f0f8c2028b211c7e2d021f1c07b080a2cfa198c6d7120509d600583310a6a01ec089840504ea2c445878b1505d245640ba88f901c22c5a13ac33100f60284202807b06621cd429a831116663ed413a8175041e18c459a4331866214d403d8113080a2c445878b1505d205d447c86290d6a12948e7834707c60fb42138b188c531014588811305d223e403d8b1502ea05742f543318a6a0cc4314840502260ff43a080648c53044c20282e90efe301447e45eb86a621ec69c80e113bd16563f280d3069218a455d43318a6a01ec08984050eb62d1459f8b2f02ea21544ec83531a722d0419885eb168611dc65b83770b290cc61e383cf220e0cc242ac07b1063057443d45358a6a01ec089840516422c7c5928175211a17947ba88548e6b028459745358a6a101439a901b16211dfe20784171c0e019239ac3cd0e6a406c3bf48218fda240a3bfc113080a1dfc3f688fe8eff0ff489a80648e6b101480d8b2e8a6b14d439a8b0d00f6028458f47358a6a2c344ea807b02ba2c7c5928b2b02ea2c94069886510d22aec1a48629165117fe20b8c268a6b17fc39a8535022610146b08065004a2054587453582261dfc45982af004a205429a88fc8f973514032477f80f6044c4598025102a2ccc3b8c4ab1d451cd62ff89d30e6a108408947358226101439a83fd00c91cd61be841717d917fe20285ff1641156641085588def208440a45ff880a276403d840516221bdc33285fe8def101437b80030ab11bde03d840502ba1cd43f283491d522d0a2ffc62f167e302c0698830884f0f3c2138d9e82e317fc37b83cd16f901ee089807b0b7a05c403d81130c4b009441a4535825a1daa15ec20f1a0d05c6089807b02e2009440a819980162c7a0b8c535022601ec0128171000a2054202800b0332022431282bd0c450666093837b03311896012810f225d17be09680d30c4a321229ac00b022601ec01284050ab10af61bb819f01a60af20b8c00b02e2044c2f7874b164600b459891771b1e0e3c29a45ef82e217bc089807b0ee210843e5877e90ab1fb447d47cb875612bc3e5812d085236823e5c8fd22ee24123bfc8bb161d1dc63b88b0d163e45dc6c783551b1a2c9c1c783ed095e2ef40968e61081e32046ea8b2a8ee30df43b883cd0646198433386750c921dfc10a91a1212d1dfe58791771b1e473c684477193ae45dc6c789df071e39c20b8c5ef00f610142c080d900222c845888b3d116205c44ec474b92021fb459845ef82260ff403d45878296322c31783490c06428c75e442193ae1fb446743fd855e3d520b0c3fd180501ee03d88df02c10ff63008bfe82c3002c0b0807b09f22cc203dc00b00f50af6044909b1d7906661c681af0ee101ee0b0811303320af48bb83551b1a01ec59143f7842e093a03dc51107ee37842108c2b087e161c1fe807a8b0f167c8b885a6857b2c7c0ccc113057a05840cc858722ee363c3f6838f0a6a37841e38df48b0f05840898b31062e1b5c288847f0bde161c88d812703ee085c6464199857a06646f28d8f071e044c3f6917702c214d68e2827b12010666202811302c20af429a83170dae019447e819906fa041c76e8b370efe049c0d7838d10a914d60b08b3083332c3c0cc85348bdf2cd447e84af11b90af60b08405167a379459741618bde)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d1201ec05b0a923794470807109360fe41a38d8d1176372c01e88b1084e093c5bc8a9916ee2dd43d889ea849f169455a8baf17622ed410b84ad049d16963ee8821110e12b45d585a513f5221e4ff85a517591f7612887dd1811109e5808ad7084e0a744438be891770fe48c7805a91632e3c5728b8b16ce2a7c2d289f28937209402d8de507f20d1c458805b1b960c4c1fc8447068e379424d8a3717062db420d8dc689370c4c02d844700b60fe41a38549093637946e588290a36302459548b190523882038c313000a0fe41a28c7300b601c403980c1002605a244fd1791585226608c810091270df45f588c117b5223625588dc9047068c53c482190422ac2213c4271045221e4598a7c90472bec2568b008a770f842be853a8fbb0a74458472d910e085444c46af90462a22334c18f02ad17563a185d48b9b2d8c6be8a94877f0df466e41fb883633ca098cd4d0302093400240cb950a275485d8b0c80b71f7402d8515083e39f202dc7dd019604c449987dd02fe032c2a4866907f23bc402d899912b225e48c8899a80b7032c4ae87dd01960fe477881fb089204c4357896f095a0a745f38bff0496184c3228c3103fe049410780e9081e31ec02d872d06060c1c0d8815a8197032c33487dd0262001c50d4131885a00a402dcbc100b5032e2a480cb0cd2227a065c6690196001c56840cb819603641238669077e001c3ee817f159a2b4c2dd91b507f223842e6800f111a04c44498be6877f0a741df40cb8fba0ec406547dd91761f744b145878626161a45ec9d904322d0a45dc00711751d7612a875c91771f7456386698cd207ea458cbb31d8227fa0fdcdcb03f51ade864919283f720943ee81fb02fe2c440fd817f0fba258c0fd86b70fba05fc54446b783f61f7435b817f11611ade35b81fb0b0223843ee817f1686085c6f391928d6f1f740fd817f1bca2d1a0fdc6b712ba1adc0fd889f800e2b0235bc1fb0d6e22564a2800714f11ade0fd86b712d2001c566486d842a1fc235bc1fb113e379435b896f095a209c2a4894d1266459c4b646b783f6227c35b83130a92001425686a9000e1924914829d03fe085401e89c48d6f07ec6f283bf800e2b4a0fdc89f1bca07ec1df8b16893b15ec24e43bf8626001458e84ad161a372463d834906da23b20fdc1fb128a07ec4b481fb113e3794413896f126612b414e88e117ea25aa0fdc89f066a07ec29581fb113e37941898549104e00141238a9521ca1adc54941fb913e37940fd8335104e11245af8839053a2414470869916b507ee44f8de5062615244138005048e22ec45e886d14660a746e48c7b11c20d241b68b61077e085c1e38e9303f521b625688950d5205bc2f2814b042e1adc4708a308d6f12b42dd829d17ce092c0b681b51c861adc17d82fd00be21b245ec51b095a2fd44708b28917723845b184a7234922ce10a89cc9163001c563489f87f20e94639489b92a600cc4a3489984322a02443c9b5042e2742432c313000a0fe440f8d0d0d5e45e41fc88d510ca326201ec3f90626235464c81b90a8a00f2442c29d08364302441c47b01c91f766f287dd06b63fdc6e58e2112bd01061898353196e32c400280411c9921d685b8b2c90d303d405a48659ea247d242acd5911a103d60ac80f502b508c61188c6a906312c45964829895e12c45af482389622a52406c35b1019208625784b11579203625891ee8fbb001c24d47d98b5a1f0a3bfc37b1ec51d766aa882883830c3c0e0876e8937209424d475b86fa36e224dcde509351d2e20d8cef053a19dc32286df1fcd12065e18cf50ad216ec732848107da38d470a449b893613047108dcb161913062588b1c8937126c26086690e96372c596474b896223846e58a85234a2ca2260c49b0cd2238448984c10cca2d8c6e48349063e3bac190837d13ca0f1c48580d3209d19a635791788983191c3178a9520622d8a24dc5491bca126c834866911c237143ad874b0ad212ac63d838f1b920d2461a869f17ae18d4353869d081e121c1df83c70982148a3adcaed0e6b11ec0ef4669960e12c46e58e2115d1126e6f2854909362c2c4898dcb15d9126e39a849b0962372c577449b89361aa4324873520d223843bf875d0cd21d2c12285690eb51dfe6e58a7a8ebb372c56a475b87f2085c6be824b1862030c7e48fc7110e152c442474b9b962baa334c6af07f219a463387d88cd319a457547359c4212c456946698626219401e8349101914be1be852e8a830c4c2a0800482e30c640b845eb84de227a2c1c3530bf114c610d90e083c3143c298417b83c205ea1c2c883245d07be1c281ee8a5f12c48be42598a1e0962019c145006513fe22f8582813b099404e449b9b9641a441283f918e60d14297838f06922b2c5ac8b2516aa12c42008903162a2a341ad8217245a019414e8cef0cf207ea0f1c1e3093613fc186857a884f12c42578b0885bf0df472b427580662a2a0b2c5131c31044e89686b880f72a1c019c07b080a00cc59f800b006609d403d81131692144418b8b330662372c73e83f9164a103c21391e68067002c0198de500661b8c16f89d680670b7c0ba803304ea01ec202815d001605941289037041e276c59880d310ca0d4c05983c710e9059600582df04ea01ec089840502ba2d3c0b2806501b2002c16f827513b61bdc598416582ca) (ReplayFast.packedGroup 6 0x2440ae807100ca00f41898005004a0daa048c0390e6a0e04038806507e2024401c84f910f627142558a79042a208c6484091805a0c4c01c81df000a00941a9834506860e3c1f6847708be117427c9151074a166c0e0830b0232024465880bb017205b427480ff1bce10a415385a881ff21345de840f01fe0a5c1538a9517ea2d8a1f8c07100ca0e0401c831307e20ccc47743f18626077c23b833311ca241c25d8389119d0e06038803906a60fc41c08353007a2b2454581df068611dc1c78b4d0daa085c33c902487031d2c01e8313065f0ccc480409b847a21a201cc3810c6a026c197803906260ccc0038815004a25bc21388c4870300f431a831301360ccc1978901235e1d6a04dc32f0c6a00e40388381146a026c391837d11b50e0601e807114550cbe31a80390626001431c8333004a0cbc0038380865f116c3328007065e231231cc4ab00e200e431a874b0136116c332863911b60c944d2463980e200e431a86390e962ffc3228313000a034c37b881f07da39cc66983c70166083c11e8e0d14e51d2e01e8a2a8c7300e4038806500660c4c22391c28c6b18d401c8313000a0094398463580e22892314c37f0e4500e66e2803887f310541fc442786fa1c8a01ccac31b8a00e21dbd19308b6083c3c3906c80e7430c213405b882a0df463e8de90ddd00e602d803900e503ae8a880d317120704066c111047602ba039c07122f2019454284ab22f2032c8c98815041e034c05980af078e03ac46b8cd280b700e402d917900e201942558313066600f43ad890080af10a452e40398072015c6e280710f4600945124039895600e402bcdc5158500e61898073066600e423c8181026205ac06980bb18e60e3c6c2838f030205ac125863517e621541bf8219122d00e603980391b8a2a1201cc3130666371447d81a306fe257c5e18e970be6015c01c407380e245440328d4d030205ac17a824b0f461d2c01540139cc2426413780131e0101c60388073019a0edc39a8a98876f033403883b715ae00cc5bd8073110e35ec1f68ceb1ead0ede0398071019a221c26a8a9903be11dc5bb84bb071227aa066c0cd00e60d4c0388887076e34e40ef910908f635ec22d83ed18323d5c5448033168d0ede066807300e218e46f3873502ba001c44d40cd80e603340388821158d0336443807301b20c4c3d28d7b07da00140158629078e10d41db8c1908b644246f3843f01991e96039807101b2221c31c8ac7094a0d4c18981df068a0d0c22f83ed000a379c0158629087e0f1c21a85a70b3e0edc14b8e530d0e05b43248cfc8c7301cc443835301b20c4c1a283ed000a00ac6c5862986a60e2a039c07300e22c422acc3cd053a18e223ec20f0ff901ce039847d0c5201c459088b7110e01c406c8335111e1edc5a187a50ab2161c4ec8b93168d161e28585868f4b0c4c002888700e22d143d288a48f6f0c4c54484a511922d1c3db829d168a300412891b70c8e3f941e6861513b248541d948c9894a347a45bc47d116e18a623e807300e22c8431488d09163354c0ff462980e2221c2528ac71d1a4024254918c88fb01cc45888d51192221c038888f151218a423e48a5910e01c406c8b45103e094445289d888fb1a7c5e780d9168611f446f8b451cc21bdc1a4908713b1237e6908b410d5219240038e0d12c6083c3f6815b11fe067c88f48d5916201cc03888d1958e45e454448b180e2221c4588033119211f606c8b47053a10646048b450dee47444ec43f7820a3462039c3f700e601c44438b21116e11f4003910920a634e447483468f4b09441f687a4916f00cc6f343f787ee01c4590862908f9223e5448541167d18a63c9888688fb43cc54443f780e60fdc0398071110e11f419a8b4308e22cfc0ba80070c52258a23ec071110e00cc06c824707ee00cc06c803d08662d045a18b4708e20a7420c8b3f09fa13d4447407380e201cc5639109110e01c459091511712070471b845f08ba036423e87a308f206046f3802b02d63d041258d4f041e0b64166823703fa169c45b8647081e3ad223ec47d00e22a2223ec887119244240a2874308fa047e8a88b8903821d0c08f90b5226123260388b2080e701c4458807315ca29f4443807108f21e4c57e4807841e353a039c74308ba01c406c80731c6e2a243d181810056166c0b5824b22a21d2e7a091271a9d01ce0388a89030205ac6a687a301b20c4c403802b026201cc3a548079a9a06040b582f50f4611e400f88070536074c04991512255201e6a6818102d60bd4189800500e2007c0e9880707cf034c4ec411f823e0f9a460ce0513b10f9e22e83e70b3602d406b823b038122c6443807111622b1a45dce7315f922c6590919308b642ec107906d0f0e2762443c07110cb00f459e40718e8200f4589807106a60d0c0ef8477068a3cdc01e886504ea2a2c5a6909116a12196038835306860d1479b803d03be12ac23b8a8b159246945a64825872a3972410c353068a0d0c41a807300d205b405d8cb08fbb0d4c1d283428f63007c21b843b225d1d2e05d8c728937126c3a545a5896212bc5db4549807a2d4224dc3ed1a81109e864921080e31d0403843f986fa3092127c3d5100e0c3a038cdc500b72c8c01ec8250936016c1898447117628a402d85491bca2384038849b07f20d1c45d803d10ca2b1c58891ad0fba)) (q (ReplayFast.packedGroup 6 0x2c7c59b82e90a1223f408386e1052e2884106822904be048c2e788628c2b050c59d920f165e10544eb8a87161e085435c80650fc221b47f18647079a185458f8c1f05d223f235cc143241e2cbc4eb8b3b23f6189458f4143a41e050c35c826700ca1edc5458b3d13b62d44589886d0c8e19e45ee8f9716951ede0a1920f0d72019413387b71f2e1f2c20c885d10e22f844ef48718fba191c4369139162d1f7633c8c1921fa33ba3e5cb4724062d7a3dbcf9701991ae60a1920f0d7246bc0328a8b167a276c5a8885516963c1413287b68d73050c90787cb00ca1f7478288570d72278c5b284b12176099458d4857968a2d1c6f3879e8fbb1f74414873716ba0cb45b247dd968a2d1c8d6879e8d7309941f786b90d0e192412591d913ca215c58e47cb828603345038a93152a3c141f7824b1fca099454146f987de3f920a1d20f02863e5c37c41438eb21f7490787cb004a20d40a1840f07fe339c12588712362276c84a8b1290e3221c43889df13ca0bac4f1487190e2225442b8647183239ac7bf83ef1655225658b82eb163521c65b28b1d10e22cb2443cb4513b22c44590887187de21c242ed1ad13b242ec5884143825a00940a18cf88df30094096826f21321be41d080788eb321242358758878306fc1e045e787de179a3fec08900291f760668f970f97072469e8025025a01dc1ff800d1c8916c62d88a228f731b5c48047b7a1762c4a39fc1a3119d0fc62548b5e86cf41f41dc42bfa176275a0a1c7fd01f901c60818c6f01f901a6034803d09a221a2034ca8b00d21f2c2688869062601c454484af136e050c47286d72385050e15f8a8480e3134443481430f9601a403883f1095e0c4c39f8a7b107a26d44a1839506ce2464032833311c50fc60388055095e0c4c1f88a7b107a24643db407189a201c435f8a7c80d3134443487cb0fba134403888690e7e050c289883509f20d4c6bd81df068611dc0348cb319620a3c0ce80bb06161ee21f8c4d107e11f2e2688143080a29e439fc4d102860fc635f807082872a2c3e5889507e221a442e814306b601944e789b7152a1cfc8fd8a848e7f26dc7638a9108ee1cfa0a1c7cf151102860a180a090bb165443447cb90ba221c1ad83f110d21f2c4348071111f0c4c4244887910e2176038870d84ca34ac721885d0e1a0812443c86900e2119454448378a121d62232cfdf08ca1d62038c86510d201c454584a7150a401c4db45d58baa363490c8ddd207501c6038886901d6101453c84638f9e0d4c25b81df0686117c41b83690aaa118c21f816d0b42390a38cc41b0e3121ee1e390d280e301c4432c0cd007a2a1a38cc7c51e12307a038ca8310d203ac0388a95095a11248c389b71516106414e8c1f11c901c60388a068dc3307c3708cf086a316ac38c4071819a0d441ad8071150d20f64da83cd14f50d46066883d10ca18d444a4213862a48ca0f1c21306a2078a41ec625107a2abc4de8a9f079a0334553887b156d20f6434839b18e60d0c1f68349136e2a2c41e8a8490f741b473c4869819a2a1a432c0eb154d215620d8be0909b0c5c36b483f8796434a24dc39109350f7e20a8cdb1b12305a1ccc419053a47aa066ca8f07be03341cc883f151236bc542483f86f23ef2339c9b71d822a421cccfbd107e0fc41ef80cd240a0e642628a9287332a241c88a95150a0c5c36b88e506fa38e472b867307322a3241fcfbd019a207e18b861c873333841cc47fd85a2217415947e585a20ad23e1c3c7081e151a2eec24b0bb903360668a8e8f6f250c36b88e2819b033454544e7831a3952066c4e7019a1edc90240cda40a139c25780cd21fe281a066c3df150a139c25787c3019a3ef23e1c3df150a139c25789b7079a15bc3f28a928adf12bc74740e98ade03a2372c0d3207606346d3826b0dca0052066c0d31c8a0fb48a8871d07aa39cc3e1830f019a2a6a111c2231eb9139e2738a888fcb2a14137833b23fe0f1c06d80d1136d1f0e09680d3190a092c135825b0e3a3674088830e87bf0f7c54747b7895e0e441338a9305d63bcc54a8d29140d0f7e2738a89095e0e44004894505d2356447240f387be20fc68c845f01e51e961e38f428c1f11dc283860e8f0f0c4430e474b88e60d5c91e42f385e63ed437885730ae23eea31cc315066518d618a80292465139e00487cf12890fc654a84ad151d0ede1bb8f62874b0c5474c43898a2a0fec27383c48703432441989e486d70f1c786411f8b561f0a01cc35b03f200e2075c0eb162201c608f873500e2019408f846f06a603ac1a1838f0bb223e21a2c3cd026312ac48c411f81d637145864119807a03fe58980eb807201c451480eb01fd020e5f980831cdd03fe0488071007228a40a2803d06260ccc59e8ac711a20604098847902d603245a1824b17e20f9a048c039151203fc04884f906a600e418981190066379c4c0411982ba1f9207fc0391512024401c886501fe27640ef84bb220d03fe01c809106a63f341c48ac6812300e40388a29012203ae18984470afd02a60d18bfa812302a4048803916422b1c544803900e228a485a89d920122d0c1db84a51d1a141407591ac815302a401c809116422b1c5a08a89216a40244ec8b43023e0eda054c31300e200e4514833316422b1c54488ff0e8638fc59f409190ca00e601c8735012200e425580a88123) (ReplayFast.packedGroup 6 0x2cda038c071241e01fc018806501522cbc54388971e0a092c17488330227049c6968b36815301948848b2f112e105c1748c0711f901fe038803100fe34f40b78f050496072485884b3004a04b403b81f31aae03ec0548a871076275a054cd3d03920094096807703e642c4088830f031a166a03fc07100fe2a1c59a8b371efa12f410b8bf7163e0ba4093814c80ff483c884802500e200c42828b2f150e2cd403f80a9166502ae093865711f902a684690bb13ae20d458f8fff1c7e407c1e38ea111f901fe34f86b1211a11c485d89d7106a2c7c7ff901f078e083c74f853f024e047a038c26b241e00c40958f971e0a092c25981c900e2019403f84171b4e3b8c2dc80a909561a845ed837f126102a61f781130aa501fe69e816f1e0a092c25981c91b4e3b8c2dc807f168a2c8459f83ef09161b1c2a9407f9e0a092c1748833168623fc10b80a880e334f478281c921620094096807700fe07cc1c78071081e02ac00680c109560fb45de40ab825a00940e490b11a7a01dc0f98d5701f63c14038816f049612cc6d38ee30b363abc2cb8593038240dc08882d7042e1ce4055412b84d6483c018910905ce04ac032826f082e2f84196c6a117b62c9c1bf82e9120909be8848b41186a1a9c1378b21213220440b78627167d09be35485e521762764174845507d246945a1412ba212116c60c826f025a1c9c3a683ed19ee04aa173d20f221209ac1738065065a2d14747869f078e2fdc22a82e916420f3429a919288ab23fc0d1814d041e0854460432d882e33945f08b5c85cf483c884803105ce0cb41e0c71d004a04b48a885c10aad0cb622d86790cca18941968905164e1b5419c8f14865b00945dd840f025a0f0409542e797fe19143128b4516423a3c1e683c70bde2762095c12d025633e2135c0cd1e0a092c01884b30392483c54484ab04d63b8c2dc85c517fe2a4c36683ef0aa509ae6d480cc837f2d2c89e89da837b277c71f89dc82870fbc34d412b9dee355a037c069157900c60a181bf006201bc3f68e37241e169403280ff04ce2d445a58b3d12022d3c20d812b169a1f0414b86e0825733745ff8c3506fa1b343538b230902108c5a4406f80de06fc018920f00ca050c095870f16a22cc45a58855167904ae3ac8433048e09ac782824b0392134402a815d16a22c4c59e829d110a106c10088810c860b9c61d81bd0b2204ac31d426b848e1d64219826b0dae2d445898b3d053a106c3dd426b966209ac4808b4b100a2cf2135cb5116462c4c14e8bf50fa22d32037ca8b006306fc0a1803100de38dc907806504d61ef41968d45083209942ed8c2916850cb635c8b4684d701bc90780ea813322e4491406f84d61c3c1358267037e483c01881430f7a0cb4032841900de1ef41338098865b00c40a181bf04d6483c3de80650f961a3c6148ca3174909ae0df920f086600c41358f05048e092c19691e10d1e1f843dd86d7165e2c3c47e82010d961f12196d20f037e09ac0328f0504960cb47cb845512921f7432391891635115658886f916890cb690781bf00ca2d1c6f390fe84d706fc90784330062091c135868f00ca1f843dd8b3b0dae2cbc175c3bf11f909ae0188869241e1ef40df82470866050c135806508320bac22a801f000a1eec14e832d162d115620c832d162e126c5a0432d865a0cec61483c716860e6613780d085d71e7c5a2871116b909ae90781bf0f960192037cb39166a33cc61482970f822cda033cb3919e62cd2018c1bf0062019c71b846500ca1ef44108d451641019e01881bf241e019438782670f7a019c0378b1f04ce0bac590406f970e2e445ca91dd172d019e3de826700de106404c8067165d02663cf8b45065a2d72037c7bd0f962e848ef80678d9e0262018c2290b9a06fc907843300aa0574123803109a2072478280650496019c5878b1109823edc39b8b1a80cf106414e8fe52182220422a82e7037a3ebc31d4031828606fc2e7920f0ebe091c2e6806500622c5c587832d162100c614e87bd086609ac1cc849b163e23f441a84191f6e01bc033872710360fb47ab86ef0d0200c48d3449b853a1c7c482849b17ea140c483471f853a1f7431786470402092c0b5816f1ee90e665908bf50fa22d0a135c29d08321ef41cc871f166a09ac59c42eb964e0bac595471f853a1f7432381ff041e1c7c39b8b5c8e3f0a7420c839117ba2ef438f86770c260eca1cccb2f16820e645a245cd828606fc9078b2d167628d45a38b1d082e1f2c7828f9704962d941f783bb0d0e19243e885cc8ebf091c219801f05d2001428d8a1d0f75173e11485cf1f2e21a22e7c1bf152a2a0c5498a87140e0fbc06690bd1fc909ae2dd8c3d11220fb47e485cf04d6031a3acd20f235d16962d28ba9095a2e9a370cb4b19e62d3a0dfc025102a06fc0a144c189822c420dfc1bf025a09bc64241bf825a06fa30ac75f03120eba0dfc3ff1bfd050e37089db028638dc30a86e123622a2c69582650b8206fc0b5822302de422c5a646e1828638dc30a84650dc201943ac86b913b11d660a1861508ca1b840328e370d7246b45a384191d8e20dc5a146e18286223c30a46b99052351230ac14304531f3c075414382862cc411482670c29097e43690bf183d08a60a18b31241e050c8f08b2f0c2a1d6403284330e1e2cec20a8b3913ae2cd42dd91fb1d8e))) (q (q (ReplayFast.packedGroup 6 0x1794324814b1afa05bc125824d02cd07ce3629143166a01ac6b78b388313085c28c802d01a60d7c794816f0312052c81b839f0c5e092c1e38c191bde326201bc03703e603ac2ea817f0892240c48288fb01a6168c1a484dd094e020e125808281ff03fc224890083e700dc58f88fd0dc62cc4088c449165e034c0888b370102061611d82b88223034c28c83cb228a346c87c83b907da289c2078c9924461b6c12d905a8103034c8a8824e806f00dc07585d502fe12dc0408b25164e044459485052166068c27a84dd1efa092c3588be70996004c14b85ab1bbd0446075817f21664692040c0370dc6020407584b702fe00b4088801301a645441ea81c906161d340c287530edd072628281d3061e05b411d85b31bbe0b44057411181d6205401480d30b4645441a4839f078e30841f6800e810303ac2ea817f169238fc5a540378dc62cc458f803701022cdc90c8b3301a600b48a883d5024e0e0c71f8b3503820c2c11d8f29015e05bc08290f11ee90206069802d0a32085c1af8f2902de052c81b862f0496306473a8c98806f2cbc1be8961005a034c01b8b35171245440e0830b1e5205bc44e8b37047602bc0598111078e1e04032403781a60df4257839506c6100433883490be22f3c00b832301020f1c1fb8036836b18647db4141807a2cbc3ca8a268277009c588411f8062131403840ab9f2e01c6018803d01562c3c055803100e20c5c36b8a8311f2047c0e4813b1b4e2c343b88b14823f01c40558031062e1b5c47c91cf023e2c5a09dc4ab04d502ae0a0813b006200f405581c91e0a34f425990b1049605bc6d38a871076275c81b820f042e2cdc2328ee281570504018813b0a2201c41ad803d062e1b5c2de8065166a23f425780ab11ba2c7a055c03d11fa144409380ab166642341bf846d0bee2f244eb4141806204ec0388317028207247828d3d049605bc36b84ab036a20ec5f98217041e369c35485e50a2205240f982df1652237448342dfa16212cc77184650e7d07ce2c080f3070106d62558da7151a23940da82df150906d641980f30ce5050609d807100620c5c36b8141095603340da86a908b617943328b53120a2434593861f01e62d6c86b89de836b144424c890511ba2c9a0a0c35b006216f40328317019a14442578be117fe103c300864507860f1c0da81410dc60c7a0dac61f187e1ada09dc13b006200f4587807106b604ec2608031062e0f040da8d3d02de1b5c0f941b580e20d6c09d84c1036a019422d8679163a2f7458b43c182762a0a0fdc03d161d04ee0fd8d3d02de3c14125813b00e20d6c0188317036a01946f38be7053a1b5c35a890a865b1074664431f93aa201436b88ce83f701c41ad8031007a06d4032831f16722cec59a87e103f50c7e018807106b604ec22a81b500ca0c5c1ee83c1062e1b5c414845b0cf219ec664831f081e2f7419643dd80e220a4018835b0276115435485e517fe19140da8065062e0f7486487f107e205321eec67b07b91156038835b006206d403284b9027600f418b842907822cec8488b36878320a45e186750dae11545ee83c088ab46945b14429862e141c238829e87e3068c36b890a87bb20a406590bb21ce27721e0cb5b120a1bf4163431f90522d7c4858805165904ee03884ab06b600c401e88691e0a092c09d81b58b7a00c209dc06522ca2f9a038c13b16220c7c69e816f1e0a092c038884303690c7e0188071027600f418f8b110782442435443c18bca00c418b82170dae10a2038c07102762d0a18fc0cd154d01c61f8831f00e20f04588431f80e20f041ee8031062e11540e48f051a7a12cc30590b1049605bc771883b206e083c18f913108cb33242c9853a88ab01c41e0910900e20f041ee831f806200f459780310d52179422d866517861aac18b86d711fe0e0c865831e87bb0f744198b2087bb442401886a90bca2c841ee82e9042a10a691888fe87e301c454483c186f200c2038c3f100e2483c0e480311bce369c1e043f1a41e2c440da8071241e34f40b78f05049600c441d83dd9642183c4ec41b5a41e2a22038c071036a04ec01887bd078300f418b869f179e2cbc59f86d7219623fa0dcc4a707e106d60188507062e11c414f84b90277207c018407180e204ec3de803107ba0f045c68b9116ce2e3c5c590bb09b630d44f981b50d9206e48ba816c87bb04ec0188507062e11c425c829e8783187c018413b80620f0424c813a878300c48598b2b0782032a09dc507062e11dc14f847707ba141c8b6871705b20c242be813a87833324207842d0a362cb46798b2680e32194018c0310d7e01c40188cd901d50c7e0d18f7504222cfc266816f069211c4279849e85cf10a46ab889880e300c435f80708257177c7be407180e22c4c0958071241e2cc459e81c905ce2c8c8738da716910b9e5458d3d02de3c1412580311066210c5a6426f8d2a3acc71c412b80e2483c598910902562d2c59e8b230d3e0dec4028bcf21ce0c7c4808b490692139a095d10905d22d2c59e8901023f0e446ac40a987221b52038c071241e00c40548b0f16222a0c255812b1632047c135cd3d02de0ba40f9c6b511f104ae69e8833161a439c0c68b14823f43a458640a980e2483c58880a900ca2c3c20b8be1162d02a60388b0f00e200c49078b11162e0e4481c86790daa0f0447c407fa34a) (ReplayFast.packedGroup 6 0x257403f81f3003a0004009896500ae204431a896312de25244b640578c6a3fdc85d8057124a08044b38ff9078e0e6202bc6351fee0502009c07f024a07cc00e806b000218d44b29053002620440c390bb124a25b47478ce5234a0f1c207896b01ae35b2009d053066a185400980570281004e1568012828330d45e2896312ce25b41ae8ce4824b01fc0f9801d000218d44b2904b12d21c444b1407f803a01fc4ae40d1896243fa03fc01d000203444b2807f00ca01fc7fb824e80ff24cc2248fdb217601fc0da892480ff25bc462896d08320a7403f83ef18222494630824b024a3212068c01d12ca000400e81f301a205040329053047505064b284490966050490c859b0faa23144b3915107060d340e088030c360c2c0c48924828312f44b540d183e60074000814101a20194095824f1326262450f8be0849f2ffc341864521fe263c43687f11e86228c493412b901a47bc256898a81a304ac4c98939132e0a742568bff17ce2fd4322824b132a21b481d892913223fe41e380d08257112410989690faa47fc095869f041e231449283830075084e4b484ad12dd05060f9801d00020504032904b042608ee87f8962842726246d789928403259c4b5821720663bd20a0c01d03e611240a0921903ef259c80a8ea3118907ce00e806b12bd07261ac8018837b0e4c36a418d89562c820c4c0d30f0901ae00e806b12b9052e2558b1080d701ac30f806b003a044c82980cb1fb5050600e9015022501ae035801d095642ec8d29193041e25ac49280d310e5044e8d2896a80d701ac00e882712c501ae00e806b0892258a035c01d12ca00740898933000201ac3e8814080d72314492821500fe407c4b78687106601ac4b58aa312d9044e00e8112828323140c4896a82271f544b4812b042e085449287d112d5044658983cb163104162548b1c81ff42ec49240db896a0a7a062c2170fe100760048001803a2a1c00e8a83003a000407580db01d200f4545852b140e459406240ed90323212062ca07083203146798a9281b700740008a9480db41ac9128e9e803b00740368b0e8103184c32280da80ff106414e825e80db0074036800100fe478407f8081234a02ce18b8b3719920f840768d18810301fc18b8001003a01b407f923323c21f8401580d30102061405940ffa3c20afa048cb370c3e2c7a03fc01d166201fc04840b397ea2cda03fc01d00da00048f090bb13ae2cbc03f8b1f084e044447e407f803a01b400091e12176275c3e8807e80db112400e88fd00da40ec125801d012202cc07f8b31085212d40d18d370dca275a07fc499163e369c0c6821300520934513855901f3034c4eb40b380da007481d824b022501b600e806d16622ccc04880b3163e0b8447e40b3803a23f400082130052187c3f08699166d024600e8001167501b600e8001167601b447e8091163e084c0148a270fc210642ac88ab13ae2cdc06986151712070411d80b3015e0f1c08286d91e8502465998631163d01b6000801d167612a40938c91042e085459b87d113ad0076075801d012203ac01e8b13089203e40368b1481f32c340ef835308ee1ecc58c84bb13a503a6014881481b71a0c052c29d08323d5c074820081230244052801d9b1a1d0c0c6903b06aa02ec00e849f08921aca052c17f014a00f406d8b2316922d2c71f80fe81b702940bf800101b62c9c5af90b513be209c41c829d08321bdc5ae81b90d09036e07c90b50892050406d88cf095a2f0c22d91930c2241b41078827078e02d446d872b020a1064073414181f20504256845b232641b410783c71c0a42d40bf81bc828338fc5ac40f9965a12b422d8c191786184485d89d52326083c4138a2508623d0c1d98f5681b7112448540a581220c4c00081df1af60d4c23b8343000a209c2fc836d06d215541238341088243240fb82450172216a041c35b01d501ce0bf80ea80270a9c0e0400180022c3c00081f3150603ac586801316320f6c887806d82fe2c5c71f81bf11f1004e58680730baa05fc58b8b1500da004c58d4073807a194c589406d89a6116a000c001150e01b40488a85150e12dc295817f00d2175440a8449151a00a406280d322a2168c54983d5069201cc0e484a701061d32039ca85007a2a2c54880db0ca6134c737406d800207cc5434001800201b40488b2f21da275a036c00100e6029458f89d7042a01b490c8b3707a2407c333832308920e0c47e406d963e275c10a835b089223f407c813d1de205041e38c030c0218b4331814b06460c840b7837706920ebc3458019017601b40b340f993ae2c7c22488fd042a22b401a835b0b022cc41e690250c06300c15040a5800201cc22489d7062a48cc0148a27014a2cc4065c3d70279029610a88fd020e049c0a68c910c5e41fc3018833014a0f3c59b407381f2032c0bf803d096e276c4ea8073124206f446781bf80462052065c0f902fe00f406590b5037d032e85980ca83ef20e425385b083c705fc0f14037a1be07da000c03703e61b8c598800111fa258401b8311093211241998b33165e289c3a78417166a20cc59b821722a2034c2f5839f06d62ce2000c037000207ce07580f982fe118a000c03701f22cbc0f98001166d07ce3718189166103e601b8835005a0d6c01581f3166e0fa407c41f3906a126459982170a32034c1a783c703e6)) (q (ReplayFast.packedGroup 6 0x10215fc00b01d62dba079c73501e50abe003901481e703cc6dd800b05420a9e23d829e854312ac597429f86222cc459783e304cd09ae0758b3084cf111c513425f81d62cba111c8db015228ba079c47b0c4101ae7c8844517dd01060798041028a01aa020c25f00d6088c020800b16762ccc254869f02ea2fdc7ba844911f9097e005825f07d2366a12fc22300822cec5988b37095242dc2d68c1904be049c7668c9e84bf11cc31c83870f4a289a127c3331451088e02088a700d6088c6f3869f17ee0c44020824f02ea3dd400588fd0dae36aa127cb33167e2d6420a8c05185e0cc44b3423b86ee0b12111c3e51b350106020834110120ca4310404181d6108c0358413044601045a88b3d169a240433f82c68083379c188869f17ee010422380651a8a2cfc3fa88fe80830d4c06987b30081088e211815d044508c61a983e50715088e188833306a621bc28b8d7284030f1c68c41b58012259a09dcb2f166a20944b0406b8622001c0358385027618741c2813b0e6a25bc0da896512d643344138932836b1c0c23d81b482770c4409d8b5112ca111c36b82008277379c23d8311044608c411d8005088e11ec09d423b87be258a118c3f303e5088e23d83110456330c0ad80430042062a09dc3df027628a48668b428427453c1a342019456240459e81f786fe3372035c09d0f0e02741888447139e0ba40358a8917b60dfc47241f380162cea0dac449031708ac07a8608831305fc5a5418780122cea0b6c15902ae083c0cf887e82cb0c24173414f89521f62095c40500c903e607c8812823f3f4c000411d9e56000207fc11f000101c6038800081f3065411840f79c6e000202dc14500b500c6018800081db0c4424840d788f213fa04ec945000e000453c401d855e0592000c00101ae0272000c00100b6035c545400180b6251400480f701da016c000801d01fe1abc5c4826522a203e43a681c107da088c1518205044e26e466940ff80b60ec407b801d0d5e03b44e78cfb00b61abc00080f9971209942da874d19320474111812a81ef002407684d100b614aa04ec09d00b6251204ec05b01fe2aa407f80ed00b6000407b80f91a521abc1328b891f720274111800902572ab455389bb1556049620a8ec681f318d407bc00104ca1b3c0b5816d01ee41c202dc05b01af158c000405b80b62594004805b1662000441b818700b6007459e80f900b6061c8d780d706261d6c19740f980020994695907100b6061c8d780d7169a128c5a480d30d3e14c44ed405b81f2000400e805b01ae0494095823b04ce1054258826523f630a449685db133904ae4a4896e824b016c0c3896281f3016c4b0800100b6007407c896f01ae061c4b1814f03ed03e60c3805b003a04ac06b800112c630cc3c9821280b7002407c805b01ae000407686bf04ce06d459c826517123ee4111814f031103e602d81870002099c5a2405b8012000406b818701da007402d91e1165e2cec1328b891f721054399816b02da088c235816f166e0f2c40b88fd066603e4032405b8002035c0c380ed003a04940f98065106e016c0a7865303161b0c1328b8922a207047c482a30bf5016e189837316c6016c199890683e7313c41b83731a89049600080d7030e03b400e8b4704ca2e247dc8d2b02d6088c0b78b43079607cc09289d920de3a12092c26517123ee41118b4302d605bc189812506662cfc42283490b4507ce032907108321d241f34187830e25940c380ed001205fc598418781ae0004076818703e6080211dc2671341084e41b899e84030804133896c840307dc3d6834d04ca40ec4b341f784ca2e247dc822312d507ce0048186836b099c5b2418b891e2d620c4c26716c1061e00e80ed01ae00041328b891f7205ac0b6822302de05fc59b8b3b096a0c5407c8a270052193c2f281491d0a149c0cf89d70c46049a07cc0d9083241c43a480f882831a747c440d781ae05044af412584ca2e240c5812482272c9c2568b2c81af044c06b810b8012259206bc1130002099c00080d70012414c35f810a81af000400480d70311042e35485e5030e0194237810a830f442c4c6879f131d04960c38125061d06267ed86a90bca0004224810b8faa042a0a0c0090227044c598800104ce044c076801d163e126400082650d9e2e247dc816b044605bc0a091e116762ce45978b33166e1c8c638840a82830004132816b02de112459d88fd09521ad2089c11301fe2c8a092c2a30c79044e08991bf01da05fc07f8b208227007407f8b2c821719ac0a440ff891a0002076c0011a560994821829b01da1c3206bc6cf1095007635f8001800200744a2407f89562a22035c4a91529015e2be87be8027008c25b810a800300744ae801d0026015c000806b12be3fdc4b18bc30d3e044c33a8bcf0a0e373a000c07f00ae0074009806b00020cd422487d51fb612d435490bb02261794214814902de0ef4492407f889200740f98057042607dc37280fe80af00744ae801d0002004c02b81f300fe0c5c829896321ce044c305896680ff04f41e3844908561e5449988c507b244d43cb405780260074035800100ae1e544af89631b5e25a202bc013003a000402b904b022603fc4b4832d12c5015e000806b003a004c4af9015096e10ac2888ef100ae40ec6d38f3d0eea16a202bc13d078e3fe44b34013803a) (ReplayFast.packedGroup 6 0x4401e82e681e7055c7818cd50029004e009800b00220c5c36b82de802703cc008803d062e004c0058b3b11fa2cbc1be8cdd04ce36aa082c03d1b7503ce008803d008503c628683fb0ac90046094801080871f3c6dd403b83122cc2008c0110f9e472c01d823d186e010c008408180162582021c315000a00a4021403b8022004c020803b161a2c7408880810d0604145ff40819e86209c511403b80761124008403b8022004c020803b01e2004c0208b2d17fe0c54002802901022892078c11302fe066201dc03b0022004c010c4a9004100ee0098011004200ec5ff868307963d0c41382c480f700244af403b800e1f3c4b540218f9e2002008c01103ae01ec59e804116460044010837b00262d4411e8cdd02e628aa010c01300f646bc0108011186e067c11e804112022c8c1be803a80f70084008807b047a26fa03dc01301d607ca010c00b04bd004600980211bce11d4230818b008200440798b51167a2c8c1bd8bc319ba116c33a8a2b0cca03c403d40f38456117c1058297002611d402080f3021e3584272822b08be082410582ed146a1e64911876d02a9043e5948763165903ce115820904160bb414b80131bce01045908b43168e2cfc1e585ad17fe178435684190a4628a42b487990361004600880130042379c23a8461031601040798b231786116c33a866501d601ea079c0131bce1184079810f08c211d407980131bce116c3328d61026e0ccc5184137879630a420a8b5906f60c740178b3a821f11d40168013028a01040498b25165222a45968b0d0b5a2f0c20a8875219a1aac61d9051182e162c60c8a25026e0a5c14c83c90272043c36d84030bda196c21c815102a618dc42c885302ee0692079c01316862d1c58890cd049d00860d38021045603cc0ad819f0402081459e877f169908160c580131bce081420a8c2916c235844a48a311a1a2cda102c0131bce2d0c5a283cb0b5a1a7c34e85230ad23d6459f42018026069c5a88b4721d22d8a010c1a700422d3459e82590316004c32f837b167a004c8d7869f1ec6337434e819f1456056c087820f040214a2010c259034e13940d38259031608145a18b110796004c6f390cd182e28a4207802084b3062c009802f03e5008608780211faa1b6a102c2370352056a0d3c25900822c8c0098b2d082a2ca40c585e100822c8c0098b2d082a20c414b8329045605640ad8205034e06a41418261061d0ca60208b230026146c60b826b821e080212cc0411641062e00980410316379c23a826b04b2240459e8b4921ce1d6c59842599bce09641bd8329120e0cb68cf890a86531c8c41f8b6284d72c84591831f11f5062e0c58329001609ac0758b3684d709ac00983cb04be0cb47f9890a865b0f2c009894b082a105c59d8a35000e16547fb89188653002c02080eb163d0c7e3148b2c836308ac0d88b4480271b8c00942df807a36aa0a0c0e112bd03d600582a081d300f415080e9115e2c7a074c03d165d01f62e48e18802704a4009407b96922cf459890cb0f7201ea01fc00b0b09004e01f801300fa001c3e7897480fb00fc009800b01d62dc201dc03b0d3d00fe0a080f501d23924155822b1a0e144c10481d708a600fc3f687cf1ea20c3c41782df2212070c03e42df84b23514162ca31107e236a12ccb43107e23fa01fc22b0bc639241558d0708a6096401f817f055d00fe115881500560554854876d032600fa12cc22b1a0e46e40eb8259000e25ac224883f118909666b0857e829742840bf814a81d3050407a801304b2288c07480ea84b3358458882298f9e474a0a0c1410456178c683800b03ae01042c28e9b1b5506c612c81548283004c48f40f5828203d41ad8041036208ac683818d1a8a28920d8c141010603d20a0c041033103d607a80410f9e2c8207ac01301ea04a6115884e81eb010409440f384560782017c44901d5004e00981f9045200bc8e54057800e2312017c01300ae03cc16288270f9e1bdc427820f047a00bc70680070c7e259c0a0896a81e7004c16280410f9e1cc202bc541002500d62858456802703cc01a8479186e48bc11e81ed0016015c150907f0e2a004a02bc00b006a08f423c80f305be03d2009c01303620c2402b40f580822cc458f8b391812001c14b896101ea1f3c5138d61165d0b7e917816f186e067c11e804108f214145998b1f186a2f0c35386ab05be13cc0868f710e2a0e3c6c28b2e85bf132c24485ab0ace328201ac00b006a192c1504035801603cc01a869f0d3a0b9c0208b33166e2cc416f8b391f12083c22480d324461612173c041163d00d60798dbb001600d4150839d20fd00d66dd82e70caa002c2a18041178619d401a8b37166222b458f8b2f07960dec669877b066e2942173c04105c3002c16fc8fd166e2cc441f8b1e85a312ac59f42ad800e414a13ac4ab11fd03ce0798197245d06ae0e5888881eb009409681ab0ed603d2079c0f31b7609d42128ca884eb002c598804100162cdc58f90e9165d03f617a8c8481e7002c6dd8b31166e2cd407980f98f9e2cba079c041163e12bc7398c2907da103c20b8a27004a39140968cf901fa0ab405380f880f72c8c45f896480830104019807b01ca11ec01e86ea80f7010401980f3080a0274188807b088e019403f82d11a8a09d2168c033080a2a22162c1f901d501ee079800b00f6)))) (q (q (q (ReplayFast.packedGroup 6 0x3a660b840f0ad61cc411080e8829f0044029801d0246065401f8a7f029e064422482668323009c40a403f824606440d8803f032b0074092847b109500fe00e8007001600fc3e78449118e20fc4c34191801641fa01dc10b0075048e12b801c806b144c01a403f80161f3c4bf401d803a068400e8475024a048c01f81f3032100fe092801d00a615043a5892b007d06362898f270d81048e23a818d03c206540918e10834308b441541919c22065c23a8e090939055e23a819102ae07c424e418d8a2606546b28153006a0c3a0a9c475032215ec397412391a60aac3748f410e8e1a4200ec1d70022014c00e847b07d604946b281a1015a063459e8b4513b22d0c59f8b210ad208140a98d071452048c2bf4153841e087c0a983750af212fc43c420588b63a3c3328c191bd62cba0c6c01d08f6004402980ad034204940a2818d040e12ac6b0901b134a27844ee820513c5081e8ad8f1e831b02b459183ad031a2cac59481a5040b0af4165412388c21b5c0918275020e15dc43041a1803a11ec02981a1014200fa0d2cb2913aa41ec51241a19256049200ec1250a26057400e81a503e6056c0ac81a100fa3d020d0ce250ef20c0c0d08206806b0aac01a41a59f6a00760928225043e00740c4807d855609843604035896601f200ec01d041e014c00880352212081411186a90c0a069413189d911fe431c5a1426388b630641f180ad1d5506960d289a48447081401a9109003a087c11281250022098c1878669033e0284475826f08b619e460c822307c61d1487c89d48447088c513426f920e2d6c5aa8b3704b30dfc1374205806a44240088053040a0c4c0ef8849015a03a2102c00b05c20a7c6dd4035803a087c1078125105a00d412c88eb0022081489889a521fe275a102c0f50016069420b820484b3049441683fd1b75007610f8225041e0494029801122b6096400e818904c62d3c5a68b49169613d42b482cb186a0f1c05686a71a063192131c51304c60a6200ec259003a089402980110246276c59e8b49120228ac5a5837f020e13d40058b3103be13f41c6885e84b3049441681b180a6229a00ec1251906014c8ad821f044a06c40c482f9003a119c19941b1824a014c0088007001606c459183fd04b1069651883cf03490a662e38efa806b234c101803484cf001c12cc8670fa62faa092c1d7024a112412c8053024a00440dc8267015a1f3c0744267824a002c39a864a84b3049412bc7cf02fe36ea110cbeb1f02305a0a7c0530f9e1f32092c125029e088459787ed0afd088612b81250022276402982211679053e12b812500a62cf400889d9079a2d1c8fb88fe824b075c12c814f0022014c09280ad1fe6097e0058b3b0fda200212cc12500a600440a780ad04ae09645b1890b1296105c0058007146a2cec447896e84b312c420a8f110d0219d43e28c29120d053e0298257235e2d445a68259120200444ed8b4d029e420c1bb80070dba25920a7c19f1be23f640a742598022014c48a89da84af049459681d700a62c8c00880ad1fe62c82127c419145108866f391fe83e7087c785419588ea087c0ca8158824b075c092800b0e6a2cba092c47b03be07cc005801123c20492102cec7166d04964eb8b3b024a2cda0f9c00b08f6014c0ef8b30836311ec029862503be15420b9c669061d014e005803d00a616f46d5416196863eac5a340538016075c01e8b37001600f4513800b007a00444eb8205007a002c0b9805308f606c406582a109ae083c28a8dd9078e033c0b081f2840b014c09c81728363002c0eb803d166e002c0b9847b09ae083c28a8dd9078e00f40d841f392360b2c48e41b19f562cea0d2ca2d059628ca09cc47b027105ce008805303ae00f400588fd13ae2c7c59b83d11b560e0c3e7832301ea1972029c5bf00a611ec0aac5152079014e2248317007a1b5c0f9805300162cbc513859d1675014e6b281a502e631b40d8815500a508060cb92171c2107ce01e807b163d0726177818880a714547e28257056e014a0aac257040605520d8cd65007a3b6c10f8189061e05440d3c08f0391014e7a08053061d06966b2818b02e70aac0b9418b88ea135c10f858883130c3c7a0866882e709847e2410f85520832048c1970b86384202bc01100ae117423d8479012200f40758fdf015a05fc15780e9800e2314869895e8123010c02b847b08f2118404880f5001603a400380d9022503a6008847b0016066407489d711fa05cc597409181ea0b8202bc09103be0244075810f0f9e015a087c011012203ac0bf803d021e12dc0c4818b2166397c009c013055d062e3e791ca8313043c0088091007a03ac0c48007031633642ad895e83171f3c4b2410f8022024401e80eb0312209c00387cf021d06263e7914a821f257c4b789650ab224ca048c00b0c9603d40c4810f00160c6400889d711fa2cbc0c58091180a3b0420782511f4e2ce20c5ca27165e0f8c598418981ea002c0878011163e275c47e8b2f144e0df48ae8b3102e6144446e41779c5e1a820b9ca270fc21c6459d410f904e03d44138dbb021e16f4005829e821f209c08785bd1b75043e0cc810f08b61994008800b1662275c1928b2e8273065c70883571e06335400c413794ea111c4cf412983960882089c26712c104461e88ff8821f002c47e4013804e308a008c0130016) (ReplayFast.packedGroup 6 0x840428011129a056430f8507007a11e40bb893f128224d449b817d12762ffc1a686df1cde0f1c783854701ee103c8b68351127905f60088183129905de042896f004200444a68479053a2ffc32281ff041e053a0acc31b22f104460108c90810300f404040cb80420442042c085000205644a6408582b214440be80cb12a6061c4a781770109061e288847b207902160be81590196254c18b803d000a00844a88e6f17d60d241a6837d12ae080404240cb804205f40ac80cb089204f44a7887b118505f68bc847b02fa13844af80210a22116c33286791b9e258a0becd4d08f211742888187053609f40c681d302fa07a43d186cf1a9e00543038e3d027a00aa0c6c2fd05de38620c3c1811aaa14440b58f2902e302ec81f4159802200cc04e414f830205620a1c29d168d04761038ac4815702ac2b1803081ef35545c4830f04b62e240be816a815702ac00040d785160a3c0ac40c985021f1a051c4791aba08e44074095a4821fda042c36f11e901fe2b6872d03d901ce0048af0804f091401887fd002a027402380330f921e6c38d873b0e5a02544e34021804e00440108405006601fa01dc7e9010a1c02014c033002210140398a888043379c0108027829e03dc01381b9241e05fc7ed84a9030d009e25280f7062a053c013800100521b9c0bf84d10302060c8bc84d51a9a355406f816b0b361e8c12584490eba047412681b3061e03247e380bb1de23b9401d8d4f05ba0b3c21285a68077129410782cd05b2169c207803b03fa2c4c5868171077219f42fe8bcf01460c844f4834d13dd00ee3238c1900762cc41b38b1e8077191c60c86410d92129401d814307722d841e58b2a8053053c013800101ee07042528001031a060401481c71a9a05ac14d877505ea426406b41c7a2f200020c6c181215e3dbc62b8d65031a1b3c0ac82031ad5009e07b8315004e330c07b814f004e03fc0e0c7a322f103de0a780f70062158c07f40f7894a44246f380f7054242b40049052836735340e38181215a070411b8d4f1e8206ca07bc4a301d603dc2cd875c829f08840a7422d9a5e2712114c21f158904b609682238f623682110c22104462b12110c17f0441088e10f822189562b1a10fc7cf2471053e2538acc826f129c8684099806229e2039c00b0b0207e41ad80eb040d01be0088a9500de34e41a98b2d044605fc037807322ee2d640ba814f1a720d24110809880df08a4003817f007a265c4c78011013a0c4c4c1821f00de147c25d8d45026d08a6003817f1b8a263a111c00712de01cc0a7890a8443001c0ba817f06fa08843b38d3884433fdc751406f808212ac03789ff02fe129c501406f89560c641a9806f007a147c0dc817f175212ec5d9406f802201bc69c809c843f24bc0208982842312ac889420d80122bca103c011150e00cc59d420589521e7a0f6cad515b2271c56f85e715b5078657c8af315ce0c044aa41cf83da41da0d8c1a304b1069622d8665090506665718009129d007e00f800b165e0c5474c8dba803f0694019850f0362073c0cc800b000e007c4b041998066066400588fd084e2cea0e7c311039e1b5c6dd41cf8066002c47e8629167506c600580cf1661069600886ea8117070c0454161869208420a7c3131b8101be0088aa5008201ba034c04100d1036e35485e517d639bc1bb834904ed01263d4820d018e339c09982b4803f09a437887a9003e02240a7804901aa036a0a7c1cb05e1036e15a830f038635a2024ccd700920ad202bc415049d014e23880da8087083c029401381ea11e47a0916f03110046008844900ae004c1148011802603ac021800b0022275a092c4b11745010e00980eb008502b617a886a808723ac021800b015a04944268daa829701e439481ce8087002c1508043054e36aa021c61f00850496598901b163d04165f587c317b5015e009805681eb064c11940ad8026015c0564053878e3eaa021c0130022014c02180f513a5010e0298043002603d2021c013008600f40298b191626052c83c83ed231e474a021c04300a503d62248056815b004c48f405380a62d0c00889d9029e2c841e88013162222f40b08105167a06c488480ad08ea2cfc2618b450eae092c0fe8ca50c7e0fb434e90111dc902b600980531622004445e89d9020a2cf40d89109029e0fac5a18b2107a20584056800b168a0a848d58e0c815b1e44469850b0b8a1e6c14b8243116214b48f840538026004402980eb11cd014e02982ad029e004408280ad0d3e2f3c687814f0e62014e02981250fda03d2092c14f002204140f080530d3e2f3c0928b291a8e2d32092cbff0c8a1a7c5e785fd015a08640ff8297024a0c84849834921d504965918ec70d460692082c125020907ce16b80e883c3014c009800b000e2c3c0d0c7ed12b9053e008847b0026068458888bd168627640a78b3d079e05840d880f50b0e2d1426184f905a106c65a183cf02c23b0483c82e5049609441f68567108e2d120d0c013010611ec1888053029e03d40058b3107c606561998a26829f014c23d866e824b2134029412386662502074c01f1d91014e009805701d6247a01fc21f0821007610f8f510411004e092801d096e0c54373801d0022048c0a781950026397c4ea89e1107e11244674013824a007425b803f032a004402980ad029e048c07480132165)) (q (ReplayFast.packedGroup 6 0x13c053815f01fa034c06d8075028e134404583170486000c2338055011201dc09987b103763d3c2e8803b0af634c490e8ef9056100ee18b83110626073c10487c9048a1e6c01d847f00fd06ee027815f01fa051c3d88313062e0ffc03a808904b6015406980db09a2022c121831108ce13b411181cf04121f24087878b0fc61c043f787ab089607742a581ba8447333c2be415f814e01d40a3808b009e0c5c121846b0006119c7a38055011201dc11184ed02be02e405e87fd1d7a158424a8f4a84470c5403284d1062e0c441898f4f0b8a10cc12389c90f761c143fd851b210a1f8437d872515ad057e001808900ee0c44235831308ce13b42b2855f016e333c1ac8ebc81b70c1402780a706120ac403a814701160c5c121831501aa03f42a1825d02be036c21989c90ffe1e3c3dd87af0e421034171825281fb08347a340a786260c541268075000635a47a34075871e01d412480a70446022c18a806501fa0c5c1218315158d03f618b82431592008420b88d71779029e18b824300ea092407e81cd011e027418b824300ea09240a384e90116013c235800308ce073432681e70c46012c00a83f50876029c2d4807280eb0c4c18a80750745092618983150492093604483a284930c4c18a83a30446051c274831300060c5439483a31bae1ec40458317048611ac2308467062a111421e844301d2419429f859f03ab27240874147828e0c4c18a83a0828f022c18b824306260c540a581471299052e18b8243000602240a58bcc836f0e9c0a3c1d101961e24004814383aa2bd2096c1b715f5032e0658af1072a2bd2065c39707262bea039c317062a10cc4e48072819322cc56b4087862e090c18883130f9209141f5879b01921cb4043856d15aa2b7406589c6821f0c5c18887c907d61f9a013c31706221184013870907d5009e045804f062e090c188846b08c214f43e480270f361d840a3877681cf0ffc06140db88d609740af902a81170084045810f009e0c5c1888313062a2c3c5888b0d16262a0c0198b1d23f6034406d89d304d60192045c029021e013c18b8313062a1ec40968065048e0924045814301cd09260878029025a002c18b831106260c545cc8b850d1e1a8211fc317062608d61ff80c6841b022418b82430ffa3d2406186ed03ca09c209ac31704860c4c06987fd07fe04d2104c46b08c2069c11f41cf862e0c44235846100060fac220843d087e01447c98538826b32642a28dfe8193097406a81ce80db013c104820d061e032411a813500da10f4752420d81a6013c0018309030a046c1cf820b887a0142104c0d305720c3c12e81cf82be0a520d3c46b08c214f416c853683330c4418981a682c70c34235846105123d3421f853882bf0c441898291052615cc1d7410985220a4c3fe40e782be1eea045c247062a0c5c2198313082e1eec88587e080e71e843b281470ef9013e235808b0416083c37880730626039c3758315009e0194039802100660c4c18a86a90bca05340cf810910ae2cba084c021082e2f6c8868dba81cf039c039408b80e6022c073c3170626229a045c0730626039c3758315009e01940398021082e0a5c18b82430626002c1038163167233cc5eb8dbb166a0e3c045810882c70c5418b803308660c4c134801f0f5e11440b1878e81cf01cc18a88f680e70c5418b82430626073c4a68073062a013c0328257039e0c5c121894d06220c4c0cc820d052e00241bd8021082e0c5c121831306ca2f4c33b83c7079a184c4e583f701cd073e12b8003021208240e787fd0e52096a0e7c0890006073a104c25904ae0424044804f08d6000c10481cf0042083c186830b060e022402a831500ca0c5c12183110626118400187fd1caa09940cf86e903e22f3415a80d3071e09241d0835909a20b0423f872f0a6600ec41e824d029a3ac43284265811241da12dc08900061dca084c46b0212082412d8263850a0a0c3fe425b85da31bc18782cf01d104260448003059a096c08482f1061d096e14582890ff9095e12b8259862e090c564420d862e090c189820c83cb000c0f24257862a013c0328257062e090c189910b1589095e0108315062e090c188831315ca2bc43788aff049a0fbc3e088ba83cb0bd417b8076809f0c5c12181e506262b1402783170486079491c424f862e2b220f2c04f021f0c4c6dd404f809e000c680404f88d60c5c1218003021e013c18681cd0f62045c63f404f88d6043c18b8243009e073418782a3022a0b0c074404f8006023c0f2804f088a1b4a126c021139a2b9457f865915e107b64e28ac7158a2b0c56681ed15a1043e17a810e8487118411cd179006108ce367814e82db11ec0b6422180423a4471d40a39712028a101c021191108060108c3483ff008474741ed879a15ba0f4cbf703a7008434f41c7879a06e6836818c8367194c0c6c02108b5061e01086a482fb00841d5402382fa00444a681c102fa061c4b180230022253401081830d3e259c5e790cb09aa257a0c3c08112ba0364040818708360a740be81590bc225aa0c3c08512dd008e01188c482fb00047f4417784ca05da040c081129a00046b5808104ca25320bbcd6b00010566008894d02ee060c010803d12e600444a6815912f6021430f897112fa141c23c897717fe0d3436f8e6f078e3c1c2a380f7081e45b41a8897882ef) (ReplayFast.packedGroup 6 0x1b5c001c46106220c5c121800f028a0044001830504e6064c06b8df71e1e03d478587fd07d61f2414687d70f161c6c3b087eb03b610340bc860d0c65000e230800f00220c5c12183110006005c00c8013101e3d040c4804f0076065c0ad82bb046e113c16b857907d61f24025878b0f6a1ddc3f5800d05c607648ab871a8033005c233800f00220c5c121831106260c5400c802705f60bdc17f8f4919323d1c27881ed049d009e00b8317062601fc0268047001e004418b8243002e00641898235062a2534181831308ce03bc2788026809b005c00c8f46808f003c00883170486005c00c894d06260c5402680c705ea0be41d1831308ce0c542788046809b005c7a4404781961e2437f80590ea10066044813303ca08fa00bc003002e022400c81ab0077003c2308f41031207cc0ad4019862a0c4c00b83a10295005e0078011062e090c1898315129a005c00c83a703a2032c1278789025a050c0978ad28033003c2308003003200ec7a08189009e056c16b80470099013e00784611e823bfc0c4404d8032005c0078011062e090c2308003062a00ec0098f410312056c11b82d700d900ee23385cb1e8e13c200cc017001e004418b824308c2119c2358003062a113c0268189060e0bf417d80ad04da321400c81031e8e2724275810f0ae2140200cc31700060c54219811701f5005e23584670076171400c804d002e16a200cc0190077003c18b824300750136230800f062e090c22781c8802f118400783170486005c01d8019089e0bec0c4403b862a00444a68313036d005e18a83170486003c008894d0626005c00c83a7004f032c3a8805d0f1100661898467062a17141d184f0802f103c18a8317048611840078011062211ac18981d1089e17140c4826d0aca0fb40f0802119c5003e18b824308d6119c045814700ea005c02a800f09e213ac0f581cd05f60bbc00c85a90872168200cc31700060c5400c8f530865006618a83170006040c4e487df00be1d52007c027028e172c00c808f001e0354187803b0b8a005c02a80750116013c18b824300060c540698121009a01440808f2513921f7c3c780630ea901460908055013a0c5c188846b062611840018315059e0b34169807900a1013602a809d062e0c44235831308c2000c18a8437086a10e40268076801f009c007825d009e009c0a385c50b96003c18482b30032023c00b8055000602fc79281ad022e0404023c43700a1003e00c808f028e009c2e5804f00060c3c007818502360ae40588c510415003e01381470b960064047830f001e006c02783110626000c0238245009a10f43838358808f009c0a385cb0032023c187800f0036119c03a803b09de171400b8055013a022c027831704860c441898003062a011c043805105ba14042498f65039e01ca043c055013a0c5c188846b0626118418a844300f310f403bc53f00e71f243cd87db0ada0e4c0644047822a011c039406d821e04044e4404d9f263bf2007c027028e172c00c808f009a066c187846700ea00ec277849508fe005c02a85430116013c18b8243024201dc2ae806d001d01de01381470b960064047804d03360c3c090846700ea00ec277849508fe005c02a85430116013c18b8243017e3c94036c07700da175c9114077862e0c440e782090f92091439d87eb0e36025c13f404d828e119c03a803b09de009c2e5801700aa027418b82430116013c0fa828305220a2405f8f2502c6488c043401980ee051c2338075007613bc01385c50b96022c18b824300060c5488a86f300320c3c0ce90410886048421e8437009647a477685d7009901de0a3846700ea00ec27780270b8a022c18b824306220c4c0018359199e13ec6eb831708d611840018315088610dc21e84450a6e012c0d682cf05aa013608080b503a900ee0a380270b96005c02a83170486000c39481cc802f009c03a81470116013c18b8243000625340448bcd00f2222c01d814700ea2f340e18003011201e418b824308ce13ac0268263016e1ff400b819c809b119c0a3807509d602240018079004e0c5c121846b0aca158405c8109199e07d43fe403b862a019418b83110626119c2e2824706e227243dd851b210a1f8456b8ad906c22b82013c14700ea009c5e681cb03860224045804f062e090c188846b08ce0c544458135041a0354187804d007613ac1118443039e069c3e487b10fce167c4e4403b804e051c03a8bcd0396070c027820d01aa0c3c0268003011201e409a888b00aa134404583170486119c2718fc9007615ec09089c1243a03a2013c317062601dc01382ff00ff0be411a402780ee009c053804f062e0c4418983ff00fe0d6437680d50035029e03a81470006119c04780a709de419c0f89136814f079c0cc402780ea051c0018467004e13ec39484ee804f01dc02783170626009c06a83ff00fe0bfc17c80c680ff0c5c18983ff0486000c138830f018e3c940b28fc8804f0c5c18980c101ce01dc7e480a700fe02740278317048609c41438281017a1bb401340c180ee029c03f809d009e0c5c12180bf018209c414382811dae066c01340a785fe0be405f407f80ee013c03f82ff05f2321203fc0d3062e090c18983ff018637fc138828124463c9200bc017092e005203bc317048601d40a3846709e213ac0f59129039a0bec11f40759e8e))) (q (q (ReplayFast.packedGroup 6 0xe0c01b807f01ce061c0558183151102be0248383006e01fc51680cb030e0f445038f5913490206008812b01ba3d8c51a405d8706017409087f680bb01740248383006e00b4511807f145a045410181870692057c503405d80920e0c01681990fee01fc07d8203030e0d2402e8827167e057c08a812e80bb069c544404983320e0c1018383069a02042d580af16aa012402e819f0346384454840af810210e42a34081869a0d2401b802d031a19e40408b55146202dc3fb8b19022a057c00580ae816f103c21680bd168502061a68349006e00b42838547081e02f4055847101c6083c06480b7085a009c86f8080819311c4071820f09a2045401385e5246203347c3812e81030204008818300422b3205bca2d145e057c029806481572cfc2168a2c80931aac0364037806e002c0848ac1036e27140838049159602dc05580c921b902de41581c9041e43d2024c00b006e0e0c0848ac1063200f48658661036e17cc4e28bc91046075c0678acf016e2b4201bc049006e0de40d24037870602cc02485110212002c08b9017041e1664055832b006e43da08bc07f162902ce2b181aa80930424005804901662c72084c00b0092045c055810915a60e0c03f818316b10426004808506f2002c0248383021205640d6807f167d045e0fc800b009200b40a280ff15a600244a68379038501261df800b0706045c0fc858100920634036802700e6080c03f80cb0bea1aac2f286cd06960f1c77383ed039202ac0d18149029a018c03c8bc904f20874744817a815703340558a788393075c2b181b7159e0f444e240498092158c56840498a2a0b2413483fb0091045e18c838300fe002c0578117030600244b3920f167d02be18c83b101fe02ba097c38300222b0403f81831629030617480008167158c56940a3964a16ec59480c10ad2092c732879d07da083c0518ee680cf00f40338b3a808701cc322803d04a2300409780430fc202cc4eb41b7807a006c5624115801606dc0d6811483872b1c07d88ee836f06b40db81bb801648e20dbc00b035a2b0c5668c9f0f9e0ddc74a8ac6835b07e40d5c18301fd069e04e8ca901990696004808482b32b1c1bc8ad281470f1c06140818b7a0272010c8a102c6008430f81a50102004401e81a7109a05640518e26834f11e4008861f0e262b0a0d2c4790b7e1c4c00885bd020304044a6408183ae187c05580811586187c040800b031300f458f40818156141c040803d165e2b14446818911f9020600580ab0a0e2b1c004888d0102067600688ee80bf16b402f419b842e3c4a097c251025d06661e380ca832700f40408972831300340038080830f074c5fb81a30706032c0a6852100f106160f48c7682f312ec28f8ace82e70df433286791e2a0ce452841238006048a048c4750121054e186815282cb0c4c7904053862a014a095c011025503de07b80aa82c70044563415f832e11d424f84fb012104fe09f8ac282b73cc459e414b9082074a0a3cead03a5050e0088033019904fe30f8ace826b1354018412f842a01d2096c01100c9049689d894c82430f1c03b411b83a61a74288888308f6187c5ae8b5313be2d6c10c84591add03262f9806c815f2b2401e8117158902565668ac911de43140f4814d042a085c4e28acf012a2b2c02c8ac5207219e4054821f158d025671f8f6d04762b0a00dc01b1592442c0048ac7074a253200dc6e315a6006c568818d183204fc0678acf232e2b2200dcad301b208145648319066a14541938acf016e2b2c0698cd700363f043f280ae803714540698cd7044e147400d834901920f1c04a411795860456004894d0212043e3e78ac682130dec7e88339040501ae3f89091041e086453c806b1389040601e902e80fb0024040403f804e17dc2178a1b0202271403e85150fe607bc5638009129a0ba44778c0506fe2f2c2078bc914f20a940cf847b007e05ca080c51506221fe461f8ac7081e0024602894d1b8223ba05bcac5031a199423f8ac30bd20d344e287a7016d02d6563837d020201dc3918bed079a2b4c20b89c51436352c0754059816a2b1c02c89c509f20d1456140b5816a078c56140b5805a0e0c05a8d8d0b6e0fb411640b587060e6c1a183490405016602c854114f1016602c842315850166563805900722b0202ccac706fa00b423f803d15920424569841507f2049405a83c70cee2b3c88e86df0a121f04117853f052e16ac02c4109807a2b248628109159e352c6b08a1a82130f2c2ff8c93057a286a082c3cb0261040e5648101959e03f61e580768043008416d40fb80420692077c021020903a6010883e81cf008444940db80421d6a06bc02106b9035601091fe8197008486940c9804239ba061c021059503060108768817f008469140bd80421f1205cc02104f502de010840a816b00842a740b180423fe2056c0211839029e010833a812f0084315408f804230a2045c0211d8102260108ea2810f0084814407f8042395a03cc0211b7d01de0108bea80eb00845f9407380422ffa036c0211785018e01084cc80bf0084265405d8042133a02cc0210b1d0156010859080a3008426c404f80422f9a026c0211811012e01091e6808f00f457b8009103e2532021c0211d1500ee0018332804f0084354401980421e3200bc1871b3d004e28a84d700863762007c94d001b) (ReplayFast.packedGroup 6 0x30fc4e24015958e05641db885080270034009400f801a003c009c005007a0144562400f800a0c5c2238a1b000a003c30f8acf004e19240c6860308f60034477806b15a603944e286bd1bb5003e00087cf0042003400980910272054c067800e80270014009847b02aa2b02009c00500021f3c0098ac70b7a0034479800f0a2a00741128129002a0c3c01a802315a50056046818f0d76005481f8bb91bf9004e00280010f9e2b1c2de800d007a20ac009800f0052145400e80351aca0c3c1ac86ba8053001456988f3001e008e561800501ce337446c400f800a003c56a4013800a11ec26b8ac0801f0014478803703f50016262856300e2060c2b18071007a001426a91790302117c0b583c501760eba002c41f0ac601c40008317000a003c00990ad0055003e2b18071000203dc0d4800f1a9d004e2b18071062e342c0008d55088e1c4c0c0811f08be05c40b5400f8ac601c48bc800f0ac601c40a8816a801f158c038803d001e117c23d847502a205c41d7400f8ac645e403840018096010c7e2879d0992010c01180010286003c01f8012801f0e240214001801e12e4021851500021494009c00f00be2b1c0338022801f008c00580130052003a009c05d15a6008c021800100a223bc30f84730da2011c0098823138a0614066405d8086008c1bc807c8087017c021404b8002008c08a804b019a0174030807b00662c3458e861f00822c644e985ad03a6366c10d869d1c5501ee02e80438046010c00081151581018602e80230086000408a805f006e23c403d8061158d01ee0008023022a017c02e8043006e1124478405d80be01ec02e802300861124028407b8086017c563802300ba019e561805100c30c04007405f8016008a02ec0230016008c02580cd0c3e010c567800108e61b4418b89c5030a43146e0807c8097000423a804b00ba135c112826103150176025800108ea14540cb817101e50146561803711dd012e0008043004604540088ac0808702cc00040298012008e2628023000200a40c180708053158c011c03d166a0474562858100222a1c0118b391efa010c5fb81fb0a2a00a41258fa5000e0fb44b083c5001a103c09384df00cd00a6011803d158a0044543811d0b022ce402181fb166a01b461d8f7d17ee16ec7e2879d052e083c033858d081e16b43fb8b37078e187c0c4814d098e01da011c023071207ea011c03d158a0044543811d166a3b640118c13078e2cdc356819a80473e9c1fd8001062e1cf420483b48003012c01e80230052187c0868b3516662cdc0008ac5002201047be8a8713ae2fdc84e40018c3e00f459b854d167215a47be82210d2e05bc243834900a2000406088fd024e195c07c404b807a008c014861f161e043459a8b33166e074c5fb869700962b142628071167215a4110848702de0d24028cc4d067a3f0a025c03d00220104543915313ad00a60148023007a012c0c991e50096008c01e802902ee2c3a025c023007a012c00688fc8097008c01e8b1f16660434016838300962b140088a87024e05d404b404b807a008c58f8b35166600a45878e3f0b322a1a014c023007a07e40258029098a01c40c686650cf22c7c0c087cf01be373c5974029804600f456280290096008c0288043802207e401e8b3900862a1a028c1f9007a0fec2de87e1009e092c06381330ba603c2025c02300960144042803d163e202c597813d09c20f1c06588fc80a3008c01e8b348097008c01e8b35004600f40368cf516760434599803d12c2131459c85bb09b6018402840498496022a011c4c5031a19e402580cd00220c5c004802316ba25b456886d7241e24240548b448047012402580cd00ba00240088023062e017c56689690dae111c9078905145e2d040fb8b5f0236166458b405f80da33d40e98697031a19b430f84f500be0204243807b0ad20e445a1920f12d5020623d83491f860ddc8b58f6c80f713dc19f405f89ea074c34e8697031a19e4008813f129a15a4110848702de0d240b68fc302b20ddc71c405d80960334011807b164e0c5c0088ac30dae23ec0c686790152483c590404b8092008c18b81450096000407f854d00ba017c5938b2b01462cb4070837903622c8202fc0230092012c0a280c1010203fc0e98bf700be241486b84a113bd017e0e98bf7028a03fc060854d0002017c05781b117c2242420780aa815f0de447f90d70dc62762055c515078a0fb42ee80be80bf01b467a81d30d6213d43e7805f121623fc48485bb0722014202fc4f50362068c02f8b4681030514000805d16b62ca4060890703621f3c5a1405d862e187c59380e10362207c590404b8096002c09f404b80ba012c0dd405d964e2b340ba80410296277a025c31700962b0c0ba81d317ee3dd4070404b85d2012c02d81b1021d016e0ba868d03a5012e47781750082052c467404980462c945a981b5031a19e4174890301521e1c59f40238046012418b86d70369012601b89030047008c01b800900fe23141bd87cf11fd008e01180cd0012012c0068048809705d424581d28093016c4a64023862e213400484491a16008c49e8daf145100de0248383006e00b402e840f009602ac903842d0102286a055c0af01fe01741c1803700fe060c05540af80ba02bc216840f00920e0c05b85af0022039c0c38a88816f0174057842d0092)) (q (ReplayFast.packedGroup 6 0x10c4062804f00aa2ca412585b91ee500b60168001028a00c401e8033005201cc34180270c92185c01d844900ca001c006896f014a2572016c0290892007a011c1450062008c01e402980021124016811900520012016c003014200140008029801a042a001c001028a00c401e8003004700348e5400380020514018803d0066097c001844900020514018803d003e008c5a282bf009a0a740144023803e05140118b1b007200140688028804700040a28031007a2524002800700720682001c001028a00c401e802d0006001c0a040218016001200fc00103f20514018803d0086007c011800712c6009440a8020803f0f340dc8001079a024c0a28031007a00cc021800503fe02c45a28b3f003e0bca021c00106320514018803d0066004c1e6813123f6242c0038e01001a048a01ec0450086001401e8ac30f0e48e2022c00100862b2401e8ac3031a19e4563923b05d218944778a1b06fe021a021c001008a05fc5638ac9008623bc862803d158618a45698833159e04443a0820f042e286c6838ac0808b0004564804311de01645658acd09ea05140d790c5007a2b0c1a984fd10ee07a432b8149158e121428f85831f8e21f2021c03d1586010c11889c4808700040bc8ac8807b00040218ac7007a23bc5648d610076286a021c03d089223ba01fc001007d00f60a28823007a0e0c03680270222080c35585e500c6052413c817a807b00b401e403f816a2b2201ec00107061344862809502062b042848001159203a41c18e3f0222032c03c911d11950016000803f00622b1401f8a87000200fc018800511fa2cc408e803d084e2c7c02089d7062210540038211022500160028001007e00c4562403f80862cbc01f8b1f08f601140008311166210840ca4045800223f40218b2f166200fc58f847b062200445628421144e111c1bf8713027500fe0008043063201142c280d9063200fa022c00100862cbc0088ac51662406c4eb8181245d010e1ad803c807f011401d8a26807b00f45978ac5007e00040188449008611e4022c00116622c7c47e80e9166d010e0008238807f000409a8ac4807b03e46d54037800200da014c03b00c9008601088eb063205740058b0f023a47ec0144021801a23ac008815d00162c7c5438b0f023a23f43128021082a08440324037830600c201ac0010dea00c2015c479013500a658f8013165d00760008134802700a40088013001e00744db803313ca01b420a8675017a00ec467401d803a00a40078d4b0056002c00382070b2a25ba015c029001e00ec009841500da19d405e800b000e23f42ca88c4803b00a4009800f002200ec00e8a8511f600cc18f401d80220074008810511ca00cc196401d9522241c019837d003900a6000802b13aa00a4561402b8026003c01589c5106e27848618035233e279201ac001106e2784018825518ae09046838d65061e278c107815701862772015c001007600d401888ef06fa02d40158ac51a9608bc03f8ad315960fe44a483c70e162b4201ac03b0456341c115803506fa08cc477403583ae0072015c0010205007639180fd16c5004e00089db002600a4564401380022c8c59e800f00020044545803b12020df445a809f01722fb403b8203089a0ea420386930d12061c1e9400f8002003c00e80130042008c5918b3d15922d2c0088a8b00da00cc33a8b5119de14bc5ee839512022cc43f689648047008400e801300462b1c0b18a8913b22c84019806d031a2d1c3088c1900ae0eec1dc808f168608bc3e082970765008e00e8013001e008c88587411669008e011801d002600843a08013082e00ac885811d077e001447e402b97c22c7a011c01d0026105c010800f159a2b0c5f08ac5016a23bc3f6812480430074009800f002a00840208acd158e105c5f08022804300544ec89df082e2f846168d7513ad00760008031003a01144ed401d801e006c01589a513be105c5f0801c801f00040078021006211ec00d802b13b610844d2402b800200a602280308037000400d80308043003c0098021158e01044ec4021802a442c01080238e822b12010c041003b1d044eb40158002276c0208ac8802704b450d400f8002003c00a801315922b1c8858a1a8027000400a800f0026026400d8045134a442c4ed40158002003c0098099002a2b1c00dc04513b10056000800f0026026400d8015119a289200dc00113b601145644015802a275c5628a271946105c0478b36802b000404c8741143601144d24013800205140188065159227145638ac3082e006c0c680ad1589003e00880650026002c008800f150e2a1454480db11c9003e0ae8033001e047459782eb163d003e0c68c1900da19d400a800f042601ba00ac00116462cf4480852f0a91004e000801100ca002c0c680050fda003c59e90751645003e003874112c50016003800d12c10006002800b000200f44b08007000b00040028100800300f400780110dd6003c005800d007a003c008812700022c7c30f8041166e06144eb4001807a003447e8001030e2cda000c03d001a23f41c1800101de2cba000c507007a003447e800100a60224599400f801e003400280010026187c5678a79218a0054002800f14f2003447790c50026187c567801d058e2b4a00ec00d000a23bc1bf800f14f24314009861f159e14445f68185081e) (q (ReplayFast.packedGroup 5 0x2b240c0801516260074002802f01d605fc0b4816b0536092c634880700e90076000810b002f00040018a8b00222b240038015241e42b40068b3d02b603ac4808173000900560008003151600442cc8ac8800f000400380031516004456485990002000c0038a8b164611ec0088ac91626053c10781df000a3c1c0c080750012092c4b28167038a03b2003c007002a000c5428011113d00560038003150a0044561801508fe11e4594806d040219d400b895f003a2c8400f88fb037a0dfc31485d9000a2094596838f164e31cc1a183ed06923c6c40e401f800e0074590801712be118400f8005185e105c1998a24803f001c00e8b2100062a1423087411a16289200ec003000e2a1400e846100222b0c9198449006900760038003150a11e45948011158627542cc8d6b00922c3200bc7cf000e000c54280111586118436b88fb00da19d4590837f010e289401281c0800f0004001801d08f611dc04c809d000e2a440208a8f136e005c1f68347004100760ef8005003e0044011801d2471008e00e801f00221f3c3128ac70842286a00fc00103be0014001800b8016026200ac015164a000c5468011003a2b2a00ac003006e1d2c56180111509001e000800300d20262001c029000a007c01180150006071c01d40038002008c0a28031007a000c003802d12ce0224462402d805200140c8801f8002008c00a8145006200f400f8038804700b40008023028a00c401e8033165a0054590800b00e6001434189c2805b00040118145006200f4398800100460514018803d000623ec016839b1b1e016c592403b80020514018803d1b1e0d541cd914b01a617e201cc0eb0041008e01184f9005b000401c40238002008c00a8145006200f400389670f9e189459f806500161d04002402380020514018803d02ea010400180270bca008c7ba88ce804700040a28031007a000c0ba81470436009c2f28029000a147c7ba8906802b00040a280310046005401689650006240401385f70c4a1f3c5158bcb1679008e000802d12ca000c4808b230052001400081d3179e036c59e81612419000e0008003004500a60008028800700040018039800a00a60a28031001600f2001c00100060514018803d00821fb48a580010052000c3f68145006200f4019802d12ce25bc0ba814b12d611dc0df846912c500b600081450062001c01e402989f2000e0008029028a00c401e8003005a05f458640038002000c0a28031007a002c0508004805300040148003028a00c401e8033005a2cb4039803b0d06289420c8f5707da00e4224800e807300045128145006200f4019806d1876009c3248b2d161a) (ReplayFast.packedGroup 4 0x800f000a000c0058011001a003c002800700262b1c0c6800902e606744a64013801a00440078228801b060c00b800d089206340098015001e00141f78c190cda001c00483bb12ce035c4b14017801e001400a80070032002405380d5078e005c00f8924802f001c00a800f000a060c00480d5003242b400b890716aa04dc5ad4017830248bc653800f000a00540038003124a277c3e785752429004e0078005000e060c0c0844921322d148738b56801f003c009801b002e0054003801d02fe22842cc8d4d1ad609f4125818d004e353c3298649041e07f458c401f805625aa00ec01300361664075400f802a001c0e3801308920c4c685800f005d006e00980110036007401788ee803b0054009801100362b04003803f00b201b40c680270c22180c60c8649104e286c0528ad3096e0074567847901ea05942be801f138a11f4384401f847a213a00ec0070366005200dc0130022005400381d7159e006c07488ee8037001c009801103ae2b3c0c68c19062600541998449143643e45634017802e00743e7801302c6006c075401d802a071c0034017802a1fb42ca80170e82236a00bc0db000d004e0008015000e0c640018099013a1f3c2ca87ed151204b4472837d01061e0c00940158002005c0018a8b0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31582 : (runProg 6 (evenMask 217) (s31582,get4 s31582 0) p31582).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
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
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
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
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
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
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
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
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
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
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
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
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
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
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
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
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h66 h68 h73 h75 h85 h110 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u110 Z2472 110) 112)
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31582 := ⟨⟨⟨⟨⟨⟨(R u65 Z29 65),Z4702,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z7280,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u48 Z2243 48),Z3417⟩,⟨⟨Z353,Z5537,Z353,Z353⟩,⟨(R u96 Z1440 96),Z7498,(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2646,Z3701⟩,⟨⟨(R Z669 u73 73),(R (R Z6975 u21 21) u85 85),(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1642 32),Z7611,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R (R (R Z2892 u104 104) u118 118) u128 128),Z4024⟩,⟨⟨(R u68 Z1018 68),Z7130,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u54 Z1936 54),Z7720,(R u54 Z1936 54),(R u54 Z1936 54)⟩,Z3105,Z4358⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4910,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1336,Z7422,Z1336,Z1336⟩,(R u110 Z2327 110),Z3456⟩,⟨⟨(R Z482 u9 9),(R (R Z6353 u21 21) u85 85),(R Z482 u9 9),(R Z482 u9 9)⟩,⟨(R Z1490 u21 21),Z7524,(R Z1490 u21 21),(R Z1490 u21 21)⟩,(R Z2678 u115 115),Z3767⟩,⟨⟨(R u110 Z717 110),Z7013,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z7644 u21 21) u85 85),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,Z2965,Z4104⟩,⟨⟨(R u54 Z1108 54),Z7172,(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨(R (R Z2024 u104 104) u111 111),Z7775,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,Z3153,Z4452⟩⟩,⟨⟨⟨Z277,Z5044,Z277,Z277⟩,⟨Z1355,Z7442,Z1355,Z1355⟩,(R u112 (R u110 Z2387 110) 112),Z3555⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z6645,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u32 Z1522 32),(R (R Z7567 u21 21) u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u54 Z2748 54),Z3847⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7081,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1796,(R (R Z7663 u21 21) u85 85),Z1796,Z1796⟩,Z2998,Z4174⟩,⟨⟨Z1181,Z7212,Z1181,Z1181⟩,(R Z2133 u73 73),Z3235,Z4546⟩⟩,⟨⟨⟨(R u3 Z319 3),Z5175,(R u3 Z319 3),(R u3 Z319 3)⟩,⟨(R u75 Z1398 75),Z7471,(R u75 Z1398 75),(R u75 Z1398 75)⟩,(R u113 Z2509 113),Z3635⟩,⟨⟨Z634,Z6945,Z634,Z634⟩,⟨(R u32 Z1573 32),Z7587,(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2821,Z3871⟩,⟨⟨(R u3 Z944 3),(R (R Z7109 u21 21) u85 85),(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R Z1892 u33 33),(R (R Z7685 u21 21) u85 85),(R Z1892 u33 33),(R Z1892 u33 33)⟩,(R Z3047 u115 115),Z4288⟩,⟨⟨(R u32 Z1219 32),(R (R Z7235 u21 21) u85 85),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2172,Z3322,Z4642⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z4730,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R Z1304 u73 73),Z7400,(R Z1304 u73 73),(R Z1304 u73 73)⟩,(R u48 Z2254 48),Z3433⟩,⟨⟨(R u68 Z380 68),Z5721,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u96 Z1450 96),(R (R Z7504 u21 21) u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R (R Z2650 u50 50) u51 51),Z3708⟩,⟨⟨(R Z694 u46 46),(R (R Z6980 u21 21) u85 85),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u96 Z1648 96),Z7629,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u113 Z2928 113),Z4050⟩,⟨⟨(R u68 Z1023 68),Z7145,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R u110 Z1959 110),Z7741,(R u110 Z1959 110),(R u110 Z1959 110)⟩,Z3121,Z4392⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4918,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1340,(R (R Z7426 u21 21) u85 85),Z1340,Z1340⟩,(R u110 Z2331 110),Z3489⟩,⟨⟨Z498,(R (R Z6455 u21 21) u85 85),Z498,Z498⟩,⟨Z1504,Z7532,Z1504,Z1504⟩,(R u54 (R u49 Z2686 49) 54),Z3774⟩,⟨⟨Z748,Z7046,Z748,Z748⟩,⟨Z1755,(R (R Z7649 u21 21) u85 85),Z1755,Z1755⟩,(R (R Z2971 u50 50) u57 57),Z4130⟩,⟨⟨Z1138,Z7192,Z1138,Z1138⟩,⟨(R u48 Z2035 48),Z7802,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3157,Z4478⟩⟩,⟨⟨⟨Z289,Z5062,Z289,Z289⟩,⟨Z1359,Z7446,Z1359,Z1359⟩,(R u110 Z2399 110),Z3561⟩,⟨⟨Z565,Z6894,Z565,Z565⟩,⟨(R u32 Z1534 32),(R (R Z7571 u21 21) u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u54 (R Z2755 u50 50) 54),Z3852⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z7088,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1818,(R (R Z7667 u21 21) u85 85),Z1818,Z1818⟩,Z3009,Z4194⟩,⟨⟨Z1193,Z7217,Z1193,Z1193⟩,Z2139,Z3252,Z4566⟩⟩,⟨⟨⟨Z330,Z5240,Z330,Z330⟩,⟨(R u75 Z1402 75),Z7476,(R u75 Z1402 75),(R u75 Z1402 75)⟩,(R u113 Z2517 113),Z3642⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z6949,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1581 32),Z7591,(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2833,Z3876⟩,⟨⟨(R (R Z985 u67 67) u115 115),(R (R Z7114 u21 21) u85 85),(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1901,Z7690,Z1901,Z1901⟩,Z3054,Z4318⟩,⟨⟨(R u96 Z1235 96),Z7239,(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2182,Z3333,Z4660⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z4742,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨Z1309,Z7404,Z1309,Z1309⟩,Z2306,Z3445⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z5746,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u96 Z1457 96),(R (R Z7509 u21 21) u85 85),(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2669,Z3756⟩,⟨⟨Z703,Z6984,Z703,Z703⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7635 u21 21) u85 85),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2936 113),Z4062⟩,⟨⟨Z1028,Z7152,Z1028,Z1028⟩,⟨Z1989,Z7747,Z1989,Z1989⟩,(R Z3131 u57 57),Z4414⟩⟩,⟨⟨⟨Z262,Z4926,Z262,Z262⟩,⟨Z1347,(R (R Z7431 u21 21) u85 85),Z1347,Z1347⟩,Z2341,Z3496⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R (R Z6463 u21 21) u85 85),(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R Z1513 u85 85),Z7542,(R Z1513 u85 85),(R Z1513 u85 85)⟩,(R u49 Z2698 49),Z3810⟩,⟨⟨Z764,Z7068,Z764,Z764⟩,⟨(R Z1762 u66 66),(R (R Z7653 u21 21) u85 85),(R Z1762 u66 66),(R Z1762 u66 66)⟩,Z2987,Z4146⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z7200,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2083,Z7815,Z2083,Z2083⟩,(R u110 Z3190 110),Z4518⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5072,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1375,Z7453,Z1375,Z1375⟩,(R u48 Z2406 48),Z3596⟩,⟨⟨(R Z591 u4 4),Z6907,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u96 Z1548 96),(R (R Z7576 u21 21) u85 85),(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2787,Z3859⟩,⟨⟨Z924,Z7098,Z924,Z924⟩,⟨Z1847,(R (R Z7672 u21 21) u85 85),Z1847,Z1847⟩,(R (R Z3023 u51 51) u57 57),Z4224⟩,⟨⟨(R Z1197 u85 85),Z7224,(R Z1197 u85 85),(R Z1197 u85 85)⟩,Z2156,(R (R Z3260 u111 111) u128 128),Z4602⟩⟩,⟨⟨⟨Z341,Z5440,Z341,Z341⟩,⟨Z1408,Z7485,Z1408,Z1408⟩,(R u113 Z2550 113),Z3661⟩,⟨⟨Z654,Z6960,Z654,Z654⟩,⟨(R u96 Z1601 96),Z7597,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R Z2839 u115 115),Z3886⟩,⟨⟨Z990,Z7118,Z990,Z990⟩,⟨Z1920,Z7698,Z1920,Z1920⟩,Z3080,Z4336⟩,⟨⟨(R u96 Z1242 96),Z7245,(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R Z2211 u11 11),Z3372,Z4674⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z4777,(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨Z1317,Z7410,Z1317,Z1317⟩,Z2314,Z3451⟩,⟨⟨Z475,(R (R Z6185 u21 21) u85 85),Z475,Z475⟩,⟨Z1473,Z7514,Z1473,Z1473⟩,Z2674,Z3762⟩,⟨⟨(R u110 Z707 110),Z7000,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1712,(R (R Z7640 u21 21) u85 85),Z1712,Z1712⟩,Z2946,Z4086⟩,⟨⟨(R u68 Z1034 68),Z7168,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z2015,Z7769,Z2015,Z2015⟩,Z3145,Z4442⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4940,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1351,Z7435,Z1351,Z1351⟩,(R u112 (R u110 Z2377 110) 112),Z3536⟩,⟨⟨(R u75 Z545 75),(R (R Z6477 u21 21) u85 85),(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R Z1518 u85 85),Z7549,(R Z1518 u85 85),(R Z1518 u85 85)⟩,(R (R Z2731 u85 85) u118 118),Z3823⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z7075,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u3 Z1772 3),(R (R Z7658 u21 21) u85 85),(R u3 Z1772 3),(R u3 Z1772 3)⟩,Z2994,Z4162⟩,⟨⟨(R Z1172 u21 21),Z7205,(R Z1172 u21 21),(R Z1172 u21 21)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3211,Z4534⟩⟩,⟨⟨⟨Z308,Z5100,Z308,Z308⟩,⟨Z1390,Z7459,Z1390,Z1390⟩,(R u48 (R Z2471 u46 46) 48),Z3618⟩,⟨⟨Z618,Z6933,Z618,Z618⟩,⟨(R u96 Z1558 96),Z7581,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R Z2808 u51 51),Z3866⟩,⟨⟨(R Z933 u66 66),Z7103,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z7677 u21 21) u85 85),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,Z3035,Z4254⟩,⟨⟨(R u32 Z1203 32),(R (R Z7230 u21 21) u85 85),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u110 Z2168 110),(R u48 (R u32 Z3280 32) 48),Z4618⟩⟩,⟨⟨⟨(R Z348 u67 67),Z5491,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1424 32),(R (R Z7489 u21 21) u85 85),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u113 Z2557 113),Z3668⟩,⟨⟨Z664,(R (R Z6971 u21 21) u85 85),Z664,Z664⟩,⟨(R u96 Z1605 96),Z7605,(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2865,Z3990⟩,⟨⟨(R Z1010 u4 4),Z7124,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u54 Z1927 54),Z7710,(R u54 Z1927 54),(R u54 Z1927 54)⟩,(R Z3100 u128 128),Z4346⟩,⟨⟨Z1254,Z7265,Z1254,Z1254⟩,(R u75 Z2230 75),Z3395,Z4694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4706,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1281,Z7289,Z1281,Z1281⟩,(R u48 Z2247 48),Z3418⟩,⟨⟨Z377,Z5603,Z377,Z377⟩,⟨(R u96 Z1444 96),(R (R Z7501 u21 21) u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2647,Z3703⟩,⟨⟨(R Z670 u73 73),(R (R Z6976 u21 21) u85 85),(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1643 96),Z7615,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u113 Z2921 113),Z4030⟩,⟨⟨Z1019,Z7136,Z1019,Z1019⟩,⟨(R u54 Z1943 54),Z7729,(R u54 Z1943 54),(R u54 Z1943 54)⟩,Z3108,Z4362⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4914,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1337,(R (R Z7423 u21 21) u85 85),Z1337,Z1337⟩,(R u110 Z2328 110),Z3460⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R (R Z6401 u21 21) u85 85),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1498,Z7528,Z1498,Z1498⟩,(R Z2679 u115 115),Z3769⟩,⟨⟨(R Z718 u80 80),Z7015,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z7645 u21 21) u85 85),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R (R Z2967 u50 50) u57 57),Z4114⟩,⟨⟨(R u54 Z1114 54),Z7188,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R (R Z2025 u104 104) u111 111),Z7781,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,Z3154,Z4454⟩⟩,⟨⟨⟨Z281,Z5048,Z281,Z281⟩,⟨Z1356,Z7443,Z1356,Z1356⟩,(R u112 (R u110 Z2388 110) 112),Z3557⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z6888,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u32 Z1523 32),(R (R Z7568 u21 21) u85 85),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u54 Z2749 54),Z3848⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z7082,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R Z7664 u21 21) u85 85),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,Z2999,Z4178⟩,⟨⟨Z1184,Z7214,Z1184,Z1184⟩,(R Z2134 u73 73),Z3236,Z4550⟩⟩,⟨⟨⟨Z320,Z5186,Z320,Z320⟩,⟨Z1399,Z7472,Z1399,Z1399⟩,(R u113 Z2510 113),Z3637⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z6946,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1574 32),Z7588,(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2822,Z3873⟩,⟨⟨(R u3 Z953 3),(R (R Z7110 u21 21) u85 85),(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z7686 u21 21) u85 85),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,(R Z3049 u115 115),Z4294⟩,⟨⟨(R u32 Z1221 32),(R (R Z7236 u21 21) u85 85),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u110 Z2179 110),Z3326,Z4652⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z4733,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R Z1305 u73 73),Z7401,(R Z1305 u73 73),(R Z1305 u73 73)⟩,(R u48 Z2255 48),Z3434⟩,⟨⟨Z382,Z5723,Z382,Z382⟩,⟨(R u96 Z1451 96),(R (R Z7505 u21 21) u85 85),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R (R Z2651 u50 50) u51 51),Z3710⟩,⟨⟨(R Z695 u46 46),(R (R Z6981 u21 21) u85 85),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u96 Z1649 96),Z7632,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u113 Z2930 113),Z4052⟩,⟨⟨Z1024,Z7148,Z1024,Z1024⟩,⟨(R u110 Z1968 110),Z7742,(R u110 Z1968 110),(R u110 Z1968 110)⟩,(R Z3126 u57 57),Z4396⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4919,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨Z1341,(R (R Z7427 u21 21) u85 85),Z1341,Z1341⟩,Z2338,Z3491⟩,⟨⟨Z501,(R (R Z6457 u21 21) u85 85),Z501,Z501⟩,⟨Z1505,Z7536,Z1505,Z1505⟩,(R u54 (R u49 Z2687 49) 54),Z3793⟩,⟨⟨(R Z749 u11 11),Z7050,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1759,(R (R Z7650 u21 21) u85 85),Z1759,Z1759⟩,Z2984,Z4134⟩,⟨⟨(R Z1142 u85 85),Z7193,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u48 Z2041 48),Z7804,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3158,Z4488⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5063,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1360,Z7447,Z1360,Z1360⟩,(R u48 Z2402 48),Z3564⟩,⟨⟨(R (R Z587 u4 4) u11 11),Z6902,(R (R Z587 u4 4) u11 11),(R (R Z587 u4 4) u11 11)⟩,⟨(R u32 Z1535 32),(R (R Z7572 u21 21) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u54 (R Z2756 u50 50) 54),Z3854⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z7091,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1820,(R (R Z7669 u21 21) u85 85),Z1820,Z1820⟩,Z3018,Z4210⟩,⟨⟨Z1194,Z7218,Z1194,Z1194⟩,Z2144,Z3255,Z4570⟩⟩,⟨⟨⟨Z335,Z5242,Z335,Z335⟩,⟨(R u75 Z1403 75),Z7477,(R u75 Z1403 75),(R u75 Z1403 75)⟩,(R u113 Z2518 113),Z3644⟩,⟨⟨Z646,Z6951,Z646,Z646⟩,⟨(R u32 Z1582 32),Z7594,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R Z2834 u115 115),Z3878⟩,⟨⟨(R (R Z986 u67 67) u115 115),(R (R Z7115 u21 21) u85 85),(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1906,Z7694,Z1906,Z1906⟩,Z3075,Z4326⟩,⟨⟨(R u96 Z1236 96),Z7240,(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R Z2186 u108 108),Z3335,Z4664⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z4744,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1312,Z7405,Z1312,Z1312⟩,Z2307,Z3446⟩,⟨⟨Z459,Z5751,Z459,Z459⟩,⟨(R u96 Z1458 96),(R (R Z7510 u21 21) u85 85),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2671,Z3758⟩,⟨⟨(R u110 Z704 110),Z6993,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7636 u21 21) u85 85),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2937 113),Z4070⟩,⟨⟨(R u68 Z1029 68),Z7154,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1990,Z7753,Z1990,Z1990⟩,Z3134,Z4426⟩⟩,⟨⟨⟨Z267,Z4930,Z267,Z267⟩,⟨Z1348,(R (R Z7432 u21 21) u85 85),Z1348,Z1348⟩,(R Z2347 u111 111),Z3514⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R (R Z6465 u21 21) u85 85),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R Z1514 u85 85),Z7543,(R Z1514 u85 85),(R Z1514 u85 85)⟩,(R u113 Z2718 113),Z3813⟩,⟨⟨(R u75 Z767 75),(R (R Z7070 u21 21) u85 85),(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R Z1763 u66 66),(R (R Z7654 u21 21) u85 85),(R Z1763 u66 66),(R Z1763 u66 66)⟩,Z2988,Z4150⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z7201,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z2084,Z7816,Z2084,Z2084⟩,Z3191,Z4526⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5086,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R Z1385 u11 11),Z7454,(R Z1385 u11 11),(R Z1385 u11 11)⟩,(R u48 Z2407 48),Z3613⟩,⟨⟨(R u75 (R u68 Z593 68) 75),Z6909,(R u75 (R u68 Z593 68) 75),(R u75 (R u68 Z593 68) 75)⟩,⟨(R u96 Z1549 96),(R (R Z7577 u21 21) u85 85),(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2789,Z3860⟩,⟨⟨Z927,Z7099,Z927,Z927⟩,⟨(R u68 Z1848 68),(R (R Z7674 u21 21) u85 85),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R (R Z3025 u51 51) u57 57),Z4234⟩,⟨⟨(R Z1198 u85 85),(R (R Z7227 u21 21) u85 85),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R Z2159 u46 46),(R (R Z3261 u111 111) u128 128),Z4606⟩⟩,⟨⟨⟨Z342,Z5441,Z342,Z342⟩,⟨Z1413,Z7486,Z1413,Z1413⟩,(R u113 Z2551 113),Z3663⟩,⟨⟨Z658,Z6961,Z658,Z658⟩,⟨(R u96 Z1602 96),Z7598,(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2840,Z3974⟩,⟨⟨Z991,Z7119,Z991,Z991⟩,⟨Z1922,Z7702,Z1922,Z1922⟩,Z3087,Z4338⟩,⟨⟨(R u96 Z1244 96),Z7249,(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R Z2212 u11 11),Z3375,Z4682⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z4854,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨Z1327,(R (R Z7411 u21 21) u85 85),Z1327,Z1327⟩,Z2315,Z3452⟩,⟨⟨Z478,Z6293,Z478,Z478⟩,⟨Z1479,Z7519,Z1479,Z1479⟩,(R Z2675 u115 115),Z3763⟩,⟨⟨Z714,Z7003,Z714,Z714⟩,⟨Z1723,(R (R Z7641 u21 21) u85 85),Z1723,Z1723⟩,Z2958,Z4096⟩,⟨⟨(R u68 Z1035 68),Z7169,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z2016,Z7772,Z2016,Z2016⟩,Z3146,Z4444⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4984,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1352,Z7437,Z1352,Z1352⟩,(R u112 (R u110 Z2378 110) 112),Z3542⟩,⟨⟨(R u75 Z548 75),(R (R Z6481 u21 21) u85 85),(R u75 Z548 75),(R u75 Z548 75)⟩,⟨Z1519,Z7551,Z1519,Z1519⟩,(R u54 Z2742 54),Z3831⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z7076,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u3 Z1774 3),(R (R Z7659 u21 21) u85 85),(R u3 Z1774 3),(R u3 Z1774 3)⟩,Z2995,Z4164⟩,⟨⟨Z1173,Z7206,Z1173,Z1173⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3222,Z4536⟩⟩,⟨⟨⟨Z310,Z5116,Z310,Z310⟩,⟨(R u75 Z1394 75),Z7460,(R u75 Z1394 75),(R u75 Z1394 75)⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z3620⟩,⟨⟨Z621,(R (R Z6934 u21 21) u85 85),Z621,Z621⟩,⟨(R u96 Z1559 96),Z7582,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R Z2809 u51 51),Z3868⟩,⟨⟨(R Z934 u66 66),Z7106,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1871,(R (R Z7682 u21 21) u85 85),Z1871,Z1871⟩,Z3037,Z4262⟩,⟨⟨(R u32 Z1206 32),(R (R Z7231 u21 21) u85 85),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u110 Z2169 110),(R u48 (R u32 Z3283 32) 48),Z4624⟩⟩,⟨⟨⟨(R Z349 u67 67),Z5492,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1426 32),Z7491,(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u113 Z2558 113),Z3670⟩,⟨⟨(R Z665 u73 73),(R (R Z6972 u21 21) u85 85),(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1606 96),Z7608,(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2873,Z4006⟩,⟨⟨(R Z1014 u4 4),Z7126,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u54 Z1930 54),Z7711,(R u54 Z1930 54),(R u54 Z1930 54)⟩,(R (R Z3101 u108 108) u128 128),Z4350⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z7268,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,(R u75 Z2231 75),Z3397,Z4696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z4714,(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨(R Z1301 u73 73),Z7290,(R Z1301 u73 73),(R Z1301 u73 73)⟩,(R u48 Z2249 48),Z3420⟩,⟨⟨(R Z378 u4 4),Z5640,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u96 Z1445 96),(R (R Z7502 u21 21) u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2648,Z3704⟩,⟨⟨Z671,(R (R Z6978 u21 21) u85 85),Z671,Z671⟩,⟨(R u96 Z1644 96),Z7617,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u113 Z2924 113),Z4032⟩,⟨⟨(R u68 Z1021 68),Z7138,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u110 Z1955 110),Z7734,(R u110 Z1955 110),(R u110 Z1955 110)⟩,Z3109,Z4366⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4915,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1338,(R (R Z7424 u21 21) u85 85),Z1338,Z1338⟩,(R u110 Z2329 110),Z3465⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R (R Z6449 u21 21) u85 85),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1499,Z7530,Z1499,Z1499⟩,Z2681,Z3771⟩,⟨⟨Z724,(R (R Z7041 u21 21) u85 85),Z724,Z724⟩,⟨Z1749,(R (R Z7646 u21 21) u85 85),Z1749,Z1749⟩,(R (R Z2968 u50 50) u57 57),Z4122⟩,⟨⟨(R Z1116 u21 21),(R (R Z7190 u21 21) u85 85),(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R (R Z2027 u104 104) u111 111),Z7795,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,Z3155,Z4458⟩⟩,⟨⟨⟨Z283,Z5058,Z283,Z283⟩,⟨Z1357,Z7444,Z1357,Z1357⟩,(R u112 (R u110 Z2389 110) 112),Z3559⟩,⟨⟨(R u75 (R Z563 u67 67) 75),(R (R Z6889 u21 21) u85 85),(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u32 Z1532 32),(R (R Z7569 u21 21) u85 85),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u54 Z2750 54),Z3849⟩,⟨⟨Z883,(R (R Z7083 u21 21) u85 85),Z883,Z883⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R Z7665 u21 21) u85 85),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,Z3005,Z4182⟩,⟨⟨Z1191,(R (R Z7215 u21 21) u85 85),Z1191,Z1191⟩,(R Z2135 u73 73),Z3248,Z4554⟩⟩,⟨⟨⟨Z328,Z5213,Z328,Z328⟩,⟨(R u75 Z1400 75),Z7473,(R u75 Z1400 75),(R u75 Z1400 75)⟩,(R u113 Z2515 113),Z3639⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R (R Z6947 u21 21) u85 85),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1575 32),Z7589,(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2823,Z3874⟩,⟨⟨Z967,(R (R Z7111 u21 21) u85 85),Z967,Z967⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z7687 u21 21) u85 85),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,(R Z3051 u115 115),Z4296⟩,⟨⟨(R u96 Z1229 96),(R (R Z7237 u21 21) u85 85),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u110 Z2180 110),Z3328,Z4654⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z4734,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R Z1306 u73 73),Z7402,(R Z1306 u73 73),(R Z1306 u73 73)⟩,(R u48 Z2261 48),Z3437⟩,⟨⟨(R u68 Z385 68),Z5742,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R u96 Z1452 96),(R (R Z7506 u21 21) u85 85),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R (R Z2652 u50 50) u51 51),Z3716⟩,⟨⟨(R Z697 u46 46),Z6982,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u96 Z1652 96),(R (R Z7633 u21 21) u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u113 Z2933 113),Z4054⟩,⟨⟨(R u68 Z1025 68),Z7150,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R (R Z1973 u104 104) u118 118),Z7744,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,(R Z3127 u57 57),Z4402⟩⟩,⟨⟨⟨Z247,Z4920,Z247,Z247⟩,⟨Z1342,(R (R Z7428 u21 21) u85 85),Z1342,Z1342⟩,Z2339,Z3493⟩,⟨⟨Z504,(R (R Z6459 u21 21) u85 85),Z504,Z504⟩,⟨Z1508,Z7538,Z1508,Z1508⟩,(R u49 Z2692 49),Z3794⟩,⟨⟨(R u75 Z761 75),Z7051,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R Z1760 u66 66),(R (R Z7651 u21 21) u85 85),(R Z1760 u66 66),(R Z1760 u66 66)⟩,Z2985,Z4138⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z7195,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u48 Z2047 48),Z7807,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u54 Z3163 54),Z4494⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5066,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1362,Z7450,Z1362,Z1362⟩,(R u48 Z2403 48),Z3572⟩,⟨⟨(R Z588 u11 11),Z6903,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1546 96),(R (R Z7574 u21 21) u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u54 (R Z2757 u50 50) 54),Z3855⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z7095 u21 21) u85 85),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1821,(R (R Z7670 u21 21) u85 85),Z1821,Z1821⟩,(R (R Z3020 u51 51) u57 57),Z4212⟩,⟨⟨(R Z1195 u85 85),Z7219,(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2145,(R (R Z3258 u111 111) u128 128),Z4594⟩⟩,⟨⟨⟨Z336,Z5267,Z336,Z336⟩,⟨(R u75 Z1405 75),Z7478,(R u75 Z1405 75),(R u75 Z1405 75)⟩,(R u113 Z2519 113),Z3649⟩,⟨⟨Z647,Z6956,Z647,Z647⟩,⟨(R u96 Z1599 96),Z7595,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R Z2835 u115 115),Z3880⟩,⟨⟨(R (R Z988 u67 67) u115 115),(R (R Z7116 u21 21) u85 85),(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1912,Z7696,Z1912,Z1912⟩,Z3077,Z4330⟩,⟨⟨(R u96 Z1238 96),Z7241,(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2189,Z3337,Z4666⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z4745,(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨Z1315,Z7408,Z1315,Z1315⟩,Z2312,Z3447⟩,⟨⟨Z471,(R (R Z6053 u21 21) u85 85),Z471,Z471⟩,⟨Z1463,(R (R Z7511 u21 21) u85 85),Z1463,Z1463⟩,Z2672,Z3759⟩,⟨⟨Z705,Z6994,Z705,Z705⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7637 u21 21) u85 85),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2939 113),Z4078⟩,⟨⟨Z1030,Z7155,Z1030,Z1030⟩,⟨Z1993,Z7765,Z1993,Z1993⟩,Z3141,Z4430⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4934,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1349,(R (R Z7433 u21 21) u85 85),Z1349,Z1349⟩,(R u112 (R u110 Z2375 110) 112),Z3515⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R (R Z6467 u21 21) u85 85),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R Z1516 u85 85),Z7544,(R Z1516 u85 85),(R Z1516 u85 85)⟩,(R u113 Z2719 113),Z3820⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z7072,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1765,(R (R Z7656 u21 21) u85 85),Z1765,Z1765⟩,Z2991,Z4154⟩,⟨⟨Z1148,Z7202,Z1148,Z1148⟩,⟨(R (R Z2105 u9 9) u33 33),Z7817,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,(R u110 Z3203 110),Z4528⟩⟩,⟨⟨⟨Z300,Z5093,Z300,Z300⟩,⟨Z1388,Z7455,Z1388,Z1388⟩,(R u48 Z2408 48),Z3614⟩,⟨⟨(R u75 (R u68 Z599 68) 75),Z6916,(R u75 (R u68 Z599 68) 75),(R u75 (R u68 Z599 68) 75)⟩,⟨(R u96 Z1556 96),Z7578,(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2796,Z3861⟩,⟨⟨(R Z930 u66 66),Z7100,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u68 Z1854 68),(R (R Z7675 u21 21) u85 85),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z3031,Z4236⟩,⟨⟨(R Z1200 u85 85),(R (R Z7228 u21 21) u85 85),(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R Z2162 u46 46),(R (R Z3262 u111 111) u128 128),Z4610⟩⟩,⟨⟨⟨Z346,Z5455,Z346,Z346⟩,⟨(R u32 Z1419 32),Z7487,(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u113 Z2552 113),Z3665⟩,⟨⟨Z659,Z6962,Z659,Z659⟩,⟨(R u96 Z1603 96),Z7601,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u54 Z2841 54),Z3976⟩,⟨⟨Z993,Z7121,Z993,Z993⟩,⟨Z1923,Z7706,Z1923,Z1923⟩,Z3093,Z4342⟩,⟨⟨(R u96 Z1245 96),Z7258,(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R Z2214 u11 11),Z3378,Z4686⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z4904,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨Z1330,Z7415,Z1330,Z1330⟩,(R Z2319 u46 46),Z3454⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z6295,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1485,Z7521,Z1485,Z1485⟩,(R Z2676 u115 115),Z3764⟩,⟨⟨(R u110 Z715 110),Z7007,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z7642 u21 21) u85 85),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,Z2959,Z4100⟩,⟨⟨Z1037,Z7170,Z1037,Z1037⟩,⟨Z2019,Z7773,Z2019,Z2019⟩,Z3147,Z4446⟩⟩,⟨⟨⟨Z275,Z5036,Z275,Z275⟩,⟨Z1353,Z7438,Z1353,Z1353⟩,(R u112 (R u110 Z2385 110) 112),Z3543⟩,⟨⟨(R u75 Z557 75),(R (R Z6485 u21 21) u85 85),(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1520 32),Z7563,(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u54 Z2743 54),Z3832⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7078,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u3 Z1783 3),(R (R Z7660 u21 21) u85 85),(R u3 Z1783 3),(R u3 Z1783 3)⟩,Z2996,Z4166⟩,⟨⟨(R Z1174 u21 21),Z7207,(R Z1174 u21 21),(R Z1174 u21 21)⟩,Z2110,Z3223,Z4538⟩⟩,⟨⟨⟨(R u3 Z317 3),Z5122,(R u3 Z317 3),(R u3 Z317 3)⟩,⟨(R u75 Z1396 75),Z7465,(R u75 Z1396 75),(R u75 Z1396 75)⟩,(R u113 Z2507 113),Z3632⟩,⟨⟨Z622,Z6938,Z622,Z622⟩,⟨(R u96 Z1560 96),Z7585,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R Z2810 u51 51),Z3869⟩,⟨⟨Z936,(R (R Z7107 u21 21) u85 85),Z936,Z936⟩,⟨Z1873,(R (R Z7683 u21 21) u85 85),Z1873,Z1873⟩,Z3044,Z4270⟩,⟨⟨(R u32 Z1209 32),(R (R Z7232 u21 21) u85 85),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2170,(R u48 (R u32 Z3284 32) 48),Z4630⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5503,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1431 32),Z7493,(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R Z2574 u118 118),Z3697⟩,⟨⟨(R Z666 u73 73),(R (R Z6973 u21 21) u85 85),(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1607 96),Z7609,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R (R (R Z2887 u104 104) u118 118) u128 128),Z4014⟩,⟨⟨Z1016,Z7127,Z1016,Z1016⟩,⟨Z1931,Z7715,Z1931,Z1931⟩,(R (R Z3103 u108 108) u128 128),Z4352⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z7269,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u75 Z2235 75),Z3412,Z4698⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z4722,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1302,(R (R Z7399 u21 21) u85 85),Z1302,Z1302⟩,(R u48 Z2253 48),Z3432⟩,⟨⟨(R Z379 u4 4),Z5651,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u96 Z1446 96),(R (R Z7503 u21 21) u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R (R Z2649 u50 50) u51 51),Z3706⟩,⟨⟨Z676,(R (R Z6979 u21 21) u85 85),Z676,Z676⟩,⟨(R u96 Z1645 96),Z7622,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u113 Z2927 113),Z4042⟩,⟨⟨Z1022,Z7142,Z1022,Z1022⟩,⟨Z1957,Z7740,Z1957,Z1957⟩,Z3115,Z4386⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4916,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1339,(R (R Z7425 u21 21) u85 85),Z1339,Z1339⟩,(R u110 Z2330 110),Z3488⟩,⟨⟨Z497,(R (R Z6453 u21 21) u85 85),Z497,Z497⟩,⟨Z1502,Z7531,Z1502,Z1502⟩,(R u54 (R u49 Z2682 49) 54),Z3773⟩,⟨⟨(R Z747 u11 11),Z7045,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1750,(R (R Z7648 u21 21) u85 85),Z1750,Z1750⟩,(R (R Z2970 u50 50) u57 57),Z4126⟩,⟨⟨Z1133,Z7191,Z1133,Z1133⟩,⟨(R Z2029 u111 111),Z7799,(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z3156,Z4462⟩⟩,⟨⟨⟨Z287,Z5060,Z287,Z287⟩,⟨Z1358,Z7445,Z1358,Z1358⟩,(R u112 (R u110 Z2390 110) 112),Z3560⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z6892,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u32 Z1533 32),(R (R Z7570 u21 21) u85 85),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u54 Z2754 54),Z3850⟩,⟨⟨Z894,Z7087,Z894,Z894⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R Z7666 u21 21) u85 85),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,Z3006,Z4186⟩,⟨⟨Z1192,Z7216,Z1192,Z1192⟩,Z2136,Z3250,Z4562⟩⟩,⟨⟨⟨Z329,Z5236,Z329,Z329⟩,⟨Z1401,Z7475,Z1401,Z1401⟩,(R u113 Z2516 113),Z3641⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z6948,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1580 32),Z7590,(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2827,Z3875⟩,⟨⟨(R Z984 u115 115),(R (R Z7112 u21 21) u85 85),(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R (R Z1897 u5 5) u33 33),Z7689,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,Z3052,Z4314⟩,⟨⟨(R u96 Z1232 96),Z7238,(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u110 Z2181 110),Z3331,Z4656⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z4738,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1307,Z7403,Z1307,Z1307⟩,Z2295,Z3441⟩,⟨⟨(R u68 Z391 68),Z5743,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u96 Z1456 96),(R (R Z7508 u21 21) u85 85),(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2668,Z3735⟩,⟨⟨Z702,Z6983,Z702,Z702⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z7634 u21 21) u85 85),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,(R u113 Z2934 113),Z4056⟩,⟨⟨(R u68 Z1027 68),Z7151,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1977,Z7746,Z1977,Z1977⟩,(R Z3130 u57 57),Z4404⟩⟩,⟨⟨⟨Z261,Z4924,Z261,Z261⟩,⟨Z1343,(R (R Z7430 u21 21) u85 85),Z1343,Z1343⟩,Z2340,Z3495⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R (R Z6461 u21 21) u85 85),(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1511,Z7539,Z1511,Z1511⟩,(R u49 Z2693 49),Z3799⟩,⟨⟨(R u75 Z762 75),Z7052,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R Z1761 u66 66),(R (R Z7652 u21 21) u85 85),(R Z1761 u66 66),(R Z1761 u66 66)⟩,Z2986,Z4142⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z7196,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u48 Z2050 48),Z7813,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z3181 u46 46),Z4496⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5071,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1371,Z7452,Z1371,Z1371⟩,(R u48 Z2405 48),Z3589⟩,⟨⟨(R (R Z590 u4 4) u11 11),(R (R Z6905 u21 21) u85 85),(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨(R u96 Z1547 96),(R (R Z7575 u21 21) u85 85),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u54 (R Z2759 u50 50) 54),Z3856⟩,⟨⟨Z920,Z7097,Z920,Z920⟩,⟨(R Z1840 u4 4),(R (R Z7671 u21 21) u85 85),(R Z1840 u4 4),(R Z1840 u4 4)⟩,(R (R Z3021 u51 51) u57 57),Z4218⟩,⟨⟨(R Z1196 u85 85),Z7220,(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2146,(R Z3259 u128 128),Z4598⟩⟩,⟨⟨⟨Z340,Z5436,Z340,Z340⟩,⟨(R u75 Z1406 75),Z7484,(R u75 Z1406 75),(R u75 Z1406 75)⟩,(R (R u113 Z2521 113) u115 115),Z3654⟩,⟨⟨Z653,(R (R Z6959 u21 21) u85 85),Z653,Z653⟩,⟨(R u96 Z1600 96),Z7596,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R Z2836 u115 115),Z3881⟩,⟨⟨Z989,(R (R Z7117 u21 21) u85 85),Z989,Z989⟩,⟨Z1918,Z7697,Z1918,Z1918⟩,Z3078,Z4334⟩,⟨⟨(R u96 Z1241 96),Z7242,(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2203,Z3339,Z4672⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z4751,(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨Z1316,Z7409,Z1316,Z1316⟩,Z2313,Z3449⟩,⟨⟨Z472,(R (R Z6121 u21 21) u85 85),Z472,Z472⟩,⟨Z1466,Z7513,Z1466,Z1466⟩,Z2673,Z3760⟩,⟨⟨(R u110 Z706 110),Z6998,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7639 u21 21) u85 85),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2942,Z4080⟩,⟨⟨(R u68 Z1031 68),Z7157,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1996,Z7768,Z1996,Z1996⟩,Z3143,Z4434⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4935,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨Z1350,Z7434,Z1350,Z1350⟩,(R u112 (R u110 Z2376 110) 112),Z3533⟩,⟨⟨(R u75 Z544 75),(R (R Z6469 u21 21) u85 85),(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R Z1517 u85 85),Z7545,(R Z1517 u85 85),(R Z1517 u85 85)⟩,(R u113 Z2724 113),Z3821⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7073,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1770,(R (R Z7657 u21 21) u85 85),Z1770,Z1770⟩,Z2993,Z4158⟩,⟨⟨Z1167,(R (R Z7203 u21 21) u85 85),Z1167,Z1167⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7829,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R (R Z3206 u118 118) u128 128),Z4530⟩⟩,⟨⟨⟨(R u3 Z307 3),Z5094,(R u3 Z307 3),(R u3 Z307 3)⟩,⟨(R u75 Z1389 75),Z7458,(R u75 Z1389 75),(R u75 Z1389 75)⟩,(R u48 Z2411 48),Z3616⟩,⟨⟨(R u68 Z605 68),Z6932,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u96 Z1557 96),Z7580,(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2797,Z3863⟩,⟨⟨(R Z932 u66 66),Z7101,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u68 Z1860 68),(R (R Z7676 u21 21) u85 85),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z3032,Z4246⟩,⟨⟨Z1201,(R (R Z7229 u21 21) u85 85),Z1201,Z1201⟩,(R u110 Z2167 110),(R u48 (R u32 Z3274 32) 48),Z4614⟩⟩,⟨⟨⟨(R Z347 u67 67),Z5469,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1420 32),Z7488,(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u113 Z2556 113),Z3666⟩,⟨⟨Z660,Z6964,Z660,Z660⟩,⟨(R u96 Z1604 96),Z7602,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u54 Z2852 54),Z3978⟩,⟨⟨Z996,Z7122,Z996,Z996⟩,⟨Z1924,Z7709,Z1924,Z1924⟩,(R (R Z3099 u108 108) u128 128),Z4344⟩,⟨⟨(R u96 Z1247 96),Z7262,(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2229,Z3380,Z4690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z221 65),Z4908,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1335,Z7416,Z1335,Z1335⟩,(R u110 Z2326 110),Z3455⟩,⟨⟨(R (R Z481 u2 2) u9 9),(R (R Z6301 u21 21) u85 85),(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R Z1487 u21 21),Z7523,(R Z1487 u21 21),(R Z1487 u21 21)⟩,(R Z2677 u115 115),Z3765⟩,⟨⟨(R u110 Z716 110),Z7009,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z7643 u21 21) u85 85),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,Z2962,Z4102⟩,⟨⟨Z1095,Z7171,Z1095,Z1095⟩,⟨Z2022,Z7774,Z2022,Z2022⟩,Z3152,Z4450⟩⟩,⟨⟨⟨Z276,Z5039,Z276,Z276⟩,⟨Z1354,Z7441,Z1354,Z1354⟩,(R u112 (R u110 Z2386 110) 112),Z3553⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),(R (R Z6489 u21 21) u85 85),(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u32 Z1521 32),Z7565,(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u54 Z2744 54),Z3842⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7080,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z7661 u21 21) u85 85),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,Z2997,Z4170⟩,⟨⟨Z1180,Z7208,Z1180,Z1180⟩,(R Z2131 u73 73),Z3224,Z4542⟩⟩,⟨⟨⟨(R u3 Z318 3),Z5161,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨Z1397,Z7468,Z1397,Z1397⟩,(R u113 Z2508 113),Z3633⟩,⟨⟨Z628,Z6939,Z628,Z628⟩,⟨Z1572,Z7586,Z1572,Z1572⟩,(R Z2813 u51 51),Z3870⟩,⟨⟨Z941,(R (R Z7108 u21 21) u85 85),Z941,Z941⟩,⟨Z1879,(R (R Z7684 u21 21) u85 85),Z1879,Z1879⟩,(R Z3046 u115 115),Z4278⟩,⟨⟨(R u32 Z1212 32),(R (R Z7234 u21 21) u85 85),(R u32 Z1212 32),(R u32 Z1212 32)⟩,Z2171,Z3318,Z4632⟩⟩,⟨⟨⟨(R Z352 u67 67),Z5506,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1432 32),Z7494,(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2628,Z3699⟩,⟨⟨(R Z667 u73 73),(R (R Z6974 u21 21) u85 85),(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1608 96),Z7610,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R (R (R Z2890 u104 104) u118 118) u128 128),Z4020⟩,⟨⟨Z1017,Z7128,Z1017,Z1017⟩,⟨(R u54 Z1934 54),Z7717,(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R (R Z3104 u108 108) u128 128),Z4354⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z7271,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R (R Z2236 u108 108) u111 111),Z3415,Z4700⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31582 ok31582)
