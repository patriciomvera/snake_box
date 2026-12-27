import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s38902 : Store4 := (node (node (node (node (node (node (lf 1204359) (lf 3457353) (lf 1044925280483164196) (lf 1204359)) (node (lf 12550791341) (lf 8043492070646436053020) (lf 12550791341) (lf 12550791341)) (node (lf 114912455598217) (lf 9371909876321398472788) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803273) (lf 9076545756577952743432) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1171471) (lf 3219847) (lf 1108000964973576242) (lf 1171471)) (node (lf 1378133375436881971) (lf 7822176178857304195102) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 185823505580115) (lf 1044923633632083980) (lf 185823505580115) (lf 185823505580115)) (node (lf 1135041812513849524) (lf 9224110704167666089996) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1252047979033067543) (lf 7895918111459421437968) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 67623924949019) (lf 7600878305864728363048) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901705) (lf 945846087204503585) (lf 8120901705) (lf 8120901705)) (node (lf 1144052310303523002) (lf 891790796242960398) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 999903581619609742) (lf 6715398552731947221016) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1564857) (lf 9371900851529957670964) (lf 1564857) (lf 1564857)) (node (lf 8523604047) (lf 1157560360539963508) (lf 8523604047) (lf 8523604047)) (node (lf 3277083) (lf 1107994367903711254) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13356032135) (lf 3277139) (lf 9002956954059747770404) (lf 13356032135)) (node (lf 12684992653) (lf 6862963500321660567580) (lf 12684992653) (lf 12684992653)) (node (lf 181426532859982) (lf 9372081028500401651824) (lf 181426532859982) (lf 181426532859982)) (node (lf 16107798700) (lf 9002902895471056437256) (lf 16107798700) (lf 16107798700))) (node (node (lf 113811198697607) (lf 3539327) (lf 9076843027138708570180) (lf 113811198697607)) (node (lf 12685058213) (lf 8043600158137004769310) (lf 12685058213) (lf 12685058213)) (node (lf 12544308438262711230546) (lf 1157532865903755278) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 140204444672183) (lf 7748515293456293724172) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1270046982769180699) (lf 9372062961325334003728) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 8389107765) (lf 7600959370658021179432) (lf 8389107765) (lf 8389107765)) (node (lf 6376087635) (lf 945847192018108454) (lf 6376087635) (lf 6376087635)) (node (lf 17114816735) (lf 9002956941965119864846) (lf 17114816735) (lf 17114816735))) (node (node (lf 11544101029) (lf 7379517368183718068248) (lf 11544101029) (lf 11544101029)) (node (lf 1630403) (lf 8855364996966898057270) (lf 1630403) (lf 1630403)) (node (lf 761945) (lf 639585915353808904) (lf 761945) (lf 761945)) (node (lf 3211559) (lf 9224110711864247484442) (lf 3211559) (lf 3211559)))) (node (node (node (lf 92919001325703) (lf 3162467) (lf 7305793449980110340134) (lf 92919001325703)) (node (lf 11879702671) (lf 7527109337371195686940) (lf 11879702671) (lf 11879702671)) (node (lf 5302181903) (lf 882794046778015752) (lf 5302181903) (lf 5302181903)) (node (lf 139653413453998) (lf 7231763265011608305676) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 97316511015053) (lf 878304192522305566) (lf 9076843034835289964626) (lf 97316511015053)) (node (lf 104465954168998) (lf 8043681222930297585694) (lf 104465954168998) (lf 104465954168998)) (node (lf 1761367) (lf 107760797122582) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950812216) (lf 9224479999337111142412) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 981886983818403986) (lf 6715326495137909162008) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4228341807) (lf 9372026945722454507560) (lf 4228341807) (lf 4228341807)) (node (lf 1126021967399051418) (lf 135250735710258) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3252619) (lf 1125984577425457174) (lf 3252619) (lf 3252619))) (node (node (lf 1035927981531660455) (lf 7896107267041817853976) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 179225630408775) (lf 8043681238323460374586) (lf 179225630408775) (lf 179225630408775)) (node (lf 1810593) (lf 882780298318888968) (lf 1810593) (lf 1810593)) (node (lf 3457327) (lf 7305793443383040573466) (lf 3457327) (lf 3457327)))) (node (node (node (lf 24740957921293) (lf 3506545) (lf 9224416963235979001894) (lf 24740957921293)) (node (lf 7583703087) (lf 9371909845535072895004) (lf 7583703087) (lf 7583703087)) (node (lf 7583965257) (lf 639588121557712908) (lf 7583965257) (lf 7583965257)) (node (lf 68727597867093) (lf 693631311784656908) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14295670931) (lf 1144046259834699888) (lf 14295670931) (lf 14295670931)) (node (lf 12416639157) (lf 7600833269868454576168) (lf 12416639157) (lf 12416639157)) (node (lf 135804116164807) (lf 1157532866709061658) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827243499579) (lf 7231862345302922264590) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 17044242358287) (lf 6862945483724127797272) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819226783) (lf 7600959373956556062766) (lf 12819226783) (lf 12819226783)) (node (lf 16980353243) (lf 1098987171535028294) (lf 16980353243) (lf 16980353243)) (node (lf 3457297) (lf 1125991174495322134) (lf 3457297) (lf 3457297))) (node (node (lf 128104984289447) (lf 9150548914451132366872) (lf 128104984289447) (lf 128104984289447)) (node (lf 48933166964805) (lf 9150512912042392404040) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023655) (lf 9224065665972369047560) (lf 2023655) (lf 2023655)) (node (lf 3408193) (lf 9076843004048964386842) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 106505) (lf 3244363) (lf 7305793448880598712356) (lf 106505)) (node (lf 1523884) (lf 9371657643955939688476) (lf 1523884) (lf 1523884)) (node (lf 128107668906121) (lf 9372081013107238862932) (lf 128107668906121) (lf 128107668906121)) (node (lf 1117024664621465800) (lf 945830694041829384) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 43433863667727) (lf 3375485) (lf 1126034055449444402) (lf 43433863667727)) (node (lf 1482805) (lf 6862963501421172195358) (lf 1482805) (lf 1482805)) (node (lf 120410819158163) (lf 1107974028415385612) (lf 120410819158163) (lf 120410819158163)) (node (lf 69827109511223) (lf 7748380185467472363532) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10330573028833030774806) (lf 7600833256674315042832) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 16845873339) (lf 8855256902879259574312) (lf 16845873339) (lf 16845873339)) (node (lf 14564384969) (lf 1157552658589745188) (lf 14564384969) (lf 14564384969)) (node (lf 14020102025499227619388) (lf 1107963581577969678) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 270361) (lf 7600842268271616311320) (lf 270361) (lf 270361)) (node (lf 1548473) (lf 7379535399074901999670) (lf 1548473) (lf 1548473)) (node (lf 14967070927) (lf 630578716099051528) (lf 14967070927) (lf 14967070927)) (node (lf 3391773) (lf 1126015363751493654) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2751602697) (lf 3424597) (lf 9076843009546522525732) (lf 2751602697)) (node (lf 11879686309) (lf 9297933718055750565916) (lf 11879686309) (lf 11879686309)) (node (lf 14027432133) (lf 141303619682337) (lf 14027432133) (lf 14027432133)) (node (lf 16175128751) (lf 9002956938666584981512) (lf 16175128751) (lf 16175128751))) (node (node (lf 927837191354318991) (lf 878300893584719896) (lf 9224480030123436720196) (lf 927837191354318991)) (node (lf 1499191) (lf 7527109338470707314718) (lf 1499191) (lf 1499191)) (node (lf 14564368595) (lf 1157552657113350158) (lf 14564368595) (lf 14564368595)) (node (lf 135805995245751) (lf 9224254819355742208012) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 87421711769747) (lf 6420169582758764707864) (lf 87421711769747) (lf 87421711769747)) (node (lf 12685107381) (lf 9298059825442386935848) (lf 12685107381) (lf 12685107381)) (node (lf 6107586587) (lf 1157559255793827878) (lf 6107586587) (lf 6107586587)) (node (lf 17114783935) (lf 9076897040647423164430) (lf 17114783935) (lf 17114783935))) (node (node (lf 1324087980348211239) (lf 7896026202248525037592) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 5167980613) (lf 8855401025763917086774) (lf 5167980613) (lf 5167980613)) (node (lf 1056857) (lf 639585917232857096) (lf 1056857) (lf 1056857)) (node (lf 3326247) (lf 7748380193164053757978) (lf 3326247) (lf 3326247)))) (node (node (node (lf 110511187435657) (lf 3309923) (lf 9076680881059448520742) (lf 110511187435657)) (node (lf 12819226791) (lf 9150422815860589019164) (lf 12819226791) (lf 12819226791)) (node (lf 14027448463) (lf 1157533965012746248) (lf 14027448463) (lf 14027448463)) (node (lf 13577380161131920359472) (lf 9076437672385918910476) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 114908697043081) (lf 878297596123529256) (lf 9224480037820018114642) (lf 114908697043081)) (node (lf 1107989974287311014) (lf 8043699237328807100446) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 65426781003847) (lf 141301337702422) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775554745) (lf 882783596853772302) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 51129237069837) (lf 7600770210677578252312) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228309023) (lf 7379535393577343860780) (lf 4228309023) (lf 4228309023)) (node (lf 6241869909) (lf 891820483057057825) (lf 6241869909) (lf 6241869909)) (node (lf 3424517) (lf 891802890870751254) (lf 3424517) (lf 3424517))) (node (node (lf 1384489) (lf 9298059816646293913624) (lf 1384489) (lf 1384489)) (node (lf 127007486189767) (lf 8043699252721969889338) (lf 127007486189767) (lf 127007486189767)) (node (lf 2105553) (lf 1098953083653898248) (lf 2105553) (lf 2105553)) (node (lf 3227955) (lf 9076680874462378754074) (lf 3227955) (lf 3227955)))) (node (node (node (lf 5167620109) (lf 3211639) (lf 891820483057057842) (lf 5167620109)) (node (lf 7583703081) (lf 9371927859933582409756) (lf 7583703081) (lf 7583703081)) (node (lf 14027448521) (lf 1157509776025010188) (lf 14027448521) (lf 14027448521)) (node (lf 1675407239156768852) (lf 8559982881516640485388) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 14295670941) (lf 6715299469142098378768) (lf 14295670941) (lf 14295670941)) (node (lf 12416622761) (lf 7600842277067709333544) (lf 12416622761) (lf 12416622761)) (node (lf 1108007568621101266) (lf 1157552657918656538) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 13946306040904549089338) (lf 9002749776382260445198) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 52228882915343) (lf 7822176175558769311768) (lf 52228882915343) (lf 52228882915343)) (node (lf 516157) (lf 9150485876150976970798) (lf 516157) (lf 516157)) (node (lf 14832803997) (lf 1126008769299300422) (lf 14832803997) (lf 14832803997)) (node (lf 3227927) (lf 127550328553494) (lf 3227927) (lf 3227927))) (node (node (lf 97318121808009) (lf 9372080980121890029592) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259970569) (lf 9371909869724328706120) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 7305649318299359805448) (lf 16577781927) (lf 16577781927)) (node (lf 3522881) (lf 9224480007033692536858) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 565261) (lf 3375437) (lf 9076680879959936892964) (lf 565261)) (node (lf 1351112876781576204) (lf 6715371533333206204444) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 8560262142083443769480) (lf 9372081014206750490710) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1117024664621220008) (lf 1125974681821003784) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 87420906365063) (lf 3473789) (lf 9002902928456405270596) (lf 87420906365063)) (node (lf 64325524299827) (lf 6862972508620426952734) (lf 64325524299827) (lf 64325524299827)) (node (lf 8043744303020015894674) (lf 141296773808142) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1684415537923153974) (lf 9224119711366920847372) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 14563877001) (lf 9150404794865009737744) (lf 14563877001) (lf 14563877001)) (node (lf 1126004373065261210) (lf 7600896320263237877800) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711885013) (lf 1125990077601628196) (lf 16711885013) (lf 16711885013)) (node (lf 16980599029) (lf 8560172033800502018062) (lf 16980599029) (lf 16980599029))) (node (node (lf 1319065) (lf 9150368770466037219352) (lf 1319065) (lf 1319065)) (node (lf 1515697) (lf 7600959378354602573878) (lf 1515697) (lf 1515697)) (node (lf 17114587351) (lf 630578717978099720) (lf 17114587351) (lf 17114587351)) (node (lf 3359007) (lf 6125057707475405668378) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4899282953) (lf 3318163) (lf 9224480012531250675748) (lf 4899282953)) (node (lf 11611185293) (lf 8043591149838238384156) (lf 11611185293) (lf 11611185293)) (node (lf 121509793800333) (lf 1157503178686709768) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114652879) (lf 9224416946743304585224) (lf 17114652879) (lf 17114652879))) (node (node (lf 26939175854089) (lf 963877532842246168) (lf 9224317901636362715206) (lf 26939175854089)) (node (lf 30239992635415) (lf 8855274911780210950174) (lf 30239992635415) (lf 30239992635415)) (node (lf 14295916741) (lf 88521021014038) (lf 14295916741) (lf 14295916741)) (node (lf 9372063017957968232630) (lf 9076689873965052117004) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 120407060603027) (lf 7600761203478323494936) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685058221) (lf 9150512894450206359592) (lf 12685058221) (lf 12685058221)) (node (lf 138003542139091) (lf 1157562554328760358) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056893) (lf 747682203089190934) (lf 1056893) (lf 1056893))) (node (node (lf 161631833538599) (lf 9371765728147973521432) (lf 161631833538599) (lf 161631833538599)) (node (lf 117111747322053) (lf 9298140897932261146678) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827037) (lf 8559928836122088685576) (lf 1827037) (lf 1827037)) (node (lf 3506473) (lf 9224119719063502241818) (lf 3506473) (lf 3506473)))) (node (node (node (lf 900803498022609030) (lf 3309929) (lf 9002902911963730853926) (lf 900803498022609030)) (node (lf 1564847) (lf 8043681221830785957916) (lf 1564847) (lf 1564847)) (node (lf 999913480378695822) (lf 1157552656710696968) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16577896691) (lf 882782497342144524) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269907) (lf 981891933230809140) (lf 1269907) (lf 1269907)) (node (lf 3825655833) (lf 8855419026968287068190) (lf 3825655833) (lf 3825655833)) (node (lf 65426780905495) (lf 141303619682326) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445854497302812360920) (lf 1107963581577740302) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10478164998020239958028) (lf 8855148807692109463576) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 8523341855) (lf 9150485875051465343020) (lf 8523341855) (lf 8523341855)) (node (lf 6241820749) (lf 1157552660737228868) (lf 6241820749) (lf 6241820749)) (node (lf 3547567) (lf 1107975676205760534) (lf 3547567) (lf 3547567))) (node (node (lf 57727112241161) (lf 7896134288639582126104) (lf 57727112241161) (lf 57727112241161)) (node (lf 127007083520135) (lf 9150566947541339553850) (lf 127007083520135) (lf 127007083520135)) (node (lf 1990887) (lf 6125012661583527231496) (lf 1990887) (lf 1990887)) (node (lf 3391797) (lf 9002902905366661087258) (lf 3391797) (lf 3391797)))) (node (node (node (lf 112711552868493) (lf 3342711) (lf 1107993268392067122) (lf 112711552868493)) (node (lf 11879702673) (lf 6346436652957855711262) (lf 11879702673) (lf 11879702673)) (node (lf 16174948557) (lf 747686058225090572) (lf 16174948557) (lf 16174948557)) (node (lf 134706483601589) (lf 6125057699778824273932) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 116560313417874) (lf 6862891436130552741904) (lf 116560313417874) (lf 116560313417874)) (node (lf 16711622825) (lf 7379508369780556333096) (lf 16711622825) (lf 16711622825)) (node (lf 1777753) (lf 1157516374705487908) (lf 1777753) (lf 1777753)) (node (lf 139105067032763) (lf 7231871352502177021966) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 86441664369572614550798350) (lf 9150341748868272947224) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 499761) (lf 7379517383576880857140) (lf 499761) (lf 499761)) (node (lf 1826911) (lf 1157560358258262098) (lf 1826911) (lf 1826911)) (node (lf 3375385) (lf 945863679390810134) (lf 3375385) (lf 3375385))) (node (node (lf 128104447385737) (lf 6641539521041959993372) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455614661) (lf 9372081006510169096264) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642281) (lf 9076536749378697986056) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162439) (lf 7748380198661611896868) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 11208302727) (lf 3359055) (lf 9002902910864219226148) (lf 11208302727)) (node (lf 1450157) (lf 7895963154052764991516) (lf 1450157) (lf 1450157)) (node (lf 7181393999) (lf 9372063002007264231514) (lf 7181393999) (lf 7181393999)) (node (lf 16174915757) (lf 9002893888271801679880) (lf 16174915757) (lf 16174915757))) (node (node (lf 113810124972175) (lf 3383707) (lf 9002956971651933814852) (lf 113810124972175)) (node (lf 11363716799950966136868) (lf 8043591150937750011934) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1744981) (lf 1157516373229092878) (lf 1744981) (lf 1744981)) (node (lf 136905775538391) (lf 1044912086343630860) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 32437673631771) (lf 8043708236831480463376) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094124061) (lf 8855274917277769089064) (lf 4094124061) (lf 4094124061)) (node (lf 16711884953) (lf 141298384650278) (lf 16711884953) (lf 16711884953)) (node (lf 115457138711704186634616894) (lf 7748524301755060109326) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 3557105701) (lf 7379508360984463310872) (lf 3557105701) (lf 3557105701)) (node (lf 2105521) (lf 8855337975369133785142) (lf 2105521) (lf 2105521)) (node (lf 17114587295) (lf 8559919828922833928200) (lf 17114587295) (lf 17114587295)) (node (lf 3260709) (lf 7748371185964799000602) (lf 3260709) (lf 3260709)))) (node (node (node (lf 40134926082057) (lf 3473761) (lf 1044926379994791974) (lf 40134926082057)) (node (lf 1360121175547961382) (lf 7896026204447548293148) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 1695823) (lf 747686057956655112) (lf 1695823) (lf 1695823)) (node (lf 139654084739278) (lf 639588114377064460) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 82209907429036952849072140) (lf 900827138327379996) (lf 9076897071433748742214) (lf 82209907429036952849072140)) (node (lf 65424633159703) (lf 7527172388865490616350) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832804037) (lf 10804936726) (lf 14832804037) (lf 14832804037)) (node (lf 2039929) (lf 9076743917160580661260) (lf 2039929) (lf 2039929))) (node (node (lf 120409073868947) (lf 6198817661073102192664) (lf 120409073868947) (lf 120409073868947)) (node (lf 16980091053) (lf 9371909852132142661672) (lf 16980091053) (lf 16980091053)) (node (lf 138003407855771) (lf 115459526115378) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105597) (lf 945840589646282774) (lf 2105597) (lf 2105597))) (node (node (lf 100616656707719) (lf 8043618169236979400728) (lf 100616656707719) (lf 100616656707719)) (node (lf 116561924366530) (lf 9372062982216054931510) (lf 116561924366530) (lf 116561924366530)) (node (lf 1826977) (lf 693629111150755848) (lf 1826977) (lf 1826977)) (node (lf 3457325) (lf 1044919782925025306) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1155085) (lf 3408241) (lf 9076743931454231822374) (lf 1155085)) (node (lf 11745419407) (lf 8043708243428550230044) (lf 11745419407) (lf 11745419407)) (node (lf 5436465169) (lf 1157560353292206088) (lf 5436465169) (lf 5436465169)) (node (lf 16577880275) (lf 1107962482066112524) (lf 16577880275) (lf 16577880275))) (node (node (lf 12147957907) (lf 954873085252239432) (lf 12147957907) (lf 12147957907)) (node (lf 8120639541) (lf 9372026940224896368670) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415315) (lf 738678859909857306) (lf 135804250415315) (lf 135804250415315)) (node (lf 2056315) (lf 693632411296284686) (lf 2056315) (lf 2056315))) (node (node (lf 12684861581) (lf 6346436649659320827928) (lf 12684861581) (lf 12684861581)) (node (lf 17114325179) (lf 7379508373079091216430) (lf 17114325179) (lf 17114325179)) (node (lf 6241755165) (lf 1157560357318737988) (lf 6241755165) (lf 6241755165)) (node (lf 3293455) (lf 945847186716147734) (lf 3293455) (lf 3293455))) (node (node (lf 101716168335525) (lf 9371873814539030609944) (lf 101716168335525) (lf 101716168335525)) (node (lf 8486430125394151096454) (lf 9298276008120105762874) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908967) (lf 7748326140072920563720) (lf 1908967) (lf 1908967)) (node (lf 3359035) (lf 9002956948562189631514) (lf 3359035) (lf 3359035)))) (node (node (node (lf 112161729937549) (lf 3449251) (lf 1098987168514752562) (lf 112161729937549)) (node (lf 11879653521) (lf 6862945487022662680606) (lf 11879653521) (lf 11879653521)) (node (lf 1728595) (lf 1157532865769537548) (lf 1728595) (lf 1728595)) (node (lf 139104664330421) (lf 7748371178268217606156) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 47832447000599) (lf 6346391609265000529936) (lf 47832447000599) (lf 47832447000599)) (node (lf 67624059232283) (lf 8043591156435308150824) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973401625) (lf 882795697723179044) (lf 5973401625) (lf 5973401625)) (node (lf 1144052860663513306) (lf 9002758783581515202574) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 855771900802187406) (lf 7379472332187444281368) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1056825) (lf 7896107282434980642868) (lf 1056825) (lf 1056825)) (node (lf 6376087583) (lf 1108013062487457896) (lf 6376087583) (lf 6376087583)) (node (lf 3490073) (lf 1126007667169984534) (lf 3490073) (lf 3490073))) (node (node (lf 8560081976655523119240) (lf 7526983236581629083676) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107668906183) (lf 9150666037728258162766) (lf 128107668906183) (lf 128107668906183)) (node (lf 1621361844068098088) (lf 7305658325498614562824) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3293511) (lf 9224119724561060380708) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 1597575) (lf 3490121) (lf 1098968476816916516) (lf 1597575)) (node (lf 12483674284) (lf 8855148809891132719132) (lf 12483674284) (lf 12483674284)) (node (lf 128107668906181) (lf 9371927890719907987540) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803241) (lf 9224119709167897591816) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 25840603766799) (lf 3244411) (lf 1126015363751493682) (lf 25840603766799)) (node (lf 168228903354419) (lf 7895963155152276619294) (lf 168228903354419) (lf 168228903354419)) (node (lf 185823505596499) (lf 1157552656979132428) (lf 185823505596499) (lf 185823505596499)) (node (lf 1135043461982617780) (lf 747674507313201164) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1252047979033116695) (lf 8043492064049366286352) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 94905178124558541550665754) (lf 7822239234749645635624) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973286937) (lf 945846092506480676) (lf 5973286937) (lf 5973286937)) (node (lf 2072701) (lf 945833992576712718) (lf 2072701) (lf 2072701))) (node (node (lf 1318945) (lf 6862972505321892069400) (lf 1318945) (lf 1318945)) (node (lf 1564849) (lf 9372026952319524274228) (lf 1564849) (lf 1564849)) (node (lf 6375989279) (lf 1157562559563251828) (lf 6375989279) (lf 6375989279)) (node (lf 3293467) (lf 1126008766681628694) (lf 3293467) (lf 3293467)))) (node (node (node (lf 891803995215036551) (lf 3293523) (lf 9076743930354720194596) (lf 891803995215036551)) (node (lf 1548461) (lf 7379472334386467536924) (lf 1548461) (lf 1548461)) (node (lf 1679437) (lf 9372081032898448162936) (lf 1679437) (lf 1679437)) (node (lf 138554572898476) (lf 9076689871766028861448) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 783713206245908614) (lf 878288798956634136) (lf 9224416979728653418564) (lf 783713206245908614)) (node (lf 134702859460773) (lf 9150404802561591132190) (lf 134702859460773) (lf 134702859460773)) (node (lf 12544308438262509879364) (lf 891801246435426318) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 136905775440055) (lf 8560172032700990390284) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1270064574955225115) (lf 9372080975723843518480) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 4094009373) (lf 7822320299542938452008) (lf 4094009373) (lf 4094009373)) (node (lf 67626341195859) (lf 1044926383820439590) (lf 67626341195859) (lf 67626341195859)) (node (lf 17114816703) (lf 9076743918260092289038) (lf 17114816703) (lf 17114816703))) (node (node (lf 12080971941) (lf 7527091320773662916632) (lf 12080971941) (lf 12080971941)) (node (lf 1728707) (lf 9150512902146787754038) (lf 1728707) (lf 1728707)) (node (lf 761937) (lf 5682236760618164142088) (lf 761937) (lf 761937)) (node (lf 3227943) (lf 747682203894595610) (lf 3227943) (lf 3227943)))) (node (node (node (lf 110511187370119) (lf 3195235) (lf 7748515307749944885286) (lf 110511187370119)) (node (lf 1450159) (lf 7600896313666168111132) (lf 1450159) (lf 1450159)) (node (lf 6375989263) (lf 882780302412906504) (lf 6375989263) (lf 6375989263)) (node (lf 1974385) (lf 7305550241306580729868) (lf 1974385) (lf 1974385))) (node (node (lf 114908697059469) (lf 900827138461597726) (lf 9224416987425234813010) (lf 114908697059469)) (node (lf 1107989974287311014) (lf 9150485867354883948574) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 48934106587207) (lf 108862456250390) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445145505848) (lf 738668406630432782) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 981886983952621714) (lf 6862900447727854010392) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4228341791) (lf 9298275998224501112872) (lf 4228341791) (lf 4228341791)) (node (lf 1126020867820241050) (lf 141303753916466) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3285391) (lf 747687700647411734) (lf 3285391) (lf 3285391))) (node (node (lf 1035923583082487942) (lf 8043681219631762702360) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 179226167279687) (lf 9150485882748046737466) (lf 179226167279687) (lf 179226167279687)) (node (lf 1777873) (lf 891787497707847688) (lf 1777873) (lf 1777873)) (node (lf 3506479) (lf 7748515301152875118618) (lf 3506479) (lf 3506479)))) (node (node (node (lf 42333143965709) (lf 3539313) (lf 9076897053841562697766) (lf 42333143965709)) (node (lf 3288702993) (lf 8855419025868775440412) (lf 3288702993) (lf 3288702993)) (node (lf 5436416017) (lf 88520081457164) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867061) (lf 7231817308207136849932) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12147990681) (lf 1144050657881211000) (lf 12147990681) (lf 12147990681)) (node (lf 12416639145) (lf 6641611585233067819048) (lf 12416639145) (lf 12416639145)) (node (lf 135804653068487) (lf 891801247240732698) (lf 135804653068487) (lf 135804653068487)) (node (lf 13946306041455445885018) (lf 7305649321597894688782) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 34636696870935) (lf 7379454317788934766616) (lf 34636696870935) (lf 34636696870935)) (node (lf 17114325167) (lf 7822320302841473335342) (lf 17114325167) (lf 17114325167)) (node (lf 14832853149) (lf 1157559257941311558) (lf 14832853149) (lf 14832853149)) (node (lf 3490065) (lf 107756703334422) (lf 3490065) (lf 3490065))) (node (node (lf 101716168335497) (lf 9371909843336049639448) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259987013) (lf 9150539933640156676168) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892551) (lf 6125057697579801018376) (lf 1892551) (lf 1892551)) (node (lf 3440961) (lf 9224416956638909235226) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 303113) (lf 3260747) (lf 7748515306650433257508) (lf 303113)) (node (lf 1523886) (lf 6346436651858344083484) (lf 1523886) (lf 1523886)) (node (lf 8560262142083443769540) (lf 9150566962934502342742) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1117024664621465768) (lf 1044909887320375304) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 1215997190170869775) (lf 3391869) (lf 1126035154961088562) (lf 1215997190170869775)) (node (lf 31339638579237) (lf 7379472335485979164702) (lf 31339638579237) (lf 31339638579237)) (node (lf 133605361377491) (lf 1157560353560641548) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528440148023) (lf 8560036924712169029644) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 84628054252200188107210760) (lf 8043564121643404345360) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819325083) (lf 9150404808059149271080) (lf 12819325083) (lf 12819325083)) (node (lf 16711885015) (lf 1157559255659610148) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672658288700) (lf 1125977980355887118) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270353) (lf 7822203197156533583896) (lf 270353) (lf 270353)) (node (lf 1548465) (lf 8043618185729653817398) (lf 1548465) (lf 1548465)) (node (lf 17114587355) (lf 5682227753418909384712) (lf 17114587355) (lf 17114587355)) (node (lf 3440925) (lf 1108013059601661974) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4899086345) (lf 3359063) (lf 9224416962136467374116) (lf 4899086345)) (node (lf 11879686285) (lf 6862972507520915324956) (lf 11879686285) (lf 11879686285)) (node (lf 114912724033677) (lf 134151224172660) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114734799) (lf 9076743914961557405704) (lf 17114734799) (lf 17114734799))) (node (node (lf 927837191354310790) (lf 878301993096364056) (lf 8560235114981610897478) (lf 927837191354310790)) (node (lf 31339772796967) (lf 7600896314765679738910) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510330785989) (lf 1098966829294845966) (lf 121510330785989) (lf 121510330785989)) (node (lf 140204310192311) (lf 7748524300655548481548) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 102815008792731) (lf 6715317487938654404632) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107373) (lf 9371846801737359360040) (lf 12685107373) (lf 12685107373)) (node (lf 67626072694811) (lf 1107976778603741222) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445881521099733975230) (lf 9224470993237368012814) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1324087980348211239) (lf 8043600154838469885976) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 5704851525) (lf 9150548930943806783542) (lf 5704851525) (lf 5704851525)) (node (lf 1056849) (lf 7231763262812585050120) (lf 1056849) (lf 1056849)) (node (lf 3408169) (lf 8560036932408750424090) (lf 3408169) (lf 3408169)))) (node (node (node (lf 110512261177481) (lf 3342691) (lf 9224254833649393369126) (lf 110512261177481)) (node (lf 11745419407) (lf 9297996768450533867548) (lf 11745419407) (lf 11745419407)) (node (lf 14966972615) (lf 945844441561317384) (lf 14966972615) (lf 14966972615)) (node (lf 1974505) (lf 738667307118805004) (lf 1974505) (lf 1974505))) (node (node (lf 7674638256168252850316) (lf 981891932425502760) (lf 9224471042715391262824) (lf 7674638256168252850316)) (node (lf 135252682399910) (lf 8043708244528061857822) (lf 135252682399910) (lf 135252682399910)) (node (lf 47834326425623) (lf 127554154201110) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775456441) (lf 891790796242731022) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10478020867438799962124) (lf 7822131139562495524888) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8523341879) (lf 8043618180232095678508) (lf 8523341879) (lf 8523341879)) (node (lf 6241869901) (lf 891820487016497220) (lf 6241869901) (lf 6241869901)) (node (lf 3449251) (lf 945846087204503574) (lf 3449251) (lf 3449251))) (node (node (lf 26940786663461) (lf 9371846792941266337816) (lf 26940786663461) (lf 26940786663461)) (node (lf 113812943986823) (lf 8043708259921224646714) (lf 113812943986823) (lf 113812943986823)) (node (lf 1712289) (lf 1107960283042856968) (lf 1712289) (lf 1712289)) (node (lf 3277107) (lf 9224254827052323602458) (lf 3277107) (lf 3277107)))) (node (node (node (lf 42334217805837) (lf 3252619) (lf 945863679390810162) (lf 42334217805837)) (node (lf 7583703057) (lf 9372026939125384740892) (lf 7583703057) (lf 7583703057)) (node (lf 16174948559) (lf 738678858970333196) (lf 16174948559) (lf 16174948559)) (node (lf 1675405039931916340) (lf 9002704739286475030540) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 98966516727954) (lf 7895891089861657165840) (lf 98966516727954) (lf 98966516727954)) (node (lf 12416622745) (lf 7895990182247599030312) (lf 12416622745) (lf 12416622745)) (node (lf 1108004270019068102) (lf 1098966830100152346) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 140204713140467) (lf 9076536752677232869390) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 52231030431771) (lf 7895963151853741735960) (lf 52231030431771) (lf 52231030431771)) (node (lf 516153) (lf 9371846805035894243374) (lf 516153) (lf 516153)) (node (lf 16980353229) (lf 1157552661676752978) (lf 16980353229) (lf 16980353229)) (node (lf 3277079) (lf 135247849472022) (lf 3277079) (lf 3277079))) (node (node (lf 128104984289445) (lf 6198817663272125448220) (lf 128104984289445) (lf 128104984289445)) (node (lf 99135754527527676485877828) (lf 9298239987019668127816) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15503777959) (lf 7748371176069194350600) (lf 15503777959) (lf 15503777959)) (node (lf 3547567) (lf 747687701452734500) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 565285) (lf 3391821) (lf 9224254832549881741348) (lf 565285)) (node (lf 11068316686594672459788) (lf 6862945485923151052828) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8560262142083443753096) (lf 9298239996915272777818) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1007723) (lf 7305793433487435923464) (lf 1007723) (lf 1007723))) (node (node (lf 96216999387271) (lf 3506557) (lf 9076689904751377694788) (lf 96216999387271)) (node (lf 64324987412517) (lf 7379481342685233922078) (lf 64324987412517) (lf 64324987412517)) (node (lf 8929188018558074372242) (lf 738668406630522894) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1684412239320891446) (lf 882782497342373900) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 119309428007049) (lf 9371765723749927010320) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548349) (lf 7822257249148155150376) (lf 1548349) (lf 1548349)) (node (lf 14564368537) (lf 1125990075454144548) (lf 14564368537) (lf 14564368537)) (node (lf 16980599005) (lf 9002893891570336563214) (lf 16980599005) (lf 16980599005))) (node (node (lf 1319057) (lf 9297942723055982067736) (lf 1319057) (lf 1319057)) (node (lf 1515681) (lf 7822320307239519846454) (lf 1515681) (lf 1515681)) (node (lf 14967038111) (lf 7231754255613330292744) (lf 14967038111) (lf 14967038111)) (node (lf 3490079) (lf 738675004639838234) (lf 3490079) (lf 3490079)))) (node (node (node (lf 22541666230281) (lf 3375457) (lf 882796790993535014) (lf 22541666230281)) (node (lf 12684992653) (lf 6863008536317934354460) (lf 12684992653) (lf 12684992653)) (node (lf 13758931085) (lf 88519813021704) (lf 13758931085) (lf 13758931085)) (node (lf 17114652847) (lf 9076897037348888281096) (lf 17114652847) (lf 17114652847))) (node (node (lf 44531361898505) (lf 981891931351760920) (lf 9003056051943247773766) (lf 44531361898505)) (node (lf 65424633258023) (lf 9150422816960100646942) (lf 65424633258023) (lf 65424633258023)) (node (lf 16443416787) (lf 90170758299670) (lf 16443416787) (lf 16443416787)) (node (lf 9150697582724241866934) (lf 9224263826554996965388) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 120409073885339) (lf 7895909108658213191704) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685058205) (lf 7896161319033439420456) (lf 12685058205) (lf 12685058205)) (node (lf 138003676356819) (lf 107762944606258) (lf 138003676356819) (lf 138003676356819)) (node (lf 1056889) (lf 84665750994966) (lf 1056889) (lf 1056889))) (node (node (lf 100617059377319) (lf 7379535382582227583000) (lf 100617059377319) (lf 100617059377319)) (node (lf 954875284611965122) (lf 9371927874227233570870) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1827033) (lf 9002650693891923230728) (lf 1827033) (lf 1827033)) (node (lf 3375405) (lf 882790193923768346) (lf 3375405) (lf 3375405)))) (node (node (node (lf 900812294115631238) (lf 3342697) (lf 9076689888258703278118) (lf 900812294115631238)) (node (lf 1433743) (lf 9150485866255372320796) (lf 1433743) (lf 1433743)) (node (lf 5436465229) (lf 1098966828892192776) (lf 5436465229) (lf 5436465229)) (node (lf 16846332147) (lf 891789696731103244) (lf 16846332147) (lf 16846332147))) (node (node (lf 1728659) (lf 963877534855512118) (lf 1728659) (lf 1728659)) (node (lf 8120639543) (lf 9150566932148176764958) (lf 8120639543) (lf 8120639543)) (node (lf 103367511432038939215151126) (lf 135250735710230) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445854497302812229816) (lf 1125977980355657742) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10537361549) (lf 9150296712871999160344) (lf 10537361549) (lf 10537361549)) (node (lf 12819325111) (lf 9372026947921477763116) (lf 12819325111) (lf 12819325111)) (node (lf 8389369941) (lf 1157559257807093828) (lf 8389369941) (lf 8389369941)) (node (lf 3383707) (lf 1125990074983677974) (lf 3383707) (lf 3383707))) (node (node (lf 57727112224777) (lf 8043708241229526974488) (lf 57727112224777) (lf 57727112224777)) (node (lf 118211393151111) (lf 9298140900131284402234) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892547) (lf 693629112761401352) (lf 1892547) (lf 1892547)) (node (lf 3424565) (lf 9076689881661633511450) (lf 3424565) (lf 3424565)))) (node (node (node (lf 112711552966797) (lf 3375481) (lf 1126007667169984562) (lf 112711552966797)) (node (lf 11879686313) (lf 6420223629252828135454) (lf 11879686313) (lf 11879686313)) (node (lf 14027432081) (lf 1157516373094875148) (lf 14027432081) (lf 14027432081)) (node (lf 139104933028053) (lf 738667308058443788) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 116560313417880) (lf 7600761199080276983824) (lf 116560313417880) (lf 116560313417880)) (node (lf 16711622809) (lf 7600869298665473605672) (lf 16711622809) (lf 16711622809)) (node (lf 5973401685) (lf 90170758414372) (lf 5973401685) (lf 5973401685)) (node (lf 140204578857147) (lf 7305658328797149446158) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 86441664369572614550765582) (lf 9297915701458217795608) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 499745) (lf 9371765743541136310324) (lf 499745) (lf 499745)) (node (lf 6376087639) (lf 1126015366369067090) (lf 6376087639) (lf 6376087639)) (node (lf 3408153) (lf 1044942872669356054) (lf 3408153) (lf 3408153))) (node (node (lf 128105521160329) (lf 6715326497336932417564) (lf 128105521160329) (lf 128105521160329)) (node (lf 119310502125765) (lf 7896134317226884448332) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129453998121) (lf 9224110701968642834440) (lf 62129453998121) (lf 62129453998121)) (node (lf 3211591) (lf 8560036937906308562980) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 13355786375) (lf 3162451) (lf 9076689887159191650340) (lf 13355786375)) (node (lf 12684992677) (lf 8043537106642709839900) (lf 12684992677) (lf 12684992677)) (node (lf 181425459019852) (lf 9372081016405773746266) (lf 181425459019852) (lf 181425459019852)) (node (lf 16980222125) (lf 9076680864566774104072) (lf 16980222125) (lf 16980222125))) (node (node (lf 113811198713999) (lf 3408255) (lf 9076743947946906239044) (lf 113811198713999)) (node (lf 12416622757) (lf 6863008537417445982238) (lf 12416622757) (lf 12416622757)) (node (lf 51132995625029) (lf 882783596853862414) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905775538359) (lf 1107962482066341900) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 50029859676187) (lf 9371900831738748370960) (lf 50029859676187) (lf 50029859676187)) (node (lf 8389107771) (lf 9150422822457658785832) (lf 8389107771) (lf 8389107771)) (node (lf 1794139) (lf 882796797234806822) (lf 1794139) (lf 1794139)) (node (lf 14093889002893577273406) (lf 8560181040999756775438) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 1315079681447624741) (lf 7600869289869380583448) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 2105505) (lf 9150485880549023481910) (lf 2105505) (lf 2105505)) (node (lf 778333) (lf 9002641686692668473352) (lf 778333) (lf 778333)) (node (lf 3309861) (lf 8560027925209495666714) (lf 3309861) (lf 3309861)))) (node (node (node (lf 84122371432583) (lf 3490145) (lf 1098969576328544294) (lf 84122371432583)) (node (lf 1360121175547961358) (lf 8043600157037493141532) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 5436465223) (lf 1157516372826439688) (lf 5436465223) (lf 5436465223)) (node (lf 139654084739246) (lf 6051171644292049518604) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 82209907429036952849072136) (lf 981891931620196380) (lf 9224471024023693590598) (lf 82209907429036952849072136)) (node (lf 93696104730989123407757334) (lf 7600959365160463040542) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443482325) (lf 17247387670) (lf 16443482325) (lf 16443482325)) (node (lf 66528440393833) (lf 9076842996352382992396) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 837756402579759250) (lf 6346391613663047041048) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16980091037) (lf 9298140890235679752232) (lf 16980091037) (lf 16980091037)) (node (lf 1126021967399051474) (lf 141301337702450) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 2105593) (lf 1044919782924828694) (lf 2105593) (lf 2105593))) (node (node (lf 127004935774343) (lf 7527172385566955733016) (lf 127004935774343) (lf 127004935774343)) (node (lf 1630279) (lf 9372080996614564446262) (lf 1630279) (lf 1630279)) (node (lf 1810649) (lf 738665108095549448) (lf 1810649) (lf 1810649)) (node (lf 3506477) (lf 1098962979258777626) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1946296333) (lf 3441009) (lf 9224317884044176670758) (lf 1946296333)) (node (lf 12819226767) (lf 8043735265026314502172) (lf 12819226767) (lf 12819226767)) (node (lf 5436448841) (lf 1125988426656464904) (lf 5436448841) (lf 5436448841)) (node (lf 16846315731) (lf 1125976880844029964) (lf 16846315731) (lf 16846315731))) (node (node (lf 14295441555) (lf 981894683016511560) (lf 14295441555) (lf 14295441555)) (node (lf 3825541145) (lf 9372062969021915398174) (lf 3825541145) (lf 3825541145)) (node (lf 135804250415303) (lf 738675009941438490) (lf 135804250415303) (lf 135804250415303)) (node (lf 69827377979483) (lf 7748326143371455447054) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 14832345229) (lf 6420223625954293252120) (lf 14832345229) (lf 14832345229)) (node (lf 12819292335) (lf 7896026214343152943150) (lf 12819292335) (lf 12819292335)) (node (lf 8389369885) (lf 1126007669787672644) (lf 8389369885) (lf 8389369885)) (node (lf 3375377) (lf 1044926379994693654) (lf 3375377) (lf 3375377))) (node (node (lf 92919941079177) (lf 7896161310237346398232) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486466154191170060422) (lf 9372062984415078187066) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 8559982879317617229832) (lf 16577798375) (lf 16577798375)) (node (lf 3391803) (lf 9076743924857162055706) (lf 3391803) (lf 3391803)))) (node (node (node (lf 918828892453732493) (lf 3473785) (lf 1107994367903711282) (lf 918828892453732493)) (node (lf 16174686377) (lf 7379454321087469649950) (lf 16174686377) (lf 16174686377)) (node (lf 50033618231379) (lf 891801246301208588) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982863572) (lf 8560027917512914272268) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 47832447049751) (lf 6862900443329807499280) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638576115739) (lf 9150395800859894513704) (lf 34638576115739) (lf 34638576115739)) (node (lf 5973385289) (lf 882795695575695396) (lf 5973385289) (lf 5973385289)) (node (lf 1144052860663513274) (lf 9076545759876487626766) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 999887088878043278) (lf 7600833261072361553944) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1056817) (lf 8043681235024925491252) (lf 1056817) (lf 1056817)) (node (lf 6376054863) (lf 1157560359734657128) (lf 6376054863) (lf 6376054863)) (node (lf 3522841) (lf 945864778902454294) (lf 3522841) (lf 3522841))) (node (node (lf 8560118005452542083208) (lf 7600770212876601507868) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 119310502125705) (lf 9372026966613175435342) (lf 119310502125705) (lf 119310502125705)) (node (lf 1621357445551554600) (lf 7748380183268449107976) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3342663) (lf 882795691481907236) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 1597587) (lf 3162443) (lf 1107975676205875236) (lf 1597587)) (node (lf 12483674284) (lf 9150296715071022415900) (lf 12483674284) (lf 12483674284)) (node (lf 119310502109321) (lf 9372026969911710318676) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789159081) (lf 882780298319118344) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 43432789811215) (lf 3277179) (lf 1108013059601662002) (lf 43432789811215)) (node (lf 168229171789875) (lf 8043537107742221467678) (lf 168229171789875) (lf 168229171789875)) (node (lf 120410953392339) (lf 1098966829160628236) (lf 120410953392339) (lf 120410953392339)) (node (lf 2023543) (lf 7231871351402665394188) (lf 2023543) (lf 2023543))) (node (node (lf 1253401) (lf 6715371526736136437776) (lf 1253401) (lf 1253401)) (node (lf 11585104751533025091610) (lf 7896026211044618059816) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8120901657) (lf 945846090358997028) (lf 8120901657) (lf 8120901657)) (node (lf 68727732084829) (lf 1044913185855258638) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 270367) (lf 7379481339386699038744) (lf 270367) (lf 270367)) (node (lf 1564833) (lf 9372062981116543303732) (lf 1564833) (lf 1564833)) (node (lf 8523603999) (lf 1157562559697469558) (lf 8523603999) (lf 8523603999)) (node (lf 3326235) (lf 1044950569250865174) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1122313) (lf 3342675) (lf 9224317882944665042980) (lf 1122313)) (node (lf 1417357) (lf 7600833263271384809500) (lf 1417357) (lf 1417357)) (node (lf 5167947789) (lf 88520082333708) (lf 5167947789) (lf 5167947789)) (node (lf 16913105068) (lf 9224263824355973709832) (lf 16913105068) (lf 16913105068))) (node (node (lf 927828394321764486) (lf 878294296514854936) (lf 9076897070334237114436) (lf 927828394321764486)) (node (lf 16443154597) (lf 9371765731446508404766) (lf 16443154597) (lf 16443154597)) (node (lf 12544308438262711230532) (lf 1157533965415399438) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 136905775308983) (lf 9002893890470824935436) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1270064576834273307) (lf 5829873772398985314328) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 8389107757) (lf 7896107275837910876200) (lf 8389107757) (lf 8389107757)) (node (lf 6376087579) (lf 1157552658723962918) (lf 6376087579) (lf 6376087579)) (node (lf 140204578693311) (lf 9076842997451894620174) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 12081004709) (lf 7600878297068635340824) (lf 12081004709) (lf 12081004709)) (node (lf 1613893) (lf 9371900852629469298742) (lf 1613893) (lf 1613893)) (node (lf 1056861) (lf 6051171642093026263048) (lf 1056861) (lf 1056861)) (node (lf 3260711) (lf 7231871359099246788634) (lf 3260711) (lf 3260711)))) (node (node (node (lf 110512261111943) (lf 3228003) (lf 8560172046994641551398) (lf 110512261111943)) (node (lf 11879702695) (lf 8043618171436002656284) (lf 11879702695) (lf 11879702695)) (node (lf 12322848423588720590862) (lf 1157532865501102088) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1657395039200477232) (lf 7748272099076415275020) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 97316511015049) (lf 963877533244899358) (lf 9076897078030818508882) (lf 97316511015049)) (node (lf 135252682408119) (lf 9298059819944828796958) (lf 135252682408119) (lf 135252682408119)) (node (lf 48934106587159) (lf 141300532297750) (lf 48934106587159) (lf 48934106587159)) (node (lf 113643749955257345633878072) (lf 747675606019391502) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1286173) (lf 7379409281792660979736) (lf 1286173) (lf 1286173)) (node (lf 8523341883) (lf 9372062974519473537064) (lf 8523341883) (lf 8523341883)) (node (lf 1126021967331868826) (lf 137449758998578) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3350935) (lf 90163309215766) (lf 3350935) (lf 3350935))) (node (node (lf 1035927981128999046) (lf 8855337958876459368472) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 179226167328839) (lf 9298059835337991585850) (lf 179226167328839) (lf 179226167328839)) (node (lf 2105561) (lf 945830694041600008) (lf 2105561) (lf 2105561)) (node (lf 3162419) (lf 8560172040397571784730) (lf 3162419) (lf 3162419)))) (node (node (node (lf 42334217707533) (lf 3178869) (lf 9224471006431507546150) (lf 42334217707533)) (node (lf 7583703085) (lf 9150566931048665137180) (lf 7583703085) (lf 7583703085)) (node (lf 7583965201) (lf 725164211797442572) (lf 7583965201) (lf 7583965201)) (node (lf 66528305913909) (lf 7305604284502109274124) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14295474329) (lf 1144052856904466556) (lf 14295474329) (lf 14295474329)) (node (lf 12416639129) (lf 6715398561528040243240) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002144061571270) (lf 945840592800858138) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13946306041455445753914) (lf 7748371179367729233934) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 52228882915351) (lf 7527028270378879615000) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114325151) (lf 7896107279136445759534) (lf 17114325151) (lf 17114325151)) (node (lf 14832804045) (lf 1107994370789785670) (lf 14832804045) (lf 14832804045)) (node (lf 3522833) (lf 108856349179926) (lf 3522833) (lf 3522833))) (node (node (lf 128105521160359) (lf 9372026936926361485336) (lf 128105521160359) (lf 128105521160359)) (node (lf 40136939708425) (lf 9371900862525073948744) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892519) (lf 738665109035188232) (lf 1892519) (lf 1892519)) (node (lf 3473729) (lf 9076897047244492931098) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 565257) (lf 3293515) (lf 8560172045895129923620) (lf 565257)) (node (lf 1417261) (lf 6420223628153316507676) (lf 1417261) (lf 1417261)) (node (lf 7969930299079227113608) (lf 9372026971011221946454) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1080992019110232232) (lf 1098953083654127624) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1216014782356914191) (lf 3416479) (lf 7748524331441874059332) (lf 1216014782356914191)) (node (lf 64325255864371) (lf 7527046288075924013086) (lf 64325255864371) (lf 64325255864371)) (node (lf 120410953375891) (lf 1157562552583929868) (lf 120410953375891) (lf 120410953375891)) (node (lf 69826975031351) (lf 9002758782482003574796) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10330573028833030774792) (lf 7527091316375616405520) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 16845889723) (lf 9371765736944066543656) (lf 16845889723) (lf 16845889723)) (node (lf 14564384921) (lf 1107975679092113444) (lf 14564384921) (lf 14564384921)) (node (lf 14020102025499227422780) (lf 7305793436785970806798) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1319071) (lf 7895990173451506008088) (lf 1319071) (lf 1319071)) (node (lf 1548449) (lf 9297996782744185028662) (lf 1548449) (lf 1548449)) (node (lf 14967070879) (lf 6051162634893771505672) (lf 14967070879) (lf 14967070879)) (node (lf 3473693) (lf 1126034055449444374) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2751668233) (lf 3424599) (lf 9076897052742051069988) (lf 2751668233)) (node (lf 103915460010125) (lf 8043564128240474112028) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027432077) (lf 137449759055994) (lf 14027432077) (lf 14027432077)) (node (lf 17114734767) (lf 9224317867551502254088) (lf 17114734767) (lf 17114734767))) (node (node (lf 1187857) (lf 900827138058944536) (lf 9002956972751445442630) (lf 1187857)) (node (lf 31339772796951) (lf 7896044219945569435678) (lf 31339772796951) (lf 31339772796951)) (node (lf 14832804051) (lf 1157559254183215118) (lf 14832804051) (lf 14832804051)) (node (lf 9372063017957968363734) (lf 8560181039900245147660) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 120407194837147) (lf 6862891440528599253016) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685107357) (lf 7822347321140702724136) (lf 12685107357) (lf 12685107357)) (node (lf 8255135771) (lf 1157560355305472038) (lf 8255135771) (lf 8255135771)) (node (lf 2105473) (lf 9224480000436622770190) (lf 2105473) (lf 2105473))) (node (node (lf 161631296618535) (lf 9150404799263056248856) (lf 161631296618535) (lf 161631296618535)) (node (lf 5704884293) (lf 9298122883533751631926) (lf 5704884293) (lf 5704884293)) (node (lf 663585) (lf 7305550239107557474312) (lf 663585) (lf 663585)) (node (lf 3424553) (lf 9002758790178584969242) (lf 3424553) (lf 3424553)))) (node (node (node (lf 110512261243017) (lf 3178857) (lf 7748524314949199642662) (lf 110512261243017)) (node (lf 1433767) (lf 9371783744745506291740) (lf 1433767) (lf 1433767)) (node (lf 13893165199) (lf 1157540562082611208) (lf 13893165199) (lf 13893165199)) (node (lf 1974449) (lf 747674506507763724) (lf 1974449) (lf 1974449))) (node (node (lf 7674638256168252850312) (lf 981891932693938220) (lf 9224480049914646020200) (lf 7674638256168252850312)) (node (lf 1515577) (lf 8043735266125826129950) (lf 1515577) (lf 1515577)) (node (lf 65426781003799) (lf 141302814277654) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775325369) (lf 945833992576483342) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10478164982626875817996) (lf 7895918115857467949080) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 4228243487) (lf 7822320301741961707564) (lf 4228243487) (lf 4228243487)) (node (lf 8389369947) (lf 1157533969039278148) (lf 8389369947) (lf 8389369947)) (node (lf 3482023) (lf 1044925280483049494) (lf 3482023) (lf 3482023))) (node (node (lf 22542605918217) (lf 7600977376260437671960) (lf 22542605918217) (lf 22542605918217)) (node (lf 127008023060679) (lf 8043735281518988918842) (lf 127008023060679) (lf 127008023060679)) (node (lf 9445732885817342951584) (lf 1125974681820774408) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3309875) (lf 7748524308352129875994) (lf 3309875) (lf 3309875)))) (node (node (node (lf 95118293082253) (lf 3277175) (lf 1044942872669356082) (lf 95118293082253)) (node (lf 11879702701) (lf 9372062967922403770396) (lf 11879702701) (lf 11879702701)) (node (lf 14027448465) (lf 738667313360044044) (lf 14027448465) (lf 14027448465)) (node (lf 136905641320629) (lf 9076491715581447454732) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 116558702772370) (lf 5829873768000938803216) (lf 116558702772370) (lf 116558702772370)) (node (lf 16711622837) (lf 9150368779262130241576) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568621101254) (lf 1157559254988521498) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 140204713140411) (lf 9224110705267177717774) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 34636696838159) (lf 8043537104443686584344) (lf 34636696838159) (lf 34636696838159)) (node (lf 516145) (lf 8043708253324154880046) (lf 516145) (lf 516145)) (node (lf 14832738461) (lf 1157559258746617938) (lf 14832738461) (lf 14832738461)) (node (lf 3293463) (lf 137447141163030) (lf 3293463) (lf 3293463))) (node (node (lf 101716168319113) (lf 6346391615862070296604) (lf 101716168319113) (lf 101716168319113)) (node (lf 99135754527527676485877768) (lf 9372026963314640552008) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908841) (lf 8560027915313891016712) (lf 1908841) (lf 1908841)) (node (lf 3178821) (lf 7231871364596804927524) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1170973288927690760) (lf 3457357) (lf 7748524313849688014884) (lf 1170973288927690760)) (node (lf 11879686309) (lf 7379454319987958022172) (lf 11879686309) (lf 11879686309)) (node (lf 6107553869) (lf 9372026973210245202010) (lf 6107553869) (lf 6107553869)) (node (lf 16980517069) (lf 7748515291257270468616) (lf 16980517069) (lf 16980517069))) (node (node (lf 113809185431687) (lf 3539325) (lf 9224263857341322543172) (lf 113809185431687)) (node (lf 11363464596172608782372) (lf 8043564129339985739806) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 8929206032956583854226) (lf 738678859104550926) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1684415537855774774) (lf 891789696731332620) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 972878685320454280) (lf 8043618164838932889616) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4094124085) (lf 7896044225443127574568) (lf 4094124085) (lf 4094124085)) (node (lf 16711885001) (lf 1157562554194542628) (lf 16711885001) (lf 16711885001)) (node (lf 9445872513900345000124) (lf 9076680867865308987406) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1351717) (lf 9371729699350954491928) (lf 1351717) (lf 1351717)) (node (lf 2105529) (lf 7896107283534492270646) (lf 2105529) (lf 2105529)) (node (lf 17114587343) (lf 7305541231908302716936) (lf 17114587343) (lf 17114587343)) (node (lf 3522847) (lf 7231862351899992031258) (lf 3522847) (lf 3522847)))) (node (node (node (lf 40133852274697) (lf 3408225) (lf 891803990382493734) (lf 40133852274697)) (node (lf 1433647) (lf 7379517370382741323804) (lf 1433647) (lf 1433647)) (node (lf 14832738445) (lf 141296371154952) (lf 14832738445) (lf 14832738445)) (node (lf 15503843503) (lf 9224470989938833129480) (lf 15503843503) (lf 15503843503))) (node (node (lf 26939175837705) (lf 878288799225069596) (lf 9076843028238220197958) (lf 26939175837705)) (node (lf 65424633258007) (lf 9297996769550045495326) (lf 65424633258007) (lf 65424633258007)) (node (lf 14564368581) (lf 91270269943830) (lf 14564368581) (lf 14564368581)) (node (lf 9372063017957162926262) (lf 8560235083095773691916) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 102815008776339) (lf 8043483061248158040088) (lf 102815008776339) (lf 102815008776339)) (node (lf 16980091061) (lf 8043744278822639026216) (lf 16980091061) (lf 16980091061)) (node (lf 122610245066907) (lf 108862456250418) (lf 122610245066907) (lf 122610245066907)) (node (lf 1056881) (lf 882790193923571734) (lf 1056881) (lf 1056881))) (node (node (lf 96218610196615) (lf 7600896311467144855576) (lf 96218610196615) (lf 96218610196615)) (node (lf 112163609419970) (lf 9150666024534118629430) (lf 112163609419970) (lf 112163609419970)) (node (lf 1827025) (lf 9076437670186895654920) (lf 1827025) (lf 1827025)) (node (lf 3391789) (lf 891797393312727066) (lf 3391789) (lf 3391789)))) (node (node (node (lf 900812294652502150) (lf 3285391) (lf 9224263840848648126502) (lf 900812294652502150)) (node (lf 105015105872015) (lf 9371846795140289593372) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436465225) (lf 1157559253780561928) (lf 5436465225) (lf 5436465225)) (node (lf 16443662547) (lf 945832893064855564) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161240211) (lf 1144021519950659638) (lf 14161240211) (lf 14161240211)) (node (lf 3825639465) (lf 9298140884738121613342) (lf 3825639465) (lf 3825639465)) (node (lf 103367511432038939215052822) (lf 141303753916438) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9445854497302006923448) (lf 6051225688587089690638) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12684861595) (lf 9297870665461944008728) (lf 12684861595) (lf 12684861595)) (node (lf 12819325103) (lf 9372062976718496792620) (lf 12819325103) (lf 12819325103)) (node (lf 6241820701) (lf 1107993268392067105) (lf 6241820701) (lf 6241820701)) (node (lf 3211535) (lf 882796790993436694) (lf 3211535) (lf 3211535))) (node (node (lf 89464347826477860678565896) (lf 9150512885654113337368) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 127008023044231) (lf 9371927876426256826426) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990851) (lf 7231817306008113594376) (lf 1990851) (lf 1990851)) (node (lf 3424567) (lf 9224263834251578359834) (lf 3424567) (lf 3424567)))) (node (node (node (lf 94568470151309) (lf 3408249) (lf 945864778902454322) (lf 94568470151309)) (node (lf 11879686289) (lf 6641584558137745408030) (lf 11879686289) (lf 11879686289)) (node (lf 14027399313) (lf 88520081686540) (lf 14027399313) (lf 14027399313)) (node (lf 139104933028021) (lf 7231862344203410636812) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 30238650343447) (lf 7895909104260166680592) (lf 30238650343447) (lf 30238650343447)) (node (lf 1531963) (lf 7822230227550390878248) (lf 1531963) (lf 1531963)) (node (lf 5973401673) (lf 141298250432548) (lf 5973401673) (lf 5973401673)) (node (lf 140204578660539) (lf 7748380186566983991310) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 122606218076303) (lf 9371702677753190219800) (lf 122606218076303) (lf 122606218076303)) (node (lf 1056829) (lf 8043618184630142189620) (lf 1056829) (lf 1056829)) (node (lf 6376087631) (lf 1157562557281550418) (lf 6376087631) (lf 6376087631)) (node (lf 3424537) (lf 1098986069003108374) (lf 3424537) (lf 3424537))) (node (node (lf 6789194545579406164104) (lf 6862900449926877265948) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128106595147973) (lf 9150548943038434689100) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500509225) (lf 747672308289945608) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227975) (lf 9002758795676143108132) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 11208351879) (lf 3195219) (lf 9224263839749136498724) (lf 11208351879)) (node (lf 11611185293) (lf 9150341751067296202780) (lf 11611185293) (lf 11611185293)) (node (lf 181426532761676) (lf 9298276037806919712880) (lf 181426532761676) (lf 181426532761676)) (node (lf 16913400012) (lf 9224254817156718952456) (lf 16913400012) (lf 16913400012))) (node (node (lf 96217938911367) (lf 3441023) (lf 9224317900536851087428) (lf 96217938911367)) (node (lf 134702591025317) (lf 7600878300367170224158) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135158341) (lf 882794047180668942) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204444672231) (lf 1125976880844259340) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 50031738724379) (lf 9371909838938003128336) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094074925) (lf 9297996775047603634216) (lf 4094074925) (lf 4094074925)) (node (lf 51133398278171) (lf 891803996489564198) (lf 51133398278171) (lf 51133398278171)) (node (lf 14093889002893308837950) (lf 9002902898769591320590) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 99517413531813) (lf 7896017195049270280216) (lf 99517413531813) (lf 99517413531813)) (node (lf 9445588753034933305504) (lf 9371846809433940754486) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778329) (lf 9076428662987640897544) (lf 778329) (lf 778329)) (node (lf 3326245) (lf 9002749782979330211866) (lf 3326245) (lf 3326245)))) (node (node (node (lf 92918464454791) (lf 3514795) (lf 1107976775717503014) (lf 92918464454791)) (node (lf 11142112670088899641358) (lf 9371765730346996776988) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5436465167) (lf 88519813251080) (lf 5436465167) (lf 5436465167)) (node (lf 131956832059566) (lf 6124958620587021942796) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 82209907429036952849055752) (lf 878294296917508126) (lf 9224480031222948347974) (lf 82209907429036952849055752)) (node (lf 135802102669479) (lf 7822320294045380313118) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443416773) (lf 107756703195158) (lf 16443416773) (lf 16443416773)) (node (lf 113643749955258445950943320) (lf 9224416948942327840780) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 981871590655615122) (lf 6420178589958019465240) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1564735) (lf 9371927866530652176424) (lf 1564735) (lf 1564735)) (node (lf 999920078253867162) (lf 141302814277682) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 2105585) (lf 1098962979258581014) (lf 2105585) (lf 2105585))) (node (node (lf 100617059360903) (lf 7600959361861928157208) (lf 100617059360903) (lf 100617059360903)) (node (lf 1468220762757857351) (lf 7822320309438543102010) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1810641) (lf 747672307484508168) (lf 1810641) (lf 1810641)) (node (lf 3522861) (lf 1107970178647736346) (lf 3522861) (lf 3522861)))) (node (node (node (lf 3020038157) (lf 3457393) (lf 9003056034351061729318) (lf 3020038157)) (node (lf 3288719401) (lf 9371900838335818137628) (lf 3288719401) (lf 3288719401)) (node (lf 7583965261) (lf 639588115115261964) (lf 7583965261) (lf 7583965261)) (node (lf 1126035163149394130) (lf 6051225687487578062860) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 12147990675) (lf 1144024269602144328) (lf 12147990675) (lf 12147990675)) (node (lf 8120639529) (lf 9372080983420424912926) (lf 8120639529) (lf 8120639529)) (node (lf 122609976631495) (lf 1157515274522755098) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827377979451) (lf 6125057700878335901710) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 8117414157133615939724) (lf 6641584554839210524696) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819292319) (lf 8043618181331607306286) (lf 12819292319) (lf 12819292319)) (node (lf 14832853205) (lf 1157540566243360838) (lf 14832853205) (lf 14832853205)) (node (lf 3408145) (lf 1098969576328445974) (lf 3408145) (lf 3408145))) (node (node (lf 128104447402149) (lf 9371900836136794882072) (lf 128104447402149) (lf 128104447402149)) (node (lf 8486466157489704943750) (lf 9372080998813587701818) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257863) (lf 9002704737087451774984) (lf 15638257863) (lf 15638257863)) (node (lf 3350935) (lf 9224317877447106904090) (lf 3350935) (lf 3350935)))) (node (node (node (lf 112161730035853) (lf 3506553) (lf 1126008766681628722) (lf 112161730035853)) (node (lf 16174686353) (lf 7527028273677414498334) (lf 16174686353) (lf 16174686353)) (node (lf 1522266157846528083) (lf 945844441829752844) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1135043461982863540) (lf 9002749775282748817420) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1252030385236410391) (lf 7379409277394614468624) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 67624193450035) (lf 9371756729744811786280) (lf 67624193450035) (lf 67624193450035)) (node (lf 8120901717) (lf 1157532867380150308) (lf 8120901717) (lf 8120901717)) (node (lf 1144052860663316666) (lf 9224119712466432475150) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 999903581619609754) (lf 7895981166252251250712) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 96718788214909369626001440) (lf 9150485879449511854132) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604055) (lf 1126027458379579425) (lf 8523604055) (lf 8523604055)) (node (lf 3195163) (lf 1044943972181000214) (lf 3195163) (lf 3195163))) (node (node (lf 8560118009301034123400) (lf 7822131141761518780444) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128106595147913) (lf 9372062995410194464846) (lf 128106595147913) (lf 128106595147913)) (node (lf 1621361843598065704) (lf 8560036922513145774088) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3408201) (lf 891802890870865956) (lf 3408201) (lf 3408201)))))) (node (node (node (node (node (lf 13020315782) (lf 3195211) (lf 1125990074983792676) (lf 13020315782)) (node (lf 1425580) (lf 9297870667660967264284) (lf 1425580) (lf 1425580)) (node (lf 128106595131529) (lf 9372062998708729348180) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835670185) (lf 891787497708077064) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 43433863553039) (lf 3342715) (lf 1126027458379579442) (lf 43433863553039)) (node (lf 168229171806259) (lf 9150341752166807830558) (lf 168229171806259) (lf 168229171806259)) (node (lf 133605092925651) (lf 1157559254048997388) (lf 133605092925651) (lf 133605092925651)) (node (lf 69827109511255) (lf 7305658327697637818380) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10330428900450345598984) (lf 7895963147455695224848) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12685107355) (lf 8043600163634562908200) (lf 12685107355) (lf 12685107355)) (node (lf 14564384981) (lf 1157540563961659428) (lf 14564384981) (lf 14564384981)) (node (lf 14020102025499227619420) (lf 1098956382189010958) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 270365) (lf 7527055291976643887128) (lf 270365) (lf 270365)) (node (lf 2105535) (lf 9372080995515052818484) (lf 2105535) (lf 2105535)) (node (lf 14967070935) (lf 5239505895649074839560) (lf 14967070935) (lf 14967070935)) (node (lf 3375389) (lf 1108000964973576214) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1677860873) (lf 3391829) (lf 9003056033251550101540) (lf 1677860873)) (node (lf 97318390243469) (lf 8043555121041219354652) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249052440094493409292) (lf 141302814277665) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16175128783) (lf 8560235080896750436360) (lf 16175128783) (lf 16175128783))) (node (node (lf 927837190414786694) (lf 878297595049787416) (lf 9224471022924181962820) (lf 927837190414786694)) (node (lf 1098981675520925860) (lf 7379535385880762466334) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 119311307530437) (lf 1157540562485264398) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204310421687) (lf 9076680866765797359628) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1270064576834289691) (lf 6198808653873847435288) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 8389107741) (lf 9150485872852442087464) (lf 8389107741) (lf 8389107741)) (node (lf 8255135827) (lf 1098969579348983846) (lf 8255135827) (lf 8255135827)) (node (lf 17114783967) (lf 9224416950041839468558) (lf 17114783967) (lf 17114783967))) (node (node (lf 1368103) (lf 7822239225953552613400) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 8043744286519220420662) (lf 46734412161093) (lf 46734412161093)) (node (lf 729169) (lf 6124958618387998687240) (lf 729169) (lf 729169)) (node (lf 3309863) (lf 7305658335394219212826) (lf 3309863) (lf 3309863)))) (node (node (node (lf 92919001391241) (lf 3260771) (lf 9002893904764476096550) (lf 92919001391241)) (node (lf 11879702671) (lf 8855274910680699322396) (lf 11879702671) (lf 11879702671)) (node (lf 14027448519) (lf 891801246032773128) (lf 14027448519) (lf 14027448519)) (node (lf 13577380161131920359472) (lf 8559928838321111941132) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 97316510998665) (lf 981891931754414110) (lf 9224471030620763357266) (lf 97316510998665)) (node (lf 135252279746726) (lf 9371846796239801221150) (lf 135252279746726) (lf 135252279746726)) (node (lf 52232641470487) (lf 115459526115350) (lf 52232641470487) (lf 52232641470487)) (node (lf 136905775554793) (lf 78068681195534) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 33537051025421) (lf 7526983234382605828120) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228309039) (lf 9372080988917983051816) (lf 4228309039) (lf 4228309039)) (node (lf 1810525) (lf 141304022384690) (lf 1810525) (lf 1810525)) (node (lf 3416479) (lf 882795691481792534) (lf 3416479) (lf 3416479))) (node (node (lf 1035927981531652230) (lf 9150485864056349065240) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 118211393167559) (lf 9371846811632964010042) (lf 118211393167559) (lf 118211393167559)) (node (lf 1777825) (lf 1044909887320145928) (lf 1777825) (lf 1777825)) (node (lf 3195187) (lf 9002893898167406329882) (lf 3195187) (lf 3195187)))) (node (node (node (lf 3020136461) (lf 3277173) (lf 9224480013630762303526) (lf 3020136461)) (node (lf 3288670225) (lf 9298140883638609985564) (lf 3288670225) (lf 3288670225)) (node (lf 14027448525) (lf 693631317086257164) (lf 14027448525) (lf 14027448525)) (node (lf 68727329169461) (lf 7748326142271943819276) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14295670937) (lf 5829855753602429288464) (lf 14295670937) (lf 14295670937)) (node (lf 16711622839) (lf 7379481348182792060968) (lf 16711622839) (lf 16711622839)) (node (lf 999917878962176198) (lf 1157540563290570778) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 13946297033705294348346) (lf 8560027918612425900046) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 34636696870927) (lf 7600815246673852039192) (lf 34636696870927) (lf 34636696870927)) (node (lf 9371806279240076607646) (lf 8043681231726390607918) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16980353237) (lf 1157560357452955718) (lf 16980353237) (lf 16980353237)) (node (lf 3211543) (lf 115454224252950) (lf 3211543) (lf 3211543))) (node (node (lf 128104447402121) (lf 9372062965723380514840) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259986953) (lf 9150548940839411433544) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781959) (lf 7231862342004387381256) (lf 16577781959) (lf 16577781959)) (node (lf 3506497) (lf 9224470999834437779482) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 303117) (lf 3342667) (lf 9002893903664964468772) (lf 303117)) (node (lf 11068316686594672459788) (lf 6641584557038233780252) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8560262138234951729288) (lf 9372062999808240975958) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1117020816129196200) (lf 1107960283043086344) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1216014783430770703) (lf 3441021) (lf 8560181070686570725444) (lf 1216014783430770703)) (node (lf 33538661834789) (lf 8043555122140730982430) (lf 33538661834789) (lf 33538661834789)) (node (lf 8929206034056162730178) (lf 88520215674894) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1684415537923154006) (lf 9076545758776975998988) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 12416393353) (lf 7896026197850478526480) (lf 12416393353) (lf 12416393353)) (node (lf 16845856923) (lf 7379535391378320605224) (lf 16845856923) (lf 16845856923)) (node (lf 14564368585) (lf 1157560355171254308) (lf 14564368585) (lf 14564368585)) (node (lf 14020102025498824769596) (lf 7748515294555805351950) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1319069) (lf 8043564126041450856472) (lf 1319069) (lf 1319069)) (node (lf 2105533) (lf 9371783759039157452854) (lf 2105533) (lf 2105533)) (node (lf 14967038159) (lf 6124949611188743929864) (lf 14967038159) (lf 14967038159)) (node (lf 3490077) (lf 1126035154961088534) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4899151881) (lf 3359067) (lf 9224471005331995918372) (lf 4899151881)) (node (lf 12684992677) (lf 6862999529118679597084) (lf 12684992677) (lf 12684992677)) (node (lf 14832738501) (lf 725156514947497992) (lf 14832738501) (lf 14832738501)) (node (lf 16174932143) (lf 9076842994153359736840) (lf 16174932143) (lf 16174932143))) (node (node (lf 9346855575561) (lf 927848735823216664) (lf 9076743949046417866822) (lf 9346855575561)) (node (lf 34638307680279) (lf 8043618172535514284062) (lf 34638307680279) (lf 34638307680279)) (node (lf 134704470319301) (lf 1157560353694859278) (lf 134704470319301) (lf 134704470319301)) (node (lf 9372063017957968363702) (lf 9002902897670079692812) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 102814874558611) (lf 7379400274593406222360) (lf 102814874558611) (lf 102814874558611)) (node (lf 16980091067) (lf 8855364989270316662824) (lf 16980091067) (lf 16980091067)) (node (lf 104576584825608357357961242) (lf 1125991177113255974) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056895) (lf 738675003700232214) (lf 1056895) (lf 1056895))) (node (node (lf 161631833489447) (lf 9297978751853001097240) (lf 161631833489447) (lf 161631833489447)) (node (lf 1459212463857270853) (lf 9371909859828724056118) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 106390194915959185433296928) (lf 7748272096877392019464) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3457321) (lf 9076545766473557393434) (lf 3457321) (lf 3457321)))) (node (node (node (lf 756688309946753158) (lf 3211625) (lf 8560181054193896308774) (lf 756688309946753158)) (node (lf 12819226767) (lf 7896107269240841109532) (lf 12819226767) (lf 12819226767)) (node (lf 14966972559) (lf 1044923633363648520) (lf 14966972559) (lf 14966972559)) (node (lf 16175145169) (lf 76969169567756) (lf 16175145169) (lf 16175145169))) (node (node (lf 7674638256168252833928) (lf 900827139535339566) (lf 9224480056511715786868) (lf 7674638256168252833928)) (node (lf 3825655861) (lf 8043744273325080887326) (lf 3825655861) (lf 3825655861)) (node (lf 65427317907479) (lf 134151224066070) (lf 65427317907479) (lf 65427317907479)) (node (lf 136905641107641) (lf 1098956382188781582) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10478164998020239958042) (lf 8043492068447412797464) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8523341871) (lf 7896107278036934131756) (lf 8523341871) (lf 8523341871)) (node (lf 6241869853) (lf 945863684692525124) (lf 6241869853) (lf 6241869853)) (node (lf 3514795) (lf 1098968476816801814) (lf 3514795) (lf 3514795))) (node (node (lf 57727112241189) (lf 7822347312344609701912) (lf 57727112241189) (lf 57727112241189)) (node (lf 118210990497927) (lf 8855419042361449857082) (lf 118210990497927) (lf 118210990497927)) (node (lf 2900074) (lf 6051225685288554807304) (lf 2900074) (lf 2900074)) (node (lf 3326259) (lf 8560181047596826542106) (lf 3326259) (lf 3326259)))) (node (node (node (lf 112710479126669) (lf 3309943) (lf 1098986069003108402) (lf 112710479126669)) (node (lf 11879702697) (lf 9372080982320913285148) (lf 11879702697) (lf 11879702697)) (node (lf 14027432137) (lf 1157515273583230988) (lf 14027432137) (lf 14027432137)) (node (lf 139104664576213) (lf 9224065668171392303116) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 116560313385106) (lf 6715317483540607893520) (lf 116560313385106) (lf 116560313385106)) (node (lf 12416524441) (lf 6715425583125804515368) (lf 12416524441) (lf 12416524441)) (node (lf 1108007568553951430) (lf 1157560354500165658) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139105067229371) (lf 747675606824828942) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 52228882882575) (lf 8855193843688383250456) (lf 52228882882575) (lf 52228882882575)) (node (lf 499769) (lf 9372080992216517935150) (lf 499769) (lf 499769)) (node (lf 16980353181) (lf 1108000967859552338) (lf 16980353181) (lf 16980353181)) (node (lf 3326231) (lf 891820483057057814) (lf 3326231) (lf 3326231))) (node (node (lf 128105521160357) (lf 6420178592157042720796) (lf 128105521160357) (lf 128105521160357)) (node (lf 99135754527527676485861384) (lf 9372062992111659581512) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642313) (lf 9002749773083725561864) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293509) (lf 7305658340891777351716) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 9597689991) (lf 3490125) (lf 8560181053094384680996) (lf 9597689991)) (node (lf 11879686285) (lf 7600815248872875294748) (lf 11879686285) (lf 11879686285)) (node (lf 7181393997) (lf 9298276025712291807322) (lf 7181393997) (lf 7181393997)) (node (lf 16980517037) (lf 8560172030501967134728) (lf 16980517037) (lf 16980517037))) (node (node (lf 96217938927759) (lf 3359103) (lf 8560235113882099269700) (lf 96217938927759)) (node (lf 11363716799950966136882) (lf 7379508364282998194206) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8929206034056095482002) (lf 747686058359308302) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 140204444672243) (lf 945832893065084940) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1269787) (lf 9371846788543219826704) (lf 1269787) (lf 1269787)) (node (lf 4094124077) (lf 8043618178033072422952) (lf 4094124077) (lf 4094124077)) (node (lf 14564270233) (lf 91270270042150) (lf 14564270233) (lf 14564270233)) (node (lf 2089087) (lf 9224254820455253835790) (lf 2089087) (lf 2089087))) (node (node (lf 29140078370853) (lf 6715425574329711493144) (lf 29140078370853) (lf 29140078370853)) (node (lf 1450145) (lf 8043681236124437119030) (lf 1450145) (lf 1450145)) (node (lf 14966972575) (lf 7748263089678137262088) (lf 14966972575) (lf 14966972575)) (node (lf 3178789) (lf 7305649328194964455450) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40134926016521) (lf 3440993) (lf 945847186716246054) (lf 40134926016521)) (node (lf 11142112670088899641358) (lf 7527091322972686172188) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 990906280989720716) (lf 738678858701897736) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 17114456239) (lf 9224479997138087886856) (lf 17114456239) (lf 17114456239))) (node (node (lf 44531361882121) (lf 878304192388087836) (lf 9224416980828165046342) (lf 44531361882121)) (node (lf 65425170161687) (lf 9371783745845017919518) (lf 65425170161687) (lf 65425170161687)) (node (lf 16443449557) (lf 141298384551958) (lf 16443449557) (lf 16443449557)) (node (lf 9372058511608756486326) (lf 9002956940865608237068) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 120409073901723) (lf 9371648634557661675544) (lf 120409073901723) (lf 120409073901723)) (node (lf 12684992669) (lf 9150548923247225389096) (lf 12684992669) (lf 12684992669)) (node (lf 138003676356763) (lf 141300532297778) (lf 138003676356763) (lf 138003676356763)) (node (lf 2105599) (lf 891797393312530454) (lf 2105599) (lf 2105599))) (node (node (lf 127005338443943) (lf 7896044216647034552344) (lf 127005338443943) (lf 127005338443943)) (node (lf 116561655931074) (lf 9372026953419035902006) (lf 116561655931074) (lf 116561655931074)) (node (lf 2105567) (lf 9224011622776840503304) (lf 2105567) (lf 2105567)) (node (lf 3440941) (lf 945840589646479386) (lf 3440941) (lf 3440941)))) (node (node (node (lf 900812294652559497) (lf 3375473) (lf 9002956955159259398182) (lf 900812294652559497)) (node (lf 12819226791) (lf 8043699236229295472668) (lf 12819226791) (lf 12819226791)) (node (lf 7583965263) (lf 1107974028146950152) (lf 7583965263) (lf 7583965263)) (node (lf 16846348531) (lf 1044912086343401484) (lf 16846348531) (lf 16846348531))) (node (node (lf 10537345171) (lf 981891933633462330) (lf 10537345171) (lf 10537345171)) (node (lf 3825639449) (lf 9371927861033094037534) (lf 3825639449) (lf 3825639449)) (node (lf 119311441748167) (lf 137449758998550) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854496202495295672) (lf 6125012664882062114830) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14832345243) (lf 9371657641756916432920) (lf 14832345243) (lf 14832345243)) (node (lf 12819325087) (lf 9372080991117006307372) (lf 12819325087) (lf 12819325087)) (node (lf 8389369933) (lf 1107993269130674244) (lf 8389369933) (lf 8389369933)) (node (lf 3244303) (lf 891803990382395414) (lf 3244303) (lf 3244303))) (node (node (lf 97318121824421) (lf 9298086838244058185752) (lf 97318121824421) (lf 97318121824421)) (node (lf 8486466157489772093634) (lf 9298239979323086733370) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16242229442) (lf 7305604282303086018568) (lf 16242229442) (lf 16242229442)) (node (lf 3506487) (lf 8560235090792355086362) (lf 3506487) (lf 3506487)))) (node (node (node (lf 112160656195725) (lf 3424633) (lf 1044943972181000242) (lf 112160656195725)) (node (lf 16174686381) (lf 6715371534432717832222) (lf 16174686381) (lf 16174686381)) (node (lf 16174948497) (lf 882794047046451212) (lf 16174948497) (lf 16174948497)) (node (lf 136905641074869) (lf 7305649320498383061004) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 47830836387863) (lf 8043483056850111528976) (lf 47830836387863) (lf 47830836387863)) (node (lf 33539064487963) (lf 7896017203845363302440) (lf 33539064487963) (lf 33539064487963)) (node (lf 8120901719) (lf 882795691481792545) (lf 8120901719) (lf 8120901719)) (node (lf 138005018534075) (lf 8560036925811680657422) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 122608365592731) (lf 6420241640352802766872) (lf 122608365592731) (lf 122608365592731)) (node (lf 466993) (lf 7822320306140008218676) (lf 466993) (lf 466993)) (node (lf 8523604059) (lf 1157559260223012968) (lf 8523604059) (lf 8523604059)) (node (lf 3473689) (lf 1107993268392067094) (lf 3473689) (lf 3473689))) (node (node (lf 8560118009301034123428) (lf 7379409283991684235292) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 110514274869385) (lf 9372081008709192351820) (lf 110514274869385) (lf 110514274869385)) (node (lf 1621361844068098120) (lf 7231871349203642138632) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3260743) (lf 9076545771971115532324) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 13355835527) (lf 3227987) (lf 8560235096289913225252) (lf 13355835527)) (node (lf 1417381) (lf 9297915703657241051164) (lf 1417381) (lf 1417381)) (node (lf 181426532859980) (lf 9372063014101892137072) (lf 181426532859980) (lf 181426532859980)) (node (lf 16913399980) (lf 7748524298456525225992) (lf 16913399980) (lf 16913399980))) (node (node (lf 113810124955783) (lf 3473791) (lf 9003056050843736145988) (lf 113810124955783)) (node (lf 16443187381) (lf 7896026205547059920926) (lf 16443187381) (lf 16443187381)) (node (lf 12544200349672429731908) (lf 882783600947789838) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 140204444672215) (lf 7305793435686459179020) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 50031738740763) (lf 9372026932528314974224) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094074909) (lf 9371783751342576058408) (lf 4094074909) (lf 4094074909)) (node (lf 67626206978075) (lf 1157533967026012198) (lf 67626206978075) (lf 67626206978075)) (node (lf 17114816759) (lf 8560235084195285319694) (lf 17114816759) (lf 17114816759))) (node (node (lf 98967590600869) (lf 6863008534118911098904) (lf 98967590600869) (lf 98967590600869)) (node (lf 1614019) (lf 7896134305132256542774) (lf 1614019) (lf 1614019)) (node (lf 778321) (lf 9224002615577585745928) (lf 778321) (lf 778321)) (node (lf 3162407) (lf 9076536759274302636058) (lf 3162407) (lf 3162407)))) (node (node (node (lf 110510650499207) (lf 3539297) (lf 1125991174495420454) (lf 110510650499207)) (node (lf 11879702695) (lf 7379535384781250838556) (lf 11879702695) (lf 11879702695)) (node (lf 6375989319) (lf 882780298318979080) (lf 6375989319) (lf 6375989319)) (node (lf 139654084542638) (lf 639588116256112652) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 79724190736521) (lf 878300893987373086) (lf 9003056058540317540434) (lf 79724190736521)) (node (lf 135802505322663) (lf 7896107270340352737310) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002018649834406084) (lf 107762944606230) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 113643749955258445950943288) (lf 9224470992137856385036) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 981886983952629915) (lf 6641539518842936737816) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228341815) (lf 9298239969427482083368) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029675162) (lf 141303619682354) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3219847) (lf 1107970178647539734) (lf 3219847) (lf 3219847))) (node (node (lf 127005875364007) (lf 7822320290746845429784) (lf 127005875364007) (lf 127005875364007)) (node (lf 1468220762757857351) (lf 7896107285733515526202) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2105565) (lf 74770146312200) (lf 2105565) (lf 2105565)) (node (lf 3359023) (lf 1125984577425653786) (lf 3359023) (lf 3359023)))) (node (node (node (lf 5167521805) (lf 3482023) (lf 9076843010646034153510) (lf 5167521805)) (node (lf 3288719377) (lf 8043744272225569259548) (lf 3288719377) (lf 3288719377)) (node (lf 5436448785) (lf 725157614727577612) (lf 5436448785) (lf 5436448785)) (node (lf 2007157) (lf 6125012663782550487052) (lf 2007157) (lf 2007157))) (node (node (lf 14295474323) (lf 1135026965952036954) (lf 14295474323) (lf 14295474323)) (node (lf 8120639513) (lf 7379472340983537303592) (lf 8120639513) (lf 8120639513)) (node (lf 135804653068499) (lf 882794047985975322) (lf 135804653068499) (lf 135804653068499)) (node (lf 68727731871803) (lf 738668407570071566) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1302559) (lf 6715371531134182948888) (lf 1302559) (lf 1302559)) (node (lf 17114325175) (lf 7527172397661583638574) (lf 17114325175) (lf 17114325175)) (node (lf 14832853197) (lf 1157552660871446598) (lf 14832853197) (lf 14832853197)) (node (lf 3440913) (lf 1107976775717404694) (lf 3440913) (lf 3440913))) (node (node (lf 97318121824393) (lf 8043744270026546003992) (lf 97318121824393) (lf 97318121824393)) (node (lf 1646665) (lf 8855365006862502707272) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 9076491713382424199176) (lf 15638257831) (lf 15638257831)) (node (lf 3375425) (lf 9003056027753991962650) (lf 3375425) (lf 3375425)))) (node (node (node (lf 918828892453732493) (lf 3187075) (lf 1044950569250865202) (lf 918828892453732493)) (node (lf 32439284441139) (lf 7600815249972386922526) (lf 32439284441139) (lf 32439284441139)) (node (lf 185823237144659) (lf 1157540562351046668) (lf 185823237144659) (lf 185823237144659)) (node (lf 1117027414004367540) (lf 9076536751577721241612) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 1252047977422454807) (lf 7526983229984559317008) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 67624193450011) (lf 7379517376979811090472) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973385241) (lf 891802896977936420) (lf 5973385241) (lf 5973385241)) (node (lf 1135045111048782010) (lf 882783596854001678) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 8191210140627843104910) (lf 6641611576436974796824) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564861) (lf 9371846808334429126708) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 1157562558757945448) (lf 6376054815) (lf 6376054815)) (node (lf 3244315) (lf 1098987168514752534) (lf 3244315) (lf 3244315))) (node (node (lf 8560118009301034107016) (lf 7895918118056491204636) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128107132035269) (lf 9372081009808703979598) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108608430249) (lf 9002758780282980319240) (lf 128108608430249) (lf 128108608430249)) (node (lf 3424585) (lf 945846087204618276) (lf 3424585) (lf 3424585)))))))
set_option maxRecDepth 524288 in
private def p38902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45ec27885130a2e146428680f1118629ec55f8abd1586155439991d515160c8c8e051d5833a471e1db8e74a38b05140b091c5236a24e44a291c712760c8c8bf838b239e0cd44aa855b23a705448e8c78d0e9a1ee410751cf834a39d40ff80f3239b0ec43028620a2ff0c8c4a2820f0f721d343c681510aaa15642ad894b128e25541d887391cea31dc8bf8e84a38f46d44a28145238624fc18f91c723920ce44aa87310ab605443c7874f11261c2c32f86670cc6252c4a9850f2397181c36b51c9a386471c139839d043e31aa8e3c93f0e721cec63c895512a603cc33184bd190d47160a291a31272471449d8323128a0514076850f041e1ee43a6878d02a215644a3846f076239d420981dd1d09471607591c384e60cc40ce8c6f98de31ac1ce51a3828a45ec8d184f10a26145c28c850d15162afc55e8ac30646155439991c182a21e243c587470e9620d441484c5093d169618f85a4a37f0d4c10551bd88de03cc28783b1081a104c8ddc5dd0bad46d68bd91b501b2145c18f8a96a3730ec425f51b7832245ec2e2839ca36b45ec06c80db0a2e146454b8abd15860b642aa86652367054414c878b10f21f4a8d8c6570bad46be32985d6a33f045c040818d02f2045c8cc811d233d46b60ce91ab86620a9a8d4c939234f0ba407551a586320b3417582ef05ca29d453b85a584fe0cfc2d28294a34706448bd85c50a26145c0788a7b23430cc4139839ca33f0e14040817b06c216cc2c6859722f6263c04389d2a33b06340bc519b8a1e11bc1d88412a3330e14040817b06ae0d842d9859722f6465e4da80871305465653c82ef1285464e3c7837d0e9e1f9a8c8c97322fa2ca28c7c7230c7546360108006a3170a6c8c4c1d90345460e075918301e1461e549917d12791dae1cf876aa30b17ac0e35131a2621d9a8c1c51322f546062f281c0a2ff075c1ce517d8322145c08a517b832204528bcc441211945c64408806a2df174c2f485e722af008c003474382c2009c014800900161d0c8a9916f22ae3a6c73985e122e208d410f8206a2e300248ab87431d360034749839f001639cc2eb86591d2e14ac8b85177a2621e828bad12b103d45c60d687a10e7e1df409382f5043e08228b7d1530052009c0b08743001245c48b7800522ae00248b58e9aa2e7131c3fa517182c21d0c8ab8e9b0cae3a728b7d1530052009c0b08743034e02040068009004a455c74d8e93073e001c2eb85e7004545b6193915ea2d717842eb47a3811e1e8c263c86b0ead131626384c50b5d45a638f85e10d6d459e0698006a2cb22643ec474385721d0a8b1c5e707b90f5e1d083d68e3b1cbc2c0871ca2c31cbc38e515f8e62156c1be81510fc245764468788a2b71cd48acc64706fa217442f87e4a2af0ac43a1476b896212523a1c0fd0ed61d0c3d281aea2ab207c441c86b1105454e0a280ad22a3089403a514f873e0fd41eb514d843a01d240cc8991031452e88f81ac9087210c2e751498bce1aca2d2c7d10fa61d1c3a587e10f160df42d28150a28f06a407e91458f4a450e42a876a963717241cd839900e2032a58cc73d0e762c6c58785ef1631444e32c91129ab335641e047f990621fe28a0c15f024d44fe87183c08e8b1d143d4513d8f5244ee1e2912d8e8a1fea404c1a71012195c2f09112a2231cfc3f9c7f307891d56440875490131cf439c8737101244ea885d10f0361202639e87390e6e202489650fd8566442c8804d598ff220c43d34cc58bb2182262cc4cd1989202628d8439227a069c1c3839505861cf439c87370b9216fc2db853d0746196c37d82f50bae178c2ec845118b2359c88087c90e82202487e4c598b7e16dc29e851b0e7a1ce489f8d7b18b20f043f9873f100e43f262cc3a307be0f8c1f38d5918b2005c88883b6a27f440415987c70e7e1e843f981af078a0f042688ccd176b1cf439d85f30bea2ed289ecd430e7a1ce439b913d1a760e8c32d86f90df6146c2eb85e3227e448c31f513f9a6e10e489f88070e7e1fcc1e284d1197544fe39e873921fb43f420d513da25e11e42df85b70a7944ee31c863f0ba2448c37d5139899244de1e29135890644ce3f9913191022072897c73d0e721cdc896c6fd0df21744891863aa25721ac4045129843a06923cec7450f39448639e87392241449e15984c92239449688d8480904720c441148478b9e1204423882190aa2082891c2010c3d448610f861ea23f173c3d088811085447624182872237208c41887cca23322043e35117839e06ba88ac2b321df173c8778286a2271cec39b8395070e0b0435751118912001a887c7a10e7e1f1c143428185620a02886c73d0e7617242e285dd081a1842885c1b1221343543e34281a20a0a02883c283220b1f1c39f87a1035d440e1588cd4a2030acc14350ff908e173a87bc0d321ed1e5e43f8796a1fb108c30e50fba1f243bc2e750f985260a1287bc4b101e1435e86b8808a1eb1cf439c861ca1e71cec39c90f1896619ea877c8470f9721543e550ed807e0332875c0bf002e029a86cd0d908412036418880ca1d3436420f50e7803e001a86cd0d9101143961e290e3a1b6201a402c8050fdb21fc3f650e18e761cdc27086aca1bf005c00350dd9086436e44087f2a1b31d04422c8450b9d435e4358844a1ab22043d050d38e7a1cdc126863aa1a30e641ca81b303ed) (ReplayFast.packedGroup 6 0x940058009001a062c05980b1005200ac08b840f151605e449f89451272249413d831307160cdc19d8159127625548eb894723d20ec44a581a50cce07fc73e86070d0547a60d28e74a3cf13c428485150a1e25344a9894b05b219942a98c6ca3af155c40bc213084e1eec41e881684f7062c058802702c2103c012800b0012003405980290056045c5458179127e475c492818f128a24e41ce827304f609bc49d8951230e0c7439a8087129247948ed815d0a8e15a42b7894b12aa199c109870f0f72217c44851db831e056c8ed51e58e6a0c74004800b0ae216242ca858f129e255c4a6834f23c603f43b3873f0efa0484370820f0e3647743d951e3859e1a348f0c37d22c2477e3ef91dd9132225a8edc469127e173427885090a2a143c4a6895301de252c16c80d30cca31b42a4853d129d475e005872d0e6e1ce439d895712aa254c190866305b20a643e887470fc20df41a2834b024203f43be91d591021d9a8e9c72d0e6e1ce439d895712aa254c1a791cd86420b648ccc66322bd05e6012800b001200340c580b3016200a4013802b022e05842078a8b010206340bc817b06ae0d741b0836523320cf41bf85b10b6616d42cb892902ba467c8d2872f1d4a24c48e791cd12b6021c4b351cf930a021c4de51cd81d20e0c01291c103ea07fc2ff81c70006008420683b900e6080a8e4c6890d1a27828e2c529204947060ce82029d4b0c54167827f06fa3a9414a51a9911a1f428d2c995010e27628cfc981010e26928bfc39f000e2ae4562c1fd0042104255cc1dd073e0fd48ab493192fe021c4cd49299252021c4984a8b810206448bd84f10b6616ec2e285130a2e1464286817b14f62afc55e8ac313ee1ccc0718a970cca0b643a18c6d0aa2154c55c8ac506760e740ae833d00e62a2c18e915f85320df4752c7d1111a1f82636c733094a209c3a3883510ea16bc26786c08e8709cc545831d05321f4c3a587b7041d103e0b08117004e00a4058818b010200240058ea50db2103c1668381071246743a1893905d20b8c49f89410b4a0c448ca48c3840224ea3a1c38907020bbc8d2831114f11af61008a70881f3a943a181610056009c01480b10166062c056800d0012002c012919f0d7a24e446189450db20034004800b004a457c1bf838322fe103c6368e7503fe46a42f686071296254c8e091a38cbe0a9a207d17f0db205140ce893b23a603b428791a91d263a1418081dd1286103c1a98355230b00848c2517f8db2051408b80eb01e64754069850f235239d475081dd0a56104c4a785b50b7a14fa8afc00d0012002c8bf915f06520a844a183011ce5457e8e1915ea2ff05140068009001603ac07980d3093245fc8d18e731cf20c0429591bd890221ae093881f0eff21ac3bf51a3843606928bfc1452392457e8bf893a91870094013919f02c200ac0058009001a02b40c580b300523a9435e8945127202c44618383067a05148af91a303ea07fc2f686050c0e25444a98735237a03844a591c100ea197c8d651c189fa1554252882710521d1c3a588750f161b141b78150a37b228c36c814501da143c8d48077000e11bc010840ca3530e1c1bf84b9097a473438a832712a9457e4518145127e03ac079831f01a6143c8e68077237a11bc2b28413097e181c337895312aa0b648af48c3804a009c8cf802b128a00a449c8145015a003400588c3234605148d4833100e946a636c8145235209cc03a51a99146051408b8cfd238203b41dc80d308620c448d44cfd99fa33e41ce51c1828a46d61d88076a353150c4a1811d129d468e0a2914c9187009c0158945005224e4056800d00164534079807500ee09cc1d88cfd19f23fec1ce83010656250a35ec6d9028a45ec8da84f10b76171428985170a3214348d180f1118629ec55f8abd15860dfc1c191c10aaa1ccc8a981ff0bda0edc8d4865f094a209c3a3883510ea16bc26786bca3531c5480786611589454e0ce80749d4b1d0c0a28161022e00ac0138029016202cc0c58081001a002400591531d4a0e048ce91a9238a24e44a282e9127e0c7c8ea81d9239e39d28eac93f063e051474291cfa39a03ca8e2c00105d60bbc17291a514f229dc8e7819f1ce239cc8e281c4a35305148d4814505d60bbc17291a514f229ec53b8a75063e03c48e7819f14e239d41d891d714f9473e0d18e71040239cc0e091c5856a17a473f4ea5a2a61d0c0a281610056009c01480b10166062c0068009001600948cf91c507063a948da8939128a475449d91cf23a70c8c070894b0aaa474a8ead1d5033a3a048ed8e70a3ab05848da91d51289476e18682490415475649f831f000a051406980f30a1e47347548e851cea077420784130bd616f42eb8653097d47361d889470ab205443c6874d102a109a752c02500160024006818b016602c4014802700561d0c8a9919f238a0e1c1c1837f02c2470449c894523aa051407580ed1d4a39d425e82a69d4b143c49d88a3054a47340ee86d712a64764752840f08263a8c01085eb0b7a11a435d84bf07ba138475351d986460ec44a391d78ab2474a8e6ce85239a07f28eac027004a467c0b0802900160024006818b016600ac8a991c1127205148ea819d1cea03b425e91aca3ab0094013919f02c2002c004800d031602cc014802b22a647040a280eaa2e345c43b351c1828a)) (q (ReplayFast.packedGroup 6 0x52c50c8a0f1422287427b81bb0cc6197c50f830f0e2922e600587890f161d1c3a587e10fa60df445c8295055e03f414391190ecd22e657e834b15dd205e40b8a0f063a08045054817863e2be457d8af70a9e13dc3dcc14d0f6716bc3c4888d10690ade0c582b70f660c7c0a587890f161d1c3a587e10fa60df414a82af161a0d3c57247b3942e021c50642b795c6021c5794179831a45ec27885b30a26145c28c850d02f60604068833d06ae0d741b08365056e04b407187b30f6a05e4397873317dd05e63dc854902f22de47528b948f732dec7528b968f6b2f8c5bb8b930e663a923d9cbc30e662ef45df8bc10efb15240bc42b7867a0adc5878b2715fe285418c873305a6103e8c9814a856f03c41c1833d056e22e451a8a55149e294c51f868b0e5e0b4c207819d14460c5c107c37d041e1f84378c88d0f69103e0fa81ff0bbe0edc35a9010856f0e0c19e82b702961e243c5878d0e8e1d2c3a687e1106a20a43dc840f033a1bc42aa849f041e2d3c5a8873309891bc61078b4c881f07d40ff85df038e1ad40018021076e40248088cfb09a20df45f382d317290ade1bf836f06320c8c5de8bbf17862d242aa8c6d033a468a11cc5470ac615a44a7894b02f315cc8fe4121831602cc0588029004e00ac0b0840f02f2020408b8381233a08e449c82f112a6002c174893f05c62504399837502421df439f876701fe13dc2609195128a228c492839507260e2416680ad056e06ec32f86650cc6252c4aa85690a1e037c38a815d0dde1bc424b84bf044a0ec403c4375867e3a9215bc18b016602c401480270056058420781790102045c1c0919d047224e4178895305d224fc4a2892507120b340068025063a0c5449d91950242128c3be89470e7e1d9c07f84f704f6252c332855118d909ee45180810a1e037c0038201127a021c4a48469079647ac0f2841084730e241668117001a002c17582ef05ca0bcc4f58a7714ea2a1c0728a810cca13f40dd831d062a29c409084a30efa29f439f85510ece31b407f41bb8e660a643e887470fc221d41be82b70d8105e60dd827b07060dfc0b08027004a002c004800d031602cc05880290056045c2078a8b02f224940c7893901d2252c8f2893b0472251c40b832506ea25542b7815c86eb02b411c80250016002400680270056062c05980b10052045c0b0840f151605e4492893904f60dfc1c181bb23ca01e211cc161004e00940058009001a062c05980b1005200ac08b840f151605e4492893904f60dfc1c181bb23ca24ec06e833d128a228c040800706ea456c4a491eb034e06d48c3820f0f661d4c3df8238a2b70e0c19e89450316021c8c3835b036a25040fe85ed0c0a181c4a8895305a6456a1bac02500160024006818b016602c401480270056045c0b0840f151605e445189250376037413d837f000e24e41c191e5127603a44a5894501020dd418b894302420d641aa877d12ae461c39f80870ece252407f83cb0afa47cc2c4894f0a9247f28f9c46f08a1479607480dd02c225144518117033a07d40ff85ff09460ee40038021036a40248c38087129211a42068509129a132c26885d72016196480844a3831e15b4039815c837700940058009001a062c05980b10052009c015811702c2103c5458179128a09ec49f91ef230e021c4a4838707060dfc492818f127206ec49d831d094625448f291db02ba15a42b6894b102e251a251c605034a07fa0ddc27b06fe0584013802500160024006818b016602c4014802b022e103c5458179124a063c0dd894b23ee05742a385630ada15bc4a7894712aa47cc398866723ea1b7c385888f0e9620a429484a2a3ef05840138179004a002c004800d031602cc05880290056045c2078a8b0376252c4a2827b23de461c043894908d20e1c492818f02b601cc4a3855123e647d417a91f712ae0d9c39782a901fa1d9c39f877d024615dc8fe894d0a12163c2e651fd89e611ec2d7849f23f720d48fcc88d104d47de2348387067a0d7c2ca89410b9a3a9428a873312a547d619e894302420d4c1ac877d1282255c39f82cf0e5e1d9c1be80ff0fce13cc2be883b8e9e20ec2d751ef86aa47bc4a151f38aa209ec19e8179004a002c004800d031602cc0588029004e00ac08b8161081e2a2c1ba8315128604841a983590efa25044ab873f0ece03fc279857d0d1a47c62d788330ea6225c8b041bb84f60e1c0b08027004a002c004800d031602cc05880290056045c2078a8b02f224940c789451272228c04085690a1e037c00381bb05ea47bc8c38087129211a48f585cd037216541b351ef867a0d6c1b1894112ae1ede3978ea4837700940058009001a062c05980b10052009c015811702c2103c5458179128a143c13d89390102250c090835306b20d543be894112ae461c39f80870ece252407f8469079647ac260868d082210340dd860703ba12c435a901b0996408a13dc161004e00940058009001a062c05980b1005200ac08b840f151605e4492827b1272228c074894b23d224ec10987b6902f154440b41e188d2001c1e591eb03c210448f6c5b308a147ae1e580228f6f009c0148939124a0ccc0c7839d04de002c004800d114603a48f4820684271ce439d895512a6154c192866109fa1294109882910f21eda8f4c33304e6470c0ce8073077233f213dc161004e) (q (ReplayFast.packedGroup 6 0x16cc0c88129024200ac01480ad01020034004800b07a2034407891a100ea26cc137882f02760bd414089bb87421142140c00d0012002c8e38289001a00240eb83b71d260a0474249b3a2f6144c06880f1136646da1e8d17b0a2e144c2e28191015a0f42408c0ad137620441ac89c301a204ea4e1d17b0a2e144c1ae917b0a2e144c40bc17923060ab400283b70462398a0bcd15302f120468bd85130b8a064440880d101e2468431b820687a3205c1e849bba2f6145c28980ad105e09bc1b191b71022034407889b3865204ea417c82f010e0214549482f9576020c5b0435d9f2a0e7c1ae48119022205e8bd85170a26001406c82ad04e646dc1ae822d076e398a408d17b0a2e144c2e2819107a303c48d0807502f10d761db8f94855b01d40d28e5c82f3398c0bbc39f076d04a6090802b004e00a405880b3031602040068009001600940c6817902ee0b341c0919d030215c42c685930b2e1664156812b02520d744ba896d12d6258439783450dc20f4417382e112e2257434383150a5f1c64262d1df06f90f464ba872f12d61df44b4895f06ea03a44ae435d8722062c04082e905c60bc45088a2306ba13141e88006898b16d42d9839f074210321e8c1b500460f4410486390c0a087c0fc435d831624c48cf8375232d0ab6040818d070206042cc85930b1a16c42b883950712062c156892712ea25b44b5872f0a9e1df40a689690f0e1e243a98747105e20d42d784c509ee14bc4b886d90db628644b942ad81020e048ce80d1234d05de0bc818d0056009c0148081004a205c1ae8361055a05dc4b188a512b6021c4b3859702f604a457a80072302008a0bbc2ad102e0d941ae8357070e0cf40bc818d0056009c05880b3031602040068009001605dc2cb817b025204b418189cb1366268450889c30e5e1b842bb81571022173427889bb138e1a241698719112e1d4c3ef887306fa1b0418b865f235a25e24ddc5110a1626fc3be89c0902315dc39784671376152c38d88970ea620442134b13833a07fa181c46915ea11420bbc2ad102e0d941b0835d06ae0e1c1c18179024200ac01380b103160204006800b004a467c8e791a5232e1cbc1ba8931060616cc2da859302ee29f48e486b101ba15867e4917f1f3d0c0e0138179102e0d84005818b01620d5c8cb835d233e0d948d2872f06ea24c401591cf004a0e0c1568387031a0204006800902f604a409683030a1214548e486b102a6470473f4303a34a467c04083030ac22bf4589846f0d121f62589c6b122de1abc2ea8659000e0f3c27347d981d2054c75385a5873e0ee22b0c1570b990c0e30391cb03fa1b5433b866d0bd2071c35b8003079e125427342ad902e0d941b0835d06ae0e1c19e8179031a04840158027005202c40c580090b4a258c493897512c2257c4ad872f0632021c0a589670f0e1e242cb84690ea61d1c3ec87e106fa0b4c15689710606145437086dd0b9a25b42b089728b4b205c1b2835d06ae0e1c1bf833d02f20634090802b004e02c40c58081001200942d28b491626165c58a817a96270d941b0835d06ae0e1c1c1833d16252d2649789cb13662684397831902961e1c3c487530e8e1f643f0837d05a60ab44e383030db21b8436e89c3139219d42b08714962b2c540688b48969b133415a89a89693143c0764b1588d2173406881410aba03b2589c18b233e473c8d2919712521cbc18c814b0f121d1c3f0837d05a62bf430381ff0a2a0a948e54afd93aa021c4c845a5902e0d841ae835702f2009c05880810012002c2d2859715f9284650889ca95fb0634529817a95f30fcc2284af587420f2c0034a5381a203aa50ec46908220f240e381fc8b4b062c8cf9197125224c416785a4902f05e40c6802b004e00a405880b303160204006800b004a46740c085b30b6a16dc2c685930b2e166450e81290256205c529897512da25ac397877d01d225a2529c333073a468413782028d6b0e8420846b18d62174435a48178316205c452895d12ea259c4b080070e5e021c1ba895b12be06f4160481794a61cbc51188171395294e0c58a53239e283c15b4a538316205c529826f1262465c1ba919f058a0b042f481b90d5a17540034a5382aa0e7240bc6072396104436a86510742179c35b881700420b0250ec081031a06042cc85930b1a16dc2d8857102f2048401380290166062c0068009143a294c493897512da25ac397854f0efa05344b487870f121d4c3a3882f106a16bc26284f70a5e25c436c86e10db619dc4b0897306521c52529c00b001202c4013812102f228745298081233a06340c0858d01a2050253ec6072396104436a866d14e3179c35b4a53810206340c085970b6e062c194839d04e609bc4948a35149f0c8c8e8814a946b25dc043897a943b02048ce80d11439288e397873313cd287e3a8883e943b05e40754a198ce61c52508c72f056d283e0d982c0902f181c20891630da90ade4d0899906ea26ca0bcc18d02be04840158029016202cc0c58081001a0024005802502f20b341c08389072a0bac17782e505e646740c085710b6216342c985970b32034440b82b70256039445c8a0b06ea2c1c582877d1605282e58a8b170efa2c4a45ccaf915ea1df457b42b78052205c15b8140902f1cbc3998b44856f0bd40908027005202c4059818b0012002c15b88171172) (ReplayFast.packedGroup 6 0x68c72e42ad872a0e4c15680770fa6068c7ca47d388d20ec421881a30f4203c42e68cdb01a616542c78f990d62282c45c8f9f1d4a133458242ad84020ab2157caf316621e1c50b429593d629d45438a77063e1ccc0a587890f161d1c3a587e10fa60df415782949023062c408808302da2b8c506878715d920464f58a75150e29dc539831f0e660d1c20747b982da1e1e18f8733081d144e043808512790f4603f82ef05d20484056800d0012002c0128a5301e60ab40a68077043e39720a6c50f08de0ec47ca81ef082501fe09481210056009c01480b303160024012807f029a258c53d8a1522f605bc27885130a322c8c59385550e661ee20a6c07f025204840138029031602b4040800d0012002c012917d1272020c0b6816f010a256c0a6896685030d541ce414da2fa249c49c8281029a0344076850f08d2229449c800715ea04f48f581bd081a16244af84b101f6139c4b5414d98ca31a472e8e6318ce068c0d087a1054209b44b6839d1cc2153c1b1835506b605344ba896112be1e1c37082b50ea6225c38c4281a2fa0f4414080d110210f46234835b12be03ec4b5858f078e1142140d17d124e0a044e289610632052c3c38753112e2864069807500ee09b41e883310862262429e896d0c5e18dc4b789750e6a1b8438d4a19a2fa20424e2c20100e92046076850f08d22bd403b830387621032140c0f3055a01dc13683b107a101fe09481210056009c058818b015a0024005828100fe0c0c4a2808302da261449780d114a620444e2837f070e0d8c1aa835b1691271652791c312f1204603a820102751cfe2c485cc86070a0403f81290e7e0094013802b01a2020409d813d06aa0c0c1aec35d12611e861cf8589035226ca39fc73f00fe0a04094802b004e02b4040800d0016009406880ed0f4220444e2813a9423161c2e649c5804a09bc00480d1001a0ca44e289bb873e09bc4dd8007036a07d2408c35d1262020440849c598ee31e41ce49898b6e16e41ce49818cae0b1249bc3b10aca10da408c0d1027a0c0e2c483028f4301d403b8273033a0cc41d88cfc8e7f01fc1408a5287f316242348387070a157c2e6845107f226221aec087010a461a0d4c55d0abe0ee20bcc46f15ea1624228407f850204a4090802b004e02c40c580ad001a0024005807f03522514041816d130a1cfc070817906b91cfe156876713321cfc497476786c60d541ad8a108e7f0c7c0a587890e8e1f8450789a1059e45b41be89c90e6a185c4e241a990220a243b3838300fe000414081290242009c01480ad01020034004800b004a034c3d089371cc6398473381a913020d8c39f8989849207f239fce670c0e100c1fa873f0b1e139a4c0c981105d24de1c18075033a07d40ff8f950bfe18142018a1904ae18ea3d0c07f01a62044144876700020a040948121004e00a400680090016009449b8e611cce06a44c482350f4126268cf898185620ad472f8e6d0bd2071a49bc383015a01d40ce81f503fe3e541fa8f9708820924498c94901062622494c7e106f920463b38387070a0cf403f82810242009c01480b10316003400480d301e6143c4088e6318ce398473384b9097a39ac8e5892908d217342b885890b2a163c39f835303520a34148837d0fbe1f843a98747112e1e240a58933126e24d449684cd0dc21c62494c1210012204414080f31cc2319c2878767004e00a40588025126208d41ad87a18f42092472f4811850203cc005800d015a048451a4767850204a40908027015a002400587671252204403a8e5d18ca2602494ccdd22a631a23b3c00b0012003409080ad055a09cc1e8828101e60ec403b8c6518d2397410d839c87a333847ca8e6319be0f4203fc2810252048401580270162062c004800b00fe0cf41bf83870ece2514041898506c60d541ad8b4914211e861589147010a26923b3ca1d051201fc1c38385050204840138029015a0034004800b01da143c49484691526397473182a5097212c48e58e610b9a399c2ca858f03521cfe3588b4d1cd906a615482830f8e1cfc3b387a1020203f426680831cda06a415f8e5e952703b451ad1b5152524a614080ed143a01fc1c181290242009c0588081001a0024005802515763974731819d125226ee1cf8ab9000e06d40fe4929831624a451a91d9010626ea55dc0ed015a46d48a98f94952745347ca4a1d850203aa50cc469070616541b1835f08a20fd450e49c381f62692498c38707060cf40c5892912620c7c0a587890e8e1f841be82cf05b2467c57e86070daa0afc0fe407f8502048401580270162062c004800b00fe24bc0758a4f12f2067466e881080ff0a040948121004e0034004800b004a01fc07549b388d22be42e6407f815a03b403f8c6518d239744c0c2a1073a398413781d71cbe0b04158882f9282020c4c0407f80fe26cc66e407f902220bc03f49bb810a26224d9cce1033a0ec403f482f8a1e11bc1d88f950826337c15081eb073920460ce8cd923410f46116839c850304a4090802b015a02040068009001600948bd85b30b86144c28b85190a1a2044140838307a20344078882f02760d4c4dd800713660edc3588e931d4e0ad45cd8b950d0e2e724d9c075033a07d40108450905f034441783550275205e24884930cb615021e8c35d015a205a140c02522f6145c28985c50b86)))) (q (q (ReplayFast.packedGroup 6 0x1e1c4a082810b8a142428a839d129a254c1b1868b0d62037419e89bb02a63a9a19ec9bb1f910a06451878712820cf44a487d3129a0a044a9868b0d6a15c44a6433d8f0e2504137833d0e5a1cdc39c873b0e7a255c4aa895312a216041a582d30d12458444b87530fbe215c1be8647064a17b4589893a867b1e1c4a0826f0666063c1ce833d06c60d544ab89430b0219b439f89530d1203a44a584fd06ce084c4a785631421084e39785490dc216bc10987188e7f1cbc30391cb0cee1b5432f867512961a144aa83d186361b742a983d08cdb0ccc0c7826f073a0d8c4ab872f067a1e1c4a0894d0d1a06dc4a986b109ee03a44a5877d129e158c06e83670ac21f644dd8153086d0d9e2c0872f08de251c2a891f08427477441941b784de181c8e5866d0daa07f40db86b683c3228c0c5808106ba084c2d985bb0b8a142428a850f129a254c4a587330efa253c06e81e1037203744a9894d11462504345873f06cd078606e88a30666063c0f0839c86cf063c358836702661e847e4473f855e05e439487d8842711a4451871d129a1cfc4a9873301d2252c3be894f059e0e1c10991e9127506e657a80070372008a39fc4690e76472c33b82cf0cea252c4a789550e621df235ac7370d621f822b8c9530e6611a4167894f0efa03a44a542cf831e1cfa140c469031e1cec30391cb14fa19dc2098595077215b42e64239804a002c004800d016602c40148027005604a403f82950242062c040823902da05bc04285710d6a13c42e285090a2a143c40887690f0e09bc0c78757135227844ed82cf0e6619941ba81bb136e0c4c140475784de063c07d89ad134e1ccc16c87570cca1df41ce8c6d135615441fc89a28ed327443c389c28d6b09bc454876908d21ad43e987870f691f4e2c783c70fa622e61d184e68f6b063c3da89a913c21ccc1ba89b7065a0d541ce87370d62278c34487e08f6b03ec4d687570f6a1cdc4d886b10d0e1f8667787b782a6322a3dac18f073a0d8c1aa89b1133e1a1c29789ab0e7f158c39f475785b21ccc189833b06fa26bc3f086630e8e1f4414c46b588d2181c35a87568ed309bc0c78787134a0b3c3db87b513aa1ccc1ba89b5065a0e7439c876913ad1ede1b1835513b21edc4da48a99152266c3e98811933a03ec3c389968fa711a42c783c709ce13b420886590f73176c2eb475788d209bc39d860723961ed43a186d5082219441b1835b14e115c6041818f031602041ae897f08d215c427885b30b76171428485150a1e26344c8898b0e660b64332877d18da263c2a88987136610dc0398179034a1d060988f948ae311a404188a702de05b40c5857113221ccc16c871d131a03ec41787570e821ce44c98769864246623a0c18f0e8217323abc5630ad2263c3be898a8e830b6439985890b2a263c4ca86870a5e260c3dc827312ee0c74107452f85b21ccc297471d88d2163c1e384ed0e8610442ed87370e7a18ea2b8c4690106229c0b7816d031e062c040873b0c0e472c3a186d50826197c4c6868501f61e84417898f0d422654397877d131619cc2b88992847300940058009001a02cc0588029004e00ac094807f052a04840c5893f047208d413791ef141e250438e87b512a51c7603f818f0252009c058818b00161ccc16c83750e3a250c047832d0eae0e743a087390ed2255407f83210cc613dc0dd471d85b21ccc0c7837512860cb41ce87370e72255c4aa834b0d120c84262871c8f6b063c39d8607073a07fc19b81a48473062c040835d0472461a2b8c3210a9a1b6c1e8c7190e16225c44c8888847324fc8e9818f047216cc2dd850f23ce03bc4aa80d10676476c0ae43478946251a11cc18f127e474c1e889530e6611a44518743129a0d1c2b882390b9915c616c87330ae216242ca894f12ae1a1c1a787b50f72250c297c3150dc214ba3dcc18f065a0d4c1ce47b5869e0b64399827312760c748f0474388d2063c2c783c70b9a10342b4840f8ada0ee21a3c93f031e474c1e889530e660b64234894d09ee0d1c4a5866518da1df42a3873f129d0d1e4a98941129a1a2c1a3873308d224fc0c785690b9a15c42ca89570d62103c139893b063a478a207c0df0ac2054c73f917f1d4d0f4623488a30a2a181c8e5841308221b5425e83c70ca21e84077894b129a123c4a780d108f633943be4295831645ec8be80e301ca035c27885b30b76170c28c850d052a020c0b683d104de1ed43c3840f0e860b3c16c8b9a8f0f0d6c5074743881e1d0c3c3873317ce03ec5cd47b5865a0d548db47879d4a1ed418a8b9b0cca457a3a1cb8901f62efa207cb7101f62de21e8c18b16c62d944678b5916d2199416c873318da1df42a88b6716be0abc0a983b7086d0abe40b853c852b45ec286851901ca038c8be8145157e2af45458a97158619940aa82d90e661d0c3be91b715820cf40998aa7062a457a03fc129024200ac01380290162062c004807f059a0a54157896314f6285417582f302da2bc43c38b26855f0b3417482ef05e226644a2892f0f72271a14ac07f059a04a40908027005202c4059818b001a0024005802507a20a5449c8927010605b4042895b12ce0ab42078319064625841008958855b1cbc31b8974852b0e541c982cd031602b4040851705d60b941798811052a05b404282af08d20ab40688af5027a1e8420642ad855a) (ReplayFast.packedGroup 6 0x259c1568469029a25a411c84f10b6616ec284851512d625c407d877d12be25b4170895d0cca31b42a88965136610dc039819f0e8205e20a6c469114a0e540c785690a1e17342c7896b01f6257c0dc80df000d04c60db8389059a062c056808105d20b8c17881e104f605b40b78085026222b44d089bd1332271c07d873313820adc109812f036a26fc27e866503760c7419089791392128c2b7814c836b163c1ca818f0ad2141c0a684670b9904be0978006829b0e240c7820f02b904c617882e305d20e54166814d026206d4140866d135226744f084fd0cca06ec18e897d062a08044db42818a121f4a0dac2f105c60ba4166899b134a27544e7873309fa19941ba81bb136a0c74100897a8263063c26080fb0cda26944cb89ad09fa199463684690e66151c2a883d1134616244d984370c6e01cc35889b102f2069434381311f3d053617882e305d20e540c785690a1e0a040da84690fa6173445889a9133a27842ca87330d62278c1ba8689029a26da0dac8af13a2037c0da80068503143c2b482f105c60ba41ca818f098203ec4d288ab132e26b423482cf0b9a26ac2ca86b113621a1c297899f029b037c0a681531cfe2bd400381d9004509ee17882e305d20b340c58945127e25044a9873306ea465413d894b09fa19940dd831d118509ee17889531146020406f827b09ee001c4a681b5879e06d213dc56905e2254c171894105d224fc1ca8389059a062c056814d04f624ec18e830f0376197c331871512a905362b48389031e05740a6820f840201e20f0c2e3036e144c417893103c2020c07d8985114e2634284871c83c306dc289893105c620bc17882e9072a0e24166818b128a24fc4a9873306ea46540f0894b09fa19940dd831d1276083c284894d0efa31b44a7855102660d1a107c46911461d0c167894d0efa253a0f0c513126211a445182e3105e0bc41ca818f010215a428785cd0e8616544a689570d621a3406f81e102a63a9c73f8af5157210420f0c2e91f3e09ec0d241b7872a0b340c582eb05de0b9417981b703c205bc042820f15e22bfc593873306ea2c3c0728b2309fa19940dd831d04022b7a107c2f305ca0bbc1758395059a145c072828108d20b3c14a83130b1e0f1c45c820e86272bdc59b8b33166a1ccc27e86650a920d9a14ac0fb160e2bbc5818b0b0a9213f43328c6c85030b345988af316022cb439984fd0cca0dd40dd8b11063a080457041e185e60b9417782eb059a29d453b8a870e660dd40729195150213f433281bb063a1af20dbc1b714f6020c57341b7836e062c28b80e503c2020c57288c901f6083c57541e188d20b3c45e8a8715022a1410787330efa2a0a0dbc1b70106021457441b794e6021c53f415580fe04a4090802b004e00a405880b3031602040068009001600940db81e11272258c041816d02de02144ad896702aa0a0439687390e7646444b880e90ae225a2140c8a5055a03a411c850912d603ec4af80dd000e06e60de91ea82ab25740aa872d0e721cec8c891cd12e105564ae8963031e0ab40aa8969047213c4284851512d625c407d82d90cca257c636835b0aa606e44b9423992d211a445282cf041e25b43be896a82ab258c2878154841f11a40c7858f078e1734207840c82ab25744b18469031e15a42e685950b1e25d44b5872f01f6257c1ad8155073a09b40cf8959063a08e44b882d9041d08e611c81531cea12f425886d71cf20fd42658e7684733e5425884bd1f321b5c26583f51f2d05564b18313066e0cec0cf89592322475c4b283b102aa3e520f0c18f031645ec8be80e301ca13c42e285190a1a29ec5788b23164e2c94041866505b203ec5738c6d15fe154c1ad8b2903730cec1ce8245058106de03f818f025200ac0138029016202cc0c58081001a00240058025052a06dc4568945010605b40b78085130a26f413781b9066607841ce835b134203ec4e080dd000e084e1e981b5836a008a0f0c72d0e721cec4e489c701d215c44df41b984de063c4cc876703720e7439687390e7627248e689c683730cb419b8208836f00940058009001a02cc0588029004e00ac094807f052a063c090818b010208e419981e102da05bc04281b709e2171428485150a1e06e41378769073a0d8c1aa835b0d6219b419e89a913c626dc8e4821313be03741fc8280867b0d8c1ad86b1144609bc07d83d1136226b406e83f90d0e0a063ec833c8373020c040835d114e263407d882f01ba06e20dbc08502de05b40c58081050206dc39687390e7603a42b087d313aa275c4e7857189fa15c22b0c26f0f0e1cec39b86b10ac226a44f191c90fc1158639d87370b9203ec4d889ad01ba1a1c3db85608cdb269c07d89da836f09bc199818f073a0d8c1aa835b036e288c33687d313b226d44d289d50d1203a44e784fd0426274c2b185870b9a11bc4e685510d6b16bc41a87471026109a336c333031e09bc1ce836306aa0d6c0db8a230ed211a416780e907a226a44f089e3136e276c4ef84fd2392084a1e8c0fb134e1df44d541b78c0e472c33b81b70daa197c33a87d30d0a275c4ec89b5139e1cc41e8428182de020c0c5835d114e1c744c680e9131613cc140872d0e721cec4c989910ae319842a983678b5e47ec252428188d20b3c4c7877d0e621ccc4c989910cea472a0f0c333031e062c04081e104de)) (q (ReplayFast.packedGroup 6 0x172420686110e6e2fbc4f38b45007214ba3f0c73d0e76184439b8c1f13ca2d045f685f5007231423eccd43220634b23e9c73b0e72037c06e86828ea71cf439d8739081e182407487528fa31cf439d85c90b8a0e641ca81f5081a177c30447b7897a0ee23dac395070e0b123d9c31104151ebe20383b48f531cf439d85df03ce182a3d0c2b104f51e1e12581c28ecb1d443b2477b806631423b4c2df07a10ef61de8767a1ba173a3abc0e1000d1d4e2e8867c8e87061c8d947418a0a043239fc5c90b8a0e641ca804515891c7615281a48d7b1cf439d85df03ba182a346c2530c7519b642085ce8b5b173c86b841c8ae30344003456f8f1222343b945618e9a21722a3c73d0e76182c02686088a5f312462283e318a1144e1cc839521be07f2278c73d0e760674308448781b2001a207c73d0e761ce433d85d10c110fae06d800687bb02f41e8c75f0e961dd408642958036001a13dc7370e762ee439e87390b8a16fc2db861d04f60a5427b84fd0a0214145d78ba5173a26c41d884bf01ce19f432884e8852b09ec39e87390c3a0a5439b873b17722eec39685c50b7e16dc1e8865f0cc2198c5d28b73097e039c07483a5076226c451e8b9d0312156c19383dd0e8e1e24445814f0e1a045c29e852d17650f7639b873d176e118439d8bb905be062439685c50b6e1dcc3fe887502120fac36184d10d0a13a45d743d1852a1cdc39d8bb90e7a2edc39c8bbb0e5a17241cd839907a228f40c3855b064e0d74387837705ba0b7c4458893161a26c43a3874f10b21e3c324815108c2119402c8b9d1226013406743d18e7a1ce430e861f052a1cdc39d8bb9176e1cb41e886c510ea21dc43e87470e961d3c445885b0ef20f744d88189021a00941ba891307f309ac232864887bb1ce439b8bbb0e5a03940718ba516e6154c190c3210e1d0f4616f82d91362038c5b9435d864e156c362870f10ea0d1e446888a84f71cdc39d8bb904f62c3416e84790e7a1ce430e861f052a2eec396835d174a0d1c1e883dd0d8a198c5b983f9081e0dd4489803301ce26c21bac5c907360e641ba440f8e7a1cec62884b1221a182a1fcc7370e7a2edc134873b17720b7414a872d004a07543d687af0e961d3442d87770c9216b42308465021a2e74489804913610f7639687390e6e2eec39d8bb9052a11e413d8b0d05ba0d741a38ba50e7a2edc134861d11aa17242e285a709ee14043248baf173a216c24383b10e96175c3d683cd03aa009420643d18e6e1cf45db82690e762ee416e87390c3a187c14a872d0b920e6c1cc887710f61d2c3a6885b0f5e19240ea8465004a244c1bac071019d0d7633084fd0aa61b1425091f910e90d1e13d82950e6e2e9419e84b10026354219ec73b0e7a0cee2ec860a84f709ec189c65521e50a0641887ee84f71cdc13d873d0e72187c1ca833b0e6e1cec5dc873d0e720a545dd8663198a35da13dc73d0e72187430f87370e762ee45dd88d5072a0c4c8d68b730cc61cf439c861f07320e5489082250502321c022827b003a07d219dd1ad16e50c4e39d87390b92171432a867b0bae0ec42ff831308150a5639b873d176e1cec5dc85f1161a17b41cc8395052a0bf689081fe852b1cdc39d8bb90e7a2edc2f88b0d05fa17bc5ce804501a60a5218ec879111d0c0e3a8877a85fb0bf439b873d176e1cec5dc85ef173a17c4586873917761cb41ca861f0c3a46b45b9866306420c0c1d283b1174a13f42a9870f111e1d2c41484a486071cdc39d8bb90e7a2edc2f78b9d0be22c342f685c90b8a16fc25f8413009a03cc0778073059d0bf639b873d176e1cec5dc85ef173a17c458685ed11aa1ce42e485c50c3e0c0c20582fd06271cec39c8399072a175c33e85eb033a07da17ec7370e762ee439e8bb70bde2e742f88b0d0b9217b42e28413009a26c428282df0096244c232826b0316009432f873917761cb42df839b071e0c4c3388b73064204343b987750e8e1d2c3e8888b0ebe1f8c14b870f0e1202f41be855b0a9a016417e8a3d17662e3c099815c86271cdc39d8bb90a0a0b7c39e8bb708ca09ac0c5865f0e722eec5d28553021a1dcc3ba87470e96209c3af84a5002202f2181c73d0e72187430f8737176e1cec5dc85ef173a17c458685ed0e5a17142df85b707320e541d283b10cf61a0c5d286510ca6067429d81ff1766012c1fb891309ca062c232877d175d0b36152867c85030b3414a80d305010b3e2df839b071e0b3a166c7370b7e0e6c1c78295059a28f4167c0d102b90b3639b85b707360e1c1668b8f01a233b408c817d15490b3639b85b707360e1c0688ced047233440be8d29154a17ac0b081c7049632b215bc14f055b1e3c3a788930e1d0a5639b88d5000d0a066688d6d0e6e17142db8d6309ce132c5d7427b995a1cdc2e4839b0732315406680af122508e61c7838710120c420f0c65b03c1084e2f1814c841f447c0d841e18e721cdc37c8539101106ee3d4912d078506e6158910a836f035400341b58e6e16542e6419f8c061b5a0bcc273033a07d20b6c16d06360c5c514416d94420c9452541558e6613dc2b985ae829b0e841ee413188de0c0a094c7b302a10486234800715ea0e7c20640b3870e16dc0bf407f8056009c01480b10166062c040800d0012002c0128121025201fc0c78155059a0e540db81311272258c041808512b6) (q (ReplayFast.packedGroup 6 0x354c6b183e311ba2324003440f833a187a096cd3f1a520e541c3812d19a10c9639d873907320e5434188ad0cf60a9405085d10ca20c940fb848700a22c6c12587b5038d0c96243805484cb009439d87390e6e1cb42e285b7072a0e1c2f687a904ca19ec2e886510caa151c16184e504f60b4c3ec86c50d1621f44f1874f03121de408642658f52354c13285db09e1099639e873b0c1607c40098d0a80e70254330809909321cf439d80730032099420784f10bb60c9430444f19a5233441ca83870592360415c827a881f1cf439d87390cf6103c2e88325808a182a132c0190b9217141ca8387081609940bc8ccd1a4a04b469e4265803200041cc8395070e01040fb80ef054a33446948d3f025b0b043d04073814217241cc839b00e6033404c85c5012a12641ca917b025905e639e873702f217bc45441798e7a1cdc4538bec825b17142e4840d00021cf439d80ef025a184427887d0825b17142e4840d0e6e229409587e11022245c0598b2a82570e641ca8b12816717c43bd40738002025404c90f509321cf439d87370b9217141cd8399072a0e3c1c38017003a10348db80ed01de01cc06780a102f21f843088811122e2cac2f88c5100662292039c07301431cf439c861e812b026487a855309321cf439d8737183e04ac09689e709fe028400080ed01de02543e9805900e601bc0a98b5512420994192873b0e6e1cb42e485b7073602cc2288adb17fa160c04285af0172148c41c43258e7a1ce41ca8017003a1fbc0bc861e81431cdc39d873d183e43d42e485b701421f4c192845708ca2ff449080bf08a11f4e2e485bf086d1df62d783738eea21e441b40a18e6e1cec4f3873d183e126439c85c90b8a0e6c1cc840d0fde2fbc2308325019e248401a852f081e187c3e88c5509e20282192c73b0e6e238c02c8373000e03743e98b850cce0c921b9c7370e76279c27f812b0aa6126439685bf0b6e29b4076832701a2034c04d81290a7a303c2b98c18825b1cec39b88e3025a199c5c280d906e6001a291c74d0ec10dce1cc8395071e0e1c8db87370e76127c56d85c90b6e005c1b9845117f9127e2e285b707360e541c3917b0877005c0c043738e6e1cec39e8c1f0076005c021804112422fbc5a28611010a17cc654431d8b6e0e6c1c3817c825b1cec39b8099063a29b4193812b11c6154c24c87390e5a16fc2db838f070e1c3c449874f0f1e053c08b837301b2001c096867b0ca61954188853f17b6047460c43738e761ce434180f1064b358c39d873701a6026c6b68cd10996303a18ec73b0e6e238c06b80e501c62e143338007025b358c6a985c90b8a04b4021840c825b1cf439d873717de0f941f18c551aee0104308412b8e761cdc0c3818914da279c07280e3185202863338b84813343d424c873b0e6e17241cd8399073e10cc1db8373013206240c589e71242012406740998e761cdc1b9839f09320edc2e28395013213cc27f8c0f13ce026c8bd809f8086001a04dc5c50b6e034c27340998e761cdc1b9873d183e43d421983a5073e154c39685c90b8a16fc2db8325087604ac5ed809f0b5e115c232809517fa2484228809b013218ec0038adb0bc2034406982cf0a7a13945368c19181e046423d8ce6813f43d41cf83a506e60c9424c83b7063a1cec39b873d0b9217142db80d1013e30640968adb0b062ff422880070142005c31d85d9082104b606885c5072a04b400380ed008645ea04fc73b0e6e17242db85750af22ff456d8451013e001a095c3a521ea0dcc1cf8325087610cc2a9873b0e6e1cb42df85b7025629b43be85af063a045c0a7878b0f1e1d2c3a788291126127c38684790db2148c29d8c18863b154c39d87370e5a16fc2db8827183214f42a084790db2127c386831d1051209e39d87370b6e0e6c1c3857902fa2b6a3bec73b0e6e1cf460f87390b9216fc2db838f070e115c232809517fa2484228809b0c76001c2e880d101a60c4429e86f882571cec39b872d0b7e0e6c1c7815d026604ac0978c1915b602542bc85ae8877154c39d87370e5a17142df85b7106a1d1c413888b093e1c3423c86d90a76306423d84e7181d0c9639d87370aa61cb42e285b7071e0c9c18d832514da2f6c5aa84a3026604ac0978c1915b615e404a85af0efa20d46078747104e127c23c84e6812b1cdc39d873d183e17242db845708ca2ff4490809508a10dce1cf8499076e0f7c87a83a50846154c39d87390e5a17242e285b7072a0e1c33084fd094a209c41487470e961dcc41a8875111e1c3c383836f06e60c9c36286c10bda1a142088025021a10ec33d865509ca235434582c504f5235639b8a6101ca278a21dc72d1ac6184c21d88cfa27e107221dc43b087e16ba464cd630e6e17142db80d31ada139c66884cb17d1230e086856f02a122be3e38869910221a2456c73b0e72175433d47fd872a0e1c16047b7873e1eda1f4c52f07d21ff2166c5c50b92103439e873b0e72184430487d10ba20b32455c67d0eae19ea454c5f51681229e2f88b2a81cb1cec39c80e501c61a0a452c5c90b8a104c39e873b0e6e27944f388111395228e01b8c508ea71ce439b873b18461cf461085c90b8a10343a9881117e1225e3458c0c90831cec39c873718461a2c608482f87320e541c78387003246da408c5ef0a5e35443fec3e51abd1fbe39e873b0b8a) (ReplayFast.packedGroup 6 0x10dc39b873b0e7a307c1cc8387071e0e5404f82b7236e279416f85050736033c48f873918420c9c2ad81870e5a17142db865f0f421c3c4458747106a21d4360868509d2303426684cf18fe313405b85ae856f1ce439b873d18420c9c2ad873b183e009415b8c0507d20c844f285050f11053e0c3814e86430fa439c87370e7a0c821f4c68d0e7a1cdc2e485bf0b6e0e6c1c3811702fa2b6408d8c150a7a12c421b90f4856f1ce439b873d18420c9c2ad873b183e1cb42df85b707360e1c33084fd056e045c0be8ad9023630542a0853d0db211e4385888f0e960fa215bc7370e761cf460f873918421984193855b030e1cb415b4789830e0b7c0a7c10d0ade053a250c395070e0b042f482c486433084193855b030e1cb419082b687d320a4250409f8e721cdc39e8c21064e156c0c3872d013e1d1c3c4888b0e1a053c08b86d90e7a1cdc2df85b70a820fa23d4c3270ab603660c38150813f1cdc39e81870e76307c3b9809f13ca141416f8108813f1cdc39e809f170621d4470873b183e0e641ca838f070e46dc06c80e7180a13f43d482dd1682010400347a9872a0c8466883870e6e1cec39e8c1f0e5a1b0434282c504f60c4c3d4409f8ee61cdc39e873b183e1fbc4f2881109fa14046028bed01b61cf439b88e107320e541c78387013e46da408c7370e761cf460f82d90e723084331872d10ea1b0434287730fde20444f24827981a1a2c13d48118e721cdc39e8c210e76307c331828911c20e541c38cd10d0612cc06d87a9000e09ec41782c08fdf0b640c3850502111f4e67486bb19dd1f4610e81a08f6b062446147a98e6e1cec39e8c1f0b8a16dc66a84e9112d1e8639d8739095e195433d477b86fa042c3f1874f90f21dd23a6c7e306f91afe1ca838f054d1a3611280a08c931cf439b85e30c75151e39e873b198914be39e84f18e6e18e21e9c0010e7a1cdc39d85b707360e641ca8387003e00840c081fd15b217741e98609181a2bd407b8bfb010a3242245c0010e7a1cdc2db839b070e2bd400f8bfb186206040428ad887bb06241ee440f8eea21e43af40e9980a03a45c143e98a5a30521e9c73d0e6e17241cd839907a6006c1e78bfb019a2fb448f8035010a30c21bac8e1000d0c8639c87370e7a308439d8c1f0cc2198c60280e717050bf616f86c102ab043404ac87d00e720f43bc40378e7a1cec2e485c5006e103403986110142087c3e840738b8a172401b840d012a01cc39e873b0e6e16fc1cd8399013223745f68bef17ca12fc0698155184e35dc3318b7f01d2039c52a88a505be0bf459582690166245c06780cd00b245b4003809101262b1c1a68b6a85fb00dc04c85c50b92103439b873b17de02540aa8d770cc62dfc39e87390256187a0aac5bf006e02542e2873700e61724206809917ca12fc069873b17de237439e873907320e540bc81ff03fa055430e861f06ea04ac118891716fe198c64380af064232b20aac73b0e6e2fbc0bc873d0e720bf462a40378e7a1cec39b85c90b8a16dc1cd8399072a0e7c0aa8411076a10cc0678037183e2fbc4908325168a07f42f283e908a218e2192c5f3114500de1cf85c90b8a055420883b709620ed421980950b6e0e641ca832508a20fa40fe8179072a0e641f481fd0b920e6c06785c508221cf439b8c511aee198c01b8bed122e2cac5bf80b301ce272a1f4c73d0e6e179412c863a806f1cf439b80370bc21a3201bcd6b1abe1cdc2e285b709ca35ec2648036864b17241cc839b073e17140aa8411076a10cc06783b709621cf439b85b7072a18e42f085e509ca07f40bc8d5f18a235ac6bd84c917d200de48e803716710bf6331840f16fd055639e873b07320e540aa86090c22177c89081f482ab01cc39d87370b8a055417e8c068643007400341558bda01cc39e87370e5a17242e2839b07320e540aa90f5086604c40678c051802246c232826b0c92216c3a58877064a0fa416f832087d31cb42e285b70d861a1427643258e6e17141ca8505064345ec4ee4265864e05420aac073012a09942f685c502aa0bf609890f482ab13041cf873d0e721cdc39685c90b7e16dc1cd8399180a0ee421980cf1236062c232826b0c92216442e87470e9a1e2441c815518060b4c29d853d0df6045c0998a5d0ab60c9c0a742d381a6124a132c5ed0e7a1cec39c87370e5a17142e8860b0c3a187c0988375180a246c232826b0c92216442d87470e96222c43b82d304ca3002169c7370e5a17142db839505fa139434286a9235a09ec5c082d30cc61afa17ec7370e5a0e542458c03235a15345c082cd8cc60c82132c7370e5a0e5427b91ad1702198c16c86c482ab15340aa409580e61cf439d87390e6e1cb42e485c50b7e16dc1cd839921ea02541cf84bd08660edc6028c070cf6033c20886510ca6195448d85ed09ca14ec0c5846504d619246008c0310ba15343a6883902a9025639d87370b92171420682cd013202545f7409987d214bc6a683e71aa102561668399072a0bf42e285c9081a0b340bc8d51001a3142039c73b0e721cdc2e485c50b6e126404c80950cc201cc132840d064a1a0c33d82cd0142194432a812b09ca05e46af8d5118a235ec6b583e509922fa2192c5c50b92103462a8d531ac60f94464873711ba001a132c073012a13f4330809921ea126439b85c90b8a099420583251aee))))) (q (q (q (ReplayFast.packedGroup 6 0x3344918059006e09ac232873b1846141416f83dd00662d1c1c385b702a605fc56e809b01a617fc1f486b103661144297406f8e6e1ce401b873b184601bc2f78bf10be22d1c0258923009a09a4012803708ca1ce439b873b184627a428282df03121cb40868779107a2184322406f8e721cdc39d8c230ea219c43a884570e6e1ce4037892303160094245883d0ef21cec611833d168e01343a089e8867b072419e448b8ea2169c13480370e5a122a037c75108ae101c134802502aa0c7439c87370e76308c1cd85c90732032c025804900b22d1c4f482dd03121414037878f18121e445ab806d14de1e24086831f0ef22e1c41e86bf0f6206540ea47918e721cf410686228f1f1cdc39c831d11ca17142df9167097d01be39c87370e76308c2828059063a23942e285bf00e201bc0038b5714de0c8c3c48c0901a612fa3c4c5550f69169e01287390e6e1cec6118037073617241cc85a70b46119422e892317ee032c025804900e201bc02c8b4713d22d5c53782dd06461ed2134c0370e721cdc134826b168e012c49147578bfe2b723a8c7390e6e16dc1c3839b03022b740aa88e50e7a1cec22b861103ce17fc003473f82aa1ce439b88e5000d17fe39d8737072a0e1c069809b05821ac41f444578e721cdc2db83870736060456e815511ca32a466681610ae233a20aac7390e6e1cec61180370e5a0e6c2e285b7070e115c5f884610bde14042ff80250036060456e87511abe33340aa89e9007601044918b4704d60b74323885d10be21ec39f86c282ab061439c87370e76308c28080370bde1cb42e285b705be03dc60884ed0d0a055436147518e721cdc2db8387073617fc0c08add030a006c01280370e76308c22b8bf10bde118439e872d0eae1844491804104d627a432387390e6e1cec61182df0a0200dc2f784610e5a17142db885d10c2217c41e887b0eee200c361810b07da1cfe34284d10ea117fe01b87390e6e1cec611845717e217bc1cd85c90b8a0e641ca80cd124604544f480350a8e314222bc5c90b6e115c1e584508a5f1cdc39e863e88af1ce439b8bff08ae1d84491839b0b8a16dc1ca8387022a06044f48add010a30c40198b470e7e17fc2974457806e115c39b87390ec2248c135818b0e76308c396839b0b6e0e1c012804503022d1c56e85f1010a191c05d88610ec720f43b14761873617241cc90ec8eaf1cf439d839b0b920e64066803f007a18423a9c26b08ca02e23a8c4ed18211d2e39d87370bb61ab2330c7390e6e0e541c386608d8b248c0598b468ce30b7416f8b47009a27a2330c2c50ce1127e6b58ccd0877132c60843d58622082218ec73b0e721cdc1cd85b7070e1b141ea867b0caa194433087390e6e17142db8395070e13941f482c515ba2eec24f831c87ab1b1439c87370e762394259843b0cfa175c07389e907aa1cec39c87370b8a16dc27384a10e8f2eec35882b687ab1ce439b80210bce1ff41ea8671856e2eea21dc4b30d8a1ce439b839b0b6e0e1c328843b0cc3007c1f48660887719c432884bd09661b1439c873708760fa456e443b80020e6c2db8387093e03ac21d87528d8b1ce439b88e50e760e6c2db83870e8e12cc45586510d891d1e39d87390cf616dc32a86510e721cdc472839b070e1b161f48add000e03440be468d8ca21ee2331c5ff0bad19860c08adc8297062c042858301721d6c3b0889910be1e443c6817106d2052a267c83d091721843234325806e1ce439b85c90b8a0e641ca81ff08222d1c1928bf087d31ce439b873b184617142db8395070e13a41628c1104f61a2c07d8cd4855b092c05542658ab60ab413243d387420fdc1da42b78e721cdc42082b71821053e0a78375874215c204ac18905be141408480950d890d7641e878e864319442eb431d908230444f482b781f233520a7c38f070e053c18886530e761ce433d867d07421d5a0a7c5bf071e0e6c0ae8737056e053c104831d016e087c19040b7816e29a4526811f14110c86634800f19b902de05b8ab702362f5215bc7390e6e194c37d414f8b7e16dc189853e82571d443ca40e987ee014a072c0370e761cdc5ed85f1163d02de08e811915ad027e6928d7b056634f201bc73d0e6e2384346809f14d60b3c01b82950d1a1cdc39e809f14d60b3c47080070e6e1cec39e8c1f013e29ac05b80e901ca27940c48037004a1cb428282fd0d0a17142db8395070e006416484ed104d03a601b80b70d1a0e6c39b873d0b9216dc1cc838701d2005c00d80cb195a060448f8ad9010a11445fd40e98d1a1cdc39e809f14d60b3c1ba4037816e1a3401b80e9190d00de39b873d013e29ac34680e5059e238401b80070e6e1cf44f285c907320e6c34680cf123e0f4c5a087e10066122a01bc73d0e6e1ce401b8c2081d31cdc39e85c907320e6c34680cf123e02dc62a80af195a1cdc39e868d016e027c53582cf11c2001c00e812c816f1cdc39e809f14d61ce4610873b183e198433180e8813f43d439b873b0e7a307c1cc8387071e0e5415b91b713ca0b7c28285c907361a34067891f0e723084193855b013e198460283e9126e2fb401a814e813f027c2e4868d0e6e1cec39e8c1f07320e1c1c78395056e46dc4f282df0a0a0e6c067891f028a1ce4610872d18aa0d746438035006617b40308bed16822d4c49b812b01e5027e2e4868d0b7e) (ReplayFast.packedGroup 6 0x5f43328add025a0fa42f4824b0386011c0514095809201bc00b802501021ce439b873b1846239401b872d073616dc1c3818905be141408687790eea20f443c887d0ebe001c06980d102fa2b741f486850d8617bc2f88bf1168e09a4025892308ca02ea037c04900de1ce439b873b18462394396839b0b9217142db8395070e02642b8800701a604540be82dd13d22b740c482df0a0a0fa4342823717e2103420985ed0d8621f441e8779021203d407b8bbb1822025416042378e721cdc39d8c230a0a0b7c0c48049010200dc3968395070e17bc01c86c3168e21cc43e8899107a1efc3bc810901ea2eec50782c116de069c130834d046d026603780490e721cdc39e873b073617242e285b7072a007c206811517e227a404c86090bb613b4330409b8cae1bea037c7390e6e239404d806f000d05be0dd81ae80df1cdc39c839b072a01242e28017022a27a400e806f03ea17b439d8c230b6e0e1c1608bbb02de03e460884e709da176c889416f8a0a0b7c0c4872d021232ec65b8779056620f443e86c2813701bc0fa87390e6e1cf439d839b0b6e0e541c7838701a6034404d817d15ba0fa42ed874b0d62182c32b8a0f0f6501be02480810e721cdc39d8c23006e17242e2806f02de302427e82390bde17c45f88b470822012c026802504d2248c4f4818b08ca1da405d423980de1ce439b88e51abe0ab411c8006855b012439c8737073617242e28399072a005c00e8c51082207f408a8bf1168e00e44f4416f80de05bc6af87390e6e17142db84b11ad63334273843a8473034c04d849e82df01bc02480810e721cdc39d8c23006e17242e285ef0be22fc45a384110762012c0128269009a2fdc49189e908ba02ce0c582df0a0a0f4405d406f8e721cdc0378049003e23942b880370e721cdc39d8c2317e217bc024801f11ca0e541c78387016608e41888d250bd6092c2eb8981038d02ce6748d3d00921ce439b8bdd060235fc4048d2500e3092c105406f8e721cdc39d8c23006e0fdc03780710be22d1c024801f0e721cdc4728571072a0e640fe8049003e0eec39c8737073617142db838702fa045456e89e9030a0cec04ac3c7055901c6024801f07ee01bc39c873700e22d1c024801f072a309c39c873711ca0e6c2e285b7070e15c40be8ccd067a1ce439b8add0092007c1dd8395070e03d419d8bbb078e283c055407180de1ce439b873b1846239401b839b0b920e640e481a3034202544f480b31246033c038800701c20ee204ac7390e6e2394243406f8e721cdc39d8c23006e0e641ca81ff168e17c40b740498e721cdc39d8c23006e0e641ca806f2242012404a81f5195217bc2f88bf1168e0fdc0ff41f58e7a1cec0aac5dd02970fd430440e38bce052a04ac48b0092328418e8cad0e721cdc2e285bf03ea329a024c06f073617141ca80e300920ff408a806f01c601241fa9121063a17142df8395071e055425f82a70129055639c873713d21cdc39c85c907320e6c03780e300920ff406689230b6e0e541c3818115ba020c0428b6f17fe0f1c608832501ee0adc61a8bbb00660b240d98b46812b1cdc39c8b8713d201241cd85ed063a1cec611872d0b6e0e1c6048665012a060456e80ef02c20344676404981c6448403787390e6e1cec6118037073616dc1cc8395070e01242f88b4703fe012c026892313d2060456e8083010a2dbc5ff90d1078e1d1a024c0e30e721cdc1cd85c5072a05544f480490229055639c87370e76308c282815482df0c746bb8d090e721cdc1ca838f054e34f41498b868093038c03787390e6e0e6c2db83870092248c0c08ccd15ba05840428ce917fe034457a415582de00942d3815482df448439c87370e76308c01b839b0b920e641ca80cd03fe1b120aac7390e6e1cec61182df184e00dc3968c51021a09a4267877881c701bc1dd87390e6e1cec611803717e211842f7850108ae0fb4400885f0eee135461380e313d20b7c08640e38e6e1ce40aa8b87006e1cec6118bf10bde115c26a8c2708c2140403783bb07da1ffc43c88370e5a0e6c2db838701ce038c0c08ccd181229bc56e816f0aaa16ba0aac457006e1ce439b873b18462fc42f784d5184e0c746bb84610a0201bc1dd83ed1002217c3bb815511ca0b64332810d18120fac4f444d58e761cf403785dd0c11122e069873e88af1ce439b8bf1073617242e28399072a00940668923006a0cf608a89e886771ce439b873b1846141416f831d072a0e1c60880f70afe33440848771113220ac26a86850d7621046668bbb0d7a0b22192c6590e950b76622831d18aa1ce439b85c50b7e31340fac4bf093a30220bfc2dd03a9052e32c90e080df1cdc39c85c907320e6c03780cd1246052c192817f0bbe434a0bfc7370e7217241cc839b00de033449183250e7a1cec1ca81f50675052e39b87390b920e6c037815511ca17142db83870296104435e80070ae205fc3ab414b82961cdc39c85c907320e6c03780cd12461cec611803717e217bc2a38ca918a202bc641414b82aa1ce439b88e5073616dc1c3814b08ae2b720a5c7390e6e0cf45378059006e17241cc839b00de0334491846504d61cf42df85b708a22ffc042814b022e046c60d8541101232642f28638867b055439c873711ca0cf400344578ae205fa19ec7390e6e035c4f487370e7217241cc839b00de)) (q (ReplayFast.packedGroup 6 0x204a3d1c88d0fb51e8642a88668f0321543c047959102213a3c8c87f10c91e3e43f884c8b9f21242e745af907e16ba3c4c8390b5d1de641b85ae8eeb20d42d74769906616ba1bec7e706f91d263f2837c802b1d2400a44f18e7a027c2784761873e001a05dc18b017505ce0c2817284d31ce4134433b83260cea156c19305591d4e0c5875287f31cd41fc42d387460b4a0d4c39f035104c628781308eb311bc49b40cf8326033a066c19301990ed61cf83b48197064c065415d831e05720c0c18d030105f60c6817c87670e7c1d944938746124a248c3a30921123e1d1848e87b70e841ed43d987420f6224ac3a30929125e1d184968daf1cec36b46d58e761b52369c73b0da51b4639d86d082f706340bd472b8e6e1caa38ac7390e290c760c9831c8eaf0e7c3d746498c920e6a251c33709451d462f290d28e970df43f188790f591d1e1be85af143e1fa23a0c15302811cfe3ef837c8e5b0df43f587e88d8b178c226801f02991b0e05f80788d7f02fc05145a78992169a358c65b0bad18d632a85d68b8b11942d7883910be21741fc45a78a4e44da267d0e30841127e125801d038d122e187820a88c3202404dc30f0e721cdc04d445d8746175a1f4c2c3099e0fa21cdc09f0e7a1cdc2e485b70c7218ec129845085bb436c3e3427b8f4606c2130c293033504e64188758822b13441e2409f822a0e542f5809f0732177424541158bca027c13081390ba61cec2e285b707320e541c385d90bc207f416182dd0736045422e80d5000e133c276803d04f61b0c23086870882359a230ca9f010a243a22ec5d90bc20b741cd811504c2174c2e885c50b6e1afc276849704c204e42df85b708ba07842a0445d8882347a1cdc1390102144a08ac399013e0e540fe83870586174c39e873b073617142db86bf000e133c2768115008a2e8c5d08a9d134a2e7c5c880f70bde333204fc5e5013d10ee00c8006813f04e42d386350bb2178c04f8d1f1a4a10ec2f0809f1a5a17642308d24813f04e42d385e30bc2176431a8235013e35ec6b3843b1ace04e41ef84cf0882140221dc44108b9027e09c83870b4e178c2f085d90c6a08d439d83950586127c6af843b013e1104358857e893f04e41c385a70bc20e5416185e30c6a118422e849f0566110469b4461827202041c385a70bc20e5416185e30c6a174c39d839b0b8a16dc35f800709da133c0c0876108c209ec3438ba30d872a8c04289108d7f034c13046bd8d761a4a22ec73d08ba1af42fa85f117bd1af639e873b17f217cc5f042dd827202042db82dc8d631a1c5d145a78bc6169a33cc7c7220119c61e2866f8d261fdc330c85510d9191e42a888485bb0b7487a4513873616dc1c3818084c3178c13044a18566127a22bc08701122402130c5e508ae098222ec73d0e761172230c73d0e761182130c513070e0e5416185c50b6e139409c80810736133c0c08261027202041cd85c907322d6c54f8635173e021448780cb094217fe1128208894312845ad45138b6e04e4040873d0e6e172411a85128b4f16dc09c80810e7a1cdc2e4851388a218fa09cc5e50bc604e201bc73b0e6e00dc60c85f1167912262df85b70a82035429d43e987d2012439c827b07d21b745d843eb8e7a1ce401b8c130dba2f3a09cc5d10e721cdc09c86fb061e202464c85e10e6e174439c86fb061e202424485d9070e0e5416185d31a4a144c1f5848d899e127a244c7370ba21ce437d830f10121be42ec8d2d070e0e541618d1f0ba21cec39c85bf0b6e349429e848d0912133c65b867b09a234a435d8baa8aff44f40d845019ab206c227ec5292271128610080a08273178409c448ba24207da22bc73b0e6e17142db84a082e344ec3e74139870e0e54161848b0e7a1cdc2e285b7071e1764129863f041610e417a8311022e15fc09c813501aa13b4267827b02e2098613085011acd098627e845682e32d6c5d48a9f174e0d3c13081850af205c411d8793107a1f0a2bfc387072a0b0c2e9851307d6133c24f8d251af634f466691010f8e22046af84d10fe5122e2f08c99072a0e1c16185d9091632a2297c2352215128625084e70d61140662c8d5c89fb13242688cc8899f133c65b87d9056a34621f6c73d0e761ce41f644579ae2132c66a41798e761cdc01b817908ae17cc5f744d58dd24554241449f8e7a1cec24f8bb5173217c45cd44cf8fb20acc15c8cba893f1cf439d8b09161617bc57f448b994a32bc39e873b0b8a16dc64884ed057213445d58ba90be217bc0b74487a23e06ba230cba9160a17c45d5445d965e2cc42f78b2088af1cec39b8179168910ee1ca83870586027c13d440d9096173a1f6cc1d167e17d45f543eb8ba617242e290df08210fa639c827b17161b6c5c640498dc21b7c02443d18772240c044890a877302140438a9486e700d4131806107b90cf633785d6867709d40654325821e03ba08ac04102290c7623b827d01990b76233845085b311bc2af85cc856f1cd432342ad88ea032a134c6790ace1c52097c73905da19d43694093812604ba11cc3270e1908de284858f08d217320a8c61b077104b60c580630ab2054204cc187064601840a840958caa0e8c06984b3092901be16f85050b5e0dcc08440498e6e1ce404a89e9009201bc00b831d0e76308c472839b0b6e0e1c2438007170e034c06d80d11812) (q (ReplayFast.packedGroup 6 0x10e40f080e3013601242d640e3873613c422681e10ea234948908399072a07dc68484390c9208d439e873921ea187c2118b1b01c6201c86a81ad1322006c074409b83c2026c6a84375839e06b2167c3df0e761ce41f685f30bde2d0a0fac1db0341078601b83df0a8d00de050803703ea0e6a01bc0372242342405090f50866003c64140e3883a106c309851b225e35fa050c73d0e7217242df861f1336187204dc73d0e72108c2128623044a320a024c6131afe1d4416781e11a4900de05085ff0092026c89791210bda038c01b838e81c744841cc83950a25028639e87392246192204dc39b01c616fc2db853b013614f204fd12505090126024809f08f216fc2db912f0a7a0e54890839b0bda0e64278875103ee0dd41ca838705860f2c2464049809202841f4d121044a0e3e68a800f19190c4e3a28852813f012404f8d75071e0c4c6c1438f8092027c8908d151b0a1aec2f6873b07320e541c387511a6226840fb82c3039e2c2a04fc5ed0e760e641ca838f013e35c41f48d6d0d760e6c89082cf1a0e0a9c69d829316fa0fdc62681ff03a62bea1f4c6490e721cdc32980a104021bea04fc65b0746027c2eb42cf8b9216fc2db90f5225e10dc29e814f861e17fa072c1c912c500de1f58036809326ec1cd814f15ea13c201bc0e5009200da0a7c6490e7a1ce489186d909120004890839b0bda19241cc83950bfe0b3c1f4814f07d6144e3a881f687d71cf439d873907d6012436d8bd717b217c458e43eb8e720fac28985f116761b7458b45138e761ce460b86dd17a1053e0a787d313790fa61ca83870a26092c1f447d38e6e04fc05b87d319d926f639d8737183201245ed49bb8c26211489589bb21ea108c20f49bb8c921cf439c912300921ce439b8bc70db62f124dbc84f078926d60b0808e93671f3414346e98c8e1ba24d8c3a1052926be00d83da935b034486f49ab844a081a4d3c3470ee9252e4a585fc934b149c24149a19a6236141598d46933f0ac4877499da24a0a0a4cdc225086d26663ca85fc932f076c4c949958e9e04324c9c019038526464c88c51039e30ea4c8c1cd03a634924c7c2e70da926360ae833301dd262e32d853901aa12522fcc6bb0bf1261e1ef860c930b1ae4349498389920f1216ec2dd050526060ee8957038a068c170835b058925fe6668ccb073925f61a3892892f7133423f4979856606ba4bbc2b9035d25d62ec85d692e714e406a88e292e30ad4143496f874606da4b6c33104da0e724b5c5e307b125a663f8c7d0739259e12b918e92cb0acc14149638512068a4b0c1f10345257633087a492af177c4ab495b9eca22a626688a892b313241e1495783ba070a262c4c50e3520a641487e092ab07bc14ec29d0345254e24c851b090125460688fac92970f7c26083da9293008400f8edc928f13041e24941801a378a49fc40702ed228e22388a2927b0b9c369491b8cb6125424983b30a66246a3f7c4410fdd0b2e21183b2858f0b2c1c082c68fdf1fbc1e0493b8e0619a249cc2f5220124de11a81b092630ad4877492f83a206ba493c3f50769248e06984ad092924862588176923f0bc4369491d83e61b4a48dc50909d9245e29885330b99244e069849492230ae488b490b895e1692472c0d3092d238e32d84968183030403a4815853e19fa3f6c47f103e206c89587ed083a20541d748e188821fe41e248dd85120a0a46ac421119345d424048c38f960a1a456c7170d29209e294882691570ad443b48a98572040a453c3f702ed229616f874691470fc41ec48998bba0fd41ec48858bba221244bc2b903612236211885a91171e4c1be41878cc2061a415c43910551fce3f9886e910b0fd41ed48818ece0f0a43fc4230932169243dc39f0bad21e6009800b1bed21de149828290eb0f7c439c49902ed21b634985f5035d219e1f183c290cb0f9c1e1485f8fe6173a42ec44121ca107242dc3b50b4a0f7c24c88558786213e899847e909b0b8c162484b853a4622424c4730199210628c80ee907f0a840d2483d8dd6175a41cc7210c7109162f2824503ae070a3e2c2830cd61e443e248378862169241ac49910670a2433f483187ca0f0a417cdbb001a3d1a416c4c9099a3d22415c7170c8120a626084390299209e21091750fc1205e23f911b050520561ef843907b1204e1cf91ae9023210c402c8690d25200e2b086449003127423f47ff82a601f23fec6430c711fce411847e8fdf10741ef87eb88460ed23f4d0db0785199e33382848e8303443a047e787ee006c02847e5883a20141d747e38f82203a347c7170d1d1f8629484828fbf11041e247dd8c8a15843c441878d2a120c38b851b0e0104a60c3812886e7118c1b9406f831201ba132c18704c91d0e18f874285fb1ccc17e47db8746205a3ecc18722d905461cf815084731cc411c42cd8e660b320cfc73b033d1f561718a0e8f9f1cec8e547198e5e1c6238dc72f0e351b0639986c08e131cc438440bd831602f205cc18b017104360c4810c8213062408441078312041a085c18902151c2e398870a8e1f1cc438747078e621c1a386c7310e19191639a86448f7b1fac3de47c3907a200a3c9c83d0f251f063ee87ce8f0b1f743c2476f8fba1dba3c1c8310f051db6418876c8f7f217c40a47b990be1f0200ac87900291ece43c882c8f5f21e43ea47ad911a) (ReplayFast.packedGroup 6 0xb444458172968b06340c786e10dba118255ac18d031e1b6c39bc73715692d0e2e990de96830f8c4404b3f801e004c2134b3d93421caa59dc59302f92ce617686770dad2cde129820a966b0f6c234814c9667058407e4b2f8cae1c02435cae90a5621aa37fc6530e221bfa596c231225210cc4e6c621139a1892595c4b10b4926be08e82848f930fdc4d7424f8f92207c1428481051212640784241849e09041ce4093844a26ac2ff839f086601e4049807c96530bd41044b2787e605da592c4a702ed2c8e2ed887a9643194c38886fb163f18cc2eb4b1d803e029258dc5dd07ea183258cd11110392c5640e882521aa2c4e3e08b0c96230aa488e4b0f832606344e94b0d83620a1c585c2350e712c262f2824d0c79084e00d8212960f133488e4b058992132c66941b985ea06e2581c4cb0562447257fc1930322013a57ec193031e454250ac19314292bee12980a295f330cc0e68cb28cfb1b1c33e4af78bc22bd632c85d695e70e4c1cb81ff003207da578c1090e9e1d322b7c36906d615bc06c4aef87260e141624aed85d20b840e24aeb87ca13c210dc21b107d2ba6295848295cf0ff400d83d895cb013c02a8475067523ae48080f511d513be02a804f0a1211d42e6440f85be1414085840f017513ae27785b309d52b8e1cf83a10b7616f42054ae1874211a422846c1873e0e842da85b3081506ce171826f036607f22ccc2df0d810ede2cc8180866b14ac240422f8a1e141c1ed422d8bd600842a185410b1213740a64229845e08a41ce4227844e08b41ce4269866a09a206ec0dd00f908de1d083c7046e0ed42b283b695bf0a940d14add82a21a0a56dc5e923612b66265847e958f12640764ac582a604ea561c1db0032177c4ab81a303ea2afe0e2835b05c200da55ed18b156d2aee10e82089573462c1ce4aa5842a2a9255bc2090416086c10a8aad84920e72552c21b0bbe077410081c106a6068c170839c95473a0c539c21d14e52a760f88a97843e0682549c2e707392a3e2ed91b094e7081c10488c314e52a2e2c586f50e552a262ca8a8786be1caa541c59506b21caa11bc2370b1e0edc28385cc85b3161c16c4a7d843e1892539c21d0fa229cc53e81a491ab149c46a4a7f8a4e120253dc209040e06840d28a7b065229fa53ec32914f92a06461839c94ff0d5453ec26f073929ee0d282e9034129de0f681a094eb0a6c0f681a294e708743e882e90349238e00088e3092a141c27649cb8042272a536c1db14d929c600e85e504b2071a537c5650b9929b60d08331034529ae010814c94d309340e34a618a1a45ea52ec2e901dd295635d88510bf9293e17189e4946b149c51a4a11849600742f28a1100e10cae105832b040d09de11f8277040d292e525832b149b09341034a4b8446082251ec1e7132509f62f28640819711dc13e89ab01950b6628482d8946b1084514d1750905288e12681c2943f09342454a1d889605324c7c98f0d36175a50cc223142f0c241044a15844a01e2507c5eb0042283a508c1c3040e0d4c17189e2941f070c171820b06a627964f2820a941b164c0c04a0b8b1a0602047c235011d27a612685e513d22724504c357030127a62cb85990c81279e1108208840708d410149e5840e278e139832b07392786125801d13bf17940e149dd83ba177c30749db842a081a4e9c01d13a527666598c3313af064c0c8801903b6013a4eac193031a274e12580a293a3132c89b49cf8326064400c804e939b0cd430a82690b4921463fc8850939717ac1ec49c9849a082a4e3c0d3096216940bb8493092a10142c382d8938b040c1e289c38ede1fea4e0c5e10e3e1ab209bc3570b1a04dc0be49bfa1aa436c1e1868b035d26f649e869b0d46175a4ddc50b0da926862ec91ae8f9f0bc43e749918de208424b6c59106be1aac395496384fa033a189c1d10bfa0c4c0d7456f8ade0422499c65722d524ae12689aa922f10cc1da48c3840e0d54104489b8bb2192c31e427580fa01dc13a80cc90a716ec0ad8811895a202607880ed05d645ea3e9c4350f47192c310476b83ca0af40e24037806e25b23a8c037122d0b6601b82d8846f00dc11b45cd806e17321cec03707391cf610c82068e7700dc10381c3038e0864171839c8e730bd4105446188c22b5239bc11b14951a1e3e082848c9310e41e046238392068a2f9c04b00f117c64ff80f5126517be4f980f7125517268ee871a8b7f295c5648119179116de4f68a8f023a2a222a3c0bf00a1144e187820881c7108421c80e3029913c626882b902dd12861588282891b0f7c1e0448985ea230a230cbd30232299a1f6c0d30ed50fae294848087d300840e243cba1fe1f2c14143bd82a60344078439b82be08d40554399802e25ba07ccaad153603e44a143958db62ada1c7c441119d0e1e34383bc860b00841ed42cf856a20420f0c6850e3105e61d0918c81d30e842eb40e38982120a050c01b0742459a04dc0d323190126159857e806f13c405090f50866108c89081e107320e543a881f7009210e401b83df0136038c0078c7281c700dc1ef84f108720124890875103c20e641ca81f721ea108c324809b0e7a1ce430f8201059e05e40e785ad1632184c18d834507d2202408b830522ca1e8c444889b0e1a166c38d409b872a0e1c67885ad0c26345423082c319ea1284687404989e2)))) (q (q (ReplayFast.packedGroup 6 0x60c09f818d155e064c48a819113720dcc54d87330a0a09940a3818f02ce235c37f8b7f016e0d440b58bcf0b0a04a422c80850292098c5a5861708c2156c41d88930e1d05263a487470a46052405c4167832226e41b98a9b0a0a1ccc1328147032624540c68aaf11ae04fc0c1818f071a17041bc8bcf15e209ac232816b17a60d440b38163069a0d2438a80b7081e2d7451986eb004a00cc01a8b171782198c0d94379831a2abc09f818f06f20d441a680b70c5a2d721bcc37315361ccc1328129028e064c48a8183031e0de4396878d112a2d2c0308c8500f61854230855b0e1d0de60c889b906e62a6c28287330252051c0c98915031a2abc09f8183031e098c12f8b4b16ba2ce430c862d08c22f2405b855b0e1e117c2c289a686e709940948147032624540c889b9027e171c1c9818316c20dcc61586d70bda2e145e7819f0c022c5c02b803318a50dce09f8b6104ca04a40a38193122a06444dc818d155e235c0c1818f0dfe2dfc05b872f06e62f3c135816b0e5a168427f8895179a1c3c3398bd286e7235c5be42658252051c0c98915032226e40c68aaf11ae04fc0c1818f06f20b4416f82d714662a6c5ba86a1016e16141b986750cee11845e6855b09fe1c3c132889300c2018c41d8b4b0b7e119430c8bce86e706444dc82df15360b4451988d70b8e26f2094c1911372235c2e3865f02520b4416f8a33137a2a6a094c193122a04a45a58263028e06444dc813f03060dcc2d485a10a0a026454d835d16c20df21b9c38d0b82197c2b78bd30e2a064c48a81291696018413181911372235c09f85c7031a063c2e5837317821f642d185590aaa0f742df8bcd004a00cc1d88b17082612fc32d86628fb3064c48a8191137204a45a5837317820184131865f028e0634557813f0b8e060c04c87b50f160d74019874f162e04243e7816315361ccc1be456f832624540948b4b00c2098c0c889b9031a2abc09f855b16f62a6c28282df0fb2058c2b74b7b8cbe064c48a81291696098c5bd8bcf0e62051c0c889b9027e171c1c981830dae2d840cf8601162e2f0416d8b5f06f904a632f8147032624540c889b9031a2abc09f85c707262ce423087310ab61e341bb826704d62c5c5e7819f0c322a6c5e4850508be018c06c81290f1605943a781088f1b2ce42308193122a06345578b7b179e18645e4845f00c61e3429180b9010602145ae862f17951e360c98915167211845bd8bcf0c322f240a3878d02592dee2ad8731028e064c48a81911372063455788d7027e171c1c98183031e2bc42328a9b0dae2d842f683f910c2218c2b087630e5a2dec1688b1714661f3c3508bc1016e140c2c287889673051c0c989150c2e186c5e78bc900c6156459c878d01b12ce60c9891508ca09ac4014147827e0dbc1b88323028e0c7c1938b4b16ea2f4c30b8bcf1712064c48a8465032226e42e380bd07ba1d8c27f850510c22f3454d82b70bda2ce25c4c193122a064401389b8970f1c3c22f89a6970b09ac23291589707063c0c988f7148a04fc131826b144e185c5314b7f8b720e145b4872a96ef185455a4707827e2e0437f865f031a063c0c888b716ee02dc5a9818d031e27d41a885790e6e2ad42a68b7f0e0d2e0637f865f027e06340c7811d023e22d45bb80b70dc215dc1a28ad1140e0c6c3848b7f8b922222568c191031e2d4a14bc18d031e04fc37f88bb16ee02dc5008343129e197c0c182f9168a0c0433a8a3105ae24a48d4829694c706340c78a6302322b425becb6916f12dee01982db017a051c3964b798b8e0e4c32586d496ef16e41c2872b0d3a0c8254dc13f15362f42230c13f031a063c2304b6d868a1c625a4c21f04092a6e0c6818f169128ce09f818d031e2e2c54d811b146504fe0c6818f027e2db42ff8c6496db08240c6818f027e087c5b64b738e3e2cba5b8c5d910f52dbe21c90d896db003c66c491983260634565891901062db25b5c64b0bb218ea5b4c5e106412d9e32c84e1092d2d9613586448fbb09ac23287dc914b14144524ad783e20682514c6c70c111b7e514841e809313240244395872a1b7c36e8ad6872b0e545574995932a1de25b1c18f031a22d40c8892509f214144ff869f14091d4e181810c82d705ac232826b0e8e0df40a4876300e61d4c0b0810882d709ac0b54af184d6141416f832716c605ae0b5816515e12d8e193855b08ca09ac28282df0e8e058c0374b6191ae0634557818f06a20d2405b86a117152d7e039850316ad2d662e3818d05b60b5c5428a990cee1f3a59ec5c70726063445088950e321a14369865f0ce62d6234fc5c70b720e4c1c2869f0daa2cf43694b5b831a231c0c7833f068a2a8449ec6a1016d1c2e0c681190326240c18c85c7072604bc36a893d168e2b542f6865f0e1622442b083f88d43171c2dc8393070a1a8436a8b3d12792d663858ad496af00d40864b558996120a5a9c6750ce603ca3d9c67714b5134e3bc87b309a52d460c6818f023e047436f8a06969f064c0c688fb04d62ac25a6c18d031e2acc08d8a488e6f06340c7873694cf064c0c688fb08ca1164558862b155524b60c6818f032224b408d894294cb064c0c1818f032229145338a6511ee24d453182f905fe1cc416f826b08ca1cb443186449693299408c8ad2968f04642ad8ad4929f06340c78191129e046449a488b81ea) (q (ReplayFast.packedGroup 6 0x63c09f807b017204b4500819311ee020c516808514b218dc05b872f025e05a40b08a450686064449a85c70726060c0a48167153604c439f874d23ba1d3c38c810b0d0a13fc369867314b5059e28282df0ef50526097818f00f60634500819311ee04b40418a2d027e05a405c8a450686064449a88bb030600cc01a8a1b14a2052454d873305be1cfc8ee81670e3602dc3758b1e825f063c0c9807b11ee0634500812d027e058405c8a450686064449a88bb03060e342e086d905f21c545bf80b70e5e0a5c54d850505be1d343a78027021504b605c812d031e01ec522813f031a28041a18191126a064c47b88bb03060e342e0812f0db20be438a8b7f016e1cbc14b8a9b05be1d242918027017504be0c7807b032224d40c988f7004e04ba0b3c18f00f629140c68a01068622ec09f838d0b821c545bf80b70b0a1c6a0a4c191031e171c5a987ce825f02e4096818f00f629140c68a010686064c47b85c70726060c05d87630292059c54d86d3026204bc37f8a31185a0c541be4167831e064c03d88f7025a06345008191126a0e4c1c2840f01ea0b1451d4149831e064c03d88f7025a02ec3ad91dd0ec629140c68a010686064449a813f0d0a052454d840f01ea03dc0b28a3b14be1c6435580b6829302e40c7807b148a063450083431176060c098816706fa0c5451881470d2e05220b3c18f00f622ec09f818d0e5e30b405b86eb02931a742eb41318322063c03d893511760b4416b8a3b14621a840a340b9825a063c03d8a45027e06345008343032623dc0a4859b02ce02e405b8131036602ec3ad816b23ba07820d9c191031e24d40c9802711ed05ae0a48167031e01ec522846106361cc40c68a010686064449a85c70726060c3ae8763068e0df438482df0cbe1b4c54d413181721bf40c6818f027e05240b3807b1402058466b40b9831e063403d8a01032623dc05c8a590262020c31b8a2c826301ec0c780b914b211840a4855314b6063409f85570b7e166c522831b0e6204b45008343032224d40c988f71176060c4458a3b0d422a6c16f874906fa148c3c980bb02e6009401a80f714a2297c1e381308173063c03d84610292154c52d818d027e155c2df859b148a0c6c398812d14020d0c0c88935032623dc45d8183010a222c51d86a115360b7c3a48523017602e401a80590eb229420b3c461031a063c03d8a01032623dc52288bb027e16e41c286d90dba1c1409480b714b21cac04285e1064232ac12980a88293063c03d8a4508c20c6c398812d031a28041a18191126a064c47b88bb027e060c0a486dd016e04a452c80850b06222c4528a3b0d422a6a094c6d90b720e140c6818f027e118403d8a450dba02dc39585e11176171c1c981290642299436b869712e905260c7807b148a0c6c398812d031a28041a18191126a22ec09f85c70726060c3868889112622548ee872d05a20b7c16b8a3b153628c435080b70b0a1c6441d868509fe1ecc369412d831e01ec522818d14020d0c0c88935032623dc45d813f0b8e060c2d585a308be119422c85bf14c6296430c861508c205b4094870d112a1cb416d82d105be286c51d8a9b0c06189c4c74129827e06340c786dd013318ac05b407b827e0634094894f023204b403d809906d60bfc5ad8a9b0a0a05242308b470472223c3a7810d027e04a408c818d0326240c4a7812d00f602641b582ff02922d1c230823911262d7c56088910ac20d0454a833f154200940198a85036617b430283f914c5052609f8129129e0464096807b01322d6c54d8505031a063c1a280b706822a5419f8aa10326240c18c81830c5a298c23281490b6e186c56480630ab2059c4308763107602e422186371595059e0c9818d120611945b2414988ca018410887bb0de21d8c42c80bd056e009401985ed03662a1203dc193031a04fc09481191206063c39a873114c62b5430a8617159201ec0318c24825b064c0c6813f02520464481825f04d62a54531862d0326063409f81290232240c1358a63031e098c2db86191592185c5a3846106320e5411c889306ba04b204cc18d027e04a408c88c70632253c0c1818f071a170404c859d0b4213e427f85050a062b3c5668a9b15821a7c5ac80b70e5a2cf436c8b450ce61c5204cc18d027e04a408c88c7129e063c04c82d105be0b5c5508a9b15321a8405b814708c22d1c5a28239112622248ee81490afa2b3c3528b790e16298a0a4c193031a04fc09481191206060c41d84650e32298c3428b78828f171c1c685c1025e19d459787148133064c0c6813f025204644818319129e171c0c1818f0b961d24396892906fa158444a915d00e62d7c5608147029202643a38b470ab215542df810d159a185401283b114c6104c2f68b84813304fc0948119031a064c48183190b361914531809908c21c341ca862b0c5a0ee456540998326063409f81290232240c0c78617013216da0a4c18302520c6449481470e9215842918193031a04fc08c8903031e02e403080630b6e16fc30c8b6514c5051e0c9818d027e04a408c89030632063c22f84650b7e298c30c85b700c22642094c13f0726064c0c68183031e0e140c888d7155e26e448a814704ca0dcc54d87330a0a059c37f8b7f016e0d442c2816b179e04a45e5862f0c4e2d74190825f01061d2444587b9146608f40d382c28253) (ReplayFast.packedGroup 6 0x2ddc52040b384d6119405a4099827e01bc37f807b0a3e147404a8d7280df01ec09f806f023624b405c813f00f601bc08d818f032623c404c8a4708ca09ac042892d05be141405981610216200c3bb40b9831e064c01388f08167064c0c788f108ca09ac05940998326063c03d813f00de046c4788579010a24b416f85050e6606340c181070132284c05c85af0f1220ec3b283030f7e224c0848a2104c602f4520861501761cdc0b686db0e8e02dc1a6862d145504260838193031e23c449682df0a0a0e4c1cb86170e6e0b34517819d021a009401a81ff0c0a28fa05ec193031e23c42e385cb04c6019405e8427004a00d41d28a3f0c0a104a05dc107031e186430a816d0e1a1cda05cc07b027e01bc08d818f032623c4042892d05be1ccc0c6845f08b229045218619144218ac13180b706a202e407c4099827e01ec08d81070326063c4788579010a24b416f85050e6606340c180bb08be11645208a430c2a1cdc08486db0131042608d818f032623c40c1892d0af2041c05d845f1482185439b861902da00cc13380f90e1a058c447874f0215041e0c7854d0a961cdc30a8a40817700cc13380b5816a16bc3b280ba81f3064c0c788f10306168c22f8a410c3218540b687370e5a225438640878c3216dc19180610f6901be0c6819311f604fc0c78087169e098c12f85b715221864554845f0c5a01ba043c07b031a063c4fa854f032623ec042813f125a0b7c3998183010e02dc05c806f08be119422c8aa915622aac30c86150c5e16dc39b8a9106461c341a7897c80df04fc03d818d031e02dc05c857713ea153c042892d0a0a1ccc2e385b90726060c1c685c1070a064441d889304721cdc38a8b2f0e02196c03782c509d203e205cc38d0b821b6438a8ab4816300d42318994810f01ec0c6818f13ea153c0c988fb010a04fc49682df0a0a1ccc0c180b1010e17b432585c51561021e0c6819311f6171c0c185cb01722ac43158a670c5a2aac3b485af152220641818753010e11145ab80250776104455340b983061f72058c13f0a4a01ea042c07b027e171c1c98193031a060c0c78191010a046c2a7811d11f6250c4608ab30172041c3e786d7033e2a9c2f680b11562140c39a83f910c22d7c41d82d10aee24f4519410780f604fc042811b031a047455988c10a9e063c32f86ff16fe2b4405b87370aee2ad4193870f11124774083836d0e35041e32f8085027e01ec08e811b031a2acc5688737064e153c38788910ac222248ee818f0dfe23045bf80b7156a15dc05c819311f6171c1c9810706d61c6434286d50bda180c05882b71561041e32f8085027e01ec08e811b031a2acc5688737064e153c38788951126063c37f88c116fe02dc39780b903061cb4083834b1465041e0c688c10322250c0c988fb0b8e0e4c5af8aa70c0e1b54351898e817301ec09f80850236063408e8ab3118206444a1819311f6153c1c98183031e0e1453c82db04ce00cc05c865f0dfe2dfc56880b70e6e1cbc55a83270e1e316c44a872d069628cc4e782c0817304fc03d8085023a06440c6811b1286064c47d803304ce2acc46085c70726063c36986d70bb602c405c80bd00c2018c2db8aa90c36175c39b86970d361a6432b839501f2335a05cc18d032623ec1c985c70dae02c42f68191128600cc13382db0ebe1d8c3a78861056e2ac43008109154d02c6232846315621804553408580f604fc2e383930326063c05c87070dae0214058892d11e2041c094846508c6291c3008a3e8253064c0c788f1142600cc13381290175041e0c9818f11e2284c01982db031a27d41c985c70dae17b40b0812d148e0fe44308073020d04b60c981910c02015c61941298326063c4788a130066099c16d83930b8e1b5c2f6875f0ec61d3c43082b7148e180451f81098a060432058c3930b8e01ec38386d70bda02c4342813f031a063c08f88b5021227ac094864b140504a60c68191031e04fc03d811f124a064c476803307f2215c43091dd02522d8c05b86e116d904a603982db0219021609f807b01720e4c2e387070dae17b404287cf025a064c0c7892d11e2291c0948a3e825b0e4c2e3807b0e0e1b5c2f6813f032606340c78191023e23b44928a0313ee04a6135846507f2140c01a88610ec61f0c05e801107dd042603d813f031a063c2bb8573016e1a7c4ff40b9831a063c5a6811f140902c603d85c707261c1c369408580f6171c1c9818f010a2924383819e810b01ec09f85c7072606340c7811f140a2e040cf407b827e171c1c98193031e01ec45d8a4511ee0214133826b1436298c0588a9b033e180c5b486d4816301ec042813f031e29140c988f704d6298c05882671436097c5168377031a28040c88935070a141405c810b01ea1f5451d40b980f602145c18461031e064c47b8263144e04fc522826b14c6186452b855708be0dc41bd818d1402060c3b9874f068e1de438685830252296205ac16102d21df408540b1831e064c47b82671436097c5168263144e064449a8393072e009401a80b50162294430281ff03fa08c412c8c5e810b06340c7807b1402064449a819311ee291409f80b9025a05840418085145a296431b813106de0c54518814715361414084818f00f604b40c68a01032623dc0418a2d010a296431b8a45027e02dc0978169068617243b84131831a))) (q (ReplayFast.packedGroup 6 0x16fe18d91090ab116de0688f988b57034c83545a9824e1e0c3e645a38d76134415a86708b43134415a89c48b3f0ee412042db85b61032246d0db091915660e785588b3b071c17181c28b3345144544583860221aa2bcc0bf009d15de28d809e837308d40dc456f8e3e18ea2b0c005000215c47974559856206ba2abc005000215c47ce4553857a071a2a7c0d11f7105be159816e8a9b132c89a84628a8b2c0c2a1c2f5166d14961f18dec8a47070c0e382e303fd147e1548a688a3b1f0444344ff87ca0f0227cc4cb0a5244da252c4cb07891286129820688ef132c58c8ad888c7132c1e144618b6216ec273445f873a26242e384e6886b10d42e6445987be130408e4445839e07346d8442782a603b2209c5bd0aca09d2207c075109201f2199c2a7066603b21fcc2eb14c10fbe0c7819300e90e560a2812486630ccc198839507160ccc19880cd00e90f2688d847e81bb108c06e43c7885a032403c415b886a056c03e43b982b2088403a43b78492071a1cac07d08e601d21c3c6bb059d0df61aa81c686f30e7415e837886f71c7c37c437983c607121bbc36103010dce0c8818f01d509c613880cc846708cc10b839c86e31c5c3574211849a0842182c92b06090dbe294841e86db079c02a42cd85620b321b5c4c910bd0da60d88365846a122a17fc81d1356435417f434f839e0d2a1a6c10f00a90d2e15c81af12ba1af21a3c29312c902f61f180bc868745dc0d64341a2ee11fa19fc16704fa2a4c0a4432780360ff41ed4323a3aa040218dc29309410c6600d9166862f08d44d54305860a17fc4d582f5046a004c76f910b05623b0a182c0131db90bfe11a837485fb149c309884685f3103415882db8e8a0b3687782c3961606c215bc209052f230c188427d8442285a133c3010a564472132c53f00dd098e180852b013d097e10b8243040d02d627f80b4847b007c471423983120bf2058c5d901610846507918483f708fc4ed41f98bb628a20f0c01d0f0d06ce25e8176833f07ec1c881f88307100c592416d843e29ea0b5ca1114e105a62ed876a82cf195c8b441498cae27020a3c24d04f904fe2f2896682630d6c3ea412f8bd629aa096c5dd15cd04a61b283b6823b17ac182411b93ae2b0a085c5150f9d042623b8962820f0d6454540f9937e17f205ec49d01772564264884e8173146c2608496816f07140e381d903ae2ab2059c3a10bd6175a058c64b0c1502662578176810f15142d88542810b13441e1407b865e1bbc38a406f831a063c09f807b00de047408f8099016e02c4042859b0b3e15d44fd8087140e0c6c38688910ac2063c0c9818d11da18ac5b28a02810f06340c7813f013202dc03d806f023e047405880850aea27ec31888b5107a0e342e08086816306340c7811d023e22d41c685c10db22d44043cb7f0e2902160c6818f027e026405b808500f601bc08e8191023e2494282819311da1ccc0c180b106d20d044f780b3010e281c3868893107611943168a02810f0214399813f00f601bc08e811f031a06440c789250a0a02c41b48099016e0d044f780b3010e1ef41b6819311da060c05d89f9017a02e42db40bd80ca084205dc61b041102ce0c6818f116a0e342e0854d0a92281c4fe8633107a0cf438a40b1831a063c09f808500f601bc08e8191023e2494282819311da1ccc0588863016616dc18b8263010e168c2a6854b140e27e430a86451405021e44a818d0306063c2d7870d010e281a059c18f032606344768183016616bc22f846513f2186450140b3831a063c05d40b1810a04fc03d806f023a06340c8818f023e249416f819311da1ccc0c180b30b6e02c405dc54d0a96281c30d89f8816304fc0c7818d00f601bc08f8183010a1ccc08e819311da064449282df016616dc28280b1140e02e630b87dd140502ce18b82630e5902c6042813f00f601bc08e818d0322063c08f892505be14140c988ed0e66060c18d870d0e5a224c13582631076280c2db845f0c3227e204cc085027e01ec037811d031a06440c7811f124a0b7c282819311da1ccc0c186e10aee0d1404c8a070a9a0c6c3868893112a20ec396845f08ca098c4fc8a030c3216da04cc06f068a01ec2bb86e1010a04fc08e818d0322063c08f892505be064c4768733030602642a589f90c2a186c50185b704d60c5c2624099827e01ec037811d023e021c1a285770dc202140c68191031e249428287330726060c1c2876923ba1c643428689058a27ca043c18f03260634476845f08ca27e430a8a0280df0214399807b027e064c0c68183031e24b428282df00de1bfc04c811b0a9e23ec4608b7f016e15dc058807b031a063c09f806f0dfe026408d88c116fe02dc2bb819311f6153c32f8085125a14143998183154e021c22f883b0a5a14a420a841710fa35cc55585990caa0e1c2eb83c91ad1021e03d813f0132046c0c6818f00de1bfc4608b7f016e15dc0c988fb0a9e021449682df0a0a1ccc55480b3010e06340c988fb03062ac42328994816b043425291f90ee502ce0c68193004e23ea04cc13f00f624b40c9818f11e2009c0c6818f027e01bc37f88b716fe02dc03d89f50af2064c478865f010a24b416f85050e66060c04c80b3148e02d41b882631442186430b8a41170e1cda05ac18f030624b40c988f1031a27d42bc80b3148e0d4405a845f01f2) (q (ReplayFast.packedGroup 6 0x346f847bb9ea20acc2b0800500020d243098f53235e3d3c58a86728ed3178c3b447af899a12741e488aa8f0f133415a87110f0e0bd44b8911d0f8e146c43488ad0df11e1e00287799642082a3b4c7870ef21a6c06c8013000a1dac7fb82b5099a099c2eb8ff90ca63fd424e847f104a1f044b880110ed11e1e3bc869b0efb004c7a1477981b217ac4504765856a133440b475b800a46ba3a1c7110d011aa610d8ab88607334c0b642df85be0c0a34dc5e302f700142eb83a502da087c068817a8be705b40688cb081cb1334072847e8b6f08d444d40e5856203920bdc5c10b9616e41f78209086e05ec2cdc6ef0c4914fe7ae84f7843e1c721a4c5cf10460d2224dc82313490fee000898087ab0e141c683d486931f8429489248557087c5264239844a1f4a06ecd2302d9036606e80d90bce00142eb86570556045c043823900260aee30990248557184c3c3417b82da08e42e0853e81b303742f3800101b20044009800d11ae05ec73c8d031bd6056e11283fb02b60f1c15d85cc82f7045c043823881b3037406c85e70002004c00685b70f8607d43dd40dd8bce00140bd85d70ca2195c06c80dd022e1a1404380130556045c00286130ce6208c11c86030efa344410842ab8c2608e481742918a5223241b7417b81ba179c00285d70cae036408b808705220aac0bd423982da0e140b6821b109d05ee0098011004a14a42f380050bae194408b868500020aec09a817b09360d24158859b02c22a8434d86a915a6053456784f7087208e421091711665166e7748cab02d9126e108892b19090d264248d2702d90a462f380050bae1944009800d05220aae29488fa852337bc629816c81bb037400980110bce00142eb865701a20a4430987bf1f410a463098e6e81bb0034009801101a2179c00285d70ca20a4432b80dd055600042e7885f108e0a0426083db07be0ebc211834906bb149c3f24349846217cc3e842bb8bce1d92155ce6b120639ba148c49d19d605b47ce40dd8002373c6c5875b0462037489440d98022004c06c869f0f7e18c206cc7790022004c00685e7000a175c32b865101b20a4430982aa8523179c00285d70cae3d4c66b816c81b3179c342849b0e86127449483010a56098c19a91bd05220a3440f88250efe220c3e08125050e0d2415d87d70f5e0d7444e80d90f52166c8b086e48e8700047ae8f4f03ea372224dc0010ac220640fa870685570c0429580130022211487f90ef11f6211c3bf87cb0556126c0928743050924a60008f531ec207d46e6492589822dbc0a64803998e05b23bcc8e30bce00142eb865110061de448ac6131207149c47dc49d108d09961c285c1071a0c4413248f1843e0692471c5e711af00148d8478d856a1e32460c2b1056a416245bc0010af122d614983ca8f0f034c3c348a581a63e1a450c00104222bbc534489f81a23f8244ac0d11fc5224e0688fb0912303447d54341912e13341a047b99a5629cc747423b899a22a444b82b915d21a540b1816102ca06bc38d825d113e1ee411d4303821a0c0c45040e5903a209486a87c1035e03944b2488f962a11fa3c9cd410f25222e0688f3e911303447de48338d7220ca443c0d11f5d155e24e855690fb325c5398e3c90c730e45398d8e90c303446e8485981a23e8a42bc4cd079225c2427c31100dd07d64eb81f490933fdc3288ff4907b3bb48d88eea90771b1c33f481981a236e2401c0d11e811fce10e871c8fdb03447cf47e581a23e823eec6c70d591f663a282c284db14b420f41f594da265c0ed81f5038a068c136835b15da0e723eac95703ba068c55f81a08c47188c0d747cf95da00da3e1c0d11bb11eee355911f0f751efe539821d07dd1ef615181a48f770ac41e580e5035d1ece340867b05da26ea3c9ca731d351e3679f82b11f5d1e2638182890d011e1e0688fdc8efb3fe47fb85e723611dee0698f7a8ef3034479e477781a637123b9c20b05ea0a1a3b8ce790a5f26ac29785fe8d8b004473c44358982040a09ac1350d8910b621684348ed703447c8476985ea17fc73841b98bfe06e44d545a98b520a1a3b2c4e314390de611f83788ec7034476c437984920de23afc2f515751d760688fb48eb71fb426083db029a0f7c21c87e4826b000459b8253089a04d4055475381a23e5a3a7c2070a5f0bd4297474d899a0ad43f986bc8e93208c43743fb89b60fec1ed47478d7613341674737899a217a362c001089a2cdc362825301560d5c59d473581a23e4a399c0d11e651cc617386d68e5b02fc00090eb0146082c2cb835702f91c660698f66899f110426787de8e1f3d2c06a8f2e8e1b0c34105470b81a63dc2384c2f5046a43e488483748e0f0344798408f82c2023c4d5470581a23f1237ec0d11f491bc61298001041602ac17a91408dd7132c15882f90cc61fec41284a50833106424146dd887202aa36dc4cb0fc11aae06980d11f511a960f389e08d47040c08f82868d43034c7c2466f81a219ba31bc0d30c6d1a7e0698f4a8d3b0f8c23146898a520f8c2a6467584a626aa339c49d07d5192632490ea8cdf034c7eb46638e8a2c4a322c66f010918de0688f388c63034c72a462f8b2e05f2316c439128d18ae069907e8c4f127456c461588c644cc56c4605899612744278462855b013c15680548c070ac4300c7a70f9a2c322e2c1c91445) (ReplayFast.packedGroup 6 0x1476328883b126a0a2438182850a3a1b9a352d01d0236389233ec52b06020cd441287c1050e03ec8de45f3a0aa407418d90ba8ac3194433e415b85660fea06ec15b01ba17cc00985608a7f1c4431243038c9618220adc0dd02b60c0c29f43d58e220f5229fc15b01ba004c7a243d5844a1892181ccb902d9056e3ae815b060613243be87e1103a436c41887df032a1a1406e83d5000a1a943b5865f235e179429f476b81ba1e1c24e866305563d6a352c19501ba0f543b586a5093a223a3bec75d02b60c0c26480010a521df412685e50416071c17a8b108efb03743be478781ba00047ae8ecf13aa05aa3b5c00513411a967ae8dc90d4a3b3a3aec3030566056c26487d686071d7406e83d5000a24cc181476992663d423aec0dd07aa0014499871b80263d42331c3e3017509fe264827e8aaf436c86a83c10ed206b2191c49d10a909260088e4a83cb2754125807103c2081c18681e513c5056e00980dd02b6269a06ec3d502b60374008801304921cd43ae871b1112258c3d3832305562162191c2b9112e06bc11a81c909161f44730424984920374009871b12c61f3400680110c06155c1f1861506461efc15589908aaf1fb415a897105060bd4144820b049a227a191c01301ba0f543b5859f0aad0436086832287f7198c3fd424981ba056c3ae871b01ba0f540ad83fb12fa1e1c124469da0a6414426682b510ae194c388847f05ea207437d88691159167e2f2875a87f703741ea815b0ea6232416fc21f0a25092606e815b12fa1ebc4b340dd81ba09241d585290a99058e26582b50756258c2a684630f9a1fdc4b89143023e040a06ec00d01ba069c009824900022b6440e90db0d3a11dc21c816305be17944ca42df849a226a0b1c24908ee110456c881d21b61a740068011000a0f5406e8adb0026045c0b18ad9103a436c04283e1001a0f5436c858082c7058c1fd918b1af23aec717859f1e49058e8148df10d4a3baa06ec01301ba1c6c006801104922b6440e886923aa0f5430a83e10db21e4c0b18feb02cb345c551416389960ae445486950d2604040b2816305bd1e4e3c990048e370f54002893281bb004c006824915b2004440e90db0d3a208c1ea86d901ba18541f085810c06250a2c0c47715b2207443491d50996215c15a82fb0d2a1a4c080858105bf0b7c38d40dd87aa0014547860301ba3fca3b9cd65203624f485a424984921dcc1ea815b000226e42f2824d1a6a29a410581c3061a293a4dcc15b20692626340867b05121ae414188af915e1a4a124c77307aa056c0028011002626e456d8989049212743c388c284930ad4266885708fe0bd440e8825041601c48ea87c10492040c14181610512328c77189971c8526e67f78d1d14e63a1a4c7c2f510ad1e1e32987869313359480d918b03f62adc18686a8928f08fc39e4903861a0e72414c8291c411dce009801102b61dcc15880130022056c2978c7b02da39da461d0191ac229cc75747739a6a240a13fc3c908fe207441290d50f8209fc4b246238d260f7c35c860e87ab251c00983d50c46251c009898e8c47056c4a380110026188c00089630c0626243e6824d0bca1dcc53446238ea61efc0688e6484ff0a2413f8622879313241e49100911f0fec461888f06051dce1548772934f3d24661816c932f068c0d281d9044d095615f8255038d06260c2818901f9265681c8e0b03ea4002443ce8d22523fd23ead0b320a240646b087d48fdb1fb4443489f8ed622444b088608fdb227c1fd87ec9323034472f43d587aa1cd24c7c3d50ac126261ea876a930f0f7c23143d581a20f524c0c0d11f9d25f60688fd292cf03447e8495d899211fa4abc2a512c23892447c4c90566223a4a3c947022e1e224a3c9470e5a004c008895d12c6255c3018ff9129f34bc4a749579a8a255c80349638ff2208c23183ab15b125767a98cd714e6396a4abca731d39253e5398e90928f1cb40ad811700260f5480e453f8a7e3d0a4a1c7b91fed1cb6309889c8b3f02fc2cf872c927b177c3ea49358ca21b1c33d49039d2a29cc7fe47898002292c12685e50416240c0e346478f96191c3c4828487f7177c1fd492d81f62ba23c4c7890dcd24a641682b504cd249615a8b0692070d4c18843d582da087c1ea48c999c605b47cb48c3996a05b47a148a183e21f4244ec529109f211c1d690e89053079c0f0451f8bca147a0adc47902b52066266834a82b7178c0ad417b899a0d3a0adc15b01b20044009800d02f639cc8028de50e6a3d1411285ff1186133408b82f51032401c188886b0772058405f8ede903317fc17a8f450e6a00148d79003093a14a48de8161026a3b7a0adc00d0026004406c800102f633cc6f2815b1ce5205e11183070411203e13c80cc900744c423f47d98a522094407882908411d3e3a782088ee3192c30647698392261a06cc5e3002603621aec5ff13560bd411a90fc81b31da406c82b106ba00440bd877081b3004c1ae80d9114205ec7f847d385120724883476986ba1da43ddc0130d3d1da61ae880285870b0c880435d80260d7234dc2b30c2644543ec840c86bb178c3b4869b01b21eec15887d3099a0d743ebc60110461f821aec4cd056200143008823090611fc2ab91af06b91f4e3b480d90d361eec15887ed000214a4300880d10461f8424084c1075a053421c841a8f87)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cfe09a800682df13240b746e58aba162c2e646e385621f12358c9af0901077612881dc8d4b14a4296909c84ef179413b863a8d3b1a4c7d085271f311a4e29691c48d1320b4265901a8cfb19f482d852d1f5119f629385291f6118be2dd853a862b13340d5c1ab0205029e051862f014d0b5618a82d50e7d19ce32a80010a3a124a24ac6550929189e14187c721b602122b3c5e3089620e219cc64b0c42187419c85670e2917ce32a84af092516062ae85070b0e173228ec51d02ed1586420867e8aab109420f45538a4e184c37145478fc245d41b7451d8b4a0b6424a44f982ee0ed42838a6e893f054c20743798bd20de205ac555016908f632d823c83eb00640fa436d80320db21f0c0d310a50dc61d186b0866b17945344327802e151a17bc5dd064d05ae587816a853302fc00b8052851b094c44d417f8bce0c82086c2eb054d01ce080817f050501c60388689001a0044039828d021a037417b829885f7110427c42f7801a0064627816c8533001c2e981f50f7e3662039c0710d120034008828d00e204340398d231d1637f43e89129046207b40f482a115010a360388689021a0a340088013125639ea146c07100e6043412ac0131fe5079e1d090e680e301c41d080dd231a079a125c2b10477087c119c1a50fa606820f3c0710742003400880dd000e079c3df801b185e05b20f3c3a1000e006c00680130022378c0dc8d8c80e3079c006801100e21efc6ca81db8032076c0f0c24d13bd01c60f38013002224ac73b401d893e0784038801d06a621320f3c00d0022079c3df8c7b1b2a08cc10d821f0412081c53b8243120508ce7438eb305620c0430990ee83cf004c0088fef037239da0eec24307390756158874e83131c4437c4163884a3a1a00ec5e9003a092c4ea855304a904360068013002204340b1818903ba1f440d08c2f154a2af20c4c92b1b19058e08685df03cd046e40e86da821b17b408d8073021a058c006801110c61ee40f88963056a068c3e688dc82c7003400983bb1fee24a40b1858107c21852086c5ed023601cc0068013002204340c48adf03e21fcc6c741898d8e19442ed8e71066a3fe438f89ab016204c4357410d8bda01cc00680130022043454e8862821b3fd424e8e7108ee110433a8edc80e7003400984cb0562258c3d387cd036206bc143828304ba0bdc16a81d50f621eac03991a90532189c302881d07c204320bfc289020a03ba08dc0dd02fe05e40068013002205fc119811b0312133415a82670d4a177c8d7800306e2079e0f3824d1325062626682b50312058408191d5103a11fc24e88c28237406c08d8e2283cb00742ef81e48313062424e87af10ae0bd40388dad02363b8a0c4c5df10523c720bfc23302fe0044009800d04760622131c9b11c0508ee2ee83a1001a004c00880dd235e0a3426682b504ce098c4a780dd0026004400683a10bba46bc26682b504ce098c11d89b105ea2aec6cf428d8ac20a942f9418988f213ac163828d099a0ad4469826703121df411d82f50ef108ee4b887c70f9a475486a8869104608ea146ceb10fe6406a0d5d1d5103a120a0c4c2b5099a197c82a86530d3a1c4424c898882ff08cc14681ab0022004c006849d0bda19cc26682b510ae11fc17a82fb05ee207441291d521aa21a43e0810302020624141816105ae0a240bf851d034a068c10e81f11b1d05fe34a8693112e06bc397825d0e9605fa339c0dd0ac219cc41287c10be60a2414182b1128517ce0d281a3043a07c46ce456187420a546f8451d966e3b72146c0dd051a004c008800d0742001c00d8def1b36314c539428d80261e4a131c3a1052a37ca119c263051a08cc00685610a5214722b0c3a115b5147632b85db0bae1c44001851d0552004c0e281e706e108ce146826301ba0044009800d02f2069c32b85db0bda175c00181690faa19cc41287c106e2046c0f38cff1cee071415482bf050e08cc5944371988e24f46f4428d84c6004c006828d06e215841588fef0f0237e22b0c5290e22147649a856109320a244ce428d84c60dc40d5c00d002600440d58e871fde22846fc41ab8562003400980110dca19cc40e882521aa1f04141828705120bd41058209046a06ac0e481a3044a39da131c0dd0a3a0e848c6851d002600341468263066a19f42f98ff91c061e0615289608cfb0cd432885290bb61f8424084c109320c9c41d82a51be517ce158881d104a475486a87c103120a1c14182fb05ee0a240d782d50be50cd62948334851b003400880130ce6207441291d521aa1f04396828d1ff23a444508e02851b0ac40c4828705060bec17b8289051a17ce00685ed035e06c40e4825d03460754689874a84c700341d080dd04c60a5471a4263802214a4180861304c60eb41b7880b0f021f2c4108127125a0a1a131c67d04c6099c14482b1110d1476009851d001a1cb4352451d8a5200342f9877d066b184c19a84990a391df64ab901c8be700443c9849d0ce620943e0877d050e0a0c18082890be644a4759477d856241543be8fee8f27003400886e5a0323abc4508e208a3b0c0428e437187422a3a12ac1e1049609544f243358d8e1944180852b0bb60cd4131881f104a0a2444187c10ac20a1c38182a906e21b923c3c161118d1df6180833504c6209414487c122520a1c158876b80223a1a3aec00d1be5) (ReplayFast.packedGroup 6 0xa42898c9d02c2337a032c0130022003450a8c6b185e31d410f805d13ae31c4031c2b1046501860318193031a063c03289f900c223fa032c193031a063c035806511d9018e0c9818d031e2a344f6806311f101be0cd806f031e0644164801304fe31ac068837301da09a435842c9802201be02e83930326063c1c28d3300de0b0468d82b100ee31dc0db890d00b628da0dbc193031e01a402f88ee80df093403740e38c2628d2037cd5b0c26066c4268d330b72170416485eb0042461415481b70faa14ec6a7806f0a4e0bd407189b28593064c0c689d3193a356c0cd884d0b72063c2e584510592353c06a80770876222463b42c98b72170423c85270a760f420cdc5b9071a17041c283110a8201ba033c64721fd0176033819b0846017466780d3198e03743db8cbe80cf066c21187990b4a0b243cc8067191e0174667839f0b72172c2e084af198e1f54658853d0a5201bc10083d108a2178c42942c98f32019c647805d199e0e7c0cd84230a7e335c312861305921264257833d198e19ec46a42c985921e663cd819a80cf1284112821f00ce318a164c19b0846169213fc193031e1e620cdc27f19ae0b240cd90e88cf711042f18cc28593146c29685271962331c06a888684ff19ec659827f00ba333c409839f0cf632cc0148c8f0ca6066c2e385b907260e342e58397070a2dc45b485e50bc625fc66986d5059232d40fb8cc308a2073c220885d16021a2c598467b80ba13dc667419b80ba333c2e383930c26335c329871103360e8c4d08b690daa43c20cdc61319ae0174667871103361ac433d8cb28d63064c0c785cb0b82453421b8a7c8cf7066c13fc013197d066e663861319ae00a4647805d199e1c4432985c707260e7c4098b7116d2178c66986d51986132433d844101c312644db405d80ba2bf4631405d871a0e1402e8c8f0052038418880d10faa21b441c40e18b721704037854101a21ac202ec05d032606440088009197e30cc3f38441198502be069886c80bb02bc0ca805d0932066c0c9818d031e06440708cb90022002465f8c3313b20e7c25887e7196a331c661827f19a624cc1328841827604f417a851b10c502be0cd865f07260e34153405d80ba019e0078cb280bb020402c819b031e064402e819d01da0004572806680bb01740c9818f032232e407680d301b232fc3f38067801230ca02ec0810b72172c228805d0326063c484806711e501760578c33010216e40c985cb032220e43f38cc308a211040c7805b001e0174659821f144920e60088cbe8fa7146c443479b884632fc0c9818f084a01dc631419b8336197c41c479980ee1f4c1f746b1831a063c09d419b91e20dcc65c8191031e03cc2588cc714a632c4000849919660a4c42086b10336083400783ef18c51ac60c6818f0f361e6441187cb09021ac4142811f13e12106659839f0726064c1c281910392013c6198af903a632d466585df038a215c16248398b8e063c2e0819101e612fc06983728fdb171c2e091b8889b064c0c6819111fa00bc47340298052005c48141718326064420380508053113401489330006240a01ac4b105a500ce1d18a8e805305c40148193031a274c2e385b909da00d43d387cd0fda00cc41c8d17056a34aa019c7ed032606344e9854307260e141648033050e3502019c193032213444b8890f1352345c01981ae8fdb064c0c689d319a632d43f681b1046a082c49c8cb88fdb064c0c689d3108100d60c9818d13a605c43fc80350fda0f0c4208193031a064401588ea8fdb210426887ed1a5521066698cb5056632e201ac7f9032606344e98393070a0b2442081930322243c4d48035078521063fc8193031a274c1c983850592210448283c108720294000800d115a13444368cbe90832c144208cc6920b064c0c8802f005623a2014c17100521e943e58cc3032606344e98d1d1a6a0ac41c9818f05060a244818001230500a66618193031a274c68e8d3505620e4c1c282c1005206ba0b8cc33031a064c4e98c3907260e141608c3d056211346238253041602a417a843902e230cc26084d102ce315a481c193031a2bea46ec253091523260e7819a918731ec0078cfe915b064c0c78009001632248a68d0c837706ec0d8489f8fee198435e488f904243fa444c00918811fa63f487c6910f06340c7813c90db063c0c884b101d905c60b8828690c7063c0c88289158e027a42bd1b104c9214e8d7826490a30fd40bb4577827604f417a857684cb16e4132484d8b7206340c785c1000a0e8c29d813c9083132c2688d6e907717942eb483985620ae46a0402d832606440148905004e257a014c193032200b401488e890631aec18948298d7a202e33090fe8fdb0ac46a0444d832606342268b1c87a3064c0c683d112311f5e22083c08fab16e40c6818f0b8204f409d830f0a751f4e1d287d18b9617044cd47c5854e0dca1bdc65706f51ee6152837281c7208c406800101c51ec63d78837164e17323d7c4b509721732376c58f09d10cee1f385fd10a20f0a067c279019d0cde376872a82bb0574858852d1f99057629485271fa901b619b806d067616f40ae433b80da0cea3d5c21503d307a40d047938616082a3c0c5eb03e91df60e883e709e11de638886ff0df6162c2ae853c8e9f21a486a90db09920acc43689588e9703ac077856902b9)) (q (ReplayFast.packedGroup 6 0xe162c783b508ce0b021bcc655095e00521b9c38905d21d2a1b6c52721b10d0e22089b6867f0f8c1d7433d8882038a00ac01509250b6689e81ac802b005428e42d1802a1f3a0eec01503b90b0600a84f884ff00543d7426b802a1ec2134c0150ce5099600a86e4848300542c04237802a265a114c0150d51089e00a842c8423005449e41f7802a08420dbc01506f106d600a833e816f005405b419d802a089a0c9c015156d064600a822882db00540b6418f802a13ba0c6c015048105c600a82d881f7005411b40f7802a271a072c01513c9036e00a89e2815f005439d4037802a00da04fc0150ea1020e00a81b480df00542e64063802a0e72030c6130a4e1b7a02fc8a90736225a02ec0db06d9016e0d081a3076a05dc30c860d0c22176c288867705da1b4a02bc441083901162ee914e805b177443d402b873e24ca014c7670949005603080150866285200ac01500c20e4c1c680290056003c0048c3702e224fc00084bd0f8900ae014806100ba171c2dc8393032606341c68397070a0644635800b185e02bc3f38171127e006420389691186139c00b849918e2015c2658c5f039211dc56c8457068500a6030839f072606340c7838d072e0e140c880af005631d44b48029036600b42ed885701a22104529402d80c205dc24c805d0b8e0e4c64486d301ca2774638402980c202bc015805d07ea020c0168c6504ca05840148c5e805b0e141c98061015e0e341cb802b12d201741fa8c7b07be063c0c880d100be03b2015c02b00c202bc1cf805d0b8e16e40048c4b008a176c016885707ea03ec62384e704d2132c037809e808b00246258c3d00ba171c2dc8393070a0b142748c57099a0ad404f402d80c205dc24c80af00560e7c0c6818f0322176c42b80d114a60a2409e813b0a360bd4016402b80c2064c0c8840703e2015a00ac04500560054030805d0b8e16e41c98193031a063c1c28191015e018c16284e900b5018e03080af073e01742e385b90726064c0c6818f070a064403188570bd2179c16080f680c7002407d806281ef139c02dc06f013e03dc2f7805b11d103ee0c8818f01a203b424c8a53051201840578393070a0aa416089d7189630f414187cd10461f4c24040638322063c52980d101da126414487b900c202bc004805d0b8e16e40c9818d110e04ec28d82f5005a1f9c273806f036e027c03180f70fda268a04fc193031e28e402d890e80df01740c9818d031e064407d85f100b623aa016cc4b013e30f200ac01518f6064403081930fce00b401085eb070a0e4c057839f00de07dc162406f802a31ec0c8806103261f9c0168021066900b663a8c2f00ba0e4c1cb838518e20b040fe82b1005900560308045032a0e9402e85c70b720e4c0c7838d072e0e141dd80af18ea25a427384cb10b601bc01289d7002a31c4160878b056228e43d482330c362eb2037cc810776018402e85c70b9630bc20883e702ee017e24c86148057011402f802b00c205dc24c839f00ba06340c78191033a01bc62780af097a312c61e8c530e9a315c1348c470bce215c0688a53051215da134c05d0b8e16e41dd84cb09ce09fa037c061015e064403081930fce171c2dc84e704fe018e0c8806103261f9c02b806f13ae018c1b9419d80c2064c0c88c2f015e1f9c041402b831a0644226802700562512041c38507260e341cb896900ba171c2dc84e718f6132c041405f80c201141cf805d07260e341cb838504d2017c05789690996133463d8c890bce215c06887d480bf01842e385cb0012017c1d8826b05a2104405789d7031e064407680f300022bfc031c19d00ba0cf42658d2100c634e219ec05d1a3a018c69a42d18982018402e85c70726064c0c781910fce02bc07680f31896034415284cd04ca1b5c62b8657229109ae030839f0b8e0e4c2e5838505820b144eb85e9082202bc01081f680bf064c0c6818f04d623b402f89f884d7064c0c6806900b623fa134c26b04d209fa164c9c3020509ae022808304d301841cf85c70b720e4c1c68397070a02bc22f84e9079e0f340fbc57110ad020e02e8393032606341c28191120225340138c2f13ae31d41608c7105622a7a022c06100ba171c2dc8393032606341c68397070a0644164800f0016320461780af0fce09a44b484e711860f7c26584630fe21fdc3c79143008a2404081894d05a2020c0e481cf009e006463840838bf617f4232826b0a0a0f72022c19100c2064c164800f001630bc3f388c3070a0e4c1c68397015e25a4640805d04d20f7c23187fb0e8a132c0c685c70b72139c0228aff03ee274c030805d073e317c0b0857118c901160c980450032005c6388c5f039e0dd404189068593018402e85c70b720e4c0c9818f071a0e5c1c2819118de002461b80af0fce340c27388c3099609a41ef84630fee208413f833d05920004076849915b10b260308269072606440c987e7072e2bfc1648b0f03ed0cf60c9818f00d2017c47a42c980c202bc681805d0996171c2dc819109ce063c2e58c9502c2336406880ed08a20ec42208bf284ff064c0c6818f1202016c4ff42698326064402b8af300a1066e06980d880df064c0c8800100a1019603d861e80c317042e5806100ca10da035c0d11361019603087d107dd01860328061142a31dc10f800f19f101860328a1518ee0184032806f00ba) (q (ReplayFast.packedGroup 6 0x11b6309846c8e7f007c39f46dd8c2623520dac25f03690fa64e681a4870b0fdc1c2435194960fa2097c021025d05ce1a881728d0303443d845918bb21f3a2c1c62f08cd11d63288680889b004c22642778bc6228a11fc23f04ed0c0e2ec8302819f179406744678abe119a1dfc5df147909660b589e8845307ec11442458d661644357404b88ea012c407423789962d020e1c0010ce5059615a904881ff1f14120407f800201fa06dcfb905623eaa067c001066a093452681c30b3a036c105407f84a602aa017c009103a436c26590d523aa000411b807f048a033c0b283c3078a00c40178439035a03fc11a815f02c202ac3df8e3e819f091403f82370012207486d84cb10ca009442e8259077e0c04067863910f9033e41287c106020a1414481a3034a160c0af800104a602ac051821d019d0efe00287bf1d163a3c5478e90848b01fc11b800b09962074002824510ba09647fb89331ff20c042c1815f0c723b741298001015610e40714259a3aa436c1e182b11081091600590d523aa436c0008feb07860f14018802f087206b407f82350112057c0558ede80ff08dc005881d21b6132c8ea875500021794122876300fe071c1548101020600bc0af8161077e1b7476f407f801608d412c807f1dbd1d8e1228237103a1794126876280ff058403f808a8ec7132c42e800b23aa436c0028001038e0aa4080810304ce00bc0af8161077e10e4055883c848b207486d84cb10ca002411b85e523aa0004108824d038e0aa40808103005e057c0b083bf087202ac3df8e46846f034440e84cb00161d8c00282371f2621747cf89330f1108de2f2800921b621940008211048a153c734823710ba0dfc12b8fe1057a071a3b1c81d09961d8c06888628ec743548ea90db00020f0c1e28031005e10e40d781ad01fe0ac411a815f011202ac3b148638012002c4c887bf1f2121768ea90db07860ad4420c02f0201067e0ff819f05c646122c7c58f0b2219022c2c88f090511ae235864082e716140b940a5814a113c42044db89b601ba42bca5d031d0e2e1c5918287bb0f7442b90530996416242bc4cd09a24132429cf8705663d9a426c50f01dd131679882b31e7d0a3e145828f09892106224806e9073157c2c3806e902b3b5c7778ec500e23bc215fc53500dd0af615f82bd00c5172e2e584928d63000435883da8e8728643a1829f10070774105873d0a391fc61cf87ef9eaa00440098e4d0f7e3d0a3f6c017017e029a3eec0210bd6070a02dc1f1080e016a3eac15300e918262ee83f50c12144442847d387462bda04ec3a3061e122c0038143013a0d84506462f8b6618ba1bec0030ba60d4c1be47d18a6e1c02397ce1701ba389a262c72f09890e9e22d8551074d17267f68ff307c63fba16ac72f068a172416a47cf8a12142c18147c58b6a170c27347b9a1ca106a3a1c6530e8506263298188892b12bc24a44658bb211923d8c15301d51ebe26e87a9895601ba3cdc65500291bee23484750149199e38188210f96195c38f837b0df6146c17a8667090115f6290857d09051bb61ed86ed07b111c60108672858311c4160418b8cb600520c2c18b030a02348b983c486db184c1b643af88960eba3ccc4cd100622a21c2c01b0f920e141ec46658c2611041b642dd899219c41e289b70cca0b723c5c2b50ee305843a8c6bd02061dbc43841c58ba206f60e281a3038606f40d044cf8a36133a198c331054d1d2e009816d1256113211bd18b046d15062c38540879f0f8c1e74237846e0a8615080628c4f0ad431346458d76134415a86448e770f8c4ac46e9875a211a18ec31d019a11cc31046e58cb60e8c4ba43cd88820f342d246d78b8647b236ac7f9101a1fba18ac2b506291b3e2f384e1092e124c0a68b350b121574117806e88cf1624233806e84df09bc1c8838301c91ac62c782c0825b0bdc49f83d3025a141c2b2858f072601ba039d1430f9601ca354c3a123751a062ed87dc80bb0e7c203893f00ba10ea33dc4330ead15be2f0856e8cef194c36784b7102919ce442889907ea0e1231cc161099621aa168c6bb1332210a0dfc6130a5a43a20dec1bd037e0b420fec2ef03f904761da817708ce09fa07dc9cb023a119c07d46158ada03b2308c055009e11d42054333866603ba306c13d14120502303c1530e82079c504813c8bf70acc418438b87160e4415345f1a02a0a4c85645ef8962262a2e6c98d01d9172e1fc80ec8b8f184c5a045c1a2f23c3a2dcc475007e03320dbc019036d0d8e1b1872a8b03178c07445778a1201ba06dc35301b50cbe19780628a7f174c306860904de149617880628a3b0c3403145058caa12cc16943a789f60e9c1b344f9880605da021c04322f913be28c82f30da50cde1ac83368217181c08586d50ca21a02274c65909be125a236c52721d10fa6126820b0bca0cd41a980ae86b700842f581c307d2068c0d082d186b60b42232c64b0c71117e253806e88af1d9c4ac4269895e09a2067c46d019d113600680111b19111e37490fe886f17643b8442d85663d1220ecdf51bfe0a4c6f143ef9bd214946f343dd9eae3d7c2648f5887a3149c58143cf8ece0f021e6c4230b590ebe223806e873b1374037401581a612c400a412f8bd604bc59a858900dd0e6e8a28102872f0c0c570889a83bf077c0f180628727119c1c6c3ff0769) (ReplayFast.packedGroup 6 0x6c40d7823503922dac05887170d721a424ddc2b305723cca3bcc9c11f450f264d48779079221567c880131f4919167d686451e61200635c8302879323ac400841500263f147e08fb3039e0f243e28fc6882b3e547cd8f9709921052400c8eb1002004c7e084c91f660acc1e48fc7068e0a4c16e87cd06760f2a400cf951f2e13247c982b307923e7419182dd10020f7c40e886910a90f2623c86530e86158424c82f5079126ce7ce88051e5d23ae4dd801306e23e623bcc3a10ef226cc4de83a111d63eac7c88fa3138246bc7d649c190da3cc2475c3a111d63f147ca81cf1f661f148d78fc691d7004c1d08f9b11d646bc7ce48eb91d63cba4d9c779074226cc4decf9f1f5e3f847de8f3f0b7e46bc7f249b3936626ee1b88fc29373073c24349b380263e44376cf2f05723e4c29786ec8ef31de44d4cf9f130b004c7e447798ef226a47e38f951f4a3ecc159834700161f1c6ea886905ee0ff42608985060526a61d085d7002626a24d7c1c9086d1bbe32586ee9353192c4d486ef8de61bbc8918b6a935317fc376c0111cb9166e112859b0bfd16461fe85910dd9269e0e688d58566121a451c1cd090d1a9e12686a68fbb09342f28021114623543ee819f847e067a353cb6b0d4e226a4d1c4bd0e85267624c874281e703cc0d240fb81f60ed24cdc2a50e3a06cc8be80f293330a9438e84bd15b9265e325824d161226341c9845092031324480485b8866216a0bfc3a102fd2656152871d0366013407949918d721b8a4c6c72716d5262e20381b293130e7c346497f87be25624bec4c907ce295443240f3897a03cc2d2496da28a25da4b4c4c903a523ae26682b911d5239e26488e692cf1964591490b896224fa270c1c9152d100e32a845c829b09a4201890b1132119c0a644d789c2137426b84af095624a4037496387ea248246cc05509de183a117c659045d215621c868f8606119435c868e882b0f8c5a088550646184c24c8f9d0e863e82140c65f0bda0a043098fa10cae178438f841507c6127449983230982257c0a487310a2a236220ac02b1f290a0687f8821082a2694400847f1f423e5424c828107be05da20ac4cb1e5d1016264882885030a047ca839f08ae258a19fced521be373a140c5cf050243fc410849d09020cfc20a83ce88031014200496182ee0f7c1e187f70cc20e7c4b0896392663e7a4b0c93f1f361d0c7ce86bd05723cba4afc5e10e3e0524288873092af0f7c04248ff9d1623fc747494f85663c522c3c5870aed253670382b11b85252e1588945a27a06ba28cc51906651a9e2ca86a69287179431a405f899a000486d91d521aa0f1421c805e927b108c24c841f22ea29fa034c06902490fa610f83e88e631ab439886b6927337ec71381cf1bd520c6180828488d311a4041446f857220c21d8c17701aa24b423783b107e60afc24842af891e12c4069855f0b120aba22fc56508bd24b62af8565092109c62398270891f12c44964403895e1954247411d88060472496c0d30921229e237840a8f53141c3d447b38ba200522b5c4b1114d12ae32a87b30ad6242a218c4ab086120de255883692530fc40bb492380421d8226dc4e309b50e561ca80f082e316940b881768803100403749199eca3c040b08fb4921f0fd404c490d87ea06ca484c5dd06e1241e32d85311245241621484010769240e1ef891691ff05b447f490190be21d422b48ff91fe3a447388e8d1d063934436818b1d1123fe7418e8d11de1f0473888ab1c9923f632c8014845f17a45b384e1045e124a47cc3f7036523d6008800d1b110a5e009800d1b7505660ac82968d4f1a9c54348f3802200346c3489f893201ca362c0130d891ca6394800f0012379a394ce750016364a30ac013001a37aa22cc6150b990e5e1cb81dd0d9607cc058439796d61c9c3948ae1072e018c178843683af075c0ec806285470a8c03142d185a21164414452584e61492395c4c90fbd03162ca872a814f018c0c68017018a029a433c4cb1c9508be010822e900b0ae4268889f10cd17d640e85f5100923c6154860691df184c206433b904610620e9c1d3067523b600c835089130ac41f181bb10ce08d43fb8489041523ae40087490d7923a621d874a91cf0f9419148d592da2a240a648c38882169a267c4c1099d0ece265810286ab10ac1d9432f86aa0cba45cc3a11171033602382ef019a170c8bd403785d600da457c50909cd077e0ef8992915b1aec4058690914717ac1c2479982c21e62161c2b3058522661f984d707b5222615882b51fed1dc62668770910f002c0078d90910b143419341c7838e16742918383058921c626687e090db1aec26682b5115e22aa218c431076521ae59b82530145218e14982b307951a1e3ec83010d0d1f1615987c490bb058418a48418016370241ec5bf1d91203e09a90688f9f0acc0e787c5a20a21da0b2c2b102c9028e00080bf0fda0d5c05143b9817e0ee23d8c423052102de15e80b68f1b149c2c240f381de03cc06884a281cf039c14d917d02ed172e2e580f08f13178c3bcc3a1235d181e35d894b0d79165e1f381d10f2a03e21ebc20b04fa0632117c55d045e04ba13ac0d102a6181c09e85b50b2e09d41eb804523351d8e14f83248c0f03443034343893a0d0a1cbc5d3072d15863bc87428a7312dc2b044c58f1a131204ec5390139)))) (q (q (ReplayFast.packedGroup 6 0x3f143848fb28d8f004c3634647872e154c3238f951f963f147d98613108643542ac8f348c8f0264328828d072e004c32348cf93c217fa323c4791f421a747c98613108e43fc2e78499101a191c2aa82f50bfe3972363c4791f421a744e98f9c8aa70e5c14680990d8e3e547e586131f66154c7e3829312160f2a2a9c5531f951b1e1cb828d0132004c36345538c26173c422882311060bf44d28499098224d423a87030e2e154a363c4790d3a1b1a376c6651da91b1e7d086130dda3e5c47d8f9d0d8e0c0c1ef854d1e5d1bb67d0861301d21944376428d81320a34467490b85623cd2467c6c91f85228e6dc8ddd0636374a146c28d0d9202623fec423084a2702364c3a315e912ae87f87cb06363ce21cbc09909560e5c3fe853f1f8a3ecc36487099f8e003c73185ff0e1226aa364c7fd1f6611e432b87430ac20c240078e63096e26ac1ea852f044e0aa412286c903b914fe32b85d711ae04821cbc0130ff9048650c80030cae1aa438f864b08ca2dac129825104861b5c29f83970241218e0f9804e8ffb3e547c980111cba14bc3bcc2b11e5d19ae24c849d0e863e72334c6b90cd112ae1e48099074646c21e4cfc3051b004c7cc409987920a347d780991f5212ac7d8861321fe20843bc86090cd51de67c8800b1ba119ae4ed8fa6895f211c24c85a5084643a2255c28d07923ebc04c8fa910263eb42558fab0ef23e4204cc28d1f5e3e441e484d71f6223bc3e084af1f4e02647d689cb1f45026604c8fae895f002c1c28dd089570a347d783c9095637440968407127e3e9c24c87fd1f5219ac2578fb08cd713247c8839f235e3e8c7d6829308fe206c3c888010cd51ff614683c90956242c6e8469185fa1a2e24c885089570a340058f908697220487484c10a36123a04ccfb10c26173c3fc809907be2732146c3c906960a347f48f9f0c263ef425589cf1fc112ae7f4861309563f6c293800b1bbe24fc24c88468957002c4858dde855f132c4d2428d86960f2414682af095611e432e887a89571a4425584190a4e184c0d983df0ffa073c477866d21fe1d143c78821035e17f434589a48ffb06cc1ef8fcf0a9a3cea20ccfbf1faa3f8c15984c90e9e073c4a2881d0832210a255c3850016376c6f084ab1ba51a464868691106e13243fe48378c261e323fec7fd095e375a3fec61303660f7c451845705663ed2348cfd50d22262c6f046919f7e07340b7863587be06ca304c3f7003627522fbc46d10fe0bf2257c9dd127d10160bb8303086e12d448f42af851a0d2c1e482af080a12bc3098fbf1fce3f8c2f9c5bf1e8112be42190d51376445c20687c11f7221dc7ef440587920d2c14682af080a270a255c613039e2352202c79b07910abe15784051fba3f647db861310c5101600584050c2623bc421874510d2248420389bd1ba510164858de0855f1e6c7ee8fb70c26269c4c58dd8851b0d2c1e48fa10c260abc1468f9b1f2610146e784ab070a3e5a255c4c90e9e20744d2440585660744243428d9f42149c1468f93121a3e5c46191270a863b52146cfa10c96052c7cb85a711860a320a5cb1b0296182448f42af86963e8430983c9073e3e642028f9b1f260acc2558f9d0d7620a442188ad09821e5438b8b2b12420abc1ef87fd0bed12ae7cc839f0c69125625785f3092a12ac2a0440586960f247cc8fa10c2612c449085a510a20f7c2118f97119e0e3c146c439051901ee2198837044a17fc03d862486970f24202834b10f627bc4f8434b8792101434889f3102621ec4fb89ef13f2073c4fd87c51f6a13241a58f3293f7003c73549f9801e39a24fbc3c910f610143488813070a27d40e789ef135e1f1444349f58016376a4f9c691080a0f244f9887b0cb63f5c7ec87cf1f6d27ce40983c88d2310141e486910016377c33d89f1801e39b24f7c4330b351a461e48405073e46bc34889ed927e101c25a891d886e24741814691801637746e9834705661f1c86a869093c7132442d49af80163772202c3c91f3e26bc7cd84d71f32278c7cb84c910f6194c7ce8f9305661d3c16e840513d3207420c49e39f360e7c8d78f9d1f260acc1c28dcf03a224bc2fd879f07be1e3c1da81770bf210a413f86430acd135e32d887a829b135c0a649af9f3e0dc47cc8f93056626bc7cb8f93073e46bc7ce82dd13b310e4220828d851a3b524d7c12d1b9e0fd448b80091cb9117686a89af12f10f261e4845d1f923f2c7ca8fa513da27644f48fc493b33f2c7e4861311de43fc3a2882113c637544ec89db1f81278e0e689e293db11741e48fc307463f247e58f9513d73ecc47787c10bae19547e388ab1e6927a60e789e591de1d144f1c9771e69117622e80131f3d278617a864688bb004c22e49df92ee3cda4eec49905f9275e30989d693b713244d249d593aa0f6a4ecc2f713ab13044d2445d8792117423c8f910d3a27524ebc4c90f1927567d086130b9e20342aa8e5d06ba3e4a4e9c61311f51bb647d8f9c88bb0f2422e8f9f0dda3f6a4e7c84321aa156479f46ed9fd23ebc1d186130bae19542068fe51f7a1f0418d8f3e88bb0f243768fb108ba3ea24e6c0851e61117647787c11f223e8c22e86551f5a272e4558f308d2321a43484937926e26aa4e3cf9707c6021479749c39fae3f740e788ef0e8a25dc79c46ed80261bb24e0ce67044a1e8a4dec2b30d23) (q (ReplayFast.packedGroup 6 0x159c2f185e11fa61f144d18fd08acf178c7e043bf8bc63e5a190c5e31f99061e02e81e3003a07fc190818704320d7c2f085e51f5e1324009800f1f4a216c72f435f8bca3ea2162c5e51f45061e0ff801d03c601741908187058a0d7c1df85e1039e0f242b3852f13e1159e1588f3e879313243a782b313d225121dfc1cf1086121c3a782b10bc23cfa1afc05d03c600740ff8321030e0b140e785d10bc23f6c15989790f4a1f2c143887706a70bd42b08fd8858b073c2e98fb70bc23ef4264800b1ba6437c76c84410c120b620c3c1ff003a078c02e8321039e174419f82c50bc23f4c3e28fd112f21e943e5818722010cfe2f18fb486433e647c985e10bca178c7cf8f911f2e1054264874f05661f1c40e910112ba0bd424c80af12c21fdc38441ff83c600747cd835f1f7217847f082b30a5e27e20c3c2f50ac103860708742815f1744410818680bb00742f0801d00ba07fc00985d1015d0a062f28fa483ff07fc02e8281003a174400a8985039e004c4f28fca80bb0074190801d05023e842f18f971f3e07fc2e985d100ba184c23c833f16821344387433f8c260f3c42184410b2e0cfa162c5e3003907fe0f1801d0ba207fc0f180131f350a0600e85d1077e0a0416280af8bca02ba162c5e10bca08647d78fa307c602643224281803a17841df801d03c60b141a981cf0ba20a041e480151f910f2615981af0f4a1f2c1418293031602647e34353803a078c1a943bf803a078c2e8835303fd0d7e2f28faa86a7004c162c2c50f663e52162c5e11f36178c7cb82c5064317947c842c59f3e02644d942818ba200547d942198bca178c7d341ff802a3f120f1c5d9003902be00a8fa4813312cc3a1405d802a3e5200ec099015e0e7c02e82c50792078c00e80cf08760864309864683c70f2416281ff03c602bc1cf8f991f360c841404335873e10ea162c0af121a078a0ffc1e3015e0264238816b132d078e02e80af01320efc2b3824d03fe264c00c81e3066a0b141a9835f040a18ec43d86190f6e19722b3c0af0132159c00c824d066a1674162835306be081431d86191655159e04c805d077e07fe12681c18656082c188838107060d4c0ff81c08a63171430344ff849a0cd42ce91bf0589135e01087dd06690efe04c805d072f093444d8b6b1506272202ec05d072e02ba10cc4ff043211040058dd9005236e210cc00b1bad01761e48219015e204c04c83bf09ae01741a8801913ea26bc0058ddf1b7221b46ec405d80ba003c005892b1b1513fe0058da289af135c05743bf9026135c7da8fbd1f763edc26483bf1f721aec4b48dd3003205ac19a8ed90552110433843bf80ba1a420e3c021049a0e140e343b7856a0f2a10cc0af072e02bc4098f9d01323e7c7c983b71f3608647cb801d1e5e3b5422085a28433008412683850a460864326823f040a159c19b861e876f02bc7cf8f9310263e7404c81e506e23b547cc8f2f056a11c47cb844105b90df621986c286ab132c3c6409f8cae12c416983ed09be1364298809f08020d52146c4d102d323842e740db899a2692057c0af1f2a0a3404c40af80260edc06d8099015e3e8400e86ec815f0edc04c83bf01b6195c1dd847902d23e6c14083210ac22864001837d0e9606dc05743b780260edc06d448d8c26223a1dfc099077e004c14643bf877e036c04c8f951f3e12344eb8fa0891b19ac264866308fe3e6c40e81e521b61cac76a43bf877e0f240098fc0879307dc04c43bf81b63e541dbcf97013200841d082bd81ba001a06dc0db079105a632b85d7000628644a3816900c60af41db40db8d920f244d4837101b602641df84ff0132036c1b88013077f3e547cd8fa10c26173c3fc89c70c26210c4348795074600844a18a23066a3e740e488f0851b24ac0078e6281b7026447580db051a3f0c7ee86131f9a173c40687fd02d60efa146c8eb051a12347e484ff9f960e8c4f5448d80260a3206dc09900420e8447580da877f015c76d428d81323e547cc83711f42184c1468f970b9e1fe412689d9077e13fc6e7428d813200841b883a301b7175c35383348133036c246828d013217dc7d84099851a036c04c88fd1f51123604c865710f60a3606d8854824304848d84203873e2da206dc91f091a02644d389bb051a036c14085f301b6073c421866d21aa1e5c3bc85591e7a43ec13082f5041a080c8a54779908643540e781ad0c1308d44d5800f1cc10a364dd89a7091a0a3406d86090ef217ce3098fbf0be63f9a3bcd0ff0f960e1400588a28c130a34246891f134e26ec06d8f931f42184c42190ff21aa20843048dcf0ef224ba06dcf9b1fbe3f8c7dc82930c260f2c06d8f3a93770a341cb80988c5b435486d871f035e06b4154823502ce18b432049a7851a0e7c190809892cf1e5442142819f2e0a047ce493d8866169249ac39f0529247e246828d0132247c7cc8fd71f6e073c1cb8fdd0c26121c1588f38923f0a3404c890d8cb221ea384c8651b9d1b1e00b8760895724fc49e8756891b12ac1468099072e12342fb800b1bc219ec0078e6e8d23002c6e9464780163782246c4ab01320a341cb8fa10d223e5c7d084790d3a276430986dd08421264403848d02ed154e00f867289570a3404c83970aa6259c7ee8fb70c2626242558fd88aa723f47cc4397873e46c2146c397051a154c32386c71f2a) (ReplayFast.packedGroup 6 0x146c260894481ef14bc728408f829200cc37280130cb6023c07b865b0b6e05844d882b106a6423c282855909820e6a2dbcf6f1eee006c367408f8cb603dc047409f8e8a1f04161408f936221d2019c1490cb616dc1dd84410026003c0198939128613043ef87f5098e023c25883ed013e146c48d894588461ee2047c08f1ec5250e220865b092614142588f6302c21c344af90709273005474940338882196c00a8f6302c21c3401990708e1b134415c89c48d87134415c87508b6f05241d18013052a196c00a9068898741ec83b84c120f20d3c7b243c78dca0526009800f001605241e38f0f1c8a36bc1cf870c878f052426183c70b6d18b626488a30fc116de005800f1b0e06e46d043c78986052400780130b6e0f1c1cf85290c5a1c341cf8c5d1c8e31840e785c5074e16fc71c45c587921712316c529073e003c49f8499151e1204451867b1c910f1e0078013193e326c29486c31e22073c1e383a721f62c2c8a543c7839e004c0078e4107923c542f085ff078e18b417a8f130f8e43e2361ce410242253c29745b78986052400985b70be6268c4d88f1b0833106478e45f3825a1b0c47044c38292002c6d48149001e004c2f98eff09863c140e78ec7005624d6784891f8db61f3e8bb8976898719ec71f43a7a1d24364421884708a610fc86d8551074e0f0c26183668be7052400985b7073e0a5478045b793623c320a4c00b001e004c0a487cf0b6e38546cb835d005638aa2e0c35d1c5516de3e78149001e170448f85b70be60d744d1802b21823e1c2df90c48be7110475a81cf0be63ae472a85bf04063ada2f9c5f31ca916de1cf8407151e06cc33d85b68b4305842d045b79d6e3ae414982b3050616dc3e3491f801e24344d890ab1ef616fc48cc9a321592436096875708663aaa2e0c00f00263a844d885c110ee426c0909097062e0dd43d38139136a3dc2475c2f521f521de009800f06ba3a823e7c149001638240a4801320d624d483a8441063a41fc01581cf210217cc7b3431d873e101c54781b3080905ee0968407036642b20a4c00b001e05ec0a484410a5244e41df802b0f9e367403cc25f044a10cc18e80788f9f0e7c0078e590e1b001c173c2250866245c01f80788293003c00984410a52274489b913909823ddc0a4816705ce394413e81b503ba1c321dfc44113a105ee29483bf0bc621dc409817b0f3226c43e7878d11d523c6005800f1b3236242df8d9a91d7002c7178e330b7e372a3e7c00b1146120c2668dc90f9e371a3d9c00b001e36643e78d9a8f33178c4098b710cae1eca0bdc5e31026002c3cc817b0f1a26c4707417b801626c47058e0d02f636fa3cccb71025a214432b8dbf09321e6470748778bc60e84294800b00260f5443b91b1096d222e0dc8dc090ef002c00988a3090613344d88dc0896f26c470d43d5936238121dfc87707aa00ac1ea8529022e0efc25b888b216a42e42df8f809117228c24184cd1efa1f3c7bf44b78016003c25b8eb11c4609f412f84bd0ec620e60ee870d00c512de29488a3133a12021dfd07720f6073c1df896d1ec90f56005800f00263a7c709906910ea424c1a983c78e3e14bc11283d50e86062415483c7096e20e40b348778016003c43b8b710cae222c47089ef1b292386294800f127e126424088a30cf63ac2451c8250f82207486a897903322592445ce950cf6381a43bc01320d221d4090909290eb003c009835d1d3d0f4e21983d290b7179c42d48738bc6216e00d834890ab4404159887705ea158479046d78daa173a2dbc44121b616dc1ef87d68da70f7c39145b78bb20eec21b83030c960bc436985570dae16da391c437060609bc1788a1900c607743918b6a8243176c09046698cd2052241ec6a90ffb1bbc2ff47dd834e073449c47b38c96052a3d8c4990f611e3632b85e710f51de62f383848e670bd42b0c6530ac11c3e789883d1dfd1c260058e048a4b10dc29283028e0f3c8418d8ecc8ddb0acc4bc910112ca1a540e582d48d932a3c75c46c38cae2c8a353c3cb0332121a348c2b305b919c6728857f8562132c2bf466b80d61ca216dc2b305b5193680480711e9119163228e4a8c8f40440088e7e8c8b00246dd46379266406a304c01b1e91181e0048e7e8be70ae4268894488f71f040d7819905050e5624c847b072916763fc88230b3917164998e488b3b257443a89588b2f004c0078ea2883316fc76544158e863aba1dfd07b1232256a1afc0130b55029e053818d0e190d4e8479069212216fc7b742c59e4216fc76642818b7e3dea0ffc01d03c601740c382c50c2607fc1dd8f990d3a0a0420a84c90b9e115c41183df10e611f2162c1ff1fba17847d083bb08323fa20ffc3bf058a184c1a981cf0bc607fc42190d513bd0d4e2f18fce858b178c7ea42818bc23e7a0ffc5e10bc63f4a0c3c05d003a061c0ff859706a603741af859d058a0a042f085e51f5e1c1c43689a312a1167606e81cf0b3a17141e485f30bc2222c2df89a31fc917ce2f08fc88b8b073c42184870e9e0ac42f0888a8b3b03747d985e11f7a1324399834f13463eea1afc0dd1f263e542f085e51f3e3e44264874f05661f1c40e910112ba0bd424c80af02ee1fdc4bf4353803a01740c381ff0ba23e647db835f039e17847ed89790f4a18dc3e585bf06a644022cbc33f04320c8406e83bf039e))) (q (ReplayFast.packedGroup 6 0xd4e162827b011e00cc0c381d30016003c1a9876106c236546ce85e7102623c21b0c39f00363ab47588e530b7e2da47574353801e0e7c159830f091608d40d887a50f960d1c1a989b10f121eca1a9cb211d5d09ee13d800f002600cc1e9818684f700cc0c381d304f5061622084c90e5644e40c287f70ff614843e586610e8a1bb213dc2c506c2003c009803306d2061a047c2c50066061c047837706a6003c0e9839f011a09ec3644353829e0e7c007844106a6122c54782350afe39621a9c9830ff20d4a1bbc033030e0ddc007801307a7053c0468ea086ef0b14047800f002600cc0c3814f06d3122c22082350ce1023e1b483610016003c019818706ee0f4c04781d31b2d0f4e0468e1e86ef003c0198187025a074c0c58eaa86d30d841cf800b001e00cc0c3836906ee0f1c2ee81d3236236721e3c39f151e388a1bbc12d03a60e7c5478eb086d30b14005800f0066061c451836906ee1774428849908fe12044bd84c10a3609d46c443779b2a0c3c24580370a250da649f812d093225ec0e98e5286c3003c0098033030e0d840a78e9e86c3004c0e9866a84f70d9422082b30362140413d87a707be057c406830f0286146c3f5841a86a71e9c15983688687053c0c340378e822b1418e851b06c2120401b8499084d0c761de89530e810b663198700858b00cc0c3800f058a074c71f42c58066061c162814f001e221c24589b1046a3a547278441063a3a640e782d90982132c4b98e9683a70c3c245874103a62b12162c00f0026053c74941d38a6e0dda09cc4c10685048e3a187110eb21872072c30f1642122a05ac4c9068502763b3872a811b02744b940338066034c0728033022e02d40e98013011a048c78f8f0f1d9a15642df87a51e421f2c42a88130bc23c8a091c62d024604e41628558827300144998ed082470014091408d8016003c0e98005000211041a983c709b20ac40b085590b421e9c3fc81390eda1f5c0468b3307be02b40828051126638aa1e3c441000a1a842d0846a86a7003c00980050a520efc31684011266396417fc433135608942cd887b051718a431041d3800a003c0e98f031e0a073c145893312690b163d388230db50a2e72783c709920bfc3f041d3800a11040e9871902c21c34499908083a7110429483bf22720f1a091c9331e4902d60728013001602d40918f191e3e3c0c7878daf11f20b12091c0b50016003c009803301ca001426f812303a60a2c2ac85bf0f4e208c3f084cd1266178c3ad8f28851700cc0728013001e002c26f812301ef073c07b41d39e1a268c20c41239e363c4472383d31b6102d6005800f002600cc072800106a602d409182b102c20a2c2ac85bf0f4e1db408184c103a6178c3ad83db21320fdc71441d3802624640e9428ba156425c23d8e26824718c43bd88e3092502d600580130a5210d40e780f7056205842ac85bf0f4e1e943b6878310461f2c599812309020a0c14580b481ef14a40078013000a24cc20a85e30bae1d6c07b8e5913de3dda07bc00b001e004c15987c51b920e1407b4415801e3e0445182b30f8a120424c852f082910d6294800b0026001421a8161062a24cc71790a108f642d221ac00f000a24cc72b835d1f150d4e005801300660d4c2d590750bc60e1470443538016004c0198435039e14cc0b083530b33166447185e31c1e0e148384599800a24cc83d45339eca3d8c2f183851b7d10d60728f6902c210d426688a922621f8226fcf011dfe36a423dc5e3070911ae49990c0886b03940198005126642121cdc5e30eb50d4e2cc897681cb00cc069803306a60394009800f00160e6c7878e450cf636ba1cdc4350c5a0e6c15886db103a209486a847a886b001421a89331e1110d629484c922721f8421c881d21b621a41e183df0d1d0e6e1cd8ed081cb00140008013001e002c220843508d613640b082b10b4209ec11a84df134217644998e2b080e236410581f3061a039226fc005151e426a26cc0050c6224cc249c35d114911ae21a8441000a1c640b0870d151e420221ac4410016003c00980050a520efc89c84011266372c33d8e58880300144998f76878f00144998f6a86a700cc0098353001e0f1c0e18eff1c8206e476443c780163c646d68f0d0be63c021cdc5db11ad0d4e0058033002600141a981c307360f1c70a870b05ee058415884c1020626848ea90990f8e0c6a1e3c1c3000a14a41e389331b82217470d43c78a52003c17b84c109061aa454788a30ffa3a9a1cdc00f107a3a4a1a9c00f0292074c1a9890d1c3d0d4e002852906a624cc711885d1b850d4e54788e083a7001484685291ede24cc0b083152125052670390690cf63a5204cc6bb03a500ce01981490cb6004c1e38099002a1c3c788434f89a20d3a165cdb30f8a36d2019c14900660b2c1dd83a3034e455a165c0330292196c16580150016004c70b8e051b82058415885590b7e1e9c70c876d086a1412165c0130016196c00a89091c25023e32d802c8067052432d8033120e004c00786e5011e11041a9839b09620fb4249851b0a6613043dc840105950e6e220865b0736058415889c50982124c282895f214216fc852439b8882241c7b98f77039e0e6c26084df09b20b6403782350e3e1784235856e8737196c249850512bd0d4e22083bb0cb61a1415985a101ee12c41f684931236) (q (ReplayFast.packedGroup 6 0x61c03f80dd01e202947a382b101ba0014499839b2022403c26686bd0e921f82052c0d1030e001401989330736178c1c280f7014a3d3c6dd80090bf6240c72540f78a520ac407b8401062a24940e8816105ea2cdc6d240f79be200242978e7e81e301fc0688187014e00cc078882d0fc2027c41240f1800a24cc29480330c6e3d4458183bf05ea2cdc775407f814e00cc34f82b100fe405406c900b000a000401989330736178c13b902320420e1435d80f11bd501fe019807f20161a7c05380051266408c268848880ff00cc34f80a7000a24cc811807f1346408203fc5a30d8610e4220815f00fe3b92078c31307be1ac44b540a78066029c7ff803301ba3fec7a28735000a24cc2f19005070a10040e88de4814f001401987351e8a3ff47ff80a712664012053c52909960ae448f87e10bea1532052c0050ed101461d180d321bd00ce028800b00260d3407b811b006602941d180a7031604d2053c0d3014b002c007801303723ad435082b1014a42fc18d87c721aa24da052c0131346425a028c00b001e004c1a680f70066014404680d1014e0ac42df85590f4e1e7c3b6879701e2005c86f86c70baa3a8484c80bf0faa083446482890d020ef429c8105097602940af80fc81e338546cb8e290ec2054c25e81b301e203b4021c29f008501460058013069a00cc0c380510746196c0f390df0676062c6e0433b8746437c00580130b7e15643d3878306ba386404a84b306750d761d190df09620fb419dc5cb0a3605142a1812483cf034c028c00b001e004c1a680f7023600cc19d8051014f37143638f7080a3079c2df835d002e437c3638ea1213209f405f80a70702043c33b80510d82102c0be86fa86bb38546cb8e29073e0d7219dc00b001e004c1e3870b0c620cec3bb43c7800a002c00780130b7e15643d383c707a60f5c84c88770ca645ac84d43d78ff200141eb8eb7126606cc4ab8eb887af09f4053838104a61fb21e9c0051b2e38a41aec35d0ca645ac71543c78ab216fc005800f00260f4c13e83c7017e029c08788b705d20bc41eb908d10ee238c84d43d78fce42b43298414878f1e943e58225078d0236068808c87a7001439f8eaa878f387c10488e305ea4404715434d81ee00cc1e9800f00160d7c0698e97067638220dcd0970d8e389a09ad0df1c2d03de07b83d7026a0f1c0dc413583720d3407b83d7056206e408d8033026a15641edc7a50f96150c14341358a52101409a83da880b1334451848287af06e41a680f707ae06e40028033001e002c4998404882b12f433f440580be045c707886b1d350f5e0dc834d037203dc1eb800b039e0374200859887af06e408d83d700651006266897722ee1f821edc005126642d207bc1b9069a03dc1ed81b9000a00cc08b800f001618b41298b371266372c0518e5881ef06e41a68033023606e41ed80f7026a3df21edc033001e19d472743d7826a41da1bec529095d0cee112837c837300cc1e983d70d8e0f6c0dc81cf001e002c20082b10996156419d8486880319d46c441b980660f5c36383d30236003c0058d990372371a1edc03307ae1b1c1cf83d3001e002c003801f1b2a253429743d78066004c1eb86750e510f5e1e9803302360f5c007801307b6094c59b848b061a1fb21edce51166e0ac42ac82f5221d0f5e009859703723dca19dc94b06761e9a1e9c03307a61b1c33a888687a700cc009800f0cea3a4a1bbc48b030d09ee264858483870c3c0c3411b806609ec08d81c306c20014547801301a621dc84d41c3823609ec0e18377078f180c41186db06990dde0e1811b04f60014547834d0016004c002862d1eee372c20389a10809070e08d827b00660f1c1a6800b000a2a3c1e981c30be60ddc71143d380260014547813510ea424a1e3c11b04f600cc1a6800b078e070c2f98dc2878f037409a8f6e823700cc1b0811a82931bbc5b8411b82360d7c13d411b84f600cc08d8149069a001429485d904a62cdc2eb86f30c8210e44e8414984f600cc1e381c301ba003c0058148878f0374407411b84f600cc1b083c680bf017c08d43c781ba3d8a1b2c4ef01610d36068818684f700cc46e827a858b07cc1a6427b80660b1413d865b002a00cc162827b0746437c00580130e52222c702427b8016003c009827b073e1b1c5478d970b82382213dcea104f63852162c18700660b14005852906ca0e7c1e3862d0d8e2a3c2a28dca878f154c00585f31b860f1c1bbc8a310e10d960c3800b00260b141b2862d06ee048470d4377830e0b141b285290066094c59b82f5061a2c0c3f68369801e004c72843658016003c009803306ca437c1d0827b1d3d0d960f38e1286c32dc43778b3686a724fc3d88756858b11e40c38033034e004c007800b0a520b141cf855321be2a3c0a48dbf058e13ac70784cb05722e9c59b86f716e10b167498e0504f7005c13e80bf014e043c431408f84fa14741eb40338066061c068808e830b073c1588486811f00cc0c381d3011e002c0078013058a00cc0c38e411b0e0e7c2f78e451362390c0c28e47039e17141b2914a830b17bc722893f09320e7c2458a8f046a39241a08e38811f09ec0198187058a023c0c2835303a6003c22085ef1d6a122c11a8e55056216fc28086351d6d0616162827b0066061c1a981d30db211040c2848b046a15fc007802b1cb1) (ReplayFast.packedGroup 6 0x6fa1ced01306330044740429b80163fe2117c71b1eed071e7f6800f1d09026e1eb809a82f32104417409b845e026a0a6d013001638720a5c14d1bee002474240e981d2004c0068de481d31c247fd40a190f20f4a04dc3a1063203a404d80a11b4200240068e39165a3b22050c0a10ad602840748b2d01a62cac1ce84b1082a0694073845881430284074809b02f20ec414d83d507c2071c0a58f1487c33bfc0068da8838f0f540068db7038e36d21eac8f31c8200246d5417981a605e21d8cda7001a3bc2074c0a101d10b2e76e823380263bc2074c09b0496034c074822d09622cac1fb88510846017424a8233001611141658da8846706fc776422d845a36940098daa845b002c0068ee081d3092c11983b101d225bc2f5889916560f84215822d00de137424740e981d23b721d8c3b10e963b840058daa876321e476e424b8496002c0078d86849736940048e3a846700844a480e98016369a04dc0e9013608cc12587bf1c9e00442b58f6284973db46df8009001a393c7b18b2b07ee108c0df8f328467028407487bf013603a41d883d504962cac20a839d084608cc15984c5037e3e3a1eac3d5076323d472880091b81092e6de80091c99026e050809b0496422c7088009001a3a7483980d309620fdc1ea885102ee125481f908707be11bc844424b84961efc074424b8762026c21a84050496383c0048e9a849710c412582b908962cac20a8423037e374a225c009125e1e9c5958415101a108c1368e60886b026c2188963049510c600680111b210ec604d80e907622cb423c83a1086200843a585ab000d10c66fa800d20650ec60a6824b07aa0ec2202ce0b00123a621d8cdf500123a0a125ce0500123a4a04dc0e90496026a1cec0d309622cac20a84a321ee039c07641c78c26052e3af91148137026c2b5809b01d2052c59683d502af380c0048e90829703a404d8b2d07aa052c70080091d1d052e30983a1056a079c0ab80d50296001a0abcdd10012397a0a5c269029623fc0048dff1bfa0e1c2588b2b09820ec20a5c5dd02ad026e0a580a10742071c04d904a838f00343a58e02829b00340e3414b814203a40a5814d1c361d2c700414d8742003404d904882970ad40f3814b029a071c06981791bed05360a68df7073a37520a6c74b029a37420e3c0110e96363a0a5c00d038e052a1cec02112dd071e06983a1000e00847d2814d82a6097c10e840e8297003400481f71d0903a6074814b1e8a004c0058f630ad636fa0a5c14b038e3d4c7a88613029a006c202805d060244520a6c479029a3d4c6dd80091c962cac1fb8423037e01720a6c3a1105e006c0a641c78026002c00781c70c26396c6e6839d1ef1071e0058479038e0b442b58dca85a30acc35341c78016004c1d08dc10e160a520a5c14b03ee3d0a0a6c69f000d052e168814d029611ec2f1800b038e36f2168c01308f20e84168870b000d101606a83f98742001a1fbc4b116560ef41cd83f907610f663e1901087a725047f642d18042006c43c40e98bc603a40a6814b05a20f641e99007200a40048018613057220a424384c103a21f246f243d3829a052c2f1800b07a60e747078e11080a382a1ecc5e305620f641fb852f084f0e1420cce81001237ca1fbc2b103ce07fc29780d507421a6c0038e7f003600246f843d9829a052c2f1800b07b20e741fb8e310b7e38d21fbc2b10c261a9a1ecc38511e10b46074814d0296178c16883d9038e3faa1ecc5e300160f4c1ce8df507ab034c49143d3870a221a168c2d101d10e762f1801b07ee22641ec8431075d0b460a6814b074a178c0fb82d1073a3fe47fb8ff30c260ad442288ad21de44ac370841f08462caa168c47900160f4c16883851c050f4e1c28e0085a3184c15a81e70d5622d41e940e988f203a420c82d10b563fec00583d4883303a41d08013001a0b4418c8de485a30ac429783a106320cea0f3c16106020b42074c0e903ce07dc81941e78742004c04d8fea81d303a40fb83a11fda034c14a887881d303a40f342d18a5a16a20f3c0110026106401081e703c224ac0e48e811cfa39ec3098647056a0b4220cc00d00260e8418c8de2882b00542e881568537184c1258f0a829b178c487814c83470a6c0d144058572184c4dc40e98bc603a2115c22b0b710d764888ec6845f19641d0916a8297052c428822f0c9e0d72117c14b0c9e08ba1cecfed029a3fd2150c2a10349055e1c284b11656055c5938929073a0ec2074c65501d10f5e32d858087a70e8414a8dfe82af16ec0ab41d381a2074a1e3c1950fb90dce2ef80e885df0bbc1b9414b8bba052a1cdc0d1084d0d7625387ae869b265456f433b889a1ca213cc0d11589033613c80cc81ff121407f426d8c2609b2019c1950065042e178810a8627034c2e542c187ea0b04493422f808a249c225845f10a1079e01085dd019e08bc27f41b9867212420abc0d502ae2042078c0f1006601fc2f18fff0372408c159811b03ce14bc13bcdeb001239e20f3c385201506e60788135874224ca08dc3a1052a185207ec3a10e7d03c601980f120161b1480a83e30cea3b9422087d70fea26ac0a784c7046a061c4da8f4a81e300cc1cf901500fe00ac81180f11dca11040198fff2046268c81080f78b463d2a078d0df1bd61df47a540a782c21c32052c499017501fe01980a701a2))))) (q (q (q (ReplayFast.packedGroup 6 0x12dc50f851e808713fc0a980cf06a209645258043027a04342ae853b0b1616240a3451f86da367a282c433122e0e7c068849502a615c41c585b900ed0ce621983390b4906e621184c10a3606e2062cb2b002a23f42e88a4d049a1864105863b16120c2c06240e39c2236fc26580e289ff287c0ac44cf9e5a1a3479340b9888205a405c90d8812b1414267809484d303541d18269000d05660ac888700f203a2251c65b0945137e258893c82b3056412580790459122612688eb041505660ac839192560cea0acc00b001e05644958d8882b300840ac800b001e1e6c258807902ee366c47e83df0526189c6ce415980421224005801302b205e417d8e1483ef0a4c418415980f2002c00784b705f63622010c8ed072207dc0108de90012056473b440f87be1492086c39b021a0ef2021c4bd03660ef4021839a86631954259831284d3054c1348330872323b40fb84bb004205664a382250bfe127c0ac840e87170e441c54143828642b226ec8fb20111366009800f1d3d0cd680680111cf5078670480dd1c090086067802103ee0784834801112563a520f0c02103ee3ff419a800b1c0d050e06e90908043033c01081f7028640240f09015074623a21b9c0111ced07860fb8143049a122c0dbc64d1f2d050e0fb8143031640520a1c1f70285067e7a4885d2035050e7a4824d0916082c7cb82f50a522494015901a804300844918021066a01e425d4021898a003c0a189b1034e00820a1c1430026002c70941438032004c786908d1d3e001c13e85d31ede074c0c3852902c20c540db909281670c3c0a140218166195c010871f049a07841b9819e89af287c0c344c7811a061a21ac013086913162f283708977003c0058d94896f003c0058d96895f202c34a44a790562742249c4cb0b9e217c3fc84928947179443d449588661eda249c499130e05da244c5e50039079e0f38ffe890b05d429d447f87ce220223dc4d10c460212238c3e11fd911be3ae9012866312c419890f6885710ac1c641df85623d4a0dbc1b704160c340ef446b8a5e1b120adc15b0e55117e36e8499079903fe07f84ed0b2604f2222c6071be110763ea809104f10cc61cd82eb06610d2600b843085a307444be423f864618142648f508477437c6f44205842e081a0c2c317229503664478a7e805b111406c83f5016600cc04d845f00590366059803301b206143098205001638da102c61300160acc01980d90a5e003c6cf418581660364102800b1c5e06146e5420585a202ce05980d9040a002c7004205888a11c400580b3088a036470085eb004208ec30982051c6d08ee05980d91c02008422281e7077617ac1a4823a8167002c0594205840a21ea059c44503ce036405980211b7a10746fe823f0bee380a22cc527095d10761fa88510366126420e8764847f21b44d18dfe847710c411d40b3888a079c05985f7088a19cc06c84d71c0502ce339800f01b202cc4f785808167363c2f580b3040b09340f0852304e608fc3798204888b004c06c84450066002c0a68e1b0c260b42222c0d903ee028219fc0111d190c8641289a483cf0cfc04d811b088a1164811846b1e960ac41d085e72362409406c8deb0012154c49388511cf23b94215856503ce136c19080450b0609d2235c09b023603646f5833f203e0ff40e882bb090e0ac47a54459888a026c08d80d91bd60cfc22c83f50012245c73c44598566407c1fe81d10576121a222c09b0236036430a900a867f111408dc33f0236002c22c445f8366197222cc0d90136003c49384331b2d0f1e0058dae867f002c06c809b0026385208dc33f0016026c06c83c7034e046c30984870562371219fc0d9013607dc0058dfa823737ec0198e2c80d705b406c811b077601ac19f801c85ef11ec06c845908be26c406e82f688bf0eec08d806b0475116606c809b03ee40da218c0d10ec1036623d80d88643026c1dd8321003908ee10c801c81b310c403580d902360eec22c890b047511662b3801c8897109423640d981360364225444d8022397a225c44b023601ac7d2444b8bd6046c3c0806b0039111604d81f71fe1046e23d811a87fb03c4019901e823703f408d42f78f0240ca08dc16d02350b560ee830d1691046e00d811b05ee111416a801307fa401a16ac09b05a9111617b84318136036606c89b087ef23044298f5885ef046c00d81f707ee0bdc83983fd8c26178c1a442f785ee404c7708fed057a3d1a17bc3f708620e8442d861320962da4853844521460bdc1fe89750d320c0a222c5bf1ef110c621886132152412c159852f086b003c754443190e60fde04d909d1e1e41ac8218f71057b0ac40f34135856a079a08dc1350136046c17b801b0bba164208dc01b07420fdc15e811a882b03744d8411b87ee026c08d82d580263ffa08dc09b01b2046a12ec25d05a90fde3c4801b01360fdc8358ffb1ec641c48368eff20de00cc26681612066147c3a843f780360fdc20a8f47080a24ac0078e50882b14a420a84312022403477084cd0f1510c60128033086221b482480cf096d10c6822892b0b2d1056789885d21490fde2f1809b2016426c84b8f7107ee426445582b50f8e1e544348530880b3d540198f4687ef410c019900a87c3004c0088e7087af0ad41e58833059d0f4e0698760813703f404d436391360d8c23243b1884a) (ReplayFast.packedGroup 6 0x246f48609105a084a0e8c571122e10cc0a9807704561ffa0d5c1d100d60cec05381d100d6074c0c3852901d206ac29782b303bd06ae13e825f10720e040da882f0982058415881aa847301ac03c41d1814e0234124879900d61e3412c844500fe00841598239030e07446f787711b75074600481d10802392a11cc2b3091608d40d882390c8900860108de484930bfc05342398f4a1334109c89f068107e629384aa83bf404420a83d8814f01cc05381df0c26149c0fc84dd203107e603980a703be184c2e7882306da10e40fc89a50676130410941f980b201cc05381df0c26173c411846d06da10f422182fd134a0eb42a884f319f633dc35a41dfa03a404c06e89b108dd038621784b90b49029e2fb80a700fa178c21340a780e617dc80e4073811a006403980e11fe2029c1fe81598e22192c30f822502461c8a053cff11ffe056480582bb08820f3c80f81df014e0e3a0efc441079e407c32583df03f210dc81181c911a9059e3b387d682b30e7c15d86d50f4e1f345b482c320450386220816702b201cc00c81df01c23fda0efc01902b201cc0b3871f03be11041dd87430312126428d89b70902130440e847521b617243eb41df8882194c40982031fee06e489c416782b200647fc801902b20cf40adc4cb1e850566039815902b6059a070c4c901c1059e2208167077e44e47a841b98a3614a40c3830f05b2122a0b3c51b0a52061c18786fe82b70064039815903860efc7a281c3077e080c220816682b308e40dc815b02b1031630980c48373080c332839d03be14ba07bc5cf0ff20f0c1d5885e816b0c1c4f34073811a006403980f7016a3fc480581b920463ffc159846a83733fc41fe81398bb214fa05ac0f700e600640dc8ff51fda02d409c8470816b02d47fb413984fa097c41c8381027206d20dcc24903720a32124c073037240140e183bf1e8906e607b844104a20b3400882490a5e0ac40dc42cda01e1a448084251888201cc07b801903860efc0b3d1370982059c15484410c021fe440687d708360ea420241c38a3614a40e18b72849b43fc42f87a10cce130433440f780e603dc046839f00323fc41fe8fff151e408c1598441049a061c2d08f4a849b144c2458817046a0944207850081ef006407b8feb003203dc7fa8073003211040158ff705ba22247a140f781ee0934802828d80e6132439587f70ff620843a287e1030e122c11a88971e890936015807281ef0e7c0398441126603dc0dc42499cfa1a4473f41b99ea21a447a740f785620fec2524073811a01cc22080f7049a0d441b6828c81ef402c15d83cf0b5a407c053c423084a1e8c1128e7880fb10cc2ff82250b4a01f43128569065a1c52039c0a708820db400c8ff90492023407b82b109960efc23b84a50d2612643fb87e500e503de053844106da3d4a053c019011a092405386851fe2341468082bb088216b40b485cf081a43642a585730ff21d143eb845b09ea0b3426940a781ee0d4405381b90882184c3489030814f173c3fc84410e56029a07bc65d16e24084811901f088203da1a8c665205d09260468248851b127423b8f52849b199480942499ffe08e6332900683ab09fc27c806e82b3199481840a786da40c2046c0a703160232053c08d11fa056404d901d00323fbc80d809b014d0566046818b011a1f4c0ac801903aa06e430990310566088e22084b1002a2cac0bb85d1084610a421783df0fae14043fa82352256106c28d848f0b1e15da0eac6d701190566046818b04461b5a046c08d0136402400c8fef1ffa026c23c80111cee08940ea8350814f1a6c7fe408d82b20e8c4998159014e08e4808808d088201742d08f468473029c00c8159011a017411c8441049a191c2d08248849b089429781d5056608ba11cc4411fee16847a140a782b2131c00c84411fd640140538f4482b31f4c0ac41b98c263fe20acc1590372184c80941b982b206e4309903083730564126865503720194309839c837306e414682b304720562146c22302b109360dc8159074625d411182b304731104309902b07c6140411a89ab0631088e309900682b3056480881b91ff60d5432a900f01361104111900d0b463d1a0acc3550caa11041e78239205201940ac85ac84730d5432a81b901360d8c14682238c9608e421187a30c3a088c126423980ae0e3c40383df08b9019632585ff044a08e4032428d88820f3c1468f4c86c70a347a241b980323fe430980d300323fb422083cf1fe61764201816921b206e42d6435581a602e21a8cf4b01363d2213bc61306a909a61aa8ec284b337b40048e7a849b1c542d885bd08a20d8a021c48d15d100860048e72803300841a880190e950086021802106a2006412580791dc105662128e7e804300840ac41c189a21fa44b8415986a200641c840c58882117a010c8ed02b20084062815900421f4c2f2824d072e07020acc4a3004301e4010804304ee056412c80091d02219c19e42599be60cf42658dba82b30e7c0108043088224cc22291390a52135a0a3c44109f9038e3099088808723b40ac80e3049608b4134804281c7002c0ac8021028e03a444382691c12110427f80e2828f05640a380d504b20cec0a9833107161226112849e84b305640a3826901aa0de4005800f0bde367c30984891b35051e1c8815900421414220800b001e)) (q (ReplayFast.packedGroup 6 0x60c24886d70985012604d817b001e0122071c0410f36026c309815503963db40719087069e422a0e5c61300821e6c0e582b304463b4c793834f1e55072e30980411e5a3e3c158822283073c241ae8f0482f7210c86a86d705b63c942ac8ed082df23f4020411d8082047400a85d111fa24841ff84b10b4a060c069809b04a605bc496848f03aa119c2c5864082df163c276411d8082026c258893f034e008c1e9404182da0102024ce951d5a3abc2df8e528083010408e839f034e01240bd84bd03662da41ef816f0396184c1e681df039e26e442187950bfa26fc1fb908083bf06cc1ef839f16d241fc8608f1f166e077c7c241cb8776430c0e781e682df1edc211846d03660f7c1cf8b6902de12540e5839f16d2073c0d683c9001e3b020e5c49308ae3e3a0b7d0871afa4334264816f056616744ac81cb0f9a21bc3fb896522021a5441083450afa0a3a0bdc041023a05ec0f18613081a1f040fc807d0e8a0dd411a81cf0f3a081c007820d1d6e098474b41f9a17e41fc18d8f8483c705ec020811d2186431c84185bf1f1105ee020811d0bee01f40bd81ad03c616fc0078ebe83c7003c72d41ad801e3a720bdc00f1d79012608e839f00922da40bd81ad216241d434d90ae835b1edc211846d092a003c759417b80920474035817b073e2da401687b7084611b403580fd1c2201e40048e9c8093010408e8049035a01ac85590ad050241d20d6c11d0092084c0bdc11b00163822024c041023a012403585f702ab41f485b90bb0b7e3e0a024c041023a002c2fb8e111c6a38c42df8dcc8083012402084bd127e214408e821303fa002c7168daf0c261b5a024c04103660f7c25e893f131204740aa80490a4e1534309800b08ae372a024c1b307fe0f7c25e893f131217b41cf80e103fa07540968235009207340d687a70ff225643eb84ce809338dc7088db7088201220aac0410f6e108c25e893f10a20474236822a825b226c2ca8b6a8083010408e812d02aa101c49f849902f6184c3ab8423037e1b5c87f81e30f96034436387071e0505ee863908303f23e220aac12d008204740bd861302aa43fc59b87cb05ea002c71490f91c1105ee0058e2c82ab1b5c1e3412d80820554203893f025a05ec24c8f7b20ea17c440086e282ab01045b8811d0cba0554109c00b1c3d01065b8811d0cba1764020822d080e24fc24c84b90426192c18181d50d2e1b2c4c68465046a077421c88170aae078c40e83ea845b2dc40aa81a7045a184c07081fd0426008c0ea84310e4e078c2328529001610e44e88dcc845b08b40fe8339018a092a116c00b09263732020cb71023a19740aa85d9045a101c49f84990082184c83e90bb1f0607e61818293132101061a981e303f2034449f8499080e047483e90bb1f060a4c37186b9001e183c75981f3008202d4153422d867212ea115c00b1c49055642884b509720ebc02284e30d320b040aa4215803e10c2109c429071901ce25e871d03662b7c3db82a51332186c039411d806e047415d8f4b166e0bd44cf8ffe823b17dc08e41fd84a6020a08ec39f006e40947a981ef203a094c59b89ab05ea3a040048df321be0344803869d1605020e070889b16d6113c1c9811d010507be07e803680831d84020868083cf42c47c484f12191077e17a81c081e71c7456f80f304e607f20e8c20b042a071e185806283870e7c0e841b781363dba010c887004106ae2cb8334834710d41ce419f80320b2a0bcc29702f105fe1f081c680f7195403d4145802e15e2016c195005903ce15280f28217029c7f840bb83de068a053c16b003102363e4827480e714540854037806e02340398ee50cb60054053408d811a029e01b8ee100220c1471d408d806e3bb40398ee501363b8c59584b1084605dc1ef8613069501ce01b81451dc2029c039874309320234771817f1dd6198c05d86d31dcd05fe01b814502fd023601b808d028b01cc4d180a7833e00dc77481451dc2029c77180731dd6132419183df07c61c8c773419f806e05140bfcee101ba029c77180730386048477383e30a9a3b0a0a2c037014e3b8c00c8edd1dd201cc36c8c93073e24cc77584c91dbe0acc2ce82dd0f4e1f34437843f035e06c4141828704ba1a52053c037011a08e401b85e3070a092a039c0371dda029c03941258992027c19040a7806e184c1344073806e3b8c03980371dda184c01b85cf10463b0c06d817f1dd501ce01b8eed0c26149c03980370bee3bb2046c06b045901ce01b8ee111f63ba201bc08d00e600dc0f39014806f00dc00c80731fde029c01b801900e63fbc0358de3024a01cc01b801904723fba092c0091ce1029e7f680dd07420a54050406180fa39c201bc07300c200dc053808d1346402406e8011001a39dc6f4827d04be20e40878763053e126434080eb1f2e051429483eb103e1dfc3998124814f40747fe8527014e40240088e7701ba184c293872d0dd23e5c20f81530bfe44ac17a824e814f184c3db82030846406c20f82b3101a1802030c0370f1201ac03080e908de0cec12f882f057a12240ff4061806e080c03587b70846125420c844500c213343224037814e01cc0d58ffd006e40240088e77029e06da01bc0730356029c7fe80371f2e14a4015819e806f0e7c1878513091603442188933046a406c04f82b3036220943d280371cee) (q (ReplayFast.packedGroup 6 0xdc80f9023017e005c86f83e31e96014c0e484f081cb05b42f085d301ba039400983d921be00da072c0dd02da178c2e980e5002607b2072c01301ca1cec3fb8821099205b401b84a104a603dc11289d7063103de0b6824681cb02940b685d90ba203940198037166e06e417a9127200103962ec80e502da004c309902a81cb1324052816d0bc617642e98b4101ca00cc16d89d7210d039622b83e501ba07aa05ec16d006e174459b81b905ea449c7fd40af899203da052c5e30bca02940578ef30942089410f817e815f02f42f185e5014a410404c85d3015e0864072905508da004c2128fef0fe63a1a057c5e50bc6197c08b8529015e4154106856109320bd48de8161047502be2f185e5076206fc74384231356089414540a5817a026405280bd0bc2179407c80990bc60f7405785d90bca05943df82550f7e17942e38343020505962f085e502ca004474789d71d2105962f285d30022039472f40af8bc217942e990491f4a132406881cd1d0a00246fb8f5521be059477888c30e56412c3fb830f015d073606887bf000e3fb443c80171de2074c461904a81f317842f280bd0132176407c904909921f8440e882521b61f043958ef1166e0bd44b88f5481f303e444e861309ee040e0098ff881f301c43a184991eb6198c7af40a58bc217642f29033207240f41f189d7207e02943a140bd8bca410c04c801100263a243f9810a8133179407c809920860044009810b0f7e3a2204cc0f9020602f42f085e5209213242ec9045208e073404c8df702fe1794059883720950266264809912fa13847f641cd8bc2179482485d9208a1efc7f68f5510da40ca05ec5e10bb217942e981cd01ba0044009800d03a23a2c05e8e8e83a3001c3df8037002e378a0e6c5e10bca418c26485d920ba1cec3fb882113ae00443f090651d1a053c7d641038bca03e42f190410bca178c828849d0bc2414c2ec904f206a1d347ab40f98bc617842ec816d01f2040c0e69009211e424c84881cf10323dba0e6c0f902da07448078033214e07343098842839b074407c816d201e176484f81cf0bc242942f1810321aa1d3c4bb81cc83a303e42ec816d03a2403401990a30c2617640b6900d0bc2428420687c1068e41b20e8c5d30bb217842f180f9020605b40e88037202213241688de7002e15c47ca90df00fe3d1c7fd90130572099a0e8c0f903a217847bb85bf20e107460e7834f0f8a073607c8f62820705b4846900b212e426c84c834f1ee103e62ec816d0bc617840e68103215a431485f902107c600cc0e790c70c2619b4421878f01f1040e0e685e30bb2074485985e1217205b480c80332176073c0818f7e83a305b42f085d903a2075411f8037205a40bc264873b0fee208412982478fc20dda11fc1d507c600cc0e790cf09e23e320eac16d204e00cc86541d193ae05b4009902c839b07340e8801301ba05b42f1803703aa00345a18de883ab05b42f083e3047d07462ec81cd0bc617842e9816d07fa074480a90af2162073c477874512ee3dea0e8c16d03a2004c01b902321be201434f41d182da18520e6c16d0bc617842ec8247203e430485581d11c4e07345758f8483a317640b6901f0066430c2f190ab03a23ad42128613076216b4337844116863c7a0e8c5d902da407c01990c30bc243042f190ab0ba6174430985cf0ff2075486f81d1056618aa0eacf1f088204540ea42478bb217842f18246835705b40d5424781ba05b42e98013006e405c81490df11ce37b211dc16d1e863d5c17b8239801636f2116cb69005908ae13582790b1a1d02088c5f71ec1035e77d80851d89014e029804f0222035c453807684471a1c7014213844a1ffa106d0510e8641520fec0151b8107e600a901083db00dc006823a8187054c1cc83308123024406182bf027907ae01b83a521be0fba0f4c16d03cf00547fd41d19086121c86d90d5039206c414c823507be19220c4c18906b21bfa0cec1e703a102ee4aa819d017606940f582a283a306443de81d083cf07b414e41e3a0d2077e0358e04807b25bc01e807483ab25d47c241d180c606440f441cb85da02c20c1c5630a8105ee22090d882df1ffc3ea8271040d05560ee81d1040d04763c9806282071f3c06d40b3843629d416a80b281cf11042d683a902cd02ee0ce81a08167086c3d58a7500c5008605d825b048e06441504015802a062c00a803302da00dc07e80b3002a00cc0b6803700420e7c80b807f21be3ff47a48de905620f6c49740b3802a00cc0b680370042154c80a8ffd002a00cc01b8553073e2a3c7a4901b05621a2404f8601104a1db43f08483020607fc3a9851b02be02ca02fc4b5164d00c61b7887f07d500860738015006604740b680210056094c59b900509160c347ff8f4503fe1fb429484011bca00c42a6402182da047400a803301ce0e7c01582531e8a40142458fff03fe017c86f8020823b039c00a88dd01ce0054019816d03fe2cdc17a802b06c20ff4294912716063d42073c01501c700cc03dc16d006d01261cd80e70779010613687e3106100560b680410962034c04d839f023a00540248036802b047402084b101a6026c1cf80150093437c0708b2b085205dc20885b30a12145c24787db01da04cc59b4015808212c45958423002a01ec04d811d02de1e6c06980e30092210c87490d50a36) (ReplayFast.packedGroup 6 0x1ec04d8ef30b9e1fe449083df01ad019e00b80b11dde174404d8ef300f63bec0338ef9108621a420687c10b9e1fe407480171d8a13441c388ab056a3bdc01b81f108f502c603d809b1de60e8c00b85cf0ff2035c1f189751ded019e03384f702c9019e0338ed701aa0de477840679dde005c0588efd060214b40908ef90caa12cc0334121802e0c04296884521f6220c01b81bf0dce108c3818a7c81d300346d3407b80f623f411940b1898a1f4c37280170136038c7798ef70b9e1fe40c58ef107c6035a052c0091d0d005e00b800d0162029400b800b001203a40b68e7081d303a400b800b014a1efc17f8fec81d3005c0058613014a00940ab87bf1ff103960b68ff881c303ec1f983f1014e0d6c0ec85eb01c20494037872504ae0ebc32040a582da039400b8025002a03a2032d18b0099005e05280e50c2605b40328037002e0484009907282430054052c0170162184c0528e9102da01940078036814b005c058816d00ca184c01b80a5022f004c825405d80ba03b6029801c817b3a44008904a81630aac0534065802e094c03289ab0c2606b4803406584a6029c00b861301ca3fe44d580bc809b07ec0c983090a39005e0b6804d00ca00cc0588033006e014400a8253091603f42508159044a005c03f80bf2001005e087801702590196053804d01da01ac090818700ca045c1d180d321be05ac7aa904120663bc422085a10fa641220b5c3a301a6437c0b2c013006d056650c8802822f019408b80a7027200da08bc0a700ca045c0a4c0132085045e0538065022e04e6250822502fd04b686f82ef00aa18442878ae30b99045e053812100ca061c294806b102a004c3f783bf20810196053839f05fe24cc03281171fed01960c58121030e029c032803702163fac59b852905ea048e4928f4280cb0bfc05380648243053c053848b04a600dc0bf8065873e0192076c0a71bc603b40b584a1044a03be0078d8e81db006402680a1073e01e4032c933022d0136032804d01da378c0778879001e01e46c740ef966e004c0a48df681db013401980b181ca3792032c1e50031013609c815913da04e405885d906e2192c0328121081201340b280ec809b01341b240ed866603bc0f981ca80cb00040028a1912ea1bbc032820b048607740f9810f055902c62ec864b0942094c59b873d1432089431e856f16d604b418686ef066e018c29289750c3a07cc204812308d200142b68759016213bc0764165897e15940b2412583ae064441f4121886e0c0c48e81f103e6144428c40bf81ca0494019816d017e014c01b8253091607fc0d1871f11ae2dac1fe85290241068e00a803302da00dc59b84a1044a0bd488a8646817f11e405f4125802a1b6409240f1802a3d1a072c0f101ca184c00a812582da00cc01b80fd0942036c112837281cb039407880bf802a05b401980370942089405f81ab0dca39e4008900a817f05b40198037017e01440b6833a81cb03c409280e5006605b423c8053006e094c59b848b05ea07fc2949127002a404429f900c81cb04940788479006605b401b807f04a62cdc24582f503fe0394294812103f1049609280f082cb1c4c30e412581ba0e94019816d006e12841298b37044a122c17a81ff0a52449c323812184a6122c250847900a6195c38f856f0242190430b8439089e0dec89b853d098216ec2ae87430e6103c607883a50c2605b40098037094208940d140f18c2605b400a80f1056214bc0d1410382da07ba07bc0151e2d03c600a8f7881cb1d3c33c405380a60054034c16d024a179403480f70bc23fdc26485d91fe6039402985e30ba617444d18ff50d7603c408181b902ca126413f847d0e42206c37c8791127506e62e881b882073fcc7fb8ff50d7616d42e18905085213943688de317ea302c20b847e81e33fdc2648ff30a36059424c810308fa2414078881c82cb05dc1ef854d1e85040e28d8ff31fee132401b849904fe11f429b8589103a207c7c890db0efe21940818de2824b17942ec85e100a6039417f8117801e268c47f41038de2437a07bc0e500a60bfc0b685e50bc603dc74340f9801e3a1a07bc5e50bc6003c7f740e580d2014c2f185e501ca17dc82a40f1a1b621946f140e580d2014c2f085e501ca419c30984931ebd0396034816d00a6179407280b31ff1039605989e3017b003c74840b38c262402052c4330f6e01f204cc5cf1046414c7ab83dd056a0b3c3a3897b07961ae441a905080d3179404c80a51f5202f43df8e89001237ec81b80b320b60c0433e88ef037e1e1403440bd8bca02640528fa90bc241642f1904d0ba6042c007800b1d1237ec7ac80a31dea11042d090368147094c59b80a321bd02962f2809900a6174c052810b001e002c7448dfb05ce15c2052c0990bca1efc74480091bf6086c53a8154813f0d340794099802a014e2f080a502da014c07280992016426c019909d0c2626e415c8f708133014c2f080a502da027c80880332152355c6aa85e32126026432f86130a4e0e9a04fc0e500a602940b685e3013e036c05e8033039e41cc15983c91371036e0b690090066425205ec0bd2025027e02980a50c2623bc87f809f1042036c7b140e580a602940b685e30bc2176484b90a1211e403401990a3024a41b205fc16d01e1014e05285d901ca178c2e985e102da004c3628615202a)))) (q (q (ReplayFast.packedGroup 6 0x5c1b7413b802e1d1a097c017079504b600b90fa8253005c4234121802e436208ec017059d044e00b885e81eb005c2d640f3802e209a075c01721fd03a600b884481b3005c26a40d7802e108204ec01721dd023e00b80d70092023c82b809b20a2110404e9047079e004c0b3905d1fea0f9410f8ad71bfd027600b808f20ae026c82880d70dae0122047c08f013a411c00880d8813b023c0748dff05ee414404e906301ae01241cf8933018a419204ec08f013a41440358dff01d3002406cc7bf1d19027600b80d7013a0122047c0172076035c0248ff5011e418c016809d20a1023e00b80eb1d1a0364832808f07023fd406b8049029e06d47d684c1104e110407440eb801e3fd206ccff501b203a6828806b001637fa06cc0d700920cf42658f5c81af035c8238675067d035e7ae801701fa414406b8fad01b237fc02890570a52132c44686de81b319d40048e8c81af03f482880d720ae3d7459b830f04ee419206bc6751d1a0e640048dfe8197005c2494087802e22d2036c0170819016600b8736809f000c86f40478006001a00ec141141604ea001c7bf008e043c027801d008e000c02c805507460e7c340839b053e143c2ae84be80b300740658046809f19d400e8047074600141cf810f0d020e6c0a9829f0c1a16c42d984be803b011c1c48381009e01b41d180d90ba60074043867d06222cdc02487f1233a1e1a023c25f0746036403680e9009e19f404385d3003a016401280eb04420cac1dc8209065e00dc196832911be01d445d88d1025a156c025804711b622cc28182d701ad03ae00181dd01d6231c35f80d9009205843f840e9816a097c0ee811c818f018c06382170fa9023e13e825f1071013e13e804f04be043c41c404f84fa023c41c8003018e09bc027408f80da0e8c06c87f1011e012401b85d50742174c1c080e901e600740b080f509d6062438f86af05c60b8445e8199117d03d61d183a1036a0f7446240f3811e074a074c5d5233a04a40c0830f0fa1023e03683a301b20e84047838101d203cc3f8816b09d60f74469810f028a0c9c45881f301ea1b04462868102f9023e0ac8205011d03ae195820b06ae018a066c017090d032e17486808193005c8a5406d802e033409081890746000c2ea83a10ba601b4359824508c222e4089818f03920612036c0cd0006001417082e505c601544268121019a05ac0c4800305ca0b8c02a83df009e0324154815d073e0e842e9840b0c1601b426081bb046a032a036c003019a0b94171804f019204840b5818905c2038c01b80050baa174c35683250d0203ac132801d00da04bc096415d819a04840b580e3000605c417082e505c601540ae8005109905760b5817105ca000c171804f019201541708189006e17542e9818d0d5a000c02780c9074600141d083250d0203ac132815c831b0e8401b83a3000a11842c3868101d605760ae806d025905c60b8818980060e7c1d082f105e61b34365861082e30e8c00180050baa0e842e986b3048a1184273850d0a0e215a0b5c3a30baa0e842e9816b01e61acc12284e7115e22120b5c2f105e60512090c3a301b20e8427582c702d605c40b583a301b20b1c0c48853062e04820c4c01707460e8427585d303123d947a482b3006643bc1e58f8321fe0bd4180828910420c7400e4189899206244698033085905ae1cf822f002e0e8c06c82c7074213ac066818d032241ec80d82b1137200cc46990b502d607cc087814483230e7c26588d3056240140099070831b0e8c1cf909b0026408a0c4c4c911a60acc4eb8f6c82e3005c1d183a10572234c26884cd05b641d20b5c3a3073e05ac0b88013213505c61cf83a10996004c849416b87460e847c08ed11f1e19947c340cd9356056407180cd016a07720acc3b9031903361128209056e0cb41948075006e0e8c04385d3019a0072097c3a3073e04ba066c3a3000a0e7c07580cd025a04be00986a4825b234446581971199048600b820e815f005c05740f385ca0b8c0a240e985d60ba40a240e7802e039a06cc5d303ea029a06bc31f0f6902ee097824102e1023600b89670bf1019e00b884280bf005c1b5404980ce005c77a80311de23bbc0248efd00be02c4074849d1de60dac1268efa80bf005c0248efd0e8612640338ef500623bc4046805f0312146c240881f2256155443e405f811a017c018819d01760f52046c031033d017e02f8ef300620484778405f806203a4778404980623bc407480311de2035c00b8ef300ce3bd42938eef00623bc413d8efb0092126424e80b10ca2005c29388cf21fd012600b806701b23bd2022c053102500c600b80310092019c77a839f1266116477e40319dde01147778031016223e40798037073e08b2024cefb1de6005c03389011de900c60748ef100620116345801707ea019c77a83b51d8a108c1488ed7009210ac022822b131e3bea024c06b02b2369a022c3f502ee12e41da805f0bba10ac26d804508ce0232018c0e91de201ac0968499002e369c0338ef50b9e002c4068823006e00c476b804902b3002471e412d9dde04b400b85e700ce3bd41d080d923623bf2096c0171dee019c77a8efb0e8e3b12074c06b01d1048600b8ef700ce3bd411b8ec481af38f4033844b1de9035600b85ce816305b476780191df23c1c03dc01705f1019e00b80671de2) (q (ReplayFast.packedGroup 6 0x15403f8091011e01d401e80310996015403f80a3104a1f0487c82f5166e0cf402440a3807a0abc0184091807a00c404684cb134a00c401e802f000a01545b484cb008e01fc03a833d0a4e012459b82f5124a262c700408d8002011c339805500fe021407c404781a200c423c805300aa01fc06e8fa5011a41040b6807f00aa00c406e8fed00ea00f40028091209646c48d79049008e023a046c05500fe022603580a100cf1efc0a5405580ce01d401e82b1036208d439c808d00e900e603a803d0562019c0d881af01aa072411a803d0062132c03a82b101ba00043fc876d078612941d9810107be10e40af8089020a00e405580551b55019e86a806680ff000410880a680eb00c423c807f01ba05b47fd807520d2002c03581e080eb035401e80310996037403f816d1ff611e405180750066126c83940b7819600f203fc031007a032c03f80010ce6028c00a903480ff028c03f803101ba40e400a906c814700c406e807f0002029c108906d0326153a03fc0b700fe05b405380a2816f01fc0188479019e01d2059c03d019600c2051c0310326216203fc03d0062028c265847902da01fc06e80b3106e41ca059c03d0062032c051c03101ba028c0b6803101ba079c035803108f2005400581e081470054834403181a600c2046c15d0079022e00081bc8063022c018807b007900c605b80cf02920234067904d01a200140b6810b001e3a240cb800b0062028c6fd408d8116066c04680b3016f05b408540b382da0054805408d8236022e067903702da3ffc00a835e80fb0d344cd40418bd2010202fc16110fe017a01ec16d00790106000821b03f602da01ec041007a01f47b7806b02f10106020807d81ba1eea020c03d01a2029c3f78041198232f47a3870b1e6a00cc2948f79060204b40c04041807a3d8c06e8718807f03ec1f883f3035202ea01ec005008201f401f893301c6022c01e816d014e02340c3403d898a00f2046cec51ebe051c7ac408b808201f407180051266000411d80a7042220ec2cf81c50392076409280e1027e3e047bf8f7d0c86023203ec04102da029c03e879b04060054034c23b1ec201a4762407d808205b401b80a700fa00540078e4c80d33d644618f5e808305b402080a7002a08ea020c001002a0f4c0538f4301863d7c04580691eb2010440980b31ec10106053865d0082064c0c340c3800a1f4c49981111eb10306159812e816b000c74240ad800605fa04bc5290309024e820813900920bec7aa4091812204e40244091860218e47aa40438996010a043c06b10f10066043821f034a0a2400c40878db2108c1f487bf02c64102037c08700063e9c294808500de4102043c0870fe63fba043c003010e3e9a042c4df209a064c042408b80d221ea043c01303264102022c7bf1fde137c022408580063e9a03bc08509a20b22031ca1f00c623740714075a06e0374819406380060b7c031406f828a023a031c03f02fd015e0b68fec808b004c820403f80ae005401f816d014e011481a806b001637d2022c03f002a00ac02b816d014e00b40c58045011e414c826806313da37e400180a480c7413c09d8f5680af005401f816d014e00dc10a8fee807f00540b680a7003a062c0b680a700560d8401f4047856a021a020c00b034500fe022808f00ce00fc86d8feb006e042c7f98ff70076132443281a2807f011404780eb032e1f2c024803f0016032c0d1403fa06e41644558f58807b038c00e403b89a205aa00ec1970061006681a80411f4d000e00c81c3000500660498003829e00741cd80030aca084a001c01d0736000c01e830b060e1a0400c815301a208943ea80c100c626ac14f8097097e18bc09e4003844a006400e868102a6000c1cd841301a2043425f829f0355000e00e8681073600640a980d10006013c00380b500760c2c01f810d097e0a7c063403f8b621574306401d8032034400e8003009e001c023810f03a602d40d6803a803b089400e403d80321d0413c855d090900763ea87ff13561284138401982a603444b7801d095a12a400c809100ee00f40ba8226807b054c068896f003a12b42548019012201dc03a8279027a119c10080a8803308940d0803702de006400e84b3095212b4258896f0136054c06887d50ffe011c061803d015a00fc211868100de14d42748741027a03fc194815f092e0a9c2e882ed1356183c11a808b019203a400981cf2256423c02b8f10811701240458755100e004c02b9040834305bc0a9821d007a06820d6c217038d05be112816e80330e8c0688019087608a41188383093d030e3ea84730ffd00763df80c3003a054c1cd8331044a011a086c5bb0b6614ec306403b82a603443a082790b1a14ec2dd855d0abe0e6c03b803b1011030e1de839b05d60e8c2b880c3021a46ac194841c808f03443ea803b008d06ae1038209060e077200ec10d01a2054c1de837f065200720d1cdbd0fe226b200bc0170445026600b8098833f005c427417b802e05ea0cec01708fd065e00b86d68327005c1be4095802e02520b4c01702d102e600b80b88323005c1db418f802e12ba0c6c01707ad062600b8930830b005c2c24181802e0e9a0bec01706a505c600b83ce80af005c02b416b802e0e1a014c0170051059e00b844682c3005c2a3415d802e267a0acc0170fb1051600b88fa8283) (ReplayFast.packedGroup 6 0xac21c84410092014c59b825305ea190438f8185025a132481e401f80063932002c0210112001400f801b005200bc03c800b01dd00160028020805300a40104035851200fa010c02b209a00d47438011004200240078df91fde29d410d815503263e9a01ac02b00de4132015c09b005600d40228e86806b00d4015809b0012003c6fc8fef03162cac10d8a75002e108c0df81551f4d00d6015809b20821dac015809b008900ae015804b004a0284025802b004a019a015c04b004a0074027865b006a244c472802b0892113c3d4402b8cb6094c250802b07460134390823d000d013637c86170c7d00d659b851b0dea00d4260805108720132028c3c521c6035a026c25309422cdc112804c806b196c01a404f809600741298b37004a03543fc84b1009e174432c817707be0f041e1843909821904083848e809f12c41f6831305a604cc0c1404d8c7e042409b80a88097013400e804d0092012c22080d50fa61fe482481151ea901360b68b3705ea012c0288df71bc61e6c047806d0f8243e46fa404b801a039c024805109420e940098de3043a052a023c225043e39c2000c0010171010600086c6807f00041ca403d80021d8201dc001009d00e600090de800f000400340278112024c7d240218112410200cc0031d11005e0008021209600e47488425002e006404d9055074603d422080268073005c01c8ff90042412c00c809b20aa00f4024844102e222848304039822e008600080170032026c82a83a3032e009a00cc0e5007200640104039a096416c01d80030071008682a802120b500f6000804f001a380a01cc0391f6100ee1d280bc807340fc0388f608063038c07b402f929200b60408036805306540814027a1be012200cc001003100860658f608033002c13140179c06055c3df829a800b0fe4000c03101ba015401080cf0002021c02b400182da008400c88e30bce1de40678055000a023c03a8031000203f401b82930016005c4304019804e033c010805500ea05b40144005819e006404f8027019e008402a8075000a00a60168ff6800b00145b44027819e009c02a803100ea00f426682b50276023c017811d005204bc08986b905ea0a2424c868302a20822017c0cf0042015401880dd010e3fb402a80cf004e01d4018803d0276023c15a84cd01ba0474014818f007204bc07581130d72194c144882109321a0c0d284830c361b842d2904a804f05b402a8031014e00647f9802101ba4114013905f0ef2002c6fe40278042015400c80750d0a009c053802d1fe5009e0138055003200840358dfd00121efc7454027804217ac04581d90f0200bc00c8027009a38c2013c0210bd6022c017803d00ea0ad401884cd000200ec07d803f0082056429480f302c21dbc49283150872108c080815f0232009c02380df0b49011e0008a3b11ee04c4055804a808300842f5808b03b200640268894807700842f5808b03b2006401880dd009a428a017c0cf00ea00c401e82b5099a099c02a80191121008603a803d005e0084018801900aa413c0538195000200ec3b982b5008242dc26682671301010600c8055004200bc8278065014d00ee010802f0032015403f904e805f0154010803100ea11e401e803b0d0a04ec017816d014e023c3298098807300f401884cd00ea044c24c818c805f0084017803d007200c402a9055014e01d401d813b2176212c03e403b805e0154010803b20aa01fc85e403b807200ec02080550042001456d80631f4d01060c9803080770084018806303263f4a01cc055004200c406e9041014e00e4010803101ba00bc84a807508f200f4266813b0322047402c814305121ae424c86530cfd00e60209092805f033c02a8021006203742fb9040805301d40c4803c804300a401080b3007100a605980a7005223b4020801900ea00c406e8479007a011c017872f00763862017c03d0062006406e802f00b6034436d8fc480b700c403a803d099600bc24182b501ba00ec1f380d1038201dc08f8fc6808f00f401884cb00320374850819d1c3500a605381db006200f401484cb01aa208c2418575022615243fc846309f6115432f80dd00fe011c432805a808f00c403a803d09960354411848301d61f2c3b6801901ba428402382b50d4501fe02080a680b730fc6218366808f006401880dd0e0900860188021007a132c04b40218062037405986fc8033008402a807f0032000402386731bf202140524021806202dc0234019808e00c401e80cb0042011c49f8499080e0064000867300aa01fc03a8031007a00147f7805b011e0a4c3b28a8f20a5016e0d980468043016c02340198002011c339805500fe023400c80211fde016c6fc4021807a00c4265801901220234023805500fe034419e80490146378c010808281470234023805500fe00c402d817d1f2100660488031007a028c05d807f00aa024400080470ce6034400c40bb8122023400080470ce6015403f8031007a3fbc051c02f0145024601e803100fe0004023867300aa41540468ff91126016c701802f0db5023602a807f006211e401e808d0996024424180d10cf9024603f8055012202340238031007a00bc7018407017606cc04740bb808e024402a807f006200f4046802f1c06101c41287c1000201d487c82f5001e082410582c51d2208840ee4091811a))) (q (ReplayFast.packedGroup 5 0x36c6a58d4902da402406a81bf05fa0db4411855108a61f84279857b0eea1eb459f4019800205b4076400980723812000c0090042025400b8001003e00640098f748013002400080b10f36007c00c80131d91002600f80190746008c002800b007207f2000c0190026001400a8001003e3d8a000c02102da008c01286590002002402e8027005500260118005002a006407587cb03ee003c00580088057001400a816d0053000c19d4027800a005400f83a300723b22012c019052600940118005002a007c7bb402581820012011c0130031008600280150032004c00f81b68013001400c80331d52002470e401f8032002c00980050746007c01c801700423bfc0f181690002134432c907080430ac409781990199007e0028015000a05b419d81a701360e8c003867500450066002801f02da00dc59b82f502ba0064078401f803200760f4800480330e8c0b68037074a00e419d816d0cea00da00bc0150009002601d8009007605b40b24009800a05b401b80e30136036c78b8f79012a429c03687c1063641ca002c16d014e001400480191346007c00b401982da02b400e400582da006400480050042012401b8441004a002c70080af0b4e37dc4d18016804b05b40048203014100860b6801d0032002432f8005077600ac0108feb00a6237459b8253002e0bd42938f430996249406c911d1fee212438b82a90d6e1abc2c7850b09cd008600e8019000a00ac02988dd166e094c00b82f50472149c26584a701b1007600484f7003a005c00c8009000a01744d1802100920bec3f740218012007400b89a3027100760b6801c803f00640128004803b007400c86d90012001402e801f004205fc012c39f00720314024402180320024002802b0076012417d87ef040601a200fc0a104063804264805e803b00642938009004a002c00e80a100ba3fac101830102463fda00ec0090fe601cc0a54019801200ac00c801d0fe63a2200ec01100e6410a00cc02b206e002408580130016003c02990431bf63a2400c8813040600ec7ac8fa9002e416409a804880130024015801d208605b4085803d0016003c6fd82e71d110076004802b02da004c08540098012007c00e80051f2214a40ad8184803b002400e87bf004211347d240218a52001410f84a102f6012200ec005043e128400e4009804e007c010816d006e0d240048de2804f05b40564021803e023c01080b502da018c0304021808e144c48a8016803f00140ca800b001e008405680270692007c02484cb02d1009e0018d8e8043002c0098195000a01742948021002e05ec0218049004e01046de4021811e14a40908529000a) (q (ReplayFast.packedGroup 4 0x16bc04e8167024e04ac15881728013001400a8005006600040038003001a05b400580090299002e009800f000a00cc0008003001a002c754803b002200c2005c001000e000c004c52b060201b406a81290f0a1f044118285006a120a003c0010006003400280070066002c00b907303be007c0218f62800f003400e4001800a0054000800d000e0012001c001000a005c0068003000f41ac03d8f708007000c00f801702da001c00c40038032008c00b80090042000c1b44009802e008c0068005006641cc00483a1003e149c06a882316aa3d8a004c00d002e008c00d8017000a008c019800d20e6149c0bd800b00123bfa011c005002a05b40068f9502da008c003801e80470004006800502da3fec805803711ba2cdc80982f507a23d1a00dc00b03c5001e1d080290036001a008c00d05f63de2006c00d002100863758004802701ac00f40118042004c000816d006e00446f5803b0d890046002816d017e00dc59b82f501fa007c0088df30a4e2c0c6dd401182da00dc01d80111d02149c0cf402182da004c01b8de500760044739401f800a005400f8021002605b401b803b001a37a2010c01f00223a540108001000a01ec7bd4021802600140b68021017e4072010c16d089639da00fc16d2012007c7e0800309b1007e000908d000a) (ReplayFast.packedGroup 1 0xa0054006800502da002467d8cf7000e000406a8823101a01b43c2802d000602fc294814101ae1f841f5901308a615442bd84f30602)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38902 : (runProg 6 (evenMask 217) (s38902,get4 s38902 0) p38902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [63] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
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
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [63] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6669 := (m.poolC false [51, 60] [15] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h37 h50 h51 h57 h69 h74 h75 h85 h89 h114 h117 h118 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u101 := (R u37 Z1871 37)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s38902 := ⟨⟨⟨⟨⟨⟨(R u65 Z25 65),Z3656,(R Z7516 u89 89),(R u65 Z25 65)⟩,⟨(R u85 Z1070 85),Z5068,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1857,Z5842,Z1857,Z1857⟩,⟨Z2671,Z6816,Z2671,Z2671⟩⟩,⟨⟨Z300,Z3868,(R Z7716 u89 89),Z300⟩,⟨(R (R Z1275 u9 9) u17 17),Z5201,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6078,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z2997 u114 114),Z6958,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4778,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1485,Z5355,Z1485,Z1485⟩,⟨(R u48 Z2259 48),Z6373,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3157 u117 117),(R Z7119 u89 89),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R Z775 u75 75),Z4967,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1644 96),Z5637,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2409 48),Z6704,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3446,(R Z7368 u75 75),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3703,Z7549,(R u65 Z130 65)⟩,⟨(R u85 Z1129 85),Z5091,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u37 (R (R Z1897 u5 5) u33 33) 37),Z5871,(R u37 (R (R Z1897 u5 5) u33 33) 37),(R u37 (R (R Z1897 u5 5) u33 33) 37)⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),Z6853,(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩⟩,⟨⟨Z345,Z3886,Z7757,Z345⟩,⟨(R u74 Z1350 74),Z5253,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2159 u10 10),Z6132,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3032,Z6994,Z3032,Z3032⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4902,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1532 32),Z5374,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u37 Z2306 37),Z6422,(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨(R u119 Z3251 119),Z7155,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4992,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5683,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2461 48),(R Z6732 u75 75),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3500,Z7410,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z175,Z3765,Z7588,Z175⟩,⟨(R u85 Z1177 85),Z5139,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1990 37),Z5990,(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨(R u119 (R Z2839 u117 117) 119),Z6891,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨Z382,Z4212,Z7821,Z382⟩,⟨(R (R Z1407 u75 75) u89 89),Z5272,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2189,(R Z6255 u75 75),Z2189,Z2189⟩,⟨Z3075,Z7036,Z3075,Z3075⟩⟩,⟨⟨(R Z669 u69 69),Z4925,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u32 Z1574 32),Z5414,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2345 u101 101),(R Z6526 u89 89),(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3322,(R Z7306 u75 75),Z3322,Z3322⟩⟩,⟨⟨(R Z984 u81 81),Z5015,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5712,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2480 112),(R Z6769 u75 75),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3540,Z7444,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z261,Z3831,Z7622,Z261⟩,⟨(R u32 Z1210 32),Z5182,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2047 48),Z6031,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2958,(R Z6935 u89 89),Z2958,Z2958⟩⟩,⟨⟨(R u74 Z495 74),Z4720,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u96 Z1440 96),Z5319,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2229,Z6312,Z2229,Z2229⟩,⟨Z3121,Z7085,Z3121,Z3121⟩⟩,⟨⟨Z735,Z4941,Z735,Z735⟩,⟨(R u96 Z1606 96),Z5543,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2377 112),Z6590,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3395,(R Z7331 u75 75),Z3395,Z3395⟩⟩,⟨⟨Z1022,Z5044,Z1022,Z1022⟩,⟨Z1820,Z5765,Z1820,Z1820⟩,⟨(R u119 (R u113 Z2612 113) 119),Z6792,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,⟨Z3615,Z7477,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z3665,Z7522,(R u2 (R u1 Z36 1) 2)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5072,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1864,Z5852,Z1864,Z1864⟩,⟨(R Z2675 u114 114),(R Z6832 u89 89),(R Z2675 u114 114),(R Z2675 u114 114)⟩⟩,⟨⟨Z320,Z3873,(R Z7731 u89 89),Z320⟩,⟨Z1307,Z5211,Z1307,Z1307⟩,⟨Z2116,Z6094,Z2116,Z2116⟩,⟨Z3006,Z6964,Z3006,Z3006⟩⟩,⟨⟨(R Z588 u10 10),Z4805,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u85 Z1501 85),Z5359,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2273 112),Z6380,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3180 u54 54),(R Z7126 u89 89),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4971,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1648 96),Z5653,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2429 112),(R Z6715 u75 75),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3452,(R Z7382 u75 75),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u2 Z153 2),Z3710,Z7555,(R u2 Z153 2)⟩,⟨(R u118 Z1134 118),Z5100,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u118 Z1962 118),Z5942,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u119 Z2820 119),Z6866,(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨(R Z350 u69 69),Z4072,Z7768,(R Z350 u69 69)⟩,⟨Z1360,Z5259,Z1360,Z1360⟩,⟨(R u74 Z2166 74),Z6148,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3041,Z7000,Z3041,Z3041⟩⟩,⟨⟨Z645,Z4907,Z645,Z645⟩,⟨(R u96 Z1546 96),Z5380,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u37 Z2313 37),Z6440,(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨(R u119 Z3255 119),Z7170,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4996,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u2 Z1725 2),Z5694,(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u48 Z2466 48),(R Z6737 u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3506,Z7416,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z185,Z3773,Z7595,Z185⟩,⟨(R u85 Z1185 85),Z5145,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u119 Z2013 119),Z5996,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R Z2866 u54 54),Z6899,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z392,Z4260,Z7832,Z392⟩,⟨(R Z1411 u75 75),Z5280,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2203,(R Z6268 u75 75),Z2203,Z2203⟩,⟨Z3082,(R Z7058 u75 75),Z3082,Z3082⟩⟩,⟨⟨Z680,Z4929,Z680,Z680⟩,⟨(R u32 Z1578 32),Z5454,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2349 48),Z6533,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3332,(R Z7311 u75 75),Z3332,Z3332⟩⟩,⟨⟨Z989,Z5019,Z989,Z989⟩,⟨Z1797,Z5720,Z1797,Z1797⟩,⟨(R u112 Z2484 112),(R Z6776 u75 75),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3557,Z7451,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u2 Z265 2),Z3852,(R Z7688 u89 89),(R u2 Z265 2)⟩,⟨(R u32 Z1219 32),Z5186,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2061 112),Z6044,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6940,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z504 74),Z4739,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1450 96),Z5332,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2238 u75 75),Z6328,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R Z3131 u57 57),Z7092,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z739,Z4945,Z739,Z739⟩,⟨(R u32 Z1627 32),Z5548,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2387 112),Z6598,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3425,(R (R Z7347 u75 75) u89 89),Z3425,Z3425⟩⟩,⟨⟨Z1027,Z5056,Z1027,Z1027⟩,⟨Z1834,Z5778,Z1834,Z1834⟩,⟨(R u113 Z2616 113),Z6797,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3619,Z7488,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z3671,Z7529,(R u2 (R u1 Z42 1) 2)⟩,⟨(R (R Z1119 u21 21) u54 54),Z5076,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z1869,Z5862,Z1869,Z1869⟩,⟨(R Z2680 u114 114),(R Z6838 u89 89),(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z331,Z3877,Z7738,Z331⟩,⟨Z1314,Z5224,Z1314,Z1314⟩,⟨Z2131,(R Z6108 u75 75),Z2131,Z2131⟩,⟨(R (R Z3021 u51 51) u57 57),Z6970,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z606 74),Z4846,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R Z1515 u89 89),Z5365,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2280 112),Z6398,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u118 Z3189 118),Z7131,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4976,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1652 96),Z5664,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2433 112),(R Z6720 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3460,Z7398,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u2 Z157 2),Z3756,Z7566,(R u2 Z157 2)⟩,⟨(R u118 Z1140 118),Z5122,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1968,Z5960,Z1968,Z1968⟩,⟨(R u119 Z2830 119),Z6873,(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨Z359,Z4100,Z7781,Z359⟩,⟨Z1374,Z5264,Z1374,Z1374⟩,⟨(R u74 Z2171 74),(R Z6234 u75 75),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3048,Z7007,Z3048,Z3048⟩⟩,⟨⟨Z651,Z4913,Z651,Z651⟩,⟨(R u96 Z1556 96),Z5394,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2327,Z6448,Z2327,Z2327⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7294 u75 75),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5001,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1749,Z5700,Z1749,Z1749⟩,⟨(R u112 Z2472 112),Z6742,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3514,Z7422,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3799,Z7602,(R Z189 u66 66)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5152,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R Z2025 u101 101),Z6008,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R u113 Z2921 113),(R Z6922 u75 75),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4452,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u32 Z1419 32),Z5303,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2209,(R Z6284 u75 75),Z2209,Z2209⟩,⟨Z3099,(R Z7066 u75 75),Z3099,Z3099⟩⟩,⟨⟨(R Z697 u10 10),Z4933,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1582 32),Z5470,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2359 48),Z6548,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3339,(R Z7318 u75 75),Z3339,Z3339⟩⟩,⟨⟨Z999,Z5030,Z999,Z999⟩,⟨Z1801,Z5744,Z1801,Z1801⟩,⟨(R u113 Z2512 113),Z6780,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3564,Z7458,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z289,Z3857,(R Z7695 u89 89),Z289⟩,⟨(R u96 Z1235 96),Z5193,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2070 112),Z6050,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2982,Z6946,Z2982,Z2982⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4757,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u96 Z1457 96),Z5342,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2242,Z6352,Z2242,Z2242⟩,⟨Z3141,Z7097,Z3141,Z3141⟩⟩,⟨⟨Z748,Z4949,Z748,Z748⟩,⟨(R u32 Z1633 32),Z5588,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2401,Z6648,Z2401,Z2401⟩,⟨Z3432,(R Z7355 u75 75),Z3432,Z3432⟩⟩,⟨⟨Z1031,Z5060,Z1031,Z1031⟩,⟨Z1845,Z5788,Z1845,Z1845⟩,⟨Z2646,Z6804,Z2646,Z2646⟩,⟨Z3642,Z7494,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3680,Z7536,(R u65 Z117 65)⟩,⟨(R u118 (R u85 Z1125 85) 118),Z5082,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R u37 Z1885 37),Z5867,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u118 Z2776 118),Z6845,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z335,Z3881,Z7751,Z335⟩,⟨(R Z1333 u10 10),Z5242,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2136,Z6120,Z2136,Z2136⟩,⟨Z3028,(R Z6986 u89 89),Z3028,Z3028⟩⟩,⟨⟨Z621,Z4878,Z621,Z621⟩,⟨(R u32 Z1522 32),Z5369,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2287 112),(R Z6408 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3234,Z7138,Z3234,Z3234⟩⟩,⟨⟨(R u2 Z897 2),Z4981,(R u2 Z897 2),(R u2 Z897 2)⟩,⟨(R u96 Z1656 96),Z5668,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2437 112),Z6725,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3493,Z7404,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z161,Z3761,(R Z7582 u89 89),Z161⟩,⟨(R (R Z1170 u21 21) u55 55),Z5132,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨Z1977,Z5978,Z1977,Z1977⟩,⟨(R u119 (R Z2834 u117 117) 119),(R Z6885 u75 75),(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨Z377,Z4152,Z7794,Z377⟩,⟨Z1380,Z5268,Z1380,Z1380⟩,⟨(R u74 Z2180 74),(R (R Z6250 u75 75) u89 89),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3052,Z7020,Z3052,Z3052⟩⟩,⟨⟨Z663,Z4921,Z663,Z663⟩,⟨(R u96 Z1560 96),Z5407,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2340,(R Z6506 u89 89),Z2340,Z2340⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7300 u75 75),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z970,Z5007,Z970,Z970⟩,⟨(R (R Z1763 u66 66) u114 114),Z5706,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u112 Z2476 112),(R Z6764 u75 75),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3531,(R Z7438 u89 89),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z247,Z3827,Z7616,Z247⟩,⟨(R u119 Z1193 119),Z5167,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u48 Z2039 48),Z6024,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2933 113),(R Z6930 u75 75),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u74 Z488 74),Z4564,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u32 Z1426 32),Z5309,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2218,Z6294,Z2218,Z2218⟩,⟨Z3105,(R Z7071 u89 89),Z3105,Z3105⟩⟩,⟨⟨(R u74 Z714 74),Z4937,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1602 96),Z5511,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2363 48),Z6564,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3388,(R Z7325 u75 75),Z3388,Z3388⟩⟩,⟨⟨Z1017,Z5035,Z1017,Z1017⟩,⟨Z1814,Z5750,Z1814,Z1814⟩,⟨(R u119 (R u113 Z2602 113) 119),Z6786,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,⟨Z3589,Z7471,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3861,(R Z7702 u89 89),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1244 96),Z5197,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2083,Z6064,Z2083,Z2083⟩,⟨Z2991,Z6952,Z2991,Z2991⟩⟩,⟨⟨Z522,Z4769,Z522,Z522⟩,⟨Z1476,Z5347,Z1476,Z1476⟩,⟨(R u48 Z2249 48),Z6362,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3152 u117 117),Z7104,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R Z771 u75 75),Z4956,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u32 Z1638 32),Z5611,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2405 48),Z6666,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3437,(R Z7361 u75 75),Z3437,Z3437⟩⟩,⟨⟨Z1038,Z5064,Z1038,Z1038⟩,⟨Z1852,Z5832,Z1852,Z1852⟩,⟨(R (R Z2650 u50 50) u51 51),Z6809,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3649,Z7500,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3658,(R Z7519 u89 89),(R u65 Z27 65)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5069,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1858,Z5846,Z1858,Z1858⟩,⟨Z2672,Z6817,Z2672,Z2672⟩⟩,⟨⟨Z308,Z3869,(R Z7717 u89 89),Z308⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5202,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6080,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z2998 u114 114),(R Z6960 u89 89),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4779,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1489,Z5356,Z1489,Z1489⟩,⟨(R u48 Z2260 48),Z6374,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3158,(R Z7121 u89 89),Z3158,Z3158⟩⟩,⟨⟨Z777,Z4968,Z777,Z777⟩,⟨(R u96 Z1645 96),Z5649,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2410 48),Z6708,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3447,(R Z7369 u75 75),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3704,Z7550,(R Z139 u75 75)⟩,⟨(R u118 (R u85 Z1130 85) 118),Z5092,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨Z1924,Z5872,Z1924,Z1924⟩,⟨(R u118 (R Z2784 u117 117) 118),Z6854,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨(R Z347 u69 69),Z4056,Z7758,(R Z347 u69 69)⟩,⟨Z1351,Z5255,Z1351,Z1351⟩,⟨(R Z2161 u10 10),Z6134,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z3034,Z6995,Z3034,Z3034⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4903,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1533 32),Z5375,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2307,Z6426,Z2307,Z2307⟩,⟨(R u119 Z3252 119),Z7156,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4993,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5684,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2462 48),Z6733,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3501,(R Z7412 u89 89),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z176,Z3767,Z7590,Z176⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5140,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u37 Z1992 37),Z5991,(R u37 Z1992 37),(R u37 Z1992 37)⟩,⟨Z2840,Z6892,Z2840,Z2840⟩⟩,⟨⟨Z383,Z4216,Z7822,Z383⟩,⟨(R Z1408 u89 89),Z5274,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2191,(R Z6258 u75 75),Z2191,Z2191⟩,⟨Z3077,(R Z7054 u75 75),Z3077,Z3077⟩⟩,⟨⟨(R Z670 u69 69),Z4926,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u32 Z1575 32),Z5415,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2346 u101 101),(R Z6528 u89 89),(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3324,(R Z7307 u75 75),Z3324,Z3324⟩⟩,⟨⟨(R Z985 u81 81),Z5016,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5714,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2481 112),(R Z6770 u75 75),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3542,Z7446,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z262,Z3832,Z7630,Z262⟩,⟨(R u32 Z1215 32),Z5183,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2048 48),(R Z6038 u75 75),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2959,Z6936,Z2959,Z2959⟩⟩,⟨⟨(R u74 Z497 74),Z4728,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1444 96),Z5327,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2232,Z6314,Z2232,Z2232⟩,⟨(R Z3126 u57 57),Z7086,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z736,Z4942,Z736,Z736⟩,⟨(R u96 Z1607 96),Z5544,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2378 112),Z6592,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3397,(R (R Z7343 u75 75) u89 89),Z3397,Z3397⟩⟩,⟨⟨Z1023,Z5046,Z1023,Z1023⟩,⟨Z1821,Z5771,Z1821,Z1821⟩,⟨(R u119 (R u113 Z2613 113) 119),Z6793,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,⟨Z3616,Z7478,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z3666,Z7524,(R u2 (R u1 Z38 1) 2)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5073,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1865,Z5854,Z1865,Z1865⟩,⟨(R Z2676 u114 114),(R Z6833 u89 89),(R Z2676 u114 114),(R Z2676 u114 114)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3874,(R Z7732 u89 89),(R (R Z321 u3 3) u5 5)⟩,⟨Z1309,Z5212,Z1309,Z1309⟩,⟨Z2121,Z6096,Z2121,Z2121⟩,⟨Z3009,Z6965,Z3009,Z3009⟩⟩,⟨⟨Z590,Z4821,Z590,Z590⟩,⟨(R u85 Z1506 85),Z5360,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2274 112),Z6392,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3181,(R Z7127 u89 89),Z3181,Z3181⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4972,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1649 96),Z5658,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2430 112),Z6716,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3454,(R Z7386 u75 75),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u2 Z154 2),Z3716,Z7556,(R u2 Z154 2)⟩,⟨(R u118 Z1137 118),Z5104,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1963,Z5943,Z1963,Z1963⟩,⟨(R u119 Z2821 119),Z6867,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R Z352 u69 69),Z4076,Z7776,(R Z352 u69 69)⟩,⟨Z1362,Z5260,Z1362,Z1362⟩,⟨Z2167,Z6158,Z2167,Z2167⟩,⟨Z3044,Z7002,Z3044,Z3044⟩⟩,⟨⟨Z647,Z4909,Z647,Z647⟩,⟨(R u96 Z1547 96),Z5381,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2314,Z6442,Z2314,Z2314⟩,⟨Z3260,Z7171,Z3260,Z3260⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4997,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u2 Z1727 2),Z5695,(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u48 Z2468 48),Z6738,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3509,Z7417,Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z186,Z3774,Z7596,Z186⟩,⟨(R u85 Z1186 85),Z5146,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u119 Z2020 119),Z6002,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u119 (R u118 Z2867 118) 119),(R Z6918 u75 75),(R u119 (R u118 Z2867 118) 119),(R u119 (R u118 Z2867 118) 119)⟩⟩,⟨⟨Z403,Z4296,Z7841,Z403⟩,⟨(R (R Z1412 u75 75) u89 89),Z5287,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2204,(R Z6270 u75 75),Z2204,Z2204⟩,⟨Z3087,(R Z7059 u75 75),Z3087,Z3087⟩⟩,⟨⟨(R Z692 u10 10),Z4930,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u32 Z1579 32),Z5459,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2350 48),Z6535,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3333,(R Z7313 u75 75),Z3333,Z3333⟩⟩,⟨⟨Z990,Z5020,Z990,Z990⟩,⟨Z1798,Z5727,Z1798,Z1798⟩,⟨(R u112 Z2485 112),(R Z6777 u75 75),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3559,Z7452,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z267,Z3854,(R Z7690 u89 89),Z267⟩,⟨(R u32 Z1221 32),Z5189,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2064 112),Z6046,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6943,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4745,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u96 Z1451 96),Z5334,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2239 u75 75),Z6338,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3132,Z7093,Z3132,Z3132⟩⟩,⟨⟨Z740,Z4946,Z740,Z740⟩,⟨(R u32 Z1628 32),Z5550,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2388 112),Z6632,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3427,(R (R Z7351 u75 75) u89 89),Z3427,Z3427⟩⟩,⟨⟨Z1028,Z5057,Z1028,Z1028⟩,⟨Z1839,Z5784,Z1839,Z1839⟩,⟨(R u113 Z2617 113),Z6799,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3620,(R Z7490 u89 89),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z3672,Z7530,(R u2 (R u1 Z45 1) 2)⟩,⟨(R Z1121 u54 54),Z5077,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1870,Z5864,Z1870,Z1870⟩,⟨(R u49 (R u37 Z2698 37) 49),Z6839,(R u49 (R u37 Z2698 37) 49),(R u49 (R u37 Z2698 37) 49)⟩⟩,⟨⟨Z332,Z3878,Z7739,Z332⟩,⟨Z1316,Z5225,Z1316,Z1316⟩,⟨Z2133,Z6113,Z2133,Z2133⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6982 u89 89),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z611,Z4848,Z611,Z611⟩,⟨Z1519,Z5366,Z1519,Z1519⟩,⟨(R u112 Z2281 112),Z6399,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u118 Z3192 118),Z7134,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4977,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1653 96),Z5665,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2434 112),Z6721,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3465,(R Z7400 u89 89),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z158,Z3758,(R Z7578 u89 89),Z158⟩,⟨(R u118 Z1141 118),Z5127,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u118 Z1969 118),(R Z5966 u75 75),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u119 Z2831 119),Z6881,(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨Z360,Z4104,Z7784,Z360⟩,⟨Z1375,Z5265,Z1375,Z1375⟩,⟨(R u74 Z2172 74),(R Z6238 u75 75),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3049,Z7008,Z3049,Z3049⟩⟩,⟨⟨Z654,Z4915,Z654,Z654⟩,⟨(R u96 Z1557 96),Z5397,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2333,(R Z6494 u89 89),Z2333,Z2333⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7296 u75 75) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z967,Z5002,Z967,Z967⟩,⟨(R Z1760 u66 66),Z5701,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 Z2473 112),Z6745,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3527,(R Z7434 u89 89),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3800,Z7603,(R Z190 u66 66)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5154,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u48 Z2032 48),Z6018,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2924 113),(R Z6923 u75 75),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4492,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u32 Z1420 32),Z5304,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2212,(R Z6286 u75 75),Z2212,Z2212⟩,⟨Z3101,(R Z7067 u75 75),Z3101,Z3101⟩⟩,⟨⟨(R u74 Z702 74),Z4934,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1599 96),Z5505,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2360 48),Z6560,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3341,(R Z7319 u75 75),Z3341,Z3341⟩⟩,⟨⟨Z1005,Z5031,Z1005,Z1005⟩,⟨Z1809,Z5745,Z1809,Z1809⟩,⟨(R u113 Z2513 113),(R Z6782 u89 89),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3566,Z7459,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z293,Z3858,(R Z7696 u89 89),Z293⟩,⟨(R u96 Z1238 96),Z5194,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2071 112),Z6052,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2984,(R Z6948 u89 89),Z2984,Z2984⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4760,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1458 96),Z5344,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2243 48),(R Z6358 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3144,Z7098,Z3144,Z3144⟩⟩,⟨⟨Z749,Z4950,Z749,Z749⟩,⟨(R u32 Z1634 32),Z5597,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2402 48),Z6650,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3433,(R Z7356 u75 75),Z3433,Z3433⟩⟩,⟨⟨Z1035,Z5061,Z1035,Z1035⟩,⟨Z1846,Z5790,Z1846,Z1846⟩,⟨Z2647,Z6805,Z2647,Z2647⟩,⟨Z3644,Z7495,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3697,Z7537,(R u65 Z118 65)⟩,⟨(R u85 Z1126 85),Z5083,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u37 (R (R Z1893 u5 5) u33 33) 37),Z5868,(R u37 (R (R Z1893 u5 5) u33 33) 37),(R u37 (R (R Z1893 u5 5) u33 33) 37)⟩,⟨(R u118 Z2780 118),Z6846,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z336,Z3882,Z7752,Z336⟩,⟨(R u74 Z1347 74),Z5247,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2141,Z6129,Z2141,Z2141⟩,⟨Z3029,(R Z6990 u89 89),Z3029,Z3029⟩⟩,⟨⟨Z622,Z4888,Z622,Z622⟩,⟨(R u32 Z1523 32),Z5370,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2295,Z6410,Z2295,Z2295⟩,⟨(R Z3235 u55 55),Z7139,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4983,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1657 96),Z5669,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2456 48),Z6728,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3495,Z7405,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z172,Z3762,(R Z7585 u89 89),Z172⟩,⟨(R (R Z1172 u21 21) u55 55),Z5133,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u37 Z1978 37),Z5980,(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨(R u119 (R Z2835 u117 117) 119),Z6887,(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨Z378,Z4172,Z7795,Z378⟩,⟨Z1385,Z5269,Z1385,Z1385⟩,⟨(R u74 Z2181 74),(R (R Z6252 u75 75) u89 89),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3054,Z7025,Z3054,Z3054⟩⟩,⟨⟨(R Z665 u69 69),Z4922,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1561 96),Z5410,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R Z2342 u101 101),(R Z6508 u89 89),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7301 u75 75),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z972,Z5012,Z972,Z972⟩,⟨Z1765,Z5707,Z1765,Z1765⟩,⟨(R u112 Z2477 112),(R Z6765 u75 75),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3533,(R Z7441 u89 89),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u2 Z258 2),Z3828,Z7617,(R u2 Z258 2)⟩,⟨(R u119 Z1194 119),Z5173,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u48 Z2041 48),Z6026,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2936 113),(R Z6931 u75 75),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u74 Z489 74),Z4572,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u32 Z1430 32),Z5311,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2223,Z6295,Z2223,Z2223⟩,⟨Z3108,Z7075,Z3108,Z3108⟩⟩,⟨⟨(R u74 Z715 74),Z4938,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1603 96),Z5526,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2364 48),Z6566,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3392,(R Z7326 u75 75),Z3392,Z3392⟩⟩,⟨⟨Z1018,Z5036,Z1018,Z1018⟩,⟨Z1815,Z5751,Z1815,Z1815⟩,⟨(R u113 Z2603 113),Z6787,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3591,Z7472,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3862,(R Z7703 u89 89),(R Z297 u69 69)⟩,⟨(R u96 Z1245 96),Z5198,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2084,Z6066,Z2084,Z2084⟩,⟨(R Z2993 u114 114),Z6953,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z531,Z4773,Z531,Z531⟩,⟨Z1478,Z5349,Z1478,Z1478⟩,⟨(R u48 Z2253 48),Z6363,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3153 u117 117),Z7105,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R Z772 u75 75),Z4958,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u32 Z1640 32),Z5612,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2406 48),Z6668,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3439,(R Z7363 u75 75),Z3439,Z3439⟩⟩,⟨⟨Z1039,Z5065,Z1039,Z1039⟩,⟨Z1853,Z5834,Z1853,Z1853⟩,⟨(R (R Z2651 u50 50) u51 51),Z6811,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3651,(R Z7512 u89 89),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3661,(R Z7520 u89 89),(R u65 Z32 65)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5070,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1859,Z5849,Z1859,Z1859⟩,⟨Z2673,(R Z6829 u89 89),Z2673,Z2673⟩⟩,⟨⟨Z309,Z3870,(R Z7721 u89 89),Z309⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5203,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2110,Z6090,Z2110,Z2110⟩,⟨Z2999,Z6961,Z2999,Z2999⟩⟩,⟨⟨Z565,Z4787,Z565,Z565⟩,⟨(R Z1490 u21 21),Z5357,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2261 48),Z6375,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3164,(R Z7122 u89 89),Z3164,Z3164⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4969,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1646 96),Z5651,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2411 48),Z6712,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3449,(R Z7377 u75 75),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z141,Z3706,Z7551,Z141⟩,⟨(R u118 (R u85 Z1131 85) 118),Z5094,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R u37 Z1931 37),Z5879,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),Z6855,(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩⟩,⟨⟨(R Z348 u69 69),Z4060,Z7766,(R Z348 u69 69)⟩,⟨(R u74 Z1353 74),Z5257,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2162 u10 10),Z6136,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3035,Z6998,Z3035,Z3035⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4904,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1534 32),Z5376,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u37 Z2310 37),Z6428,(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨Z3253,Z7161,Z3253,Z3253⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4994,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1712,Z5692,Z1712,Z1712⟩,⟨(R u48 Z2463 48),Z6734,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3503,Z7413,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z177,Z3769,Z7591,Z177⟩,⟨(R u119 Z1181 119),Z5143,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R Z2002 u55 55),Z5992,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R (R Z2864 u54 54) u55 55),Z6894,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨Z385,Z4232,Z7830,Z385⟩,⟨(R (R Z1409 u75 75) u89 89),Z5275,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2193,(R Z6260 u75 75),Z2193,Z2193⟩,⟨Z3078,(R Z7055 u75 75),Z3078,Z3078⟩⟩,⟨⟨Z671,Z4927,Z671,Z671⟩,⟨(R u32 Z1576 32),Z5416,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2347 u101 101),(R Z6530 u89 89),(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3328,(R (R Z7309 u75 75) u89 89),Z3328,Z3328⟩⟩,⟨⟨(R Z986 u81 81),Z5017,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5715,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2482 112),(R Z6772 u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3553,Z7447,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z263,Z3842,Z7631,Z263⟩,⟨(R u32 Z1216 32),Z5184,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2050 48),Z6042,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2962,Z6937,Z2962,Z2962⟩⟩,⟨⟨(R u74 Z498 74),Z4732,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1445 96),Z5328,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2236,Z6323,Z2236,Z2236⟩,⟨(R Z3128 u57 57),Z7088,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z737,Z4943,Z737,Z737⟩,⟨(R u96 Z1608 96),Z5545,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2385 112),Z6594,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3399,(R (R Z7344 u75 75) u89 89),Z3399,Z3399⟩⟩,⟨⟨Z1024,Z5053,Z1024,Z1024⟩,⟨Z1822,Z5773,Z1822,Z1822⟩,⟨(R u119 (R u113 Z2614 113) 119),(R Z6795 u89 89),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,⟨Z3617,Z7486,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z3668,Z7525,(R u2 (R u1 Z39 1) 2)⟩,⟨Z1095,Z5074,Z1095,Z1095⟩,⟨Z1866,Z5859,Z1866,Z1866⟩,⟨(R Z2677 u114 114),(R Z6836 u89 89),(R Z2677 u114 114),(R Z2677 u114 114)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3875,Z7734,(R (R Z322 u3 3) u5 5)⟩,⟨Z1311,Z5213,Z1311,Z1311⟩,⟨Z2122,Z6100,Z2122,Z2122⟩,⟨Z3018,Z6968,Z3018,Z3018⟩⟩,⟨⟨(R Z591 u10 10),Z4840,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u85 Z1507 85),Z5362,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2275 112),Z6394,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3182 u54 54),Z7128,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4973,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1650 96),Z5661,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2431 112),Z6717,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3455,(R Z7396 u75 75),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u2 Z155 2),Z3719,Z7564,(R u2 Z155 2)⟩,⟨Z1138,Z5110,Z1138,Z1138⟩,⟨(R u118 Z1966 118),Z5951,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u119 Z2822 119),Z6868,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z353,Z4084,Z7779,Z353⟩,⟨Z1363,Z5262,Z1363,Z1363⟩,⟨(R u74 Z2169 74),Z6160,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3046,Z7003,Z3046,Z3046⟩⟩,⟨⟨Z648,Z4910,Z648,Z648⟩,⟨(R u96 Z1548 96),Z5390,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u37 Z2315 37),Z6444,(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨Z3264,Z7172,Z3264,Z3264⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4999,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u2 Z1730 2),Z5696,(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u48 Z2469 48),Z6739,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3510,Z7420,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z187,Z3793,Z7598,Z187⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5147,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u119 Z2022 119),Z6004,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u119 (R u118 Z2870 118) 119),(R Z6919 u75 75),(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩⟩,⟨⟨Z404,Z4352,Z7842,Z404⟩,⟨Z1413,Z5293,Z1413,Z1413⟩,⟨Z2205,(R Z6272 u75 75),Z2205,Z2205⟩,⟨Z3088,(R Z7061 u75 75),Z3088,Z3088⟩⟩,⟨⟨(R Z693 u10 10),Z4931,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u32 Z1580 32),Z5466,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2351 48),Z6536,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3335,(R Z7314 u75 75),Z3335,Z3335⟩⟩,⟨⟨Z992,Z5021,Z992,Z992⟩,⟨Z1799,Z5733,Z1799,Z1799⟩,⟨(R u112 Z2487 112),(R Z6778 u75 75),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3560,Z7454,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z287,Z3855,(R Z7691 u89 89),Z287⟩,⟨(R u96 Z1229 96),Z5191,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2065 112),Z6047,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2976,Z6944,Z2976,Z2976⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4751,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u96 Z1452 96),Z5337,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2240 u75 75),Z6340,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3135,Z7094,Z3135,Z3135⟩⟩,⟨⟨Z741,Z4947,Z741,Z741⟩,⟨(R u32 Z1629 32),Z5561,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2389 112),Z6644,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3428,(R (R Z7352 u75 75) u89 89),Z3428,Z3428⟩⟩,⟨⟨Z1029,Z5058,Z1029,Z1029⟩,⟨Z1843,Z5785,Z1843,Z1843⟩,⟨Z2628,Z6800,Z2628,Z2628⟩,⟨Z3632,Z7491,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u2 Z61 2) u10 10),Z3675,Z7532,(R (R u2 Z61 2) u10 10)⟩,⟨(R u85 Z1122 85),Z5078,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 Z1873 37),Z5865,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u118 Z2774 118),Z6841,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z333,Z3879,Z7740,Z333⟩,⟨(R Z1328 u10 10),Z5230,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2134,Z6114,Z2134,Z2134⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6983 u89 89),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z616 u75 75),Z4854,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1520 32),Z5367,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2285 112),Z6400,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3207,Z7135,Z3207,Z3207⟩⟩,⟨⟨Z883,Z4978,Z883,Z883⟩,⟨(R u96 Z1654 96),Z5666,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2435 112),Z6722,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3467,Z7401,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z159,Z3759,(R Z7579 u89 89),Z159⟩,⟨Z1148,Z5128,Z1148,Z1148⟩,⟨(R u118 Z1970 118),(R Z5968 u75 75),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u119 Z2832 119),Z6882,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨Z365,Z4124,Z7785,Z365⟩,⟨Z1376,Z5266,Z1376,Z1376⟩,⟨(R u74 Z2177 74),(R Z6242 u75 75),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3050,Z7016,Z3050,Z3050⟩⟩,⟨⟨Z656,Z4916,Z656,Z656⟩,⟨(R u96 Z1558 96),Z5403,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2334,(R Z6498 u89 89),Z2334,Z2334⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7297 u75 75),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z968,Z5004,Z968,Z968⟩,⟨(R (R Z1761 u66 66) u114 114),Z5702,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2474 112),Z6746,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3528,(R Z7435 u89 89),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3823,Z7604,(R Z191 u66 66)⟩,⟨Z1191,Z5156,Z1191,Z1191⟩,⟨(R u48 Z2035 48),Z6020,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2927 113),(R Z6925 u75 75),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4512,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1424 32),Z5305,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2214,(R Z6288 u75 75),Z2214,Z2214⟩,⟨Z3103,Z7068,Z3103,Z3103⟩⟩,⟨⟨(R u74 Z703 74),Z4935,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1600 96),Z5507,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2361 48),Z6561,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3384,(R Z7322 u75 75),Z3384,Z3384⟩⟩,⟨⟨Z1015,Z5033,Z1015,Z1015⟩,⟨Z1811,Z5746,Z1811,Z1811⟩,⟨(R u113 Z2518 113),Z6783,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3575,Z7460,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3859,(R Z7698 u89 89),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1241 96),Z5195,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2074 112),(R Z6058 u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2985,Z6949,Z2985,Z2985⟩⟩,⟨⟨Z518,Z4762,Z518,Z518⟩,⟨Z1466,Z5345,Z1466,Z1466⟩,⟨(R u48 Z2247 48),(R Z6360 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3147,Z7100,Z3147,Z3147⟩⟩,⟨⟨Z765,Z4951,Z765,Z765⟩,⟨(R u32 Z1635 32),Z5603,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2403 48),Z6652,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3434,(R Z7359 u75 75),Z3434,Z3434⟩⟩,⟨⟨Z1036,Z5062,Z1036,Z1036⟩,⟨Z1847,Z5804,Z1847,Z1847⟩,⟨Z2648,(R Z6807 u89 89),Z2648,Z2648⟩,⟨Z3645,Z7498,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3699,Z7538,(R u65 Z126 65)⟩,⟨(R u85 Z1127 85),Z5085,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u37 (R (R Z1894 u5 5) u33 33) 37),Z5869,(R u37 (R (R Z1894 u5 5) u33 33) 37),(R u37 (R (R Z1894 u5 5) u33 33) 37)⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),Z6847,(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩⟩,⟨⟨Z343,Z3883,Z7753,Z343⟩,⟨Z1348,Z5250,Z1348,Z1348⟩,⟨Z2144,Z6130,Z2144,Z2144⟩,⟨Z3030,(R Z6991 u89 89),Z3030,Z3030⟩⟩,⟨⟨Z628,Z4893,Z628,Z628⟩,⟨(R u32 Z1530 32),Z5371,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2302,Z6414,Z2302,Z2302⟩,⟨(R Z3236 u55 55),Z7142,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z920,Z4985,Z920,Z920⟩,⟨(R u96 Z1658 96),Z5671,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2457 48),Z6729,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3496,Z7408,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z173,Z3763,(R Z7586 u89 89),Z173⟩,⟨(R Z1173 u55 55),Z5137,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u37 Z1981 37),(R Z5986 u89 89),(R u37 Z1981 37),(R u37 Z1981 37)⟩,⟨(R u119 (R Z2836 u117 117) 119),Z6888,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨Z379,Z4192,Z7796,Z379⟩,⟨Z1395,Z5270,Z1395,Z1395⟩,⟨(R u74 Z2182 74),(R Z6253 u75 75),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3073,Z7026,Z3073,Z3073⟩⟩,⟨⟨(R Z666 u69 69),Z4923,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1572,Z5411,Z1572,Z1572⟩,⟨(R Z2343 u101 101),(R Z6512 u89 89),(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7304 u75 75),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z979,Z5013,Z979,Z979⟩,⟨(R (R Z1786 u33 33) u51 51),Z5710,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2478 112),(R Z6766 u75 75),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3534,(R Z7442 u89 89),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u2 Z259 2),Z3829,Z7620,(R u2 Z259 2)⟩,⟨(R u32 Z1206 32),Z5177,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2044 48),Z6029,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2942 u89 89),Z6932,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R u74 Z491 74),Z4588,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u32 Z1431 32),Z5312,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2226,Z6296,Z2226,Z2226⟩,⟨Z3109,Z7082,Z3109,Z3109⟩⟩,⟨⟨Z721,Z4939,Z721,Z721⟩,⟨(R u96 Z1604 96),Z5537,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2375 112),Z6576,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3393,(R Z7329 u75 75),Z3393,Z3393⟩⟩,⟨⟨Z1019,Z5041,Z1019,Z1019⟩,⟨Z1817,Z5752,Z1817,Z1817⟩,⟨(R u113 Z2604 113),Z6790,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3613,Z7473,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3863,(R Z7704 u89 89),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1247 96),Z5199,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6074,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z2994 u114 114),Z6956,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4774,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1479,Z5351,Z1479,Z1479⟩,⟨(R u48 Z2254 48),Z6364,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3155 u117 117),Z7106,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z773 u75 75),Z4960,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u32 Z1642 32),Z5614,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2407 48),Z6669,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3443,(R Z7364 u75 75),Z3443,Z3443⟩⟩,⟨⟨Z1040,Z5066,Z1040,Z1040⟩,⟨Z1854,Z5836,Z1854,Z1854⟩,⟨(R (R Z2652 u50 50) u51 51),Z6812,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3653,(R Z7513 u89 89),Z3653,Z3653⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z3663,(R Z7521 u89 89),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5071,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1860,Z5851,Z1860,Z1860⟩,⟨Z2674,(R Z6830 u89 89),Z2674,Z2674⟩⟩,⟨⟨Z310,Z3872,(R Z7722 u89 89),Z310⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5205,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2112,Z6092,Z2112,Z2112⟩,⟨Z3005,Z6962,Z3005,Z3005⟩⟩,⟨⟨(R Z586 u10 10),Z4793,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u85 Z1500 85),Z5358,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2269 112),Z6376,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3179 u54 54),(R Z7125 u89 89),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4970,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1647 96),Z5652,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2428 112),Z6713,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3451,(R Z7381 u75 75),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u2 Z152 2),Z3708,Z7554,(R u2 Z152 2)⟩,⟨Z1133,Z5097,Z1133,Z1133⟩,⟨(R Z1950 u54 54),Z5930,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u119 Z2819 119),Z6863,(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨(R Z349 u69 69),Z4068,Z7767,(R Z349 u69 69)⟩,⟨(R Z1355 u89 89),Z5258,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2164,Z6144,Z2164,Z2164⟩,⟨Z3038,Z6999,Z3038,Z3038⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4905,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1535 32),Z5379,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u37 Z2312 37),Z6438,(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨(R u119 Z3254 119),Z7162,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z936,Z4995,Z936,Z936⟩,⟨Z1723,Z5693,Z1723,Z1723⟩,⟨(R u48 Z2465 48),Z6735,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3505,Z7414,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z184,Z3771,Z7594,Z184⟩,⟨(R u119 Z1184 119),Z5144,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u119 Z2009 119),Z5994,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R Z2865 u55 55),Z6895,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z391,Z4236,Z7831,Z391⟩,⟨(R (R Z1410 u75 75) u89 89),Z5276,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨Z2202,(R Z6266 u75 75),Z2202,Z2202⟩,⟨Z3080,(R (R Z7057 u75 75) u89 89),Z3080,Z3080⟩⟩,⟨⟨Z679,Z4928,Z679,Z679⟩,⟨(R u32 Z1577 32),Z5417,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2348,(R Z6532 u89 89),Z2348,Z2348⟩,⟨Z3331,(R Z7310 u75 75),Z3331,Z3331⟩⟩,⟨⟨(R Z988 u81 81),Z5018,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1796,Z5716,Z1796,Z1796⟩,⟨(R u112 Z2483 112),(R Z6773 u75 75),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3555,Z7450,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u2 Z264 2),Z3847,Z7632,(R u2 Z264 2)⟩,⟨(R u32 Z1218 32),Z5185,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2058 112),Z6043,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2965,Z6939,Z2965,Z2965⟩⟩,⟨⟨(R u74 Z501 74),Z4734,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1446 96),Z5330,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2237 u75 75),Z6324,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R Z3130 u57 57),Z7089,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z738,Z4944,Z738,Z738⟩,⟨Z1624,Z5546,Z1624,Z1624⟩,⟨(R u112 Z2386 112),Z6596,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3424,(R (R Z7346 u75 75) u89 89),Z3424,Z3424⟩⟩,⟨⟨Z1025,Z5055,Z1025,Z1025⟩,⟨Z1828,Z5776,Z1828,Z1828⟩,⟨(R u113 Z2615 113),Z6796,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3618,Z7487,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z3670,Z7528,(R u2 (R u1 Z41 1) 2)⟩,⟨(R Z1116 u21 21),Z5075,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1868,Z5861,Z1868,Z1868⟩,⟨(R Z2678 u114 114),(R Z6837 u89 89),(R Z2678 u114 114),(R Z2678 u114 114)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3876,Z7735,(R (R Z326 u3 3) u5 5)⟩,⟨Z1312,Z5217,Z1312,Z1312⟩,⟨Z2130,(R Z6106 u75 75),Z2130,Z2130⟩,⟨(R (R Z3020 u51 51) u57 57),Z6969,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z605 74),Z4843,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u85 Z1512 85),Z5363,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2279 112),Z6396,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3184 u54 54),Z7130,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4974,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1651 96),Z5662,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2432 112),Z6718,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3456,(R Z7397 u75 75),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u2 Z156 2),Z3733,Z7565,(R u2 Z156 2)⟩,⟨(R u118 Z1139 118),Z5116,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u118 Z1967 118),Z5954,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u119 Z2823 119),Z6872,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z354,Z4092,Z7780,Z354⟩,⟨Z1372,Z5263,Z1372,Z1372⟩,⟨Z2170,Z6164,Z2170,Z2170⟩,⟨Z3047,Z7006,Z3047,Z3047⟩⟩,⟨⟨Z650,Z4911,Z650,Z650⟩,⟨(R u96 Z1549 96),Z5393,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2318,Z6446,Z2318,Z2318⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7293 u75 75),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5000,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5697,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2471 48),Z6741,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3512,Z7421,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3794,Z7599,(R Z188 u66 66)⟩,⟨(R u85 Z1188 85),Z5151,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u119 Z2023 119),Z6006,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u119 Z2872 119),(R (R Z6921 u75 75) u89 89),(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z405,Z4384,Z7852,Z405⟩,⟨(R u32 Z1414 32),Z5298,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2208,(R Z6282 u75 75),Z2208,Z2208⟩,⟨Z3094,(R Z7065 u75 75),Z3094,Z3094⟩⟩,⟨⟨(R Z694 u10 10),Z4932,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1581 32),Z5467,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2352 48),Z6542,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3337,(R Z7317 u75 75),Z3337,Z3337⟩⟩,⟨⟨Z993,Z5029,Z993,Z993⟩,⟨Z1800,Z5743,Z1800,Z1800⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z6779,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3561,Z7455,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z288,Z3856,(R Z7694 u89 89),Z288⟩,⟨(R u96 Z1232 96),Z5192,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2067 112),Z6048,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2978,Z6945,Z2978,Z2978⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4756,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u96 Z1456 96),Z5340,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2241 u75 75),Z6344,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3138,(R Z7096 u89 89),Z3138,Z3138⟩⟩,⟨⟨Z742,Z4948,Z742,Z742⟩,⟨(R u32 Z1632 32),Z5586,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2390 112),Z6646,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3430,(R Z7353 u75 75),Z3430,Z3430⟩⟩,⟨⟨Z1030,Z5059,Z1030,Z1030⟩,⟨Z1844,Z5787,Z1844,Z1844⟩,⟨Z2645,Z6803,Z2645,Z2645⟩,⟨Z3639,Z7492,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3677,Z7533,(R u65 Z115 65)⟩,⟨(R u85 Z1124 85),Z5080,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1879 37),Z5866,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u118 Z2775 118),Z6842,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z334,Z3880,Z7748,Z334⟩,⟨(R Z1330 u10 10),Z5237,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2135,Z6118,Z2135,Z2135⟩,⟨Z3026,(R Z6985 u89 89),Z3026,Z3026⟩⟩,⟨⟨Z618,Z4867,Z618,Z618⟩,⟨(R u32 Z1521 32),Z5368,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2286 112),(R Z6406 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3211,Z7136,Z3211,Z3211⟩⟩,⟨⟨Z894,Z4979,Z894,Z894⟩,⟨(R u96 Z1655 96),Z5667,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2436 112),Z6724,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3488,Z7402,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z160,Z3760,(R Z7581 u89 89),Z160⟩,⟨(R Z1169 u21 21),Z5129,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R Z1972 u101 101),Z5974,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R u119 Z2833 119),Z6883,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z366,Z4148,Z7786,Z366⟩,⟨Z1379,Z5267,Z1379,Z1379⟩,⟨(R u74 Z2178 74),(R Z6244 u75 75),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3051,Z7019,Z3051,Z3051⟩⟩,⟨⟨Z660,Z4920,Z660,Z660⟩,⟨(R u96 Z1559 96),Z5405,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2337,(R Z6500 u89 89),Z2337,Z2337⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7298 u75 75),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z969,Z5006,Z969,Z969⟩,⟨(R (R Z1762 u66 66) u114 114),Z5704,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u112 Z2475 112),Z6747,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3530,(R Z7437 u89 89),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3826,Z7615,(R Z193 u66 66)⟩,⟨(R u119 Z1192 119),Z5160,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u48 Z2038 48),Z6022,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2930 113),(R Z6926 u75 75),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u74 Z486 74),Z4536,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u32 Z1425 32),Z5306,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2217,(R Z6290 u75 75),Z2217,Z2217⟩,⟨Z3104,Z7069,Z3104,Z3104⟩⟩,⟨⟨(R u74 Z704 74),Z4936,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1601 96),Z5508,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2362 48),Z6563,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3385,(R Z7323 u75 75),Z3385,Z3385⟩⟩,⟨⟨Z1016,Z5034,Z1016,Z1016⟩,⟨Z1812,Z5748,Z1812,Z1812⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),Z6784,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117)⟩,⟨Z3578,Z7468,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3860,(R Z7699 u89 89),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1242 96),Z5196,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2076 112),Z6062,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2988,Z6950,Z2988,Z2988⟩⟩,⟨⟨Z519,Z4763,Z519,Z519⟩,⟨Z1472,Z5346,Z1472,Z1472⟩,⟨(R u48 Z2248 48),Z6361,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3150,Z7101,Z3150,Z3150⟩⟩,⟨⟨Z766,Z4952,Z766,Z766⟩,⟨(R u32 Z1636 32),Z5610,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2404 48),Z6664,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3436,(R Z7360 u75 75),Z3436,Z3436⟩⟩,⟨⟨Z1037,Z5063,Z1037,Z1037⟩,⟨Z1848,Z5816,Z1848,Z1848⟩,⟨(R (R Z2649 u50 50) u51 51),Z6808,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3647,Z7499,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3701,Z7546,(R u65 Z127 65)⟩,⟨(R u118 (R u85 Z1128 85) 118),Z5086,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R u37 (R (R Z1896 u5 5) u33 33) 37),Z5870,(R u37 (R (R Z1896 u5 5) u33 33) 37),(R u37 (R (R Z1896 u5 5) u33 33) 37)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),Z6849,(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩⟩,⟨⟨Z344,Z3884,Z7756,Z344⟩,⟨(R u74 Z1349 74),Z5252,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R Z2158 u10 10),Z6131,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3031,Z6992,Z3031,Z3031⟩⟩,⟨⟨Z634,Z4900,Z634,Z634⟩,⟨(R u32 Z1531 32),Z5372,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2305,Z6416,Z2305,Z2305⟩,⟨(R u119 Z3248 119),Z7152,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4991,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5681,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2458 48),Z6730,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3498,Z7409,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z174,Z3764,(R Z7587 u89 89),Z174⟩,⟨(R u85 Z1175 85),Z5138,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1988 37),Z5989,(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨(R u119 (R Z2837 u117 117) 119),(R Z6890 u89 89),(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z380,Z4204,Z7820,Z380⟩,⟨Z1404,Z5271,Z1404,Z1404⟩,⟨Z2183,(R Z6254 u75 75),Z2183,Z2183⟩,⟨Z3074,Z7035,Z3074,Z3074⟩⟩,⟨⟨(R Z668 u69 69),Z4924,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1573 32),Z5413,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2344,(R Z6524 u89 89),Z2344,Z2344⟩,⟨Z3320,(R Z7305 u75 75),Z3320,Z3320⟩⟩,⟨⟨Z980,Z5014,Z980,Z980⟩,⟨(R (R Z1787 u3 3) u33 33),Z5711,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2479 112),(R (R Z6768 u75 75) u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3536,(R Z7443 u89 89),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u2 Z260 2),Z3830,Z7621,(R u2 Z260 2)⟩,⟨(R u32 Z1209 32),Z5178,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2045 48),Z6030,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2946,Z6933,Z2946,Z2946⟩⟩,⟨⟨(R u74 Z492 74),Z4704,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u32 Z1432 32),Z5317,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2227,Z6310,Z2227,Z2227⟩,⟨Z3115,(R Z7084 u89 89),Z3115,Z3115⟩⟩,⟨⟨Z724,Z4940,Z724,Z724⟩,⟨(R u96 Z1605 96),Z5542,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2376 112),Z6580,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3394,(R Z7330 u75 75),Z3394,Z3394⟩⟩,⟨⟨Z1021,Z5042,Z1021,Z1021⟩,⟨Z1818,Z5764,Z1818,Z1818⟩,⟨(R u113 Z2605 113),Z6791,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3614,Z7476,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3866,(R Z7712 u89 89),(R Z299 u66 66)⟩,⟨Z1255,Z5200,Z1255,Z1255⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6076,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z2996 u114 114),Z6957,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4775,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1482,Z5353,Z1482,Z1482⟩,⟨(R u48 Z2255 48),Z6366,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3156 u117 117),(R Z7118 u89 89),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z774,Z4966,Z774,Z774⟩,⟨(R u96 Z1643 96),Z5616,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2408 48),Z6672,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3445,(R Z7367 u75 75),Z3445,Z3445⟩⟩,⟨⟨Z1041,Z5067,Z1041,Z1041⟩,⟨Z1856,Z5837,Z1856,Z1856⟩,⟨Z2664,Z6815,Z2664,Z2664⟩,⟨Z3654,(R Z7515 u89 89),Z3654,Z3654⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38902 ok38902)
